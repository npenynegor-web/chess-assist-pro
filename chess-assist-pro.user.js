// ==UserScript==
// @name         Chess Assist PRO v21.4
// @namespace    http://tampermonkey.net/
// @version      21.4
// @description  Chess Assist PRO — license, trial, hardened FEN check, local Stockfish
// @match        https://www.chess.com/*
// @match        https://lichess.org/*
// @grant        GM_xmlhttpRequest
// @connect      lichess.org
// @connect      chess-api.com
// @connect      stockfish.online
// @connect      api.chess.com
// @connect      cdn.jsdelivr.net
// @run-at       document-end
// ==/UserScript==

(function() {
    'use strict';

    console.log("%c[ASSIST] PRO v21.4 Loaded", "color: #00ff88; font-weight: bold; font-size: 16px; background: #000; padding: 4px; border-radius: 4px;");

    const CONFIG = {
        defaultSettings: {
            enabled: true, smartDelay: false, depth: 10, multiPv: 3,
            arrowColor: '#00ff88', threatColor: '#ff4444', arrowJitter: 2,
            autoPlay: false, streamMode: false, blunderAlert: true, blunderThreshold: 1.5,
            spyMode: true, sandbagging: false, sandbagMaxAdvantage: 1.5,
            trainingMode: false, myMovesOnly: true, showThreats: true,
            showEvalBar: true, theme: 'dark', collapsed: false,
            replayAfterGame: true, soundEnabled: true, randomJitter: true,
            panelLeft: null, panelTop: null
        },
        maxCacheSize: 300,
        apiTimeouts: { lichess: 1500, chessApi: 2000, stockfish: 2000, total: 5500 },
        initialFenPrefix: 'rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR',
        pollInterval: 250,
        movetime: { normal: 150, blunder: 400, replay: 200 },
        analysisWatchdog: 7000,
        sfMaxFailures: 3,
        trialDays: 7,
        version: '21.4'
    };

    const OPENING_BOOK = {
        "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq": "e2e4",
        "rnbqkbnr/pppppppp/8/8/4P3/8/PPPP1PPP/RNBQKBNR b KQkq": "c7c5",
        "rnbqkbnr/pp1ppppp/8/2p5/4P3/8/PPPP1PPP/RNBQKBNR w KQkq": "g1f3",
        "rnbqkbnr/pp1ppppp/8/2p5/4P3/5N2/PPPP1PPP/RNBQKB1R b KQkq": "d7d6",
        "rnbqkbnr/pppppppp/8/8/3P4/8/PPP1PPPP/RNBQKBNR w KQkq": "d2d4",
        "rnbqkbnr/pppp1ppp/8/4p3/4P3/8/PPPP1PPP/RNBQKBNR w KQkq": "g1f3"
    };

    const PROMOTION_MAP = { q: 'queen', r: 'rook', b: 'bishop', n: 'knight' };
    const PIECE_VALUES = { p: 1, n: 3, b: 3, r: 5, q: 9, k: 0 };

    let settings = { ...CONFIG.defaultSettings };
    try {
        const saved = localStorage.getItem('chess_assist_pro_v214');
        if (saved) settings = { ...settings, ...JSON.parse(saved) };
    } catch(e) {}

    settings.depth = Math.max(8, Math.min(20, Number(settings.depth) || 10));
    settings.multiPv = Math.max(1, Math.min(5, Number(settings.multiPv) || 3));
    settings.sandbagMaxAdvantage = Number.isFinite(Number(settings.sandbagMaxAdvantage)) ? Number(settings.sandbagMaxAdvantage) : 1.5;

    document.documentElement.style.setProperty('--assist-accent', settings.arrowColor);
    document.documentElement.style.setProperty('--threat-accent', settings.threatColor);

    const LICENSE_KEY = 'chess_assist_pro_license';
    const LICENSE_AT = 'chess_assist_pro_licensed_at';
    const TRIAL_AT = 'chess_assist_pro_trial_started';

    const checksumValid = (key) => {
        try {
            const parts = String(key).toUpperCase().split('-');
            if (parts.length !== 4 || parts[0] !== 'CAP') return false;
            if (!/^[A-Z0-9]{4}$/.test(parts[1]) || !/^[A-Z0-9]{4}$/.test(parts[2]) || !/^[A-Z0-9]{4}$/.test(parts[3])) return false;
            const body = parts[1] + parts[2];
            let h = 2166136261;
            for (let i = 0; i < body.length; i++) { h ^= body.charCodeAt(i); h = Math.imul(h, 16777619); }
            const expected = (h >>> 0).toString(36).toUpperCase().padStart(4, '0').slice(-4);
            return expected === parts[3];
        } catch(e) { return false; }
    };

    const getLicenseStatus = () => {
        try {
            const key = localStorage.getItem(LICENSE_KEY);
            if (key && checksumValid(key)) return { pro: true, source: 'license', key };
            let trialAt = parseInt(localStorage.getItem(TRIAL_AT) || '0', 10);
            if (!trialAt) { trialAt = Date.now(); localStorage.setItem(TRIAL_AT, String(trialAt)); }
            const elapsedDays = (Date.now() - trialAt) / 86400000;
            if (elapsedDays < CONFIG.trialDays) return { pro: true, source: 'trial', daysLeft: Math.ceil(CONFIG.trialDays - elapsedDays) };
            return { pro: false, source: 'none' };
        } catch(e) { return { pro: false, source: 'error' }; }
    };

    let licenseStatus = getLicenseStatus();
    const isPro = () => licenseStatus.pro;

    const requirePro = (featureName) => {
        if (isPro()) return true;
        setStatus(`PRO: ${featureName}`, 'error');
        return false;
    };

    let lastProcessedFen = '';
    let isAnalyzing = false;
    let analysisStartedAt = 0;
    const fenCache = new Map();
    let lastEvalNumeric = null;
    let evalBeforeMyMove = null;
    let audioCtx = null;
    let opponentName = '';
    let opponentStats = 'Загрузка...';
    let lastSpyCheck = 0;
    let currentPvs = [];
    let currentBestMove = null;
    let currentEvalStr = '0.0';
    let moveLog = [];
    let fenHistory = [];
    let gameEnded = false;
    let replayRunning = false;
    let replayReport = null;
    let demoMode = false;
    let timerWarningShown = false;
    let booted = false;
    let lastArrowDrawn = {};
    let lastHref = window.location.href;
    let inactiveCleared = false;
    let sfFailures = 0;
    let sfDisabled = false;
    let observedBoard = null;
    let mo = null;
    let moTimer = null;

    const safeJson = (t) => { try { return JSON.parse(t); } catch(e) { return null; } };

    const hashString = (s) => {
        let h = 2166136261;
        for (let i = 0; i < s.length; i++) { h ^= s.charCodeAt(i); h = Math.imul(h, 16777619); }
        return h >>> 0;
    };

    const jitterOffset = (key) => {
        if (!settings.randomJitter || !settings.arrowJitter) return { x: 0, y: 0 };
        const h = hashString(key);
        return { x: (((h & 0xff) / 255) - 0.5) * settings.arrowJitter, y: ((((h >> 8) & 0xff) / 255) - 0.5) * settings.arrowJitter };
    };

    const isBoardFlipped = () => {
        const isLichess = window.location.hostname.includes('lichess');
        if (isLichess) return !!document.querySelector('.cg-wrap')?.classList.contains('orientation-black');
        return !!document.querySelector('chess-board.flipped, wc-chess-board.flipped, .board.flipped');
    };
    const isPlayingAsWhite = () => !isBoardFlipped();
    const isBoardPresent = () => {
        const isLichess = window.location.hostname.includes('lichess');
        return isLichess ? !!document.querySelector('cg-board')
            : !!(document.querySelector('chess-board') || document.querySelector('wc-chess-board') || document.querySelector('.board'));
    };

    const isGameActive = () => {
        try {
            const isLichess = window.location.hostname.includes('lichess');
            const path = window.location.pathname || '';
            if (isLichess) {
                if (/^\/(analysis|study|practice|training|editor|paste|forum|broadcast)/.test(path)) return false;
                if (document.querySelector('.rclock-bottom, .rclock-top, .clock__time')) return true;
                const moves = document.querySelectorAll('kwdb, .tview2 move, .moves move').length;
                if (moves > 0 && document.querySelector('cg-board')) return true;
                if (/^\/[A-Za-z0-9]{8,12}(\/|$)/.test(path) && document.querySelector('cg-board')) return true;
                return false;
            } else {
                if (/\/(analysis|puzzles|lessons|articles|computer)/.test(path)) return false;
                if (document.querySelector('.clock-bottom, .clock-top, .clock-time-monospace')) return true;
                const moves = document.querySelectorAll('.node, .move-list .move').length;
                if (moves > 0 && isBoardPresent()) return true;
                if (/\/game\/(live|daily)\//.test(path) && isBoardPresent()) return true;
                return false;
            }
        } catch(e) { return false; }
    };

    const getPieceAtSquare = (fen, square) => {
        try {
            const boardFen = fen.split(' ')[0];
            const file = square.charCodeAt(0) - 97;
            const rank = 8 - parseInt(square[1], 10);
            if (file < 0 || file > 7 || rank < 0 || rank > 7) return '';
            const rows = boardFen.split('/');
            const row = rows[rank];
            let cf = 0;
            for (let i = 0; i < row.length; i++) {
                const ch = row[i];
                if (isNaN(parseInt(ch))) { if (cf === file) return ch; cf++; }
                else cf += parseInt(ch);
            }
            return '';
        } catch(e) { return ''; }
    };

    const getPieceName = (c) => {
        const n = { 'p':'Пешка','n':'Конь','b':'Слон','r':'Ладья','q':'Ферзь','k':'Король' };
        return n[c.toLowerCase()] || 'Фигура';
    };

    const isMoveValid = (fen, uci) => {
        if (!uci || uci.length < 4) return false;
        const from = uci.slice(0, 2), to = uci.slice(2, 4);
        const fp = getPieceAtSquare(fen, from);
        const tp = getPieceAtSquare(fen, to);
        if (!fp) return false;
        const side = fen.split(' ')[1];
        const fw = fp === fp.toUpperCase();
        if ((side === 'w') !== fw) return false;
        if (tp) { const tw = tp === tp.toUpperCase(); if (tw === fw) return false; }
        const df = (to.charCodeAt(0) - 97) - (from.charCodeAt(0) - 97);
        const dr = parseInt(to[1],10) - parseInt(from[1],10);
        const p = fp.toLowerCase();
        if (p === 'p') {
            const dir = fw ? 1 : -1;
            if (df === 0 && dr === dir) return true;
            if (df === 0 && dr === 2*dir && ((fw && parseInt(from[1],10) === 2) || (!fw && parseInt(from[1],10) === 7))) return true;
            if (Math.abs(df) === 1 && dr === dir) return true;
            return false;
        }
        if (p === 'n') return (Math.abs(df)===1 && Math.abs(dr)===2) || (Math.abs(df)===2 && Math.abs(dr)===1);
        if (p === 'b') return Math.abs(df) === Math.abs(dr);
        if (p === 'r') return df === 0 || dr === 0;
        if (p === 'q') return df === 0 || dr === 0 || Math.abs(df) === Math.abs(dr);
        if (p === 'k') return Math.abs(df) <= 2 && Math.abs(dr) <= 1;
        return false;
    };

    const normalizeFen = (f) => {
        if (!f) return '';
        const parts = f.split(' ');
        return parts.slice(0, 2).join(' ');
    };

    const isFenStillCurrent = (expectedFen, checkTurnMine = true) => {
        if (!isBoardPresent()) return false;
        if (!isGameActive()) return false;
        const nowFen = getFenFromBoard();
        if (!nowFen) return false;
        if (normalizeFen(nowFen) !== normalizeFen(expectedFen)) return false;
        if (checkTurnMine && !isMyTurn(nowFen)) return false;
        if (document.querySelector('.dragging, .piece.dragging, cg-board piece.anim, .piece.anim')) return false;
        return true;
    };

    const parseEvalToNumber = (e) => {
        if (typeof e === 'number') return e;
        if (typeof e !== 'string') return 0;
        if (e.includes('M')) return e.includes('-') ? -99 : 99;
        const n = parseFloat(e); return isNaN(n) ? 0 : n;
    };
    const evalToWinRate = (num) => {
        if (Math.abs(num) >= 90) return num > 0 ? 99 : 1;
        return Math.round(50 + 50 * Math.tanh(num / 4));
    };
    const evalToHuman = (num) => {
        const abs = Math.abs(num);
        if (abs >= 90) return num > 0 ? 'мат в вашу пользу' : 'мат против вас';
        if (abs >= 5) return num > 0 ? 'решающий перевес' : 'решающий перевес соперника';
        if (abs >= 2.5) return num > 0 ? 'ясный перевес' : 'ясный перевес соперника';
        if (abs >= 1) return num > 0 ? 'небольшой перевес' : 'небольшой перевес соперника';
        if (abs >= 0.4) return num > 0 ? 'лёгкое преимущество' : 'лёгкое преимущество соперника';
        return 'равенство';
    };

    let sfWorker = null, sfReady = false, sfLines = [], sfCallbacks = [], sfBusy = false, sfInitTimer = null;

    const markSfFailure = (reason) => {
        sfFailures++;
        console.warn('[ASSIST] SF failure', sfFailures, reason);
        if (sfFailures >= CONFIG.sfMaxFailures) {
            sfDisabled = true; sfReady = false; sfWorker = null;
            console.warn('[ASSIST] Stockfish отключён после ' + sfFailures + ' сбоев');
        }
    };

    const initStockfish = () => {
        if (sfDisabled) return;
        try {
            const workerCode = `
                self.onmessage = function(e) {
                    if (e.data === 'INIT_SF') {
                        try {
                            importScripts('https://cdn.jsdelivr.net/npm/stockfish@16.0.0/src/stockfish-nnue-16-single.js');
                            var SF = (typeof Stockfish !== 'undefined') ? Stockfish : (typeof Module !== 'undefined' ? Module : null);
                            if (!SF) { self.postMessage({ type:'error', data:'no Stockfish export' }); return; }
                            self._sf = SF;
                            self._sf.onmessage = function(line) { self.postMessage({ type:'line', data: line }); };
                            self._sf.onerror = function(err) { self.postMessage({ type:'error', data: String(err) }); };
                            self.postMessage({ type:'ready' });
                        } catch(err) { self.postMessage({ type:'error', data: String(err) }); }
                    } else if (e.data && e.data.type === 'send' && self._sf) {
                        try { self._sf.postMessage(e.data.msg); } catch(err) { self.postMessage({ type:'error', data: String(err) }); }
                    }
                };
            `;
            const blob = new Blob([workerCode], { type: 'application/javascript' });
            sfWorker = new Worker(URL.createObjectURL(blob));
            sfWorker.onmessage = (e) => {
                const d = e.data;
                if (d.type === 'ready') {
                    clearTimeout(sfInitTimer);
                    sfReady = true; sfFailures = 0;
                    sfWorker.postMessage({ type: 'send', msg: 'uci' });
                    sfWorker.postMessage({ type: 'send', msg: 'setoption name MultiPV value ' + settings.multiPv });
                    sfWorker.postMessage({ type: 'send', msg: 'isready' });
                    setStatus('Stockfish готов', 'ready');
                    console.log('[ASSIST] Stockfish ready');
                } else if (d.type === 'error') { clearTimeout(sfInitTimer); markSfFailure(d.data); }
                else if (d.type === 'line') handleSfLine(d.data);
            };
            sfWorker.onerror = (err) => { clearTimeout(sfInitTimer); markSfFailure(String(err)); };
            sfWorker.postMessage('INIT_SF');
            sfInitTimer = setTimeout(() => { if (!sfReady) markSfFailure('init timeout'); }, 7000);
        } catch(e) { markSfFailure('init failed: ' + e); }
    };

    const handleSfLine = (line) => {
        if (!line) return;
        sfLines.push(line);
        if (typeof line === 'string' && line.startsWith('bestmove')) {
            const match = line.match(/bestmove\s+(\S+)/);
            const bestmove = match ? match[1] : null;
            const result = parseSfLines(sfLines, bestmove);
            sfLines = [];
            const cb = sfCallbacks.shift();
            sfBusy = false;
            if (cb) cb(result);
        }
    };

    const parseSfLines = (lines, bestmove) => {
        const pvs = [];
        const pvMap = new Map();
        for (const line of lines) {
            if (typeof line !== 'string') continue;
            const m = line.match(/info.*?depth\s+(\d+).*?multipv\s+(\d+).*?score\s+(cp|mate)\s+(-?\d+).*?pv\s+(.+)/);
            if (m) {
                const mpv = parseInt(m[2], 10);
                const scoreType = m[3];
                const scoreVal = parseInt(m[4], 10);
                const moves = m[5].trim().split(' ');
                let evalStr, num;
                if (scoreType === 'mate') { evalStr = (scoreVal > 0 ? 'M' : 'M-') + Math.abs(scoreVal); num = scoreVal > 0 ? 99 : -99; }
                else { evalStr = (scoreVal/100).toFixed(1); if (scoreVal > 0) evalStr = '+' + evalStr; num = scoreVal/100; }
                pvMap.set(mpv, { multipv: mpv, evalStr, num, moves, firstMove: moves[0] });
            }
        }
        for (const [k, v] of pvMap.entries()) pvs.push(v);
        pvs.sort((a, b) => a.multipv - b.multipv);
        return { pvs, bestmove };
    };

    const analyzeWithStockfish = (fen, multiPv, depth, movetime) => {
        return new Promise((resolve) => {
            if (!sfWorker || !sfReady || sfDisabled || sfBusy) { resolve(null); return; }
            sfBusy = true; sfLines = [];
            let done = false;
            const finish = (r) => { if (done) return; done = true; clearTimeout(sfGuard); resolve(r); };
            const sfGuard = setTimeout(() => { sfBusy = false; sfCallbacks.pop(); markSfFailure('analysis timeout'); finish(null); }, 2500);
            sfCallbacks.push((r) => { sfBusy = false; finish(r); });
            try {
                sfWorker.postMessage({ type: 'send', msg: 'setoption name MultiPV value ' + multiPv });
                sfWorker.postMessage({ type: 'send', msg: 'position fen ' + fen });
                sfWorker.postMessage({ type: 'send', msg: `go depth ${depth} movetime ${movetime}` });
            } catch(e) { sfBusy = false; markSfFailure('postMessage failed'); finish(null); }
        });
    };

    const analyzePosition = async (fen, mode = 'normal') => {
        if (demoMode) return null;
        const cleanFen = fen.split(' ').slice(0, 4).join(' ');
        const bookFen = fen.split(' ').slice(0, 5).join(' ');
        const isBlunderCheck = mode === 'blunder';
        const multiPv = isPro() ? settings.multiPv : 1;

        if (!isBlunderCheck) {
            if (OPENING_BOOK[bookFen]) {
                const mv = OPENING_BOOK[bookFen];
                return { pvs: [{ multipv: 1, evalStr: '0.0', num: 0, moves: [mv], firstMove: mv }], bestmove: mv, source: 'book' };
            }
            if (fenCache.has(fen)) { const c = fenCache.get(fen); return { ...c, source: 'cache' }; }
        }

        if (sfWorker && sfReady && !sfDisabled) {
            const mt = CONFIG.movetime[mode] || CONFIG.movetime.normal;
            const res = await analyzeWithStockfish(fen, multiPv, settings.depth, mt);
            if (res && res.pvs.length > 0) { if (!isBlunderCheck) saveToCache(fen, res); return { ...res, source: 'local' }; }
        }

        const res = await analyzeViaAPI(cleanFen, isBlunderCheck);
        if (res && res.pvs.length > 0 && !isBlunderCheck) saveToCache(fen, res);
        return res;
    };

    const analyzeViaAPI = (cleanFen, isBlunderCheck) => new Promise((resolve) => {
        let finished = false;
        const totalTimer = setTimeout(() => { if (!finished) { finished = true; resolve(null); } }, CONFIG.apiTimeouts.total);
        const finish = (r) => { if (finished) return; finished = true; clearTimeout(totalTimer); resolve(r); };
        GM_xmlhttpRequest({
            method: "GET",
            url: "https://lichess.org/api/cloud-eval?fen=" + encodeURIComponent(cleanFen) + "&multiPv=3",
            timeout: CONFIG.apiTimeouts.lichess,
            onload: (res) => {
                if (res.status === 200) {
                    const data = safeJson(res.responseText);
                    if (data && data.pvs && data.pvs.length > 0) {
                        const pvs = data.pvs.map((pv, idx) => {
                            let evalStr, num;
                            if (pv.mate !== undefined) { evalStr = (pv.mate > 0 ? 'M' : 'M-') + Math.abs(pv.mate); num = pv.mate > 0 ? 99 : -99; }
                            else if (pv.cp !== undefined) { evalStr = (pv.cp/100).toFixed(1); if (pv.cp > 0) evalStr = '+' + evalStr; num = pv.cp/100; }
                            else { evalStr = '0.0'; num = 0; }
                            const moves = pv.moves.split(' ');
                            return { multipv: idx + 1, evalStr, num, moves, firstMove: moves[0] };
                        });
                        finish({ pvs, bestmove: pvs[0].firstMove, source: 'lichess' });
                        return;
                    }
                }
                analyzeChessAPI(cleanFen, finish);
            },
            onerror: () => analyzeChessAPI(cleanFen, finish),
            ontimeout: () => analyzeChessAPI(cleanFen, finish)
        });
    });

    const analyzeChessAPI = (fen, finish) => {
        GM_xmlhttpRequest({
            method: "POST",
            url: "https://chess-api.com/v1",
            headers: { "Content-Type": "application/json" },
            data: JSON.stringify({ fen: fen, depth: settings.depth }),
            timeout: CONFIG.apiTimeouts.chessApi,
            onload: (res) => {
                if (res.status === 200) {
                    const data = safeJson(res.responseText);
                    if (data && data.move) {
                        let evalStr = '0.0', num = 0;
                        if (data.eval !== undefined) { num = data.eval; evalStr = data.eval > 0 ? '+' + data.eval : String(data.eval); }
                        finish({ pvs: [{ multipv: 1, evalStr, num, moves: [data.move], firstMove: data.move }], bestmove: data.move, source: 'chess-api' });
                        return;
                    }
                }
                analyzeStockfishOnline(fen, finish);
            },
            onerror: () => analyzeStockfishOnline(fen, finish),
            ontimeout: () => analyzeStockfishOnline(fen, finish)
        });
    };

    const analyzeStockfishOnline = (fen, finish) => {
        GM_xmlhttpRequest({
            method: "GET",
            url: "https://stockfish.online/api/s/v2.php?fen=" + encodeURIComponent(fen) + "&depth=" + settings.depth,
            timeout: CONFIG.apiTimeouts.stockfish,
            onload: (res) => {
                if (res.status === 200) {
                    const data = safeJson(res.responseText);
                    if (data && data.bestmove) {
                        const match = data.bestmove.match(/[a-h][1-8][a-h][1-8][qrbn]?/);
                        if (match) {
                            finish({ pvs: [{ multipv: 1, evalStr: '0.0', num: 0, moves: [match[0]], firstMove: match[0] }], bestmove: match[0], source: 'sf-online' });
                            return;
                        }
                    }
                }
                finish(null);
            },
            onerror: () => finish(null),
            ontimeout: () => finish(null)
        });
    };

    const saveToCache = (fen, result) => {
        if (fenCache.size > CONFIG.maxCacheSize) fenCache.clear();
        fenCache.set(fen, result);
    };

    const getFenFromBoard = () => {
        try {
            if (document.querySelector('.dragging, .piece.dragging, cg-board piece.anim, .piece.anim')) return null;
            const isLichess = window.location.hostname.includes('lichess');
            let board, pieceEls;
            if (isLichess) { board = document.querySelector('cg-board'); if (!board) return null; pieceEls = board.querySelectorAll('piece'); }
            else { board = document.querySelector('chess-board') || document.querySelector('wc-chess-board') || document.querySelector('.board'); if (!board) return null; pieceEls = board.querySelectorAll('.piece'); }
            const boardRect = board.getBoundingClientRect();
            if (boardRect.width === 0) return null;
            const sqSize = boardRect.width / 8;
            const isFlipped = isBoardFlipped();
            const pieces = {};

            pieceEls.forEach(el => {
                const rect = el.getBoundingClientRect();
                if (rect.width === 0 || rect.height === 0) return;
                const cx = rect.left + rect.width / 2;
                const cy = rect.top + rect.height / 2;
                const col = Math.max(0, Math.min(7, Math.floor((cx - boardRect.left) / sqSize)));
                const row = Math.max(0, Math.min(7, Math.floor((cy - boardRect.top) / sqSize)));
                let file, rank;
                if (isFlipped) { file = 7 - col; rank = row; }
                else { file = col; rank = 7 - row; }
                let color, type = '';
                if (isLichess) {
                    const cls = el.className.split(' ');
                    color = cls.includes('white') ? 'w' : 'b';
                    if (cls.includes('pawn')) type = 'p'; else if (cls.includes('knight')) type = 'n';
                    else if (cls.includes('bishop')) type = 'b'; else if (cls.includes('rook')) type = 'r';
                    else if (cls.includes('queen')) type = 'q'; else if (cls.includes('king')) type = 'k';
                } else {
                    const cls = Array.from(el.classList);
                    color = cls.some(c => /^w[pnbrqk]$/.test(c)) ? 'w' : 'b';
                    if (cls.includes('wp') || cls.includes('bp')) type = 'p';
                    else if (cls.includes('wn') || cls.includes('bn')) type = 'n';
                    else if (cls.includes('wb') || cls.includes('bb')) type = 'b';
                    else if (cls.includes('wr') || cls.includes('br')) type = 'r';
                    else if (cls.includes('wq') || cls.includes('bq')) type = 'q';
                    else if (cls.includes('wk') || cls.includes('bk')) type = 'k';
                }
                if (!type) return;
                const pc = color === 'w' ? type.toUpperCase() : type;
                pieces[String.fromCharCode(97 + file) + (rank + 1)] = pc;
            });
            if (Object.keys(pieces).length === 0) return null;

            let fen = '';
            for (let r = 8; r >= 1; r--) {
                let empty = 0;
                for (let f = 1; f <= 8; f++) {
                    const piece = pieces[String.fromCharCode(96 + f) + r];
                    if (piece) { if (empty > 0) { fen += empty; empty = 0; } fen += piece; } else empty++;
                }
                if (empty > 0) fen += empty;
                if (r > 1) fen += '/';
            }

            let isWhiteTurn = true;
            const cBT = document.querySelector('.clock-bottom.clock-player-turn');
            const lBT = document.querySelector('.rclock-bottom.running');
            const cTT = document.querySelector('.clock-top.clock-player-turn');
            const lTT = document.querySelector('.rclock-top.running');
            if (cBT || lBT) isWhiteTurn = !isFlipped;
            else if (cTT || lTT) isWhiteTurn = isFlipped;
            else {
                const movesCount = isLichess ? document.querySelectorAll('kwdb, .tview2 move').length : document.querySelectorAll('.node').length;
                isWhiteTurn = (movesCount % 2 === 0);
            }

            let castling = '';
            if (pieces['e1'] === 'K') { if (pieces['h1'] === 'R') castling += 'K'; if (pieces['a1'] === 'R') castling += 'Q'; }
            if (pieces['e8'] === 'k') { if (pieces['h8'] === 'r') castling += 'k'; if (pieces['a8'] === 'r') castling += 'q'; }
            if (castling === '') castling = '-';

            return fen + (isWhiteTurn ? ' w ' : ' b ') + castling + ' - 0 1';
        } catch(e) { return null; }
    };

    const isMyTurn = (fen) => {
        if (!fen) return false;
        const side = fen.split(' ')[1];
        return (side === 'w') === isPlayingAsWhite();
    };

    const detectGameEnd = () => {
        if (gameEnded) return;
        try {
            const isLichess = window.location.hostname.includes('lichess');
            const resultEl = isLichess ? document.querySelector('.result, .game-result, .status') : document.querySelector('.game-over-modal-content, .game-result, .result-modal');
            if (resultEl && resultEl.innerText && /(wins|побед|draw|ничья|resign|сдач|time|время|checkmate|мат|stalemate|пат)/i.test(resultEl.innerText)) {
                gameEnded = true;
                onGameEnd();
            }
        } catch(e) {}
    };

    const onGameEnd = () => {
        setStatus('Партия завершена', 'ready');
        if (isPro() && settings.replayAfterGame && fenHistory.length > 4 && !replayRunning) runReplayAnalysis();
    };

    const runReplayAnalysis = async () => {
        if (replayRunning || !isPro()) return;
        replayRunning = true;
        const total = fenHistory.length;
        const results = [];
        setStatus(`Реплей 0/${total}`, 'thinking');
        for (let i = 0; i < total; i++) {
            setStatus(`Реплей ${i+1}/${total}`, 'thinking');
            const res = await analyzePosition(fenHistory[i], 'replay');
            if (res) results.push({ fen: fenHistory[i], pvs: res.pvs });
            await new Promise(r => setTimeout(r, 30));
        }
        let blunders = 0, mistakes = 0;
        for (let i = 1; i < results.length; i++) {
            const prev = results[i-1].pvs[0];
            const curr = results[i].pvs[0];
            if (!prev || !curr) continue;
            const sideAtMove = fenHistory[i-1].split(' ')[1];
            const mySide = (sideAtMove === 'w') === isPlayingAsWhite();
            const diff = mySide ? (prev.num - curr.num) : (curr.num - prev.num);
            if (diff < -2) blunders++;
            else if (diff < -1) mistakes++;
        }
        const accuracy = Math.max(0, 100 - blunders * 8 - mistakes * 3);
        replayReport = { total, blunders, mistakes, accuracy };
        replayRunning = false;
        setStatus(`Реплей: ${accuracy}% точность`, 'ready');
        renderReplayReport();
    };

    const injectStyles = () => {
        const style = document.createElement('style');
        style.textContent = `
            :root { --assist-accent: ${settings.arrowColor}; --threat-accent: ${settings.threatColor}; }
            #assist-menu { position: fixed; bottom: 20px; right: 20px; width: 320px; background: rgba(12, 12, 16, 0.92); backdrop-filter: blur(25px); -webkit-backdrop-filter: blur(25px); border: 1px solid rgba(255, 255, 255, 0.08); border-radius: 20px; color: #fff; font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif; z-index: 2147483647; padding: 20px; box-shadow: 0 25px 50px rgba(0, 0, 0, 0.8); opacity: 0; pointer-events: none; transform: translateY(20px) scale(0.95); transition: all 0.4s cubic-bezier(0.25, 0.8, 0.25, 1); cursor: default; }
            #assist-menu.show { opacity: 1; pointer-events: auto; transform: translateY(0) scale(1); }
            #assist-menu.collapsed { width: 200px; padding: 12px 16px; }
            #assist-menu.collapsed .collapsible { display: none; }
            #assist-menu.light { background: rgba(240, 240, 245, 0.95); color: #111; }
            .assist-header { display: flex; justify-content: space-between; align-items: center; margin-bottom: 12px; padding-bottom: 8px; border-bottom: 1px solid rgba(255,255,255,0.06); cursor: grab; }
            .assist-header:active { cursor: grabbing; }
            .assist-title { font-weight: 800; font-size: 16px; letter-spacing: 1.5px; display: flex; align-items: center; gap: 6px; }
            .assist-title span { color: var(--assist-accent); text-shadow: 0 0 12px var(--assist-accent); }
            .pro-badge { font-size: 8px; background: linear-gradient(135deg, #ff6b6b, #ffd93d); color: #000; padding: 2px 6px; border-radius: 4px; font-weight: 900; letter-spacing: 0.5px; }
            .pro-badge.trial { background: #44aaff; color: #fff; }
            .header-actions { display: flex; gap: 4px; }
            .header-btn { background: rgba(255,255,255,0.08); border: none; color: #fff; width: 22px; height: 22px; border-radius: 6px; cursor: pointer; font-size: 12px; font-weight: bold; display: flex; align-items: center; justify-content: center; }
            .turn-indicator { height: 4px; border-radius: 2px; margin-bottom: 10px; background: #444; position: relative; overflow: hidden; }
            .turn-indicator .fill { position: absolute; inset: 0; background: var(--assist-accent); transition: width 0.3s; width: 0%; }
            .turn-indicator.my-turn .fill { width: 100%; }
            .turn-indicator.their-turn .fill { width: 100%; background: #ff8888; opacity: 0.35; }
            .assist-status-box { display: flex; align-items: center; justify-content: center; gap: 8px; background: rgba(0,0,0,0.4); padding: 6px; border-radius: 10px; margin-bottom: 8px; border: 1px solid rgba(255,255,255,0.04); }
            .status-dot { width: 8px; height: 8px; border-radius: 50%; background: var(--assist-accent); box-shadow: 0 0 8px var(--assist-accent); }
            .status-dot.thinking { background: #ffaa00; box-shadow: 0 0 8px #ffaa00; animation: pulse 0.5s infinite alternate; }
            .status-dot.error { background: #ff4444; box-shadow: 0 0 8px #ff4444; }
            .status-dot.ready { background: #00ff88; box-shadow: 0 0 8px #00ff88; }
            @keyframes pulse { from { opacity: 0.5; transform: scale(0.8); } to { opacity: 1; transform: scale(1.2); } }
            .assist-status-text { font-size: 11px; font-weight: 600; color: #eee; }
            .eval-bar-container { width: 100%; height: 12px; background: #222; border-radius: 6px; margin-bottom: 4px; overflow: hidden; display: flex; border: 1px solid #444; }
            .eval-bar-white { height: 100%; background: #fff; transition: width 0.3s ease; }
            .eval-bar-black { height: 100%; background: #555; transition: width 0.3s ease; }
            .eval-text { font-size: 10px; color: #fff; text-align: center; margin-bottom: 3px; font-weight: bold; }
            .eval-human { font-size: 9px; color: #aaa; text-align: center; margin-bottom: 8px; font-style: italic; }
            .multipv-panel { margin-bottom: 10px; }
            .pv-line { display: flex; align-items: center; gap: 6px; padding: 5px 8px; margin-bottom: 3px; border-radius: 6px; background: rgba(255,255,255,0.04); font-size: 11px; cursor: pointer; }
            .pv-line.best { background: rgba(0,255,136,0.12); }
            .pv-line .pv-num { font-weight: bold; color: var(--assist-accent); min-width: 14px; }
            .pv-line .pv-move { font-weight: 600; color: #fff; }
            .pv-line .pv-eval { margin-left: auto; font-size: 10px; color: #aaa; }
            .training-box { display: none; background: rgba(255,255,255,0.05); border: 1px solid rgba(255,255,255,0.1); border-radius: 6px; padding: 8px; margin-bottom: 8px; font-size: 10px; color: #ddd; line-height: 1.4; max-height: 70px; overflow-y: auto; }
            .training-box.show { display: block; }
            .assist-row { display: flex; justify-content: space-between; align-items: center; margin-bottom: 7px; font-size: 11px; color: #bbb; font-weight: 500; }
            .assist-row.locked { opacity: 0.5; }
            .switch { position: relative; display: inline-block; width: 36px; height: 20px; }
            .switch input { opacity: 0; width: 0; height: 0; }
            .slider { position: absolute; cursor: pointer; top: 0; left: 0; right: 0; bottom: 0; background-color: rgba(255,255,255,0.1); transition: .4s; border-radius: 20px; }
            .slider:before { position: absolute; content: ""; height: 14px; width: 14px; left: 3px; bottom: 3px; background-color: white; transition: .4s; border-radius: 50%; }
            input:checked + .slider { background-color: var(--assist-accent); }
            input:checked + .slider:before { transform: translateX(16px); }
            input[type=range] { -webkit-appearance: none; width: 100%; background: transparent; margin-top: 3px; }
            input[type=range]::-webkit-slider-thumb { -webkit-appearance: none; height: 14px; width: 14px; border-radius: 50%; background: #fff; cursor: pointer; margin-top: -5px; box-shadow: 0 0 8px var(--assist-accent); }
            .assist-btn { display: block; width: 100%; padding: 8px; margin-top: 8px; background: var(--assist-accent); color: #000; border: none; border-radius: 10px; font-weight: 800; cursor: pointer; font-size: 11px; text-transform: uppercase; }
            .assist-btn.secondary { background: rgba(255,255,255,0.1); color: #fff; }
            .assist-btn.small { padding: 5px; font-size: 10px; }
            .assist-footer { font-size: 9px; color: #555; text-align: center; margin-top: 8px; }
            #assist-arrow line { filter: drop-shadow(0px 0px 5px var(--assist-accent)); }
            #assist-threat-arrow line { filter: drop-shadow(0px 0px 5px var(--threat-accent)); opacity: 0.85; }
            .heatmap-cell { position: absolute; background: rgba(255, 68, 68, 0.15); border: 2px solid rgba(255, 68, 68, 0.5); pointer-events: none; z-index: 9998; box-sizing: border-box; animation: heatPulse 1s infinite alternate; }
            @keyframes heatPulse { from { opacity: 0.4; } to { opacity: 0.8; } }
            #blunder-alert { position: fixed; top: 15%; left: 50%; transform: translateX(-50%); background: rgba(255, 0, 0, 0.92); color: white; padding: 15px 30px; border-radius: 10px; font-size: 22px; font-weight: bold; z-index: 2147483647; box-shadow: 0 0 30px rgba(255, 0, 0, 0.8); display: none; pointer-events: none; text-transform: uppercase; letter-spacing: 2px; text-align: center; }
            .license-banner { background: rgba(255, 68, 68, 0.15); border: 1px solid rgba(255, 68, 68, 0.4); border-radius: 8px; padding: 8px; margin-bottom: 10px; font-size: 10px; color: #ff8888; text-align: center; }
            .license-banner.trial { background: rgba(68, 170, 255, 0.15); border-color: rgba(68, 170, 255, 0.4); color: #88ccff; }
        `;
        document.head.appendChild(style);
    };

    const initAudio = () => { if (!audioCtx) { try { audioCtx = new (window.AudioContext || window.webkitAudioContext)(); } catch(e) {} } };
    document.addEventListener('click', initAudio, { once: true });
    document.addEventListener('keydown', initAudio, { once: true });

    const playSound = (freqStart, freqEnd, duration, type = 'sawtooth') => {
        if (!settings.soundEnabled || !audioCtx || audioCtx.state === 'suspended') return;
        const osc = audioCtx.createOscillator();
        const g = audioCtx.createGain();
        osc.type = type;
        osc.frequency.setValueAtTime(freqStart, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(freqEnd, audioCtx.currentTime + duration);
        g.gain.setValueAtTime(0.4, audioCtx.currentTime);
        g.gain.exponentialRampToValueAtTime(0.01, audioCtx.currentTime + duration);
        osc.connect(g); g.connect(audioCtx.destination);
        osc.start(); osc.stop(audioCtx.currentTime + duration);
    };

    const triggerBlunder = () => {
        const alertDiv = document.getElementById('blunder-alert');
        if (!alertDiv) return;
        playSound(200, 100, 0.4);
        alertDiv.innerText = 'BLUNDER!';
        alertDiv.style.display = 'block';
        alertDiv.style.animation = 'none'; alertDiv.offsetHeight;
        alertDiv.style.animation = 'pulse 0.5s 3';
        setTimeout(() => { alertDiv.style.display = 'none'; }, 2500);
    };

    const setStatus = (text, type) => {
        const dot = document.querySelector('.status-dot');
        const txt = document.getElementById('assist-status-text');
        if (txt) txt.innerText = text;
        if (dot) {
            dot.className = 'status-dot';
            if (type === 'thinking') dot.classList.add('thinking');
            if (type === 'error') dot.classList.add('error');
            if (type === 'ready') dot.classList.add('ready');
        }
    };

    const saveSettings = () => { try { localStorage.setItem('chess_assist_pro_v214', JSON.stringify(settings)); } catch(e) {} };

    const getBoardEl = () => {
        const isLichess = window.location.hostname.includes('lichess');
        return isLichess ? document.querySelector('cg-board')
            : (document.querySelector('chess-board') || document.querySelector('wc-chess-board') || document.querySelector('.board'));
    };

    const drawArrow = (uci, color, id = 'assist-arrow', width = 2, opacity = 1) => {
        if (!uci || uci.length < 4) return;
        const board = getBoardEl();
        if (!board) return;
        if (settings.streamMode) return;

        const key = `${id}|${uci}|${color}|${opacity}`;
        const existing = document.getElementById(id);
        if (existing && existing.isConnected && lastArrowDrawn[id] === key) return;
        existing?.remove();
        lastArrowDrawn[id] = key;

        const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
        svg.id = id;
        svg.setAttribute('viewBox', '0 0 100 100');
        svg.setAttribute('preserveAspectRatio', 'none');
        svg.style.cssText = `position:absolute;inset:0;width:100%;height:100%;pointer-events:none;z-index:9999;opacity:${opacity};`;

        const isFlipped = isBoardFlipped();
        const coords = (sq) => {
            const file = sq.charCodeAt(0) - 97; const rank = parseInt(sq[1], 10) - 1;
            if (isFlipped) return { x: (7 - file) * 12.5 + 6.25, y: rank * 12.5 + 6.25 };
            return { x: file * 12.5 + 6.25, y: (7 - rank) * 12.5 + 6.25 };
        };
        const a = coords(uci.slice(0, 2)); const b = coords(uci.slice(2, 4));
        const jA = jitterOffset(key + 'a'); const jB = jitterOffset(key + 'b');
        a.x += jA.x; a.y += jA.y; b.x += jB.x; b.y += jB.y;

        const defs = document.createElementNS('http://www.w3.org/2000/svg', 'defs');
        const marker = document.createElementNS('http://www.w3.org/2000/svg', 'marker');
        marker.setAttribute('id', id + '-head');
        marker.setAttribute('markerWidth', '4'); marker.setAttribute('markerHeight', '4');
        marker.setAttribute('refX', '2'); marker.setAttribute('refY', '2');
        marker.setAttribute('orient', 'auto');
        const poly = document.createElementNS('http://www.w3.org/2000/svg', 'polygon');
        poly.setAttribute('points', '0,0 4,2 0,4');
        poly.setAttribute('fill', color);
        marker.appendChild(poly); defs.appendChild(marker); svg.appendChild(defs);

        const line = document.createElementNS('http://www.w3.org/2000/svg', 'line');
        line.setAttribute('x1', a.x); line.setAttribute('y1', a.y);
        line.setAttribute('x2', b.x); line.setAttribute('y2', b.y);
        line.setAttribute('stroke', color);
        line.setAttribute('stroke-width', String(width));
        line.setAttribute('stroke-linecap', 'round');
        line.setAttribute('marker-end', `url(#${id}-head)`);
        svg.appendChild(line); board.appendChild(svg);
    };

    const clearHeatmap = () => document.querySelectorAll('.heatmap-cell').forEach(el => el.remove());
    const clearArrows = () => {
        document.getElementById('assist-arrow')?.remove();
        document.getElementById('assist-threat-arrow')?.remove();
        lastArrowDrawn = {};
        clearHeatmap();
    };

    const drawHeatmap = (squares) => {
        clearHeatmap();
        if (!settings.showThreats || settings.streamMode || !isPro()) return;
        const board = getBoardEl();
        if (!board) return;
        const boardRect = board.getBoundingClientRect();
        const sqSize = boardRect.width / 8;
        const isFlipped = isBoardFlipped();
        for (const sq of squares) {
            const file = sq.charCodeAt(0) - 97;
            const rank = parseInt(sq[1], 10) - 1;
            const col = isFlipped ? (7 - file) : file;
            const row = isFlipped ? rank : (7 - rank);
            const cell = document.createElement('div');
            cell.className = 'heatmap-cell';
            cell.style.left = (col * sqSize) + 'px';
            cell.style.top = (row * sqSize) + 'px';
            cell.style.width = sqSize + 'px';
            cell.style.height = sqSize + 'px';
            board.appendChild(cell);
        }
    };

    const renderMultiPV = (pvs) => {
        const panel = document.getElementById('multipv-panel');
        if (!panel) return;
        if (!isPro()) { panel.innerHTML = '<div style="font-size:10px;color:#666;text-align:center;padding:6px;">MultiPV — PRO</div>'; return; }
        if (!pvs || pvs.length === 0) { panel.innerHTML = ''; return; }
        panel.innerHTML = pvs.slice(0, settings.multiPv).map((pv, idx) => {
            const wr = evalToWinRate(pv.num);
            return `<div class="pv-line ${idx === 0 ? 'best' : ''}" data-move="${pv.firstMove}">
                <span class="pv-num">${idx + 1}</span>
                <span class="pv-move">${pv.firstMove}</span>
                <span class="pv-eval">${pv.evalStr} · ${wr}%</span>
            </div>`;
        }).join('');
        panel.querySelectorAll('.pv-line').forEach(line => {
            line.onclick = () => {
                const mv = line.getAttribute('data-move');
                if (mv && isGameActive()) drawArrow(mv, settings.arrowColor);
            };
        });
    };

    const updateEval = (evalStr) => {
        const barWhite = document.querySelector('.eval-bar-white');
        const barBlack = document.querySelector('.eval-bar-black');
        const text = document.getElementById('eval-text');
        const human = document.getElementById('eval-human');
        if (!barWhite || !text) return;
        evalStr = evalStr || '0.0';
        let percent = 50;
        if (evalStr.includes('M')) percent = evalStr.includes('-') ? 5 : 95;
        else {
            const s = parseFloat(evalStr);
            if (!isNaN(s)) { percent = 50 + (s * 5); percent = Math.max(5, Math.min(95, percent)); }
        }
        barWhite.style.width = percent + '%';
        barBlack.style.width = (100 - percent) + '%';
        const num = parseEvalToNumber(evalStr);
        text.innerText = evalStr + ' (' + evalToWinRate(num) + '%)';
        if (human) human.innerText = evalToHuman(num);
        lastEvalNumeric = num;
        currentEvalStr = evalStr;
    };

    const renderReplayReport = () => {
        if (!replayReport) return;
        const box = document.getElementById('replay-box');
        if (!box) return;
        box.classList.add('show');
        box.innerHTML = `<b>Реплей-анализ:</b><br>Точность: <b>${replayReport.accuracy}%</b><br>Зевков: ${replayReport.blunders} · Ошибок: ${replayReport.mistakes}<br>Ходов: ${replayReport.total}`;
    };

    const updateTrainingUI = (fen, pv) => {
        const box = document.getElementById('training-box');
        if (!box) return;
        if (settings.trainingMode && !settings.streamMode && pv && isPro()) {
            const firstMove = pv.moves[0];
            const from = firstMove.slice(0, 2), to = firstMove.slice(2, 4);
            const pc = getPieceAtSquare(fen, from);
            const pn = pc ? getPieceName(pc) : 'Фигура';
            box.classList.add('show');
            box.innerHTML = `<b>Ход:</b> ${pn} ${from} → ${to}` + (pv.moves.length > 1 ? `<br><b>План:</b> ${pv.moves.slice(0,3).join(' → ')}` : '');
        } else box.classList.remove('show');
    };

    const getOpponentName = () => {
        const isLichess = window.location.hostname.includes('lichess');
        if (isLichess) {
            const el = document.querySelector('.ruser-top .user-link') || document.querySelector('.ruser-top .username');
            if (el) return el.innerText.trim().replace(/^(GM|IM|FM|NM|CM|WGM|WIM|WFM|WCM)\s+/i, '');
        } else {
            const players = document.querySelectorAll('.player-component .user-tagline-username, .player-username');
            if (players.length >= 2) return isPlayingAsWhite() ? players[0].innerText.trim() : players[1].innerText.trim();
        }
        return null;
    };

    const fetchOpponentStats = (username) => {
        if (!username || !isPro()) return;
        const isLichess = window.location.hostname.includes('lichess');
        const cleanName = encodeURIComponent(username.replace(/\s+/g, '_'));
        const url = isLichess ? `https://lichess.org/api/user/${cleanName}` : `https://api.chess.com/pub/player/${cleanName}/stats`;
        GM_xmlhttpRequest({
            method: "GET", url, timeout: 3000,
            onload: (res) => {
                if (res.status === 200) {
                    const data = safeJson(res.responseText);
                    if (!data) { opponentStats = 'Ошибка'; return; }
                    let rating = 'N/A';
                    if (isLichess) rating = data.perfs?.blitz?.rating || data.perfs?.rapid?.rating || data.perfs?.bullet?.rating || 'N/A';
                    else rating = data.chess_blitz?.last?.rating || data.chess_rapid?.last?.rating || 'N/A';
                    opponentStats = `Рейтинг: <b>${rating}</b>`;
                } else if (res.status === 404) opponentStats = 'Скрыт';
                else opponentStats = 'Нет данных';
            },
            onerror: () => { opponentStats = 'Ошибка'; }
        });
    };

    const checkSpyMode = () => {
        if (!settings.spyMode || !isPro()) return;
        const now = Date.now();
        if (now - lastSpyCheck > 10000) {
            lastSpyCheck = now;
            const name = getOpponentName();
            if (name && name !== opponentName) { opponentName = name; fetchOpponentStats(name); }
        }
    };

    const pickSandbaggedMove = (pvs) => {
        if (!settings.sandbagging || pvs.length < 2 || !isPro()) return pvs[0];
        const myWhite = isPlayingAsWhite();
        const maxAdv = settings.sandbagMaxAdvantage;
        const adjusted = pvs.find(pv => {
            const s = myWhite ? pv.num : -pv.num;
            return s <= maxAdv && s >= maxAdv - 1.5;
        });
        return adjusted || pvs[0];
    };

    const getCoords = (board, sq, isFlipped) => {
        const file = sq.charCodeAt(0) - 97;
        const rank = parseInt(sq[1], 10) - 1;
        let x, y;
        if (isFlipped) { x = (7 - file); y = rank; }
        else { x = file; y = (7 - rank); }
        const rect = board.getBoundingClientRect();
        return { x: rect.left + (x * rect.width / 8) + (rect.width / 16), y: rect.top + (y * rect.height / 8) + (rect.height / 16) };
    };

    const fire = (el, type, x, y) => {
        if (!el) return;
        const ev = new MouseEvent(type, { bubbles: true, cancelable: true, clientX: x, clientY: y, buttons: (type === 'mousedown') ? 1 : 0 });
        el.dispatchEvent(ev);
    };
    const firePointer = (el, type, x, y) => {
        if (!el || !window.PointerEvent) return;
        const ev = new PointerEvent(type, { bubbles: true, cancelable: true, clientX: x, clientY: y, buttons: (type === 'pointerdown') ? 1 : 0, pointerId: 1, pointerType: 'mouse', isPrimary: true });
        el.dispatchEvent(ev);
    };

    const selectPromotion = (pieceName) => {
        const selectors = [`.promotion-choice .${pieceName}`, `.promotion-window .${pieceName}`, `[data-piece="${pieceName}"]`, `.promotion-menu piece.${pieceName}`, `chess-promotion .${pieceName}`, `.promotion-piece.${pieceName}`];
        for (const sel of selectors) {
            const el = document.querySelector(sel);
            if (el) {
                const r = el.getBoundingClientRect();
                if (r.width === 0) continue;
                const x = r.left + r.width / 2, y = r.top + r.height / 2;
                firePointer(el, 'pointerdown', x, y); fire(el, 'mousedown', x, y);
                firePointer(el, 'pointerup', x, y); fire(el, 'mouseup', x, y);
                fire(el, 'click', x, y);
                return;
            }
        }
    };

    const autoPlayMove = (uci) => {
        if (!settings.enabled || !settings.autoPlay || !isPro()) return;
        const board = getBoardEl();
        if (!board) return;
        const from = uci.slice(0, 2), to = uci.slice(2, 4);
        const promo = uci.length > 4 ? uci[4] : null;
        const isFlipped = isBoardFlipped();
        const start = getCoords(board, from, isFlipped);
        const end = getCoords(board, to, isFlipped);
        const panel = document.getElementById('assist-menu');
        if (panel) panel.style.pointerEvents = 'none';
        const elStart = document.elementFromPoint(start.x, start.y);
        const elEnd = document.elementFromPoint(end.x, end.y);
        if (panel) setTimeout(() => { panel.style.pointerEvents = 'auto'; }, 400);
        if (!elStart || !elEnd) return;
        firePointer(elStart, 'pointerdown', start.x, start.y);
        fire(elStart, 'mousedown', start.x, start.y);
        setTimeout(() => {
            firePointer(elEnd, 'pointermove', end.x, end.y);
            fire(elEnd, 'mousemove', end.x, end.y);
            setTimeout(() => {
                firePointer(elEnd, 'pointerup', end.x, end.y);
                fire(elEnd, 'mouseup', end.x, end.y);
                fire(elEnd, 'click', end.x, end.y);
                if (promo && PROMOTION_MAP[promo]) setTimeout(() => selectPromotion(PROMOTION_MAP[promo]), 150);
            }, 20);
        }, 50);
    };

    const executeMove = (uci, source, fen, isThreat = false) => {
        if (!isThreat && fen && !isMoveValid(fen, uci)) {
            console.warn(`[ASSIST] Невалидный ход ${uci} — пропуск`);
            return;
        }
        if (isThreat) { drawArrow(uci, settings.threatColor, 'assist-threat-arrow', 2, 0.85); return; }
        drawArrow(uci, settings.arrowColor);
        if (settings.autoPlay && isPro()) setTimeout(() => autoPlayMove(uci), 150);
    };

    const applySmartDelay = (callback, source) => {
        if (!settings.enabled) return;
        const delay = settings.smartDelay ? Math.floor(Math.random() * 300) + 100 : 0;
        if (delay === 0) { callback(); setStatus(`Готово (${source})`, 'ready'); return; }
        setTimeout(() => { if (settings.enabled) { callback(); setStatus(`Готово (${source})`, 'ready'); } }, delay);
    };

    const checkBlunderLogic = (newEvalStr) => {
        if (!settings.blunderAlert) { evalBeforeMyMove = null; return; }
        if (evalBeforeMyMove === null) { lastEvalNumeric = parseEvalToNumber(newEvalStr); return; }
        const newEval = parseEvalToNumber(newEvalStr);
        const isWhite = isPlayingAsWhite();
        let diff = newEval - evalBeforeMyMove;
        if (!isWhite) diff = -diff;
        if (diff < -settings.blunderThreshold && Math.abs(evalBeforeMyMove) < 90) triggerBlunder();
        lastEvalNumeric = newEval;
        evalBeforeMyMove = null;
    };

    const handleMyMove = async (fen) => {
        if (isAnalyzing || demoMode || !isGameActive()) return;
        isAnalyzing = true;
        analysisStartedAt = Date.now();
        setStatus('Анализ...', 'thinking');
        try {
            if (lastEvalNumeric !== null) evalBeforeMyMove = lastEvalNumeric;
            const res = await analyzePosition(fen, 'normal');
            if (!res || !res.pvs || res.pvs.length === 0) { setStatus('Нет ответа от движка', 'error'); return; }
            if (!isFenStillCurrent(fen, true)) { setStatus('Позиция изменилась', 'ready'); return; }
            currentPvs = res.pvs;
            currentBestMove = res.bestmove;
            const best = pickSandbaggedMove(res.pvs);
            currentEvalStr = best.evalStr;
            updateEval(best.evalStr);
            renderMultiPV(res.pvs);
            updateTrainingUI(fen, best);
            applySmartDelay(() => {
                if (!isFenStillCurrent(fen, true)) return;
                executeMove(best.firstMove, res.source, fen);
            }, res.source);
            checkThreatAfterMyMove(res.pvs);
        } catch(e) {
            console.warn('[ASSIST] handleMyMove err:', e);
            setStatus('Ошибка анализа', 'error');
        } finally {
            isAnalyzing = false;
            analysisStartedAt = 0;
        }
    };

    const handleOpponentMove = async (fen) => {
        if (demoMode || isAnalyzing || !isGameActive()) return;
        const panelEl = document.getElementById('turn-indicator');
        if (panelEl) { panelEl.classList.remove('my-turn'); panelEl.classList.add('their-turn'); }
        clearArrows();
        setStatus('Ход врага', 'ready');
        updateTrainingUI('', null);

        if (settings.showThreats && !isAnalyzing) {
            isAnalyzing = true;
            analysisStartedAt = Date.now();
            try {
                const res = await analyzePosition(fen, 'normal');
                if (!isFenStillCurrent(fen, false)) return;
                if (res && res.pvs && res.pvs.length > 0) {
                    const threat = res.pvs[0];
                    if (threat && threat.firstMove) {
                        drawArrow(threat.firstMove, settings.threatColor, 'assist-threat-arrow', 2, 0.85);
                        if (isPro()) {
                            const to = threat.firstMove.slice(2, 4);
                            const from = threat.firstMove.slice(0, 2);
                            const piece = getPieceAtSquare(fen, to);
                            if (piece && Math.abs(PIECE_VALUES[piece.toLowerCase()] || 0) >= 3) drawHeatmap([from, to]);
                        }
                    }
                    updateEval(res.pvs[0].evalStr);
                    renderMultiPV(res.pvs);
                }
            } catch(e) {}
            finally { isAnalyzing = false; analysisStartedAt = 0; }
        }

        if (settings.blunderAlert && evalBeforeMyMove !== null && !isAnalyzing) {
            isAnalyzing = true;
            analysisStartedAt = Date.now();
            try {
                const res = await analyzePosition(fen, 'blunder');
                if (res && res.pvs && res.pvs[0]) checkBlunderLogic(res.pvs[0].evalStr);
            } catch(e) {}
            finally { isAnalyzing = false; analysisStartedAt = 0; }
        }
    };

    const checkThreatAfterMyMove = (pvs) => {
        if (!settings.showThreats || !pvs || pvs.length < 1) return;
        const pv = pvs[0];
        if (!pv || !pv.moves || pv.moves.length < 2) return;
        const opponentReply = pv.moves[1];
        if (opponentReply && opponentReply.length >= 4) {
            setTimeout(() => {
                if (!isGameActive()) return;
                if (isMyTurn(lastProcessedFen) === false) {
                    drawArrow(opponentReply, settings.threatColor, 'assist-threat-arrow', 2, 0.7);
                }
            }, 600);
        }
    };

    const resetForRoute = () => {
        fenCache.clear(); lastProcessedFen = ''; lastEvalNumeric = null; evalBeforeMyMove = null;
        moveLog = []; fenHistory = []; gameEnded = false; timerWarningShown = false;
        currentPvs = []; currentBestMove = null; currentEvalStr = '0.0'; lastArrowDrawn = {};
        clearArrows(); renderMultiPV([]); updateTrainingUI('', null);
        const rb = document.getElementById('replay-box');
        if (rb) { rb.classList.remove('show'); rb.innerHTML = ''; }
        replayReport = null;
        setStatus('Ожидание партии', 'ready');
    };

    const onNoGame = () => {
        if (!inactiveCleared) {
            inactiveCleared = true;
            resetForRoute();
            setStatus('Нет активной партии', 'ready');
        }
    };

    const scheduleCheck = () => {
        if (moTimer) return;
        moTimer = setTimeout(() => { moTimer = null; checkBoard(); }, 40);
    };

    const setupObserver = () => {
        const board = getBoardEl();
        if (!board || board === observedBoard) return;
        if (mo) { try { mo.disconnect(); } catch(e) {} }
        observedBoard = board;
        try {
            mo = new MutationObserver(scheduleCheck);
            mo.observe(board, { childList: true, subtree: true, attributes: true, attributeFilter: ['class'] });
        } catch(e) { mo = null; }
    };

    const checkBoard = () => {
        if (!settings.enabled || demoMode) return;
        if (document.hidden) return;
        if (isAnalyzing && analysisStartedAt && Date.now() - analysisStartedAt > CONFIG.analysisWatchdog) {
            isAnalyzing = false; analysisStartedAt = 0;
            setStatus('Сброс зависшего анализа', 'error');
        }
        try {
            if (window.location.href !== lastHref) { lastHref = window.location.href; resetForRoute(); }
            if (!isGameActive()) { onNoGame(); return; }
            inactiveCleared = false;
            if (gameEnded) {
                const f = getFenFromBoard();
                if (f && f.startsWith(CONFIG.initialFenPrefix)) resetForRoute();
                return;
            }
            if (!isBoardPresent()) return;
            setupObserver();
            const fen = getFenFromBoard();
            if (!fen) return;

            if (fen.startsWith(CONFIG.initialFenPrefix) && lastEvalNumeric !== null) {
                fenCache.clear(); lastEvalNumeric = null; evalBeforeMyMove = null;
                lastProcessedFen = ''; moveLog = []; fenHistory = []; gameEnded = false;
                timerWarningShown = false; clearArrows(); renderMultiPV([]);
                setStatus('Новая партия', 'ready');
            }

            if (fen === lastProcessedFen) return;
            lastProcessedFen = fen;
            fenHistory.push(fen);
            if (fenHistory.length > 200) fenHistory.shift();

            const myTurn = isMyTurn(fen);
            const panelEl = document.getElementById('turn-indicator');
            if (panelEl) { panelEl.classList.toggle('my-turn', myTurn); panelEl.classList.toggle('their-turn', !myTurn); }

            if (settings.myMovesOnly && !myTurn) handleOpponentMove(fen);
            else if (myTurn) handleMyMove(fen);
            else if (!settings.myMovesOnly) handleOpponentMove(fen);
        } catch(e) { console.warn('[ASSIST] checkBoard err:', e); }
    };

    const exportSettings = () => {
        if (!isPro()) { setStatus('Экспорт — PRO', 'error'); return; }
        const blob = new Blob([JSON.stringify(settings, null, 2)], { type: 'application/json' });
        const url = URL.createObjectURL(blob);
        const a = document.createElement('a'); a.href = url; a.download = 'chess-assist-pro-settings.json';
        a.click(); setTimeout(() => URL.revokeObjectURL(url), 1000);
    };

    const importSettings = (file) => {
        if (!isPro()) { setStatus('Импорт — PRO', 'error'); return; }
        const reader = new FileReader();
        reader.onload = (e) => {
            try {
                const parsed = JSON.parse(e.target.result);
                settings = { ...settings, ...parsed };
                saveSettings(); refreshUIFromSettings();
                setStatus('Настройки импортированы', 'ready');
            } catch(err) { setStatus('Ошибка импорта', 'error'); }
        };
        reader.readAsText(file);
    };

    const refreshUIFromSettings = () => {
        const $ = (id) => document.getElementById(id);
        const bindChk = (id, val) => { if ($(id)) $(id).checked = val; };
        bindChk('set-enabled', settings.enabled);
        bindChk('set-autoplay', settings.autoPlay);
        bindChk('set-smart-delay', settings.smartDelay);
        bindChk('set-spy', settings.spyMode);
        bindChk('set-sandbag', settings.sandbagging);
        bindChk('set-blunder', settings.blunderAlert);
        bindChk('set-training', settings.trainingMode);
        bindChk('set-stream', settings.streamMode);
        bindChk('set-my-moves', settings.myMovesOnly);
        bindChk('set-threats', settings.showThreats);
        bindChk('set-jitter', settings.randomJitter);
        if ($('set-depth')) $('set-depth').value = settings.depth;
        if ($('val-depth')) $('val-depth').innerText = settings.depth;
        if ($('set-multipv')) $('set-multipv').value = settings.multiPv;
        if ($('val-multipv')) $('val-multipv').innerText = settings.multiPv;
        if ($('set-sandbag-max')) $('set-sandbag-max').value = settings.sandbagMaxAdvantage;
        if ($('val-sandbag-max')) $('val-sandbag-max').innerText = settings.sandbagMaxAdvantage.toFixed(1);
    };

    const createUI = () => {
        if (document.getElementById('assist-menu')) return;
        const panel = document.createElement('div');
        panel.id = 'assist-menu';
        const badgeClass = licenseStatus.source === 'trial' ? 'pro-badge trial' : 'pro-badge';
        const badgeText = licenseStatus.source === 'trial' ? `TRIAL ${licenseStatus.daysLeft}д` : 'PRO';

        panel.innerHTML = `
            <div class="assist-header" id="assist-drag-handle">
                <div class="assist-title"><span>ASSIST</span> <span class="${badgeClass}">${badgeText}</span></div>
                <div class="header-actions">
                    <button class="header-btn" id="btn-theme">◐</button>
                    <button class="header-btn" id="btn-collapse">—</button>
                </div>
            </div>
            ${!isPro() ? '<div class="license-banner">Триал истёк. Активируйте PRO для полного доступа.</div>' : ''}
            ${licenseStatus.source === 'trial' ? `<div class="license-banner trial">Триал: осталось ${licenseStatus.daysLeft} дн.</div>` : ''}
            <div class="turn-indicator" id="turn-indicator"><div class="fill"></div></div>
            <div class="assist-status-box">
                <div class="status-dot"></div>
                <div class="assist-status-text" id="assist-status-text">Ожидание...</div>
            </div>
            <div class="eval-bar-container">
                <div class="eval-bar-white" style="width:50%"></div>
                <div class="eval-bar-black" style="width:50%"></div>
            </div>
            <div class="eval-text" id="eval-text">0.0</div>
            <div class="eval-human" id="eval-human">равенство</div>
            <div class="multipv-panel collapsible" id="multipv-panel"></div>
            <div class="training-box collapsible" id="training-box"></div>
            <div class="training-box collapsible" id="replay-box"></div>
            <div class="collapsible">
                <div class="assist-row"><span>Подсказки</span><label class="switch"><input type="checkbox" id="set-enabled" ${settings.enabled?'checked':''}><span class="slider"></span></label></div>
                <div class="assist-row"><span>Мгновенная</span><label class="switch"><input type="checkbox" id="set-smart-delay" ${!settings.smartDelay?'checked':''}><span class="slider"></span></label></div>
                <div class="assist-row"><span>Только мои</span><label class="switch"><input type="checkbox" id="set-my-moves" ${settings.myMovesOnly?'checked':''}><span class="slider"></span></label></div>
                <div class="assist-row ${!isPro()?'locked':''}"><span>Авто-игра ${!isPro()?'🔒':''}</span><label class="switch"><input type="checkbox" id="set-autoplay" ${settings.autoPlay&&isPro()?'checked':''} ${!isPro()?'disabled':''}><span class="slider"></span></label></div>
                <div class="assist-row"><span>Стрелка угрозы</span><label class="switch"><input type="checkbox" id="set-threats" ${settings.showThreats?'checked':''}><span class="slider"></span></label></div>
                <div class="assist-row ${!isPro()?'locked':''}"><span>Spy Mode ${!isPro()?'🔒':''}</span><label class="switch"><input type="checkbox" id="set-spy" ${settings.spyMode&&isPro()?'checked':''} ${!isPro()?'disabled':''}><span class="slider"></span></label></div>
                <div class="assist-row ${!isPro()?'locked':''}"><span>Sandbagging ${!isPro()?'🔒':''}</span><label class="switch"><input type="checkbox" id="set-sandbag" ${settings.sandbagging&&isPro()?'checked':''} ${!isPro()?'disabled':''}><span class="slider"></span></label></div>
                <div class="assist-row"><span>Blunder Alert</span><label class="switch"><input type="checkbox" id="set-blunder" ${settings.blunderAlert?'checked':''}><span class="slider"></span></label></div>
                <div class="assist-row ${!isPro()?'locked':''}"><span>Обучение ${!isPro()?'🔒':''}</span><label class="switch"><input type="checkbox" id="set-training" ${settings.trainingMode&&isPro()?'checked':''} ${!isPro()?'disabled':''}><span class="slider"></span></label></div>
                <div class="assist-row"><span>Стример</span><label class="switch"><input type="checkbox" id="set-stream" ${settings.streamMode?'checked':''}><span class="slider"></span></label></div>
                <div class="assist-row"><span>Jitter</span><label class="switch"><input type="checkbox" id="set-jitter" ${settings.randomJitter?'checked':''}><span class="slider"></span></label></div>
                <div style="margin: 8px 0;">
                    <div style="font-size: 11px; color: #aaa; display: flex; justify-content: space-between;"><span>Глубина</span><span id="val-depth">${settings.depth}</span></div>
                    <input type="range" id="set-depth" min="8" max="20" value="${settings.depth}">
                </div>
                <div style="margin: 8px 0;">
                    <div style="font-size: 11px; color: #aaa; display: flex; justify-content: space-between;"><span>MultiPV</span><span id="val-multipv">${settings.multiPv}</span></div>
                    <input type="range" id="set-multipv" min="1" max="5" value="${settings.multiPv}" ${!isPro()?'disabled':''}>
                </div>
                <button id="btn-force" class="assist-btn">Анализировать</button>
                <button id="btn-export" class="assist-btn secondary small">Экспорт (PRO)</button>
                <input type="file" id="file-import" accept=".json" style="display:none">
                <button id="btn-import" class="assist-btn secondary small">Импорт (PRO)</button>
            </div>
            <div class="assist-footer">Alt+M · Shift+S · 1/2/3 · Space · A · H · B</div>
        `;
        document.body.appendChild(panel);

        const alertDiv = document.createElement('div');
        alertDiv.id = 'blunder-alert'; alertDiv.innerText = 'BLUNDER!';
        document.body.appendChild(alertDiv);

        if (Number.isFinite(Number(settings.panelLeft)) && Number.isFinite(Number(settings.panelTop))) {
            panel.style.left = settings.panelLeft + 'px';
            panel.style.top = settings.panelTop + 'px';
            panel.style.bottom = 'auto'; panel.style.right = 'auto';
        }
        if (settings.collapsed) panel.classList.add('collapsed');
        if (settings.theme === 'light') panel.classList.add('light');

        let isDragging = false, offsetX = 0, offsetY = 0;
        const handle = document.getElementById('assist-drag-handle');
        handle.onmousedown = (e) => {
            if (e.target.tagName === 'INPUT' || e.target.tagName === 'BUTTON') return;
            isDragging = true;
            offsetX = e.clientX - panel.getBoundingClientRect().left;
            offsetY = e.clientY - panel.getBoundingClientRect().top;
            panel.style.transition = 'none';
        };
        document.onmousemove = (e) => {
            if (!isDragging) return;
            const nl = Math.max(0, Math.min(window.innerWidth - panel.offsetWidth, e.clientX - offsetX));
            const nt = Math.max(0, Math.min(window.innerHeight - panel.offsetHeight, e.clientY - offsetY));
            panel.style.left = nl + 'px'; panel.style.top = nt + 'px';
            panel.style.bottom = 'auto'; panel.style.right = 'auto';
        };
        document.onmouseup = () => {
            if (isDragging) {
                const r = panel.getBoundingClientRect();
                settings.panelLeft = r.left; settings.panelTop = r.top;
                saveSettings();
            }
            isDragging = false;
            panel.style.transition = 'opacity 0.4s, transform 0.4s';
        };

        const $ = (id) => document.getElementById(id);
        $('btn-theme').onclick = () => { settings.theme = settings.theme === 'dark' ? 'light' : 'dark'; panel.classList.toggle('light', settings.theme === 'light'); saveSettings(); };
        $('btn-collapse').onclick = () => { settings.collapsed = !settings.collapsed; panel.classList.toggle('collapsed', settings.collapsed); saveSettings(); };
        $('set-enabled').onchange = (e) => { settings.enabled = e.target.checked; saveSettings(); };
        $('set-smart-delay').onchange = (e) => { settings.smartDelay = !e.target.checked; saveSettings(); };
        $('set-my-moves').onchange = (e) => { settings.myMovesOnly = e.target.checked; saveSettings(); };
        $('set-autoplay').onchange = (e) => { if (!requirePro('Авто-игра')) { e.target.checked = false; return; } settings.autoPlay = e.target.checked; saveSettings(); };
        $('set-threats').onchange = (e) => { settings.showThreats = e.target.checked; if (!settings.showThreats) clearHeatmap(); saveSettings(); };
        $('set-spy').onchange = (e) => { if (!requirePro('Spy Mode')) { e.target.checked = false; return; } settings.spyMode = e.target.checked; saveSettings(); };
        $('set-sandbag').onchange = (e) => { if (!requirePro('Sandbagging')) { e.target.checked = false; return; } settings.sandbagging = e.target.checked; saveSettings(); };
        $('set-blunder').onchange = (e) => { settings.blunderAlert = e.target.checked; saveSettings(); };
        $('set-training').onchange = (e) => { if (!requirePro('Обучение')) { e.target.checked = false; return; } settings.trainingMode = e.target.checked; saveSettings(); };
        $('set-stream').onchange = (e) => { settings.streamMode = e.target.checked; saveSettings(); };
        $('set-jitter').onchange = (e) => { settings.randomJitter = e.target.checked; saveSettings(); };
        $('set-depth').oninput = (e) => { settings.depth = parseInt(e.target.value, 10); $('val-depth').innerText = settings.depth; saveSettings(); };
        $('set-multipv').oninput = (e) => { if (!isPro()) return; settings.multiPv = parseInt(e.target.value, 10); $('val-multipv').innerText = settings.multiPv; saveSettings(); };
        $('btn-force').onclick = () => { lastProcessedFen = ''; checkBoard(); };
        $('btn-export').onclick = exportSettings;
        $('btn-import').onclick = () => $('file-import').click();
        $('file-import').onchange = (e) => { if (e.target.files[0]) importSettings(e.target.files[0]); };
    };

    window.addEventListener('keydown', (e) => {
        if (e.target.tagName === 'INPUT' || e.target.tagName === 'TEXTAREA') return;
        if (e.altKey && e.code === 'KeyM') document.getElementById('assist-menu')?.classList.toggle('show');
        else if (e.shiftKey && e.code === 'KeyS') { settings.streamMode = !settings.streamMode; document.getElementById('assist-menu')?.classList.toggle('show', !settings.streamMode); saveSettings(); }
        else if (e.code === 'Digit1' || e.code === 'Digit2' || e.code === 'Digit3') {
            if (!isPro()) return;
            const idx = parseInt(e.code.slice(-1), 10) - 1;
            const pv = currentPvs[idx];
            if (pv && pv.firstMove && isGameActive()) drawArrow(pv.firstMove, settings.arrowColor);
        }
        else if (e.code === 'Space') { e.preventDefault(); lastProcessedFen = ''; checkBoard(); }
        else if (e.code === 'KeyA') { if (!requirePro('Авто-игра')) return; settings.autoPlay = !settings.autoPlay; saveSettings(); }
        else if (e.code === 'KeyH') clearArrows();
        else if (e.code === 'KeyB') { settings.blunderAlert = !settings.blunderAlert; saveSettings(); }
    });

    const boot = () => {
        if (booted) return;
        booted = true;
        console.log('[ASSIST] UI booted v21.4', licenseStatus);
        injectStyles();
        createUI();
        initStockfish();
        refreshUIFromSettings();

        document.addEventListener('visibilitychange', () => {
            if (!document.hidden) { lastProcessedFen = ''; scheduleCheck(); }
        });

        setInterval(() => { checkBoard(); checkSpyMode(); detectGameEnd(); }, CONFIG.pollInterval);

        setTimeout(() => { if (!settings.streamMode) document.getElementById('assist-menu')?.classList.add('show'); }, 1000);
        setTimeout(() => { if (!settings.streamMode) document.getElementById('assist-menu')?.classList.remove('show'); }, 4000);
    };

    if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot, { once: true });
    else setTimeout(boot, 300);
    window.addEventListener('load', boot, { once: true });

})();
