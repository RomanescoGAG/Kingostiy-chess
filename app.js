const boardEl = document.querySelector('#board');
const statusEl = document.querySelector('#status');
const turnIndicator = document.querySelector('.turn-indicator');
const summonButton = document.querySelector('#summon');
const drawButton = document.querySelector('#offer-draw');
const resignButton = document.querySelector('#resign');
const ghostToggle = document.querySelector('#ghost-toggle');
const feedbackEl = document.querySelector('#feedback');
const FILES = 'abcdefgh';
let serial = 0;
let board = makeStartBoard();
let turn = 'w';
let selected = null;
let legal = [];
let summonMode = false;
let finished = false;
let winningColor = null;
let drawResult = false;
let resultType = null;
let resultLoser = null;
let remainingTime = {w:300000,b:300000};
let lastClockAt = Date.now();
let aiThinking = false;
let lastMove = null;
let lastMoveAnnotation = null;
let undoSnapshot = null;
let undoTap = null;
let undoBadgeSquare = null;
let forkDisplay = null;
let tacticMarker = null;
let ghostEnabled = false;
let ghostPieces = [];
let ghostThreats = [];
let ghostSerial = 0;
let selectedGhostId = null;
let moveCount = 0;
let capturedHistory = [];
let aftermathActive = false;
let aftermathPlayed = false;
let aftermathEffects = [];
let aftermathStage = 'idle';
let aftermathAudio = null;
const gameBgm = new Audio('audio/music/BGM.wav');
gameBgm.loop = true; gameBgm.volume = .2;
let bgmUnlocked = false;
function startGameBgm(){bgmUnlocked=true;if(!finished&&!aftermathActive)gameBgm.play().catch(()=>{});}
function stopGameBgm(){gameBgm.pause();gameBgm.currentTime=0;}
document.addEventListener('pointerdown',startGameBgm,{once:true});
function playTacticSound(type){const audio=new Audio('audio/sfx/'+type+'.wav');audio.volume=.65;audio.play().catch(()=>{});}
function playBoardMoveSound(captured){const audio=new Audio('audio/sfx/'+(captured?'capture':'move')+'.wav');audio.volume=.48;audio.play().catch(()=>{});}
function playGameEndSound(type,message=''){let sound=type;if(type==='draw')sound=message.toLowerCase().includes('legal moves')?'stalemate':'draw';const audio=new Audio('audio/sfx/'+sound+'.wav');audio.volume=.76;audio.play().catch(()=>{});}
const tacticImages={pin:'pin.webp',skewer:'skewer.webp',trap:'trapped.webp','tactical-defence':'tactical-defence.webp','checkmate-defence':'checkmate-defence.webp'};
const tacticValues={p:1,n:3,b:3,r:5,q:9,k:100};
function detectLineTacticOn(position,from,color,ep=enPassant,includeTrap=true){const [r,c]=from,p=position[r]?.[c];if(!p)return null;const enemy=color==='w'?'b':'w';const dirs=[[-1,0],[1,0],[0,-1],[0,1],[-1,-1],[-1,1],[1,-1],[1,1]];for(let i=0;i<dirs.length;i++){if(p.type==='r'&&i>=4||p.type==='b'&&i<4||p.type!=='r'&&p.type!=='b'&&p.type!=='q')continue;const [dr,dc]=dirs[i];let rr=r+dr,cc=c+dc,front=null;while(inside(rr,cc)){const piece=position[rr][cc];if(piece){if(piece.color===color)break;if(!front)front={piece,r:rr,c:cc};else{const a=tacticValues[front.piece.type]||0,b=tacticValues[piece.type]||0;if(a<b)return {type:'pin',r:front.r,c:front.c,ids:[front.piece.id,piece.id]};if(a>b)return {type:'skewer',r:front.r,c:front.c,ids:[front.piece.id,piece.id]};break;}}rr+=dr;cc+=dc;}}if(!includeTrap)return null;const moves=legalMovesFor(position,enemy,ep);for(let tr=0;tr<8;tr++)for(let tc=0;tc<8;tc++){const target=position[tr][tc];if(!target||target.color!==enemy||target.type==='k'||target.type==='p'||!pieceAttacksSquare(position,r,c,tr,tc,p))continue;const escapes=moves.filter(m=>m.from[0]===tr&&m.from[1]===tc);let safeEscape=false;for(const m of escapes){const after=cloneBoard(position);applyMove(after,m);if(!isAttacked(after,m.to[0],m.to[1],color)){safeEscape=true;break;}}if(!safeEscape)return {type:'trap',r:tr,c:tc,ids:[target.id]};}return null;}
function detectLineTactic(from,color){return detectLineTacticOn(board,from,color,enPassant);}
function detectTacticalThreats(position,attackerColor,ep=enPassant){const defender=attackerColor==='w'?'b':'w',threats=[],trapped=[];for(let r=0;r<8;r++)for(let c=0;c<8;c++){const attacker=position[r][c];if(!attacker||attacker.color!==attackerColor)continue;const targets=[];for(let rr=0;rr<8;rr++)for(let cc=0;cc<8;cc++){const target=position[rr][cc];if(target&&target.color===defender&&pieceAttacksSquare(position,r,c,rr,cc,attacker))targets.push({r:rr,c:cc,id:target.id});}if(targets.length>=2)threats.push({type:'fork',attackerId:attacker.id,ids:targets.map(x=>x.id).sort((a,b)=>a-b)});const line=detectLineTacticOn(position,[r,c],attackerColor,ep,false);if(line)threats.push({type:line.type,attackerId:attacker.id,ids:line.ids});for(const target of targets){const piece=position[target.r][target.c];if(piece.type!=='k'&&piece.type!=='p'&&!trapped.some(x=>x.id===piece.id))trapped.push({r:target.r,c:target.c,id:piece.id});}}if(trapped.length){const moves=legalMovesFor(position,defender,ep);for(const target of trapped){const options=moves.filter(m=>m.from[0]===target.r&&m.from[1]===target.c);let safe=false;for(const m of options){const after=cloneBoard(position);applyMove(after,m);if(!isAttacked(after,m.to[0],m.to[1],attackerColor)){safe=true;break;}}if(!safe){const piece=position[target.r][target.c];let attackerId=null;for(let r=0;r<8&&!attackerId;r++)for(let c=0;c<8&&!attackerId;c++){const p=position[r][c];if(p&&p.color===attackerColor&&pieceAttacksSquare(position,r,c,target.r,target.c,p)){attackerId=p.id;}}if(attackerId)threats.push({type:'trap',attackerId,ids:[target.id]});}}}return threats;}
function tacticThreatKey(threat){return threat.type+'|'+threat.attackerId+'|'+threat.ids.join(',');}
function detectDefensiveTactic(before,from,to,color,move){if(!before||!move)return null;if(inCheck(before,color)&&legalMovesFor(before,color,enPassant).length===1&&!inCheck(board,color))return {type:'checkmate-defence',r:to[0],c:to[1]};const enemy=color==='w'?'b':'w',nextEp=move.doublePawn?{r:(move.from[0]+move.to[0])/2,c:move.from[1]}:null,threatsBefore=detectTacticalThreats(before,enemy,enPassant);if(!threatsBefore.length)return null;const threatsAfter=new Set(detectTacticalThreats(board,enemy,nextEp).map(tacticThreatKey));const prevented=threatsBefore.find(threat=>!threatsAfter.has(tacticThreatKey(threat)));return prevented?{type:'tactical-defence',r:to[0],c:to[1]}:null;}
function tacticStillActive(marker){if(!marker||marker.type==='tactical-defence'||marker.type==='checkmate-defence')return false;const attacker=board[marker.fr]?.[marker.fc];if(!attacker||attacker.color!==marker.color)return false;const current=detectLineTactic([marker.fr,marker.fc],marker.color);return !!current&&current.type===marker.type&&current.r===marker.r&&current.c===marker.c;}
function announceTactic(from,color,before=null,move=null){const defense=move&&detectDefensiveTactic(before,move.from,move.to,color,move);if(defense){tacticMarker={...defense,fr:from[0],fc:from[1],color};return;}const tactic=detectLineTactic(from,color);if(tactic){tacticMarker={...tactic,fr:from[0],fc:from[1],color};playTacticSound(tactic.type);return;}if(!tacticStillActive(tacticMarker))tacticMarker=null;if(forkDisplay)playTacticSound('fork');}
let aftermathTimer = null;
let aftermathIntroTimer = null;
let journeyTimer = null;
let impactTimer = null;
let journeyActors = [];
let pawnCargoCount = 0;
let positionHistory = [];
let enPassant = null;
let shatterEffects = [];
let shatterSerial = 0;
let pendingRookQuote = false;
let backupQueenUsed = false;
let customPractice = null;
let aiTimer = null;
let blackSummonUsed = false;
let pendingCheckTaunt = false;
let lilyDndEnabled = Math.random() < 0.5;
const LILY_DIALOGUE = {
  captures: ['That one looked important. I’ll take it!', 'Ooh, a souvenir!', 'Thank you kindly!', 'You left that one unattended.'],
  quiet: ['Your move. I’ve got a good feeling about this.', 'Careful now, I’m thinking.', 'A little chess, a little chaos.', 'Let’s see what you do with that.'],
  summon: ['Backup has arrived!', 'Meet my new king. He’s very brave.', 'I called in a royal favor!'],
  taken: {
    pawn: ['A pawn? Rude. He had a family.', 'I’ll miss that little guy.', 'Okay, that one stings a tiny bit.'],
    knight: ['My knight! He was going places.', 'You caught my horse off guard!', 'That knight owed me a favor.'],
    bishop: ['My bishop! That was a sacred piece!', 'You’ve got a sharp eye.', 'Well, that was a holy mess.'],
    queen: ['My queen! This is a royal disaster!', 'You got my queen?! I need a moment.', 'I shall avenge her!'],
    rook: ['I’ve still got another rook… I think.', 'My rook! The castle was insured, right?', 'That tower was load-bearing!']
  }
};
function lilyLine(lines){return 'Lily: '+lines[Math.floor(Math.random()*lines.length)];}
function pieceSpeech(type,captured=false){const names={p:'pawn',n:'knight',b:'bishop',r:'rook',q:'queen',k:'king'},lines={p:'Forward is the only way!',n:'I took the scenic route.',b:'Diagonal is my style.',r:'Straight to the point.',q:'I have options.',k:'I have a royal hunch.'};return 'Lily’s '+(names[type]||'piece')+': '+(captured?'I may be gone, but I made my move!':lines[type]||'Your move!');}
function lilyPieceLoss(type){return lilyLine(LILY_DIALOGUE.taken[type]||LILY_DIALOGUE.quiet);}

function makePiece(type,color){return {type,color,id:++serial};}
function makeStartBoard(){
  const b=Array.from({length:8},()=>Array(8).fill(null));
  const back=['r','n','b','q','k','b','n','r'];
  for(let c=0;c<8;c++){b[0][c]=makePiece(back[c],'b');b[1][c]=makePiece('p','b');b[6][c]=makePiece('p','w');b[7][c]=makePiece(back[c],'w');}
  return b;
}
function inside(r,c){return r>=0&&r<8&&c>=0&&c<8;}
function cloneBoard(b){return b.map(row=>row.map(p=>p?{...p}:null));}
function squareName(r,c){return FILES[c]+(8-r);}
function pieceSVG(type){
  const vectors={
    p:'<circle class="main" cx="50" cy="31" r="17"/><path class="main" d="M35 52Q50 44 65 52L70 76H30Z"/><path class="detail" d="M29 79H71"/>',
    r:'<path class="main" d="M27 20H37V30H45V20H55V30H63V20H73V43L67 49V73L74 79H26L33 73V49L27 43Z"/><path class="detail" d="M38 51V68M50 51V68M62 51V68M27 83H73"/>',
    b:'<path class="main" d="M50 15L68 39L62 54L70 75H30L38 54L32 39Z"/><path class="cut" d="M42 36L62 24L60 32L43 43Z"/><path class="detail" d="M29 80H71"/>',
    q:'<path class="main" d="M25 35L34 47L40 27L50 43L61 25L67 47L76 35L68 68H32Z"/><circle class="main" cx="25" cy="29" r="5"/><circle class="main" cx="40" cy="20" r="5"/><circle class="main" cx="61" cy="18" r="5"/><circle class="main" cx="76" cy="29" r="5"/><path class="detail" d="M32 73H68M29 80H71"/>',
    n:'<path class="main" d="M27 76Q31 62 28 51Q27 38 42 27L44 15L54 22L66 21L77 31L70 38L75 46L66 51L62 69L72 76Z"/><path class="detail" d="M47 37L52 38M37 57Q48 53 57 60M28 80H74"/><path class="cut" d="M46 27L52 31L46 34Z"/>',
    k:'<path class="main" d="M28 45L36 36H64L72 45L66 54L71 74H29L34 54Z"/><path class="main" d="M46 11H54V22H64V30H54V37H46V30H36V22H46Z"/><path class="detail" d="M28 79H72"/>'
  };
  return '<svg viewBox="0 0 100 100" aria-hidden="true" xmlns="http://www.w3.org/2000/svg">'+vectors[type]+'</svg>';
}
function isAttacked(b,r,c,byColor){
  const pawnDir=byColor==='w'?-1:1;
  const pawnRow=r-pawnDir;
  for(const dc of [-1,1])if(inside(pawnRow,c+dc)){const p=b[pawnRow][c+dc];if(p&&p.color===byColor&&p.type==='p')return true;}
  const knightOffsets=[[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]];
  for(const [dr,dc] of knightOffsets){const rr=r+dr,cc=c+dc;if(inside(rr,cc)){const p=b[rr][cc];if(p&&p.color===byColor&&p.type==='n')return true;}}
  for(let dr=-1;dr<=1;dr++)for(let dc=-1;dc<=1;dc++){if(!dr&&!dc)continue;const rr=r+dr,cc=c+dc;if(inside(rr,cc)){const p=b[rr][cc];if(p&&p.color===byColor&&p.type==='k')return true;}}
  const dirs=[[-1,0],[1,0],[0,-1],[0,1],[-1,-1],[-1,1],[1,-1],[1,1]];
  for(let i=0;i<dirs.length;i++){const [dr,dc]=dirs[i];let rr=r+dr,cc=c+dc;while(inside(rr,cc)){const p=b[rr][cc];if(p){if(p.color===byColor&&(p.type==='q'||(i<4&&p.type==='r')||(i>=4&&p.type==='b')))return true;break;}rr+=dr;cc+=dc;}}
  return false;
}
function inCheck(b,color){for(let r=0;r<8;r++)for(let c=0;c<8;c++){const p=b[r][c];if(p&&p.color===color&&p.type==='k'&&isAttacked(b,r,c,color==='w'?'b':'w'))return true;}return false;}
function pieceAttacksSquare(b,fr,fc,tr,tc,pieceOverride=null){const p=pieceOverride||b[fr][fc];if(!p||(fr===tr&&fc===tc))return false;const dr=tr-fr,dc=tc-fc,ar=Math.abs(dr),ac=Math.abs(dc);if(p.type==='p')return dr===(p.color==='w'?-1:1)&&ac===1;if(p.type==='n')return(ar===2&&ac===1)||(ar===1&&ac===2);if(p.type==='k')return Math.max(ar,ac)===1;const diagonal=ar===ac,straight=dr===0||dc===0;if(!(p.type==='q'&&(diagonal||straight))&&!(p.type==='r'&&straight)&&!(p.type==='b'&&diagonal))return false;const sr=Math.sign(dr),sc=Math.sign(dc);let r=fr+sr,c=fc+sc;while(r!==tr||c!==tc){if(b[r][c])return false;r+=sr;c+=sc;}return true;}
function makeForkDisplay(b,from,color,pieceOverride=null){const targets=[];for(let r=0;r<8;r++)for(let c=0;c<8;c++){const p=b[r][c];if(p&&p.color!==color&&!(pieceOverride&&p.type==='k')&&pieceAttacksSquare(b,from[0],from[1],r,c,pieceOverride))targets.push([r,c]);}return targets.length>=2?{from:[...from],targets}:null;}
function refreshGhostThreats(now=Date.now()){if(!ghostEnabled){ghostThreats=[];return;}const next=[];for(const ghost of ghostPieces)for(let r=0;r<8;r++)for(let c=0;c<8;c++){const p=board[r][c];if(p&&p.type!=='k'&&p.color!==ghost.color&&((ghost.r===r&&ghost.c===c)||pieceAttacksSquare(board,ghost.r,ghost.c,r,c,ghost))){const old=ghostThreats.find(t=>t.ghostId===ghost.id&&t.pieceId===p.id);next.push({ghostId:ghost.id,pieceId:p.id,r,c,deadline:old?old.deadline:now+5000});}}ghostThreats=next;}
function recordCapturedPiece(piece,square){if(piece&&square)capturedHistory.push({type:piece.type,color:piece.color,r:square[0],c:square[1]});}
function beginAftermath(){if(!finished||winningColor===null||aftermathPlayed)return;forkDisplay=null;aftermathPlayed=true;aftermathActive=true;aftermathStage='trapdoors';aftermathEffects=capturedHistory.map((item,index)=>({...item,id:index,delay:Math.min(index*.025,.7),dx:(Math.random()-.5)*42,dy:-70-Math.random()*90}));feedbackEl.textContent=aftermathEffects.length?'Trapdoors open — dark matter stains the fallen pieces.':'Nothing was captured this game.';if(aftermathAudio){aftermathAudio.pause();aftermathAudio.currentTime=0;}stopGameBgm();aftermathAudio=new Audio('audio/music/ghost-ensemble.wav');aftermathAudio.loop=true;aftermathAudio.volume=.62;aftermathAudio.play().catch(()=>{feedbackEl.textContent='The ghosts are ready to play — tap the page to enable sound.';});render();if(aftermathIntroTimer)clearTimeout(aftermathIntroTimer);aftermathIntroTimer=window.setTimeout(()=>{aftermathStage='music';feedbackEl.textContent='The ghosts return with instruments. The survivors sing “If I Didn’t Have You.”';render();},3100);if(aftermathTimer)clearTimeout(aftermathTimer);aftermathTimer=window.setTimeout(()=>{aftermathActive=false;aftermathEffects=[];if(aftermathAudio){aftermathAudio.pause();aftermathAudio.currentTime=0;}beginSecretJourney();},303100);}
function createGhost(piece,square){if(!ghostEnabled||!piece)return;ghostPieces.push({id:++ghostSerial,type:piece.type,color:piece.color,r:square[0],c:square[1],hasMoved:!!piece.hasMoved});refreshGhostThreats(Date.now());}
function ghostLegalMoves(ghost){if(inCheck(board,ghost.color))return [];const out=[],add=(r,c)=>{if(!inside(r,c))return false;const p=board[r][c];if(p&&(p.color===ghost.color||p.type==='k'))return false;if(ghostPieces.some(g=>g.id!==ghost.id&&g.color===ghost.color&&g.r===r&&g.c===c))return false;out.push({from:[ghost.r,ghost.c],to:[r,c],ghostId:ghost.id});return !p;};const r=ghost.r,c=ghost.c;if(ghost.type==='p'){const d=ghost.color==='w'?-1:1;if(inside(r+d,c)&&!board[r+d][c]&&!ghostPieces.some(g=>g.id!==ghost.id&&g.color===ghost.color&&g.r===r+d&&g.c===c))add(r+d,c);for(const dc of [-1,1])if(inside(r+d,c+dc)&&board[r+d][c+dc]?.color!==ghost.color&&board[r+d][c+dc])add(r+d,c+dc);}else if(ghost.type==='n'){for(const [dr,dc] of [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]])add(r+dr,c+dc);}else if(ghost.type==='k'){for(let dr=-1;dr<=1;dr++)for(let dc=-1;dc<=1;dc++)if(dr||dc)add(r+dr,c+dc);}else{const dirs=[];if(ghost.type==='r'||ghost.type==='q')dirs.push([-1,0],[1,0],[0,-1],[0,1]);if(ghost.type==='b'||ghost.type==='q')dirs.push([-1,-1],[-1,1],[1,-1],[1,1]);for(const [dr,dc] of dirs){let rr=r+dr,cc=c+dc;while(inside(rr,cc)){if(!add(rr,cc))break;rr+=dr;cc+=dc;}}}return out;}
function playGhostMove(move,color){const ghost=ghostPieces.find(g=>g.id===move.ghostId);if(!ghost)return;if(color==='w')saveUndoSnapshot(move.from);ghost.r=move.to[0];ghost.c=move.to[1];if(ghost.type==='p'&&(ghost.r===0||ghost.r===7))ghost.type='q';lastMove={from:[...move.from],to:[...move.to]};lastMoveAnnotation=null;if(!tacticStillActive(tacticMarker))tacticMarker=null;forkDisplay=makeForkDisplay(board,move.to,color,ghost);selected=null;selectedGhostId=null;legal=[];moveCount++;refreshGhostThreats(Date.now());playBoardMoveSound(false);feedbackEl.textContent=color==='b'&&moveCount>=11?pieceSpeech(ghost.type,false):(color==='b'?'Lily’s ghost '+pieceLabel(ghost)+ ' drifts onward':'Your ghostly '+pieceLabel(ghost)+' moved');finishCustomPractice();advanceTurn();}
function updateGhostState(now){if(!ghostEnabled||!ghostPieces.length)return;refreshGhostThreats(now);const due=ghostThreats.filter(t=>t.deadline<=now);if(!due.length)return;let capturedAny=false,capturedLabels=[];for(const threat of due){const ghost=ghostPieces.find(g=>g.id===threat.ghostId),victim=board[threat.r][threat.c];if(!ghost||!victim||victim.type==='k'||victim.id!==threat.pieceId||victim.color===ghost.color||!(ghost.r===threat.r&&ghost.c===threat.c)&&!pieceAttacksSquare(board,ghost.r,ghost.c,threat.r,threat.c,ghost))continue;recordCapturedPiece(victim,[threat.r,threat.c]);board[threat.r][threat.c]=null;ghostPieces.push({id:++ghostSerial,type:victim.type,color:victim.color,r:threat.r,c:threat.c,hasMoved:!!victim.hasMoved});capturedLabels.push(pieceLabel(victim));capturedAny=true;if(victim.type==='k'&&kingCount(victim.color)===0){finishFor(ghost.color);break;}}if(capturedAny){refreshGhostThreats(now);if(!finished)feedbackEl.textContent='A ghost captured '+capturedLabels.join(' and ');render();updateHeader();}}
function ghostPresenceBadge(piece){if(!ghostEnabled||!ghostThreats.some(t=>t.pieceId===piece.id))return '';return '<span class="ghostly-presence-badge" aria-label="Ghostly presence"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 21V4l3-2 3 2v3l2-2 3 2v3l2-2 3 2v11l-3-2-3 2-3-2-3 2-4-2Z"/></svg></span>'; }
function pseudoMoves(b,r,c,ep=enPassant){
  const p=b[r][c];if(!p)return[];const out=[];const add=(rr,cc,extra={})=>{if(!inside(rr,cc))return;const target=b[rr][cc];if(target&&target.color===p.color)return;if(target&&target.type==='k')return;out.push({from:[r,c],to:[rr,cc],...extra});};
  if(p.type==='p'){
    const d=p.color==='w'?-1:1,start=p.color==='w'?6:1;
    if(inside(r+d,c)&&!b[r+d][c]){add(r+d,c);if(r===start&&!b[r+2*d][c])add(r+2*d,c,{doublePawn:true});}
    for(const dc of [-1,1]){const rr=r+d,cc=c+dc;if(inside(rr,cc)){if(b[rr][cc]&&b[rr][cc].color!==p.color&&b[rr][cc].type!=='k')add(rr,cc);else if(ep&&ep.r===rr&&ep.c===cc)add(rr,cc,{epCapture:true});}}
  }else if(p.type==='n'){
    for(const [dr,dc] of [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]])add(r+dr,c+dc);
  }else if(p.type==='k'){
    for(let dr=-1;dr<=1;dr++)for(let dc=-1;dc<=1;dc++)if(dr||dc)add(r+dr,c+dc);
    const home=p.color==='w'?7:0, enemy=p.color==='w'?'b':'w';
    if(r===home&&c===4&&!p.hasMoved&&!isAttacked(b,r,c,enemy)){
      const kingRook=b[home][7],queenRook=b[home][0];
      if(kingRook?.type==='r'&&kingRook.color===p.color&&!kingRook.hasMoved&&!b[home][5]&&!b[home][6]&&!isAttacked(b,home,5,enemy)&&!isAttacked(b,home,6,enemy))add(home,6,{castle:'k'});
      if(queenRook?.type==='r'&&queenRook.color===p.color&&!queenRook.hasMoved&&!b[home][1]&&!b[home][2]&&!b[home][3]&&!isAttacked(b,home,3,enemy)&&!isAttacked(b,home,2,enemy))add(home,2,{castle:'q'});
    }
  }else{
    const dirs=[];if(p.type==='r'||p.type==='q')dirs.push([-1,0],[1,0],[0,-1],[0,1]);if(p.type==='b'||p.type==='q')dirs.push([-1,-1],[-1,1],[1,-1],[1,1]);
    for(const [dr,dc] of dirs){let rr=r+dr,cc=c+dc;while(inside(rr,cc)){if(b[rr][cc]){if(b[rr][cc].color!==p.color&&b[rr][cc].type!=='k')add(rr,cc);break;}add(rr,cc);rr+=dr;cc+=dc;}}
  }
  return out;
}
function applyMove(b,m){const [fr,fc]=m.from,[tr,tc]=m.to;const p=b[fr][fc];b[tr][tc]=p;b[fr][fc]=null;if(m.epCapture)b[tr+(p.color==='w'?1:-1)][tc]=null;if(m.castle){const row=fr,rookFrom=m.castle==='k'?7:0,rookTo=m.castle==='k'?5:3;b[row][rookTo]=b[row][rookFrom];b[row][rookFrom]=null;b[row][rookTo].hasMoved=true;}p.hasMoved=true;if(p.type==='p'&&(tr===0||tr===7))p.type='q';}
function legalMovesFor(b,color,ep=enPassant){const result=[];for(let r=0;r<8;r++)for(let c=0;c<8;c++){const p=b[r][c];if(!p||p.color!==color)continue;for(const m of pseudoMoves(b,r,c,ep)){const test=cloneBoard(b);applyMove(test,m);if(!inCheck(test,color))result.push(m);}}return result;}
const VALUES={p:100,n:320,b:335,r:500,q:900,k:0};
function scorePosition(b){let score=0;for(let r=0;r<8;r++)for(let c=0;c<8;c++){const p=b[r][c];if(!p)continue;const sign=p.color==='b'?1:-1;const center=(3.5-Math.abs(3.5-r))+(3.5-Math.abs(3.5-c));let positional=0;if(p.type==='p')positional=(p.color==='b'?r:7-r)*7;else if(p.type==='n'||p.type==='b')positional=center*5;else if(p.type==='q')positional=center*2;score+=sign*(VALUES[p.type]+positional);}return score;}
function moveEval(b,m,color,ep){const next=cloneBoard(b);applyMove(next,m);const nextEp=m.doublePawn?{r:(m.from[0]+m.to[0])/2,c:m.from[1]}:null;return minimax(next,color==='w'?'b':'w',1,-Infinity,Infinity,nextEp);}
function isBookMove(b,m,color){const from=m.from.join(','),to=m.to.join(',');if(color==='w'){if(from==='6,4'&&to==='4,4'&&b[7][4]?.type==='k'&&b[1][4]?.type==='p')return true;if(from==='7,6'&&to==='5,5'&&b[4][4]?.color==='w'&&b[3][4]?.color==='b'&&b[0][1]?.type==='n')return true;if(from==='7,5'&&to==='4,2'&&b[5][5]?.type==='n'&&b[2][2]?.type==='n'&&b[3][4]?.type==='p')return true;}else{if(from==='1,4'&&to==='3,4'&&b[4][4]?.color==='w'&&b[6][4]?.type==='p')return true;if(from==='0,1'&&to==='2,2'&&b[5][5]?.type==='n'&&b[3][4]?.type==='p')return true;if(from==='0,5'&&to==='3,2'&&b[4][2]?.type==='b'&&b[2][2]?.type==='n'&&b[3][4]?.type==='p')return true;}return false;}
function positionSignature(b,side,ep){return side+'|'+b.map(row=>row.map(p=>p?p.color+p.type+(p.hasMoved?'1':'0'):'--').join(',')).join('/')+'|'+(ep?ep.r+','+ep.c:'-');}
function createsRepetition(b,m,color,ep){const next=cloneBoard(b);applyMove(next,m);const nextEp=m.doublePawn?{r:(m.from[0]+m.to[0])/2,c:m.from[1]}:null;const sig=positionSignature(next,color==='w'?'b':'w',nextEp);return positionHistory.filter(x=>x===sig).length>=2;}
function forcedMateAfterCheck(b,defender,attacker,ep){const replies=legalMovesFor(b,defender,ep);if(!replies.length)return false;for(const reply of replies){const afterReply=cloneBoard(b);applyMove(afterReply,reply);const replyEp=reply.doublePawn?{r:(reply.from[0]+reply.to[0])/2,c:reply.from[1]}:null;if(inCheck(afterReply,attacker)&&!legalMovesFor(afterReply,attacker,replyEp).length)return false;const attackMoves=legalMovesFor(afterReply,attacker,replyEp);let mateFound=false;for(const attack of attackMoves){const finalBoard=cloneBoard(afterReply);applyMove(finalBoard,attack);const finalEp=attack.doublePawn?{r:(attack.from[0]+attack.to[0])/2,c:attack.from[1]}:null;if(inCheck(finalBoard,defender)&&!legalMovesFor(finalBoard,defender,finalEp).length){mateFound=true;break;}}if(!mateFound)return false;}return true;}
function classifyMove(b,chosen,color,ep){if(isBookMove(b,chosen,color))return 'book';const options=legalMovesFor(b,color,ep);const forcedMove=options.length===1;const next=cloneBoard(b);applyMove(next,chosen);const enemy=color==='w'?'b':'w';const nextEp=chosen.doublePawn?{r:(chosen.from[0]+chosen.to[0])/2,c:chosen.from[1]}:null;if(createsRepetition(b,chosen,color,ep))return 'repetition';if(inCheck(b,color))return 'critical';const replies=legalMovesFor(next,enemy,nextEp);if(!replies.length&&inCheck(next,enemy))return 'critical';if(replies.length&&inCheck(next,enemy)&&forcedMateAfterCheck(next,enemy,color,nextEp))return 'forced-mate';if(forcedMove)return 'forced';const movedPiece=next[chosen.to[0]][chosen.to[1]];if(movedPiece&&isAttacked(next,chosen.to[0],chosen.to[1],enemy)&&!isAttacked(next,chosen.to[0],chosen.to[1],color))return 'gift';let beforeQueenThreat=false,afterQueenThreat=false;for(let r=0;r<8;r++)for(let c=0;c<8;c++){if(b[r][c]?.color===enemy&&b[r][c]?.type==='q'&&isAttacked(b,r,c,color))beforeQueenThreat=true;if(next[r][c]?.color===enemy&&next[r][c]?.type==='q'&&isAttacked(next,r,c,color))afterQueenThreat=true;}if(inCheck(next,enemy)||(!beforeQueenThreat&&afterQueenThreat))return 'threat';const target=b[chosen.to[0]][chosen.to[1]];if(target||chosen.epCapture||((b[chosen.from[0]][chosen.from[1]]?.type==='p')&&(chosen.to[0]===0||chosen.to[0]===7)))return 'sharp';if(options.length<2)return null;let best=color==='w'?Infinity:-Infinity,chosenValue=null,bestCount=0;for(const m of options){const value=moveEval(b,m,color,ep);if(m.from[0]===chosen.from[0]&&m.from[1]===chosen.from[1]&&m.to[0]===chosen.to[0]&&m.to[1]===chosen.to[1])chosenValue=value;if(color==='w'){if(value<best){best=value;bestCount=1;}else if(value===best)bestCount++;}else{if(value>best){best=value;bestCount=1;}else if(value===best)bestCount++;}}if(chosenValue===null)return null;const loss=color==='w'?chosenValue-best:best-chosenValue;const missesWin=color==='w'?(best<=-300&&chosenValue>-300):(best>=300&&chosenValue<300);if(missesWin)return 'miss-win';if(loss>=450)return 'blunder';if(loss>=180)return 'mistake';if(loss>=100)return 'miss';if(loss===0&&bestCount>1)return 'different-lines';if(loss===0)return 'best';if(loss<=30)return 'great';if(loss<60)return 'excellent';return 'good';}
function minimax(b,color,depth,alpha,beta,ep){const moves=legalMovesFor(b,color,ep);if(!moves.length)return inCheck(b,color)?(color==='b'?-50000:50000):0;if(depth===0)return scorePosition(b);if(color==='b'){let best=-Infinity;for(const m of moves){const next=cloneBoard(b);applyMove(next,m);const nextEp=m.doublePawn?{r:(m.from[0]+m.to[0])/2,c:m.from[1]}:null;best=Math.max(best,minimax(next,'w',depth-1,alpha,beta,nextEp));alpha=Math.max(alpha,best);if(beta<=alpha)break;}return best;}let best=Infinity;for(const m of moves){const next=cloneBoard(b);applyMove(next,m);const nextEp=m.doublePawn?{r:(m.from[0]+m.to[0])/2,c:m.from[1]}:null;best=Math.min(best,minimax(next,'b',depth-1,alpha,beta,nextEp));beta=Math.min(beta,best);if(beta<=alpha)break;}return best;}
function findItalianMove(moves){
  const find=(from,to)=>moves.find(m=>m.from[0]===from[0]&&m.from[1]===from[1]&&m.to[0]===to[0]&&m.to[1]===to[1]);
  // Italian Game: 1.e4 e5 2.Nf3 Nc6 3.Bc4 Bc5.
  if(board[4][4]?.color==='w'&&board[1][4]?.type==='p'&&board[1][4]?.color==='b'&&board[3][4]===null){const m=find([1,4],[3,4]);if(m)return m;}
  if(board[5][5]?.type==='n'&&board[5][5]?.color==='w'&&board[0][1]?.type==='n'&&board[0][1]?.color==='b'&&board[2][2]===null){const m=find([0,1],[2,2]);if(m)return m;}
  if(board[4][2]?.type==='b'&&board[4][2]?.color==='w'&&board[0][5]?.type==='b'&&board[0][5]?.color==='b'&&board[3][2]===null){const m=find([0,5],[3,2]);if(m)return m;}
  return null;
}
function chooseBlackMove(){const moves=legalMovesFor(board,'b',enPassant);if(!moves.length)return null;const opening=findItalianMove(moves);if(opening)return opening;if(Math.random()<0.78)return moves[Math.floor(Math.random()*moves.length)];let best=-Infinity,choices=[];for(const m of moves){const next=cloneBoard(board);applyMove(next,m);const nextEp=m.doublePawn?{r:(m.from[0]+m.to[0])/2,c:m.from[1]}:null;const value=minimax(next,'w',1,-Infinity,Infinity,nextEp);if(value>best){best=value;choices=[m];}else if(value===best)choices.push(m);}return choices[Math.floor(Math.random()*choices.length)]||null;}
function kingCount(color){let count=0;for(const row of board)for(const p of row)if(p&&p.color===color&&p.type==='k')count++;return count;}
function spawnBackupQueen(){if(backupQueenUsed)return null;const home=[],any=[];for(let r=0;r<8;r++)for(let c=0;c<8;c++)if(!board[r][c]){const spot=[r,c];any.push(spot);if(r>=4)home.push(spot);}const safe=spots=>spots.filter(([r,c])=>!isAttacked(board,r,c,'b'));const pool=safe(home).length?safe(home):(home.length?home:(safe(any).length?safe(any):any));if(!pool.length)return null;pool.sort((a,b)=>(Math.abs(a[0]-7)+Math.abs(a[1]-3))-(Math.abs(b[0]-7)+Math.abs(b[1]-3)));const [r,c]=pool[0];board[r][c]=makePiece('q','w');backupQueenUsed=true;return [r,c];}
function findBlackSummonSquare(){let best=null,bestScore=-Infinity;for(let r=0;r<8;r++)for(let c=0;c<8;c++){if(!canSummonAt(r,c))continue;const center=7-Math.abs(3.5-r)-Math.abs(3.5-c);let support=0;for(let rr=0;rr<8;rr++)for(let cc=0;cc<8;cc++)if(board[rr][cc]?.color==='b'&&Math.max(Math.abs(rr-r),Math.abs(cc-c))<=2)support++;const score=center+Math.random()*.2+support*.04;if(score>bestScore){bestScore=score;best=[r,c];}}return best;}
function makeBlackMove(){
  if(finished||turn!=='b')return;
  aiTimer=null;aiThinking=false;
  const legalBlack=legalMovesFor(board,'b',enPassant);
  const openingMove=findItalianMove(legalBlack);
  if(!openingMove&&!blackSummonUsed&&kingCount('b')<2&&!inCheck(board,'b')){
    const spot=findBlackSummonSquare();
    if(spot){
      board[spot[0]][spot[1]]=makePiece('k','b');blackSummonUsed=true;enPassant=null;lastMoveAnnotation=null;if(!tacticStillActive(tacticMarker))tacticMarker=null;lastMove={from:spot,to:spot};forkDisplay=makeForkDisplay(board,spot,'b');moveCount++;
      feedbackEl.textContent=moveCount>=11?pieceSpeech('k',false):(pendingCheckTaunt?'Lily: XD nice check':lilyLine(LILY_DIALOGUE.summon));
      pendingCheckTaunt=false;advanceTurn();return;
    }
  }
  const blackGhostMoves=ghostEnabled&&!inCheck(board,'b')?ghostPieces.filter(g=>g.color==='b').flatMap(ghostLegalMoves):[];
  if(blackGhostMoves.length&&(!legalBlack.length||Math.random()<0.3)){playGhostMove(blackGhostMoves[Math.floor(Math.random()*blackGhostMoves.length)],'b');return;}
  const move=openingMove||chooseBlackMove();
  if(!move){resolvePosition();render();updateHeader();return;}
  const capturedPiece=move.epCapture?{type:'p',color:'w'}:board[move.to[0]][move.to[1]];
  const captured=capturedPiece?pieceLabel(capturedPiece):null;
  const moved=board[move.from[0]][move.from[1]];
  const capturedAt=move.epCapture?[move.to[0]+(moved.color==='w'?1:-1),move.to[1]]:move.to;
  const beforeMove=cloneBoard(board);const moveAnnotation=classifyMove(board,move,'b',enPassant);
  lastMoveAnnotation=moveAnnotation?{type:moveAnnotation,to:[move.to[0],move.to[1]]}:null;
  applyMove(board,move);
  if(capturedPiece){recordCapturedPiece(capturedPiece,capturedAt);createGhost(capturedPiece,capturedAt);}
  const backupQueenSpawned=capturedPiece?.color==='w'&&capturedPiece.type==='q'?spawnBackupQueen():null;
  lastMove=move;forkDisplay=makeForkDisplay(board,move.to,'b');announceTactic(move.to,'b',beforeMove,move);playBoardMoveSound(!!capturedPiece);
  enPassant=move.doublePawn?{r:(move.from[0]+move.to[0])/2,c:move.from[1]}:null;
  moveCount++;
  if(moveCount>=11)feedbackEl.textContent=pieceSpeech(moved.type,!!captured);
  else if(pendingCheckTaunt)feedbackEl.textContent='Lily: XD nice check';
  else if(backupQueenSpawned)feedbackEl.textContent='Your backup queen has entered the board!';
  else if(pendingRookQuote)feedbackEl.textContent="Lily: I've Been Rooked!!!!";
  else if(captured)feedbackEl.textContent=lilyLine(LILY_DIALOGUE.captures);
  else if(moved.type==='p'&&(move.to[0]===0||move.to[0]===7))feedbackEl.textContent='Lily: I promoted a pawn!';
  else feedbackEl.textContent=lilyLine(LILY_DIALOGUE.quiet);
  pendingRookQuote=false;pendingCheckTaunt=false;advanceTurn();
}
const POM_VALUES={p:1,n:3,b:3,r:5,q:9,k:0};
function noPomRemains(){for(const row of board)for(const piece of row)if(piece&&POM_VALUES[piece.type]>0)return false;return true;}
function canSummonAt(r,c){if(board[r][c]||inCheck(board,turn))return false;if(noPomRemains()&&(r===0||r===7))return false;return !isAttacked(board,r,c,turn==='w'?'b':'w');}
function updateMaterialScore(){let white=0,black=0;for(const row of board)for(const piece of row)if(piece)(piece.color==='w'?white+=POM_VALUES[piece.type]:black+=POM_VALUES[piece.type]);document.querySelector('#white-pom').textContent=white;document.querySelector('#black-pom').textContent=black;const diff=white-black,edge=document.querySelector('#pom-edge');edge.textContent=diff===0?'EVEN':(diff>0?'YOU +'+diff:'LILY +'+Math.abs(diff));edge.classList.toggle('you-ahead',diff>0);edge.classList.toggle('lily-ahead',diff<0);document.querySelector('.material-score').setAttribute('aria-label','Points of material: You '+white+', Lily '+black);}
function annotationBadge(type){switch(type){case 'forced-mate':return '<span class="annotation-badge forced-mate-badge" aria-label="Forced checkmate">→→</span>';case 'forced':return '<span class="annotation-badge forced-badge" aria-label="Forced move">→</span>';case 'different-lines':return '<span class="annotation-badge different-lines-badge" aria-label="Different lines">Y</span>';case 'repetition':return '<span class="annotation-badge repetition-badge" aria-label="Repetition">↕</span>';case 'critical':return '<span class="annotation-badge critical-badge" aria-label="Critical"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M13 2 5 13h6l-1 9 9-13h-6l2-7z"/></svg></span>';case 'sharp':return '<span class="annotation-badge sharp-badge" aria-label="Sharp"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="m12 2-5 7h3v9h4V9h3zM10 18h4v4h-4z"/></svg></span>';case 'threat':return '<span class="annotation-badge threat-badge" aria-label="Threat"><svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="8"/><circle cx="12" cy="12" r="4"/><path d="M12 1v4m0 14v4M1 12h4m14 0h4"/></svg></span>';case 'gift':return '<span class="annotation-badge gift-badge" aria-label="Gift"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M3 10h18v11H3zM2 6h20v4H2zM12 6v15M12 6C9 6 6 5 6 3c0-1 1-2 2-2 2 0 4 5 4 5Zm0 0c3 0 6-1 6-3 0-1-1-2-2-2-2 0-4 5-4 5Z"/></svg></span>';case 'undo':return '<span class="undo-badge" aria-label="Move undone">↶</span>';case 'miss':return '<span class="miss-badge" aria-label="Miss">×</span>';case 'miss-win':return '<span class="miss-win-badge" aria-label="Missed win">−</span>';case 'book':return '<span class="book-badge" aria-label="Book move"><img src="book.png" alt="" aria-hidden="true"></span>';case 'blunder':return '<span class="blunder-badge" aria-label="Blunder">??</span>';case 'mistake':return '<span class="mistake-badge" aria-label="Mistake">?</span>';case 'inaccuracy':return '<span class="inaccuracy-badge" aria-label="Inaccuracy">?!</span>';case 'brilliant':return '<span class="brilliant-badge" aria-label="Brilliant move">!!</span>';case 'great':return '<span class="great-badge" aria-label="Great move">!</span>';case 'best':return '<span class="best-badge" aria-label="Best move">★</span>';case 'excellent':return '<span class="excellent-badge" aria-label="Excellent move"><span class="thumbs-up">👍</span></span>';case 'good':return '<span class="good-badge" aria-label="Good move">✓</span>';default:return '';}}
function render(){
  updateMaterialScore();
  boardEl.innerHTML='';
  for(let r=0;r<8;r++)for(let c=0;c<8;c++){
    const sq=document.createElement('button');sq.type='button';sq.disabled=finished||aiThinking;sq.className='square '+((r+c)%2===0?'light':'dark');sq.dataset.r=r;sq.dataset.c=c;sq.setAttribute('role','gridcell');sq.setAttribute('aria-label',squareName(r,c)+(board[r][c]?' '+pieceLabel(board[r][c]):''));
    if(lastMove&&([lastMove.from,lastMove.to].some(([rr,cc])=>rr===r&&cc===c)))sq.classList.add('last-move');
    if(selected&&selected[0]===r&&selected[1]===c||selectedGhostId&&ghostPieces.some(g=>g.id===selectedGhostId&&g.r===r&&g.c===c))sq.classList.add('selected');
    const isLegal=legal.some(m=>m.to[0]===r&&m.to[1]===c);
    if(isLegal)sq.classList.add('legal');if(board[r][c]&&isLegal)sq.classList.add('has-piece');
    if(summonMode&&canSummonAt(r,c))sq.classList.add('summon-spot');
    if(c===0){const coord=document.createElement('span');coord.className='coordinates';coord.textContent=8-r;sq.appendChild(coord);}
    if(r===7){const coord=document.createElement('span');coord.className='coordinates';coord.style.left='auto';coord.style.right='4px';coord.textContent=FILES[c];sq.appendChild(coord);}
    if(ghostEnabled)for(const ghost of ghostPieces)if(ghost.r===r&&ghost.c===c){const g=document.createElement('span');g.className='piece ghost-piece '+(ghost.color==='w'?'white-piece':'black-piece');g.setAttribute('aria-hidden','true');g.innerHTML=pieceSVG(ghost.type)+'<span class="ghost-tail"></span>'+(undoBadgeSquare&&undoBadgeSquare[0]===r&&undoBadgeSquare[1]===c?'<span class="undo-badge" aria-label="Move undone">↶</span>':'');sq.appendChild(g);}
    const p=board[r][c];if(p){
      const el=document.createElement('span');
      const cracked=p.type==='k'&&inCheck(board,p.color);
      const annotation=lastMoveAnnotation&&lastMoveAnnotation.to[0]===r&&lastMoveAnnotation.to[1]===c?lastMoveAnnotation.type:null;
      el.className='piece '+(p.color==='w'?'white-piece':'black-piece')+(cracked?' king-in-check':'');
      const moveMarker=annotationBadge(annotation);
      const resultBadge=resultBadgeMarkup(p);const marker=resultBadge||(finished&&p.type==='k'&&p.color===winningColor?'<span class="you-win-badge" aria-label="You win badge"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M3 18 2 7l5 5 5-9 5 9 5-5-1 11H3zm1 2h16v-1H4v1z"/></svg></span>':moveMarker);const tacticBadge=tacticMarker&&tacticMarker.r===r&&tacticMarker.c===c?'<span class="tactic-mark '+tacticMarker.type+'-mark" aria-label="'+tacticMarker.type+' tactic"><img src="uploads/'+(tacticImages[tacticMarker.type]||'trapped.webp')+'" alt=""></span>':'';
      el.innerHTML=pieceSVG(p.type)+(cracked?'<svg class="crack-overlay" viewBox="0 0 100 100" aria-hidden="true"><path d="M42 40 47 47 42 54 50 59 44 70M54 45 51 52 59 58 54 66"/></svg>':'')+marker+ghostPresenceBadge(p)+tacticBadge;
      if(annotation)sq.setAttribute('aria-label',squareName(r,c)+' '+pieceLabel(p)+' — '+annotation);
      sq.appendChild(el);
    }
    if(undoBadgeSquare&&undoBadgeSquare[0]===r&&undoBadgeSquare[1]===c&&!board[r][c]){const undo=document.createElement('span');undo.className='undo-badge square-undo-badge';undo.setAttribute('aria-label','Move undone');undo.textContent='↶';sq.appendChild(undo);}
    const effect=shatterEffects.find(item=>item.r===r&&item.c===c);
    if(effect){
      const burst=document.createElement('span');
      burst.className='shatter-effect '+(effect.piece.color==='w'?'white-piece':'black-piece');
      burst.setAttribute('aria-hidden','true');
      burst.innerHTML=Array.from({length:6},()=>'<span class="shard">'+pieceSVG('k')+'</span>').join('')+'<span class="shatter-badge '+(effect.piece.color==='w'?'mated-white':'mated-black')+(effect.badge==='📞'?' phone-call-badge':'')+'" aria-label="'+(effect.badge==='📞'?'Phone Call ending':'Mated king')+'">'+(effect.badge||'#')+'</span>';
      sq.appendChild(burst);
    }
    sq.addEventListener('click',onSquareClick);boardEl.appendChild(sq);
  }
  if(forkDisplay){const [fr,fc]=forkDisplay.from;for(const [tr,tc] of forkDisplay.targets){const dx=tc-fc,dy=tr-fr,distance=Math.hypot(dx,dy);const link=document.createElement('span');link.className='fork-link';link.setAttribute('aria-hidden','true');const linkWidth=distance*12.5*.18,linkHeight=distance*12.5;link.style.left=((fc+.5)/8*100)+'%';link.style.top=((fr+.5)/8*100)+'%';link.style.width=linkWidth+'%';link.style.height=linkHeight+'%';link.style.marginLeft=(-linkWidth/2)+'%';link.style.marginTop=(-linkHeight)+'%';link.style.setProperty('--fork-angle',(Math.atan2(dy,dx)*180/Math.PI+90)+'deg');const img=document.createElement('img');img.src='uploads/Fork.webp';img.alt='';link.appendChild(img);boardEl.appendChild(link);}}
  if(aftermathActive){const seen=new Set();for(const item of aftermathEffects){const key=item.r+','+item.c;if(seen.has(key))continue;seen.add(key);const door=document.createElement('span');door.className='aftermath-door';door.style.left=((item.c+.5)/8*100)+'%';door.style.top=((item.r+.5)/8*100)+'%';door.style.setProperty('--door-delay',item.delay+'s');door.innerHTML='<span class="trapdoor-hole"></span><span class="dark-matter"></span><span class="trapdoor-lid"></span>';boardEl.appendChild(door);}for(const item of aftermathEffects){const piece=document.createElement('span');piece.className='aftermath-piece '+(item.color==='w'?'white-piece':'black-piece');piece.style.left=((item.c+.5)/8*100)+'%';piece.style.top=((item.r+.5)/8*100)+'%';piece.style.setProperty('--after-delay',item.delay+'s');piece.style.setProperty('--fly-x',item.dx+'px');piece.style.setProperty('--fly-y',item.dy+'px');piece.innerHTML=pieceSVG(item.type);piece.setAttribute('aria-hidden','true');boardEl.appendChild(piece);}}
  if(aftermathStage==='music'){const song=document.createElement('div');song.className='aftermath-song';song.innerHTML='<span class="song-note">♪</span><span>If I Didn’t Have You</span><span class="song-note">♫</span>';song.setAttribute('aria-label','The remaining chess pieces sing If I Didn’t Have You');boardEl.appendChild(song);const orchestra=document.createElement('div');orchestra.className='ghost-orchestra';const instruments=['🎸','🎷','🎹','🥁','🎺','🎻'];aftermathEffects.forEach((item,index)=>{const musician=document.createElement('span');musician.className='ghost-musician';musician.style.left=(8+((index*19)%84))+'%';musician.style.top=(12+((index*31)%70))+'%';musician.style.setProperty('--ghost-delay',(index*.13)+'s');musician.innerHTML='<span class="piece ghost-piece ghost-musician-piece '+(item.color==='w'?'white-piece':'black-piece')+'">'+pieceSVG(item.type)+'<span class="ghost-tail"></span></span><span class="ghost-instrument">'+instruments[index%instruments.length]+'</span>';musician.setAttribute('aria-hidden','true');orchestra.appendChild(musician);});boardEl.appendChild(orchestra);boardEl.querySelectorAll('.square .piece').forEach(piece=>piece.classList.add('singing-piece'));}
  syncSecretJourney();
  ghostToggle.setAttribute('aria-pressed',String(ghostEnabled));document.querySelector('#ghost-state').textContent=ghostEnabled?'On':'Off';ghostToggle.classList.toggle('active',ghostEnabled);summonButton.classList.toggle('active',summonMode);summonButton.setAttribute('aria-pressed',String(summonMode));document.querySelector('#summon-label').textContent=noPomRemains()?'Summon pawn':'Summon king';
  summonButton.disabled=finished||aiThinking;const aftermathReady=finished&&winningColor!==null&&!aftermathPlayed;drawButton.disabled=aftermathReady?false:(finished||aiThinking||turn!=='w');drawButton.textContent=finished&&winningColor!==null?'Aftermath':'Offer draw';drawButton.classList.toggle('aftermath-button',finished&&winningColor!==null);resignButton.disabled=finished||aiThinking||turn!=='w';
  if(window.kingosity3DState)window.dispatchEvent(new CustomEvent('kingosity:3d-update',{detail:window.kingosity3DState()}));
}
function beginSecretJourney(){
  journeyActors=[];const live=[];for(let r=0;r<8;r++)for(let c=0;c<8;c++){const p=board[r][c];if(p)live.push({type:p.type,color:p.color});}
  const pawns=live.filter(p=>p.type==='p');journeyActors=live.filter(p=>p.type!=='p');pawnCargoCount=pawns.length;
  if(!journeyActors.length&&pawns.length){journeyActors=[pawns.pop()];pawnCargoCount=pawns.length;}
  
  boardEl.classList.add('journey-departed');document.querySelector('.play-area').classList.add('secret-layout');aftermathStage='journey';feedbackEl.textContent='A passage opens beside the board. The pieces follow it to Secret’s castle.';render();
  if(journeyTimer)clearTimeout(journeyTimer);journeyTimer=window.setTimeout(()=>{if(aftermathStage==='journey'){aftermathStage='eraser';feedbackEl.textContent='Secret’s rook hurls the dark-matter Eraser into the passageway.';render();if(impactTimer)clearTimeout(impactTimer);impactTimer=window.setTimeout(()=>{if(aftermathStage==='eraser'){aftermathStage='consumed';feedbackEl.textContent='Secret’s Eraser eats the pieces and the chessboard.';document.querySelector('.play-area').classList.add('erasure-impact');const scene=document.querySelector('.secret-journey-scene');if(scene)scene.classList.add('eraser-impact');render();}},3550);}},2500);
}
function syncSecretJourney(){
  const playArea=document.querySelector('.play-area');let scene=playArea.querySelector('.secret-journey-scene');
  if(aftermathStage!=='journey'&&aftermathStage!=='eraser'&&aftermathStage!=='consumed'){if(scene)scene.remove();playArea.classList.remove('secret-layout');return;}
  if(!scene){scene=document.createElement('div');scene.className='secret-journey-scene';playArea.appendChild(scene);}
  const actors=journeyActors.map((piece,index)=>{const passengers=index===0&&pawnCargoCount?'<span class="pawn-cargo" aria-label="'+pawnCargoCount+' pawns being carried">'+Array.from({length:Math.min(pawnCargoCount,8)},()=>'<i>'+pieceSVG('p')+'</i>').join('')+(pawnCargoCount>8?'<b>+'+(pawnCargoCount-8)+'</b>':'')+'</span>':'';const color=piece.color==='w'?'white-piece':'black-piece';return '<span class="journey-actor '+color+'" style="--walk-delay:'+(index*.11)+'s;--walk-left:'+(31+(index%5)*4.4)+'%;--walk-top:'+(58+Math.floor(index/5)*9)+'%">'+pieceSVG(piece.type)+passengers+'</span>';}).join('');
  const grid=Array.from({length:256},(_,index)=>'<i class="castle-square '+((Math.floor(index/16)+index%16)%2?'dark':'light')+'"></i>').join('');
  const major=['r','n','b','q','b','n','r'].map((type,index)=>'<span class="secret-board-piece secret-worker" style="left:'+((1+index*2)*6.25+3.125)+'%;top:84.375%">'+pieceSVG(type)+'</span>').join('');
  const pawns=Array.from({length:16},(_,index)=>'<span class="secret-board-piece secret-worker pawn-worker" style="left:'+((index+.5)*6.25)+'%;top:90.625%">'+pieceSVG('p')+'</span>').join('');
  const king='<span class="secret-board-piece secret-king" style="left:46.875%;top:15.625%">'+pieceSVG('k')+'</span>';
  scene.classList.toggle('eraser-impact',aftermathStage==='consumed');
  scene.innerHTML='<div class="path-glow"></div><div class="portal-open"><i></i><b>PASSAGE</b></div><div class="journey-label"><strong>SECRET</strong><span>hidden AI · peaceful court</span></div><div class="secret-castle"><div class="castle-towers"><i></i><i></i><i></i></div><div class="castle-wall"><div class="castle-name">SECRET’S CASTLE · 16 × 16</div><div class="secret-work-board" role="img" aria-label="Secret’s castle work floor, a 16 by 16 chessboard">'+grid+'<div class="secret-workers">'+major+pawns+king+'</div></div><div class="castle-gate"></div></div></div><div class="journey-procession">'+actors+'</div><div class="neutral-note">The gray pieces are castle workers.<br>They will not attack you.</div><div class="rook-launch">'+pieceSVG('r')+'<span>ROOK</span></div>'+((aftermathStage==='eraser'||aftermathStage==='consumed')?'<div class="secret-eraser '+(aftermathStage==='consumed'?'landed':'')+'" role="img" aria-label="Secret’s dark matter Eraser"></div><div class="eraser-label">SECRET’S ERASER</div>':'')+'<div class="journey-note">The pawns ride with a randomly chosen piece.</div>';
}

function pieceLabel(p){return ({p:'pawn',r:'rook',n:'knight',b:'bishop',q:'queen',k:'king'})[p.type];}
function updateHeader(){
  const name=turn==='w'?'White':'Lily';
  turnIndicator.classList.toggle('black-turn',turn==='b');
  if(finished)return;
  const ms=Math.max(0,remainingTime[turn]);const clock=Math.floor(ms/60000)+':'+String(Math.floor(ms%60000/1000)).padStart(2,'0');
  statusEl.textContent=(aiThinking?'Lily · thinking…':name+(inCheck(board,turn)?' · in check':'')+' to move')+' · '+clock;
}
function resultBadgeMarkup(piece){if(piece.type!=='k')return '';const className='shatter-badge '+(piece.color==='w'?'mated-white':'mated-black');if(drawResult)return '<span class="'+className+' draw-result-badge" aria-label="Draw: half point">½</span>';if(piece.color!==resultLoser)return '';if(resultType==='phone-call')return '<span class="'+className+' result-symbol phone-call-badge" aria-label="Phone Call ending">📞</span>';if(resultType==='resign')return '<span class="'+className+' result-symbol" aria-label="Resigned"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6 3v18M7 4h11l-4 4 4 4H7"/></svg></span>';if(resultType==='timeout')return '<span class="'+className+' result-symbol" aria-label="Timeout"><svg class="clock-symbol" viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="8.5"/><path d="M12 7v5l3 2"/></svg></span>';return ''; }
function finishSpecial(type,loser=null,message=null){if(finished)return;finished=true;stopGameBgm();playGameEndSound(type,message||'');resultType=type;resultLoser=loser;drawResult=type==='draw';winningColor=type==='draw'?null:(loser==='w'?'b':'w');statusEl.textContent=type==='draw'?'Draw':nameFor(winningColor)+(type==='timeout'?' wins on time':type==='phone-call'?' wins by phone call':' wins by resignation');feedbackEl.textContent=message||(type==='draw'?'Lily agrees to a draw.':(type==='timeout'?nameFor(loser)+" ran out of time":nameFor(loser)+" resigns"));render();updateHeader();}
function secretPhoneCall(){if(finished)return;const kings=[];for(let r=0;r<8;r++)for(let c=0;c<8;c++)if(board[r][c]?.color==='b'&&board[r][c]?.type==='k')kings.push([r,c]);triggerShatter(kings,'📞');for(const [r,c] of kings)board[r][c]=null;finishSpecial('phone-call','b','Secret called Lily. Phone Call ending — Lily loses the game.');}
function updateClock(now=Date.now()){if(finished){lastClockAt=now;return;}updateGhostState(now);if(finished){lastClockAt=now;return;}const elapsed=Math.max(0,now-lastClockAt);lastClockAt=now;remainingTime[turn]=Math.max(0,remainingTime[turn]-elapsed);if(remainingTime[turn]===0){finishSpecial('timeout',turn);return;}updateHeader();}
function saveUndoSnapshot(origin){undoSnapshot={board:cloneBoard(board),turn,enPassant:enPassant?{...enPassant}:null,lastMove:lastMove?{from:[...lastMove.from],to:[...lastMove.to]}:null,lastMoveAnnotation:lastMoveAnnotation?{type:lastMoveAnnotation.type,to:[...lastMoveAnnotation.to]}:null,tacticMarker:tacticMarker?{...tacticMarker}:null,backupQueenUsed,blackSummonUsed,ghostPieces:ghostPieces.map(g=>({...g})),ghostThreats:ghostThreats.map(t=>({...t})),capturedHistory:capturedHistory.map(c=>({...c})),moveCount,positionHistory:[...positionHistory],forkDisplay:forkDisplay?{from:[...forkDisplay.from],targets:forkDisplay.targets.map(x=>[...x])}:null,origin:[...origin]};undoBadgeSquare=null;undoTap=null;}
function undoLastTurn(){if(!undoSnapshot||finished)return;updateClock();if(finished)return;if(aiTimer)clearTimeout(aiTimer);aiTimer=null;aiThinking=false;const snap=undoSnapshot;board=cloneBoard(snap.board);turn=snap.turn;enPassant=snap.enPassant?{...snap.enPassant}:null;backupQueenUsed=snap.backupQueenUsed;blackSummonUsed=snap.blackSummonUsed;ghostPieces=ghostEnabled?snap.ghostPieces.map(g=>({...g})):[];ghostThreats=ghostEnabled?snap.ghostThreats.map(t=>({...t})):[];capturedHistory=snap.capturedHistory.map(c=>({...c}));moveCount=snap.moveCount;positionHistory=[...snap.positionHistory];forkDisplay=snap.forkDisplay?{from:[...snap.forkDisplay.from],targets:snap.forkDisplay.targets.map(x=>[...x])}:null;undoBadgeSquare=[...snap.origin];lastMove={from:[...snap.origin],to:[...snap.origin]};lastMoveAnnotation={type:'undo',to:[...snap.origin]};tacticMarker=snap.tacticMarker?{...snap.tacticMarker}:null;undoSnapshot=null;undoTap=null;selected=null;selectedGhostId=null;legal=[];summonMode=false;pendingRookQuote=false;pendingCheckTaunt=false;lastClockAt=Date.now();feedbackEl.textContent='Move undone.';render();updateHeader();}
function detectUndoTap(r,c){if(!undoSnapshot||!lastMove){undoTap=null;return false;}const p=board[r][c]||ghostPieces.find(g=>g.r===r&&g.c===c);if(!p||lastMove.to[0]!==r||lastMove.to[1]!==c){undoTap=null;return false;}const now=Date.now();if(undoTap&&undoTap.id===p.id&&now-undoTap.time<450){undoLastTurn();return true;}undoTap={id:p.id,time:now};return false;}
function onSquareClick(e){
  const r=+e.currentTarget.dataset.r,c=+e.currentTarget.dataset.c;
  if(detectUndoTap(r,c))return;
  if(finished||aiThinking||turn!=='w')return;
  if(summonMode){if(canSummonAt(r,c)){saveUndoSnapshot([r,c]);const summonedType=noPomRemains()?'p':'k';board[r][c]=makePiece(summonedType,turn);if(!tacticStillActive(tacticMarker))tacticMarker=null;forkDisplay=makeForkDisplay(board,[r,c],turn);moveCount++;enPassant=null;summonMode=false;selected=null;selectedGhostId=null;legal=[];lastMoveAnnotation=null;lastMove={from:[r,c],to:[r,c]};feedbackEl.textContent=summonedType==='p'?'A pawn joined your side':'A '+nameFor(turn)+' king joined your side';finishCustomPractice();advanceTurn();}return;}
  if(selectedGhostId){const ghostMove=legal.find(m=>m.to[0]===r&&m.to[1]===c);if(ghostMove){playGhostMove(ghostMove,'w');return;}const otherGhost=ghostEnabled&&ghostPieces.find(g=>g.color===turn&&g.r===r&&g.c===c);if(otherGhost){selectedGhostId=otherGhost.id;selected=null;legal=ghostLegalMoves(otherGhost);render();return;}selectedGhostId=null;selected=null;legal=[];}
  if(selected){const m=legal.find(x=>x.to[0]===r&&x.to[1]===c);if(m){saveUndoSnapshot(m.from);const beforeMove=cloneBoard(board);const capturedPiece=m.epCapture?{type:'p',color:'b'}:board[r][c];const moved=board[m.from[0]][m.from[1]];const capturedAt=m.epCapture?[r+(moved.color==='w'?1:-1),c]:[r,c];if(capturedPiece?.color==='b'&&capturedPiece.type==='r'){feedbackEl.textContent="Lily: I've Been Rooked!!!!";pendingRookQuote=true;}else if(capturedPiece?.color==='b'){feedbackEl.textContent=lilyPieceLoss(capturedPiece.type);}else{feedbackEl.textContent=moved.type==='p'&&(r===0||r===7)?'Pawn promoted to queen':'';}const moveAnnotation=classifyMove(board,m,turn,enPassant);lastMoveAnnotation=moveAnnotation?{type:moveAnnotation,to:[m.to[0],m.to[1]]}:null;applyMove(board,m);if(capturedPiece){recordCapturedPiece(capturedPiece,capturedAt);createGhost(capturedPiece,capturedAt);}moveCount++;if(moveCount>=11&&capturedPiece?.color==='b')feedbackEl.textContent=pieceSpeech(capturedPiece.type,true);lastMove=m;forkDisplay=makeForkDisplay(board,m.to,turn);announceTactic(m.to,turn,beforeMove,m);playBoardMoveSound(!!capturedPiece);enPassant=m.doublePawn?{r:(m.from[0]+m.to[0])/2,c:m.from[1]}:null;selected=null;selectedGhostId=null;legal=[];pendingCheckTaunt=kingCount('b')>0&&inCheck(board,'b');if(pendingCheckTaunt)feedbackEl.textContent='Lily: XD nice check';finishCustomPractice();advanceTurn();return;}}
  const ownGhost=ghostEnabled&&ghostPieces.find(g=>g.color===turn&&g.r===r&&g.c===c);
  if(ownGhost){selectedGhostId=ownGhost.id;selected=null;legal=ghostLegalMoves(ownGhost);}
  else{selectedGhostId=null;const p=board[r][c];if(p&&p.color===turn){selected=[r,c];legal=legalMovesFor(board,turn).filter(m=>m.from[0]===r&&m.from[1]===c);}else{selected=null;legal=[];}}
  render();
}
function nameFor(color){return color==='w'?'White':'Lily';}
function finishCustomPractice(){if(!customPractice)return;customPractice.moves++;const task=customPractice;const banner=document.querySelector('#custom-task');if(task.moves>=5){customPractice=null;banner.hidden=true;feedbackEl.textContent='Lily: Nice practice! Lesson complete.';window.dispatchEvent(new CustomEvent('kingosity:lesson-practiced',{detail:{key:task.key}}));return;}banner.textContent='CUSTOM MATCH · '+task.title+' — '+task.prompt+' · '+task.moves+'/5 moves';feedbackEl.textContent=pendingCheckTaunt?'Lily: XD nice check — '+task.moves+'/5 practice moves':'Lily: '+task.moves+' of 5 practice moves. Keep going!';}
function advanceTurn(){updateClock();if(finished)return;if(turn==='b'&&Math.random()<0.1){if(lilyDndEnabled){feedbackEl.textContent="Secret tried calling, but Lily's phone is permanently on Do Not Disturb. The call can't get through.";}else{secretPhoneCall();return;}}turn=turn==='w'?'b':'w';lastClockAt=Date.now();selected=null;selectedGhostId=null;legal=[];summonMode=false;resolvePosition();if(!finished&&ghostEnabled)refreshGhostThreats(Date.now());if(!finished)positionHistory.push(positionSignature(board,turn,enPassant));render();updateHeader();if(turn==='b'&&!finished){aiThinking=true;render();updateHeader();aiTimer=window.setTimeout(makeBlackMove,450);}}
function triggerShatter(kings,badge='#'){
  const ids=[];
  for(const [r,c] of kings){
    recordCapturedPiece(board[r][c],[r,c]);
    const effect={id:++shatterSerial,r,c,piece:{...board[r][c]},badge};
    shatterEffects.push(effect);ids.push(effect.id);
  }
  setTimeout(()=>{
    shatterEffects=shatterEffects.filter(effect=>!ids.includes(effect.id));
    render();
  },760);
}
function finishFor(color){finished=true;stopGameBgm();playGameEndSound('checkmate');drawResult=false;resultType='mate';resultLoser=color==='w'?'b':'w';winningColor=color;statusEl.textContent=nameFor(color)+' wins';feedbackEl.textContent='All '+nameFor(color==='w'?'b':'w')+' kings have been eliminated';}
function resolvePosition(){
  if(legalMovesFor(board,turn).length||(ghostEnabled&&!inCheck(board,turn)&&ghostPieces.some(g=>g.color===turn&&ghostLegalMoves(g).length)))return;
  if(inCheck(board,turn)){
    const doomed=[];for(let r=0;r<8;r++)for(let c=0;c<8;c++){const p=board[r][c];if(p&&p.color===turn&&p.type==='k'&&isAttacked(board,r,c,turn==='w'?'b':'w'))doomed.push([r,c]);}
    triggerShatter(doomed);for(const [r,c] of doomed)board[r][c]=null;
    if(kingCount(turn)===0){finishFor(turn==='w'?'b':'w');return;}
    feedbackEl.textContent=doomed.length===1?nameFor(turn)+"'s checkmated king shattered":nameFor(turn)+"'s checkmated kings shattered";
    if(legalMovesFor(board,turn).length)return;
  }
  let demoted=0;for(let r=0;r<8;r++)for(let c=0;c<8;c++){const p=board[r][c];if(p&&p.color===turn&&p.type==='k'){p.type='p';demoted++;}}
  if(demoted){feedbackEl.textContent=demoted===1?nameFor(turn)+"'s stalemated king was demoted to a pawn":nameFor(turn)+"'s stalemated kings were demoted to pawns";if(!legalMovesFor(board,turn).length)finishSpecial('draw',null,'Stalemate — no legal moves');}
  else finishSpecial('draw',null,'No legal moves');
}
resignButton.addEventListener('click',()=>{if(finished||aiThinking||turn!=='w')return;updateClock();if(!finished)finishSpecial('resign','w');});
ghostToggle.addEventListener('click',()=>{ghostEnabled=!ghostEnabled;if(!ghostEnabled){ghostPieces=[];ghostThreats=[];}else refreshGhostThreats(Date.now());ghostToggle.setAttribute('aria-pressed',String(ghostEnabled));document.querySelector('#ghost-state').textContent=ghostEnabled?'On':'Off';ghostToggle.classList.toggle('active',ghostEnabled);render();});
summonButton.addEventListener('click',()=>{if(finished)return;summonMode=!summonMode;selected=null;legal=[];feedbackEl.textContent=summonMode?'Choose an empty, safe square to summon a '+(noPomRemains()?'pawn':'king'):' ';render();});
drawButton.addEventListener('click',()=>{if(finished&&winningColor!==null){beginAftermath();return;}if(finished||aiThinking||turn!=='w')return;updateClock();if(finished)return;if(Math.random()<0.5){finishSpecial('draw');}else{feedbackEl.textContent='Lily declines the draw.';}});
window.addEventListener('kingosity:start-custom-match',event=>{if(aiTimer)clearTimeout(aiTimer);aiTimer=null;board=makeStartBoard();turn='w';selected=null;legal=[];summonMode=false;finished=false;winningColor=null;drawResult=false;resultType=null;resultLoser=null;undoSnapshot=null;undoTap=null;undoBadgeSquare=null;forkDisplay=null;ghostPieces=[];ghostThreats=[];selectedGhostId=null;tacticMarker=null;moveCount=0;capturedHistory=[];aftermathActive=false;aftermathPlayed=false;aftermathStage='idle';aftermathEffects=[];journeyActors=[];pawnCargoCount=0;boardEl.classList.remove('journey-departed');document.querySelector('.play-area').classList.remove('secret-layout','erasure-impact');if(aftermathTimer)clearTimeout(aftermathTimer);aftermathTimer=null;if(aftermathIntroTimer)clearTimeout(aftermathIntroTimer);aftermathIntroTimer=null;if(journeyTimer)clearTimeout(journeyTimer);journeyTimer=null;if(impactTimer)clearTimeout(impactTimer);impactTimer=null;if(aftermathAudio){aftermathAudio.pause();aftermathAudio.currentTime=0;}if(bgmUnlocked){gameBgm.currentTime=0;gameBgm.play().catch(()=>{});}remainingTime={w:300000,b:300000};lastClockAt=Date.now();aiThinking=false;lastMove=null;lastMoveAnnotation=null;enPassant=null;shatterEffects=[];pendingRookQuote=false;pendingCheckTaunt=false;backupQueenUsed=false;blackSummonUsed=false;lilyDndEnabled=Math.random()<0.5;positionHistory=[positionSignature(board,turn,enPassant)];customPractice={...event.detail,moves:0};const banner=document.querySelector('#custom-task');banner.hidden=false;banner.textContent='CUSTOM MATCH · '+customPractice.title+' — '+customPractice.prompt+' · 0/5 moves';feedbackEl.textContent='Play five moves to complete this lesson.';render();updateHeader();});
window.kingosity3DState=()=>({board:cloneBoard(board),selected:selected?[...selected]:null,legal:legal.map(m=>({to:[...m.to]})),lastMoveAnnotation:lastMoveAnnotation?{type:lastMoveAnnotation.type,to:[...lastMoveAnnotation.to]}:null,tacticMarker:tacticMarker?{...tacticMarker}:null,forkDisplay:forkDisplay?{from:[...forkDisplay.from],targets:forkDisplay.targets.map(x=>[...x])}:null,winningColor,resultType,resultLoser,drawResult,finished,turn,aiThinking,summonMode,ghostEnabled,ghostPieces:ghostPieces.map(g=>({...g}))});
positionHistory=[positionSignature(board,turn,enPassant)];render();updateHeader();window.setInterval(()=>updateClock(),250);
