const POS={noun:"名词",verb:"动词",adjective:"形容词",adverb:"副词",preposition:"介词",conjunction:"连词",pronoun:"代词",determiner:"限定词",interjection:"感叹词",phrase:"短语",inflected_form:"变位形式"};
const POSA={noun:"n.",verb:"v.",adjective:"adj.",adverb:"adv.",preposition:"prep.",conjunction:"conj.",pronoun:"pron.",determiner:"det.",interjection:"interj.",phrase:"phr.",inflected_form:"变位"};
const DEMO=[{lemma:"bagage",display:"le bagage",pos:"noun",list_name:"共同词",level:"A1",forms:["bagage","bagages"],senses:[{en:"luggage",zh:"行李",pos:"noun"}],examples:[{fr:"Vous pouvez laisser vos bagages là.",zh:"您可以把行李放在这里。",src:"1-2",skill:"listening"}]},
{lemma:"rester",display:"rester",pos:"verb",list_name:"共同词",level:"A1",forms:["rester","reste","restez"],senses:[{en:"to stay; to remain",zh:"待着；留下",pos:"verb",examples:[{fr:"Je suis malade, je reste à la maison.",zh:"我病了，待在家里。",skill:"reading"}]},{en:"to be left",zh:"剩下",pos:"verb",examples:[{fr:"Il nous reste une table à 20 h 30.",zh:"我们还剩一张 20 点 30 分的桌子。",skill:"reading"}]}],examples:[{fr:"Je suis malade, je reste à la maison.",zh:"我病了，待在家里。",skill:"reading"}]},
{lemma:"poste",display:"le poste / la poste",pos:"noun",list_name:"共同词",level:"A2",forms:["poste"],senses:[{en:"job, position",zh:"职位",pos:"noun"},{en:"post office",zh:"邮局",pos:"noun"}],examples:[{fr:"Le poste est ouvert.",zh:"这个职位还开放。",src:"249-1",skill:"listening"}]}];
const $=id=>document.getElementById(id),esc=s=>String(s??"").replace(/[&<>"]/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c]));
const set=Object.assign({n:20,list:"all",lv:"all"},JSON.parse(localStorage.tcf||"{}")),save=()=>localStorage.tcf=JSON.stringify(set);
const today=()=>new Date().toISOString().slice(0,10),day=()=>{let d=JSON.parse(localStorage.tcfDay||"{}");if(d.d!==today())d={d:today(),n:0};return d};
/* 进度库（IndexedDB） */
const dbp=new Promise(r=>{const q=indexedDB.open("tcf",3);q.onupgradeneeded=()=>{const d=q.result;if(!d.objectStoreNames.contains("c"))d.createObjectStore("c",{keyPath:"id"});if(!d.objectStoreNames.contains("f"))d.createObjectStore("f",{keyPath:"k"});if(!d.objectStoreNames.contains("l"))d.createObjectStore("l",{keyPath:"k"})};q.onsuccess=()=>r(q.result)});
const tx=async(m,f,st="c")=>{const d=await dbp;return new Promise(r=>{const t=d.transaction(st,m);const x=f(t.objectStore(st));t.oncomplete=()=>r(x&&x.result)})};
const getF=k=>tx("readonly",s=>s.get(k),"f").then(r=>r&&r.v),putF=(k,v)=>tx("readwrite",s=>s.put({k,v}),"f");
const put=c=>tx("readwrite",s=>s.put(c)),allCards=()=>tx("readonly",s=>s.getAll());
/* 复习日志（每次评分一条，供以后训练参数 / 升级算法） */
const logRev=r=>tx("readwrite",s=>s.put(r),"l").catch(()=>{}),allLog=()=>tx("readonly",s=>s.getAll(),"l").catch(()=>[]);
/* FSRS-6 复习算法（21 个参数，衰减指数 W[20] 可训练；<1 天的重复复习使用短期稳定性公式） */
const W=[.2172,1.1771,3.2602,16.1507,7.0114,.57,2.0966,.0069,1.5261,.112,1.0178,1.849,.1133,.3127,2.2934,.2191,3.0004,.7536,.3332,.1437,.2],RET=.9,DEC=W[20],F=Math.pow(RET,-1/DEC)-1;
const R=(t,s)=>Math.pow(1+F*t/s,-DEC),ivl=s=>Math.max(1,Math.round(s/F*(Math.pow(RET,-1/DEC)-1))),cl=d=>Math.min(10,Math.max(1,d)),d0=g=>cl(W[4]-Math.exp(W[5]*(g-1))+1);
function rate(c,g,now){let e=null;
 if(!c.s){c.s=W[g-1];c.d=d0(g)}
 else{e=Math.max(0,(now-c.last)/864e5);
  if(e<1){let s=c.s*Math.exp(W[17]*(g-3+W[18]))*Math.pow(c.s,-W[19]);if(g>=3)s=Math.max(s,c.s);c.s=s}
  else{const r=R(e,c.s);
   if(g==1)c.s=Math.min(W[11]*Math.pow(c.d,-W[12])*(Math.pow(c.s+1,W[13])-1)*Math.exp((1-r)*W[14]),c.s/Math.exp(W[17]*W[18]));
   else c.s*=1+Math.exp(W[8])*(11-c.d)*Math.pow(c.s,-W[9])*(Math.exp((1-r)*W[10])-1)*(g==2?W[15]:1)*(g==4?W[16]:1)}
  if(g==1)c.l=(c.l||0)+1;
  c.d=cl(W[7]*d0(4)+(1-W[7])*(c.d-W[6]*(g-3)*(10-c.d)/9))}
 c.s=Math.max(.001,c.s);c.r=(c.r||0)+1;c.last=now;c.st="rev";c.due=now+(g==1?6e5:ivl(c.s)*864e5);
 logRev({k:c.id+"|"+now,id:c.id,t:now,g,e})}
/* 词库与学习队列 */
let IDX,CH={},cards=new Map(),Q=[],cur=null,det=null,done=0,total=0,tab="definition";
let answerProgress=new Map(), CARD_CH={}, answerQueue=[], answerCurrent=null, answerPool=[], answerDone=0, answerTotal=0, answerRevealed=false;
const cfg=JSON.parse(localStorage.tcfCfg||"{}"),saveCfg=()=>localStorage.tcfCfg=JSON.stringify(cfg);
const repoSlug=()=>{let s=String(cfg.repo||"").trim().replace(/^https?:\/\/(?:www\.)?github\.com\//i,"").replace(/\.git$/i,"").replace(/^\/+|\/+$/g,"");return s};
const GH=(u,o={})=>fetch(u.startsWith("http")?u:"https://api.github.com"+u,{...o,headers:{Authorization:"Bearer "+cfg.token,Accept:"application/vnd.github+json",...(o.headers||{})}});
const ghDataUrl=path=>`/repos/${repoSlug()}/contents/data/${path.split("/").map(encodeURIComponent).join("/")}`;
async function githubFileError(r,path){let detail="";try{const j=await r.clone().json();detail=j.message||""}catch(e){try{detail=(await r.clone().text()).slice(0,180)}catch(_){}}return new Error(`GitHub 读取失败：${r.status}${detail?" · "+detail:""}（路径：${path}；仓库填写格式应为 owner/repo）`)}
async function githubJSON(path){const r=await GH(ghDataUrl(path),{headers:{Accept:"application/vnd.github.raw+json"}});if(!r.ok)throw await githubFileError(r,path);const raw=await r.text();try{return JSON.parse(raw)}catch(e){throw new Error(`文件不是有效 JSON：data/${path}（${e.message}）`)}}
let VER="0";
async function getJSON(path){const k="d:"+VER+":"+path;if(path!=="index.json"){const hit=await getF(k);if(hit)return hit}
 if(cfg.token&&cfg.repo){const j=await githubJSON(path);if(path!=="index.json")await putF(k,j);return j}
 const r=await fetch("data/"+path);if(!r.ok)throw new Error("HTTP "+r.status+"（data/"+path+"）");const j=await r.json();if(path!=="index.json")await putF(k,j);return j}
async function loadIdx(){try{if(cfg.token&&cfg.repo){const slug=repoSlug();if(!/^[^/]+\/[^/]+$/.test(slug))throw new Error("数据仓库格式不正确，请填写 GitHub 用户名/仓库名，例如 username/tvocab-data");const check=await GH(`/repos/${slug}`);if(!check.ok)throw new Error(`仓库无法访问：HTTP ${check.status}。请检查用户名/仓库名、仓库权限和 Token 的 Contents: Read 权限`)}IDX=await getJSON("index.json");if(!IDX||!Array.isArray(IDX.chunks)||!Array.isArray(IDX.lists))throw new Error("data/index.json 格式不正确，缺少 lists 或 chunks");VER=IDX.ver||"0";await putF("d:idx:latest",IDX)}catch(e){const cached=await getF("d:idx:latest");if(cached){IDX=cached;VER=IDX.ver||"0";setTimeout(()=>toast("当前离线：使用已缓存的数据目录"),500);if(cfg.token&&cfg.repo)setTimeout(()=>toast("私有仓库读取失败，暂用本机缓存："+e.message),1800)}else{CH.demo=DEMO;IDX={lists:[{key:"common",name:"示例词表"}],chunks:[{f:"demo",list:"common",level:"A1",lr:0,lv:0}],card_chunks:[]};if(cfg.token&&cfg.repo)setTimeout(()=>toast("读取私有数据失败："+e.message),800)}}}
const chunk=async f=>CH[f]||(CH[f]=await getJSON(f));
const meaning=w=>(w.senses||[]).map(s=>s.zh).join("；");
const tag=e=>e?(e.skill=="listening"?"听力 ":"阅读")+(e.src||"")+(e.img?" 图":""):"";
const hl=(t,w)=>{const f=[w.lemma,...(w.forms||[])].sort((a,b)=>b.length-a.length).map(x=>x.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"));try{return esc(t).replace(new RegExp("(?<![\\p{L}])("+f.join("|")+")(?![\\p{L}])","giu"),"<b>$1</b>")}catch(e){return esc(t)}};
const AU={};let curAudio=null,detF="";
const sha=async t=>[...new Uint8Array(await crypto.subtle.digest("SHA-1",new TextEncoder().encode(t.normalize("NFC").trim())))].slice(0,6).map(b=>b.toString(16).padStart(2,"0")).join("");
async function getBin(path){const k="b:"+VER+":"+path,hit=await getF(k);if(hit)return hit;
 const r=cfg.token&&cfg.repo?await GH(ghDataUrl(path),{headers:{Accept:"application/vnd.github.raw"}}):await fetch("data/"+path);
 if(!r.ok){if(cfg.token&&cfg.repo)throw await githubFileError(r,path);throw new Error("HTTP "+r.status+"（data/"+path+"）")}const b=await r.arrayBuffer();await putF(k,b);return b}
async function pack(name){if(AU[name]!==undefined)return AU[name];try{const j=await getJSON("audio/"+name+".idx.json");AU[name]={idx:j.idx,buf:await getBin("audio/"+name+".pack")}}catch(e){AU[name]=null}return AU[name]}
const tts=t=>{if(!("speechSynthesis" in window))return;const u=new SpeechSynthesisUtterance(t);u.lang="fr-FR";u.rate=.9;speechSynthesis.cancel();speechSynthesis.speak(u)};
async function say(text,f){try{const name=f&&f.split("/").pop().replace(/\.json$/,""),p=name&&await pack(name);
 if(p){const e=p.idx[await sha(text)];if(e){if(curAudio)curAudio.pause();const u=URL.createObjectURL(new Blob([p.buf.slice(e[0],e[0]+e[1])],{type:"audio/mpeg"}));curAudio=new Audio(u);curAudio.onended=()=>URL.revokeObjectURL(u);await curAudio.play();return}}}catch(e){}
 tts(text)}
const wtext=w=>w.display.split(" / ")[0].replace(/\((?:e|a|e\/a)\)/g,"").trim(),speak=(w,f)=>{if(w)say(wtext(w),f)};
function toast(msg){const t=$("toast");t.textContent=msg;t.classList.add("show");setTimeout(()=>t.classList.remove("show"),1500)}
const books=()=>IDX.chunks.filter(c=>(set.list==="all"||c.list===set.list)&&(set.lv==="all"||c.level===set.lv)).sort((a,b)=>a.lr-b.lr||a.lv-b.lv);
function bookInfo(){const b=books(),fs=new Set(b.map(c=>c.f)),n=b.reduce((t,c)=>t+(c.n||0),0),l=[...cards.values()].filter(c=>fs.has(c.f)&&c.st!=="new").length;
 $("bookInfo").textContent=b.length?`这本词书：共 ${n} 个词，已学 ${l} 个`:"这个词表没有这个级别，换一个试试"}
async function buildQueue(){const now=Date.now(),due=[...cards.values()].filter(c=>c.st==="rev"&&c.due<=now).sort((a,b)=>a.due-b.due).slice(0,120);
 for(const f of new Set(due.map(c=>c.f)))await chunk(f);
 Q=due.map(c=>({w:(CH[c.f]||[]).find(w=>w.lemma===c.lemma),c})).filter(x=>x.w);
 let left=Math.max(0,set.n-day().n);
 for(const ch of books()){
  if(!left)break;for(const w of await chunk(ch.f)){if(!left)break;const id="w:"+w.lemma,c0=cards.get(id)||{id,lemma:w.lemma,f:ch.f,st:"new"};if(c0.st==="new"){Q.push({w,c:c0});left--}}}
 total=Q.length;done=0;cur=Q.shift()||null;renderWord();bookInfo()}
/* 答案卡：独立队列与独立进度（p: + 原始卡片 ID），复用 FSRS 参数但不与单词记录混用 */
const cardChunks=()=>((IDX&&IDX.card_chunks)||[]);
function answerLevels(skill){return [...new Set(cardChunks().filter(c=>c.skill===skill).sort((a,b)=>(a.lv||0)-(b.lv||0)).map(c=>c.level))]}
function refreshAnswerPicker(){const skill=$("answerSkill").value||"listening",levels=answerLevels(skill),sel=$("answerLevel"),old=sel.value;sel.innerHTML=levels.map(l=>`<option value="${esc(l)}">${esc(l)}</option>`).join("");if(levels.includes(old))sel.value=old;const lv=sel.value;const chunks=cardChunks().filter(c=>c.skill===skill&&c.level===lv);const n=chunks.reduce((s,c)=>s+(c.n||0),0);$("answerBookInfo").textContent=chunks.length?`共 ${n} 张答案卡`:"这个题型暂无可用级别";$("answerStartBtn").disabled=!chunks.length}
const cardContextText=c=>{const x=(c.contexts||[])[0];if(!x)return "";return Array.isArray(x.lines)?x.lines.join(" "):String(x.lines||"")};
const cardAudioText=c=>((c.__skill||c.skill)==="listening"?[c.answer,cardContextText(c)]:[c.answer]).filter(Boolean).join(" ").slice(0,250);
const cardSourceText=c=>{const src=(c.sources||[]).map(x=>typeof x==="string"?x:(x.src||x.source||JSON.stringify(x)));return [...new Set(src)].join("　·　")};
async function loadCardChunk(f){if(!CARD_CH[f])CARD_CH[f]=await getJSON(f);return CARD_CH[f]}
async function buildAnswerQueue(){const skill=$("answerSkill").value,level=$("answerLevel").value,selected=cardChunks().filter(c=>c.skill===skill&&c.level===level).sort((a,b)=>(a.lv||0)-(b.lv||0));let pool=[];for(const ch of selected){const arr=await loadCardChunk(ch.f);for(const card of arr)pool.push({...card,__f:ch.f,__skill:skill,__level:level})}
 const ids=new Set(pool.map(c=>String(c.id)));const now=Date.now();const due=[...answerProgress.values()].filter(p=>p.st==="rev"&&p.due<=now&&ids.has(String(p.cardId))).sort((a,b)=>a.due-b.due);const byId=new Map(pool.map(c=>[String(c.id),c]));answerQueue=due.map(p=>({card:byId.get(String(p.cardId)),progress:p})).filter(x=>x.card);
 let newCount=0;for(const card of pool){if(answerQueue.length>=120)break;const id="p:"+card.id,p=answerProgress.get(id)||{id,kind:"answer",cardId:String(card.id),f:card.__f,skill,level,st:"new"};if(p.st==="new"&&newCount<20){answerQueue.push({card,progress:p});newCount++}}
 answerPool=pool;answerTotal=answerQueue.length;answerDone=0;answerCurrent=answerQueue.shift()||null;answerRevealed=false;$("answerPicker").hidden=true;$("answerSession").hidden=false;$("answerSessionLabel").textContent=(skill==="listening"?"听力":"阅读")+" · "+level;renderAnswerCard()}
function renderAnswerCard(){const item=answerCurrent;$("answerProgressText").textContent=answerDone+" / "+answerTotal;$("answerProgressBar").style.width=(answerTotal?Math.min(100,answerDone/answerTotal*100):0)+"%";$("answerGradeActions").hidden=!item||!answerRevealed;$("answerRevealBtn").hidden=!item||answerRevealed;$("answerResult").hidden=!item||!answerRevealed;
 if(!item){$("answerCardTag").textContent="完成";$("answerQuestionCount").textContent="";$("answerContexts").innerHTML='<div class="answer-finished">这一组答案卡已经复习完了 ☘</div>';$("answerSpeakBtn").disabled=true;$("answerImageTag").hidden=true;$("answerRevealBtn").hidden=true;$("answerResult").hidden=true;$("answerGradeActions").hidden=true;return}
 const c=item.card,skill=c.__skill||$("answerSkill").value,level=c.__level||$("answerLevel").value;$("answerCardTag").textContent=(skill==="listening"?"听力":"阅读")+" · "+level;$("answerQuestionCount").textContent=c.n_questions?`${c.n_questions} 道题`:"";$("answerImageTag").hidden=!c.is_image;
 const contexts=c.contexts||[];$("answerContexts").innerHTML=contexts.length?contexts.map((x,i)=>{const lines=Array.isArray(x.lines)?x.lines:[x.lines||""];return `<div class="answer-context">${lines.filter(Boolean).map(t=>`<p>${esc(t)}</p>`).join("")}${x.src?`<small>${esc(x.src)}</small>`:""}</div>`}).join(""):'<div class="answer-context">暂无题干内容</div>';
 $("answerText").textContent=c.answer||"";$("answerSources").textContent=cardSourceText(c)?"出处："+cardSourceText(c):"";$("answerSpeakBtn").disabled=false;$("answerResult").hidden=!answerRevealed;$("answerRevealBtn").hidden=answerRevealed;$("answerGradeActions").hidden=!answerRevealed}
async function gradeAnswer(g){if(!answerCurrent)return;const p=answerCurrent.progress,was=p.st==="new",now=Date.now();p.kind="answer";p.cardId=String(answerCurrent.card.id);p.id="p:"+p.cardId;rate(p,g,now);p.f=answerCurrent.card.__f;p.skill=answerCurrent.card.__skill;p.level=answerCurrent.card.__level;await put(p);answerProgress.set(p.id,p);schedSync();if(g===1)answerQueue.splice(Math.min(3,answerQueue.length),0,answerCurrent);else answerDone++;answerCurrent=answerQueue.shift()||null;answerRevealed=false;renderAnswerCard()}
function exitAnswer(){$("answerSession").hidden=true;$("answerPicker").hidden=false;refreshAnswerPicker()}
async function answer(g){if(!cur)return;const {w,c}=cur,now=Date.now(),was=c.st==="new";c.display=w.display;c.zh=meaning(w);
 if(g===0){c.st="mast";c.due=8e15;c.last=now}else rate(c,g,now);
 await put(c);cards.set(c.id,c);schedSync();if(was){const d=day();d.n++;localStorage.tcfDay=JSON.stringify(d)}
 if(g===1)Q.splice(Math.min(3,Q.length),0,cur);else done++;
 toast(g===3?"记下啦，继续保持 ☘":g===2?"没关系，再见一次就好":g===1?"先放一放，之后再回来":"这个词不再出现啦");
 cur=Q.shift()||null;renderWord();renderLibrary()}
/* 界面 */
function renderWord(){det=cur?cur.w:null;detF=cur?cur.c.f:"";
 if(!cur){$("word").textContent="今天完成啦";$("phonetic").textContent="";$("wordLevel").textContent="✓";$("meaning").textContent=total?"新词和到期的复习都学完了，明天见 ☘":"暂时没有要学的词，可以在词汇本里换个词表";$("example").textContent="";$("translation").textContent="";$("favoriteBtn").textContent="☆";
  $("progressText").textContent=done+" / "+total;$("progressBar").style.width=total?"100%":"0%";renderDetail();return}
 const w=cur.w,e=w.examples&&w.examples[0],ss=w.senses||[];
 $("word").textContent=w.display;$("phonetic").textContent=(POS[w.pos]||"")+((w.forms||[]).length>1?"　"+w.forms.slice(0,3).join(" / "):"");$("wordLevel").textContent=(w.list_name||"")+" · "+(w.level||"");
 $("meaning").textContent=ss.length?(POSA[ss[0].pos]||"")+" "+meaning(w):"";
 $("example").innerHTML=e?hl(e.fr,w):"";$("translation").textContent=e?(e.zh||"")+(tag(e)?"　"+tag(e):""):"";
 $("favoriteBtn").textContent=cur.c.fav?"★":"☆";
 $("progressText").textContent=done+" / "+total;$("progressBar").style.width=(total?Math.min(done/total*100,100):0)+"%";renderDetail()}
function renderDetail(){const w=det,p=$("detailPanel");
 if(!w){$("detailWord").textContent="";$("detailPhonetic").textContent="";$("detailMeaning").textContent="";p.innerHTML="";return}
 const ss=w.senses||[],L=t=>`<h3 class="section-label"><span class="leaf-mark">♧</span>${t}</h3>`,ex=e=>`<div class="detail-copy">${hl(e.fr,w)}<br><span style="color:#958b68">${esc(e.zh||"")}　${esc(tag(e))}</span></div>`;
 $("detailWord").textContent=w.display;$("detailPhonetic").textContent=POS[w.pos]||"";$("detailMeaning").textContent=ss.length?(POSA[ss[0].pos]||"")+" "+meaning(w):"";
 if(tab==="definition")p.innerHTML=L("释义")+ss.map(s=>`<div class="related"><strong>${esc(s.zh)}</strong><span>${esc(POSA[s.pos]||"")} ${esc(s.en)}${s.headword?" · "+esc(s.headword):""}</span></div>${s.examples&&s.examples[0]?ex(s.examples[0]):""}`).join("");
 if(tab==="examples")p.innerHTML=L("真题例句")+((w.examples||[]).map(ex).join("")||'<div class="detail-copy">暂无例句</div>');
 if(tab==="forms")p.innerHTML=L("词形与备注")+`<div>${[w.lemma,...(w.forms||[])].filter((x,i,a)=>a.indexOf(x)===i).map(f=>`<span class="root-chip">${esc(f)}</span>`).join(" ")}</div>`+(w.tags||[]).map(t=>`<div class="related">${esc(t)}</div>`).join("")+(w.note?`<div class="detail-copy">${esc(w.note)}</div>`:"")}
function renderLibrary(){const q=$("searchInput").value.trim().toLowerCase();
 const pool=[...cards.values()].filter(c=>(c.fav||c.reps||c.st==="mast")&&c.display&&(c.display+(c.zh||"")+c.lemma).toLowerCase().includes(q)).sort((a,b)=>(b.last||0)-(a.last||0)).slice(0,300);
 $("wordList").innerHTML=pool.length?pool.map(c=>`<div class="word-item"><div><strong>${esc(c.display)}</strong><small>${esc(c.zh||"")}</small></div><button data-open="${esc(c.id)}" aria-label="查看">›</button></div>`).join(""):'<div class="empty">这里还很安静。收藏或学习几个单词，它们就会出现在这里 ☘</div>'}
let detailReturnView="study";
function showView(name){
 const current=document.querySelector(".view.active")?.id.replace("View","")||"home";
 if(name==="detail")detailReturnView=current;
 document.querySelectorAll(".view").forEach(v=>v.classList.remove("active"));$(name+"View").classList.add("active");
 const navVisible=name==="home"||name==="library"||name==="garden";
 document.querySelector(".nav").hidden=!navVisible;
 document.querySelectorAll(".nav-btn").forEach(b=>{
  const active=b.dataset.view===name;
  b.classList.toggle("active",active);
  if(active){b.setAttribute("aria-current","page");const art=b.querySelector(".nav-art");if(art){art.querySelectorAll(".nav-fill,.nav-sparks").forEach(el=>{el.style.animation="none";void el.getBoundingClientRect();el.style.animation="";});}}
  else b.removeAttribute("aria-current");
 });
 document.body.classList.toggle("study",name==="study");
 const back=$("backBtn");back.hidden=navVisible;
 back.textContent=name==="detail"?(detailReturnView==="library"?"‹ 返回词汇本":"‹ 返回背单词"):"‹ 返回学习";
 if(name==="detail")renderDetail();if(name==="library")renderLibrary();
 if(name==="garden")renderGarden();
 const main=document.querySelector("main");if(main)main.scrollTop=0;
}
function renderGarden(){
 const learned=[...cards.values()].filter(c=>c.st!=="new"||c.fav).length;
 const todayCount=day().n||0;
 $("gardenLearned").textContent=learned;
 $("gardenToday").textContent=todayCount;
}
document.querySelectorAll(".nav-btn").forEach(b=>b.addEventListener("click",()=>showView(b.dataset.view)));
$("enterStudyBtn").addEventListener("click",()=>showView("study"));
$("enterAnswerBtn").addEventListener("click",()=>showView("answer"));
$("backBtn").addEventListener("click",()=>showView(document.querySelector(".view.active")?.id==="detailView"?detailReturnView:"home"));
$("favoriteBtn").addEventListener("click",async()=>{if(!cur)return;const c=cur.c;c.fav=!c.fav;c.display=cur.w.display;c.zh=meaning(cur.w);await put(c);cards.set(c.id,c);renderWord();renderLibrary();toast(c.fav?"已放进词汇本":"已取消收藏")});
$("masterBtn").addEventListener("click",()=>answer(0));$("detailBtn").addEventListener("click",()=>showView("detail"));
document.querySelectorAll(".action").forEach(b=>b.addEventListener("click",()=>answer({again:1,hard:2,good:3}[b.dataset.grade])));
document.querySelectorAll(".tab").forEach(b=>b.addEventListener("click",()=>{tab=b.dataset.tab;document.querySelectorAll(".tab").forEach(x=>x.classList.toggle("active",x===b));renderDetail()}));
$("searchInput").addEventListener("input",renderLibrary);$("allWordsBtn").addEventListener("click",()=>{$("searchInput").value="";renderLibrary()});
$("wordList").addEventListener("click",async e=>{const b=e.target.closest("[data-open]");if(!b)return;const c=cards.get(b.dataset.open);if(!c)return;det=(await chunk(c.f)).find(w=>w.lemma===c.lemma)||null;detF=c.f;showView("detail");renderDetail()});
$("speakBtn").addEventListener("click",()=>speak(det,detF));
$("example").addEventListener("click",()=>{const e=det&&det.examples&&det.examples[0];if(e)tts(e.fr)});
$("listSel").addEventListener("change",async e=>{set.list=e.target.value;save();await buildQueue();toast("已切换词表")});
$("lvSel").addEventListener("change",async e=>{set.lv=e.target.value;save();await buildQueue();toast("已切换级别")});
$("nSel").addEventListener("change",async e=>{set.n=+e.target.value;save();await buildQueue()});
$("answerSkill").addEventListener("change",refreshAnswerPicker);$("answerLevel").addEventListener("change",refreshAnswerPicker);$("answerStartBtn").addEventListener("click",async()=>{try{await buildAnswerQueue()}catch(e){toast("答案卡读取失败："+e.message)}});$("answerRevealBtn").addEventListener("click",()=>{answerRevealed=true;renderAnswerCard()});$("answerSpeakBtn").addEventListener("click",()=>{if(answerCurrent){const c=answerCurrent.card;say(cardAudioText(c),c.__f)}});document.querySelectorAll("[data-answer-grade]").forEach(b=>b.addEventListener("click",()=>gradeAnswer(+b.dataset.answerGrade)));$("answerExitBtn").addEventListener("click",exitAnswer);
$("expBtn").addEventListener("click",async()=>{const a=document.createElement("a");a.href=URL.createObjectURL(new Blob([JSON.stringify({set,day:day(),cards:await allCards(),log:await allLog()})],{type:"application/json"}));a.download="tcf-progress.json";a.click()});
$("impBtn").addEventListener("click",()=>{const i=document.createElement("input");i.type="file";i.accept=".json";i.onchange=async()=>{const j=JSON.parse(await i.files[0].text());for(const c of j.cards)await put(c);for(const r of j.log||[])await logRev(r);Object.assign(set,j.set);save();if(j.day)localStorage.tcfDay=JSON.stringify(j.day);location.reload()};i.click()});
/* 离线数据下载：先缓存全部 JSON，再逐包缓存音频；不把私有数据写入 Service Worker Cache */
async function downloadOfflineData(){const btn=$("offlineDownloadBtn"),msg=$("offlineMsg");if(!IDX||!IDX.chunks) return;btn.disabled=true;let ok=0,failed=0;const files=[...new Set([...(IDX.chunks||[]).map(c=>c.f),...cardChunks().map(c=>c.f)])];const total=files.length*3;try{await putF("d:idx:latest",IDX);for(let i=0;i<files.length;i++){const f=files[i];try{if(f.startsWith("demo"))continue;await getJSON(f);ok++;msg.textContent=`正在缓存学习数据：${ok}/${total} 项`;}catch(e){failed++}}for(let i=0;i<files.length;i++){const f=files[i];if(!f||f.startsWith("demo"))continue;const name=f.split("/").pop().replace(/\.json$/,""),idxPath="audio/"+name+".idx.json",binPath="audio/"+name+".pack";try{await getJSON(idxPath);ok++}catch(e){failed++;continue}try{await getBin(binPath);ok++}catch(e){failed++}msg.textContent=`正在缓存语音：${ok}/${total} 项`;}msg.textContent=failed?`离线缓存完成：成功 ${ok} 项，${failed} 项未能下载（请检查语音是否已上传）`:`离线缓存完成：${ok} 项已保存到本机` ;toast(failed?"离线数据部分完成":"离线数据已准备好 ☘")}catch(e){msg.textContent="下载中断："+e.message}finally{btn.disabled=false}}
$("offlineDownloadBtn").addEventListener("click",()=>{if(confirm("将下载全部词汇、答案卡和语音包到当前设备。语音文件可能占用较多存储空间，建议使用 Wi-Fi。继续吗？"))downloadOfflineData()});

/* 同步（GitHub Gist） */
const setMsg=t=>{const m=$("syncMsg");if(m)m.textContent=t};
const packCards=()=>{const fs=[...new Set([...(IDX.chunks||[]).map(c=>c.f),...cardChunks().map(c=>c.f)])],wi=new Map(fs.map((f,i)=>[f,i]));const L=[...cards.values()].filter(c=>!c.kind&&(c.st!=="new"||c.fav));const P=[...answerProgress.values()].filter(c=>c.st!=="new");
 return JSON.stringify({v:2,t:Date.now(),fs,c:L.map(c=>[c.lemma,wi.get(c.f)??-1,c.st==="rev"?1:c.st==="mast"?2:0,+(c.s||0).toFixed(3),+(c.d||0).toFixed(2),Math.round((c.due||0)/6e4),c.r||0,c.l||0,Math.round((c.last||0)/6e4),c.fav?1:0]),p:P.map(c=>[c.cardId,wi.get(c.f)??-1,c.st==="rev"?1:c.st==="mast"?2:0,+(c.s||0).toFixed(3),+(c.d||0).toFixed(2),Math.round((c.due||0)/6e4),c.r||0,c.l||0,Math.round((c.last||0)/6e4)])})};
const unpack=j=>{const o=JSON.parse(j),words=(o.c||[]).map(a=>({id:"w:"+a[0],lemma:a[0],f:o.fs[a[1]]||"",st:["new","rev","mast"][a[2]],s:a[3],d:a[4],due:a[5]*6e4,r:a[6],l:a[7],last:a[8]*6e4,fav:!!a[9]})),answers=(o.p||[]).map(a=>({id:"p:"+a[0],kind:"answer",cardId:String(a[0]),f:o.fs[a[1]]||"",st:["new","rev","mast"][a[2]],s:a[3],d:a[4],due:a[5]*6e4,r:a[6],l:a[7],last:a[8]*6e4}));return {words,answers}};
async function hydrate(){for(const f of new Set([...cards.values()].filter(c=>!c.display&&c.f).map(c=>c.f))){try{for(const w of await chunk(f)){const c=cards.get("w:"+w.lemma);if(c&&!c.display){c.display=w.display;c.zh=meaning(w);await put(c)}}}catch(e){}}}
async function sync(quiet){if(!cfg.token){if(!quiet){$("syncSettingsPanel").hidden=false;$("syncSettingsBtn").setAttribute("aria-expanded","true");$("syncSettingsBtn").textContent="收起设置　⌃";setMsg("请先填写 GitHub 令牌，再保存设置并同步")}return}
 try{setMsg("同步中…");let id=cfg.gist,remote=null;
  if(!id){const r=await GH("/gists?per_page=100");if(!r.ok)throw new Error("令牌无效或没有 Gists 权限（"+r.status+"）");const g=(await r.json()).find(x=>x.description==="tvocab-progress");if(g)id=g.id}
  if(id){const r=await GH("/gists/"+id);if(!r.ok)throw new Error("读取 Gist 失败（"+r.status+"）");const g=await r.json(),f=g.files["progress.json"];if(f)remote=f.truncated?await(await fetch(f.raw_url)).text():f.content}
  let n=0;if(remote){const incoming=unpack(remote);for(const rc of incoming.words){const l=cards.get(rc.id);if(!l||rc.last>(l.last||0)){if(l){rc.display=l.display;rc.zh=l.zh}await put(rc);cards.set(rc.id,rc);n++}}for(const rc of incoming.answers){const l=answerProgress.get(rc.id);if(!l||rc.last>(l.last||0)){await put(rc);answerProgress.set(rc.id,rc);n++}}}
  await hydrate();const body={description:"tvocab-progress",files:{"progress.json":{content:packCards()}}};
  const r=id?await GH("/gists/"+id,{method:"PATCH",body:JSON.stringify(body)}):await GH("/gists",{method:"POST",body:JSON.stringify({...body,public:false})});
  if(!r.ok)throw new Error("写入失败（"+r.status+"）");const g=await r.json();cfg.gist=g.id;cfg.last=Date.now();saveCfg();$("gistIn").value=cfg.gist;
  setMsg("已同步 · "+new Date().toLocaleTimeString().slice(0,5)+(n?" · 从云端更新了 "+n+" 个词":""));if(n){await buildQueue();renderLibrary()}
 }catch(e){setMsg("同步失败："+e.message)}}
let st;const schedSync=()=>{if(cfg.auto&&cfg.token){clearTimeout(st);st=setTimeout(()=>sync(true),20000)}};
$("syncSettingsBtn").addEventListener("click",()=>{
 const panel=$("syncSettingsPanel"),opening=panel.hidden;
 panel.hidden=!opening;$("syncSettingsBtn").setAttribute("aria-expanded",String(opening));
 $("syncSettingsBtn").textContent=opening?"收起设置　⌃":"同步设置　⌄";
});
async function saveSyncSettings(){
 const old=cfg.token+"|"+cfg.repo;cfg.token=$("tokIn").value.trim();cfg.repo=$("repoIn").value.trim();cfg.gist=$("gistIn").value.trim();cfg.auto=$("autoIn").checked;saveCfg();
 if(old!==cfg.token+"|"+cfg.repo){localStorage.setItem("tcfSyncAfterReload","1");setMsg("设置已保存，正在重新载入并同步…");setTimeout(()=>location.reload(),500);return}
 await sync();
}
$("syncBtn").addEventListener("click",()=>sync(false));
$("saveSyncSettingsBtn").addEventListener("click",saveSyncSettings);
$("tokIn").value=cfg.token||"";$("repoIn").value=cfg.repo||"";$("gistIn").value=cfg.gist||"";$("autoIn").checked=cfg.auto!==false;setMsg(cfg.last?"上次同步 "+new Date(cfg.last).toLocaleString():"未同步");
document.body.classList.remove("study");
(async()=>{await loadIdx();const saved=await allCards();cards=new Map(saved.filter(c=>!c.kind).map(c=>[c.id,c]));answerProgress=new Map(saved.filter(c=>c.kind==="answer"||String(c.id||"").startsWith("p:")).map(c=>[c.id,c]));
 $("listSel").innerHTML='<option value="all">全部</option>'+IDX.lists.map(l=>`<option value="${l.key}"${l.key===set.list?" selected":""}>${esc(l.name)}</option>`).join("");
 $("lvSel").innerHTML='<option value="all">全部级别</option>'+[...new Map(IDX.chunks.sort((a,b)=>a.lv-b.lv).map(c=>[c.level,c])).keys()].map(l=>`<option value="${esc(l)}"${l===set.lv?" selected":""}>${esc(l)}</option>`).join("");
 if(!Number.isFinite(+set.n)||+set.n<20||+set.n>500)set.n=20;else set.n=Math.min(500,Math.max(20,Math.round(+set.n/20)*20)); $("nSel").innerHTML=Array.from({length:25},(_,i)=>(i+1)*20).map(n=>`<option value="${n}"${n===+set.n?" selected":""}>${n}</option>`).join(""); save();
 await buildQueue();renderLibrary();refreshAnswerPicker();
 const forceSync=localStorage.getItem("tcfSyncAfterReload")==="1";
 if(forceSync){localStorage.removeItem("tcfSyncAfterReload");sync(false)}
 else if(cfg.auto!==false&&cfg.token)sync(true)
})();

/* PWA：仅缓存应用外壳；私有词库和语音由 IndexedDB 管理，不写入 Service Worker Cache */
if("serviceWorker" in navigator && /^https?:$/.test(location.protocol)){window.addEventListener("load",()=>navigator.serviceWorker.register("./service-worker.js").catch(e=>console.warn("PWA 注册失败",e)));}
