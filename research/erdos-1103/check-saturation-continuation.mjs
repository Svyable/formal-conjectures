// Exact finite witnesses for simultaneous squarefree saturation.
const check=(ok,msg)=>{if(!ok)throw Error(msg);};
const lim=2_000_000;
const sf=new Uint8Array(2*lim+1).fill(1); sf[0]=0;
const primes=[];
for(let p=2;p*p<=2*lim;p++){
 if(primes.some(d=>p%d===0))continue;
 primes.push(p);
 for(let j=p*p;j<=2*lim;j+=p*p)sf[j]=0;
}
function legal(a,x){
 if(!sf[2*x]||a.some(y=>!sf[x+y]))return false;
 for(const p of primes){
  const q=p*p;
  if(p===2)continue;
  if(q>x+a.at(-1))break;
  const t=new Set(a.map(y=>y%q));
  if(t.size<(q-1)/2&&t.has(x%q))return false;
 }
 return true;
}
function prefix(seed,len){
 const a=[...seed]; let repairedAt=null;
 const verify=()=>{
  const M=a.at(-1); let min=true;
  for(let j=0;j<a.length;j++)for(let i=0;i<=j;i++)check(sf[a[j]+a[i]],"invalid seed");
  for(const p of primes){
   if(p===2)continue;
   const q=p*p;if(q>2*M)break;
   const ra=new Set(a.map(x=>x%q)).size;
   const r0=new Set(seed.map(x=>x%q)).size;
   check(ra===Math.min(r0+a.length-seed.length,(q-1)/2),"unexpected local projection");
   if(ra!==Math.min(a.length,(q-1)/2))min=false;
  }
  if(min&&repairedAt===null)repairedAt=a.length;
 };
 verify();
 while(a.length<len){
  let x=a.at(-1)+4;
  while(x<=lim&&!legal(a,x))x+=4;
  check(x<=lim,"search limit");
  a.push(x);verify();
 }
 return {seed,repairedAt,len,max:a.at(-1)};
}
const cases=[prefix([1],32),prefix([1,37],32),prefix([1,29,57,85],24)];
check(cases[0].repairedAt===1&&cases[1].repairedAt===5&&cases[2].repairedAt===4,"repair times");
console.log(JSON.stringify(cases));
