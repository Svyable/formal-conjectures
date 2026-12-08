const groups=[[311,313,317],[431,433,439],[601,607,613]];
const check=(b)=>{if(!b)throw Error("beat-gap fixture failed");};
const prime=p=>p>=2&&Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(q=>p%q!==0);
let offsets=0;
for(const p of groups){
  check(p.every(prime));
  const q=p.map(x=>x*x), h=q.map(x=>(x-1)/2), r=[h[0],1,Math.floor(q[2]/4)];
  const gap=q[2]-q[0], H=Math.floor(q[0]*q[0]/(20*gap));
  check(20*gap<=q[0]&&20*H*gap<=q[0]*q[0]);
  const local=(j,i)=>{const u=(r[i]+j)%q[i];return 1<=u&&u<=h[i];};
  for(let j=1;j<=H;j++){check(!p.every((_,i)=>local(j,i)));offsets++;}
}
console.log(JSON.stringify({triples:groups.length,offsets}));
