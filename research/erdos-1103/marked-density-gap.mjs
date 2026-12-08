// Exact verification of finite marked CRT profiles by conditional expectation.
const requireThat=(ok,msg)=>{if(!ok)throw Error(msg);};
const primes=z=>Array.from({length:z-1},(_,i)=>i+2).filter(p=>{
  for(let d=2;d*d<=p;d++)if(p%d===0)return false;
  return true;
});
function fixture(k,z,cleanup=false){
  const reserve=cleanup?primes(z).filter(p=>p>z/2):[];
  const data=primes(cleanup?Math.floor(z/2):z).filter(p=>p!==2).map(p=>{
    const q=p*p,r=Math.min(k,(q-1)/2);
    return {p,q,r,a:q-r-2,b:q-3};
  });
  let num=1n,den=1n;
  for(const {q,a,b} of data){
    num*=BigInt(q*a+b-a);den*=BigInt(q*b);
  }
  const cap=cleanup?BigInt((k-1)*reserve.length):8n;
  const N=Number(cap*den/(16n*num));
  requireThat(Number.isSafeInteger(N)&&N<2_000_000,"fixture too big");
  requireThat(16n*BigInt(N)*num<=cap*den,"initial exact expectation");
  const prob=(u,q,a,b)=>u===0||u===q-1?0:u===1?b:a;
  let remaining=Array.from({length:N},(_,i)=>{
    const j=4*(i+1);
    let prod=1n,zeros=0;
    for(const {q,a,b} of data){const f=prob((1+j)%q,q,a,b);if(f===0)zeros++;else prod*=BigInt(f);}
    return {j,prod,zeros};
  });
  const initial=remaining.reduce((v,e)=>v+(e.zeros?0n:e.prod),0n);
  const fullDen=data.reduce((v,e)=>v*BigInt(e.b),1n);
  requireThat(16n*initial<=cap*fullDen,"exact marked expectation bound");
  let nontrivial=0,constraints=0;
  const rows=[];
  for(const {p,q,r,a,b} of data){
    const weights=new Map();
    let expected=0n;
    for(const e of remaining){
      const u=(1+e.j)%q,f=prob(u,q,a,b);
      if(f===0)e.zeros--;else e.prod/=BigInt(f);
      const w=e.zeros?0n:e.prod;
      weights.set(u,(weights.get(u)??0n)+w);
      expected+=w*BigInt(f);
    }
    const choices=[];
    for(let u=2;u<=(q-1)/2;u++){
      const v=q-u;
      // Include the opposite of the heavier class, which that inclusion forbids.
      const wu=weights.get(u)??0n,wv=weights.get(v)??0n;
      choices.push(wu>=wv?[v,wu]:[u,wv]);
    }
    choices.sort((x,y)=>x[1]===y[1]?x[0]-y[0]:x[1]>y[1]?-1:1);
    const R=new Set([1,...choices.slice(0,r-1).map(x=>x[0])]);
    requireThat(R.size===r&&!R.has(0)&&!Array.from(R).some(x=>R.has(q-x)),"seed profile");
    rows.push({q,R});
    const old=remaining.length;
    remaining=remaining.filter(e=>{const u=(1+e.j)%q;return u!==0&&!R.has(q-u);});
    const next=remaining.reduce((v,e)=>v+(e.zeros?0n:e.prod),0n);
    requireThat(next*BigInt(b)<=expected,"conditional expectation");
    if(old>remaining.length)nontrivial++;
    constraints+=old;
    // Exercise the second stage even if more first-stage exclusions are available.
    if(cleanup&&remaining.length>0&&16n*BigInt(remaining.length)<=cap)break;
  }

  const afterMain=remaining.length;
  let last=remaining.map(e=>e.j),used=0;
  while(last.length){
    let bestIndex=-1,bestDiv=Infinity;
    for(let i=0;i<reserve.length;i++){
      const q=reserve[i]**2;
      let count=0;
      for(const j of last)if(j%q===0)count++;
      if(count<bestDiv){bestIndex=i;bestDiv=count;}
    }
    requireThat(bestIndex>=0&&2*bestDiv<=last.length,"available cleanup prime");
    const p=reserve.splice(bestIndex,1)[0],q=p*p,r=Math.min(k,(q-1)/2);
    requireThat(r===k,"unsaturated cleanup profile");
    const hits=new Map(),groups=new Map();
    for(const j of last){
      const u=(1+j)%q;
      if(u===0||u===1||u===q-1)continue;
      hits.set(u,(hits.get(u)??0)+1);
      const key=Math.min(u,q-u);
      groups.set(key,0);
    }
    const choices=Array.from(groups.keys(),u=>{
      const v=q-u,wu=hits.get(u)??0,wv=hits.get(v)??0;
      return wu>=wv?[v,wu]:[u,wv];
    }).sort((x,y)=>y[1]-x[1]||x[0]-y[0]);
    const R=new Set([1,...choices.slice(0,k-1).map(x=>x[0])]);
    for(let u=2;R.size<k;u++)if(!R.has(q-u))R.add(u);
    requireThat(R.size===k&&!Array.from(R).some(x=>R.has(q-x)),"cleanup profile");
    rows.push({q,R});
    const next=last.filter(j=>{const u=(1+j)%q;return u!==0&&!R.has(q-u);});
    requireThat(last.length-next.length>=Math.min(k-1,last.length/4),"cleanup removes required count");
    last=next;used++;
  }
  requireThat(last.length===0,"the chosen profiles leave no survivor");
  let replayed=0;
  for(let j=1;j<=4*N;j++){
    if(j%4!==0)continue;
    requireThat(rows.some(({q,R})=>{const u=(1+j)%q;return !u||R.has(q-u);}),"direct gap replay");
    replayed++;
  }
  return {k,z,primes:data.length,excludedThrough:4*N,nontrivial,checks:constraints,replayed,afterMain,used};
}
console.log(JSON.stringify({
  density:[[8,17],[16,23],[32,35],[64,47],[128,67],[256,95],[512,133],[1024,190]].map(([k,z])=>fixture(k,z)),
  cleanup:[[16,73],[32,113],[64,157],[128,227],[256,313]].map(([k,z])=>fixture(k,z,true))
}));
