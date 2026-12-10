// Exact integer-grid regression for the torus isolation geometry.
// Node.js; no dependencies. This samples configurations, not a proof.
function check(){
  let state=93007;
  function rand(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*n)}
  const mod=(a,m)=>((a%m)+m)%m;
  const u=256, den=15360, M=u*den;
  let checked=0, probes=0, rank1=0,rank2=0,maxBlocks=0,zeroLength=0,repeatedCharacter=0;
  function run(d,count){
    for(let c=0;c<count;c++){
      const r=1+rand(8), blocks=[], end=new Map();
      maxBlocks=Math.max(maxBlocks,r);
      const forced=rand(r);
      for(let j=0;j<r;j++){
        const a=d===1?[1+rand(5)]:[1+rand(5),rand(5)];
        const key=a.join(",");
        if(end.has(key))repeatedCharacter++;
        const b=(end.has(key)?end.get(key):-12+rand(25))+rand(4);
        const l=j===forced?8:rand(9);
        if(l===0)zeroLength++;
        end.set(key,b+l);blocks.push({a,b,l});
      }
      function witness(z){
        probes++;
        let hits=0;
        for(const {a,b,l} of blocks){
          const t=mod(u*a.reduce((s,v,k)=>s+v*z[k],0)+b*den,M);
          if(t===0||t+l*den===M)return false;
          if(t+l*den>M)hits++;
        }
        return hits===1;
      }
      let ok=false;
      if(d===1){
        for(let x=0;x<den&&!ok;x++)ok=witness([x]);
      }else{
        for(let k=0;k<100000&&!ok;k++)ok=witness([rand(den),rand(den)]);
      }
      if(!ok)throw new Error("No strict singleton witness: "+JSON.stringify({d,blocks}));
      checked++; if(d===1)rank1++;else rank2++;
    }
  }
  run(1,1024);run(2,512);
  return {checked,rank1,rank2,probes,u,den,maxBlocks,zeroLength,repeatedCharacter};
}
console.log(JSON.stringify(check()));
