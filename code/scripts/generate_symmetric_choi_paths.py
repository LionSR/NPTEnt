#!/usr/bin/env python3
"""Generate short adjacent-swap paths for the 25 ordered output labels."""
from collections import deque
from pathlib import Path
import argparse

def path(pair):
    goal=(0,0) if pair[0]==pair[1] else (0,1)
    todo=deque([(pair,[])])
    seen={pair}
    while todo:
        pair,steps=todo.popleft()
        if pair==goal:
            return steps
        for s in range(4):
            def swap(v):
                return s+1 if v==s else s if v==s+1 else v
            nxt=tuple(map(swap,pair))
            if nxt not in seen:
                seen.add(nxt)
                todo.append((nxt,steps+[s]))

def block():
    rows=[path((u,v)) for u in range(5) for v in range(5)]
    arr=', '.join('['+', '.join(map(str,p))+']' for p in rows)
    return f'''def outputPath (o : Fin 5 × Fin 5) : List (Fin 4) :=
  let paths : Array (List (Fin 4)) := #[{arr}]
  paths[o.1.val * 5 + o.2.val]?.getD []

theorem outputPath_spec : ∀ o : Fin 5 × Fin 5,
    outputWalk (outputPath o) o = if o.1 = o.2 then (0,0) else (0,1) := by
  decide +kernel
'''

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    p=Path(__file__).resolve().parents[2]/'code/lean/NPTEnt/SymmetricCertificate/KernelOrbit.lean'
    text=p.read_text()
    start=text.index('-- BEGIN OUTPUT PATHS')+len('-- BEGIN OUTPUT PATHS')
    end=text.index('-- END OUTPUT PATHS')
    new=text[:start]+chr(10)+block()+chr(10)+text[end:]
    if args.check:
        if new!=text:
            raise SystemExit('Output paths differ')
    else:
        p.write_text(new)
    print('Output paths '+('match' if args.check else 'written'))
