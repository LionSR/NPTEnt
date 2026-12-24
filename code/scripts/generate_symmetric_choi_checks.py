#!/usr/bin/env python3
"""Generate separately cacheable exact kernel-check modules (no solver)."""
from pathlib import Path
import argparse

ROOT=Path(__file__).resolve().parents[2]

def files():
    base='code/lean/NPTEnt/SymmetricCertificate/'
    for a in range(15):
        yield base+f'Checks/Five{a}.lean', f'''module

public import NPTEnt.SymmetricCertificate.FiveKernelDefs

@[expose] public section

namespace NPTEnt.SymmetricCertificate.Five

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- Every second occupation in both canonical output sectors, for first occupation {a}. -/
theorem kernel_row{a} : kernelSeedsOK {a} = true := by
  -- `kernelSort` is a kernel-reducible implementation of the same ordering.
  simp only [kernelSeedsOK, kernelSum, q, key, profile, mergeSort_eq_kernelSort]
  decide +kernel

end NPTEnt.SymmetricCertificate.Five
'''
    imports='module'+chr(10)+chr(10)+'public import NPTEnt.SymmetricCertificate.KernelOrbit'+chr(10)+''.join(f'public import NPTEnt.SymmetricCertificate.Checks.Five{a}'+chr(10) for a in range(15))
    cases=chr(10).join(f'  · exact kernel_row{a}' for a in range(15))
    yield base+'FiveChecks.lean', imports+'''
@[expose] public section

namespace NPTEnt.SymmetricCertificate.Five

/-- Exhaustive finite check, not a representative-sector claim. -/
theorem kernel_seeds_checked : ∀ a : Fin 15, kernelSeedsOK a = true := by
  intro a
  fin_cases a
'''+cases+'''

/-- All auxiliary rows and all ordered output pairs, by proved orbit transport. -/
theorem kernel_checked (x : Index) (o : Fin 5 × Fin 5) : kernelSum x o = 0 :=
  kernelSum_of_seeds kernel_seeds_checked x o

end NPTEnt.SymmetricCertificate.Five
'''

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    for rel,text in files():
        dest=ROOT/rel
        if args.check:
            if dest.read_text()!=text:
                raise SystemExit(f'{rel} differs')
        else:
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_text(text)
    print('Exact-check module sources '+('match' if args.check else 'written'))
