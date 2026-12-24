module

public import NPTEnt.SymmetricCertificate.KernelOrbit
public import NPTEnt.SymmetricCertificate.Checks.Five0
public import NPTEnt.SymmetricCertificate.Checks.Five1
public import NPTEnt.SymmetricCertificate.Checks.Five2
public import NPTEnt.SymmetricCertificate.Checks.Five3
public import NPTEnt.SymmetricCertificate.Checks.Five4
public import NPTEnt.SymmetricCertificate.Checks.Five5
public import NPTEnt.SymmetricCertificate.Checks.Five6
public import NPTEnt.SymmetricCertificate.Checks.Five7
public import NPTEnt.SymmetricCertificate.Checks.Five8
public import NPTEnt.SymmetricCertificate.Checks.Five9
public import NPTEnt.SymmetricCertificate.Checks.Five10
public import NPTEnt.SymmetricCertificate.Checks.Five11
public import NPTEnt.SymmetricCertificate.Checks.Five12
public import NPTEnt.SymmetricCertificate.Checks.Five13
public import NPTEnt.SymmetricCertificate.Checks.Five14

@[expose] public section

namespace NPTEnt.SymmetricCertificate.Five

/-- Exhaustive finite check, not a representative-sector claim. -/
theorem kernel_seeds_checked : ∀ a : Fin 15, kernelSeedsOK a = true := by
  intro a
  fin_cases a
  · exact kernel_row0
  · exact kernel_row1
  · exact kernel_row2
  · exact kernel_row3
  · exact kernel_row4
  · exact kernel_row5
  · exact kernel_row6
  · exact kernel_row7
  · exact kernel_row8
  · exact kernel_row9
  · exact kernel_row10
  · exact kernel_row11
  · exact kernel_row12
  · exact kernel_row13
  · exact kernel_row14

/-- All auxiliary rows and all ordered output pairs, by proved orbit transport. -/
theorem kernel_checked (x : Index) (o : Fin 5 × Fin 5) : kernelSum x o = 0 :=
  kernelSum_of_seeds kernel_seeds_checked x o

end NPTEnt.SymmetricCertificate.Five
