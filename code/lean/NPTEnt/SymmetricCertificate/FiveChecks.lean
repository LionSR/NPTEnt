import NPTEnt.SymmetricCertificate.KernelOrbit
import NPTEnt.SymmetricCertificate.Checks.Five0
import NPTEnt.SymmetricCertificate.Checks.Five1
import NPTEnt.SymmetricCertificate.Checks.Five2
import NPTEnt.SymmetricCertificate.Checks.Five3
import NPTEnt.SymmetricCertificate.Checks.Five4
import NPTEnt.SymmetricCertificate.Checks.Five5
import NPTEnt.SymmetricCertificate.Checks.Five6
import NPTEnt.SymmetricCertificate.Checks.Five7
import NPTEnt.SymmetricCertificate.Checks.Five8
import NPTEnt.SymmetricCertificate.Checks.Five9
import NPTEnt.SymmetricCertificate.Checks.Five10
import NPTEnt.SymmetricCertificate.Checks.Five11
import NPTEnt.SymmetricCertificate.Checks.Five12
import NPTEnt.SymmetricCertificate.Checks.Five13
import NPTEnt.SymmetricCertificate.Checks.Five14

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
