import NPTEnt.SymmetricCertificate.FiveKernelDefs
import Mathlib.Data.List.Sort

namespace NPTEnt.SymmetricCertificate.Five

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- Every second occupation in both canonical output sectors, for first occupation 12. -/
theorem kernel_row12 : kernelSeedsOK 12 = true := by
  -- Insertion sort is the kernel-reducible implementation of the same ordering.
  simp only [kernelSeedsOK, kernelSum, q, key, profile, List.mergeSort_eq_insertionSort]
  decide +kernel

end NPTEnt.SymmetricCertificate.Five
