module

public import NPTEnt.SymmetricCertificate.FiveKernelDefs

@[expose] public section

namespace NPTEnt.SymmetricCertificate.Five

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- Every second occupation in both canonical output sectors, for first occupation 2. -/
theorem kernel_row2 : kernelSeedsOK 2 = true := by
  -- `kernelSort` is a kernel-reducible implementation of the same ordering.
  simp only [kernelSeedsOK, kernelSum, q, key, profile, mergeSort_eq_kernelSort]
  decide +kernel

end NPTEnt.SymmetricCertificate.Five
