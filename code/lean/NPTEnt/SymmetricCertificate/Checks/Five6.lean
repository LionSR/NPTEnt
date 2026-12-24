module

public import NPTEnt.SymmetricCertificate.FiveKernelDefs

@[expose] public section

namespace NPTEnt.SymmetricCertificate.Five

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- Every second occupation in both canonical output sectors, for first occupation 6. -/
theorem kernel_row6 : kernelSeedsOK 6 = true := by
  -- `kernelSort` is a kernel-reducible implementation of the same ordering.
  simp only [kernelSeedsOK, kernelSum, q, key, profile, mergeSort_eq_kernelSort]
  decide +kernel

end NPTEnt.SymmetricCertificate.Five
