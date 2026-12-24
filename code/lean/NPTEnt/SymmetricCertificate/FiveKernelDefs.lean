import NPTEnt.SymmetricCertificate.Five

open NPTEnt.SymmetricPowerOccupation
open scoped BigOperators
open Matrix
namespace NPTEnt.SymmetricCertificate.Five

def kernelSum (x : Index) (o : Fin 5 × Fin 5) : ℤ :=
  sumZ fun a : Fin 15 ↦ (j x ((a,a),o) - q x ((a,a),o)) * inputCoeff five a

def kernelOK (a : Fin 15) : Bool := allModes fun b : Fin 15 ↦
  allModes fun i : Fin 5 ↦ allModes fun j : Fin 5 ↦
  allModes fun u : Fin 5 ↦ allModes fun v : Fin 5 ↦
    if weight five ((a,b),(i,j)) = outputWeight (u,v) then
      decide (kernelSum ((a,b),(i,j)) (u,v) = 0) else true

def kernelSeedsOK (a : Fin 15) : Bool := allModes fun b : Fin 15 ↦
  allModes fun i : Fin 5 ↦ allModes fun j : Fin 5 ↦
    (if weight five ((a,b),(i,j)) = outputWeight (0,0) then
      decide (kernelSum ((a,b),(i,j)) (0,0) = 0) else true) &&
    (if weight five ((a,b),(i,j)) = outputWeight (0,1) then
      decide (kernelSum ((a,b),(i,j)) (0,1) = 0) else true)

theorem J_entry (x y : Index) : J x y = (j x y : ℚ) / 974400000000 := by
  simp only [J, choi, j, Int.cast_mul, Int.cast_ofNat]
  ring

end NPTEnt.SymmetricCertificate.Five
