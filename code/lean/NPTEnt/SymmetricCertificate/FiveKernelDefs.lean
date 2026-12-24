module

public import NPTEnt.SymmetricCertificate.Five
public import Mathlib.Data.List.Sort

@[expose] public section

open NPTEnt.SymmetricPowerOccupation
open scoped BigOperators
open Matrix
namespace NPTEnt.SymmetricCertificate.Five

def kernelSum (x : Index) (o : Fin 5 × Fin 5) : ℤ :=
  sumZ fun a : Fin 15 ↦ (j x ((a,a),o) - q x ((a,a),o)) * inputCoeff five a

/-- Insertion into a sorted list of natural numbers. -/
def insertSorted (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertSorted a l

/-- Insertion sort. The bodies of the sorting functions of core and Mathlib are not visible
to an importing module, so the kernel evaluates this one instead. -/
def kernelSort : List ℕ → List ℕ
  | [] => []
  | a :: l => insertSorted a (kernelSort l)

theorem orderedInsert_eq_insertSorted (a : ℕ) (l : List ℕ) :
    l.orderedInsert (· ≤ ·) a = insertSorted a l := by
  induction l with
  | nil => rw [List.orderedInsert_nil, insertSorted]
  | cons b l ih => rw [List.orderedInsert_cons, ih, insertSorted]

theorem mergeSort_eq_kernelSort (l : List ℕ) : l.mergeSort (· ≤ ·) = kernelSort l := by
  rw [List.mergeSort_eq_insertionSort]
  induction l with
  | nil => rw [List.insertionSort_nil, kernelSort]
  | cons a l ih => rw [List.insertionSort_cons, ih, orderedInsert_eq_insertSorted, kernelSort]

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
