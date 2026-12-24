module

public import NPTEnt.SymmetricCertificate.FiveData

/-! # An explicit rational auxiliary matrix in dimension five

The sparse table is indexed by colored profiles, modulo permutations of modes
and transpose. Its values are the integer-scaled entries; the common
denominator is `974400000000`. No positivity is claimed in this file.
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix NPTEnt.SymmetricPowerOccupation
namespace NPTEnt.SymmetricCertificate.Five

abbrev Index := Coordinate 15 5

/-- Bounded binary lookup. Missing keys denote zero. -/
def lookup (data : Array (ℕ × ℤ)) (key : ℕ) : ℤ :=
  go (data.size + 1) 0 data.size
where
  go : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let cell := data[mid]?.getD (0,0)
      if key = cell.1 then cell.2
      else if key < cell.1 then go fuel lo mid else go fuel (mid+1) hi
    else 0

def color (x y : Index) (t : Fin 5) : ℕ :=
  occupation five x.1.1 t + 16 * occupation five y.1.2 t +
    (if x.2.1 = t then 256 else 0) + (if x.2.2 = t then 512 else 0) +
    1024 * occupation five y.1.1 t + 16384 * occupation five x.1.2 t +
    (if y.2.1 = t then 262144 else 0) + (if y.2.2 = t then 524288 else 0)

def pack : List ℕ → ℕ
  | [] => 0
  | a :: as => a + 1048576 * pack as

def profile (x y : Index) : ℕ := pack ((List.ofFn (color x y)).mergeSort (· ≤ ·))

def key (x y : Index) : ℕ := min (profile x y) (profile y x)

def q (x y : Index) : ℤ :=
  if weight five x = weight five y then FiveData.lookupTree (key x y) FiveData.tree else 0

def j (x y : Index) : ℤ :=
  18750000 * leftChoi five (x.1.1,x.2.1) (y.1.1,y.2.1) *
    rightChoi five (x.1.2,x.2.2) (y.1.2,y.2.2)

def Q : Matrix Index Index ℚ := fun x y ↦ (q x y : ℚ) / 974400000000

def J : Matrix Index Index ℚ := choi five (18750000 / 974400000000)

theorem q_symmetric (x y : Index) : q y x = q x y := by
  by_cases h : weight five x = weight five y
  · unfold q
    rw [if_pos h, if_pos h.symm]
    congr 1
    exact min_comm _ _
  · simp [q, h, Ne.symm h]

theorem Q_transpose : Q.transpose = Q := by
  ext x y
  simp [Q, q_symmetric]

theorem Q_supported : Supported (weight five) Q := by
  intro x y hxy
  simp [Q, q, hxy]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem local_support : LocalSupport five := by
  unfold LocalSupport
  decide +kernel

theorem J_supported : Supported (weight five) J := choi_supported _ _ local_support

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem local_symmetric : ∀ a c : Fin 15, ∀ i k : Fin 5,
    leftChoi five (a,i) (c,k) = leftChoi five (c,k) (a,i) ∧
    rightChoi five (a,i) (c,k) = rightChoi five (c,k) (a,i) := by
  decide +kernel

theorem J_transpose : J.transpose = J := by
  ext x y
  simp only [Matrix.transpose_apply, J, choi]
  rw [(local_symmetric y.1.1 x.1.1 y.2.1 x.2.1).1,
    (local_symmetric y.1.2 x.1.2 y.2.2 x.2.2).2]

end NPTEnt.SymmetricCertificate.Five
