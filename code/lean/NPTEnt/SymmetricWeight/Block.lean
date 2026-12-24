module

public import NPTEnt.SymmetricWeight.Gram

/-!
# Full-weight block witness format

Entries are unnormalized integer occupation forms, not highest-weight
restrictions. A dyadic Gram factor is merely a witness: its residual is
checked exactly. Missing array entries default to zero, so they cannot
compromise soundness (but indexing coverage must be proved separately).
-/

@[expose] public section

open scoped ComplexOrder

namespace NPTEnt.SymmetricWeight

structure Block where
  weight : List ℤ
  form : ℕ
  order : ℕ
  scale : ℕ
  bits : ℕ
  entries : Array ℤ
  gramEntries : Array ℤ

/-- Row-major full integer form. -/
def Block.matrix (b : Block) : Matrix (Fin b.order) (Fin b.order) ℤ :=
  fun i j => b.entries[i.val * b.order + j.val]?.getD 0

/-- Scale the proposed dyadic factor to avoid rational arithmetic. -/
def Block.gram (b : Block) : Matrix (Fin b.order) (Fin b.order) ℤ :=
  fun i j => (b.scale : ℤ) * b.gramEntries[i.val * b.order + j.val]?.getD 0

/-- Tests `scale * (2^(2*bits) A - scale B Bᵀ)` for row dominance. -/
def Block.checked (b : Block) : Bool :=
  checkGramResidual ((2 : ℤ) ^ (2 * b.bits) * b.scale) b.matrix b.gram

theorem Block.posSemidef (b : Block) (h : b.checked = true) :
    (complexify b.matrix).PosSemidef :=
  posSemidef_of_checkGramResidual _ _ _ h

end NPTEnt.SymmetricWeight
