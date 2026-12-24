module

public import NPTEnt.SymmetricCertificate.Entries

/-! # Input transposes and their signed-weight support

`inputTranspose` transposes both input systems in the input-first Choi
ordering. `dualTranspose` additionally exchanges the two auxiliary inputs;
this is the ordering used by the full occupation-weight verifier.
-/

@[expose] public section

namespace NPTEnt.SymmetricCertificate
open SymmetricPowerOccupation
variable {r d : ℕ}

def inputTranspose {R : Type*} (A : Matrix (Coordinate r d) (Coordinate r d) R) :
    Matrix (Coordinate r d) (Coordinate r d) R := fun x y ↦ A (y.1,x.2) (x.1,y.2)

def swapInput (x : Coordinate r d) : Coordinate r d := ((x.1.2,x.1.1),x.2)

def dualTranspose {R : Type*} (A : Matrix (Coordinate r d) (Coordinate r d) R) :
    Matrix (Coordinate r d) (Coordinate r d) R :=
  (inputTranspose A).submatrix swapInput swapInput

def dualWeight (m : Model r d) (x : Coordinate r d) : Fin d → ℤ := fun t ↦
  -(occupation m x.1.1 t : ℤ) + occupation m x.1.2 t + outputWeight x.2 t

theorem inputTranspose_supported (m : Model r d)
    (A : Matrix (Coordinate r d) (Coordinate r d) ℚ) (h : Supported (weight m) A) :
    Supported (dualWeight m) (inputTranspose A) := by
  intro x y hxy
  apply h
  intro he
  apply hxy
  funext t
  have ht := congrFun he t
  dsimp [weight, dualWeight] at *
  linarith

theorem dualTranspose_supported (m : Model r d)
    (A : Matrix (Coordinate r d) (Coordinate r d) ℚ) (h : Supported (weight m) A) :
    Supported (weight m) (dualTranspose A) := by
  intro x y hxy
  apply inputTranspose_supported m A h (swapInput x) (swapInput y)
  intro he
  apply hxy
  funext t
  have ht := congrFun he t
  dsimp [weight, dualWeight, swapInput] at *
  linarith

theorem inputTranspose_transpose {R : Type*}
    (A : Matrix (Coordinate r d) (Coordinate r d) R) (h : A.transpose = A) :
    (inputTranspose A).transpose = inputTranspose A := by
  ext x y
  exact congrFun (congrFun h (y.1,x.2)) (x.1,y.2)

theorem dualTranspose_transpose {R : Type*}
    (A : Matrix (Coordinate r d) (Coordinate r d) R) (h : A.transpose = A) :
    (dualTranspose A).transpose = dualTranspose A := by
  exact congrArg (fun B ↦ B.submatrix swapInput swapInput) (inputTranspose_transpose A h)

end NPTEnt.SymmetricCertificate
