/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.Layers.Group7

/-! # Positive Choi forms at trace degree 7 -/

@[expose] public section

open scoped ComplexOrder Matrix
open NPTEnt.SymmetricPowerOccupation NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Trace7

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def features : Features 7 := ⟨2, #[0, 3, 12, 2, 14, 8, 11], #[4357, 262, 262, 4102, 7, 4102, 7]⟩

private def side (i : Fin 7) := allModes fun j : Fin features.slots ↦ decide (features.label i j = 1 ↔ 2 ≤ j.val)

verify_ranges sides (side) 7 7

theorem homogeneous (i j : Fin 7) (t : Fin features.slots) : features.label i t = 1 ↔ features.label j t = 1 :=
  (of_decide_eq_true (of_allModes (sides i) t)).trans (of_decide_eq_true (of_allModes (sides j) t)).symm

def rawKeys : Array ℕ := #[208322222676714786448437652, 458057899259041548516143030, 598048628021355370085121574,
    1314986441131293434223309485, 2109651165464940038884551446, 2500859396253095499212016722,
    2783667707826479259905800418, 3548813075035021608582892114, 3578012829986823138127505978,
    3762772756182652398905785034, 4638690815630741651764224565, 6056358121081934606011268477,
    6120715140702800782322994895, 7179433435310852809535621039, 7803113086673390886341901335,
    8273566602449807985545852635, 10187884726645483381943021743, 10271710989456554065073907611,
    35938353304645703901843168647, 36234055300687455212231534419, 38105094254775069442650375307,
    42602668165748155018266679229, 45171203928002085986756311849, 47420367501635586828958670501,
    47810543901884131181356802377]

def rawTab : Array ℕ := #[845537343570432, 4237590963161351, 4793935357087751, 3388750755988996, 6776385004902162,
    3664723963153156, 6215642631312402]

verify_ranges featureKeysPrivate (features.keyRow rawTab rawKeys) 7 3

theorem featureKeys : ∀ i, features.keyRow rawTab rawKeys i = true := featureKeysPrivate

end NPTEnt.FourChoi.Trace7
