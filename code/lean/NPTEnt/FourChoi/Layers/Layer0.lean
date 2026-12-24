/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.Layers.Minus0

/-! # Positive Choi forms at trace degree 0 -/

@[expose] public section

open scoped ComplexOrder Matrix
open NPTEnt.SymmetricPowerOccupation NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Trace0

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def transposeRows : Array Terms := #[(columnTerms 7 #[13196264119168, 13967317896064, 24476941511360, 30388353800896,
    30460640092480,     35729507567936, 66272473714720] #[11668472610004838855132255750400,
    -29554231128783792302724652800,     -31361116422481906488709881600,
    27876621046840809399867110400,     27876621046840809399867110400,
    -21381306872754559549186368000, -3771463962594525060940876800])]

private def transposeIds : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def transposeSummary (i : Fin 72) : Terms := transposeRows[transposeIds[i.val]?.getD 0]?.getD []

verify_ranges transposeRowsOK ((fun i ↦ normalize (fastRow rawTab rawKeys Layer0.transpose i) == transposeSummary i)) 72 2

private def transposeThrough : Terms := columnTerms 7 #[13196264119168, 13967317896064, 24476941511360, 30388353800896, 30460640092480,
    35729507567936, 66272473714720] #[840130027920348397569522414028800, -2127904641272433045796175001600,
    -2258000382418697267187111475200, 2007116715372538276790431948800,
    2007116715372538276790431948800, -1539454094838328287541418496000,
    -271545405306805804387743129600]

private theorem transposeThroughRows : joinList (List.ofFn transposeSummary) = transposeThrough := by decide +kernel

private theorem transposeThroughParts : joinList (List.ofFn fun i ↦ keepThrough ((supports i).tagged false (transposeWeights i))) = transposeThrough := by decide +kernel

theorem transposePositive : Positive (Sparse.eval transposeForm) := by
  apply @layer_positive 1 supports transposeWeights supports_valid tags_valid transposeHarmonic transposeMirror (Sparse.eval (features.raw Layer0.transpose)) (features.positive _ Layer0.transpose_positive homogeneous) _ transposeForm transposeReal
  rw [features.raw_rows rawTab rawKeys featureKeys _ transposeSummary (fun i ↦ beq_iff_eq.mp (transposeRowsOK i)),transposeThroughRows,transposeThroughParts]

end NPTEnt.FourChoi.Trace0
