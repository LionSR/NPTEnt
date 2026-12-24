/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.Layers.Features0

/-! # Positive Choi forms at trace degree 0 -/

@[expose] public section

open scoped ComplexOrder Matrix
open NPTEnt.SymmetricPowerOccupation NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Trace0

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def plusRows : Array Terms := #[(columnTerms 7 #[13196264119168, 13967317896064, 24476941511360, 30388353800896,
    30460640092480,     35729507567936, 66272473714720] #[8852201347533754838855132255750400,
    -29554231128783792302724652800,     -8338247401943927541486681774105600,
    -88536787754980743929831413132800,     -88536787754980743929831413132800,
    32782036408595937880036254835200,     145214519593371704301983661504000])]

private def plusIds : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def plusSummary (i : Fin 72) : Terms := plusRows[plusIds[i.val]?.getD 0]?.getD []

verify_ranges plusRowsOK ((fun i ↦ normalize (fastRow rawTab rawKeys Layer0.plus i) == plusSummary i)) 72 2

private def plusThrough : Terms := columnTerms 7 #[13196264119168, 13967317896064, 24476941511360, 30388353800896, 30460640092480,
    35729507567936, 66272473714720] #[637358497022430348397569522414028800, -2127904641272433045796175001600,
    -600353812939962782987041087735603200, -6374648718358613562947861745561600,
    -6374648718358613562947861745561600, 2360306621418907527362610348134400,
    10455445410722762709742823628288000]

private theorem plusThroughRows : joinList (List.ofFn plusSummary) = plusThrough := by decide +kernel

private theorem plusThroughParts : joinList (List.ofFn fun i ↦ keepThrough ((supports i).tagged false (plusWeights i))) = plusThrough := by decide +kernel

theorem plusPositive : Positive (Sparse.eval plusForm) := by
  apply @layer_positive 1 supports plusWeights supports_valid tags_valid plusHarmonic plusMirror (Sparse.eval (features.raw Layer0.plus)) (features.positive _ Layer0.plus_positive homogeneous) _ plusForm plusReal
  rw [features.raw_rows rawTab rawKeys featureKeys _ plusSummary (fun i ↦ beq_iff_eq.mp (plusRowsOK i)),plusThroughRows,plusThroughParts]

end NPTEnt.FourChoi.Trace0
