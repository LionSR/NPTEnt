/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.Layers.Plus0

/-! # Positive Choi forms at trace degree 0 -/

@[expose] public section

open scoped ComplexOrder Matrix
open NPTEnt.SymmetricPowerOccupation NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Trace0

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def minusRows : Array Terms := #[(columnTerms 7 #[13196264119168, 13967317896064, 24476941511360, 30388353800896,
    30460640092480,     35729507567936, 66272473714720] #[8828864402313745161144867744249600,
    29554231128783792302724652800,     -8816335000513572458513318225894400,
    88536787754980743929831413132800,     88536787754980743929831413132800,
    -32782036408595937880036254835200,     -145214519593371704301983661504000])]

private def minusIds : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def minusSummary (i : Fin 72) : Terms := minusRows[minusIds[i.val]?.getD 0]?.getD []

verify_ranges minusRowsOK ((fun i ↦ normalize (fastRow rawTab rawKeys Layer0.minus i) == minusSummary i)) 72 2

private def minusThrough : Terms := columnTerms 7 #[13196264119168, 13967317896064, 24476941511360, 30388353800896, 30460640092480,
    35729507567936, 66272473714720] #[635678236966589651602430477585971200, 2127904641272433045796175001600,
    -634776120036977217012958912264396800, 6374648718358613562947861745561600,
    6374648718358613562947861745561600, -2360306621418907527362610348134400,
    -10455445410722762709742823628288000]

private theorem minusThroughRows : joinList (List.ofFn minusSummary) = minusThrough := by decide +kernel

private theorem minusThroughParts : joinList (List.ofFn fun i ↦ keepThrough ((supports i).tagged false (minusWeights i))) = minusThrough := by decide +kernel

theorem minusPositive : Positive (Sparse.eval minusForm) := by
  apply @layer_positive 1 supports minusWeights supports_valid tags_valid minusHarmonic minusMirror (Sparse.eval (features.raw Layer0.minus)) (features.positive _ Layer0.minus_positive homogeneous) _ minusForm minusReal
  rw [features.raw_rows rawTab rawKeys featureKeys _ minusSummary (fun i ↦ beq_iff_eq.mp (minusRowsOK i)),minusThroughRows,minusThroughParts]

end NPTEnt.FourChoi.Trace0
