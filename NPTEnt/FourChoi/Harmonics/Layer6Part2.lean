/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer6Part1

/-! # Mixed Laplacians at trace degree 6 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K6P8

def support : Array ℕ := #[1099780063249, 17592202821649, 17592187093249, 68987912449, 1099512680449, 17592186110224,
    4563403024, 68736258049, 1099511697424, 4311748624, 4296020224, 68719546624]

def plus : Array ℤ := #[-58566439112335534890309082641491616, 46835158116026353570426959787784544,
    -162845504882476161301212013653871680, 60421710837796754024997267751544160,
    232410484723880920426548145455913920, 34071311530706281909813257144225120,
    -20274899356375319908467974710813344, -71330285697655606550922785285051040,
    -44979886390565134435738774677732000, 6075499950715152206716035896505696,
    40952785944079845517342605802522560, -7511052771055248247854272067253920]

def minus : Array ℤ := #[86752645540291684890309082641491616, -59644455004838203570426959787784544,
    190506682235225661301212013653871680, -75280782892447004024997267751544160,
    -358482444809011420426548145455913920, -38681507756164531909813257144225120,
    23863803794270669908467974710813344, 107715592788965356550922785285051040,
    71116317652682884435738774677732000, -12735471342011802206716035896505696,
    -44038236078906345517342605802522560, 2900856545596998247854272067253920]

def transpose : Array ℤ := #[-33741786510297780372950084869731840, -2246776179011047603348768310146560,
    52885184935004923018306585104000000, -2282541125841269039561097853785600,
    170991473677330170904311522202444800, -10156293708662952231961426993681920,
    -10013233921342066487112108819125760, -41651304039949685001562743553267200,
    -33777551457128001809162414413370880, -2139481338520383294711779679229440,
    52348710732551601475121641949414400, -2103716391690161858499450135590400]

private def d0 : Differential where
  targets := #[555, 651, 1015]
  masks := #[2, 1, 1, 4, 2, 1, 1, 4, 2, 2, 4, 4]
  rows := #[257, 256, 256, 258, 257, 1024, 256, 258, 1025, 257, 258, 1026]
  columns := #[73750863436448001, 74595301251612928, 291327743374065923]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len12 : Covers (d0.rowOK support 0) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len12

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[222, 406, 483]
  masks := #[1, 1, 1, 2, 2, 1, 4, 2, 4, 4, 4, 2]
  rows := #[256, 1024, 256, 257, 257, 256, 258, 1025, 258, 1026, 258, 257]
  columns := #[73466077090218240, 75158246910066947, 74876780523553030]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len12 : Covers (d2.rowOK support 2) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len12

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[186, 290, 345]
  masks := #[1, 1, 2, 2, 1, 4, 4, 2, 1, 4, 4, 2]
  rows := #[1024, 256, 257, 1025, 256, 258, 1026, 257, 256, 258, 258, 257]
  columns := #[74310510559953920, 75154948425449730, 74873482038870277]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len12 : Covers (d3.rowOK support 3) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len12

private theorem plusCols3_0 : Covers (d3.colOK support plus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem plusCols3 : ∀ i, d3.colOK support plus i = true :=
  Covers.all plusCols3_0

private theorem minusCols3_0 : Covers (d3.colOK support minus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem minusCols3 : ∀ i, d3.colOK support minus i = true :=
  Covers.all minusCols3_0

private theorem transposeCols3_0 : Covers (d3.colOK support transpose) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols3 : ∀ i, d3.colOK support transpose i = true :=
  Covers.all transposeCols3_0

theorem plus_harmonic : HarmonicKernel (Sparse.eval (poly support plus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 plusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 plusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 plusCols3

theorem minus_harmonic : HarmonicKernel (Sparse.eval (poly support minus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 minusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 minusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 minusCols3

theorem transpose_harmonic : HarmonicKernel (Sparse.eval (poly support transpose)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 transposeCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 transposeCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 transposeCols3

end K6P8

namespace K6P9

def support : Array ℕ := #[17592187092994, 68987912194, 17592186109969, 4563402769, 4296019969, 68719546369, 4295036944]

def plus : Array ℤ := #[140808036410711354392810316480861280, -56481249719623841049614682601708560,
    -73346607057841343718253809377539104, 85116962467784009805648413925972960,
    -312622312899672366929012704426447680, 85116962467784009805648413925972960,
    45501070086377671424672858100094944]

def minus : Array ℤ := #[-169281028994925854392810316480861280, 71475624312851591049614682601708560,
    91036705249266443718253809377539104, -116621468256480509805648413925972960,
    440156092656699366929012704426447680, -116621468256480509805648413925972960,
    -64706924880043771424672858100094944]

def transpose : Array ℤ := #[-122729332807178785345760225456256000, 19507989482504133028197986801548800,
    40152258147439063491710434532490240, 44697374877162253232968278250060800,
    -262502853350819532221237364853401600, 44697374877162253232968278250060800,
    43561095694731455797653817320668160]

private def d0 : Differential where
  targets := #[222, 406, 483]
  masks := #[1, 2, 1, 5, 6, 2, 4]
  rows := #[512, 513, 1280, 16908544, 16908545, 1281, 1282]
  columns := #[1112480547328, 5519050015233, 5523344982275]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len7 : Covers (d0.rowOK support 0) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len7

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len7 : Covers (d2.rowOK support 2) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len7

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[116, 138]
  masks := #[1, 1, 2, 2, 2, 1, 2]
  rows := #[256, 1024, 257, 1025, 257, 256, 257]
  columns := #[1121053638912, 73747560656994562]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len7 : Covers (d3.rowOK support 3) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len7

private theorem plusCols3_0 : Covers (d3.colOK support plus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem plusCols3 : ∀ i, d3.colOK support plus i = true :=
  Covers.all plusCols3_0

private theorem minusCols3_0 : Covers (d3.colOK support minus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem minusCols3 : ∀ i, d3.colOK support minus i = true :=
  Covers.all minusCols3_0

private theorem transposeCols3_0 : Covers (d3.colOK support transpose) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols3 : ∀ i, d3.colOK support transpose i = true :=
  Covers.all transposeCols3_0

theorem plus_harmonic : HarmonicKernel (Sparse.eval (poly support plus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 plusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 plusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 plusCols3

theorem minus_harmonic : HarmonicKernel (Sparse.eval (poly support minus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 minusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 minusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 minusCols3

theorem transpose_harmonic : HarmonicKernel (Sparse.eval (poly support transpose)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 transposeCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 transposeCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 transposeCols3

end K6P9

namespace K6P10

def support : Array ℕ := #[1099512676354, 68736253954, 1099511693329, 4311744529, 4296016129, 68719542529, 4295033104]

def plus : Array ℤ := #[2030183597487198580952813380496890080, -519217930762837254176518845449188560,
    -821411064107709519531777752458728864, 46688125564150435753262001299864160,
    804995233704922329586727684399056320, 46688125564150435753262001299864160,
    -170336671853814553067997937139784096]

def minus : Array ℤ := #[1565210735806818169047186619503109920, -468489613956266870823481154550811440,
    -687833838326377130468222247541271136, 308747720018249314246737998700135840,
    -606759372178712829586727684399056320, 308747720018249314246737998700135840,
    59602330432092703067997937139784096]

def transpose : Array ℤ := #[540592184872252766235982317848006400, -131043261268685819545585564959734400,
    -212953045989399208883664915537388800, -16419139797509488053640058009068800,
    344182221524919079359371419964812800, -16419139797509488053640058009068800,
    -65552616345481918261146272391148800]

private def d0 : Differential where
  targets := #[186, 290, 345]
  masks := #[1, 2, 1, 5, 6, 2, 4]
  rows := #[512, 513, 1280, 16908544, 16908545, 1281, 1282]
  columns := #[1112480547328, 5519050015233, 5523344982275]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len7 : Covers (d0.rowOK support 0) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len7

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[116, 138]
  masks := #[1, 1, 2, 2, 2, 1, 2]
  rows := #[256, 1024, 257, 1025, 257, 256, 257]
  columns := #[1121053638912, 73747560656994562]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len7 : Covers (d2.rowOK support 2) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len7

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len7 : Covers (d3.rowOK support 3) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len7

private theorem plusCols3 : ∀ i, d3.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols3 : ∀ i, d3.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols3 : ∀ i, d3.colOK support transpose i = true := fun i ↦ Fin.elim0 i

theorem plus_harmonic : HarmonicKernel (Sparse.eval (poly support plus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 plusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 plusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 plusCols3

theorem minus_harmonic : HarmonicKernel (Sparse.eval (poly support minus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 minusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 minusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 minusCols3

theorem transpose_harmonic : HarmonicKernel (Sparse.eval (poly support transpose)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 transposeCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 transposeCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 transposeCols3

end K6P10

namespace K6P11

def support : Array ℕ := #[4296015874, 68719542274, 4295032849]

def plus : Array ℤ := #[-2626216265516330803473905858131593600, 437702710919388467245650976355265600,
    875405421838776934491301952710531200]

def minus : Array ℤ := #[-1114023088573640446526094141868406400, 185670514762273407754349023644734400,
    371341029524546815508698047289468800]

def transpose : Array ℤ := #[-697884276820129281966333019772217600, 116314046136688213661055503295369600,
    232628092273376427322111006590739200]

private def d0 : Differential where
  targets := #[116, 138]
  masks := #[3, 1, 2]
  rows := #[33620224, 1536, 1537]
  columns := #[100729088, 100794880]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_0

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0, 0]
  rows := #[0, 0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_0

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0, 0]
  rows := #[0, 0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_0

private theorem plusCols3 : ∀ i, d3.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols3 : ∀ i, d3.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols3 : ∀ i, d3.colOK support transpose i = true := fun i ↦ Fin.elim0 i

theorem plus_harmonic : HarmonicKernel (Sparse.eval (poly support plus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 plusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 plusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 plusCols3

theorem minus_harmonic : HarmonicKernel (Sparse.eval (poly support minus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 minusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 minusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 minusCols3

theorem transpose_harmonic : HarmonicKernel (Sparse.eval (poly support transpose)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 transposeCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 transposeCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 transposeCols3

end K6P11

end NPTEnt.FourChoi.Harmonics
