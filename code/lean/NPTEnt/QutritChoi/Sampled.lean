/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part27
public import NPTEnt.QutritChoi.Certificate

/-! # Summation of the radial evaluations over all highest weights -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet

set_option maxRecDepth 8192

structure Sampled where
  weight : Sector
  radial : RadialTable weight.a weight.b

def weighted (C : Sampled) (k : Kind) (s t : Flag) (g : Fin 33) : ℤ :=
  let w := C.weight
  let paths := List.finRange w.paths.size
  (formDen/(w.form k).denominator) *
    (paths.map fun i ↦ (paths.map fun j ↦ w.numerator k s t i j *
      fastPath C.radial w.paths[i] w.paths[j] g).sum).sum

theorem weighted_correct (C : Sampled) (k : Kind) (s t : Flag) (g : Fin 33) :
    weighted C k s t g = (formDen/(C.weight.form k).denominator) *
      sectorScore C.weight k s t harmonicDen g := by
  simp only [weighted,sectorScore,fastPath_correct]

/-- Select a single batch before evaluating its large radial integers. -/
def weightBatch : ℕ → List Sampled
  | 0 => [
    ⟨⟨2, 0, Data.Weight000.paths, Data.Weight000.difference, Data.Weight000.total, Data.Weight000.transpose,
    Data.Weight000.difference_checked, Data.Weight000.total_checked, Data.Weight000.transpose_checked⟩,Tables.radial000⟩,
    ⟨⟨0, 1, Data.Weight001.paths, Data.Weight001.difference, Data.Weight001.total, Data.Weight001.transpose,
    Data.Weight001.difference_checked, Data.Weight001.total_checked, Data.Weight001.transpose_checked⟩,Tables.radial001⟩,
    ⟨⟨3, 1, Data.Weight002.paths, Data.Weight002.difference, Data.Weight002.total, Data.Weight002.transpose,
    Data.Weight002.difference_checked, Data.Weight002.total_checked, Data.Weight002.transpose_checked⟩,Tables.radial002⟩,
    ⟨⟨1, 2, Data.Weight003.paths, Data.Weight003.difference, Data.Weight003.total, Data.Weight003.transpose,
    Data.Weight003.difference_checked, Data.Weight003.total_checked, Data.Weight003.transpose_checked⟩,Tables.radial003⟩,
    ⟨⟨4, 2, Data.Weight004.paths, Data.Weight004.difference, Data.Weight004.total, Data.Weight004.transpose,
    Data.Weight004.difference_checked, Data.Weight004.total_checked, Data.Weight004.transpose_checked⟩,Tables.radial004⟩,
    ⟨⟨2, 3, Data.Weight005.paths, Data.Weight005.difference, Data.Weight005.total, Data.Weight005.transpose,
    Data.Weight005.difference_checked, Data.Weight005.total_checked, Data.Weight005.transpose_checked⟩,Tables.radial005⟩]
  | 1 => [
    ⟨⟨0, 4, Data.Weight006.paths, Data.Weight006.difference, Data.Weight006.total, Data.Weight006.transpose,
    Data.Weight006.difference_checked, Data.Weight006.total_checked, Data.Weight006.transpose_checked⟩,Tables.radial006⟩,
    ⟨⟨5, 3, Data.Weight007.paths, Data.Weight007.difference, Data.Weight007.total, Data.Weight007.transpose,
    Data.Weight007.difference_checked, Data.Weight007.total_checked, Data.Weight007.transpose_checked⟩,Tables.radial007⟩,
    ⟨⟨3, 4, Data.Weight008.paths, Data.Weight008.difference, Data.Weight008.total, Data.Weight008.transpose,
    Data.Weight008.difference_checked, Data.Weight008.total_checked, Data.Weight008.transpose_checked⟩,Tables.radial008⟩,
    ⟨⟨1, 5, Data.Weight009.paths, Data.Weight009.difference, Data.Weight009.total, Data.Weight009.transpose,
    Data.Weight009.difference_checked, Data.Weight009.total_checked, Data.Weight009.transpose_checked⟩,Tables.radial009⟩,
    ⟨⟨6, 4, Data.Weight010.paths, Data.Weight010.difference, Data.Weight010.total, Data.Weight010.transpose,
    Data.Weight010.difference_checked, Data.Weight010.total_checked, Data.Weight010.transpose_checked⟩,Tables.radial010⟩,
    ⟨⟨4, 5, Data.Weight011.paths, Data.Weight011.difference, Data.Weight011.total, Data.Weight011.transpose,
    Data.Weight011.difference_checked, Data.Weight011.total_checked, Data.Weight011.transpose_checked⟩,Tables.radial011⟩]
  | 2 => [
    ⟨⟨2, 6, Data.Weight012.paths, Data.Weight012.difference, Data.Weight012.total, Data.Weight012.transpose,
    Data.Weight012.difference_checked, Data.Weight012.total_checked, Data.Weight012.transpose_checked⟩,Tables.radial012⟩,
    ⟨⟨7, 5, Data.Weight013.paths, Data.Weight013.difference, Data.Weight013.total, Data.Weight013.transpose,
    Data.Weight013.difference_checked, Data.Weight013.total_checked, Data.Weight013.transpose_checked⟩,Tables.radial013⟩,
    ⟨⟨5, 6, Data.Weight014.paths, Data.Weight014.difference, Data.Weight014.total, Data.Weight014.transpose,
    Data.Weight014.difference_checked, Data.Weight014.total_checked, Data.Weight014.transpose_checked⟩,Tables.radial014⟩,
    ⟨⟨3, 7, Data.Weight015.paths, Data.Weight015.difference, Data.Weight015.total, Data.Weight015.transpose,
    Data.Weight015.difference_checked, Data.Weight015.total_checked, Data.Weight015.transpose_checked⟩,Tables.radial015⟩,
    ⟨⟨8, 6, Data.Weight016.paths, Data.Weight016.difference, Data.Weight016.total, Data.Weight016.transpose,
    Data.Weight016.difference_checked, Data.Weight016.total_checked, Data.Weight016.transpose_checked⟩,Tables.radial016⟩,
    ⟨⟨6, 7, Data.Weight017.paths, Data.Weight017.difference, Data.Weight017.total, Data.Weight017.transpose,
    Data.Weight017.difference_checked, Data.Weight017.total_checked, Data.Weight017.transpose_checked⟩,Tables.radial017⟩]
  | 3 => [
    ⟨⟨4, 8, Data.Weight018.paths, Data.Weight018.difference, Data.Weight018.total, Data.Weight018.transpose,
    Data.Weight018.difference_checked, Data.Weight018.total_checked, Data.Weight018.transpose_checked⟩,Tables.radial018⟩,
    ⟨⟨9, 7, Data.Weight019.paths, Data.Weight019.difference, Data.Weight019.total, Data.Weight019.transpose,
    Data.Weight019.difference_checked, Data.Weight019.total_checked, Data.Weight019.transpose_checked⟩,Tables.radial019⟩,
    ⟨⟨7, 8, Data.Weight020.paths, Data.Weight020.difference, Data.Weight020.total, Data.Weight020.transpose,
    Data.Weight020.difference_checked, Data.Weight020.total_checked, Data.Weight020.transpose_checked⟩,Tables.radial020⟩,
    ⟨⟨5, 9, Data.Weight021.paths, Data.Weight021.difference, Data.Weight021.total, Data.Weight021.transpose,
    Data.Weight021.difference_checked, Data.Weight021.total_checked, Data.Weight021.transpose_checked⟩,Tables.radial021⟩,
    ⟨⟨10, 8, Data.Weight022.paths, Data.Weight022.difference, Data.Weight022.total, Data.Weight022.transpose,
    Data.Weight022.difference_checked, Data.Weight022.total_checked, Data.Weight022.transpose_checked⟩,Tables.radial022⟩,
    ⟨⟨8, 9, Data.Weight023.paths, Data.Weight023.difference, Data.Weight023.total, Data.Weight023.transpose,
    Data.Weight023.difference_checked, Data.Weight023.total_checked, Data.Weight023.transpose_checked⟩,Tables.radial023⟩]
  | 4 => [
    ⟨⟨6, 10, Data.Weight024.paths, Data.Weight024.difference, Data.Weight024.total, Data.Weight024.transpose,
    Data.Weight024.difference_checked, Data.Weight024.total_checked, Data.Weight024.transpose_checked⟩,Tables.radial024⟩,
    ⟨⟨11, 9, Data.Weight025.paths, Data.Weight025.difference, Data.Weight025.total, Data.Weight025.transpose,
    Data.Weight025.difference_checked, Data.Weight025.total_checked, Data.Weight025.transpose_checked⟩,Tables.radial025⟩,
    ⟨⟨9, 10, Data.Weight026.paths, Data.Weight026.difference, Data.Weight026.total, Data.Weight026.transpose,
    Data.Weight026.difference_checked, Data.Weight026.total_checked, Data.Weight026.transpose_checked⟩,Tables.radial026⟩,
    ⟨⟨7, 11, Data.Weight027.paths, Data.Weight027.difference, Data.Weight027.total, Data.Weight027.transpose,
    Data.Weight027.difference_checked, Data.Weight027.total_checked, Data.Weight027.transpose_checked⟩,Tables.radial027⟩,
    ⟨⟨12, 10, Data.Weight028.paths, Data.Weight028.difference, Data.Weight028.total, Data.Weight028.transpose,
    Data.Weight028.difference_checked, Data.Weight028.total_checked, Data.Weight028.transpose_checked⟩,Tables.radial028⟩,
    ⟨⟨10, 11, Data.Weight029.paths, Data.Weight029.difference, Data.Weight029.total, Data.Weight029.transpose,
    Data.Weight029.difference_checked, Data.Weight029.total_checked, Data.Weight029.transpose_checked⟩,Tables.radial029⟩]
  | 5 => [
    ⟨⟨8, 12, Data.Weight030.paths, Data.Weight030.difference, Data.Weight030.total, Data.Weight030.transpose,
    Data.Weight030.difference_checked, Data.Weight030.total_checked, Data.Weight030.transpose_checked⟩,Tables.radial030⟩,
    ⟨⟨13, 11, Data.Weight031.paths, Data.Weight031.difference, Data.Weight031.total, Data.Weight031.transpose,
    Data.Weight031.difference_checked, Data.Weight031.total_checked, Data.Weight031.transpose_checked⟩,Tables.radial031⟩,
    ⟨⟨11, 12, Data.Weight032.paths, Data.Weight032.difference, Data.Weight032.total, Data.Weight032.transpose,
    Data.Weight032.difference_checked, Data.Weight032.total_checked, Data.Weight032.transpose_checked⟩,Tables.radial032⟩,
    ⟨⟨9, 13, Data.Weight033.paths, Data.Weight033.difference, Data.Weight033.total, Data.Weight033.transpose,
    Data.Weight033.difference_checked, Data.Weight033.total_checked, Data.Weight033.transpose_checked⟩,Tables.radial033⟩,
    ⟨⟨14, 12, Data.Weight034.paths, Data.Weight034.difference, Data.Weight034.total, Data.Weight034.transpose,
    Data.Weight034.difference_checked, Data.Weight034.total_checked, Data.Weight034.transpose_checked⟩,Tables.radial034⟩,
    ⟨⟨12, 13, Data.Weight035.paths, Data.Weight035.difference, Data.Weight035.total, Data.Weight035.transpose,
    Data.Weight035.difference_checked, Data.Weight035.total_checked, Data.Weight035.transpose_checked⟩,Tables.radial035⟩]
  | 6 => [
    ⟨⟨10, 14, Data.Weight036.paths, Data.Weight036.difference, Data.Weight036.total, Data.Weight036.transpose,
    Data.Weight036.difference_checked, Data.Weight036.total_checked, Data.Weight036.transpose_checked⟩,Tables.radial036⟩,
    ⟨⟨15, 13, Data.Weight037.paths, Data.Weight037.difference, Data.Weight037.total, Data.Weight037.transpose,
    Data.Weight037.difference_checked, Data.Weight037.total_checked, Data.Weight037.transpose_checked⟩,Tables.radial037⟩,
    ⟨⟨13, 14, Data.Weight038.paths, Data.Weight038.difference, Data.Weight038.total, Data.Weight038.transpose,
    Data.Weight038.difference_checked, Data.Weight038.total_checked, Data.Weight038.transpose_checked⟩,Tables.radial038⟩,
    ⟨⟨11, 15, Data.Weight039.paths, Data.Weight039.difference, Data.Weight039.total, Data.Weight039.transpose,
    Data.Weight039.difference_checked, Data.Weight039.total_checked, Data.Weight039.transpose_checked⟩,Tables.radial039⟩,
    ⟨⟨16, 14, Data.Weight040.paths, Data.Weight040.difference, Data.Weight040.total, Data.Weight040.transpose,
    Data.Weight040.difference_checked, Data.Weight040.total_checked, Data.Weight040.transpose_checked⟩,Tables.radial040⟩,
    ⟨⟨14, 15, Data.Weight041.paths, Data.Weight041.difference, Data.Weight041.total, Data.Weight041.transpose,
    Data.Weight041.difference_checked, Data.Weight041.total_checked, Data.Weight041.transpose_checked⟩,Tables.radial041⟩]
  | 7 => [
    ⟨⟨12, 16, Data.Weight042.paths, Data.Weight042.difference, Data.Weight042.total, Data.Weight042.transpose,
    Data.Weight042.difference_checked, Data.Weight042.total_checked, Data.Weight042.transpose_checked⟩,Tables.radial042⟩,
    ⟨⟨17, 15, Data.Weight043.paths, Data.Weight043.difference, Data.Weight043.total, Data.Weight043.transpose,
    Data.Weight043.difference_checked, Data.Weight043.total_checked, Data.Weight043.transpose_checked⟩,Tables.radial043⟩,
    ⟨⟨15, 16, Data.Weight044.paths, Data.Weight044.difference, Data.Weight044.total, Data.Weight044.transpose,
    Data.Weight044.difference_checked, Data.Weight044.total_checked, Data.Weight044.transpose_checked⟩,Tables.radial044⟩,
    ⟨⟨13, 17, Data.Weight045.paths, Data.Weight045.difference, Data.Weight045.total, Data.Weight045.transpose,
    Data.Weight045.difference_checked, Data.Weight045.total_checked, Data.Weight045.transpose_checked⟩,Tables.radial045⟩,
    ⟨⟨18, 16, Data.Weight046.paths, Data.Weight046.difference, Data.Weight046.total, Data.Weight046.transpose,
    Data.Weight046.difference_checked, Data.Weight046.total_checked, Data.Weight046.transpose_checked⟩,Tables.radial046⟩,
    ⟨⟨16, 17, Data.Weight047.paths, Data.Weight047.difference, Data.Weight047.total, Data.Weight047.transpose,
    Data.Weight047.difference_checked, Data.Weight047.total_checked, Data.Weight047.transpose_checked⟩,Tables.radial047⟩]
  | 8 => [
    ⟨⟨14, 18, Data.Weight048.paths, Data.Weight048.difference, Data.Weight048.total, Data.Weight048.transpose,
    Data.Weight048.difference_checked, Data.Weight048.total_checked, Data.Weight048.transpose_checked⟩,Tables.radial048⟩,
    ⟨⟨19, 17, Data.Weight049.paths, Data.Weight049.difference, Data.Weight049.total, Data.Weight049.transpose,
    Data.Weight049.difference_checked, Data.Weight049.total_checked, Data.Weight049.transpose_checked⟩,Tables.radial049⟩,
    ⟨⟨17, 18, Data.Weight050.paths, Data.Weight050.difference, Data.Weight050.total, Data.Weight050.transpose,
    Data.Weight050.difference_checked, Data.Weight050.total_checked, Data.Weight050.transpose_checked⟩,Tables.radial050⟩,
    ⟨⟨15, 19, Data.Weight051.paths, Data.Weight051.difference, Data.Weight051.total, Data.Weight051.transpose,
    Data.Weight051.difference_checked, Data.Weight051.total_checked, Data.Weight051.transpose_checked⟩,Tables.radial051⟩,
    ⟨⟨20, 18, Data.Weight052.paths, Data.Weight052.difference, Data.Weight052.total, Data.Weight052.transpose,
    Data.Weight052.difference_checked, Data.Weight052.total_checked, Data.Weight052.transpose_checked⟩,Tables.radial052⟩,
    ⟨⟨18, 19, Data.Weight053.paths, Data.Weight053.difference, Data.Weight053.total, Data.Weight053.transpose,
    Data.Weight053.difference_checked, Data.Weight053.total_checked, Data.Weight053.transpose_checked⟩,Tables.radial053⟩]
  | 9 => [
    ⟨⟨16, 20, Data.Weight054.paths, Data.Weight054.difference, Data.Weight054.total, Data.Weight054.transpose,
    Data.Weight054.difference_checked, Data.Weight054.total_checked, Data.Weight054.transpose_checked⟩,Tables.radial054⟩,
    ⟨⟨21, 19, Data.Weight055.paths, Data.Weight055.difference, Data.Weight055.total, Data.Weight055.transpose,
    Data.Weight055.difference_checked, Data.Weight055.total_checked, Data.Weight055.transpose_checked⟩,Tables.radial055⟩,
    ⟨⟨19, 20, Data.Weight056.paths, Data.Weight056.difference, Data.Weight056.total, Data.Weight056.transpose,
    Data.Weight056.difference_checked, Data.Weight056.total_checked, Data.Weight056.transpose_checked⟩,Tables.radial056⟩,
    ⟨⟨17, 21, Data.Weight057.paths, Data.Weight057.difference, Data.Weight057.total, Data.Weight057.transpose,
    Data.Weight057.difference_checked, Data.Weight057.total_checked, Data.Weight057.transpose_checked⟩,Tables.radial057⟩,
    ⟨⟨22, 20, Data.Weight058.paths, Data.Weight058.difference, Data.Weight058.total, Data.Weight058.transpose,
    Data.Weight058.difference_checked, Data.Weight058.total_checked, Data.Weight058.transpose_checked⟩,Tables.radial058⟩,
    ⟨⟨20, 21, Data.Weight059.paths, Data.Weight059.difference, Data.Weight059.total, Data.Weight059.transpose,
    Data.Weight059.difference_checked, Data.Weight059.total_checked, Data.Weight059.transpose_checked⟩,Tables.radial059⟩]
  | 10 => [
    ⟨⟨18, 22, Data.Weight060.paths, Data.Weight060.difference, Data.Weight060.total, Data.Weight060.transpose,
    Data.Weight060.difference_checked, Data.Weight060.total_checked, Data.Weight060.transpose_checked⟩,Tables.radial060⟩,
    ⟨⟨23, 21, Data.Weight061.paths, Data.Weight061.difference, Data.Weight061.total, Data.Weight061.transpose,
    Data.Weight061.difference_checked, Data.Weight061.total_checked, Data.Weight061.transpose_checked⟩,Tables.radial061⟩,
    ⟨⟨21, 22, Data.Weight062.paths, Data.Weight062.difference, Data.Weight062.total, Data.Weight062.transpose,
    Data.Weight062.difference_checked, Data.Weight062.total_checked, Data.Weight062.transpose_checked⟩,Tables.radial062⟩,
    ⟨⟨19, 23, Data.Weight063.paths, Data.Weight063.difference, Data.Weight063.total, Data.Weight063.transpose,
    Data.Weight063.difference_checked, Data.Weight063.total_checked, Data.Weight063.transpose_checked⟩,Tables.radial063⟩,
    ⟨⟨24, 22, Data.Weight064.paths, Data.Weight064.difference, Data.Weight064.total, Data.Weight064.transpose,
    Data.Weight064.difference_checked, Data.Weight064.total_checked, Data.Weight064.transpose_checked⟩,Tables.radial064⟩,
    ⟨⟨22, 23, Data.Weight065.paths, Data.Weight065.difference, Data.Weight065.total, Data.Weight065.transpose,
    Data.Weight065.difference_checked, Data.Weight065.total_checked, Data.Weight065.transpose_checked⟩,Tables.radial065⟩]
  | 11 => [
    ⟨⟨20, 24, Data.Weight066.paths, Data.Weight066.difference, Data.Weight066.total, Data.Weight066.transpose,
    Data.Weight066.difference_checked, Data.Weight066.total_checked, Data.Weight066.transpose_checked⟩,Tables.radial066⟩,
    ⟨⟨25, 23, Data.Weight067.paths, Data.Weight067.difference, Data.Weight067.total, Data.Weight067.transpose,
    Data.Weight067.difference_checked, Data.Weight067.total_checked, Data.Weight067.transpose_checked⟩,Tables.radial067⟩,
    ⟨⟨23, 24, Data.Weight068.paths, Data.Weight068.difference, Data.Weight068.total, Data.Weight068.transpose,
    Data.Weight068.difference_checked, Data.Weight068.total_checked, Data.Weight068.transpose_checked⟩,Tables.radial068⟩,
    ⟨⟨21, 25, Data.Weight069.paths, Data.Weight069.difference, Data.Weight069.total, Data.Weight069.transpose,
    Data.Weight069.difference_checked, Data.Weight069.total_checked, Data.Weight069.transpose_checked⟩,Tables.radial069⟩,
    ⟨⟨26, 24, Data.Weight070.paths, Data.Weight070.difference, Data.Weight070.total, Data.Weight070.transpose,
    Data.Weight070.difference_checked, Data.Weight070.total_checked, Data.Weight070.transpose_checked⟩,Tables.radial070⟩,
    ⟨⟨24, 25, Data.Weight071.paths, Data.Weight071.difference, Data.Weight071.total, Data.Weight071.transpose,
    Data.Weight071.difference_checked, Data.Weight071.total_checked, Data.Weight071.transpose_checked⟩,Tables.radial071⟩]
  | 12 => [
    ⟨⟨22, 26, Data.Weight072.paths, Data.Weight072.difference, Data.Weight072.total, Data.Weight072.transpose,
    Data.Weight072.difference_checked, Data.Weight072.total_checked, Data.Weight072.transpose_checked⟩,Tables.radial072⟩,
    ⟨⟨27, 25, Data.Weight073.paths, Data.Weight073.difference, Data.Weight073.total, Data.Weight073.transpose,
    Data.Weight073.difference_checked, Data.Weight073.total_checked, Data.Weight073.transpose_checked⟩,Tables.radial073⟩,
    ⟨⟨25, 26, Data.Weight074.paths, Data.Weight074.difference, Data.Weight074.total, Data.Weight074.transpose,
    Data.Weight074.difference_checked, Data.Weight074.total_checked, Data.Weight074.transpose_checked⟩,Tables.radial074⟩,
    ⟨⟨23, 27, Data.Weight075.paths, Data.Weight075.difference, Data.Weight075.total, Data.Weight075.transpose,
    Data.Weight075.difference_checked, Data.Weight075.total_checked, Data.Weight075.transpose_checked⟩,Tables.radial075⟩,
    ⟨⟨28, 26, Data.Weight076.paths, Data.Weight076.difference, Data.Weight076.total, Data.Weight076.transpose,
    Data.Weight076.difference_checked, Data.Weight076.total_checked, Data.Weight076.transpose_checked⟩,Tables.radial076⟩,
    ⟨⟨26, 27, Data.Weight077.paths, Data.Weight077.difference, Data.Weight077.total, Data.Weight077.transpose,
    Data.Weight077.difference_checked, Data.Weight077.total_checked, Data.Weight077.transpose_checked⟩,Tables.radial077⟩]
  | 13 => [
    ⟨⟨24, 28, Data.Weight078.paths, Data.Weight078.difference, Data.Weight078.total, Data.Weight078.transpose,
    Data.Weight078.difference_checked, Data.Weight078.total_checked, Data.Weight078.transpose_checked⟩,Tables.radial078⟩,
    ⟨⟨29, 27, Data.Weight079.paths, Data.Weight079.difference, Data.Weight079.total, Data.Weight079.transpose,
    Data.Weight079.difference_checked, Data.Weight079.total_checked, Data.Weight079.transpose_checked⟩,Tables.radial079⟩,
    ⟨⟨27, 28, Data.Weight080.paths, Data.Weight080.difference, Data.Weight080.total, Data.Weight080.transpose,
    Data.Weight080.difference_checked, Data.Weight080.total_checked, Data.Weight080.transpose_checked⟩,Tables.radial080⟩,
    ⟨⟨25, 29, Data.Weight081.paths, Data.Weight081.difference, Data.Weight081.total, Data.Weight081.transpose,
    Data.Weight081.difference_checked, Data.Weight081.total_checked, Data.Weight081.transpose_checked⟩,Tables.radial081⟩,
    ⟨⟨30, 28, Data.Weight082.paths, Data.Weight082.difference, Data.Weight082.total, Data.Weight082.transpose,
    Data.Weight082.difference_checked, Data.Weight082.total_checked, Data.Weight082.transpose_checked⟩,Tables.radial082⟩,
    ⟨⟨28, 29, Data.Weight083.paths, Data.Weight083.difference, Data.Weight083.total, Data.Weight083.transpose,
    Data.Weight083.difference_checked, Data.Weight083.total_checked, Data.Weight083.transpose_checked⟩,Tables.radial083⟩]
  | 14 => [
    ⟨⟨26, 30, Data.Weight084.paths, Data.Weight084.difference, Data.Weight084.total, Data.Weight084.transpose,
    Data.Weight084.difference_checked, Data.Weight084.total_checked, Data.Weight084.transpose_checked⟩,Tables.radial084⟩,
    ⟨⟨31, 29, Data.Weight085.paths, Data.Weight085.difference, Data.Weight085.total, Data.Weight085.transpose,
    Data.Weight085.difference_checked, Data.Weight085.total_checked, Data.Weight085.transpose_checked⟩,Tables.radial085⟩,
    ⟨⟨29, 30, Data.Weight086.paths, Data.Weight086.difference, Data.Weight086.total, Data.Weight086.transpose,
    Data.Weight086.difference_checked, Data.Weight086.total_checked, Data.Weight086.transpose_checked⟩,Tables.radial086⟩,
    ⟨⟨27, 31, Data.Weight087.paths, Data.Weight087.difference, Data.Weight087.total, Data.Weight087.transpose,
    Data.Weight087.difference_checked, Data.Weight087.total_checked, Data.Weight087.transpose_checked⟩,Tables.radial087⟩,
    ⟨⟨32, 30, Data.Weight088.paths, Data.Weight088.difference, Data.Weight088.total, Data.Weight088.transpose,
    Data.Weight088.difference_checked, Data.Weight088.total_checked, Data.Weight088.transpose_checked⟩,Tables.radial088⟩,
    ⟨⟨30, 31, Data.Weight089.paths, Data.Weight089.difference, Data.Weight089.total, Data.Weight089.transpose,
    Data.Weight089.difference_checked, Data.Weight089.total_checked, Data.Weight089.transpose_checked⟩,Tables.radial089⟩]
  | 15 => [
    ⟨⟨28, 32, Data.Weight090.paths, Data.Weight090.difference, Data.Weight090.total, Data.Weight090.transpose,
    Data.Weight090.difference_checked, Data.Weight090.total_checked, Data.Weight090.transpose_checked⟩,Tables.radial090⟩,
    ⟨⟨33, 31, Data.Weight091.paths, Data.Weight091.difference, Data.Weight091.total, Data.Weight091.transpose,
    Data.Weight091.difference_checked, Data.Weight091.total_checked, Data.Weight091.transpose_checked⟩,Tables.radial091⟩,
    ⟨⟨31, 32, Data.Weight092.paths, Data.Weight092.difference, Data.Weight092.total, Data.Weight092.transpose,
    Data.Weight092.difference_checked, Data.Weight092.total_checked, Data.Weight092.transpose_checked⟩,Tables.radial092⟩,
    ⟨⟨29, 33, Data.Weight093.paths, Data.Weight093.difference, Data.Weight093.total, Data.Weight093.transpose,
    Data.Weight093.difference_checked, Data.Weight093.total_checked, Data.Weight093.transpose_checked⟩,Tables.radial093⟩,
    ⟨⟨34, 32, Data.Weight094.paths, Data.Weight094.difference, Data.Weight094.total, Data.Weight094.transpose,
    Data.Weight094.difference_checked, Data.Weight094.total_checked, Data.Weight094.transpose_checked⟩,Tables.radial094⟩,
    ⟨⟨32, 33, Data.Weight095.paths, Data.Weight095.difference, Data.Weight095.total, Data.Weight095.transpose,
    Data.Weight095.difference_checked, Data.Weight095.total_checked, Data.Weight095.transpose_checked⟩,Tables.radial095⟩]
  | 16 => [
    ⟨⟨30, 34, Data.Weight096.paths, Data.Weight096.difference, Data.Weight096.total, Data.Weight096.transpose,
    Data.Weight096.difference_checked, Data.Weight096.total_checked, Data.Weight096.transpose_checked⟩,Tables.radial096⟩,
    ⟨⟨35, 33, Data.Weight097.paths, Data.Weight097.difference, Data.Weight097.total, Data.Weight097.transpose,
    Data.Weight097.difference_checked, Data.Weight097.total_checked, Data.Weight097.transpose_checked⟩,Tables.radial097⟩,
    ⟨⟨33, 34, Data.Weight098.paths, Data.Weight098.difference, Data.Weight098.total, Data.Weight098.transpose,
    Data.Weight098.difference_checked, Data.Weight098.total_checked, Data.Weight098.transpose_checked⟩,Tables.radial098⟩,
    ⟨⟨31, 35, Data.Weight099.paths, Data.Weight099.difference, Data.Weight099.total, Data.Weight099.transpose,
    Data.Weight099.difference_checked, Data.Weight099.total_checked, Data.Weight099.transpose_checked⟩,Tables.radial099⟩,
    ⟨⟨36, 34, Data.Weight100.paths, Data.Weight100.difference, Data.Weight100.total, Data.Weight100.transpose,
    Data.Weight100.difference_checked, Data.Weight100.total_checked, Data.Weight100.transpose_checked⟩,Tables.radial100⟩,
    ⟨⟨34, 35, Data.Weight101.paths, Data.Weight101.difference, Data.Weight101.total, Data.Weight101.transpose,
    Data.Weight101.difference_checked, Data.Weight101.total_checked, Data.Weight101.transpose_checked⟩,Tables.radial101⟩]
  | 17 => [
    ⟨⟨32, 36, Data.Weight102.paths, Data.Weight102.difference, Data.Weight102.total, Data.Weight102.transpose,
    Data.Weight102.difference_checked, Data.Weight102.total_checked, Data.Weight102.transpose_checked⟩,Tables.radial102⟩,
    ⟨⟨37, 35, Data.Weight103.paths, Data.Weight103.difference, Data.Weight103.total, Data.Weight103.transpose,
    Data.Weight103.difference_checked, Data.Weight103.total_checked, Data.Weight103.transpose_checked⟩,Tables.radial103⟩,
    ⟨⟨35, 36, Data.Weight104.paths, Data.Weight104.difference, Data.Weight104.total, Data.Weight104.transpose,
    Data.Weight104.difference_checked, Data.Weight104.total_checked, Data.Weight104.transpose_checked⟩,Tables.radial104⟩,
    ⟨⟨33, 37, Data.Weight105.paths, Data.Weight105.difference, Data.Weight105.total, Data.Weight105.transpose,
    Data.Weight105.difference_checked, Data.Weight105.total_checked, Data.Weight105.transpose_checked⟩,Tables.radial105⟩,
    ⟨⟨38, 36, Data.Weight106.paths, Data.Weight106.difference, Data.Weight106.total, Data.Weight106.transpose,
    Data.Weight106.difference_checked, Data.Weight106.total_checked, Data.Weight106.transpose_checked⟩,Tables.radial106⟩,
    ⟨⟨36, 37, Data.Weight107.paths, Data.Weight107.difference, Data.Weight107.total, Data.Weight107.transpose,
    Data.Weight107.difference_checked, Data.Weight107.total_checked, Data.Weight107.transpose_checked⟩,Tables.radial107⟩]
  | 18 => [
    ⟨⟨34, 38, Data.Weight108.paths, Data.Weight108.difference, Data.Weight108.total, Data.Weight108.transpose,
    Data.Weight108.difference_checked, Data.Weight108.total_checked, Data.Weight108.transpose_checked⟩,Tables.radial108⟩,
    ⟨⟨39, 37, Data.Weight109.paths, Data.Weight109.difference, Data.Weight109.total, Data.Weight109.transpose,
    Data.Weight109.difference_checked, Data.Weight109.total_checked, Data.Weight109.transpose_checked⟩,Tables.radial109⟩,
    ⟨⟨37, 38, Data.Weight110.paths, Data.Weight110.difference, Data.Weight110.total, Data.Weight110.transpose,
    Data.Weight110.difference_checked, Data.Weight110.total_checked, Data.Weight110.transpose_checked⟩,Tables.radial110⟩,
    ⟨⟨35, 39, Data.Weight111.paths, Data.Weight111.difference, Data.Weight111.total, Data.Weight111.transpose,
    Data.Weight111.difference_checked, Data.Weight111.total_checked, Data.Weight111.transpose_checked⟩,Tables.radial111⟩,
    ⟨⟨40, 38, Data.Weight112.paths, Data.Weight112.difference, Data.Weight112.total, Data.Weight112.transpose,
    Data.Weight112.difference_checked, Data.Weight112.total_checked, Data.Weight112.transpose_checked⟩,Tables.radial112⟩,
    ⟨⟨38, 39, Data.Weight113.paths, Data.Weight113.difference, Data.Weight113.total, Data.Weight113.transpose,
    Data.Weight113.difference_checked, Data.Weight113.total_checked, Data.Weight113.transpose_checked⟩,Tables.radial113⟩]
  | 19 => [
    ⟨⟨36, 40, Data.Weight114.paths, Data.Weight114.difference, Data.Weight114.total, Data.Weight114.transpose,
    Data.Weight114.difference_checked, Data.Weight114.total_checked, Data.Weight114.transpose_checked⟩,Tables.radial114⟩,
    ⟨⟨41, 39, Data.Weight115.paths, Data.Weight115.difference, Data.Weight115.total, Data.Weight115.transpose,
    Data.Weight115.difference_checked, Data.Weight115.total_checked, Data.Weight115.transpose_checked⟩,Tables.radial115⟩,
    ⟨⟨39, 40, Data.Weight116.paths, Data.Weight116.difference, Data.Weight116.total, Data.Weight116.transpose,
    Data.Weight116.difference_checked, Data.Weight116.total_checked, Data.Weight116.transpose_checked⟩,Tables.radial116⟩,
    ⟨⟨37, 41, Data.Weight117.paths, Data.Weight117.difference, Data.Weight117.total, Data.Weight117.transpose,
    Data.Weight117.difference_checked, Data.Weight117.total_checked, Data.Weight117.transpose_checked⟩,Tables.radial117⟩,
    ⟨⟨42, 40, Data.Weight118.paths, Data.Weight118.difference, Data.Weight118.total, Data.Weight118.transpose,
    Data.Weight118.difference_checked, Data.Weight118.total_checked, Data.Weight118.transpose_checked⟩,Tables.radial118⟩,
    ⟨⟨40, 41, Data.Weight119.paths, Data.Weight119.difference, Data.Weight119.total, Data.Weight119.transpose,
    Data.Weight119.difference_checked, Data.Weight119.total_checked, Data.Weight119.transpose_checked⟩,Tables.radial119⟩]
  | 20 => [
    ⟨⟨38, 42, Data.Weight120.paths, Data.Weight120.difference, Data.Weight120.total, Data.Weight120.transpose,
    Data.Weight120.difference_checked, Data.Weight120.total_checked, Data.Weight120.transpose_checked⟩,Tables.radial120⟩,
    ⟨⟨43, 41, Data.Weight121.paths, Data.Weight121.difference, Data.Weight121.total, Data.Weight121.transpose,
    Data.Weight121.difference_checked, Data.Weight121.total_checked, Data.Weight121.transpose_checked⟩,Tables.radial121⟩,
    ⟨⟨41, 42, Data.Weight122.paths, Data.Weight122.difference, Data.Weight122.total, Data.Weight122.transpose,
    Data.Weight122.difference_checked, Data.Weight122.total_checked, Data.Weight122.transpose_checked⟩,Tables.radial122⟩,
    ⟨⟨39, 43, Data.Weight123.paths, Data.Weight123.difference, Data.Weight123.total, Data.Weight123.transpose,
    Data.Weight123.difference_checked, Data.Weight123.total_checked, Data.Weight123.transpose_checked⟩,Tables.radial123⟩,
    ⟨⟨44, 42, Data.Weight124.paths, Data.Weight124.difference, Data.Weight124.total, Data.Weight124.transpose,
    Data.Weight124.difference_checked, Data.Weight124.total_checked, Data.Weight124.transpose_checked⟩,Tables.radial124⟩,
    ⟨⟨42, 43, Data.Weight125.paths, Data.Weight125.difference, Data.Weight125.total, Data.Weight125.transpose,
    Data.Weight125.difference_checked, Data.Weight125.total_checked, Data.Weight125.transpose_checked⟩,Tables.radial125⟩]
  | 21 => [
    ⟨⟨40, 44, Data.Weight126.paths, Data.Weight126.difference, Data.Weight126.total, Data.Weight126.transpose,
    Data.Weight126.difference_checked, Data.Weight126.total_checked, Data.Weight126.transpose_checked⟩,Tables.radial126⟩,
    ⟨⟨45, 43, Data.Weight127.paths, Data.Weight127.difference, Data.Weight127.total, Data.Weight127.transpose,
    Data.Weight127.difference_checked, Data.Weight127.total_checked, Data.Weight127.transpose_checked⟩,Tables.radial127⟩,
    ⟨⟨43, 44, Data.Weight128.paths, Data.Weight128.difference, Data.Weight128.total, Data.Weight128.transpose,
    Data.Weight128.difference_checked, Data.Weight128.total_checked, Data.Weight128.transpose_checked⟩,Tables.radial128⟩,
    ⟨⟨41, 45, Data.Weight129.paths, Data.Weight129.difference, Data.Weight129.total, Data.Weight129.transpose,
    Data.Weight129.difference_checked, Data.Weight129.total_checked, Data.Weight129.transpose_checked⟩,Tables.radial129⟩,
    ⟨⟨46, 44, Data.Weight130.paths, Data.Weight130.difference, Data.Weight130.total, Data.Weight130.transpose,
    Data.Weight130.difference_checked, Data.Weight130.total_checked, Data.Weight130.transpose_checked⟩,Tables.radial130⟩,
    ⟨⟨44, 45, Data.Weight131.paths, Data.Weight131.difference, Data.Weight131.total, Data.Weight131.transpose,
    Data.Weight131.difference_checked, Data.Weight131.total_checked, Data.Weight131.transpose_checked⟩,Tables.radial131⟩]
  | 22 => [
    ⟨⟨42, 46, Data.Weight132.paths, Data.Weight132.difference, Data.Weight132.total, Data.Weight132.transpose,
    Data.Weight132.difference_checked, Data.Weight132.total_checked, Data.Weight132.transpose_checked⟩,Tables.radial132⟩,
    ⟨⟨47, 45, Data.Weight133.paths, Data.Weight133.difference, Data.Weight133.total, Data.Weight133.transpose,
    Data.Weight133.difference_checked, Data.Weight133.total_checked, Data.Weight133.transpose_checked⟩,Tables.radial133⟩,
    ⟨⟨45, 46, Data.Weight134.paths, Data.Weight134.difference, Data.Weight134.total, Data.Weight134.transpose,
    Data.Weight134.difference_checked, Data.Weight134.total_checked, Data.Weight134.transpose_checked⟩,Tables.radial134⟩,
    ⟨⟨43, 47, Data.Weight135.paths, Data.Weight135.difference, Data.Weight135.total, Data.Weight135.transpose,
    Data.Weight135.difference_checked, Data.Weight135.total_checked, Data.Weight135.transpose_checked⟩,Tables.radial135⟩,
    ⟨⟨48, 46, Data.Weight136.paths, Data.Weight136.difference, Data.Weight136.total, Data.Weight136.transpose,
    Data.Weight136.difference_checked, Data.Weight136.total_checked, Data.Weight136.transpose_checked⟩,Tables.radial136⟩,
    ⟨⟨46, 47, Data.Weight137.paths, Data.Weight137.difference, Data.Weight137.total, Data.Weight137.transpose,
    Data.Weight137.difference_checked, Data.Weight137.total_checked, Data.Weight137.transpose_checked⟩,Tables.radial137⟩]
  | 23 => [
    ⟨⟨44, 48, Data.Weight138.paths, Data.Weight138.difference, Data.Weight138.total, Data.Weight138.transpose,
    Data.Weight138.difference_checked, Data.Weight138.total_checked, Data.Weight138.transpose_checked⟩,Tables.radial138⟩,
    ⟨⟨49, 47, Data.Weight139.paths, Data.Weight139.difference, Data.Weight139.total, Data.Weight139.transpose,
    Data.Weight139.difference_checked, Data.Weight139.total_checked, Data.Weight139.transpose_checked⟩,Tables.radial139⟩,
    ⟨⟨47, 48, Data.Weight140.paths, Data.Weight140.difference, Data.Weight140.total, Data.Weight140.transpose,
    Data.Weight140.difference_checked, Data.Weight140.total_checked, Data.Weight140.transpose_checked⟩,Tables.radial140⟩,
    ⟨⟨45, 49, Data.Weight141.paths, Data.Weight141.difference, Data.Weight141.total, Data.Weight141.transpose,
    Data.Weight141.difference_checked, Data.Weight141.total_checked, Data.Weight141.transpose_checked⟩,Tables.radial141⟩,
    ⟨⟨50, 48, Data.Weight142.paths, Data.Weight142.difference, Data.Weight142.total, Data.Weight142.transpose,
    Data.Weight142.difference_checked, Data.Weight142.total_checked, Data.Weight142.transpose_checked⟩,Tables.radial142⟩,
    ⟨⟨48, 49, Data.Weight143.paths, Data.Weight143.difference, Data.Weight143.total, Data.Weight143.transpose,
    Data.Weight143.difference_checked, Data.Weight143.total_checked, Data.Weight143.transpose_checked⟩,Tables.radial143⟩]
  | 24 => [
    ⟨⟨46, 50, Data.Weight144.paths, Data.Weight144.difference, Data.Weight144.total, Data.Weight144.transpose,
    Data.Weight144.difference_checked, Data.Weight144.total_checked, Data.Weight144.transpose_checked⟩,Tables.radial144⟩,
    ⟨⟨51, 49, Data.Weight145.paths, Data.Weight145.difference, Data.Weight145.total, Data.Weight145.transpose,
    Data.Weight145.difference_checked, Data.Weight145.total_checked, Data.Weight145.transpose_checked⟩,Tables.radial145⟩,
    ⟨⟨49, 50, Data.Weight146.paths, Data.Weight146.difference, Data.Weight146.total, Data.Weight146.transpose,
    Data.Weight146.difference_checked, Data.Weight146.total_checked, Data.Weight146.transpose_checked⟩,Tables.radial146⟩,
    ⟨⟨47, 51, Data.Weight147.paths, Data.Weight147.difference, Data.Weight147.total, Data.Weight147.transpose,
    Data.Weight147.difference_checked, Data.Weight147.total_checked, Data.Weight147.transpose_checked⟩,Tables.radial147⟩,
    ⟨⟨52, 50, Data.Weight148.paths, Data.Weight148.difference, Data.Weight148.total, Data.Weight148.transpose,
    Data.Weight148.difference_checked, Data.Weight148.total_checked, Data.Weight148.transpose_checked⟩,Tables.radial148⟩,
    ⟨⟨50, 51, Data.Weight149.paths, Data.Weight149.difference, Data.Weight149.total, Data.Weight149.transpose,
    Data.Weight149.difference_checked, Data.Weight149.total_checked, Data.Weight149.transpose_checked⟩,Tables.radial149⟩]
  | 25 => [
    ⟨⟨48, 52, Data.Weight150.paths, Data.Weight150.difference, Data.Weight150.total, Data.Weight150.transpose,
    Data.Weight150.difference_checked, Data.Weight150.total_checked, Data.Weight150.transpose_checked⟩,Tables.radial150⟩,
    ⟨⟨53, 51, Data.Weight151.paths, Data.Weight151.difference, Data.Weight151.total, Data.Weight151.transpose,
    Data.Weight151.difference_checked, Data.Weight151.total_checked, Data.Weight151.transpose_checked⟩,Tables.radial151⟩,
    ⟨⟨51, 52, Data.Weight152.paths, Data.Weight152.difference, Data.Weight152.total, Data.Weight152.transpose,
    Data.Weight152.difference_checked, Data.Weight152.total_checked, Data.Weight152.transpose_checked⟩,Tables.radial152⟩,
    ⟨⟨49, 53, Data.Weight153.paths, Data.Weight153.difference, Data.Weight153.total, Data.Weight153.transpose,
    Data.Weight153.difference_checked, Data.Weight153.total_checked, Data.Weight153.transpose_checked⟩,Tables.radial153⟩,
    ⟨⟨54, 52, Data.Weight154.paths, Data.Weight154.difference, Data.Weight154.total, Data.Weight154.transpose,
    Data.Weight154.difference_checked, Data.Weight154.total_checked, Data.Weight154.transpose_checked⟩,Tables.radial154⟩,
    ⟨⟨52, 53, Data.Weight155.paths, Data.Weight155.difference, Data.Weight155.total, Data.Weight155.transpose,
    Data.Weight155.difference_checked, Data.Weight155.total_checked, Data.Weight155.transpose_checked⟩,Tables.radial155⟩]
  | 26 => [
    ⟨⟨50, 54, Data.Weight156.paths, Data.Weight156.difference, Data.Weight156.total, Data.Weight156.transpose,
    Data.Weight156.difference_checked, Data.Weight156.total_checked, Data.Weight156.transpose_checked⟩,Tables.radial156⟩,
    ⟨⟨55, 53, Data.Weight157.paths, Data.Weight157.difference, Data.Weight157.total, Data.Weight157.transpose,
    Data.Weight157.difference_checked, Data.Weight157.total_checked, Data.Weight157.transpose_checked⟩,Tables.radial157⟩,
    ⟨⟨53, 54, Data.Weight158.paths, Data.Weight158.difference, Data.Weight158.total, Data.Weight158.transpose,
    Data.Weight158.difference_checked, Data.Weight158.total_checked, Data.Weight158.transpose_checked⟩,Tables.radial158⟩,
    ⟨⟨51, 55, Data.Weight159.paths, Data.Weight159.difference, Data.Weight159.total, Data.Weight159.transpose,
    Data.Weight159.difference_checked, Data.Weight159.total_checked, Data.Weight159.transpose_checked⟩,Tables.radial159⟩,
    ⟨⟨56, 54, Data.Weight160.paths, Data.Weight160.difference, Data.Weight160.total, Data.Weight160.transpose,
    Data.Weight160.difference_checked, Data.Weight160.total_checked, Data.Weight160.transpose_checked⟩,Tables.radial160⟩,
    ⟨⟨54, 55, Data.Weight161.paths, Data.Weight161.difference, Data.Weight161.total, Data.Weight161.transpose,
    Data.Weight161.difference_checked, Data.Weight161.total_checked, Data.Weight161.transpose_checked⟩,Tables.radial161⟩]
  | 27 => [
    ⟨⟨52, 56, Data.Weight162.paths, Data.Weight162.difference, Data.Weight162.total, Data.Weight162.transpose,
    Data.Weight162.difference_checked, Data.Weight162.total_checked, Data.Weight162.transpose_checked⟩,Tables.radial162⟩]
  | _ => []

def sampled : List Sampled :=
  ((List.finRange 28).map fun b ↦ weightBatch b.val).flatten

theorem sampled_weights : sampled.map Sampled.weight = Data.sectors.toList := rfl

theorem sampled_correct (k : Kind) (s t : Flag) (g : Fin 33) :
    (sampled.map (fun C ↦ weighted C k s t g)).sum =
      globalScore Data.sectors.toList k s t formDen harmonicDen g := by
  rw [← sampled_weights]
  simp only [globalScore,List.map_map,Function.comp_def,weighted_correct]

end NPTEnt.QutritChoi.Jet
