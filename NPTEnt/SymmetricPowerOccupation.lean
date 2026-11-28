/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.LowerWerner
import QICLean.Channel.Entanglement.ChoiCertificate

/-!
# Choi evaluation in a symmetric occupation basis

A pair of output modes fixes at most one nonzero auxiliary row in each
column of a local Choi matrix. The normalized output can be checked with
one sum over the auxiliary occupation numbers.
-/

open scoped Matrix BigOperators Kronecker
open Matrix
namespace NPTEnt.SymmetricPowerOccupation

structure Model (r d : ℕ) where
  multiplicities : Array ℕ
  counts : Array ℕ
  replacements : Array ℕ
  common : ℕ
  leftIdentity : ℤ
  leftSymmetric : ℤ
  rightIdentity : ℤ
  rightContraction : ℤ

variable {r d : ℕ} [NeZero r]

def four : Model 120 4 where
  multiplicities := #[1, 7, 7, 7, 21, 42, 42, 21, 42, 21, 35, 105,
    105, 105, 210, 105, 35, 105, 105, 35, 35, 140, 140, 210,
    420, 210, 140, 420, 420, 140, 35, 140, 210, 140, 35, 21,
    105, 105, 210, 420, 210, 210, 630, 630, 210, 105, 420, 630,
    420, 105, 21, 105, 210, 210, 105, 21, 7, 42, 42, 105,
    210, 105, 140, 420, 420, 140, 105, 420, 630, 420, 105, 42,
    210, 420, 420, 210, 42, 7, 42, 105, 140, 105, 42, 7,
    1, 7, 7, 21, 42, 21, 35, 105, 105, 35, 35, 140,
    210, 140, 35, 21, 105, 210, 210, 105, 21, 7, 42, 105,
    140, 105, 42, 7, 1, 7, 21, 35, 35, 21, 7, 1]
  counts := #[7, 22, 262, 4102, 37, 277, 4117, 517, 4357, 8197, 52, 292,
    4132, 532, 4372, 8212, 772, 4612, 8452, 12292, 67, 307, 4147, 547,
    4387, 8227, 787, 4627, 8467, 12307, 1027, 4867, 8707, 12547, 16387, 82,
    322, 4162, 562, 4402, 8242, 802, 4642, 8482, 12322, 1042, 4882, 8722,
    12562, 16402, 1282, 5122, 8962, 12802, 16642, 20482, 97, 337, 4177, 577,
    4417, 8257, 817, 4657, 8497, 12337, 1057, 4897, 8737, 12577, 16417, 1297,
    5137, 8977, 12817, 16657, 20497, 1537, 5377, 9217, 13057, 16897, 20737, 24577,
    112, 352, 4192, 592, 4432, 8272, 832, 4672, 8512, 12352, 1072, 4912,
    8752, 12592, 16432, 1312, 5152, 8992, 12832, 16672, 20512, 1552, 5392, 9232,
    13072, 16912, 20752, 24592, 1792, 5632, 9472, 13312, 17152, 20992, 24832, 28672]
  replacements := #[50462976, 1329227995786124798940158521134875649,
    2658455992500709349277363653887591682,
    3998088863485047703097753306961282563,
    5316911983144499195327444099474852356,
    6646139980787552961036290995438553861,
    8001410667876000052079992757287783430,
    9304595972978777318360622568496434439,
    10670271617588478947999125767208373768,
    12004712269085511262354605535793385225,
    13292279957861247988102015260416087050,
    14621507957361240202278062007728411915,
    16008054355886067263441303360343905804, 17279963949552464560397841882150475533,
    18676915307455484608695423596286908430, 20011355957095578474656042586832902415,
    21267647937839303466429116613664840208, 22680216909593460329409473825069800209,
    24014657564185375872330760663257324562, 25349098212587515476493979475530292499,
    26584559915722495976059633866251707156, 27913787918317385622794424439521289237,
    29352460581797675129974491963248289046, 30572243910508609980914204313943352855,
    32021321536461989907787356025148548888, 33355762183007186341189231189737285657,
    34559927898795448888464318062738090266, 36024623138599965630092584344521419291,
    37359063793191881173086210256018549532, 38693504438499123344763024315643866141,
    39876839883177902342840840590455876894, 41362365395329856892715174406632189471,
    42696806049921772435636461244819713824, 44031246704513687978557748083007238177,
    45365687348273486137802589952279982370, 46522979852514367957996061779274840099,
    47852207859751603772015712165189859620, 49369069999893249444038612465418517029,
    50510663851942828130135492039611923238, 52037930959199910389136336339964214311,
    53372371601102760655253351691907513640, 54498347840229667037685605788406660649,
    56041232561337886111441564659337084714, 57375673215929801654435190570834214955,
    58710113856594697658827144817814094124, 59815259824612120494666053411574071853,
    61378974818067777376740418890207085358, 62713415472659692919734044801704215599,
    64047856127251608462727670713201345840, 65382296766369060454759991843138258481,
    66461399805090188496953789299932612402, 68051157729389584180837514350083065907,
    69385598383981499723758801188270590260, 70720039038573415266680088026458114613,
    72054479693165330809601374864645638966, 73388920330425849038567151792150432823,
    74436767764022988732707060861778613304, 75765995777759509199372259059106796857,
    77392323264455215997992718766272173626, 78424451769950733557492038933528860475,
    80061184230261161595735990452231034940, 81395624865664727209207457992761170237,
    82412135758237572465042152682323597886, 84064485832399137318041218771603905343,
    85398926486991052861034844683101035584, 86733367121156664212781251118667750721,
    87729047742620025922022600305491009090, 89402228089129028583340073002473905987,
    90736668743720944126333698913971036228, 92071109398312859669327324825468166469,
    93405550030931027008714098143991915078, 94375187723098093928433381803031094087,
    96074411000450835391632553144841036872, 97408851655042750934626179056338167113,
    98743292309634666477619804967835297354, 100077732964226582020613430879332427595,
    101412173594987815597005999068733663308, 102350555699671776478125957543158114637,
    104081034566364557736697780493609953870, 105415475220956473279619067331797478223,
    106749915875548388822540354169985002576, 108084356530140304365461641008172526929,
    109418797184732219908382927846360051282, 110753237813327029971074379821249621843,
    111655151646034483098988392974001373268, 112984379668436716454294398993556308053,
    114756661029766000584195864763121533014, 115642835660627940812414178867927842903,
    117425522004237659070579944271290302552, 118759962630975511795410603989543157849,
    119630519648914779719964292616655208538, 121428823606375634792885172590595801179,
    122763264260967550335878798502076088412, 124097704886467448798984397115365523549,
    124947431633297233176944740239738404958, 126766565863105526058184026821381587039,
    128101006517697441601177652732861874272, 129435447172289357144171278644342161505,
    130769887796241811594917244140588630114, 131593571613775301183355521737177432163,
    133438748774427332866476506963647660132, 134773189429019248409470132875127947365,
    136107630083611163952463758786608234598, 137442070738203079495457384698088521831,
    138776511360298600183209145065212477544, 139568939590348983739196637108972290153,
    141445372340341055217762613017394020458, 142779812994932970760756238928874307691,
    144114253649524886303749864840354594924, 145448694304116801846743490751834882157,
    146783134958708717389737116663315169390, 148117575578637814563860099889237065839,
    148873535563018280835715340118551167088, 150786436560846693103217259672739250289,
    152120877215438608646138546510909931634, 153455317870030524189059833349080612979,
    154789758524622439731981120187251294324, 156124199179214355274902407025421975669,
    157458639833806270817823693863592657014, 158793080451259454727610988862923341943]
  common := 1260
  leftIdentity := 3212
  leftSymmetric := -391
  rightIdentity := 49109
  rightContraction := 55500

def five : Model 15 5 where
  multiplicities := #[1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2,
    1, 2, 1]
  counts := #[2, 17, 257, 4097, 65537, 32, 272, 4112, 65552, 512, 4352, 65792,
    8192, 69632, 131072]
  replacements := #[17230332160, 6277101735386703064580987953910036133279842990816324093185,
    12554203470773406129161996737855044663945132162731330831874,
    18831305206182945331391113450268472675227043670417436444419,
    25182158663595402316343594326465070262169675699810409842692,
    31385508676933515322904939769550180609582954977607173537797,
    37662610412320218387485969403813500876298151095787115773958,
    43939712147752593902609963046726075125912652472466586730503,
    50389029941682026197992561097376575685100576754323179962376,
    56493915618480327581228948903281724276545219781649382768649,
    62771017353929830330343935560476592376571279929634474426378,
    69294182652323531205139790740654316544462252019293901291531,
    75325220824714654528501388930771854700531414988350476517388,
    81897522137061797521619113022602197016926863503624310358029,
    88199239957599652888275277053930212482257689921051124826126]
  common := 2
  leftIdentity := 10
  leftSymmetric := -3
  rightIdentity := 234
  rightContraction := 311

def mass (m : Model r d) (a : Fin r) := m.multiplicities[a.val]?.getD 0

def occupation (m : Model r d) (a : Fin r) (i : Fin d) :=
  ((m.counts[a.val]?.getD 0) >>> (4*i.val)) % 16

def replace (m : Model r d) (a : Fin r) (i k : Fin d) : Fin r := Fin.ofNat r
  (((m.replacements[a.val]?.getD 0) >>> (8*(i.val*d + k.val))) % 256)

def ls (m : Model r d) (a : Fin r) (i k : Fin d) : ℤ :=
  let delta : ℤ := if i = k then 1 else 0
  (mass m a : ℤ) * (m.leftIdentity*delta + m.leftSymmetric*(delta + occupation m a i))

def rs (m : Model r d) (a : Fin r) (j l : Fin d) : ℤ :=
  (mass m a : ℤ) * ((if j = l then m.rightIdentity else 0) + m.rightContraction*occupation m a l)

def leftChoi (m : Model r d) : Matrix (Fin r × Fin d) (Fin r × Fin d) ℤ := fun a c ↦
  if a.1 = replace m c.1 a.2 c.2 then ls m c.1 a.2 c.2 else 0

def rightChoi (m : Model r d) : Matrix (Fin r × Fin d) (Fin r × Fin d) ℤ := fun a c ↦
  if a.1 = replace m c.1 c.2 a.2 then rs m c.1 a.2 c.2 else 0

def inputCoeff (m : Model r d) (a : Fin r) : ℤ := m.common / mass m a

def seed (m : Model r d) (p : Fin r × Fin r) : ℂ :=
  if p.1 = p.2 then (inputCoeff m p.1 : ℂ) else 0

def rectangular (m : Model r d) :
    Matrix ((Fin r × Fin r) × (Fin d × Fin d)) ((Fin r × Fin r) × (Fin d × Fin d)) ℂ :=
  fun x y ↦ (leftChoi m (x.1.1,x.2.1) (y.1.1,y.2.1) : ℂ) *
    (rightChoi m (x.1.2,x.2.2) (y.1.2,y.2.2) : ℂ)

noncomputable def joint (m : Model r d) := Matrix.operatorSchmidtMap (rectangular m)

omit [NeZero r] in
private theorem seed_sum (m : Model r d) (f : Fin r × Fin r → ℂ) :
    ∑ p, seed m p * f p = ∑ a, (inputCoeff m a : ℂ) * f (a,a) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · simp [seed]
  · intro b _ hb
    simp [seed, Ne.symm hb]
  · simp

def sumZ {n : ℕ} (f : Fin n → ℤ) := Fin.foldl n (fun s i ↦ s + f i) 0

theorem sumZ_eq {n : ℕ} (f : Fin n → ℤ) : sumZ f = ∑ i, f i := by
  suffices ∀ (a : ℤ), Fin.foldl n (fun s i ↦ s + f i) a = a + ∑ i, f i by
    simpa [sumZ] using this 0
  induction n with
  | zero => simp
  | succ n ih => simp [Fin.foldl_succ, Fin.sum_univ_succ, ih, add_assoc]

def outputEntry (m : Model r d) (i j k l : Fin d) : ℤ := sumZ fun c : Fin r ↦
  let a := replace m c i k
  if a = replace m c l j then inputCoeff m a * inputCoeff m c * ls m c i k * rs m c j l else 0

theorem joint_entry (m : Model r d) (i j k l : Fin d) :
    joint m (vecMulVec (seed m) (star (seed m))) (i,j) (k,l) = (outputEntry m i j k l : ℂ) := by
  rw [joint, Matrix.operatorSchmidtMap_entry]
  simp only [vecMulVec_apply, Pi.star_apply]
  have hs (u : Fin r × Fin r) : star (seed m u) = seed m u := by
    by_cases h : u.1 = u.2 <;> simp [seed, h]
  simp_rw [hs, mul_assoc, ← Finset.mul_sum, seed_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [outputEntry, sumZ_eq, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single (replace m c i k)]
  · by_cases h : replace m c i k = replace m c l j <;>
      simp [rectangular, leftChoi, rightChoi, h, mul_assoc]
  · intro a _ ha
    simp [rectangular, leftChoi, ha]
  · simp


def wernerEntry {d : ℕ} (a b t : ℤ) (i j k l : Fin d) : ℤ :=
  t * ((if i = k ∧ j = l then a else 0) - (if i = l ∧ j = k then b else 0))

def allModes {d : ℕ} (f : Fin d → Bool) := (List.finRange d).all f

theorem of_allModes {d : ℕ} {f : Fin d → Bool} (h : allModes f = true) (i : Fin d) :
    f i = true := List.all_eq_true.mp h i (List.mem_finRange i)

private def agrees (m : Model r d) (a b t : ℤ) (i : Fin d) := allModes fun j ↦
  allModes fun k ↦ allModes fun l ↦ decide (outputEntry m i j k l = wernerEntry a b t i j k l)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
-- Each kernel reduction evaluates one complete row of output modes.
private theorem four_agrees : ∀ i, agrees four 399 100 159166917756000 i = true := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
-- Each kernel reduction evaluates one complete row of output modes.
private theorem five_agrees : ∀ i, agrees five 1547 311 84 i = true := by
  intro i
  fin_cases i <;> decide +kernel

noncomputable def leftMap (m : Model r d) :=
  Matrix.operatorSchmidtMap ((leftChoi m).map (Int.cast : ℤ → ℂ))

noncomputable def rightMap (m : Model r d) :=
  Matrix.operatorSchmidtMap ((rightChoi m).map (Int.cast : ℤ → ℂ))

/-- The rectangular Choi operator factors into the two local maps. -/
theorem joint_kronecker (m : Model r d) (X Y : Matrix (Fin r) (Fin r) ℂ) :
    joint m (X ⊗ₖ Y) = leftMap m X ⊗ₖ rightMap m Y := by
  ext ⟨a,b⟩ ⟨c,e⟩
  simp only [joint, leftMap, rightMap, Matrix.operatorSchmidtMap_entry, Matrix.kroneckerMap_apply,
    Matrix.map_apply, rectangular, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

private theorem output_werner (m : Model r d) (a b t : ℤ)
    (h : ∀ i, agrees m a b t i = true) :
    joint m (vecMulVec (seed m) (star (seed m))) =
      (t : ℂ) • ((a : ℂ) • 1 - (b : ℂ) • swapMatrix d) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have he := of_decide_eq_true (of_allModes (of_allModes (of_allModes (h i) j) k) l)
  rw [joint_entry, he]
  simp only [wernerEntry, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    swapMatrix_apply, smul_eq_mul, Prod.mk.injEq]
  split_ifs <;> push_cast <;> ring

/-- Preparation of the four-dimensional state from the symmetric occupation seed. -/
theorem four_preparation : LowerWerner.four = ((1 / 952454835851904000 : ℝ) : ℂ) •
    joint four (vecMulVec (seed four) (star (seed four))) := by
  rw [output_werner _ _ _ _ four_agrees, smul_smul]
  change (5984 : ℂ)⁻¹ • _ = _ • _
  norm_num

/-- Preparation of the five-dimensional state from the symmetric occupation seed. -/
theorem five_preparation : LowerWerner.five = ((1 / 3118080 : ℝ) : ℂ) •
    joint five (vecMulVec (seed five) (star (seed five))) := by
  rw [output_werner _ _ _ _ five_agrees, smul_smul]
  change (37120 : ℂ)⁻¹ • _ = _ • _
  norm_num

end NPTEnt.SymmetricPowerOccupation
