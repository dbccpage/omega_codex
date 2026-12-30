import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.JetExtension
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.Bezout

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset
open SteinbergRankThree.Picard (IsTimes)
open Minors (spare isMetric_spare)

noncomputable section

variable {σ : Scale}

def intExponent (t : ℝ) (i : σ) : ℤ := expo t i - expo (-t) i

theorem intExponent_of_nonneg {t} (h : 0 ≤ t) (i : σ) : intExponent t i = expo t i := by simp [intExponent, exponent_eq_zero_of_nonpos (neg_nonpos.2 h)]

theorem intExponent_sub {s t} (a : 0 ≤ s) (b : 0 ≤ t) : ∀ᶠ i : σ in σ.𝒰, intExponent (s - t) i = expo s i - expo t i := by
  wlog l : t ≤ s
  · exact (this b a (le_of_not_ge l)).mono fun i e => by simp only [intExponent, neg_sub] at *; omega
  exact (scaledExponent_add (sub_nonneg.2 l) b).mono fun i e => by rw [intExponent_of_nonneg (sub_nonneg.2 l)]; rw [sub_add_cancel] at e; omega

theorem intExponent_add (s t) : ∀ᶠ i : σ in σ.𝒰, intExponent (s + t) i = intExponent s i + intExponent t i := by
  obtain ⟨x, o, a, b⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop (-s)).and (eventually_ge_atTop t))).exists
  have a : 0 ≤ x + s := by linarith
  filter_upwards [intExponent_sub a o, intExponent_sub o (sub_nonneg.2 b), intExponent_sub a (sub_nonneg.2 b)] with i a b c
  simp only [add_sub_cancel_left, sub_sub_cancel, add_sub_sub_cancel] at a b c; omega

theorem intExponent_nat_mul (n : ℕ) (t) : ∀ᶠ i : σ in σ.𝒰, intExponent (n * t) i = n * intExponent t i := by
  filter_upwards [eventually_exponent_nat_mul n t, eventually_exponent_nat_mul n (-t)] with i a b; simp only [intExponent, ← mul_neg, a, b]; push_cast; ring

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Type} {P Q ε : Width} {δ : D'ˣ}

def fall (z : Hs m) : ℝ≥0 := ‖standardVertexPeak z‖₊ / canon z ^ peakDeg m

theorem fall_pos (z) : 0 < fall z := div_pos (by simp) (pow_pos (canon_pos z) _)

theorem fall_le (z) : fall z ≤ (height z)⁻¹ := (NNReal.le_inv_iff_mul_le (height_pos z).ne').2 (spike_mul_height z)

theorem fall_le_one (z) : fall z ≤ 1 := (fall_le z).trans (inv_le_one_of_one_le₀ (one_le_height z))

theorem fall_eq_one {z} (r : z ∈ region (Hs m) 0) : fall z = 1 := (fall_le_one z).antisymm <| by
  rw [fall, nnnorm_spike r, one_le_div (pow_pos (canon_pos z) _)]; grw [canon_le, mem_region_iff_height.1 r]; simp

theorem fall_congr {y z} (h : spread y z = 1) : fall y = fall z := by
  obtain ⟨γ, e⟩ := exists_bump_eq m 1
  simp only [fall, canon_congr h, standardVertexPeak, e, nnnorm_prod, nnnorm_logForm, spread_eq_one.1 h]

def falls (ε : Width) (i : σ) (z : Hs₂) : ℝ≥0 := ∏ j, fall (z j) ^ expo (ε j) i

theorem falls_le_one (ε) (i : σ) (z) : falls ε i z ≤ 1 := prod_le_one fun _ _ => pow_le_one' (fall_le_one _) _

variable (σ) in
theorem falls_small (p : ε.Pos) (t) : ∀ᶠ R in atTop, ∀ᶠ i : σ in σ.𝒰, ∀ z ∉ region Hs₂ R, falls ε i z ≤ size t i := by
  choose η o l using fun j => exists_pos_pow_exponent_le_size (σ := σ) (p j) t
  filter_upwards [eventually_all.2 fun j => (tendsto_pow_atTop_atTop_of_one_lt one_lt_ell).eventually_ge_atTop (η j)⁻¹] with R big
  filter_upwards [eventually_all.2 l] with i l z n
  obtain ⟨j, n⟩ := not_forall.1 (mt mem_region_pi.2 n)
  refine (prod_le_prod_of_subset_of_le_one (subset_univ {j}) fun _ _ _ => pow_le_one' (fall_le_one _) _).trans ?_
  grw [Finset.prod_singleton, fall_le, inv_le_of_inv_le₀ (o j) ((big j).trans (le_of_not_ge (mt mem_region_iff_height.2 n))), l j]

def graphPoincareFactor (P : Width) (δ : D'ˣ) (i : σ) (z : Hs₂) : Cl := ∏ j, slash (peakDeg m) (unitMat δ j)⁻¹ standardVertexPeak (z j) ^ intExponent (P j) i

theorem nnnorm_graphPoincareFactor (P δ) (i : σ) (z) :
    ‖graphPoincareFactor P δ i z‖₊ = (∏ j, fall ((unitMat δ j)⁻¹ • z j) ^ intExponent (P j) i) * ∏ j, (canon (z j) ^ peakDeg m) ^ intExponent (P j) i := by
  simp only [graphPoincareFactor, nnnorm_prod, nnnorm_zpow, nnnorm_slash, mul_zpow, prod_mul_distrib, fall]

theorem graphPoincareFactor_ne_zero (P δ) (i : σ) (z) : graphPoincareFactor P δ i z ≠ 0 := nnnorm_pos.1 <| nnnorm_graphPoincareFactor P δ i z ▸
  mul_pos (prod_pos fun _ _ => zpow_pos (fall_pos _) _) (prod_pos fun _ _ => zpow_pos (pow_pos (canon_pos _) _) _)

theorem graphPoincareFactor_neg (P δ) (i : σ) (z) : graphPoincareFactor (-P) δ i z = (graphPoincareFactor P δ i z)⁻¹ := by
  simp only [graphPoincareFactor, ← prod_inv_distrib, ← zpow_neg, intExponent, Pi.neg_apply, neg_neg, neg_sub]

theorem graphPoincareFactor_mul (P) (γ : Γ) (δ) (i : σ) (z) : graphPoincareFactor P (γ * δ) i z = (∏ j, (jacobian j γ z ^ peakDeg m) ^ intExponent (P j) i) * graphPoincareFactor P δ i (γ⁻¹ • z) := by
  simp only [graphPoincareFactor, ← prod_mul_distrib, ← mul_zpow]; congr! 2 with j
  have : ((unitMat γ.1 j)⁻¹).1.det = 1 := by rw [← Γ.toGL_toSL, ← map_inv]; exact (Γ.toSL γ j)⁻¹.2
  rw [map_mul, Pi.mul_apply, mul_inv_rev, slash_mul, slash, this]; simp [jacobian, smul_eq_unitMat]

variable [Fintype V]

theorem isMult_spikes (P δ) (a : V) : IsMult fun (i : σ) (z : V → Hs₂) => graphPoincareFactor P δ i (z a) := .prod fun j _ => by
  have f := (isFn_apply (𝕜 := ⊥) j).comp (isFn_apply (A := fun _ => Hs₂) a)
  have h := isInv_slash (isInv_spike (𝕜 := ⊥)) (peakDeg m) (unitMat δ j)⁻¹
  convert (((isFn_slash isFn_spike (peakDeg m) (unitMat δ j)⁻¹).comp f).isMult_pow (.expo (σ := σ) (P j))).mul ((IsFn.comp h f).isMult_pow (.expo (-P j))) using 3 with i z
  rw [intExponent, zpow_sub₀ (nnnorm_pos.1 (by rw [nnnorm_slash]; exact mul_pos (fall_pos _) (pow_pos (canon_pos _) _)))]; simp [div_eq_mul_inv]

variable (σ V) in
structure Mover where
  (a b : V)
  (P Q : Width)
  Z : Set LeafGroup
  ne : a ≠ b
  pos : (P + Q).Pos
  isOpen : IsOpen Z
  nonempty : Z.Nonempty
  bounded : IsCompact (closure Z)
  small : ∀ᶠ i : σ in σ.𝒰, ∀ γ ≠ (1 : Γ), ∀ g ∈ Z, γ • g ∈ Z → ∀ z ∈ region Hs₂ 0, falls (P + Q) i (γ • z) ≤ size (-1) i

omit [Fintype V] in
variable (σ) in
theorem exists_mover {a b : V} (n : a ≠ b) (p : (P + Q).Pos) : ∃ M : Mover σ V, M.a = a ∧ M.b = b ∧ M.P = P ∧ M.Q = Q := by
  obtain ⟨R, l⟩ := (falls_small σ p (-1)).exists
  obtain ⟨⟨U, u, x, apart⟩, Y, y, z, c⟩ := And.intro (exists_apart Hs₂ Γ R (1 : LeafGroup)) (exists_isOpen_mem_isCompact_closure (1 : LeafGroup))
  exact ⟨⟨a, b, P, Q, U ∩ Y, n, p, u.inter y, ⟨1, x, z⟩, c.closure_of_subset (Set.inter_subset_right.trans subset_closure),
    l.mono fun i l γ n g a b z r => l _ fun k => n (apart γ g a.1 b.1 z (region_mono R.zero_le r) k)⟩, rfl, rfl, rfl, rfl⟩

namespace Mover

variable (M : Mover σ V) (L : Cuts K (V → Hs₂) (V → LeafGroup)) {w w' : V → Width}

abbrev edge : Edge V := ⟨.inl M.a, M.b⟩

def factor (δ : D'ˣ) (γ : Γ) (i : σ) (z : V → Hs₂) : Cl := graphPoincareFactor M.P γ i (z M.a) * graphPoincareFactor M.Q (δ * γ) i (z M.b)

def leaves (γ : Γ) : Set (V → LeafGroup) := {g | γ⁻¹ • g M.a ∈ M.Z}

def term (δ : D'ˣ) (γ : Γ) : L.End := L.only (M.leaves γ) * L.mul (M.factor δ γ)

omit [Fintype V] in
theorem isOpen_leaves (γ) : IsOpen (M.leaves γ) := M.isOpen.preimage (by fun_prop)

theorem measurable (γ) : MeasurableSet (M.leaves γ) := (M.isOpen_leaves γ).measurableSet

theorem isMult (δ γ) : IsMult (M.factor δ γ) := (isMult_spikes ..).mul (isMult_spikes ..)

def ratio {G : Type} [CommGroupWithZero G] (F : V → Fin 2 → G) (i : σ) : G :=
  (∏ j, (F M.a j ^ peakDeg m) ^ intExponent (M.P j) i) * ∏ j, (F M.b j ^ peakDeg m) ^ intExponent (M.Q j) i

omit [Fintype V] in
theorem nnnorm_factor : ∀ᶠ i in σ.𝒰, ∀ δ γ z, (∀ j, spread (M.edge.base δ z j) (z M.b j) = 1) →
    ‖M.factor δ γ i z‖₊ = falls (M.P + M.Q) i (γ⁻¹ • z M.a) * M.ratio (canon <| z · ·) i := by
  filter_upwards [eventually_all.2 fun j => intExponent_add (σ := σ) (M.P j) (M.Q j)] with i add δ γ z near
  rw [factor, nnnorm_mul, nnnorm_graphPoincareFactor, nnnorm_graphPoincareFactor, mul_mul_mul_comm, ← prod_mul_distrib]
  refine congrArg (· * _) (prod_congr rfl fun j _ => ?_)
  rw [← fall_congr ((spread_smul (unitMat (δ * γ) j)⁻¹ ..).trans (near j)), ← zpow_natCast, ← intExponent_of_nonneg (M.pos j).le, Pi.add_apply, add, zpow_add₀ (fall_pos _).ne']
  simp [Edge.base, mul_smul, smul_eq_unitMat]

variable [DecidableEq V]

structure Takes (w w' : V → Width) : Prop where
  left : 0 ≤ w
  right : 0 ≤ w'
  eq (v j) : w' v j = w v j + peakDeg m * ((if v = M.a then M.P j else 0) + if v = M.b then M.Q j else 0)

variable {M}

theorem Takes.prod_eq (h : M.Takes w w') : ∀ᶠ i : σ in σ.𝒰, ∀ {G : Type} [CommGroupWithZero G] (F : V → Fin 2 → G), (∀ v j, F v j ≠ 0) →
    ∏ v, ∏ j, F v j ^ expo (w' v j) i = (∏ v, ∏ j, F v j ^ expo (w v j) i) * M.ratio F i := by
  have this (v j) : ∀ᶠ i : σ in σ.𝒰, (expo (w' v j) i : ℤ) =
      expo (w v j) i + peakDeg m * ((if v = M.a then intExponent (M.P j) i else 0) + if v = M.b then intExponent (M.Q j) i else 0) := by
    filter_upwards [intExponent_add (w v j) _, intExponent_nat_mul (peakDeg m) _, intExponent_add (if v = M.a then M.P j else 0) (if v = M.b then M.Q j else 0)] with i a b c
    rw [← intExponent_of_nonneg (h.right v j), h.eq, a, b, c, intExponent_of_nonneg (h.left v j)]; simp [apply_ite (intExponent · i), show intExponent 0 i = 0 by simp [intExponent]]
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (this v)] with i e G _ F n
  simp only [← zpow_natCast _ (expo _ i), e, zpow_add₀ (n _ _), mul_add, prod_mul_distrib]
  refine congrArg _ (congrArg₂ _ ?_ ?_) <;> rw [Finset.prod_comm] <;> simp [zpow_mul]

variable {L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)} {s : L.Fun}

theorem Takes.act_term (h : M.Takes w w') (η δ γ s) :
    L.act (bundle w') η (M.term L.toCuts (pull M.edge η δ) γ s) = M.term L.toCuts δ (η M.a * γ) (L.act (bundle w) η s) := by
  simp only [term, Module.End.mul_apply]
  rw [Label.act_only η (M.measurable γ), Label.act_eq, Label.act_eq, Label.push_mul η (M.isMult ..), ← Module.End.mul_apply (L.mul _), ← Module.End.mul_apply (L.mul (M.factor _ _)),
    ← Jets.mul_mul (M.isMult ..) (Cocycle.isMult ..), ← Jets.mul_mul (Cocycle.isMult ..) ((M.isMult ..).smul η⁻¹)]
  congr 2; · ext; simp [leaves, Set.mem_smul_set_iff_inv_smul_mem, mul_smul]
  refine (Jets.mul_congr ((M.isMult ..).mul (Cocycle.isMult ..)) (h.prod_eq.mono fun i e => funext fun z => ?_)).symm
  have : bundle w' η i z = bundle w η i z * _ := e (fun v j => jacobian j (η v) (z v)) (by simp)
  simp only [Pi.mul_apply, this, factor, ratio, Pi.smul_apply', Pi.inv_apply]
  rw [show δ * (η M.a * γ : Γ) = η M.b * (pull M.edge η δ * γ) by simp [pull, mul_assoc], Subgroup.coe_mul, graphPoincareFactor_mul, graphPoincareFactor_mul]; ring

theorem Takes.exists_conv (h : M.Takes w w') {p : Fin 2 → ℕ} {u} {t : Width} (l : ∀ j, w' M.b j ≤ p j * u) (k : ∀ j, t j ≤ p j * u)
    (mem : s ∈ L.sections (bundle w)) (δ) : ∃ x ∈ tame w' (degrees M.edge p) u L.toCuts, Conv (L.boxIdeal (M.edge.dist δ) t) (M.term L.toCuts δ · s) x := by
  classical
  have ne : M.edge.start ≠ .inl M.b := by simpa using M.ne
  obtain ⟨b, le⟩ := Label.exists_le_of_mem mem (isMetric_spare w) (keeps_bundle w)
  obtain ⟨c, loss⟩ := exists_loss (σ := σ) (e := M.edge) rfl δ l k
  have W := ((IsMetric.size b).mul (isMetric_spare (σ := σ) w)).1
  have bound (γ) : L.Le (M.term L.toCuts δ γ s) fun i g z => if g ∈ M.leaves γ then ‖M.factor δ γ i z‖₊ * (size b i * spare w i g z) else 0 :=
    (le.mul W (M.isMult δ γ)).only (M.measurable γ) fun _ => .of_forall (by simp +contextual)
  have this (γ) : L.Le (jets L.toCuts M.edge δ t (M.term L.toCuts δ γ s)) fun i g z =>
      (if g ∈ M.leaves γ then falls (M.P + M.Q) i (γ⁻¹ • z M.a) else 0) * (size (b + c) i * grown w' (degrees M.edge p) u i g z) := by
    refine le_jets ne (bound γ) (.ite (M.measurable γ) ((M.isMult δ γ).isWeight.mul W) (.const 0)) fun _ => ?_
    filter_upwards [loss, M.nnnorm_factor, h.prod_eq] with i loss norm e g _ z _ y near
    split_ifs; swap; simp
    have : spare w' i g (update z M.b y) = spare w i g (update z M.b y) * _ := e (fun v j => canon (update z M.b y v j)) (by simp)
    grw [size_add, mul_assoc (size b i), ← loss g z y near, this, norm δ γ _ (by simpa [M.edge.base_update ne] using near), update_of_ne M.ne]
    exact le_of_eq (by ring)
  obtain ⟨𝕜, field⟩ := L.exists_field (isNef_grown w' (degrees M.edge p) u)
  refine ⟨_, mem_span_le.2 ⟨b + c, le_tsum (this · |>.1) fun γ => field _ _ ((this γ).trans fun i g z => mul_le_of_le_one_left' ?_)⟩,
    .of_hasSum (Summable.hasSum (Jets.summable_iff.2 fun R a => ?_)) (fun γ => ?_) (by rw [sub_self]; exact zero_mem _)⟩
  · split_ifs; exacts [falls_le_one .., zero_le]
  · obtain ⟨B, top⟩ := (((IsMetric.size (b + c)).1.mul (isNef_grown (σ := σ) w' (degrees M.edge p) u).1).eventually_le R L.bounded).exists
    obtain ⟨R', far, big⟩ := ((falls_small σ M.pos (a - B)).and (eventually_ge_atTop R)).exists
    filter_upwards [(IsLamination.proper (P := Hs₂) (Γ := Γ) R' (M.bounded.union (L.bounded.image (continuous_apply M.a)))).eventually_cofinite_notMem] with γ n
    refine (this γ).bdd ?_
    filter_upwards [top, far] with i top far g m z r
    split_ifs with o; swap; simp
    grw [top g (subset_closure m) z r, far _ fun k => n ⟨⟨_, .inl (subset_closure o), .inr ⟨g, subset_closure m, by simp⟩⟩, _, k,
      by simpa using region_mono big (mem_region_pi.1 r M.a)⟩, ← size_add, sub_add_cancel]
  · have ax := M.edge.isAxis ne δ
    rw [(Diag.isBox ne δ).app_eq, ← sub_add_sub_cancel _ ((M.edge.slot 0).along L.toCuts (M.edge.base δ · 0) (t 0) _)]
    exact add_mem (vanishTo_le_boxIdeal _ _ 0 ((ax 0).sub_along_mem (bound γ).1 _))
      (vanishTo_le_boxIdeal _ _ 1 ((ax 1).sub_along_mem (by rw [(ax 0).only_along, (bound γ).1]) _))

end Mover

end

end SteinbergForms.Lam.Graphs
