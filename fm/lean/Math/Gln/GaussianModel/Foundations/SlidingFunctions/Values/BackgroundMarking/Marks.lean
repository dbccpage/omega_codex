import Gln.GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.Covers
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.Averages

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z₁ Y : Flow} {T : Tower D Z} {m : Z → L.SubspaceFlag} {U : Set Z}
  {H : Subgroup GalQ} {δ N ρ b ε j x y η : ℝ} {w X : ℕ}

def Even (U : Set Z) (δ : ℝ) (m : Z → L.SubspaceFlag) : Prop := ∃ e : Z → ℝ, 0 ≤ e ∧ Integrable e ∧ ∫ ζ, e ζ ≤ δ ∧
  ∀ A : Set Z, (∀ ζ ∈ A, ∀ ζ' ∈ A, ζ⁻¹ * ζ' ∈ U) → ∃ ζ', ∀ ζ ∈ A, d2 (m ζ') (m ζ) ≤ e ζ

structure Sizes (N ρ b : ℝ) (w : ℕ) (ε j : ℝ) (X : ℕ) : Prop where
  le_N : 4 ≤ N
  ρ_nonneg : 0 ≤ ρ
  le_b : N ^ 3 * (8 * ρ + 4) ≤ b
  le_w : 4 * b ≤ w
  small : ε ∈ Ioc 0 (1 / 10000)
  le_X : (w / ε) ^ 80 ≤ X
  exp_le : exp ρ ≤ X
  one_le : 1 ≤ j
  j_le : j ≤ X
  le_exp : (X : ℝ) ^ 300 ≤ exp j

theorem exists_simple {I β : Type*} [Fintype I] [Zero β] {K : I → Set Y} (h : ∀ i, MeasurableSet (K i)) (v : I → β) :
    ∃ f : SimpleFunc Y β, ∀ z, (∃ i, z ∈ K i ∧ f z = v i) ∨ (∀ i, z ∉ K i) ∧ f z = 0 := by
  suffices ∀ s : Finset I, ∃ f : SimpleFunc Y β, ∀ z, (∃ i, z ∈ K i ∧ f z = v i) ∨ (∀ i ∈ s, z ∉ K i) ∧ f z = 0 by simpa using this .univ
  intro s; induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s _ ih =>
    obtain ⟨f, k⟩ := ih
    refine ⟨.piecewise _ (h i) (.const _ (v i)) f, fun z => ?_⟩
    by_cases m : z ∈ K i; exacts [.inl ⟨i, by simp [m]⟩, by simpa [m] using k z]

theorem integrable_and_integral_slab (p : 0 ≤ ρ) (c : ℝ) :
    Integrable (constIndicatorProfile c (Z.pos ⁻¹' Icc (-ρ) ρ)) ∧ ∫ ζ, constIndicatorProfile c (Z.pos ⁻¹' Icc (-ρ) ρ) ζ = 2 * ρ * c :=
  ⟨(integrableOn_const (Z.isCompact_setOf_pos_mem_Icc (-ρ) ρ).measure_ne_top).integrable_indicator (Z.measurable_pos measurableSet_Icc),
    (Motives.Values.mass_constIndicatorProfile_preimage c measurableSet_Icc).trans (by simp [p, two_mul])⟩

theorem tiles {Γ : Type} [Group Γ] [Finite Γ] (A : Stage D Y) {σ : Y →* Γ} (c : IsLocallyConstant σ) (k : ∀ z, Y.pos z = 0 → σ z = 1 → z = 1)
    (s : ∀ z, 0 < A.outer z → σ z = 1) (e : ∀ z, σ z = 1 → Y.pos z + A.t ∈ Ioo 0 A.ι → A.outer z = 1) : A.Tiles := by
  have r t : σ (Y.real t) = 1 := by simpa using (c.comp_continuous Y.continuous_real).apply_eq_of_preconnectedSpace t 0
  have fin : Finite Y.ker := .of_injective (σ.comp Y.ker.subtype) ((injective_iff_map_eq_one _).2 fun z h => Subtype.ext (k z z.2 h))
  have := Fintype.ofFinite Y.ker
  refine ⟨fin, fun {z} p => by simpa [k (Y.phase z) (by simp) (by simp [Y.phase_apply, r, s z p])] using (Y.real_mul_phase z).symm, ?_⟩
  have o (g : Y.ker) := A.open_outer.shift g
  have h := (integrable_finsetSum .univ fun g _ => (o g).profile.integrable).measure_le_integral (s := Y.pos ⁻¹' Ioo (-A.t) (A.ι - A.t))
    (.of_forall fun z => Finset.sum_nonneg fun g _ => (o g).1 z) fun z m =>
      le_trans (e (z * (Y.phase z)⁻¹) (by simp [Y.phase_apply, r]) (by simp; constructor <;> linarith [m.1, m.2])).ge
        (Finset.single_le_sum (fun g _ => (o g).1 z) (Finset.mem_univ (⟨Y.phase z, Y.pos_phase z⟩ : Y.ker)) :)
  rw [integral_finsetSum _ fun g _ => (o g).profile.integrable] at h
  change _ ≤ ENNReal.ofReal (∑ g : Y.ker, mass (Y.shift g A.outer)) at h
  rw [Nat.card_eq_fintype_card]
  exact le_trans (b := A.ι) (by nlinarith [A.ι_pos, A.ε_pos])
    (by simpa [Y.volume_preimage_pos, -ENNReal.ofReal_mul, ENNReal.ofReal_le_ofReal_iff', A.ι_pos.not_ge] using h)

variable [Averaging L]

theorem BackgroundData.near {C : FullCurve D Y} (P : BackgroundData C.toCurve w) (q : Onto Z Y) (h : IsMarking N P.ρ m) (l : 1 ≤ N) (small : N ^ 2 * P.δ ≤ 1)
    (hole : ∀ ζ, -Z.pos ζ ∈ Icc P.x P.y → m ζ = 0) {e : Z → ℝ} (n : 0 ≤ e) (i : Integrable e)
    (k : ∀ i ζ, 0 < P.tiling.ψ i (q ζ)⁻¹ → d2 (P.mark i) (m ζ) ≤ N⁻¹ + e ζ) (t ξ) :
    ∫ z in unitBand Z ξ, d2 (T.avg (P.marking q) t z) (T.avg m t z) ≤ 4 * ((∫ ζ, e ζ) + (2 * P.ρ + 1) / N) := by
  obtain ⟨-, i1, l1⟩ := P.integral_lost q
  obtain ⟨i2, l2⟩ := integrable_and_integral_slab (Z := Z) P.ρ_nonneg N⁻¹
  grw [T.mean_d2_avg_le (P.marked q) h.marked]; gcongr 4 * ?_
  refine (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) ((i2.add i).add (i1.const_mul N)) (.of_forall fun ζ => ?_)).trans ?_
  · have a : 0 ≤ constIndicatorProfile N⁻¹ (Z.pos ⁻¹' Icc (-P.ρ) P.ρ) ζ := indicator_nonneg (fun _ _ => by positivity) _
    have b := mul_nonneg (zero_le_one.trans l) (P.lost_nonneg q ζ); have c : 0 ≤ e ζ := n ζ
    simp only [Pi.add_apply, marking]
    obtain ⟨i, c, eq⟩ | ⟨out, eq⟩ := P.m_eq (q ζ)⁻¹ <;> rw [eq]
    · have p : 0 < P.tiling.ψ i (q ζ)⁻¹ := P.tiling.eq_one c ▸ one_pos
      have := abs_le.2 (region_subset (by linarith [P.scales.1]) (P.pos_mem p))
      rw [constIndicatorProfile, indicator_of_mem (s := Z.pos ⁻¹' _) (abs_le.1 (by simpa [q.pos_hom] using this))]; linarith [k i ζ p]
    by_cases z : m ζ = 0
    · rw [z, d2_self]; linarith
    have : P.lost q ζ = 1 := indicator_of_mem (s := P.bad) ⟨by
      have a := h.support z; have b := mt (hole ζ) z; have c := P.scales.1
      simp only [mem_preimage, Y.pos_inv, q.pos_hom, region]; clear * - a b c; grind, by simpa⟩ _
    rw [this, d2_comm, d2_zero]; linarith [(h.moment ζ).norm_le l]
  · rw [integral_add' (i2.add i) (i1.const_mul N), integral_add' i2 i, integral_const_mul, l2]
    grw [l1, show P.δ ^ 3 / 4 ≤ P.δ by linarith [P.scales]]; field_simp; linarith

variable [HasCurves T]

theorem Cover.exists_background_marking {q : Z.Hom Z₁} {W} (cov : Cover T q W (((ε / w) ^ 20) ^ 4) X) (s : Sizes N ρ b w ε j X) (tame : Tame j H) (h : IsMarking N ρ m)
    (ev : Even {u | q u ∈ W ∧ |Z.pos u| ≤ exp (-j) ∧ T.galois u ∈ H} δ m) (hole : ∀ ζ, -Z.pos ζ ∈ Icc x y → m ζ = 0)
    (hη : 4 * (δ + (2 * ρ + 1) / N) ≤ η) {S : Set Site} (cS : S.Countable) :
    ∃ κ, ∀ t, ∃ (Y : Flow) (r : Onto Z Y) (A : Stage D Y), Probes T m t η S κ r A ∧ (A.b = b ∧ A.w = w ∧ A.ε = ε ∧ A.R = X ^ 100 ∧ Icc x y ⊆ A.free) ∧
      (∀ p : Nat.Primes, inertia p ≤ H → (∀ u ∈ T.inertia p, q u = 1) → p ∈ A.C.good) ∧ ((∀ u, Z.pos u = 0 → q u = 1) → A.Tiles) := by
  obtain ⟨N4, ρ0, hb, hw, ⟨ε0, ε1⟩, hX, hρ, j1, jX, hj⟩ := s
  have N1 : 1 ≤ N := by linarith
  have β1 := one_le_pow₀ (n := 3) N1
  have ρw : 8 * ρ + 4 ≤ w := by nlinarith
  have w0 : (0 : ℝ) < w := by linarith
  have d0 : 0 < (ε / w) ^ 20 := by positivity
  have wd : w * (ε / w) ^ 20 ≤ ε := (le_div_iff₀' w0).1 (pow_le_of_le_one (by positivity) ((div_le_one w0).2 (by linarith)) (by norm_num))
  obtain ⟨d, hd⟩ : ∃ d, d = (ε / w) ^ 20 := ⟨_, rfl⟩
  replace hX : (d ^ 4)⁻¹ ≤ X := le_of_eq_of_le (by rw [hd]; field_simp) hX
  rw [← hd] at d0 wd cov
  have d1 : 4 * d ≤ ε := by nlinarith
  have d4 : d ^ 4 ≤ d := pow_le_of_le_one d0.le (by linarith) four_ne_zero
  have wX : 10000 * (w : ℝ) ≤ X := by grw [← hX, d4]; field_simp; linarith
  have X1 : (1 : ℝ) ≤ X := by linarith
  have pw (a b : ℕ) (l : a < b) : 2 * (X : ℝ) ^ a ≤ X ^ b := by grw [← pow_le_pow_right₀ X1 l.nat_succ_le, pow_succ']; gcongr; linarith
  have X10 : (X : ℝ) < X ^ 10 := by linarith [pw 1 10 (by norm_num)]
  have inv : ((X : ℝ) ^ 10)⁻¹ ≤ d ^ 4 := inv_le_of_inv_le₀ (by positivity) (hX.trans X10.le)
  have hℓ : exp (-j) ≤ ((X : ℝ) ^ 10)⁻¹ := by rw [exp_neg]; exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ X1 (by norm_num)).trans hj)
  have ℓ1 : exp (-j) ∈ Ioc 0 1 := ⟨exp_pos _, by linarith⟩
  obtain ⟨Y, r, lie, Γ, _, _, σ, down, lc, ed, es, ker, cheap⟩ := cov.compositum tame j1 jX (by linarith)
  obtain ⟨P₁⟩ := cov.nonempty_cellColouring
  let Q := P₁.comap down (fun _ s => s.continuous) cheap
  obtain ⟨F, reach, u, one⟩ := Q.exists_shape lc ℓ1 (by positivity) (by positivity) (by positivity)
  obtain ⟨G⟩ := Q.exists_tiling lc ℓ1 (by positivity) (by positivity) (by positivity) ρ0
    (region_subset (x := x) (y := y) (r := -2 * ((X : ℝ) ^ 10)⁻¹) (by simp))
  obtain ⟨e, e0, ie, le, ev⟩ := ev
  choose ζ near using fun i => ev {ζ | 0 < G.ψ i (r ζ)⁻¹} fun ζ a ζ' b => by
    have := G.near a b
    rw [inv_inv, ← map_inv, ← map_mul] at this
    exact ⟨ed _ ▸ this.1, r.pos_map _ ▸ this.2.2, (es _).1 this.2.1⟩
  choose φ hφ _ bound mean close using fun i => Marks.exists_truncation (by simp) N4 (h.mean_eq (ζ i)) (h.moment (ζ i))
  choose S' cS' on using fun i => exists_sites ((m (ζ i)).comp (φ i) (hφ i))
  have cnt := cS.union (countable_iUnion cS')
  replace on (i τ) := On.mono (on i τ) ((subset_iUnion S' i).trans (subset_union_right (s := S)))
  obtain ⟨g, dis⟩ := (T.old.curve (.ofHom r) lie).exists_copy cnt
  let C := (T.old.curve (.ofHom r) lie).moved g
  have good (p : Nat.Primes) (a : inertia p ≤ H) (b : ∀ u ∈ T.inertia p, q u = 1) : p ∈ C.good :=
    (T.old.good_iff _ lie p).2 fun u m => ker u (b u m) (a (T.galois_inertia p u m))
  have ρX : 2 * ρ + 2 ≤ X := by linarith
  let P : BackgroundData C.toCurve w := {
    ρ, x, y, δ := d, M := X ^ 10, β := N ^ 3, ℓ := exp (-j), ν := _, E := _, U := _, V := _
    tiling := ⟨G.I, G.ψ, G.core, ⟨G.profiles.1, G.profiles.2, G.profiles.3⟩, G.le_one, G.pos_near, G.near, G.energy_le, G.measurable, G.eq_one, G.plateau,
      G.loss.trans (ENNReal.ofReal_le_ofReal (by grw [hℓ, inv, show 2 * ρ + 2 ≤ w by linarith]; field_simp; linarith))⟩
    shape :=
      have l : ENNReal.ofReal ((4 * X ^ 3 + 6) * X * mass F.inner) ≤ .ofReal (X ^ 10 * mass F.inner) := by
        have := F.mass_pos; gcongr ENNReal.ofReal (?_ * _)
        linarith [pw 1 4 (by norm_num), pw 4 5 (by norm_num), pw 5 6 (by norm_num), pw 6 10 (by norm_num)]
      ⟨F.outer, F.inner, F.open_outer, F.open_inner, F.outer_le, F.inner_le, F.outer_eq, F.pos_mem, F.mass_pos, F.mass_le, F.energy_outer.trans l,
        F.energy_inner.trans l, F.doubling.trans l⟩
    reach, mark i := (m (ζ i)).comp (φ i) (hφ i)
    isMark i := ⟨lawSupportedIn_comp _ _ measurableSet_Icc (bound i), mean i, fun τ => On.mono (on i τ) dis.subset_compl_right⟩
    neutral i := (h.neutral _).comp (isLat_class _) _
    m := (exists_simple G.measurable fun i => (m (ζ i)).comp (φ i) (hφ i)).choose, m_eq := (exists_simple G.measurable _).choose_spec
    δ_pos := d0, small := by linarith, M_pos := by positivity, inv_le := inv, ℓ_pos := exp_pos _, ℓ_le := hℓ, ρ_nonneg := ρ0, exp_le := by linarith
    one_le := β1, wide := by linarith, weighs := cov.weighs
    cost := by
      grw [ρX, hρ, show 2 * ρ ≤ X by linarith, show (w : ℝ) ≤ X by linarith]
      linarith [pw 1 3 (by norm_num), pw 3 7 (by norm_num), pw 7 10 (by norm_num)]
    good p l := let ⟨_, _, _, _, _, k⟩ := tame; good p (k p (by linarith)) (cov.good p (by linarith)) }
  have fr (ω) : C.frob ω = Onto.ofHom r (T.θ ω) := T.old.frob_curve _ lie ω
  refine (P.exists_stage fr (translates T _ lie g) (R := X ^ 100) cnt dis on (by push_cast; exact (pow_mul (X : ℝ) 10 10).ge)
    (show exp (-j) ≤ _ by rw [exp_neg, Nat.cast_pow, ← pow_mul]; exact inv_anti₀ (by positivity) hj) ⟨ε0, ε1⟩ (show 2 * d ^ 4 ≤ ε by linarith) hd.le hb hw
    (show (w : ℝ) ≤ X ^ 10 by linarith) cov.windows).imp fun κ k t => ?_
  obtain ⟨A, probed, eC, rfl, eS, eqs, eι, eo, eY⟩ := k t
  refine ⟨Y, .ofHom r, A, ⟨probed, eC ▸ fr, rfl, eS ▸ subset_union_left, fun ξ => ?_⟩, by rwa [Nat.cast_pow] at eqs, eC ▸ good, fun triv => ?_⟩
  · simp only [eY]
    refine (P.near (.ofHom r) h N1 ?_ hole e0 ie (fun i z p => (d2_triangle ..).trans (add_le_add (close i) (near i z p))) _ ξ).trans (by linarith)
    change _ * d ≤ _; grw [pow_le_pow_right₀ N1 (show 2 ≤ 3 by norm_num), show N ^ 3 ≤ w by nlinarith only [hb, hw, β1, ρ0]]; linarith
  have real t : σ (Y.real t) = 1 := by simpa using (lc.comp_continuous Y.continuous_real).apply_eq_of_preconnectedSpace t 0
  refine tiles A lc (r.surjective.forall.2 fun z a b => ker z (triv z (by simpa using a)) ((es z).1 b)) (fun z p => ?_) fun z a b => ?_
  · rw [eo] at p; simpa [real] using (reach _ p).1
  · rw [eo]; rw [eι] at b
    refine (one _ (by simp [a, real]) (by simpa using b)).trans ?_
    obtain ⟨x, k⟩ : ∃ x, 0 < P₁.inner x := by by_contra! k; exact (P₁.le_inner.trans (integral_nonpos k)).not_gt (by positivity)
    have : ∀ z, Z₁.phase z = 1 := q.surjective.forall.2 fun z => by simpa [Flow.phase_apply] using triv (Z.phase z) (by simp)
    change P₁.outer _ = 1
    rw [← P₁.smooth_outer.phase, this, ← this x, P₁.smooth_outer.phase, P₁.outer_eq k]

end GaussianFoundations.SlidingFunctions.Cells.Build
