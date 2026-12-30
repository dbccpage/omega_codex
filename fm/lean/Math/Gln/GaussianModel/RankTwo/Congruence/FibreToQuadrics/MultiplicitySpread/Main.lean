import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.MultiplicitySpread.HallQuadraticError
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.MultiplicitySpread.HallDirectSums
import Gln.GaussianModel.RankTwo.Descent.Modules.ValuedFields
import Gln.GaussianModel.RankTwo.Descent.Pairing.FarFibreMultiplicities
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Sheaves.Subsystems

noncomputable section
namespace RankTwoForms.Congruence.Spread
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology RankTwoForms.Descent

section
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {I : Type}
  {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {P : I → Type} {w : ∀ i, Weight (P i)}
  [∀ i, (w i).IsMean] {T : Set Site} (𝒱 : Valued S f 𝒰 K w) (τ : Target K P T) (u e : ℝ)

structure Fits (i) (M : (K i).Mod Unit) (A : P i → (K i).Sub Unit) (r κ : ℝ) : Prop where
  lies : Lies T M
  on_kernel (z) : On T (A z)
  out : ∃ (n : ℕ) (g : (K i).Map Unit (Fin n)), On T g.graph ∧ g.act (ball 0) = M.pow _ ∧ (∀ z, g.preimage ((A z).pow _) ≤ τ.ker i z) ∧
    n * r ≤ 2 * τ.r i ∧ n * (κ * r) ∈ Set.Icc ((1 - e) * u) ((1 + e) * u)

structure Sequence where
  deep : Tendsto Prod.fst 𝒱.l atTop
  top : τ.N = fun _ => ⊤
  M (i) : (K i).Mod Unit
  A (i) : P i → (K i).Sub Unit
  (r κ : I → ℝ)
  fits : ∀ᶠ i in 𝒰, Fits τ u e i (M i) (A i) (r i) (κ i)
  value (i) : P i → Member → (K i).Sub Unit
  on_value (i z m) : On S.sites (value i z m)
  values (m) : 𝒱.Values (S.member m) (value · · m)
  price : ℝ
  pos : 0 < price
  boxes (Λ) : ∀ η > 0, ∃ᶠ z in atTop, ∃ s, ∃ D ∈ Set.Icc (z ^ 2) ((1 + e) * z ^ 2), IsBox S z η (S.prod s) ∧
    𝒱.Above τ s (u * (price * z ^ 2)) (u * ((1 - e) * z ^ 2) * (S.prod s).rank) ∧
    ∃ Λ' ≥ Λ, ∀ᶠ i in 𝒰, Boxed (w i) (M i) (A i) (plain (value i) s) (r i) (κ i) D (S.prod s).rank Λ' e

variable {𝒱 τ u e}

omit [Unbounded (𝒰 : Filter I)] in
theorem tendsto_depth : Tendsto Prod.fst (depths 𝒰 atTop fun _ => 1) atTop :=
  tendsto_atTop.2 fun b => eventually_depths.2 ((eventually_ge_atTop b).mono fun _ h => by simpa)

theorem HallConditionAtDepths.le_excMod {K : Lin} [Tensor K] [ValuedField K] {R : Set Site} {J F : K.Sub Unit} {t m c H : ℝ} (h : HallConditionAtDepths R (ball 0) J t m c) (p : 0 < H)
    (o : On Rᶜ F) : m - c / H ≤ excMod H ⊤ F + excMod H F J / t := by
  have l : (ball H : K.Mod Unit) ≤ ball 0 := by gcongr
  have k := h H p.le (lat F ⊔ ball H) (sup_le inf_le_right l) (by simp) (by sites)
  rw [twist_ball, add_zero, len_sup_of_le le_sup_left, sup_comm (ball H), lat, sup_comm _ (ball H), ← sup_inf_assoc_of_le _ l, len_inf', sup_comm] at k
  simp only [excMod, lat, Lax.map_top, top_inf_eq]
  linear_combination (norm := (apply le_of_eq; field_simp; ring)) k / H

omit [∀ i, (w i).IsMean] in
theorem Fits.exists_relations_of_one_copy {i M A r κ} (h : Fits τ u e i M A r κ) {R : Set Site} {b : P i → (K i).Sub Unit} {J t m c x y} (d : Disjoint T R)
    (ob : ∀ z, On R (b z)) (oj : On (T ∪ R) J) (share : (w i).share (fun z => A z ⊔ b z) J ≤ r * x) (corank : exc (span M) J ≤ κ * r * y)
    (firm : HallConditionAtDepths R M J t (m * (κ * r)) (c * (κ * r))) (t0 : 0 < t := by positivity) (m0 : 0 ≤ m := by positivity) (c0 : 0 ≤ c := by positivity)
    (x0 : 0 ≤ x := by positivity) (y0 : 0 ≤ y := by positivity) : ∃ J, On (T ∪ R) J ∧ (w i).share (fun z => τ.ker i z ⊔ b z) J ≤ 2 * τ.r i * x ∧
      exc ⊤ J ≤ (1 + e) * u * y ∧ HallConditionAtDepths R (ball 0) J t (m * ((1 - e) * u)) (c * ((1 + e) * u)) := by
  obtain ⟨-, oa, n, g, og, onto, ker, rank, lo, hi⟩ := h
  refine ⟨g.preimage (J.pow _), Class.relPreimage _ (On.inl og) (Class.pow _ oj), ?_, ?_, fun H H0 F a b o => ?_⟩
  · grw [← rank, mul_assoc, ← share, Weight.share, Weight.share, ← Weight.const_mul]
    refine (w i).mono fun z => ?_
    grw [← ker z, ← pow_unit (b z), ← Anchored.preimage_sup_pow (On.indep og (ob z) d) (On.indep (Class.pow _ (oa z)) (ob z) d), g.excess_preimage_le₄, ← Lin.Sub.pow_sup]
    simp
  · have top : g.preimage ((span M).pow _) = ⊤ := top_unique (g.image_le_iff.1 (by simpa using congr(span $onto).le))
    grw [← top, g.excess_preimage_le₄, excess_pow, corank, ← hi]; simp [mul_assoc]
  · grw [← HallConditionAtDepths.of_act t0 (onto ▸ firm.pow t0 n) (On.compl og d.symm) H H0 F a b o, lo, ← hi]; apply le_of_eq; ring

theorem Sequence.hasWeakHull {Y : Presented k S} (h : Sequence 𝒱 τ Y.unit e) (p : 𝒱.stages.Presents τ.reduce Y) (source : Y.source = ⊤) {ε μ ν : ℝ} {ℓ : ℕ}
    (e0 : 0 < e) (e1 : e ≤ 1 / 30) (deep : 1 ≤ 2 ^ ℓ * e) (hμ : μ ∈ Set.Icc (1 / 2) 2) (hε : ε ∈ Set.Icc 0 (1 / 4))
    (big : 1000 * e * (ℓ + 1) ≤ ε * |1 - μ|) (hν : ν ≤ min μ 1 - ε - 20 * e) : p.meaning.HasWeakHull μ ν := by
  obtain ⟨Θ, Θ0, firm⟩ := exists_hallConditionAtDepths e0 e1 deep hμ ⟨hε.1, by linarith [hε.2]⟩ big
  have u0 := Y.pos; have p0 := h.pos
  have μ0 : 0 < μ := by linarith [hμ.1]
  obtain ⟨m, hm, m0, m1⟩ : ∃ m, min μ 1 - ε - e = m ∧ 0 ≤ m ∧ m ≤ μ :=
    ⟨_, rfl, by linarith [le_min hμ.1 one_half_lt_one.le, hε.2], by linarith [min_le_left μ 1, hε.1]⟩
  obtain ⟨Λ₀, firm⟩ := eventually_atTop.1 ((eventually_ge_atTop (4 * h.price / e)).and firm)
  refine fun γ γ0 => ⟨h.price, fun η η0 => ((h.boxes Λ₀ η η0).and_eventually (eventually_gt_atTop 0)).mono
    fun z ⟨⟨s, D, ⟨D1, D2⟩, box, above, Λ, large, boxed⟩, z0⟩ => ⟨s, box, ?_⟩⟩
  obtain ⟨large, firm⟩ := firm Λ large
  obtain ⟨R, B, b, copy, dj⟩ := exists_isCopy S h.value s τ.countable
  have ob := copy.on_value h.on_value
  obtain ⟨values, a, honest⟩ : 𝒱.Values B b ∧ ∃ a, IsCopy S 𝒱.value s R B a := by
    clear * - copy
    induction copy with
    | zero => exact ⟨IsCopy.zero.values, _, .zero⟩
    | member g m => exact ⟨by simpa [Valued.Values] using 𝒱.stages.value.perm g (h.values m), _, .member g m⟩
    | add c c' d v v' =>
      refine ⟨𝒱.stages.value.congr (𝒱.stages.value.sup v.1 v'.1) (tendsto_const_nhds.congr' ?_), _, v.2.choose_spec.add v'.2.choose_spec d⟩
      filter_upwards [tendsto_fst_inMean.eventually 𝒱.pos] with x p
      simp [(redMod_indep p (c.on_value h.on_value _ x.2) (On.compl (c'.on_value h.on_value _ x.2) d)).2]
  have α0 := (S.over_prod s).pos
  replace above := above.holds honest dj (by positivity)
  simp only [← copy.sample_top_eq_plain h.on_value] at boxed
  have hα := copy.rank
  generalize (S.prod s).rank = α at *
  have ⟨D0, Λ0⟩ : 0 < D ∧ 0 < Λ := ⟨lt_of_lt_of_le (by positivity) D1, lt_of_lt_of_le (by positivity) large⟩
  have ex (i) : ∃ J, On (T ∪ R) J ∧ (Fits τ Y.unit e i (h.M i) (h.A i) (h.r i) (h.κ i) ∧ Boxed (w i) (h.M i) (h.A i) (sampledSystem₂ ⊤ (b i)) (h.r i) (h.κ i) D α Λ e →
      (w i).share (fun z => τ.ker i z ⊔ b i z) J ≤ 2 * τ.r i * (2 * α / Λ) ∧ exc ⊤ J ≤ (1 + e) * Y.unit * ((1 + e) * D * α) ∧
      HallConditionAtDepths R (ball 0) J (D * α / μ) (m * ((1 - e) * Y.unit)) (Θ * ((1 + e) * Y.unit))) := by
    refine (em (_ ∧ _)).elim (fun ⟨fits, boxed⟩ => ?_) fun n => ⟨⊥, Class.bot _, fun k => (n k).elim⟩
    obtain ⟨J, o, share, corank, firm⟩ := firm boxed τ.countable copy.countable dj fits.lies fits.on_kernel (ob i)
    exact (fits.exists_relations_of_one_copy (w := w) (x := 2 * α / Λ) (y := (1 + e) * D * α) dj (ob i) o (share.trans_eq (by ring)) (corank.trans_eq (by ring))
      (hm ▸ firm)).imp fun _ k => ⟨k.1, fun _ => k.2⟩
  choose J oj good using ex
  replace good := 𝒱.index.eventually ((h.fits.and boxed).mono good)
  have := HasLim.of_on (τ.countable.union copy.countable) oj
  have top : 𝒱.lim (fun _ => ⊤) = (⊤ : k.Sub Unit) := by simp [Valued.lim]
  have lim (X Z : ∀ i, (K i).Sub Unit) [HasLim X] [HasLim Z] : Tendsto (fun j => excMod j.1 (X j.2) (Z j.2)) 𝒱.l (𝓝 (exc (𝒱.lim X) (𝒱.lim Z))) :=
    (𝒱.stages.const.exc (𝒱.rep X) (𝒱.rep Z)).congr' (𝒱.pos.mono fun _ p => (excMod_eq_excess _ _ p).symm)
  have takes := 𝒱.takes τ (J := J) (δ := e * α / h.price) values (On.compl copy.on dj) (fun i z => On.compl (ob i z) dj) (by simp [h.top]) fun ε p => by
    filter_upwards [good, 𝒱.pos] with j ⟨share, _⟩ q
    refine ((w j.2).mono (fun z => reducedExcess_le_excess _ _ q) (by simp only [excMod_eq_excess _ _ q]; fun_prop)).trans (share.trans ?_)
    have := τ.pos j.2
    grw [← large, ← p.le]; apply le_of_eq; field_simp; ring
  have corank := le_of_tendsto (lim (fun _ => ⊤) J) ((good.and 𝒱.pos).mono fun j k => (reducedExcess_le_excess _ _ k.2).trans k.1.2.1)
  have grows : Grows R ⊤ (𝒱.lim J) (z ^ 2 / μ * α) (m * ((1 - e) * Y.unit) * (z ^ 2 / μ * α)) := fun F _ o => by
    obtain ⟨X, rfl⟩ := 𝒱.surjective F
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    obtain ⟨g, Q, fix, -, d, ox⟩ := exists_perm_seq copy.countable o X
    have pos := exc_nonneg (𝒱.lim X) (𝒱.lim J)
    have := le_of_tendsto_of_tendsto ((h.deep.const_div_atTop (Θ * ((1 + e) * Y.unit))).const_sub (m * ((1 - e) * Y.unit)))
      ((lim (fun _ => ⊤) fun i => perm g (X i)).add ((lim (fun i => perm g (X i)) J).div_const _))
      ((good.and 𝒱.pos).mono fun j k => k.1.2.2.le_excMod k.2 (On.compl (ox _) d))
    grw [top, show (𝒱.lim fun i => perm g (X i)) = 𝒱.lim X by simpa [Valued.lim] using fix, ← D1] at this
    linear_combination (norm := (apply le_of_eq; field_simp; ring)) z ^ 2 / μ * α * this
  obtain ⟨U, o, rank, large⟩ := grows.exists_general (ε := γ * z ^ 2 * Y.unit * α) copy.countable τ.countable dj (Class.top _) (by positivity) (by positivity)
  obtain ⟨Q, d, c, o⟩ := On.exists_countable o
  rw [h.top] at above
  have holds := above.of_le (X := ⊤ ⊓ U) takes (by positivity) (𝒱.rep _) (by simp [h.top]) (le_top.trans top.ge)
  refine ⟨R ∪ Q, B, U, copy.countable.union c, by rw [p.sites]; sites, On.inl copy.on, On.inr o, copy.sys, hα ▸ rank,
    p.spansAt 𝒱.generic_stages (source ▸ holds.mono ?_) (by positivity) (copy.countable.union c) (by sites) (On.inl copy.on) (On.inr o)⟩
  grw [corank, ← large, D2, ← hα, show ν ≤ m - 19 * e by linarith]
  have : (1 + e) ^ 3 ≤ 1 + 4 * e := by nlinarith [mul_pos e0 e0]
  linear_combination (norm := (apply le_of_eq; field_simp; ring)) Y.unit * z ^ 2 * α / μ * (μ * this + e * (m1 + 7 * hμ.2) + 5 * e0.le)

end

theorem hasSpread {C : ℝ} (C0 : 0 < C) : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω}
    {f : SitedFieldEmbedding S.const.lin k} {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
    {P : I → Type} {w : ∀ i, Weight (P i)} [∀ i, (w i).IsMean] {T : Set Site} {𝒱 : Valued S f 𝒰 K w} {τ : Target K P T} {Y : Presented k S}
    (p : 𝒱.stages.Presents τ.reduce Y), Y.source = ⊤ → Sequence 𝒱 τ Y.unit (C * c ^ 2) → p.meaning.HasSpread (c ^ (3 / 5 : ℝ)) := by
  have small (a : ℝ) {n : ℕ} (p : n ≠ 0) : ∀ᶠ x : ℝ in 𝓝 0, a * x ^ n ≤ 1 :=
    ((by fun_prop : Continuous fun x : ℝ => a * x ^ n).tendsto' 0 0 (by simp [p])).eventually_le_const one_pos
  have root : Tendsto (fun c : ℝ => c ^ (1 / 10 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    ((Real.continuous_rpow_const (by norm_num)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, root.eventually (small 4 one_ne_zero), root.eventually (small C⁻¹ one_ne_zero),
    root.eventually (small (100000 * C) one_ne_zero)] with c (c0 : 0 < c) s₁ s₂ s₃ Ω k _ _ _ _ _ S f I 𝒰 _ K _ _ P w _ T 𝒱 τ Y p source h
  have x0 := Real.rpow_pos_of_pos c0 (1 / 10)
  rw [show c ^ 2 = (c ^ (1 / 10 : ℝ)) ^ 20 by rw [← Real.rpow_mul_natCast c0.le]; norm_num] at h
  rw [show c ^ (3 / 5 : ℝ) = (c ^ (1 / 10 : ℝ)) ^ 6 by rw [← Real.rpow_mul_natCast c0.le]; norm_num]
  generalize c ^ (1 / 10 : ℝ) = x at *
  have x1 : x ≤ 1 := by linarith
  obtain ⟨ℓ, deep, big⟩ : ∃ ℓ : ℕ, 1 ≤ 2 ^ ℓ * (C * x ^ 20) ∧ 1000 * (C * x ^ 20) * (ℓ + 1) ≤ (x ^ 6) ^ 2 / 2 * x ^ 6 := by
    refine ⟨⌈x⁻¹⌉₊ * 21, ?_, ?_⟩
    · grw [pow_mul, ← show x⁻¹ ≤ 2 ^ ⌈x⁻¹⌉₊ from (Nat.le_ceil _).trans (mod_cast Nat.lt_two_pow_self.le)]; field_simp at s₂ ⊢; exact s₂
    · push_cast; grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; nlinarith [mul_pos C0 x0]
  have θ1 : x ^ 6 ≤ 1 / 4 := by linarith [pow_le_of_le_one x0.le x1 (n := 6) (by simp)]
  have ⟨θ0, e0⟩ : 0 < x ^ 6 ∧ 0 < C * x ^ 20 := by constructor <;> positivity
  generalize x ^ 6 = θ at *; generalize C * x ^ 20 = e at *
  have sq : θ ^ 2 ≤ θ / 4 := by nlinarith
  have e1 : e ≤ θ ^ 2 / 40 := by nlinarith [mul_nonneg e0.le ℓ.cast_nonneg, sq_nonneg θ]
  have := sq_nonneg θ
  refine ⟨⟨θ0, by linarith⟩, ?_, ?_⟩ <;>
    refine h.hasWeakHull p source (ε := θ ^ 2 / 2) e0 (by linarith) deep ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩
      (big.trans (mul_le_mul_of_nonneg_left (le_abs.2 ?_) (by positivity))) ?_
  exacts [.inl (by linarith), by rw [min_eq_left] <;> linarith, .inr (by linarith), by rw [min_eq_right] <;> linarith]

end RankTwoForms.Congruence.Spread
