import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.FibreSumConcavity
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.GenericFreeness
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Trace

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree SteinbergRankThree.Half Finset
open scoped NNReal

variable [SteinbergRankThree.Datum] {P ι : Type} [Leaf P] [Fintype ι] {U V Y Z : Set P} {x : P → Var P → Cl} {𝕜 : Coef}

theorem exists_conjugate (τ : Cl ≃ₐ[ℚ_[ℓ]] Cl) (z : P) : ∃ y, height y ≤ height z ∧ ∀ f : P → Cl, IsFn ⊥ f → f y = τ (f z) :=
  (exists_conjugate_point τ (exists_region z).choose_spec).imp fun y ⟨_, e⟩ => ⟨height_le.2 ⟨one_le_height z, fun g m => by
    rw [e g (isFn_of_mem m), ← show ‖g z‖₊ = ‖τ (g z)‖₊ from NNReal.eq (spectralNorm_eq_of_equiv τ _)]; exact le_height m z⟩, e⟩

variable (P) in
theorem exists_parts (ρ : ℝ≥0) (𝕜 : Coef) : ∃ (n : ℕ) (b : Fin n → Cl), ∀ f ∈ Integral 𝕜 {z : P | height z ≤ ρ}, ∃ g : Fin n → P → Cl,
    (∀ k, g k ∈ Integral ⊥ {z | height z ≤ ρ}) ∧ ∀ z, f z = ∑ k, b k * g k z := by
  let b := Module.finBasis ℚ_[ℓ] 𝕜.field
  obtain ⟨C, c⟩ := (eventually_all.2 fun k => eventually_all.2 fun τ : 𝕜.field →ₐ[ℚ_[ℓ]] Cl =>
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_l_lt).mul_const ‖τ (b.traceDual k)‖).eventually_le_const (u := 1) (by simp)).exists
  refine ⟨_, fun k => b k * ((ℓ : Cl) ^ C)⁻¹, fun f h => ?_⟩
  obtain ⟨g, a, e⟩ := h.1.exists_sum_basis b
  refine ⟨fun k z => ℓ ^ C * g k z, fun k => ⟨((isFn_natCast _).pow _).mul (a k), fun z m => ?_⟩, by simpa only [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero C l_ne)]⟩
  have x (τ : 𝕜.field →ₐ[ℚ_[ℓ]] Cl) : ‖∑ j, τ (b j) * g j z‖ ≤ 1 := by
    let τ' := AlgEquiv.ofBijective (τ.liftNormal Cl) (AlgHom.normal_bijective ..)
    have t (x : 𝕜.field) : τ' x = τ x := τ.liftNormal_commutes Cl x
    obtain ⟨y, l, v⟩ := exists_conjugate τ'.symm z
    have : ‖τ' (f y)‖ ≤ 1 := (spectralNorm_eq_of_equiv τ' _).symm.trans_le (h.2 y (l.trans m))
    simpa only [e, v _ (a _), map_sum, map_mul, t, AlgEquiv.apply_symm_apply] using this
  have y : g k z = ∑ τ : 𝕜.field →ₐ[ℚ_[ℓ]] Cl, τ (b.traceDual k) * ∑ j, τ (b j) * g j z := by
    simp only [mul_sum, ← mul_assoc, ← map_mul]; rw [sum_comm]
    simp only [← sum_mul, ← trace_eq_sum_embeddings, b.trace_traceDual_mul]; simp
  change ‖_ * g k z‖ ≤ 1
  rw [y, mul_sum]; exact ultrametric_norm_sum_le₈ fun τ _ => by grw [norm_mul, norm_mul, x, mul_one, norm_pow, c]

theorem exists_completion (e : Finset (P → Cl)) (ie : ∀ f ∈ e, f ∈ Integral 𝕜 Y)
    (h : ∀ f ∈ Integral 𝕜 Y, ∃ G : e → MvPowerSeries (Var P) 𝕜.int, ∀ z ∈ Z, ‖x z‖ < 1 → f z = ∑ i, tate (x z) (G i) * i.1 z) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (MvPowerSeries (Var P) 𝕜.int) B) (j : Integral 𝕜 Y →+* B) (ev : {z ∈ Z | ‖x z‖ < 1} → B →+* Cl),
      (∀ f g, (∀ z, ev z f = ev z g) → f = g) ∧ (∀ z f, ev z (j f) = f.1 z) ∧ (∀ z (F : MvPowerSeries (Var P) 𝕜.int), ev z (algebraMap _ B F) = tate (x z) F) ∧
        Submodule.span (MvPowerSeries (Var P) 𝕜.int) (.range fun i : e => j ⟨i, ie i i.2⟩) = ⊤ := by
  let : Algebra (MvPowerSeries (Var P) 𝕜.int) ({z ∈ Z | ‖x z‖ < 1} → Cl) := (RingHom.pi fun z : {z ∈ Z | ‖x z‖ < 1} => (tateHom 𝕜 z.2.2).toRingHom).toAlgebra
  let r : Integral 𝕜 Y →+* {z ∈ Z | ‖x z‖ < 1} → Cl := RingHom.pi fun z => (Pi.evalRingHom _ z.1).comp (Integral 𝕜 Y).val.toRingHom
  let B := Algebra.adjoin (MvPowerSeries (Var P) 𝕜.int) (MonoidHom.mrange r : Set ({z ∈ Z | ‖x z‖ < 1} → Cl))
  refine ⟨B, _, inferInstance, r.codRestrict B fun f => Algebra.subset_adjoin ⟨f, rfl⟩, fun z => (Pi.evalRingHom _ z).comp B.val.toRingHom,
    fun _ _ e => Subtype.ext (funext e), fun _ _ => rfl, fun _ _ => rfl, eq_top_iff.2 fun f _ => ?_⟩
  refine (Submodule.comap_map_eq_of_injective (f := B.val.toLinearMap) Subtype.val_injective _).le (Submodule.mem_comap.2 ((?_ : B.toSubmodule ≤ _) f.2))
  refine (Algebra.adjoin_toSubmodule_le _).2 ?_
  rw [Submonoid.closure_eq, Submodule.map_span, ← Set.range_comp]; rintro _ ⟨f, rfl⟩
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ((h f f.2).imp fun G k => funext fun z => (Finset.sum_apply ..).trans (k z z.2.1 z.2.2).symm)

theorem Inner.exists_basis (h : Inner Y Z) {𝕜₀} (fn : ∀ i, IsFn 𝕜₀ (x · i)) (proper : ∀ z ∈ Z, ‖x z‖ ≤ 1 → z ∈ Y) :
    ∃ 𝕜 ≥ 𝕜₀, ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (e : d → Integral 𝕜 {z ∈ Z | ‖x z‖ ≤ 1}) (Δ D : MvPowerSeries (Var P) 𝕜.int), Δ ≠ 0 ∧ D ≠ 0 ∧
      (∀ f ∈ Integral 𝕜 {z ∈ Z | ‖x z‖ ≤ 1}, ∃ G : d → MvPowerSeries (Var P) 𝕜.int, ∀ z ∈ Z, ‖x z‖ < 1 → tate (x z) Δ * f z = ∑ p, tate (x z) (G p) * (e p).1 z) ∧
      ∀ y, ‖y‖ < 1 → tate y Δ ≠ 0 → tate y D ≠ 0 → ∃ z : d → P, (∀ a, z a ∈ Z ∧ x (z a) = y) ∧
        tate y D = tate y Δ ^ Fintype.card d * (Matrix.of fun p a => (e p).1 (z a)).det ^ 2 := by
  classical
  obtain ⟨𝕜, A, e, le, M, ie, span⟩ := h.exists_finite fn proper
  obtain ⟨B, _, _, j, ev, ext, ej, ea, top⟩ := exists_completion e ie span
  have : Module.Finite (MvPowerSeries (Var P) 𝕜.int) B := ⟨top ▸ Submodule.fg_span (Set.finite_range _)⟩
  have : IsReduced B := ⟨fun f n => ext _ _ fun z => by simpa using n.map (ev z)⟩
  have : IsDomain (MvPowerSeries (Var P) 𝕜.int) := NoZeroDivisors.to_isDomain _
  have : CharZero (MvPowerSeries (Var P) 𝕜.int) := MvPowerSeries.constantCoeff.charZero
  obtain ⟨d, Δ, n, ⟨c⟩⟩ := exists_coordinates top
  refine ⟨𝕜, le, d, inferInstance, inferInstance, fun p => ⟨p, ie p p.1.2⟩, Δ, _, n, c.det_ne n, fun f m => ⟨c.co (j ⟨f, m⟩), fun z k l => ?_⟩, fun y l n n' => ?_⟩
  · simpa only [map_sum, Algebra.smul_def, map_mul, ej, ea] using congr(ev ⟨z, k, l⟩ $(c.sum (j ⟨f, m⟩))).symm
  let := (tateHom 𝕜 l).toRingHom.toAlgebra
  obtain ⟨χ, eq⟩ := c.exists_points (L := Cl) n n'
  have poly (a) (p : MvPolynomial (Var P) 𝕜.int) (f : Integral 𝕜 {z ∈ Z | ‖x z‖ ≤ 1}) (k : ∀ z, f.1 z = p.aeval (x z)) : χ a (j f) = p.aeval y := by
    rw [ext (j f) (algebraMap (MvPowerSeries (Var P) 𝕜.int) B p) fun z => by rw [ej, ea, k, ← tateHom_coe z.2.2]; rfl, AlgHom.commutes]; exact tateHom_coe l p
  have pt (a) : ∃ z ∈ Z, ∀ f, χ a (j f) = f.1 z := by
    obtain ⟨z, m, k⟩ := M.point (AlgHom.comp ⟨(χ a).toRingHom.comp j, fun r => (poly a (.C r) _ (by simp)).trans (by simp)⟩ (Subalgebra.inclusion M.le))
      fun f => nnnorm_le_of_isIntegral (R := MvPowerSeries (Var P) 𝕜.int) (norm_tate_le_one l) (IsIntegral.map (χ a) (.of_finite ..))
    refine ⟨z, m.1, fun f => ?_⟩
    obtain ⟨u, mu, n, mf⟩ := M.exists_mul_mem f.2.1
    have k₁ : χ a (j ⟨u, M.le mu⟩) = u z := k ⟨u, mu⟩
    have k₂ : χ a (j (⟨u, M.le mu⟩ * f)) = u z * f.1 z := k ⟨_, mf⟩
    rw [map_mul, map_mul, k₁] at k₂; exact mul_left_cancel₀ (n z m) k₂
  choose z m k using pt
  refine ⟨z, fun a => ⟨m a, funext fun v => ?_⟩, by simp only [k] at eq; exact eq⟩
  simpa [k] using poly a (.X v) ⟨(x · v), (fn v).mono le, fun z m => (norm_le_pi_norm (x z) v).trans m.2⟩ (by simp)

theorem exists_fibred {ρ₀ : ℝ≥0} {ρ r : ℝ} (h : Inner Y {z | height z ≤ ρ₀}) {𝕜₀} (fn : ∀ i, IsFn 𝕜₀ (x · i)) (proper : ∀ z, height z ≤ ρ₀ → ‖x z‖ ≤ 1 → z ∈ Y)
    (inn : Inner U V) (mr : r ∈ Set.Ico 0 1) (hV : ∀ z ∈ V, height z ≤ ρ₀ ∧ ‖x z‖ ≤ r) (lt : ρ < 1) (hU : ∀ z, height z ≤ ρ₀ → ‖x z‖ ≤ ρ → z ∈ U) (lifts : Lifts U x)
    (onto : ∀ (𝕜 : Coef) (F : MvPowerSeries (Var P) 𝕜.int), F ≠ 0 → ∃ z ∈ V, tate (x z) F ≠ 0) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d), Nonempty d ∧ Nonempty (Fibred d U {z | height z ≤ ρ₀} x ρ) := by
  obtain ⟨𝕜, le, d, _, _, e, Δ, D, nΔ, nD, span, pts⟩ := h.exists_basis fn proper
  have := Leaf.nonempty (P := P)
  choose! pt mem eq using pts
  have anti := Integral_anti (𝕜 := 𝕜) (Y' := V) (Y := {z ∈ {z | height z ≤ ρ₀} | ‖x z‖ ≤ 1}) fun z m => (hV z m).imp_right (·.trans mr.2.le)
  refine ⟨d, ‹_›, ‹_›, not_isEmpty_iff.1 fun _ => ?_, V, inn, fun z m => (hV z m).1, 𝕜, fun v => (fn v).mono le, r, mr, fun z m => (hV z m).2, lt, lifts, (e ·),
    fun p => anti (e p).2, Δ, Δ * D, mul_ne_zero nΔ nD, fun 𝕜' => (exists_parts P ρ₀ 𝕜').imp fun n => .imp fun b k f m p => ?_, pt, fun y l n => ?_⟩
  · obtain ⟨⟨z, m, n⟩, G, k⟩ := And.intro (onto 𝕜 Δ nΔ) (span 1 (one_mem _))
    simpa [n] using k z (hV z m).1 ((hV z m).2.trans_lt mr.2)
  · obtain ⟨g, mg, k⟩ := k f m
    choose G eG using fun j => span (e p * g j) (mul_mem (e p).2 ⟨(mg j).1.mono bot_le, fun z m => (mg j).2 z m.1⟩)
    refine ⟨G, fun z m => ?_⟩
    simp only [sum_mul, mul_assoc]; rw [sum_comm, k, mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by rw [← mul_sum, ← eG j z (hV z m).1 ((hV z m).2.trans_lt mr.2), Pi.mul_apply]; ring
  have l₁ := l.trans_lt lt
  rw [show tate y (Δ * D) = tate y Δ * tate y D from map_mul (tateHom 𝕜 l₁) ..] at n ⊢
  obtain ⟨n, n'⟩ := mul_ne_zero_iff.1 n
  have mem := mem y l₁ n n'
  refine ⟨fun a => ⟨hU _ (mem a).1 (by rwa [(mem a).2]), (mem a).2⟩, by grw [norm_mul, norm_tate_le_one l₁ D, mul_one], ?_⟩
  rw [norm_mul]; refine (mul_le_of_le_one_left (norm_nonneg _) (norm_tate_le_one l₁ Δ)).trans ?_
  rw [eq y l₁ n n', norm_mul, norm_pow, norm_pow]; gcongr
  refine pow_le_of_le_one (norm_nonneg _) ?_ two_ne_zero
  rw [Matrix.det_apply]; refine ultrametric_norm_sum_le₈ fun s _ => ?_
  rw [norm_units_zsmul, norm_prod]
  exact prod_induction _ (· ∈ Set.Icc (0 : ℝ) 1) (fun _ _ => unitInterval.mul_mem) unitInterval.one_mem
    (fun a _ => ⟨norm_nonneg _, (e (s a)).2.2 _ ⟨(mem a).1, by rw [(mem a).2]; exact l₁.le⟩⟩) |>.2

open Polynomial in
theorem exists_tate_ne_near {F : MvPowerSeries ι 𝕜.int} (n : F ≠ 0) {r : ℝ} (p : 0 < r) (l : r < 1) {a : ι → Cl} (la : ‖a‖ ≤ r) : ∃ y, ‖y‖ < r ∧ tate (a + y) F ≠ 0 := by
  obtain ⟨b, lb, nb⟩ := exists_tate_ne n p l
  obtain ⟨k, lk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 nb) l
  obtain ⟨f, -, near⟩ := exists_truncation F k
  replace near (y) (o : ‖y‖ ≤ r) := (near y (o.trans_lt l)).trans (pow_le_pow_left₀ (norm_nonneg _) o k)
  obtain ⟨q, eq⟩ : ∃ q : Cl[X], ∀ t, q.eval t = f.aeval (a + t • (b - a)) := ⟨f.aeval fun i => C (a i) + X * C ((b - a) i), fun t =>
    (MvPolynomial.comp_aeval_apply _ ((aeval (R := Cl) t).restrictScalars 𝕜.int) f).trans (congrArg (MvPolynomial.aeval · f) (by ext; simp))⟩
  have gauss (c : Cl) (l : ‖c‖ ≤ 1) : ∀ᶠ t in gaussPoint, ‖c‖ ^ q.natDegree * ‖q.eval 1‖ ≤ ‖q.eval (c * t)‖ := by
    clear eq
    induction q using roots_induction with
    | const => simp
    | step q γ n i =>
      filter_upwards [i, gauss_affine (-γ) c] with t i g
      rw [natDegree_mul (X_sub_C_ne_zero _) n]; simp only [natDegree_X_sub_C, pow_add, pow_one, eval_mul, norm_mul, eval_sub, eval_X, eval_C]
      rw [mul_mul_mul_comm]; gcongr
      rw [← norm_mul, ← neg_add_eq_sub γ (c * t), g, mul_sub]; exact ultrametric_norm_sub_le₇ (by simp) (le_max_of_le_left (by grw [norm_mul, l]; simp))
  rw [← norm_eq_of_lt ((near b lb).trans_lt lk)] at lk
  obtain ⟨s, s₁, s₀, ls⟩ := ((eventually_ge_nhds (one_pos (α := ℝ))).and
    ((Continuous.tendsto' (f := fun s : ℝ => s ^ q.natDegree * ‖q.eval 1‖) (by fun_prop) 1 _ (by simp [eq])).eventually_const_lt lk)).exists_lt
  obtain ⟨c, (lo : s < ‖c‖), (hi : ‖c‖ < 1)⟩ := exists_nnnorm_between (a := ⟨s, s₀⟩) (b := 1) s₁
  obtain ⟨t, u, g⟩ := (gauss_norm.and (gauss c hi.le)).exists
  have lt : ‖(c * t) • (b - a)‖ < r := by
    grw [norm_smul, sub_eq_add_neg, IsUltrametricDist.norm_add_le_max, norm_neg, la, lb]; simpa [u, p]
  refine ⟨_, lt, fun z => ls.not_ge ?_⟩
  grw [lo, g, eq, ← near (a + (c * t) • (b - a)) ((IsUltrametricDist.norm_add_le_max ..).trans (max_le la lt.le)), z, sub_zero]

end SteinbergForms.Length
