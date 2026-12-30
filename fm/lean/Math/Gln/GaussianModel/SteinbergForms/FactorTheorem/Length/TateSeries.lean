import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.FractionApproximation

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Set
open scoped NNReal Pointwise

variable [SteinbergRankThree.Datum] {P ι α : Type} [Leaf P] [Fintype ι] {𝕜 : Coef} {x : ι → Cl} {F : MvPowerSeries ι 𝕜.int} {Y Z : Set P}

theorem summable_of_mem {f : α → Cl} (m : ∀ a, f a ∈ 𝕜) (t : Tendsto f cofinite (𝓝 0)) : ∃ s ∈ 𝕜, HasSum f s :=
  have : FiniteDimensional ℚ_[ℓ] 𝕜.field.toSubmodule := 𝕜.finite
  cauchySeq_tendsto_of_isComplete 𝕜.field.toSubmodule.complete_of_finiteDimensional (fun _ => 𝕜.field.sum_mem fun a _ => m a)
    (NonarchimedeanAddGroup.cauchySeq_sum_of_tendsto_cofinite_zero t)

theorem exists_fix (next : α → α) (p : α → 𝕜.int) : ∃ H : α → 𝕜.int, ∀ a, H a = p a + ℓ * H (next a) := by
  have b (a j) : ‖ℓ ^ j * (p (next^[j] a)).1‖ ≤ ‖(ℓ : Cl)‖ ^ j := by rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (p _).2.2
  choose s m h using fun a => summable_of_mem (fun j => mul_mem (pow_mem (natCast_mem 𝕜 ℓ) j) (p (next^[j] a)).2.1)
    (Nat.cofinite_eq_atTop ▸ squeeze_zero_norm (b a) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_l_lt))
  refine ⟨fun a => ⟨s a, m a, nnnorm_le_of_hasSum (h a) fun j => (b a j).trans (pow_le_one₀ (norm_nonneg _) norm_l_lt.le)⟩, fun a => Subtype.ext ?_⟩
  exact ((h a).unique (.zero_add (((h (next a)).mul_left (ℓ : Cl)).congr_fun fun j => by simp [pow_succ', mul_assoc]))).trans (by simp)

def tate (x : ι → Cl) (F : MvPowerSeries ι 𝕜.int) : Cl := ∑' d, (F.coeff d).1 * ∏ i, x i ^ d i

theorem norm_term_le (x : ι → Cl) (c : 𝕜.int) (d : ι →₀ ℕ) : ‖c.1 * ∏ i, x i ^ d i‖ ≤ ‖x‖ ^ d.degree :=
  (nnnorm_monomial_le (nnnorm_le_pi_nnnorm x) c.1 d).trans (mul_le_of_le_one_left' c.2.2)

theorem sums_tate (h : ‖x‖ < 1) (F : MvPowerSeries ι 𝕜.int) : Sums (F.map 𝕜.int.subtype) x (tate x F) := by
  obtain ⟨𝕜', l, m⟩ := ((eventually_ge_atTop 𝕜).and (eventually_all.2 fun i => Coef.eventually_mem (x i))).exists
  have t : Tendsto (fun d : ι →₀ ℕ => d.degree) cofinite atTop := tendsto_atTop.2 fun n => (Finsupp.finite_of_degree_le n).subset fun d (h : ¬n ≤ d.degree) => (le_of_not_ge h :)
  obtain ⟨_, -, s⟩ := summable_of_mem (𝕜 := 𝕜') (fun d => mul_mem (l (F.coeff d).2.1) (prod_mem fun i _ => pow_mem (m i) _))
    (squeeze_zero_norm (fun d => norm_term_le x (F.coeff d) d) ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).comp t))
  exact s.summable.hasSum

def tateHom (𝕜 : Coef) (h : ‖x‖ < 1) : MvPowerSeries ι 𝕜.int →ₐ[𝕜.int] Cl :=
  have c (c : 𝕜.int) : tate x (.C c) = c := (sums_tate h _).unique (by rw [MvPowerSeries.map_C]; exact sums_C _)
  { toFun := tate x
    map_one' := c 1
    map_zero' := by simpa using c 0
    commutes' := c
    map_add' F G := (sums_tate h _).unique (by rw [map_add]; exact Sums.add (sums_tate h F) (sums_tate h G))
    map_mul' F G := (sums_tate h _).unique (by rw [map_mul]; exact Sums.mul (sums_tate h F) (sums_tate h G)) }

theorem tateHom_apply (h : ‖x‖ < 1) (F) : tateHom 𝕜 h F = tate x F := rfl

theorem tateHom_coe (h : ‖x‖ < 1) (p : MvPolynomial ι 𝕜.int) : tateHom 𝕜 h p = p.aeval x := by
  have k (i) : tateHom 𝕜 h (.X i) = x i := (sums_tate h _).unique (by rw [MvPowerSeries.map_X]; exact sums_X i)
  induction p using MvPolynomial.induction_on <;> simp [MvPowerSeries.c_eq_algebraMap, *]

theorem norm_tate_le (h : ‖x‖ < 1) {n : ℕ} (z : ∀ d : ι →₀ ℕ, d.degree < n → F.coeff d = 0) : ‖tate x F‖ ≤ ‖x‖ ^ n :=
  IsUltrametricDist.norm_tsum_le_of_forall_le fun d => (lt_or_ge d.degree n).elim (fun l => by simp [z d l])
    fun l => (norm_term_le ..).trans (pow_le_pow_of_le_one (norm_nonneg _) h.le l)

theorem norm_tate_le_one (h : ‖x‖ < 1) (F : MvPowerSeries ι 𝕜.int) : ‖tate x F‖ ≤ 1 := norm_tate_le (n := 0) h (by simp)

theorem exists_truncation (F : MvPowerSeries ι 𝕜.int) (n : ℕ) :
    ∃ p : MvPolynomial ι 𝕜.int, p.totalDegree ≤ n ∧ ∀ x : ι → Cl, ‖x‖ < 1 → ‖p.aeval x - tate x F‖ ≤ ‖x‖ ^ n := by
  classical
  refine ⟨∑ d ∈ (Finsupp.finite_of_degree_le n).toFinset, .monomial d (F.coeff d), MvPolynomial.totalDegree_finsetSum_le fun d m =>
    (MvPolynomial.totalDegree_monomial_le ..).trans (by rwa [Finite.mem_toFinset] at m), fun x h => ?_⟩
  rw [← tateHom_coe h, ← tateHom_apply h, ← map_sub]
  exact norm_tate_le h fun d l => by rw [map_sub, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]; simp [l.le]

theorem exists_tate_ne (n : F ≠ 0) {r : ℝ} (p : 0 < r) (l : r < 1) : ∃ x : ι → Cl, ‖x‖ ≤ r ∧ tate x F ≠ 0 := by
  lift r to ℝ≥0 using p.le
  contrapose! n; ext d
  simpa [(NNReal.coe_pos.1 p).ne'] using cauchy_of_sums (r := r) (B := 0) (fun x h =>
    have h : ‖x‖ ≤ r := pi_nnnorm_le_iff.2 h
    ⟨_, sums_tate (h.trans_lt l) F, by simp [n x h]⟩) d

theorem gauss_le_aeval {R : Type} [CommRing R] [Algebra R Cl] (p : MvPolynomial ι R) (x v : ι → Cl) : ∀ᶠ t in gaussPoint, ‖p.aeval x‖ ≤ ‖p.aeval (x + t • v)‖ := by
  obtain ⟨r, e, b, -⟩ := exists_gaussNorm 1 0 (p.aeval fun i => .C (x i) + .X * .C (v i))
  obtain ⟨_, b⟩ := b.exists
  have k (t : Cl) : (p.aeval fun i => .C (x i) + .X * .C (v i) : Polynomial Cl).eval t = p.aeval (x + t • v) :=
    (MvPolynomial.comp_aeval_apply _ ((Polynomial.aeval (R := Cl) t).restrictScalars R) p).trans (congrArg (MvPolynomial.aeval · p) (by ext; simp [mul_comm t]))
  refine e.mono fun t e => ?_
  have b : ‖PowerSeries.constantCoeff (ex 1 0 _)‖ ≤ r := (b 0).2
  simpa only [← e, constantCoeff_ex, k, zero_smul, add_zero, zero_add, one_mul] using b

theorem gauss_le_tate (F : MvPowerSeries ι 𝕜.int) {v : ι → Cl} (h : ‖x‖ < 1) (k : ‖v‖ < 1) : ∀ᶠ t in gaussPoint, ‖tate x F‖ ≤ ‖tate (x + t • v) F‖ := by
  by_cases z : tate x F = 0
  · simp [z]
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 z) (max_lt h k)
  obtain ⟨p, -, b⟩ := exists_truncation F n
  replace b (y) (o : ‖y‖ ≤ max ‖x‖ ‖v‖) := ((b y (o.trans_lt (max_lt h k))).trans (pow_le_pow_left₀ (norm_nonneg _) o n)).trans_lt l
  filter_upwards [gauss_le_aeval p x v, gauss_norm] with t g u
  rw [norm_eq_of_lt (b x le_sup_left)] at g
  exact not_lt.1 fun o => g.not_gt (by simpa using ultrametric_norm_add_lt₈ (b (x + t • v) (by simpa [norm_smul, u] using IsUltrametricDist.norm_add_le_max x (t • v))) o)

theorem Inner.mono {Y' Z' : Set P} : Inner Y Z → Y' ⊆ Y → Z ⊆ Z' → Inner Y' Z'
  | ⟨R, 𝕜, F, ρ, l, f, fn, a, b⟩, s, t => ⟨R, 𝕜, F, ρ, l, f, fn, fun z m => a z (s m), fun z m h => t (b z m h)⟩

theorem Inner.sep (h : Inner Y Z) {t : P → ι → Cl} (fn : ∀ i, IsFn 𝕜 (t · i)) {a b : ℝ} (p : 0 ≤ a) (l : a < b) : Inner {z ∈ Y | ‖t z‖ ≤ a} {z ∈ Z | ‖t z‖ ≤ b} := by
  obtain ⟨R, 𝕜₁, F, ρ, lt, fin, fnF, inY, inZ⟩ := h
  obtain ⟨x, (lo : a < ‖x‖), (hi : ‖x‖ < b)⟩ := exists_nnnorm_between (a := ⟨a, p⟩) (b := ⟨b, p.trans l.le⟩) l
  obtain ⟨𝕜₂, l₀, l₁, hx⟩ := ((eventually_ge_atTop 𝕜).and ((eventually_ge_atTop 𝕜₁).and (Coef.eventually_mem x⁻¹))).exists
  have px := p.trans_lt lo
  refine ⟨R, 𝕜₂, F ∪ range fun i z => t z i / x, _, max_lt lt ((div_lt_one px).2 lo), fin.union (finite_range _), ?_, fun z m => ⟨(inY z m.1).1, ?_⟩, fun z m k =>
    ⟨inZ z m fun f m => k f (.inl m), ((pi_norm_le_iff_of_nonneg px.le).2 fun i => by simpa [div_le_one px] using k _ (.inr ⟨i, rfl⟩)).trans hi.le⟩⟩ <;> rintro f (k | ⟨i, rfl⟩)
  exacts [(fnF f k).mono l₁, ((fn i).mono l₀).div (isFn_const hx), le_max_of_le_left ((inY z m.1).2 f k), le_max_of_le_right (by grw [norm_div, norm_le_pi_norm, m.2])]

theorem inner_disc (w : walls (P := P) = ∅) (z : P) {r s : ℝ≥0} (l : r < s) : Inner (disc z r) (disc z s) := by
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has z).exists
  obtain ⟨R, b⟩ := pow_unbounded_of_one_lt (max r (height z)) one_lt_ell
  refine (Inner.sep (Y := region P R) (Z := univ) (t := (coord · - coord z)) ⟨R, ⊥, ∅, 0, by simp⟩ (fun i => (isFn_coord i).sub (isFn_const (k i))) r.2 l).mono
    (fun y d => ⟨⟨fun i => ?_, by simp [w]⟩, pi_nnnorm_le_iff.2 d⟩) fun y m => pi_nnnorm_le_iff.1 m.2
  simpa using (nnnorm_add_le_of_le (le_max_of_le_left (d i)) (le_max_of_le_right (coord_le_height z i))).trans b.le

theorem Inner.exists_finite (h : Inner Y Z) {x : P → ι → Cl} {𝕜₀} (fn : ∀ i, IsFn 𝕜₀ (x · i)) (proper : ∀ z ∈ Z, ‖x z‖ ≤ 1 → z ∈ Y) :
    ∃ (𝕜 : Coef) (A : Subalgebra 𝕜.int (P → Cl)) (e : Finset (P → Cl)), 𝕜₀ ≤ 𝕜 ∧ IsModel {z ∈ Z | ‖x z‖ ≤ 1} A ∧ (∀ f ∈ e, f ∈ Integral 𝕜 {z ∈ Z | ‖x z‖ ≤ 1}) ∧
      ∀ f ∈ Integral 𝕜 {z ∈ Z | ‖x z‖ ≤ 1}, ∃ G : e → MvPowerSeries ι 𝕜.int, ∀ z ∈ Z, ‖x z‖ < 1 → f z = ∑ i, tate (x z) (G i) * i.1 z := by
  obtain ⟨𝕜, l, S, r, Z₀, fin, lt, sm, inY, inZ, M⟩ := h.exists_model 𝕜₀
  set W := {z ∈ Z | ‖x z‖ ≤ 1}
  replace sm : S ⊆ Sec 𝕜 W fun _ => r := sm.trans (Sec_mono (fun z m => proper z m.1 m.2) fun _ _ => le_rfl)
  let X (i : ι) (z : P) : Cl := x z i
  have int : Algebra.adjoin 𝕜.int (range X ∪ S) ≤ Integral 𝕜 W := Algebra.adjoin_le (union_subset
    (range_subset_iff.2 fun i => ⟨(fn i).mono l, fun z m => (norm_le_pi_norm (x z) i).trans m.2⟩) fun f m => Sec_mono .rfl (fun _ _ => lt.le) (sm m))
  replace M : IsModel W (Algebra.adjoin 𝕜.int (range X ∪ S)) := by
    convert M.extend (Algebra.adjoin_mono subset_union_right) (Subalgebra.fg_def.2 ⟨_, (finite_range X).union fin, rfl⟩) fun f m => (int m).1 using 1
    exact Set.ext fun z => ⟨fun m => ⟨inY (proper z m.1 m.2), fun f k => (int k).2 z m⟩, fun m =>
      ⟨inZ m.1, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => NNReal.coe_le_coe.2 (m.2 (X i) (Algebra.subset_adjoin (.inl ⟨i, rfl⟩)))⟩⟩
  obtain ⟨b, finb, ib, span⟩ := exists_span_integral M
  obtain ⟨D, lD⟩ := NNReal.exists_pow_lt_of_lt_one (nnnorm_pos.2 l_ne) lt
  have pw (n : ℕ) : (S ^ n : Set (P → Cl)) ⊆ Sec 𝕜 W fun _ => r ^ n := by
    induction n with
    | zero => rintro _ rfl; exact ⟨isFn_one, by simp⟩
    | succ n i => exact mul_subset_iff.2 fun _ a _ b => mul_mem_Sec (i a) (sm b)
  classical
  let e := (Finset.range D).biUnion (fin.toFinset ^ ·) * finb.toFinset
  have ie (f) (m : f ∈ e) : f ∈ Integral 𝕜 W := by
    obtain ⟨a, ma, c, k, rfl⟩ := Finset.mem_mul.1 m
    obtain ⟨n, -, m⟩ := Finset.mem_biUnion.1 ma
    exact mul_mem (Sec_mono .rfl (fun _ _ => pow_le_one' lt.le n) (pw n (by simpa [← Finset.mem_coe] using m))) (ib (by simpa using k))
  let N := (Submodule.span (Algebra.adjoin 𝕜.int (range X)) (e : Set (P → Cl))).restrictScalars 𝕜.int ⊔ Sec 𝕜 W fun _ => ‖(ℓ : Cl)‖₊
  have alg (a) (m : a ∈ Algebra.adjoin 𝕜.int (range X ∪ S)) (c) (k : c ∈ b) : a * c ∈ N := by
    refine (Algebra.adjoin_toSubmodule_le _ (t := N.comap (.mulRight _ c))).2 (fun a m => ?_) m
    obtain ⟨p, mp, a, ma, rfl⟩ := Submonoid.mem_sup.1 ((Submonoid.closure_union (range X) S).le m)
    obtain ⟨n, m⟩ : ∃ n : ℕ, a ∈ S ^ n := Submonoid.closure_induction_right (motive := fun a _ => ∃ n : ℕ, a ∈ S ^ n) ⟨0, rfl⟩
      (fun _ _ _ m ⟨n, k⟩ => ⟨n + 1, mul_mem_mul k m⟩) ma
    change p * a * c ∈ N
    obtain l | l := lt_or_ge n D
    · rw [mul_assoc]
      exact Submodule.mem_sup_left (Submodule.smul_mem (.span (Algebra.adjoin 𝕜.int (range X)) _) ⟨p, (Submonoid.closure_le (S := (Algebra.adjoin 𝕜.int _).toSubmonoid)).2
        Algebra.subset_adjoin mp⟩ (Submodule.subset_span (Finset.mul_mem_mul (Finset.mem_biUnion.2 ⟨n, by simpa, by simpa [← Finset.mem_coe]⟩) (by simpa))))
    · rw [mul_right_comm]
      exact Submodule.mem_sup_right (Integral.mul_mem_Sec (mul_mem ((Submonoid.closure_le (S := (Integral 𝕜 W).toSubmonoid)).2
        (fun _ m => int (Algebra.subset_adjoin (.inl m))) mp) (ib k)) (Sec_mono .rfl (fun _ _ => (pow_le_pow_right_of_le_one' lt.le l).trans lD.le) (pw n m)))
  have step (f : Integral 𝕜 W) : ∃ (p : e → MvPolynomial ι 𝕜.int) (g : Integral 𝕜 W), ∀ z, f.1 z = ∑ i, (p i).aeval (x z) * i.1 z + ℓ * g.1 z := by
    obtain ⟨g, mg, h, mh, eq⟩ := span 1 f f.2
    obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.1 mg
    obtain ⟨g, mg, h, mh, eq⟩ := Submodule.mem_sup.1 (show f.1 ∈ N from eq ▸ add_mem (sum_mem fun i _ => alg _ (c i).2 _ (y i).2)
      (Submodule.mem_sup_right ⟨((isFn_natCast ℓ).pow 1).mul mh.1, fun z m => by grw [Pi.mul_apply, nnnorm_mul, mh.2 z m]; simp⟩))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_finset'.1 ((Submodule.restrictScalars_mem ..).1 mg)
    choose p ep using fun i => (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval 𝕜.int X).le (c i).2)
    refine ⟨p, ⟨fun z => (ℓ : Cl)⁻¹ * h z, (isFn_const (inv_mem (natCast_mem ..))).mul mh.1, fun z m => by
      rw [nnnorm_mul, nnnorm_inv]; exact inv_mul_le_one_of_le₀ (mh.2 z m) zero_le⟩, fun z => ?_⟩
    simp only [← eq, Pi.add_apply, Finset.sum_apply, mul_inv_cancel_left₀ l_ne]; congr! 2 with i
    exact congrArg (· * i.1 z) ((congrFun (ep i) z).symm.trans (MvPolynomial.comp_aeval_apply X (Pi.evalAlgHom _ _ z) (p i)))
  choose p next eq using step
  choose H eH using fun i d => exists_fix next fun f => (p f i).coeff d
  let G (f i) : MvPowerSeries ι 𝕜.int := fun d => H i d f
  have eG (f i) : G f i = p f i + ℓ • G (next f) i := MvPowerSeries.ext fun d => by rw [map_add, map_nsmul, nsmul_eq_mul]; exact eH i d f
  refine ⟨𝕜, _, e, l, M, ie, fun f m => ⟨G ⟨f, m⟩, fun z mz k => ?_⟩⟩
  have (n : ℕ) (f : Integral 𝕜 W) : ‖f.1 z - ∑ i, tateHom 𝕜 k (G f i) * i.1 z‖ ≤ ‖(ℓ : Cl)‖ ^ n := by
    induction n generalizing f with
    | zero => exact ultrametric_norm_sub_le₇ (f.2.2 z ⟨mz, k.le⟩) (ultrametric_norm_sum_le₈ fun i _ => (norm_mul_le_of_le (norm_tate_le_one k _) ((ie i i.2).2 z ⟨mz, k.le⟩)).trans (by simp))
    | succ n ih =>
      grw [pow_succ', ← ih (next f), ← norm_mul, eq f z]; refine le_of_eq (congrArg _ ?_)
      simp only [eG f, map_add, map_nsmul, tateHom_coe]; simp only [nsmul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  exact eq_of_norm_sub_le_zero (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_l_lt) (this · ⟨f, m⟩))

end SteinbergForms.Length
