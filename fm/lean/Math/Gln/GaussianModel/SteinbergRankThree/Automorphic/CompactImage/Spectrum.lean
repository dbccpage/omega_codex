import Mathlib

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset Polynomial Module ComplexConjugate
open Complex (I exp)
open scoped ComplexInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {A : V →L[ℂ] V} {x : ℂ} {u v : V} {W : Submodule ℂ V}

attribute [scoped simp] inner_smul_right_eq_smul inner_smul_left

def space (A : V →L[ℂ] V) (x : ℂ) : Submodule ℂ V := End.eigenspace A.1 x

@[simp] theorem mem_space : v ∈ space A x ↔ A v = x • v := End.mem_eigenspace_iff

theorem aeval_apply (h : A v = x • v) (p : ℂ[X]) : aeval A p v = p.eval x • v := by
  have (n : ℕ) : (A ^ n) v = x ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, pow_succ']
  induction p using Polynomial.induction_on' with
  | add p q a b => simp [a, b, add_smul]
  | monomial n c => rw [aeval_monomial, mul_apply_eq_comp, this, eval_monomial, mul_smul]; rfl

variable [FiniteDimensional ℂ V]

def eig (A : V →L[ℂ] V) : Finset ℂ := (End.finite_hasEigenvalue A.1).toFinset

theorem mem_eig : x ∈ eig A ↔ ∃ v, A v = x • v ∧ v ≠ 0 := by simp [eig, End.hasEigenvalue_iff, Submodule.ne_bot_iff]

theorem mem_spectrum : x ∈ spectrum ℂ A ↔ x ∈ eig A := by simp [eig, End.hasEigenvalue_iff_mem_spectrum, ContinuousLinearMap.spectrum_eq]

section Normal
variable (n : IsStarNormal A)
include n

theorem aeval_eig : aeval A (∏ x ∈ eig A, (X - C x)) = 0 := by
  rw [← cfc_polynomial _ A, ← cfc_zero ℂ A]
  exact cfc_congr fun x m => by simpa [eval_prod, prod_eq_zero_iff, sub_eq_zero] using mem_spectrum.1 m

theorem sup_space : ⨆ x, space A x = ⊤ := (End.isSemisimple_of_squarefree_aeval_eq_zero (p := ∏ x ∈ eig A, (X - C x))
  (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ e => e).squarefree
    ((aeval_algHom_apply (End.toContinuousLinearMap V).symm A _).trans (by rw [aeval_eig n, map_zero]))).iSup_eigenspace_eq_top

theorem le_space (s : ∀ v ∈ W, A v ∈ W) (h : ∀ y, ∀ v ∈ W, A v = y • v → v ≠ 0 → y = x) : W ≤ space A x :=
  (Submodule.eq_iSup_inf_genEigenspace (f := A.1) 1 s (sup_space n)).le.trans <| iSup_le fun y v m => by
    by_cases z : v = 0
    · simp [z]
    exact h y v m.1 (mem_space.1 m.2) z ▸ m.2

theorem finrank_le_card (h : ∀ x, finrank ℂ (space A x) ≤ 1) : finrank ℂ V ≤ #(eig A) := by
  choose v e using fun x => ((Submodule.finrank_le_one_iff_isPrincipal _).1 (h x)).principal
  refine (finrank_le_of_span_eq_top (v := fun x : eig A => v x) (top_unique ((sup_space n).ge.trans (iSup_le fun x u m => ?_)))).trans (by simp)
  by_cases z : u = 0
  · simp [z]
  exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self (⟨x, mem_eig.2 ⟨u, mem_space.1 m, z⟩⟩ : eig A))) ((e x).le m)

theorem inner_of_eigen (h : A u = x • u) (v) : ⟪u, A v⟫ = x * ⟪u, v⟫ := by
  have : IsStarNormal (A - x • 1) := Commute.isStarNormal_sub (by simpa using (Commute.one_right A).smul_right (conj x))
  have := (ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff this u).2 (by simp [h])
  have e := ((A - x • 1).adjoint_inner_left v u).symm
  rw [this] at e; simpa [inner_sub_right, sub_eq_zero] using e

end Normal

variable {F : ℝ → V →L[ℂ] V}

theorem hasDerivAt_entry (d : HasDerivAt F A 0) (u v) : HasDerivAt (fun s => ⟪u, F s v⟫) ⟪u, A v⟫ 0 :=
  (((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ V v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 d

theorem hasDerivAt_aeval (d : HasDerivAt F A 0) (n : IsStarNormal (F 0)) (a : F 0 u = x • u) (b : F 0 v = x • v) (p : ℂ[X]) :
    HasDerivAt (fun s => ⟪u, aeval (F s) p v⟫) (p.derivative.eval x * ⟪u, A v⟫) 0 := by
  suffices ∃ B, HasDerivAt (fun s => aeval (F s) p) B 0 ∧ ⟪u, B v⟫ = p.derivative.eval x * ⟪u, A v⟫ from
    this.elim fun B h => h.2 ▸ hasDerivAt_entry h.1 u v
  induction p using Polynomial.induction_on with
  | C c => exact ⟨0, by simpa using hasDerivAt_const _ _, by simp⟩
  | add p q h k =>
    obtain ⟨B, h, e⟩ := h; obtain ⟨C, k, f⟩ := k
    exact ⟨B + C, by simpa using h.fun_add k, by simp [e, f, add_mul]⟩
  | monomial j c h =>
    rw [pow_succ, ← mul_assoc]; generalize C c * X ^ j = p at h
    obtain ⟨B, h, e⟩ := h
    exact ⟨_, by simpa using h.fun_mul d, by simp [b, e, inner_of_eigen (cfc_polynomial p (F 0) ▸ cfc_predicate _ _) (aeval_apply a p)]; ring⟩

theorem eventually_injective {E E' ι : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {l : Filter ι} (f : ι → E →ₗ[ℂ] E') (g : E →ₗ[ℂ] E') (t : ∀ p, Tendsto (f · p) l (𝓝 (g p))) (h : ∀ p, g p = 0 → p = 0) :
    ∀ᶠ i in l, ∀ p, f i p = 0 → p = 0 :=
  ((tendsto_pi_nhds.2 fun j => t (finBasis ℂ E j)).eventually ((finBasis ℂ E).linearIndependent.map' g (LinearMap.ker_eq_bot'.2 h)).eventually).mono
    fun i k => (injective_iff_map_eq_zero _).1 ((f i).injective_of_linearIndependent (finBasis ℂ E).span_eq k)

theorem compress (d : HasDerivAt F A 0) (n : ∀ s, IsStarNormal (F s)) (le : ∃ᶠ s in 𝓝[≠] 0, #(eig (F s)) ≤ #(eig (F 0))) (x : ℂ) :
    ∃ c, ∀ u v, F 0 u = x • u → F 0 v = x • v → ⟪u, A v⟫ = c * ⟪u, v⟫ := by
  by_cases m : x ∈ eig (F 0); swap
  · exact ⟨0, fun u v a _ => by simp [show u = 0 from not_not.1 fun z => m (mem_eig.2 ⟨u, a, z⟩)]⟩
  obtain ⟨w, e, z⟩ := mem_eig.1 m
  refine ⟨⟪w, A w⟫ / ⟪w, w⟫, fun u v a b => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (inner_self_ne_zero.2 z), ← sub_eq_zero]
  by_contra ne
  let P := degreeLT ℂ (#(eig (F 0)) + 1)
  let ℓ : (V →L[ℂ] V) →ₗ[ℂ] ℂ := ⟨⟨fun B => ⟪u, B v⟫ * ⟪w, w⟫ - ⟪w, B w⟫ * ⟪u, v⟫, fun _ _ => by simp; ring⟩, fun _ _ => by simp; ring⟩
  let ev (s) := (aeval (R := ℂ) (F s)).toLinearMap ∘ₗ P.subtype
  refine le ((eventually_injective (fun s => (ev s).prod (s⁻¹ • ℓ ∘ₗ ev s)) ((ev 0).prod (ℓ A • leval x ∘ₗ derivative ∘ₗ P.subtype))
    (fun p => .prodMk_nhds ?_ ?_) ?_).mono fun s h l => ?_)
  · exact (p.1.continuous_aeval.tendsto _).comp (d.continuousAt.mono_left nhdsWithin_le_nhds)
  · convert (((hasDerivAt_aeval d (n 0) a b p).mul_const ⟪w, w⟫).sub ((hasDerivAt_aeval d (n 0) e e p).mul_const ⟪u, v⟫)).tendsto_slope_zero using 2
    · simp [ℓ, ev, aeval_apply b, aeval_apply e, mul_right_comm _ ⟪u, v⟫]
    · simp [ℓ]; ring
  · rintro ⟨p, i⟩ k
    have root y (m : y ∈ eig (F 0)) : p.eval y = 0 := (mem_eig.1 m).elim fun v h => by
      simpa [show aeval (F 0) p = 0 from congr(($k).1), h.2] using (aeval_apply h.1 p).symm
    have double : p.derivative.eval x = 0 := (mul_eq_zero.1 congr(($k).2)).resolve_left ne
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 (root x m)
    suffices q = 0 by simp [this]
    refine by_contra fun z => z (q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (eig (F 0)) (fun y m => ?_) ?_)
    · have := root y m; simp [sub_eq_zero] at this double; exact this.elim (· ▸ double) id
    have := (natDegree_lt_iff_degree_lt (mul_ne_zero (X_sub_C_ne_zero x) z)).2 (mem_degreeLT.1 i)
    rw [natDegree_mul (X_sub_C_ne_zero x) z, natDegree_X_sub_C] at this; omega
  refine (monic_prod_X_sub_C id (eig (F s))).ne_zero congr(($(h ⟨∏ x ∈ eig (F s), (X - C x), mem_degreeLT.2 ?_⟩ ?_)).1)
  · exact degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by simpa))
  simp [ev, aeval_eig (n s)]

def flow (A : V →L[ℂ] V) (t : ℝ) : V →L[ℂ] V := NormedSpace.exp (t • I • A)

@[simp] theorem flow_zero : flow A 0 = 1 := by simp [flow]

theorem hasDerivAt_flow (A : V →L[ℂ] V) : HasDerivAt (flow A) (I • A) 0 := by simpa using! hasDerivAt_exp_smul_const (I • A) (0 : ℝ)

theorem flow_pow (t : ℝ) (n : ℕ) : flow A t ^ n = flow A (n * t) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ (V →L[ℂ] V)
  rw [flow, ← NormedSpace.exp_nsmul, ← smul_assoc, nsmul_eq_mul, flow]

theorem star_flow (h : IsSelfAdjoint A) (t : ℝ) : star (flow A t) = flow A (-t) := by simp [flow, NormedSpace.star_exp, h.star_eq]

theorem flow_mem (h : IsSelfAdjoint A) (t : ℝ) : flow A t ∈ unitary _ := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ (V →L[ℂ] V)
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (by simp [skewAdjoint.mem_iff, h.star_eq])

theorem flow_apply (h : A v = x • v) (t : ℝ) : flow A t v = exp (t * (I * x)) • v := by
  have e : (t • I • A) v = (t * (I * x)) • v := by simp [h, mul_smul]
  rw [flow, Complex.exp_eq_exp_ℂ]; generalize t • I • A = B, t * (I * x) = y at e
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL (ContinuousLinearMap.apply ℂ V v)).unique
    (((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) y).smul_const v).congr_fun fun n => ?_)
  have := aeval_apply e (X ^ n)
  rw [aeval_X_pow, eval_pow, eval_X] at this
  rw [smul_assoc, ← this]; rfl

theorem hasDerivAt_exp_mul_I_zero (x : ℂ) : HasDerivAt (fun t : ℝ => exp (t * (I * x))) (I * x) 0 := by
  simpa using ((hasDerivAt_mul_const (x := ((0 : ℝ) : ℂ)) (I * x)).cexp).comp_ofReal

theorem inner_eq_zero_of_im (h : A.IsPositive) (o : ∀ w, A w = 0 → ⟪w, v⟫ = 0) {c} (e : ∀ t, ⟪u, flow A t v⟫.im = c) : ⟪u, v⟫ = 0 := by
  obtain ⟨b, r, p, k⟩ : ∃ (b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) (r : _ → ℝ), (∀ i, 0 ≤ r i) ∧ ∀ i, A (b i) = (r i : ℂ) • b i :=
    ⟨_, _, h.toLinearMap.nonneg_eigenvalues rfl, h.isSymmetric.apply_eigenvectorBasis rfl⟩
  let a i := ⟪b i, v⟫ * ⟪u, b i⟫
  have sum t : ⟪u, flow A t v⟫ = ∑ i, a i * exp (t * (I * r i)) := by
    conv_lhs => rw [← b.sum_repr' v]
    simp only [map_sum, map_smul, flow_apply (k _), inner_sum, inner_smul_right]; exact sum_congr rfl fun _ _ => by ring
  have free : LinearIndependent ℂ fun r t : ℝ => exp (t * (I * r)) := (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp
    (fun r : ℝ => ⟨⟨fun t => exp (t.toAdd * (I * r)), by simp⟩, by simp [add_mul, Complex.exp_add]⟩) fun r s e => by
      simpa using (hasDerivAt_exp_mul_I_zero r).unique ((hasDerivAt_exp_mul_I_zero s).congr_of_eventuallyEq (.of_forall fun t => DFunLike.congr_fun e (.ofAdd t)))
  have := @free (∑ i, (.single (r i) (a i) - .single (-r i) (conj (a i)))) (.single 0 (2 * c * I)) <| funext fun t => by
    have := Complex.sub_conj ⟪u, flow A t v⟫
    rw [e, sum] at this; simpa [← Complex.exp_conj, -Finsupp.single_mul] using this
  have := congr(Finsupp.linearCombination ℂ (fun r : ℝ => if 0 < r then (1 : ℂ) else 0) $this)
  rw [map_sum] at this
  refine .trans ?_ (this.trans (by simp [-Finsupp.single_mul]))
  refine .trans (by simp) ((sum 0).trans (sum_congr rfl fun i _ => ?_))
  rcases (p i).eq_or_lt' with z | z
  · simp [a, o (b i) (by simp [k, z])]
  simp [z, z.not_gt]

theorem exists_fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (k : IsCompact S) (c : Convex ℝ S) (T : E →L[ℝ] E)
    (m : Set.MapsTo T S S) {x} (i : x ∈ S) : ∃ y ∈ S, T y = y := by
  obtain ⟨y, j, φ, mono, t⟩ := k.tendsto_subseq' (x := (birkhoffAverage ℝ T id · x)) <| Eventually.frequently <| (eventually_ne_atTop 0).mono fun n z => by
    rw [birkhoffAverage, birkhoffSum, Finset.smul_sum]
    exact c.sum_mem (by simp) (by simp [z]) fun n _ => m.iterate n i
  refine ⟨y, j, sub_eq_zero.1 (tendsto_nhds_unique (((T.continuous.tendsto y).comp t).sub t)
    (((tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ (f := T) (g := id) (x := x)
      (k.isBounded.subset (Set.range_subset_iff.2 fun n => m.iterate n i))).comp mono.tendsto_atTop).congr fun n => ?_))⟩
  simp only [Function.comp, birkhoffAverage, birkhoffSum, map_smul, map_sum, id, Function.Commute.iterate_self T _ x]

end SteinbergRankThree.Analysis.Image
