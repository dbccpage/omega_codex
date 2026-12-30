import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.SlowlyVaryingPolynomials
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.UpperBounds.StarSpanningSets

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open SteinbergRankThree.Half SteinbergRankThree.Lam Function Finset SteinbergForms.Lam.Casimir SteinbergForms.Lam.Lists
open SteinbergRankThree (Jet monomialAt jetOf polyAt jetOf_polyAt)
open scoped NNReal
variable [SteinbergRankThree.Datum] {𝔪 : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 : Coef}

def lowPolys (x : Hs 𝔪) (n : ℕ) : Submodule Cl ((Hs 𝔪) → Cl) := .span Cl (.range fun d : Jet (Hs 𝔪) (n + 1) => monomialAt x d.1)

theorem monomial_mem (x : Hs 𝔪) {d : Var (Hs 𝔪) →₀ ℕ} {n} (l : d.degree ≤ n) : monomialAt x d ∈ lowPolys x n :=
  Submodule.subset_span ⟨⟨d, Nat.lt_succ_of_le l⟩, rfl⟩

instance (x : Hs 𝔪) : SetLike.GradedMonoid (lowPolys x) where
  one_mem := by convert monomial_mem x (d := 0) (n := 0) (by simp); ext; simp [monomialAt]
  mul_mem m n f g a b := by
    refine Submodule.span_le.2 ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul a b))
    rintro _ ⟨_, ⟨⟨d, k⟩, rfl⟩, _, ⟨⟨e, l⟩, rfl⟩, rfl⟩
    refine Set.mem_of_eq_of_mem (funext fun y => ?_) (monomial_mem x (d := d + e) (by rw [map_add]; omega))
    simp only [monomialAt, Pi.mul_apply, Finsupp.add_apply, pow_add, prod_mul_distrib]

theorem form_mem (x : Hs 𝔪) (a) : (Hs.form · a) ∈ lowPolys x 1 := by
  have m (j : Fin 𝔪) := (lowPolys x 1).smul_mem (algebraMap _ Cl (a j.castSucc)) (monomial_mem x (d := .single j 1) (by simp))
  convert add_mem (sum_mem (t := univ) fun j _ => m j) ((lowPolys x 1).smul_mem (x.form a) (monomial_mem x (d := 0) (by simp))) using 1
  ext y; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  simp [monomialAt, Hs.form_apply, Fin.sum_univ_castSucc, Hs.coord_eq, Algebra.smul_def, Finsupp.single_apply, mul_sub]; ring

theorem taylorPoly_factor {f : (Hs 𝔪) → Cl} (h : IsFn 𝕜 f) (n : ℕ) (m : GL (Fin (𝔪 + 1)) ℚ_[ℓ]) (x : Hs 𝔪) :
    taylorPoly (n + 1) x (Hs.factor m ^ n * f ∘ (m • ·)) = Hs.factor m ^ n * taylorPoly (n + 1) (m • x) f ∘ (m • ·) := by
  obtain ⟨𝕜, k, l⟩ := ((Coef.eventually_has (m • x)).and (Filter.eventually_ge_atTop 𝕜)).exists
  replace h := h.mono l
  have s : IsFn 𝕜 fun z : (Hs 𝔪) => m • z := by is_fn
  have e {f} (h : IsFn 𝕜 f) := taylorPoly_mul (f := Hs.factor m ^ n) (f' := f ∘ (m • ·)) ((Hs.isFn_factor m).pow n) (h.comp s) (n + 1) x
  rw [← e h, ← taylorPoly_comp h s, e ((isLinear_taylorPoly k _).isFn h)]
  have p (d : Jet (Hs 𝔪) (n + 1)) : Hs.factor m ^ n * monomialAt (m • x) d.1 ∘ (m • ·) ∈ lowPolys x n := by
    obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ d.2)
    generalize d.1 = d at e
    have := SetLike.mul_mem_graded (SetLike.prod_pow_mem_graded (lowPolys x) (F := univ) _ _ d fun j _ =>
      sub_mem (form_mem x (m j.castSucc)) ((lowPolys x 1).smul_mem (coord (m • x) j) (form_mem x (m (.last _))))) (SetLike.pow_mem_graded r (form_mem x (m (.last _))))
    rw [e, Finsupp.degree_eq_sum]; simp only [smul_eq_mul, mul_one] at this
    convert this using 1; ext y
    simp only [Pi.mul_apply, Pi.pow_apply, comp_apply, Finset.prod_apply, monomialAt]
    rw [pow_add, mul_right_comm, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    congr! 2 with j
    rw [← mul_pow, mul_sub, Hs.coord_eq (m • y), Hs.vec_smul, mul_inv_cancel_left₀ (by simp), mul_comm]; rfl
  obtain ⟨v, e⟩ : ∃ v : Jet (Hs 𝔪) (n + 1) → Cl, polyAt x v = Hs.factor m ^ n * taylorPoly (n + 1) (m • x) f ∘ (m • ·) :=
    ((Submodule.mem_span_range_iff_exists_fun _).1 (sum_mem (t := univ) fun d _ => (lowPolys x n).smul_mem (jetOf _ (m • x) f d) (p d))).imp
      fun v e => funext fun y => by simpa [polyAt, taylorPoly, mul_sum, mul_left_comm] using congrFun e y
  rw [← e]; ext y; simp only [taylorPoly, jetOf_polyAt]; rfl

def Contracts {P : Type} [Leaf P] (D : Finset (Var P →₀ ℕ)) (x : P) (Y : Set P) : Prop :=
  ∀ ⦃𝕜 B⦄, ∀ f ∈ Sec 𝕜 Y fun _ => B, ∀ y ∈ Y, ‖expand D x f y‖₊ ≤ B

theorem contracts_fibre {x : Hs 𝔪} (v : IsVertex x) (n) : Contracts (lowJets _ (n + 1)) x {y | spread x y = 1} := fun 𝕜 B f F y (s : _ = _) => by
  obtain ⟨k, x, r, rfl⟩ : ∃ k : GL (Fin (𝔪 + 1)) ℚ_[ℓ], ∃ z ∈ region (Hs 𝔪) 0, k • z = x := v.elim fun k r => ⟨k⁻¹, _, r, by simp⟩
  obtain ⟨y, rfl⟩ := MulAction.surjective k y
  have e {z : Hs 𝔪} : spread (k • x) (k • z) = 1 ↔ z ∈ region _ 0 := by rw [spread_smul, spread_comm, spread_eq_one_of_mem r]
  have := expand_le (D := lowJets _ (n + 1)) (f := Hs.factor k ^ n * f ∘ (k • ·)) (B := ‖y.factor k‖₊ ^ n * B)
    ⟨((Hs.isFn_factor k).pow n).mul (F.1.comp (by is_fn)), fun z a => (nnnorm_mul ..).trans_le
      (mul_le_mul' (by simp [Hs.factor, mem_region_zero.1 a, mem_region_zero.1 (e.1 s)]) (F.2 _ (e.2 a)))⟩ r (e.1 s)
  rw [expand_low] at this ⊢
  rw [taylorPoly_factor F.1] at this
  exact le_of_mul_le_mul_left (by simpa using this) (pow_pos (y.factor_pos k) n)

theorem Contracts.pi {P : Type} [Leaf P] {D : ι → _} {x : ι → P} {Y : ι → _} (h : ∀ b, Contracts (D b) (x b) (Y b)) :
    Contracts (piJets D) x {y | ∀ b, y b ∈ Y b} := fun 𝕜 B f F => by
  obtain ⟨𝕜, p, l⟩ := ((Coef.eventually_has x).and (Filter.eventually_ge_atTop 𝕜)).exists
  have a (b 𝕜') (l : 𝕜' ≥ 𝕜) : IsLinear 𝕜' (expand (D b) (x b)) := isLinear_expand (isFn_point fun v => l (p ⟨b, v⟩)) _
  have o : IsLinear 𝕜 (onFactors (P := fun _ => P) fun b => expand (D b) (x b)) := by
    unfold onFactors; induction (univ : Finset ι).toList with
    | nil => exact .id
    | cons b _ k => exact (isLinear_onFactor (P := fun _ => P) (a b) le_rfl).comp k
  rw [show expand (piJets D) x f = _ from (isLinear_expand (isFn_point p) (piJets D)).ext_outer o (fun f k => by
    rw [onFactors_outer a k]; exact funext (expand_outer k D x)) (F.1.mono l)]
  exact (onFactors_induction _ (fun _ g => g ∈ Sec 𝕜 {y : ι → P | ∀ b, y b ∈ Y b} fun _ => B) ⟨F.1.mono l, F.2⟩ fun _ b _ g G =>
    ⟨(isLinear_onFactor (P := fun _ => P) (a b) le_rfl).isFn G.1, fun y k => (G.1.eventually_slice y b).exists.elim fun _ s =>
      h b _ ⟨s, fun z u => G.2 _ ((forall_update_iff y fun b y => y ∈ Y b).2 ⟨u, fun b _ => k b⟩)⟩ _ (k b)⟩).2

def boxJets (𝔪 : ℕ) (d : Fin 2 → ι → ℕ) : Finset (Var (ι → Pair 𝔪) →₀ ℕ) := piJets fun b => piJets fun e => lowJets _ (d e b + 1)

theorem expand_le_of_pull {d : Fin 2 → ι → ℕ} {o n f} (r : IsRooted o (boxJets 𝔪 d)) (h : IsFn 𝕜 f) {x : Pair 𝔪} {k : Mats 𝔪} (v : k • x ∈ region _ 0)
    (l : ∀ z ∈ region _ 0, ‖star (boxJets 𝔪 d) o (pull n (fun _ => k⁻¹) f) z‖₊ ≤ 1) {y : ι → Pair 𝔪} (s : ∀ b e, spread (x e) (y b e) = 1) :
    ‖expand (boxJets 𝔪 d) (fun _ => x) f y‖₊ ≤ wt n fun _ => x := by
  have a := isFn_pull h n fun _ => k⁻¹
  have b := isFn_star a (boxJets 𝔪 d) o
  have c := isFn_pull b n fun _ => k
  have F : Flat _ 1 (pull n (fun _ => k) _) := Flat.subst r.lower (by simpa [Pi.sub_def] using (flat_sub_star r a).mono le_rfl k) (a.sub b) (isFn_fac n fun _ => k)
  erw [pull_sub, pull_pull, inv_mul_cancel (fun _ : ι => k), pull_one] at F
  rw [expand_eq_iff.2 fun d m => sub_eq_zero.1 (by simpa [h.taylor_sub c] using F x d m)]
  refine Contracts.pi (fun b => .pi fun e => contracts_fibre ⟨k e, mem_region_pi.1 v e⟩ (d e b)) _ ⟨c, fun y (s : ∀ b e, spread (x e) (y b e) = 1) => ?_⟩ y s
  have u : (fun _ : ι => k) • y ∈ region _ 0 := mem_region_pi.2 fun b => mem_region_pi.2 fun e =>
    (mem_region_congr ((spread_smul (k e) ..).trans (s b e))).1 (mem_region_pi.1 v e)
  grw [pull, nnnorm_mul, l _ u, ← wt_eq_one (n := n) u, nnnorm_fac]
  simp only [wt, ← fun b e => canon_congr (s b e), le_rfl]

variable (𝕜) in
theorem exists_monomialAt_eq_sum_exponent {n} {d : Var (Hs 𝔪) →₀ ℕ} (l : d.degree ≤ n) :
    ∃ c : MonomialExponent₂ 𝔪 n → Fn 𝕜 (Hs 𝔪), ∀ x y, monomialAt x d y = ∑ e, (c e).1 x * ∏ a, y.vec a ^ e.1 a := by
  let M (n) := Submodule.span (Fn 𝕜 (Hs 𝔪)) (.range fun (e : MonomialExponent₂ 𝔪 n) (_ y : Hs 𝔪) => ∏ a, y.vec a ^ e.1 a)
  have : SetLike.GradedMonoid M := {
    one_mem := Submodule.subset_span ⟨⟨0, by simp⟩, by simp [Pi.one_def]⟩
    mul_mem m n f g a b := by
      refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul a b))
      rintro _ ⟨_, ⟨d, rfl⟩, _, ⟨e, rfl⟩, rfl⟩
      exact ⟨⟨d.1 + e.1, by simp [sum_add_distrib, d.2, e.2]⟩, by ext; simp [pow_add, prod_mul_distrib]⟩ }
  have v (a) : (fun _ y => y.vec a) ∈ M 1 := Submodule.subset_span ⟨⟨Pi.single a 1, by simp⟩, by simp [Pi.single_apply]⟩
  have c := SetLike.mul_mem_graded (SetLike.prod_mem_graded M (F := univ) _ _ fun (a : Var (Hs 𝔪)) _ => SetLike.pow_mem_graded (d a)
    (sub_mem (v a.castSucc) ((M 1).smul_mem ⟨_, mem_Fn.2 (Hs.isFn_vec a.castSucc)⟩ (v (.last _))))) (SetLike.pow_mem_graded (n - d.degree) (v (.last _)))
  simp only [smul_eq_mul, mul_one, ← Finsupp.degree_eq_sum, Nat.add_sub_cancel' l] at c
  refine ((Submodule.mem_span_range_iff_exists_fun _).1 c).imp fun c e x y => ?_
  simpa [monomialAt, Hs.coord_eq, Subalgebra.smul_def] using (congrFun₂ e x y).symm

theorem exists_mono {f : (ι → Pair 𝔪) → Cl} (h : IsFn 𝕜 f) (d : Fin 2 → ι → ℕ) : ∃ P : Mono 𝔪 (d 0) → Mono 𝔪 (d 1) → Pair 𝔪 → Cl, (∀ a b, IsFn 𝕜 (P a b)) ∧
    ∀ x y, expand (boxJets 𝔪 d) (fun _ => x) f y = ∑ a, (∑ b, P a b x * mono b (y · 1)) * mono a (y · 0) := by
  choose c k using fun (u : boxJets 𝔪 d) e b => exists_monomialAt_eq_sum_exponent 𝕜 (Nat.le_of_lt_succ (mem_lowJets.1 (mem_piJets.1 (mem_piJets.1 u.2 b) e)))
  let C (u e) (a : Mono 𝔪 (d e)) (x : Pair 𝔪) := ∏ b, (c u e b (a b)).1 (x e)
  have F (u e a) : IsFn 𝕜 (C u e a) := .prod fun b _ => (mem_Fn.1 (c u e b (a b)).2).comp (isFn_apply e)
  refine ⟨fun a b x => ∑ u : boxJets 𝔪 d, (taylor (fun _ => x) f).coeff u.1 * (C u 0 a x * C u 1 b x), fun a b =>
    .sum fun u _ => ((h.coeff_taylor _).comp (isFn_pi fun _ => isFn_id)).mul ((F u 0 a).mul (F u 1 b)), fun x y => ?_⟩
  have E (u : boxJets 𝔪 d) : monomialAt (fun _ => x) u.1 y = ∏ e, ∑ a, C u e a x * mono a (y · e) := by
    trans ∏ e, ∏ b, monomialAt (x e) ((u.1.split b).split e) (y b e)
    · rw [prod_comm]; simp [monomialAt, Fintype.prod_sigma, Finsupp.split_apply]
    · exact prod_congr rfl fun e _ => by simp only [k, Fintype.prod_sum, prod_mul_distrib, C, mono]
  rw [expand, ← sum_coe_sort]
  simp only [E, Fin.prod_univ_two, sum_mul_sum]
  simp only [mul_sum, sum_mul]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))

end SteinbergForms.Lam.Wronskian
