import Mathlib
import Gln.GaussianModel.Cohomology.Weil.Statement

noncomputable section

namespace GaussianVarieties.Count
open MvPolynomial GaussianCohomology.Weil Matrix Ideal Filter

variable {ι k K : Type} [Field k] [Field K] [Algebra k K] {S S' : Set (MvPolynomial ι k)} {c : ℕ}

def grad (x : ι → K) : MvPolynomial ι k →+ ι → K := .mk' (fun f j => aeval x (pderiv j f)) fun _ _ => by ext; simp

theorem grad_mul (x : ι → K) (u f : MvPolynomial ι k) : grad x (u * f) = aeval x u • grad x f + aeval x f • grad x u := by ext; simp [grad]

def near (x : ι → K) (I : Ideal (MvPolynomial ι k)) : Ideal (MvPolynomial ι k) where
  carrier := {g | ∃ u : MvPolynomial ι k, aeval x u ≠ 0 ∧ u * g ∈ I}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨u, a, m⟩ ⟨v, b, n⟩ => ⟨u * v, by simp [a, b], by convert add_mem (I.mul_mem_left v m) (I.mul_mem_left u n) using 1; ring⟩
  smul_mem' := fun v g ⟨u, a, m⟩ => ⟨u, a, by simpa only [smul_eq_mul, mul_left_comm] using I.mul_mem_left v m⟩

theorem near_trans {x : ι → K} {I g} (h : S ⊆ near x I) : g ∈ near x (span S) → g ∈ near x I := fun ⟨u, a, m⟩ =>
  have ⟨v, b, n⟩ := span_le.2 h m; ⟨v * u, by simp [a, b], by rwa [mul_assoc]⟩

theorem aeval_near {x : ι → K} {g} (h : ∀ f ∈ S, aeval x f = 0) : g ∈ near x (span S) → aeval x g = 0 := fun ⟨u, a, m⟩ => by
  simpa [a] using (span_le (I := RingHom.ker (aeval x))).2 h m

theorem smooth_of_near [Finite ι] (h : SmoothEquations S c) (hom : ∀ f ∈ S', ∃ n, f.IsHomogeneous n)
    (e : ∀ x : ι → AlgebraicClosure k, x ≠ 0 → S ⊆ near x (span S') ∧ S' ⊆ near x (span S)) : SmoothEquations S' c := ⟨hom, fun x n z => by
  obtain ⟨l, r⟩ := e x n
  have z' (f m) : aeval x f = 0 := aeval_near z (l m)
  obtain ⟨f, m, ind, gen⟩ := h.jacobian x n z'
  have sp (g) (m : g ∈ span S') : grad x g ∈ Submodule.span (AlgebraicClosure k) (grad x '' S') := by
    induction m using Submodule.span_induction with
    | mem g m => exact Submodule.subset_span ⟨g, m, rfl⟩
    | smul u g m h => simpa [grad_mul, aeval_near (g := g) z ⟨1, by simpa⟩] using Submodule.smul_mem _ (aeval x u) h
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  obtain ⟨t, sub, eq, li⟩ := exists_linearIndependent (AlgebraicClosure k) (grad x '' S')
  have := li.setFinite.fintype
  obtain ⟨E⟩ : Nonempty (Fin c ↪ t) := Function.Embedding.nonempty_of_card_le <|
    linearIndependent_le_span_aux' (fun i => grad x (f i)) ind t <| Set.range_subset_iff.2 fun i => eq.ge <| by
      obtain ⟨u, a, b⟩ := l (m i); simpa [grad_mul, z' _ (m i), Submodule.smul_mem_iff _ a] using sp _ b
  choose g mg hg using fun i => sub (E i).2
  replace li : LinearIndependent (AlgebraicClosure k) fun i => grad x (g i) := by simp only [hg]; exact li.comp E E.injective
  replace gen : S ⊆ near x (span (.range f)) := gen
  choose u u0 hu using fun i => near_trans gen (r (mg i))
  choose A hA using fun i => mem_span_range_iff_exists_fun.1 (hu i)
  refine ⟨g, mg, li, fun p a => near_trans (Set.forall_mem_range.2 fun i => ⟨(of A).det, ?_, ?_⟩) (near_trans gen (r a))⟩
  · rw [AlgHom.map_det]
    refine ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (.of_comp (Fintype.linearCombination _ fun i => grad x (f i)) ?_))).ne_zero
    convert li.units_smul fun i => .mk0 _ (u0 i) using 1
    exact funext fun i => by simpa [grad_mul, z' _ (m _), z _ (mg _), Fintype.linearCombination_apply] using congr(grad x $(hA i))
  · have := congr(((of A).adjugate *ᵥ $(show of A *ᵥ f = u * g from funext hA)) i)
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at this
    rw [this, mulVec, dotProduct]
    exact Ideal.sum_mem _ fun j _ => mul_mem_left _ _ (mul_mem_left _ (u j) (subset_span (Set.mem_range_self (f := g) j)))⟩

def sat (I : Ideal (MvPolynomial ι k)) : Ideal (MvPolynomial ι k) where
  carrier := {g | ∀ j, ∀ᶠ n : ℕ in atTop, X j ^ n * g ∈ I}
  zero_mem' := by simp
  add_mem' a b j := (a j).mp ((b j).mono fun _ b a => by rw [mul_add]; exact add_mem a b)
  smul_mem' v g a j := (a j).mono fun _ m => by simpa only [smul_eq_mul, mul_left_comm] using I.mul_mem_left v m

theorem le_sat (I : Ideal (MvPolynomial ι k)) : I ≤ sat I := fun _ m _ => .of_forall fun _ => I.mul_mem_left _ m

theorem sat_le {x : ι → K} (n : x ≠ 0) (I : Ideal (MvPolynomial ι k)) : sat I ≤ near x I := fun _ m =>
  have ⟨j, n⟩ := Function.ne_iff.1 n; have ⟨_, m⟩ := (m j).exists; ⟨_, by simp [show x j ≠ 0 from n], m⟩

variable [Fintype ι] [DecidableEq ι] {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def subst (g : Matrix ι ι A) : MvPolynomial ι A →ₐ[A] MvPolynomial ι A := aeval fun i => ∑ j, g i j • X j

theorem aeval_subst (g : Matrix ι ι A) (x : ι → B) (f) : aeval x (subst g f) = aeval (g.map (algebraMap A B) *ᵥ x) f := by
  rw [subst, comp_aeval_apply]; simp [Algebra.smul_def]; rfl

theorem subst_subst {g h : Matrix ι ι A} (e : h * g = 1) (f) : subst g (subst h f) = f :=
  AlgHom.congr_fun (φ₁ := (subst g).comp (subst h)) (φ₂ := .id _ _) (algHom_ext fun i => by
    simp only [subst, AlgHom.comp_apply, aeval_X, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; simp only [← Finset.sum_smul, ← mul_apply, e]; simp [one_apply]) f

theorem smooth_subst (s : SmoothEquations S c) {g h : Matrix ι ι k} (e : h * g = 1) : SmoothEquations (subst g '' S) c := by
  refine ⟨Set.forall_mem_image.2 fun f m => ⟨_, (s.1 f m).choose_spec.aeval _ fun i => .sum _ _ 1 fun j _ => (homogeneousSubmodule ι k 1).smul_mem _ (isHomogeneous_X ..)⟩, fun x n z => ?_⟩
  have u := (IsUnit.of_mul_eq_one_right _ e).map (algebraMap k (AlgebraicClosure k)).mapMatrix
  obtain ⟨f, m, ind, gen⟩ := s.2 _ (((mulVec_injective_of_isUnit u).ne_iff' (mulVec_zero _)).2 n) fun f m => (aeval_subst ..).symm.trans (z _ ⟨f, m, rfl⟩)
  have chain (f) : grad x (subst g f) = grad (g.map (algebraMap k _) *ᵥ x) f ᵥ* g.map (algebraMap k _) := by
    induction f using MvPolynomial.induction_on with
    | C => ext; simp [grad, vecMul]
    | add _ _ a b => simp [add_vecMul, a, b]
    | mul_X f i a =>
      simp only [map_mul, grad_mul, aeval_subst, add_vecMul, smul_vecMul, a]
      congr 2; ext; simp [grad, subst, vecMul, dotProduct, Pi.single_apply, apply_ite (aeval _), Algebra.smul_def]
  refine ⟨(subst g <| f ·), fun i => ⟨_, m i, rfl⟩, ?_, Set.forall_mem_image.2 fun p a => ?_⟩
  · exact (congrArg (fun v : Fin c → ι → _ => LinearIndependent (AlgebraicClosure k) v) (funext fun i => chain (f i))).mpr (ind.map_injOn (vecMulLinear _) (vecMul_injective_of_isUnit u).injOn)
  · obtain ⟨v, a, b⟩ := gen p a
    exact ⟨subst g v, by rwa [aeval_subst], by simpa [Ideal.map_span, ← Set.range_comp, Function.comp_def] using mem_map_of_mem (subst g) b⟩

theorem exists_subst (I : Ideal (MvPolynomial ι ℚ)) : ∃ (g : Matrix ι ι ℤ) (h : Matrix ι ι ℚ), h * g.map (↑) = 1 ∧
    ∀ j n f, X j ^ n * f ∈ I.map (subst (g.map (↑))) → f ∈ sat (I.map (subst (g.map (↑)))) := by
  obtain ⟨s, rfl, prim⟩ := Submodule.isLasker _ _ I
  let V (Q : Ideal (MvPolynomial ι ℚ)) := (Q.radical.restrictScalars ℚ).comap (Fintype.linearCombination ℚ (X (σ := ι)))
  let G := {v | ∀ Q ∈ s, v ∈ V Q → V Q = ⊤}
  have top : Submodule.span ℚ G = ⊤ := by_contra fun n => by
    obtain ⟨v, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (Option.elim' (.span ℚ G) fun Q : {Q : s // V Q ≠ ⊤} => V Q) (Option.rec n (·.2))
    exact h none (Submodule.subset_span fun Q m a => by_contra fun n => h (some ⟨⟨Q, m⟩, n⟩) a)
  let b := Module.Basis.ofSpan top.ge
  let e := (Pi.basisFun ℚ ι).indexEquiv b
  obtain ⟨g, inv⟩ := (linearIndependent_rows_iff_isUnit (A := of (b ∘ e)).1 (b.linearIndependent.comp _ e.injective)).exists_right_inv
  have E : ((g.den : ℚ)⁻¹ • of (b ∘ e)) * g.num.map (↑) = 1 := by rw [smul_mul_assoc, ← mul_smul_comm, g.inv_denom_smul_num, inv]
  refine ⟨g.num, _, E, fun j n f m k => ?_⟩
  have good (Q) (m : Q ∈ s) (a : subst ((g.den : ℚ)⁻¹ • of (b ∘ e)) (X j) ∈ radical Q) : subst ((g.den : ℚ)⁻¹ • of (b ∘ e)) (X k) ∈ radical Q := by
    rw [subst, aeval_X] at a ⊢
    exact (Module.Basis.ofSpan_subset top.ge ⟨e j, rfl⟩ Q m (((V Q).smul_mem_iff (s := (g.den : ℚ)⁻¹) (by simp [g.den_ne_zero])).1 a)).ge trivial
  generalize (g.den : ℚ)⁻¹ • of (b ∘ e) = h at E good
  have mem (I : Ideal _) (f) : f ∈ I.map (subst (g.num.map (↑))) ↔ subst h f ∈ I := by
    rw [mem_map_iff_of_surjective _ (Function.LeftInverse.surjective (subst_subst E))]
    exact ⟨by rintro ⟨f, m, rfl⟩; rwa [subst_subst (mul_eq_one_comm.1 E)], fun m => ⟨_, m, subst_subst E f⟩⟩
  simp only [mem, Submodule.mem_finsetInf, map_mul, map_pow, eventually_all_finset] at m ⊢
  intro Q q
  obtain a | a := (isPrimary_iff.1 (prim q)).2 (mul_comm _ (subst h f) ▸ m Q q)
  · exact .of_forall fun _ => mul_mem_left _ _ a
  obtain ⟨r, a⟩ := good Q q (mem_radical_of_pow_mem a)
  exact (eventually_ge_atTop r).mono fun _ l => mul_mem_right _ _ (pow_mem_of_pow_mem _ a l)

end GaussianVarieties.Count
