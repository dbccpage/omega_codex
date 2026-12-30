import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section
open CategoryTheory
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GroupCohomologyMapAdditivity
theorem mapAdd {T Γ : Type} [CommRing T] [Group Γ] {M M' : Rep.{0} T Γ} (f g : M ⟶ M') (n : ℕ) :
    groupCohomology.map (MonoidHom.id Γ) (f + g) n =
      groupCohomology.map (MonoidHom.id Γ) f n + groupCohomology.map (MonoidHom.id Γ) g n := by
  have h : groupCohomology.cochainsMap (MonoidHom.id Γ) (f + g) =
      groupCohomology.cochainsMap (MonoidHom.id Γ) f + groupCohomology.cochainsMap (MonoidHom.id Γ) g :=
    (groupCohomology.cochainsFunctor T Γ).map_add
  simp only [groupCohomology.map, h, HomologicalComplex.homologyMap_add]
  rfl
theorem sumZero {T Γ J : Type} [CommRing T] [Group Γ] [Fintype J] (M : Rep.{0} T Γ) (M' : J → Rep.{0} T Γ)
    (p : ∀ j, M ⟶ M' j) (s : ∀ j, M' j ⟶ M) (hs : ∀ x, ∑ j, (s j).hom ((p j).hom x) = x) (n : ℕ)
    (y : groupCohomology M n) (hy : ∀ j, (groupCohomology.map (MonoidHom.id Γ) (p j) n).hom y = 0) : y = 0 := by
  let E : (M ⟶ M) →+ groupCohomology M n := AddMonoidHom.mk' (fun f => (groupCohomology.map (MonoidHom.id Γ) f n).hom y)
    (fun f g => by rw [mapAdd f g n]; rfl)
  have h1 : ∑ j, p j ≫ s j = 𝟙 M := by
    ext x
    have h := map_sum (AddMonoidHom.mk' (fun f : M ⟶ M => f.hom x) (fun f g => rfl)) (fun j => p j ≫ s j) Finset.univ
    simp only [AddMonoidHom.mk'_apply] at h
    change (Rep.Hom.hom (∑ j, p j ≫ s j : M ⟶ M)) x = x
    rw [h]
    simpa using hs x
  have h2 : E (∑ j, p j ≫ s j) = y := by
    rw [h1]
    simp [E, groupCohomology.map_id]
  rw [map_sum] at h2
  simp only [E, AddMonoidHom.mk'_apply, groupCohomology.map_id_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hy,
    map_zero, Finset.sum_const_zero] at h2
  exact h2.symm
theorem mapInduces {T Γ : Type} [CommRing T] [Group Γ] (M M' : Rep.{0} T Γ) (u : M ⟶ M') (n : ℕ) :
    ArithmeticGroupCohomology.Induces (MonoidHom.id Γ) M M' u.hom.toLinearMap.toAddMonoidHom n
      (groupCohomology.map (MonoidHom.id Γ) u n).hom.toAddMonoidHom := by
  intro z
  refine ⟨(groupCohomology.cocyclesMap (MonoidHom.id Γ) u n).hom z, fun γ => ?_, ?_⟩
  · have h := congrArg (fun φ => ModuleCat.Hom.hom φ z)
      (HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap (MonoidHom.id Γ) u) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, groupCohomology.cochainsMap_id_f_hom_eq_compLeft] at h
    erw [h]
    rfl
  · exact groupCohomology.π_map_apply (MonoidHom.id Γ) u n z
end GroupCohomologyMapAdditivity
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace InducedMapUniqueness
theorem ind_uniq {T T' Γ Γ' : Type} [CommRing T] [CommRing T'] [Group Γ] [Group Γ'] {π π' : Γ →* Γ'} {M' : Rep T' Γ'}
    {M : Rep T Γ} {b b' : M'.V →+ M.V} {n : ℕ} {β β' : groupCohomology M' n →+ groupCohomology M n}
    (h : ArithmeticGroupCohomology.Induces π M' M b n β) (h' : ArithmeticGroupCohomology.Induces π' M' M b' n β') (hπ : ∀ γ, π γ = π' γ) (hb : ∀ x, b x = b' x) :
    β = β' := by
  ext y
  obtain ⟨z, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj M' n y
  obtain ⟨z1, hz1, e1⟩ := h z
  obtain ⟨z2, hz2, e2⟩ := h' z
  rw [e1, e2]
  congr 1
  apply ArithmeticGroupCohomology.PolynomialOperatorMap₂.i_inj
  funext γ
  rw [hz1, hz2, hb]
  simp only [hπ]
theorem ind_comp {TA TB TC ΓA ΓB ΓC : Type} [CommRing TA] [CommRing TB] [CommRing TC] [Group ΓA] [Group ΓB] [Group ΓC]
    {π₁ : ΓB →* ΓA} {π₂ : ΓC →* ΓB} {A : Rep TA ΓA} {B : Rep TB ΓB} {C : Rep TC ΓC} {b₁ : A.V →+ B.V} {b₂ : B.V →+ C.V}
    {n : ℕ} {β₁ : groupCohomology A n →+ groupCohomology B n} {β₂ : groupCohomology B n →+ groupCohomology C n}
    (h₁ : ArithmeticGroupCohomology.Induces π₁ A B b₁ n β₁) (h₂ : ArithmeticGroupCohomology.Induces π₂ B C b₂ n β₂) :
    ArithmeticGroupCohomology.Induces (π₁.comp π₂) A C (b₂.comp b₁) n (β₂.comp β₁) := by
  intro z
  obtain ⟨z1, h1, e1⟩ := h₁ z
  obtain ⟨z2, h2, e2⟩ := h₂ z1
  refine ⟨z2, fun γ => ?_, ?_⟩
  · rw [h2, h1]; rfl
  · rw [AddMonoidHom.comp_apply, e1, e2]
end InducedMapUniqueness
end AutomorphicCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AbstractCochainKernel
variable {T T' T'' Γ : Type} [CommRing T] [CommRing T'] [CommRing T''] [Group Γ]

theorem d_map {A : Rep.{0} T Γ} {B : Rep.{0} T' Γ} (f : A.V →+ B.V) (hf : ∀ γ x, f (A.ρ γ x) = B.ρ γ (f x)) (n : ℕ)
    (c : (Fin n → Γ) → A.V) (g : Fin (n + 1) → Γ) :
    (inhomogeneousCochains.d B n).hom (fun x => f (c x)) g = f ((inhomogeneousCochains.d A n).hom c g) := by
  rw [ArithmeticGroupCohomology.CocyclesAsFunctions.d_int, ArithmeticGroupCohomology.CocyclesAsFunctions.d_int, map_add, map_sum, hf]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]

theorem dd (B : Rep.{0} T' Γ) (k : ℕ) (u : (Fin k → Γ) → B.V) :
    (inhomogeneousCochains.d B (k + 1)).hom ((inhomogeneousCochains.d B k).hom u) = 0 := by
  have := congr($(inhomogeneousCochains.d_comp_d (n := k) (A := B)).hom u)
  simpa using this

theorem ex_e (B : Rep.{0} T' Γ) (C : Rep.{0} T'' Γ) (q : B.V →+ C.V) (t'' : T'')
    (hq : ∀ γ x, q (B.ρ γ x) = C.ρ γ (q x)) (hs : Function.Surjective q) (m : ℕ) (w : (Fin m → Γ) → B.V)
    (hC : ArithmeticGroupCohomology.IsCob C m (t'' • fun x => q (w x))) :
    ∃ e : (Fin m → Γ) → B.V, (inhomogeneousCochains.d B m).hom e = 0 ∧ ∀ x, q (e x) = t'' • q (w x) := by
  cases m with
  | zero =>
    refine ⟨0, map_zero _, fun x => ?_⟩
    have := congrFun hC x
    simp only [Pi.smul_apply, Pi.zero_apply] at this
    rw [Pi.zero_apply, map_zero, this]
  | succ k =>
    obtain ⟨u, hu⟩ := hC
    choose u' hu' using fun x => hs (u x)
    refine ⟨(inhomogeneousCochains.d B k).hom u', dd B k u', fun x => ?_⟩
    have h1 := d_map q hq k u' x
    have h2 : (fun y => q (u' y)) = u := funext hu'
    rw [h2] at h1
    rw [← h1, hu]
    rfl

theorem ker_ab (A : Rep.{0} T Γ) (B : Rep.{0} T' Γ) (C : Rep.{0} T'' Γ) (i : A.V →+ B.V) (q : B.V →+ C.V) (t : T)
    (G : B.V →+ B.V) (t'' : T'') (n : ℕ) (β : groupCohomology A n →+ groupCohomology B n)
    (hi : ∀ γ x, i (A.ρ γ x) = B.ρ γ (i x)) (hq : ∀ γ x, q (B.ρ γ x) = C.ρ γ (q x))
    (hG : ∀ γ x, G (B.ρ γ x) = B.ρ γ (G x)) (hinj : Function.Injective i) (hex : ∀ x, q x = 0 ↔ x ∈ Set.range i)
    (hs : Function.Surjective q) (hit : ∀ x, i (t • x) = G (i x)) (hqt : ∀ x, q (G x) = t'' • q x)
    (hind : ArithmeticGroupCohomology.Induces (MonoidHom.id Γ) A B i n β) (hvan : ∀ m, n = m + 1 → ∀ y : groupCohomology C m, t'' • y = 0) :
    ∀ y, β y = 0 → t • y = 0 := by
  intro y hy
  obtain ⟨z, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj A n y
  obtain ⟨z', hz', hβ⟩ := hind z
  rw [hβ] at hy
  have hcob := (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff B n z').1 hy
  rw [← map_smul, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, map_smul]
  set c : (Fin n → Γ) → A.V := iCocycles A n z with hc
  have hz'' : (iCocycles B n z' : (Fin n → Γ) → B.V) = fun γ => i (c γ) := funext fun γ => by
    rw [hz' γ]; rfl
  rw [hz''] at hcob
  cases n with
  | zero =>
    have h0 : c = 0 := funext fun γ => hinj (by
      have := congrFun hcob γ
      simpa using this)
    show t • c = 0
    rw [h0, smul_zero]
  | succ m =>
    obtain ⟨w, hw⟩ := hcob
    have hqw : (inhomogeneousCochains.d C m).hom (fun x => q (w x)) = 0 := funext fun g => by
      rw [d_map q hq, hw]
      exact (hex _).2 ⟨_, rfl⟩
    have hC := hvan m rfl (π C m (cocyclesMk (fun x => q (w x)) hqw))
    rw [← map_smul, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, map_smul, iCocycles_mk] at hC
    obtain ⟨e, he, hqe⟩ := ex_e B C q t'' hq hs m w hC
    have hr : ∀ x, G (w x) - e x ∈ Set.range i := fun x => (hex _).1 (by rw [map_sub, hqt, hqe, sub_self])
    choose v hv using hr
    refine ⟨v, funext fun g => hinj ?_⟩
    rw [← d_map i hi m v g]
    have hv' : (fun x => i (v x)) = (fun x => G (w x)) - e := funext hv
    rw [hv', map_sub, Pi.sub_apply, he, Pi.zero_apply, sub_zero, d_map G hG m w g, hw, Pi.smul_apply, hit]
end AbstractCochainKernel
end AutomorphicCohomology
end
end
section
open MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialEvaluationIdeal
theorem sub_eval_mem {σ K : Type} [CommRing K] (c : σ → K) (Q : MvPolynomial σ K) :
    Q - C (eval c Q) ∈ Ideal.span (Set.range fun x => (X x - C (c x) : MvPolynomial σ K)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    have h := add_mem hf hg
    rw [map_add, C_add]
    convert h using 1
    ring
  | mul_X f i hf =>
    have h2 : (X i - C (c i) : MvPolynomial σ K) ∈ Ideal.span (Set.range fun x => (X x - C (c x) : MvPolynomial σ K)) :=
      Ideal.subset_span ⟨i, rfl⟩
    have h := add_mem (Ideal.mul_mem_right (X i) _ hf) (Ideal.mul_mem_left _ (C (eval c f)) h2)
    rw [eval_mul, eval_X, C_mul]
    convert h using 1
    ring
theorem mem_span_of_eval {σ K : Type} [CommRing K] (c : σ → K) (Q : MvPolynomial σ K) (h : eval c Q = 0) :
    Q ∈ Ideal.span (Set.range fun x => (X x - C (c x) : MvPolynomial σ K)) := by
  have := sub_eval_mem c Q
  rwa [h, C_0, sub_zero] at this
def monoOp {I R : Type} [Ring R] (o : I → R) (e : I →₀ ℕ) : R := (e.support.toList.map fun i => o i ^ e i).prod
theorem polyOp_eq_sum {S I R : Type} [CommRing S] [Ring R] [Algebra S R] (o : I → R) (f : MvPolynomial I S)
    (s : Finset (I →₀ ℕ)) (hs : f.support ⊆ s) : ArithmeticGroupCohomology.polyOp o f = ∑ e ∈ s, coeff e f • monoOp o e := by
  unfold ArithmeticGroupCohomology.polyOp
  exact Finset.sum_subset hs fun e _ he => by rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 he, zero_smul]
theorem polyOp_add {S I R : Type} [CommRing S] [Ring R] [Algebra S R] (o : I → R) (f g : MvPolynomial I S) :
    ArithmeticGroupCohomology.polyOp o (f + g) = ArithmeticGroupCohomology.polyOp o f + ArithmeticGroupCohomology.polyOp o g := by
  classical
  rw [polyOp_eq_sum o (f + g) (f.support ∪ g.support) support_add,
    polyOp_eq_sum o f _ Finset.subset_union_left, polyOp_eq_sum o g _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  simp [coeff_add, add_smul]
theorem polyOp_C {S I R : Type} [CommRing S] [Ring R] [Algebra S R] (o : I → R) (a : S) :
    ArithmeticGroupCohomology.polyOp o (C a : MvPolynomial I S) = algebraMap S R a := by
  classical
  rw [polyOp_eq_sum o (C a) {0} fun e he => by
    rw [mem_support_iff, coeff_C] at he
    split_ifs at he with h
    · exact Finset.mem_singleton.2 h.symm
    · exact absurd rfl he]
  simp [monoOp, Algebra.algebraMap_eq_smul_one]
theorem polyOp_X_sub_C {S I R : Type} [CommRing S] [Ring R] [Algebra S R] (o : I → R) (i : I) (a : S) :
    ArithmeticGroupCohomology.polyOp o (X i - C a : MvPolynomial I S) = o i - algebraMap S R a := by
  rw [sub_eq_add_neg, ← C_neg, polyOp_add, ArithmeticGroupCohomology.PolynomialOperatorMap₂.polyOp_X, polyOp_C, map_neg, sub_eq_add_neg]
end PolynomialEvaluationIdeal
end AutomorphicCohomology
end
end
