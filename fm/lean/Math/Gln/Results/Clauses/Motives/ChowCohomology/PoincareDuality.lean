import Gln.Results.Clauses.Motives.ChowCohomology.CupProductPairing

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂ SP IsFiniteEtale)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Duality

variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {X Y Z : Scheme.{0}}

theorem range_component (C : irreducibleComponents X) : Set.range (component C) = C.1 := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem component_cover (op : ∀ C : irreducibleComponents X, IsOpenImmersion (component C)) (x : X) :
    ∃! C : irreducibleComponents X, x ∈ Set.range (component C) := by
  refine existsUnique_of_exists_of_unique ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, ?_⟩ fun C C' h h' => ?_
  · rw [range_component]
    exact mem_irreducibleComponent
  · have key : ∀ C C' : irreducibleComponents X, x ∈ Set.range (component C) → x ∈ Set.range (component C') → C.1 ⊆ C'.1 := fun C C' h h' => by
      have o : IsOpen C'.1 := range_component C' ▸ (component C').isOpenEmbedding.isOpen_range
      rw [range_component] at h h'
      exact C.2.1.isConnected.isPreconnected.subset_isClopen ⟨isClosed_of_mem_irreducibleComponents _ C'.2, o⟩ ⟨x, h, h'⟩
    exact Subtype.ext ((key _ _ h h').antisymm (key _ _ h' h))

theorem isPure {f : X ⟶ Sp Qb} (hf : IsVariety d f) : IsPure d f := by
  obtain ⟨h, n, e, he, h'⟩ := hf
  refine ⟨⟨n, e, he, h'⟩, ⊤, dense_univ, ?_⟩
  have : SmoothOfRelativeDimension (0 + d) ((⊤ : X.Opens).ι ≫ f) := inferInstance
  rwa [zero_add] at this

theorem finiteEtale_component {C : irreducibleComponents X} (op : IsOpenImmersion (component C)) : IsFiniteEtale (component C) := ⟨inferInstance, inferInstance⟩

section

variable {f : X ⟶ Sp Qb} (hf : SP d f) (op : ∀ C : irreducibleComponents X, IsOpenImmersion (component C))

include hf op

theorem pull_tr_self (C : irreducibleComponents X) (i : ℕ) (y) : pull (ℓ := ℓ) (component C) i (tr (component C) i y) = y := by
  have h := EtaleCohomologyTheory.W_pull_tr (l := ℓ) f (component C) (component C) Unit (fun _ => 𝟙 _) d hf (sp_comp hf (finiteEtale_component (op C))) (finiteEtale_component (op C))
    (fun _ => Category.id_comp _) (fun p x _ e => ⟨(), (Category.comp_id _).trans ((cancel_mono _).1 e).symm, fun _ _ => rfl⟩) i
  rw [Fintype.sum_unique, EtaleCohomologyTheory.W_pull_id] at h
  exact LinearMap.congr_fun h y

theorem pull_tr_ne {C C' : irreducibleComponents X} (ne : C' ≠ C) (i : ℕ) (y) : pull (ℓ := ℓ) (component C') i (tr (component C) i y) = 0 := by
  have h := EtaleCohomologyTheory.W_pull_tr (l := ℓ) f (component C) (component C') Empty (fun e => e.elim) d hf (sp_comp hf (finiteEtale_component (op C'))) (finiteEtale_component (op C))
    (fun e => e.elim) (fun p x _ e => by
      have pt : Sp Qb := IsLocalRing.closedPoint Qb
      refine (ne ((component_cover op ((x ≫ component C) pt)).unique ⟨p pt, ?_⟩ ⟨x pt, ?_⟩)).elim
      · rw [e, Scheme.Hom.comp_apply]
      · rw [Scheme.Hom.comp_apply]) i
  rw [Fintype.sum_empty] at h
  exact LinearMap.congr_fun h y

end

theorem trace_apply [Fintype (irreducibleComponents X)] (f : X ⟶ Sp Qb) (w : H ℓ X (2 * d)) :
    trace ℓ d f w = ∑ C : irreducibleComponents X, primeTrace ℓ d (component C ≫ f) (pull (component C) _ w) := by
  rw [trace, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  rfl

theorem trace_single [Finite (irreducibleComponents X)] (f : X ⟶ Sp Qb) (w : H ℓ X (2 * d)) (C : irreducibleComponents X)
    (h : ∀ C' ≠ C, pull (component C') _ w = 0) : trace ℓ d f w = primeTrace ℓ d (component C ≫ f) (pull (component C) _ w) := by
  have := Fintype.ofFinite (irreducibleComponents X)
  rw [trace_apply, Fintype.sum_eq_single C fun C' ne => by rw [h C' ne, map_zero]]

theorem cast_ne : (ℓ : Qb) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero

theorem nondeg (S : St_cup ℓ) (sheets : SheetsOfFiniteMap) (prime : St_prime) {f : X ⟶ Sp Qb} (hf : IsVariety d f) {i j : ℕ} (h : i + j = 2 * d)
    (x : H ℓ X i) (hx : ∀ y, trace ℓ d f (adicCupProduct _ h x y) = 0) : x = 0 := by
  obtain ⟨fin, pr, op, -⟩ := (sheets Qb d X).2 f (isPure hf)
  replace op := op hf.1
  have := Fintype.ofFinite (irreducibleComponents X)
  refine eq_zero_of_parts S _ op (component_cover op) x fun C => cup_nondeg S (sp_comp hf.sp (finiteEtale_component (op C))) h _ fun y => ?_
  refine ((prime Qb ℓ cast_ne d _).1 _ (pr C)).2.2.1.1 ?_
  have e := hx (tr (component C) j y)
  rw [trace_single f _ C fun C' ne => by rw [S.pull_cup, pull_tr_ne hf.sp op ne, map_zero], S.pull_cup, pull_tr_self hf.sp op] at e
  rw [e, map_zero]

theorem nondeg' (S : St_cup ℓ) (sheets : SheetsOfFiniteMap) (prime : St_prime) {f : X ⟶ Sp Qb} (hf : IsVariety d f) {i j : ℕ} (h : i + j = 2 * d)
    (y : H ℓ X j) (hy : ∀ x, trace ℓ d f (adicCupProduct _ h x y) = 0) : y = 0 :=
  nondeg S sheets prime hf ((add_comm j i).trans h) y fun x => by rw [S.comm _ h, map_smul, hy, smul_zero]

theorem adjoint {K A V W : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (P : V →ₗ[K] W →ₗ[K] K) (h₁ : ∀ x, (∀ y, P x y = 0) → x = 0)
    (h₂ : ∀ y, (∀ x, P x y = 0) → y = 0) (Q : A →ₗ[K] W →ₗ[K] K) : ∃ G : A →ₗ[K] V, ∀ x, P (G x) = Q x := by
  have bij : Function.Bijective P :=
    ⟨(injective_iff_map_eq_zero P).2 fun x e => h₁ x fun y => by rw [e, LinearMap.zero_apply], EtaleCohomologyTheory.exists_eq_of_nondegenerate_bilinear P h₁ h₂⟩
  exact ⟨(LinearEquiv.ofBijective P bij).symm.toLinearMap ∘ₗ Q, fun x => (LinearEquiv.ofBijective P bij).apply_symm_apply (Q x)⟩

theorem exists_dual {K L : Type} [Field K] [AddCommGroup L] [Module K L] (h : Module.finrank K L = 1) : ∃ ω : L →ₗ[K] K, Function.Injective ω := by
  have := Module.finite_of_finrank_eq_succ h
  have ω := LinearEquiv.ofFinrankEq (R := K) L K (h.trans (Module.finrank_self _).symm)
  exact ⟨ω.toLinearMap, ω.injective⟩

theorem apply_diag {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (a b : Z ⟶ X) (s : H ℓ Z (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    s (D.diag a b) = ∑ i : Fin (2 * d + 1), (-1) ^ i.1 *
      ∑ p, s (adicCupProduct _ (Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2)) (pull a i (D.e i p)) (pull b _ (D.e' i p))) :=
  (map_sum s _ _).trans (Finset.sum_congr rfl fun _ _ => (map_smul s _ _).trans (congrArg _ (map_sum s _ _)))

theorem rank_one (hyper : St_hyper) : Module.finrank ℚ_[ℓ] (H ℓ (Space Qb d) (2 * d)) = 1 := by
  obtain ⟨h⟩ := hyper Qb ℓ cast_ne
  exact finrank_eq_one _ (h.top d).1 fun w => ((h.top d).2 w).imp fun c e => e.symm

section

variable (S : St_cup ℓ) (sheets : SheetsOfFiniteMap) (hyper : St_hyper) (prime : St_prime) {f : X ⟶ Sp Qb} (hf : IsVariety d f)
  {ω : H ℓ (Space Qb d) (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]}

include S sheets prime hf

theorem left (hω : Function.Injective ω) {i j : ℕ} (h : i + j = 2 * d) (x : H ℓ X i)
    (hx : ∀ y, (adicCupProduct _ h).compr₂ (ω ∘ₗ trace ℓ d f) x y = 0) : x = 0 :=
  nondeg S sheets prime hf h x fun y => hω (by rw [map_zero, ← hx y, LinearMap.compr₂_apply, LinearMap.comp_apply])

theorem right (hω : Function.Injective ω) {i j : ℕ} (h : i + j = 2 * d) (y : H ℓ X j)
    (hy : ∀ x, (adicCupProduct _ h).compr₂ (ω ∘ₗ trace ℓ d f) x y = 0) : y = 0 :=
  nondeg' S sheets prime hf h y fun x => hω (by rw [map_zero, ← hy x, LinearMap.compr₂_apply, LinearMap.comp_apply])

theorem represent (hω : Function.Injective ω) {i j : ℕ} (h : i + j = 2 * d) (g : H ℓ X i →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    ∃ y : H ℓ X j, ∀ x, ω (trace ℓ d f (adicCupProduct _ h x y)) = g x := by
  have := (EtaleCohomologyTheory.W_fin (l := ℓ) f d hf.sp).1 i
  have := (EtaleCohomologyTheory.W_fin (l := ℓ) f d hf.sp).1 j
  obtain ⟨y, hy⟩ := EtaleCohomologyTheory.exists_eq_of_nondegenerate_bilinear ((adicCupProduct _ h).compr₂ (ω ∘ₗ trace ℓ d f)).flip
    (fun y e => right S sheets prime hf hω h y fun x => by rw [← e x, LinearMap.flip_apply])
    (fun x e => left S sheets prime hf hω h x fun y => by rw [← e y, LinearMap.flip_apply]) g
  exact ⟨y, fun x => by rw [← hy, LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.comp_apply]⟩

include hyper

theorem existsUnique_gysin (b : Z ⟶ X) (i : ℕ) : ∃! G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i, IsGysin d f b G := by
  by_cases hi : i ≤ 2 * d
  · obtain ⟨j, h⟩ := Nat.exists_eq_add_of_le hi
    replace h := h.symm
    refine existsUnique_of_exists_of_unique ?_ fun G G' e e' => LinearMap.ext fun x => sub_eq_zero.1 (nondeg S sheets prime hf h _ fun y => ?_)
    · have := (EtaleCohomologyTheory.W_fin (l := ℓ) f d hf.sp).1 i
      have := (EtaleCohomologyTheory.W_fin (l := ℓ) f d hf.sp).1 j
      obtain ⟨ω, hω⟩ := exists_dual (rank_one (ℓ := ℓ) (d := d) hyper)
      obtain ⟨G, hG⟩ := adjoint _ (left S sheets prime hf hω h) (right S sheets prime hf hω h)
        (((adicCupProduct _ h).compr₂ (ω ∘ₗ trace ℓ d (b ≫ f))).compl₂ (pull b j))
      refine ⟨G, fun j' h' x y => ?_⟩
      obtain rfl : j' = j := by omega
      have e := LinearMap.congr_fun (hG x) y
      rw [LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.comp_apply] at e
      exact hω e
    · rw [map_sub, LinearMap.sub_apply, map_sub, e j h, e' j h, sub_self]
  · have := (EtaleCohomologyTheory.W_fin (l := ℓ) f d hf.sp).2 i (by omega)
    exact ⟨0, fun j h => absurd h (by omega), fun G _ => LinearMap.ext fun x => Subsingleton.elim _ _⟩

theorem lefschetz (hω : Function.Injective ω) : ∃ D : Dual d (ω ∘ₗ trace ℓ d f), ∀ (Z : Scheme.{0}) (a b : Z ⟶ X),
    ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (gysin ℓ d f b i ∘ₗ pull a i) = ω (trace ℓ d (b ≫ f) (D.diag a b)) := by
  have fin := (EtaleCohomologyTheory.W_fin (l := ℓ) f d hf.sp).1
  have e : ∀ i, Module.Basis (Fin (Module.finrank ℚ_[ℓ] (H ℓ X i))) ℚ_[ℓ] (H ℓ X i) := fun i => Module.finBasis ℚ_[ℓ] (H ℓ X i)
  have ex : ∀ i p, ∃ y : H ℓ X (2 * d - i), ∀ (h : i ≤ 2 * d) x,
      ω (trace ℓ d f (adicCupProduct _ (Nat.add_sub_cancel' h) x y)) = (e i).coord p x := fun i p => by
    by_cases h : i ≤ 2 * d
    · exact (represent S sheets prime hf hω (Nat.add_sub_cancel' h) _).imp fun _ hy _ => hy
    · exact ⟨0, fun h' => absurd h' h⟩
  choose e' he' using ex
  refine ⟨⟨_, e, e', fun i h p q => ?_⟩, fun Z a b => ?_⟩
  · rw [LinearMap.comp_apply, he' i p h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  · refine (Finset.sum_range _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_) (apply_diag _ a b (ω ∘ₗ trace ℓ d (b ≫ f))).symm)
    refine (EtaleCohomologyTheory.trace_eq_sum_coord (e i) _).trans (Finset.sum_congr rfl fun p _ => ?_)
    have g : IsGysin d f b (gysin ℓ d f b i) := Classical.epsilon_spec (existsUnique_gysin S sheets hyper prime hf b i).exists
    exact (he' i p (Nat.le_of_lt_succ i.2) _).symm.trans (congrArg ω (g _ _ (pull a i (e i p)) (e' i p)))

end

end Duality

open Duality in
theorem st_duality (cup : Cup) (sheets : SheetsOfFiniteMap) (hyper : St_hyper) (prime : St_prime) : St_duality := fun ℓ _ _ _ _ hf =>
  ⟨rank_one hyper, fun _ _ h => nondeg (cup ℓ) sheets prime hf h, fun _ => existsUnique_gysin (cup ℓ) sheets hyper prime hf,
    fun _ => lefschetz (cup ℓ) sheets hyper prime hf⟩

end MainClauses.ArithmeticGeometry.Chow
