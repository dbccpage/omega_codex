import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Steps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.PeriodFrame
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.AwayFromEll
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Geometric

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter Topology TensorProduct

namespace MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums

namespace SemiGeo

section Tensor

variable {K E B : Type} [Field K] [Field E] [Algebra K E] [CommSemiring B] [Algebra K B]

theorem map_baseChange {r n : ℕ} (φ : B →ₗ[K] B) {M : Matrix (Fin r) (Fin r) E} {N : Matrix (Fin n) (Fin n) E} {X : Matrix (Fin r) (Fin n) E}
    (h : M * X = X * N) (d : B ⊗[K] (Fin n → E)) :
    TensorProduct.map φ (M.mulVecLin.restrictScalars K) ((X.mulVecLin.restrictScalars K).baseChange B d) =
      (X.mulVecLin.restrictScalars K).baseChange B (TensorProduct.map φ (N.mulVecLin.restrictScalars K) d) := by
  induction d using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b v =>
    simp only [LinearMap.baseChange_tmul, TensorProduct.map_tmul, LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec_mulVec, h]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem span_eq_top {ι : Type} [Fintype ι] {r : ℕ} {n : ι → ℕ} (X : ∀ i, Matrix (Fin r) (Fin (n i)) E) (Y : ∀ i, Matrix (Fin (n i)) (Fin r) E)
    (sum : ∑ i, X i * Y i = 1) {S : Set (B ⊗[K] (Fin r → E))} {T : ∀ i, Set (B ⊗[K] (Fin (n i) → E))}
    (top : ∀ i, Submodule.span B (T i) = ⊤) (maps : ∀ i, ∀ d ∈ T i, ((X i).mulVecLin.restrictScalars K).baseChange B d ∈ S) :
    Submodule.span B S = ⊤ := by
  have all (i : ι) (d : B ⊗[K] (Fin (n i) → E)) : ((X i).mulVecLin.restrictScalars K).baseChange B d ∈ Submodule.span B S := by
    have le : Submodule.span B (T i) ≤ (Submodule.span B S).comap (((X i).mulVecLin.restrictScalars K).baseChange B) :=
      Submodule.span_le.2 fun d h => Submodule.subset_span (maps i d h)
    rw [top i] at le
    exact le Submodule.mem_top
  refine Submodule.eq_top_iff'.2 fun d => ?_
  induction d using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul b v =>
    have eq : v = ∑ i, X i *ᵥ Y i *ᵥ v := by
      simp only [mulVec_mulVec]
      rw [← sum_mulVec, sum, one_mulVec]
    rw [eq, TensorProduct.tmul_sum]
    exact Submodule.sum_mem _ fun i _ => all i (b ⊗ₜ (Y i *ᵥ v))
  | add x y hx hy => exact add_mem hx hy

end Tensor

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime]

theorem isGeometric_of_sum {ι : Type} [Fintype ι] {n : ι → ℕ} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
    {τ : ∀ i, Gal(AlgebraicClosure F/F) →* GL (Fin (n i)) (PadicAlgCl ℓ)} (X : ∀ i, Matrix (Fin r) (Fin (n i)) (PadicAlgCl ℓ))
    (Y : ∀ i, Matrix (Fin (n i)) (Fin r) (PadicAlgCl ℓ)) (sum : ∑ i, X i * Y i = 1)
    (comm : ∀ i g, (ρ g).val * X i = X i * (τ i g).val) (h : ∀ i, IsGeometric (τ i)) : IsGeometric ρ := by
  have eq (g : Gal(AlgebraicClosure F/F)) : (ρ g).val = ∑ i, X i * (τ i g).val * Y i := by
    rw [← Matrix.mul_one (ρ g).val, ← sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc, comm]
  have cont : Continuous fun g => (ρ g).val := by
    rw [funext eq]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const.matrix_mul (Units.continuous_val.comp (h i).continuous)).matrix_mul continuous_const
  refine ⟨Units.continuous_iff.2 ⟨cont, ?_⟩, (Set.finite_iUnion fun i => (h i).ramified).subset ?_, fun e => ?_⟩
  · simp only [← map_inv]
    exact cont.comp continuous_inv
  · rintro 𝔭 ⟨𝔓, max, lies, g, mem, ne⟩
    by_contra no
    refine ne (Units.ext ?_)
    have one (i : ι) : τ i g = 1 := by
      by_contra k
      exact no (Set.mem_iUnion.2 ⟨i, 𝔓, max, lies, g, mem, k⟩)
    rw [eq, Units.val_one, ← sum]
    exact Finset.sum_congr rfl fun i _ => by rw [one, Units.val_one, Matrix.mul_one]
  · refine span_eq_top X Y sum (fun i => (h i).deRham e) fun i d hd g σ φ k lift => ?_
    exact (map_baseChange φ.toLinearMap (comm i σ) d).trans (congrArg _ (hd g σ φ k lift))

theorem exists_basis {C : Type} [Field C] {k : ℕ} {n : Fin k → ℕ} (X : ∀ i, Matrix (Fin r) (Fin (n i)) C) (Y : ∀ i, Matrix (Fin (n i)) (Fin r) C)
    (sum : ∑ i, X i * Y i = 1) (q : (Σ i, Fin (n i)) ≃ Fin r) (x : ∀ i, Module.Basis (Fin (n i)) C (Fin (n i) → C)) :
    ∃ y : Module.Basis (Fin r) C (Fin r → C), ∀ t, y t = X (q.symm t).1 *ᵥ x (q.symm t).1 (q.symm t).2 := by
  refine ⟨basisOfTopLeSpanOfCardEqFinrank (fun t => X (q.symm t).1 *ᵥ x (q.symm t).1 (q.symm t).2) (fun v _ => ?_) (by simp),
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _)⟩
  have eq : v = ∑ i, X i *ᵥ Y i *ᵥ v := by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, sum, one_mulVec]
  rw [eq]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← (x i).sum_repr (Y i *ᵥ v), mulVec_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mulVec_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨q ⟨i, j⟩, ?_⟩)
  beta_reduce
  rw [q.symm_apply_apply]

theorem map_univ {α β : Type} [Fintype α] (f : α → β) : Finset.univ.val.map f = ∑ t, ({f t} : Multiset β) := by
  rw [← Multiset.sum_map_singleton (Finset.univ.val.map f), Multiset.map_map]
  rfl

theorem map_mulVec {n : ℕ} (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) {X : Matrix (Fin r) (Fin n) (PadicAlgCl ℓ)} (h : ∀ a b, g (X a b) = X a b)
    (v : Fin n → ℂ_[ℓ]) : (fun a => UniformSpace.Completion.map g ((X.map (algebraMap _ ℂ_[ℓ]) *ᵥ v) a)) =
      X.map (algebraMap _ ℂ_[ℓ]) *ᵥ fun b => UniformSpace.Completion.map g (v b) := by
  have cont : Continuous (g : PadicAlgCl ℓ →+* PadicAlgCl ℓ) :=
    (AddMonoidHomClass.isometry_of_norm g fun x : PadicAlgCl ℓ => (spectralNorm_eq_of_equiv g x).symm).continuous
  obtain ⟨f, eq, fix⟩ : ∃ f : ℂ_[ℓ] →+* ℂ_[ℓ], (∀ c, UniformSpace.Completion.map g c = f c) ∧
      ∀ c, f (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] c) = algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (g c) :=
    ⟨UniformSpace.Completion.mapRingHom (g : PadicAlgCl ℓ →+* PadicAlgCl ℓ) cont, fun _ => rfl,
      fun c => UniformSpace.Completion.mapRingHom_coe cont c⟩
  funext a
  simp only [eq, mulVec, dotProduct, map_sum, map_mul, map_apply, fix, h]

end SemiGeo

open SemiGeo

theorem st_geometric : St_geometric := fun _ _ _ _ r _ _ D ρ _ h =>
  ⟨fun g i => isGeometric_of_sum (ι := Unit) (n := fun _ => r) (τ := fun _ => ρ) (fun _ => D.p i) (fun _ => D.s i)
      ((Fintype.sum_unique _).trans (D.one i)) (fun _ x => (h x i).1.symm) fun _ => g,
    isGeometric_of_sum D.s D.p D.sum fun i x => (h x i).2⟩

theorem st_weights : St_weights := by
  intro F _ ℓ _ r k n D R Rs e a size h w
  choose x b eq near using w
  let q : (Σ i, Fin (n i)) ≃ Fin r := finSigmaFinEquiv.trans (finCongr size)
  obtain ⟨y, hy⟩ := exists_basis (fun i => (D.s i).map (algebraMap _ ℂ_[ℓ])) (fun i => (D.p i).map (algebraMap _ ℂ_[ℓ])) (by
    have := congrArg (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).mapMatrix D.sum
    rw [map_sum, map_one] at this
    exact (Finset.sum_congr rfl fun i _ => Matrix.map_mul.symm).trans this) q x
  refine ⟨y, fun t => b (q.symm t).1 (q.symm t).2, ?_, ?_⟩
  · rw [map_univ, q.symm.sum_comp fun t => ({b t.1 t.2} : Multiset ℤ), Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => by rw [← eq i, map_univ]
  · have fix : ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, ∀ i c d, g (D.s i c d) = D.s i c d :=
      eventually_all.2 fun i => eventually_all.2 fun c => eventually_all.2 fun d =>
        (stabilizer_isOpen_of_isIntegral (K := ℚ_[ℓ]) (D.s i c d)).mem_nhds (one_mem _)
    filter_upwards [fix, eventually_all.2 near, ReciprocityAllWeights.LocalGlobalCompatibility.eventually_mem F e] with g fix near mem
    obtain ⟨s, hs⟩ := (ReciprocityAllWeights.LocalGlobalCompatibility.range_inclusion F).ge mem
    have along (z : CharactersWithLocalConditions.Qb) : e (s z) = g (e z) := (congrArg e (AlgEquiv.congr_fun hs z)).trans (FontaineMazurTheory.Local.Periods.restrict_apply e g z)
    refine ⟨s, along, fun t => ?_⟩
    rw [hy t]
    generalize q.symm t = u
    obtain ⟨i, j⟩ := u
    obtain ⟨s', along', act⟩ := near i
    obtain rfl : s = s' := AlgEquiv.ext fun z => e.injective ((along z).trans (along' z).symm)
    dsimp only
    rw [map_mulVec g (fix i), mulVec_mulVec, ← Matrix.map_mul, (h s i).2, Matrix.map_mul, ← mulVec_mulVec, act j, mulVec_smul]

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters in
set_option synthInstance.maxHeartbeats 200000 in
theorem st_exists : St_exists := by
  intro F _ i ℓ prime r ρ g v
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  have cont : Continuous (ρ.comp i.autCongr.toMonoidHom) := g.continuous.comp (Character.Euler.continuous_autCongr i)
  have dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ (ρ.comp i.autCongr.toMonoidHom) := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := g.deRham.coefficientsIn (e.comp i.symm.toRingEquiv.toRingHom) φ v
    exact ⟨f, mem, fun g s k => eq g _ fun x => by simpa using k (i.symm x)⟩
  generalize ρ.comp i.autCongr.toMonoidHom = R at cont dR
  by_cases mem : (ℓ : 𝓞 F) ∈ v.asIdeal
  · have : Finite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal F) := Subgroup.quotient_finite_of_isOpen _ F.fixingSubgroup_isOpen
    have := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal F)
    have := Classical.decEq (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal F)
    have hM := ReciprocityAllWeights.LocalGlobalCompatibility.isExtended_matrixOf R
    have a : AtEll.IsAdmissible hM.induced := fun y z => Above.entry_mem (f := (matrixOf R · y.2 z.2)) cont dR
      (fun g => congrFun₂ (ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_apply R g) _ _) (fun g no => congrFun₂ (hM.zero g (ReciprocityAllWeights.LocalGlobalCompatibility.range_inclusion F ▸ no)) _ _)
      y.1.out⁻¹ z.1.out
    refine (exists_isFontaine (WeilDeligneTheory.ptV F v) ?_ a (hM.onto_mul_into 1) (fun g m => hM.onto_mul_induced m) fun g m => ?_).imp
      fun V hV => .inr ⟨mem, hV⟩
    · exact map_natCast (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb) ℓ ▸ (WeilDeligneTheory.ptV F v).ov.ge mem
    · have := hM.induced_mul_into (x := 1) (g := g)
      rw [inv_one, one_mul, mul_one] at this
      exact this m
  · exact (exists_isWeilDeligne_of_ne_residueChar (v := v) cont fun k => mem ((Completion.natCast_mem_iff v ℓ).2 k.dvd)).imp fun V hV => .inl ⟨mem, hV⟩

end MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums
