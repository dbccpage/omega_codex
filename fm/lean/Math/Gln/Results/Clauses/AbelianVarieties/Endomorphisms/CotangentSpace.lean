import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

namespace OriginCotangentSpace

section algebra
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (ε : A →ₐ[R] R)

def Leibniz {M : Type} [AddCommGroup M] [Module R M] (D : A →ₗ[R] M) : Prop := ∀ a b, D (a * b) = ε a • D b + ε b • D a

def Universal {Ω : Type} [AddCommGroup Ω] [Module R Ω] (d : A →ₗ[R] Ω) : Prop := Leibniz ε d ∧ Submodule.span R (Set.range d) = ⊤ ∧
  ∀ (S : Type) [CommRing S] [Algebra R S] (D : A →ₗ[R] S), Leibniz ε D → ∃ l : Ω →ₗ[R] S, ∀ a, l (d a) = D a

theorem Leibniz.one {M : Type} [AddCommGroup M] [Module R M] {D : A →ₗ[R] M} (h : Leibniz ε D) : D 1 = 0 := by
  have := h 1 1
  simpa using this

theorem exists_universal : ∃ (Ω : Type) (_ : AddCommGroup Ω) (_ : Module R Ω) (d : A →ₗ[R] Ω), Universal ε d := by
  let N : Submodule R A := Submodule.span R {x | ∃ a b, x = a * b - (ε a • b + ε b • a)}
  refine ⟨A ⧸ N, inferInstance, inferInstance, N.mkQ, fun a b => ?_, ?_, fun S _ _ D hD => ?_⟩
  · rw [← map_smul, ← map_smul, ← map_add, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨a, b, rfl⟩
  · rw [N.mkQ_surjective.range_eq, Submodule.span_univ]
  · refine ⟨N.liftQ D (Submodule.span_le.2 ?_), fun a => rfl⟩
    rintro _ ⟨a, b, rfl⟩
    simp [hD a b]

theorem universal_of_basis {g : ℕ} (b : Module.Basis (Fin g) A Ω[A⁄R]) : ∃ d : A →ₗ[R] (Fin g → R), Universal ε d := by
  let π : Ω[A⁄R] →+ (Fin g → R) :=
    { toFun := fun w i => ε (b.repr w i)
      map_zero' := by ext i; simp
      map_add' := fun w w' => by ext i; simp }
  have hπ : ∀ (a : A) w, π (a • w) = ε a • π w := fun a w => by ext i; simp [π]
  let d : A →ₗ[R] (Fin g → R) :=
    { toFun := fun a => π (KaehlerDifferential.D R A a)
      map_add' := fun a a' => by rw [map_add, map_add]
      map_smul' := fun r a => by
        rw [Derivation.map_smul, ← algebraMap_smul A r, hπ]; simp }
  have hd : ∀ a, d a = π (KaehlerDifferential.D R A a) := fun _ => rfl
  refine ⟨d, fun a a' => ?_, ?_, fun S _ _ D hD => ?_⟩
  · rw [hd, hd, hd, Derivation.leibniz, map_add, hπ, hπ]
  · have h : ∀ w, π w ∈ Submodule.span R (Set.range d) := fun w => by
      have hw : w ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hw using Submodule.span_induction with
      | mem x hx => obtain ⟨a, rfl⟩ := hx; exact Submodule.subset_span ⟨a, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx => rw [hπ]; exact Submodule.smul_mem _ _ hx
    rw [eq_top_iff]
    intro v _
    have : v = π (b.equivFun.symm fun i => algebraMap R A (v i)) := by
      ext i
      change _ = ε (b.equivFun (b.equivFun.symm _) i)
      rw [LinearEquiv.apply_symm_apply, AlgHom.commutes]; rfl
    rw [this]; exact h _
  · let : Module A S := Module.compHom S ε.toRingHom
    have hs : ∀ (a : A) (s : S), a • s = ε a • s := fun _ _ => rfl
    have : IsScalarTower R A S := ⟨fun r a s => by rw [hs, hs, map_smul, smul_assoc]⟩
    let D' : Derivation R A S := Derivation.mk' D fun a a' => by rw [hs, hs]; exact hD a a'
    refine ⟨Fintype.linearCombination R fun i => D'.liftKaehlerDifferential (b i), fun a => ?_⟩
    have h1 : D a = D'.liftKaehlerDifferential (KaehlerDifferential.D R A a) := (D'.liftKaehlerDifferential_comp_D a).symm
    rw [h1, Fintype.linearCombination_apply]
    conv_rhs => rw [← b.sum_repr (KaehlerDifferential.D R A a), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hs]; rfl

def toDual {S : Type} [CommRing S] [Algebra R S] (D : A →ₗ[R] S) (h : Leibniz ε D) : A →+* DualNumber S where
  toFun a := TrivSqZeroExt.inl (algebraMap R S (ε a)) + TrivSqZeroExt.inr (D a)
  map_one' := by ext <;> simp [h.one]
  map_mul' a b := by
    ext
    · simp
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, zero_add, add_zero, h a b, Algebra.smul_def]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

theorem toDual_fst {S : Type} [CommRing S] [Algebra R S] (D : A →ₗ[R] S) (h : Leibniz ε D) (a : A) : (toDual ε D h a).fst = algebraMap R S (ε a) := by
  simp [toDual]
theorem toDual_snd {S : Type} [CommRing S] [Algebra R S] (D : A →ₗ[R] S) (h : Leibniz ε D) (a : A) : (toDual ε D h a).snd = D a := by
  simp [toDual]

theorem toDual_comp {S : Type} [CommRing S] [Algebra R S] (D : A →ₗ[R] S) (h : Leibniz ε D) :
    (toDual ε D h).comp (algebraMap R A) = algebraMap R (DualNumber S) := by
  refine RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_
  · rw [RingHom.comp_apply, toDual_fst, AlgHom.commutes]; rfl
  · rw [RingHom.comp_apply, toDual_snd, Algebra.algebraMap_eq_smul_one, map_smul, h.one, smul_zero]; rfl

theorem exists_toDual {S : Type} [CommRing S] [Algebra R S] (ψ : A →+* DualNumber S) (h₁ : ψ.comp (algebraMap R A) = algebraMap R (DualNumber S))
    (h₂ : ∀ a, (ψ a).fst = algebraMap R S (ε a)) : ∃ (D : A →ₗ[R] S) (h : Leibniz ε D), toDual ε D h = ψ := by
  let ψ' : A →ₐ[R] DualNumber S := ⟨ψ, fun r => DFunLike.congr_fun h₁ r⟩
  let D : A →ₗ[R] S :=
    { toFun := fun a => (ψ a).snd
      map_add' := fun a b => by simp
      map_smul' := fun r a => by
        have : ψ (r • a) = r • ψ a := map_smul ψ' r a
        rw [this]; simp }
  refine ⟨D, fun a b => ?_, RingHom.ext fun a => TrivSqZeroExt.ext ((toDual_fst ε _ _ a).trans (h₂ a).symm) (toDual_snd ε _ _ a)⟩
  change (ψ (a * b)).snd = ε a • (ψ b).snd + ε b • (ψ a).snd
  rw [map_mul, DualNumber.snd_mul, h₂, h₂, Algebra.smul_def, Algebra.smul_def, mul_comm (ψ a).snd]

theorem Leibniz.comp {Ω S : Type} [AddCommGroup Ω] [Module R Ω] [AddCommGroup S] [Module R S] {d : A →ₗ[R] Ω} (h : Leibniz ε d) (l : Ω →ₗ[R] S) :
    Leibniz ε (l ∘ₗ d) := fun a b => by simp [h a b]

end algebra

theorem surjective_fst (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    Function.Surjective (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R S S).toRingHom)) := by
  intro p
  refine ⟨PrimeSpectrum.comap (algebraMap S (DualNumber S)) p, PrimeSpectrum.ext (Ideal.ext fun x => ?_)⟩
  change algebraMap S (DualNumber S) x.fst ∈ (p : PrimeSpectrum (DualNumber S)).asIdeal ↔ x ∈ (p : PrimeSpectrum (DualNumber S)).asIdeal
  have hn : (TrivSqZeroExt.inr x.snd : DualNumber S) ∈ (p : PrimeSpectrum (DualNumber S)).asIdeal :=
    (p : PrimeSpectrum (DualNumber S)).isPrime.mem_of_pow_mem 2 (by rw [pow_two, TrivSqZeroExt.inr_mul_inr]; exact zero_mem _)
  conv_rhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x]
  exact (Ideal.add_mem_iff_left _ hn).symm

section scheme
variable {R : Type} [CommRing R] (X : Over (Spec (.of R))) [GrpObj X]

abbrev origin : Spec (.of R) ⟶ X.left := (1 : specAlongRingHom (RingHom.id R) ⟶ X).left

theorem one_left {S : Type} [CommRing S] (f : R →+* S) : (1 : specAlongRingHom f ⟶ X).left = Spec.map (CommRingCat.ofHom f) ≫ origin X := by
  let t : specAlongRingHom f ⟶ specAlongRingHom (RingHom.id R) := Over.homMk (Spec.map (CommRingCat.ofHom f)) (by simp)
  have : t ≫ (1 : specAlongRingHom (RingHom.id R) ⟶ X) = 1 := MonObj.comp_one t
  rw [← this]; rfl

variable {A : Type} [CommRing A] [Algebra R A] (j : Spec (.of A) ⟶ X.left) [IsOpenImmersion j]

theorem exists_augmentation [IsLocalRing R] (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hx : origin X (IsLocalRing.closedPoint R) ∈ Set.range j) : ∃ ε : A →ₐ[R] R, Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ j = origin X := by
  have hr : Set.range (origin X) ⊆ Set.range j := by
    have h : origin X ⁻¹ᵁ j.opensRange = ⊤ := (IsLocalRing.closed_point_mem_iff (R := R)).1 hx
    rintro _ ⟨p, rfl⟩
    have : p ∈ origin X ⁻¹ᵁ j.opensRange := by rw [h]; trivial
    exact this
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift j (origin X) hr)
  have h₁ : Spec.map φ ≫ j = origin X := by rw [hφ, IsOpenImmersion.lift_fac]
  have h₂ : CommRingCat.ofHom (algebraMap R A) ≫ φ = CommRingCat.ofHom (RingHom.id R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hj, ← Category.assoc, h₁]
    exact Over.w (1 : specAlongRingHom (RingHom.id R) ⟶ X)
  exact ⟨⟨φ.hom, fun r => congr(($h₂).hom r)⟩, h₁⟩

theorem lieData_of_universal (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R A))) (ε : A →ₐ[R] R)
    (hε : Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ j = origin X) {Ω : Type} [AddCommGroup Ω] [Module R Ω] (d : A →ₗ[R] Ω) (hd : Universal ε d) :
    Nonempty (LieData X Ω) := by
  have key : ∀ {S : Type} [CommRing S] (φ ψ : A →+* S), Spec.map (CommRingCat.ofHom φ) ≫ j = Spec.map (CommRingCat.ofHom ψ) ≫ j → φ = ψ :=
    fun φ ψ h => congr(($(Spec.map_injective ((cancel_mono j).1 h))).hom)
  have one : ∀ (S : Type) [CommRing S] [Algebra R S],
      (1 : specAlongRingHom (algebraMap R S) ⟶ X).left = Spec.map (CommRingCat.ofHom ((algebraMap R S).comp ε.toRingHom)) ≫ j := fun S _ _ => by
    rw [one_left, ← hε, ← Category.assoc, ← Spec.map_comp]; rfl
  refine ⟨{
    i := fun S _ _ l => Over.homMk (Spec.map (CommRingCat.ofHom (toDual ε (l ∘ₗ d) (hd.1.comp ε l))) ≫ j) ?_
    inj := fun S _ _ l l' h => ?_
    range := fun S _ _ y => ⟨?_, fun h => ?_⟩
    natural := fun S S' _ _ _ _ h a c hh l l' hl => ?_ }⟩
  · change (_ ≫ j) ≫ X.hom = Spec.map _
    rw [Category.assoc, hj, ← Spec.map_comp, ← CommRingCat.ofHom_comp, toDual_comp]
  · have h' := key _ _ congr(($h).left)
    refine LinearMap.ext_on_range hd.2.1 fun a => ?_
    exact (toDual_snd ε _ _ a).symm.trans ((congr(($h' a).snd) :).trans (toDual_snd ε _ _ a))
  · rintro ⟨l, rfl⟩
    rw [one]
    change Spec.map _ ≫ Spec.map _ ≫ j = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    exact RingHom.ext fun a => toDual_fst ε _ (hd.1.comp ε l) a
  · rw [one] at h
    have hr : Set.range y.left ⊆ Set.range j := by
      rintro _ ⟨p, rfl⟩
      obtain ⟨q, rfl⟩ := surjective_fst R S p
      exact ⟨_, congr($(h.symm) q)⟩
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift j y.left hr)
    have h₁ : Spec.map φ ≫ j = y.left := by rw [hφ, IsOpenImmersion.lift_fac]
    have h₂ : CommRingCat.ofHom (algebraMap R A) ≫ φ = CommRingCat.ofHom (algebraMap R (DualNumber S)) := by
      apply Spec.map_injective
      rw [Spec.map_comp, ← hj, ← Category.assoc, h₁]
      exact Over.w y
    have h₃ : (TrivSqZeroExt.fstHom R S S).toRingHom.comp φ.hom = (algebraMap R S).comp ε.toRingHom := key _ _ (by
      rw [← h, ← h₁, ← Category.assoc, ← Spec.map_comp]; rfl)
    obtain ⟨D, hD, e⟩ := exists_toDual ε φ.hom congr(($h₂).hom) fun a => DFunLike.congr_fun h₃ a
    obtain ⟨l, hl⟩ := hd.2.2 S D hD
    obtain rfl : l ∘ₗ d = D := LinearMap.ext hl
    refine ⟨l, Over.OverMorphism.ext ?_⟩
    change Spec.map _ ≫ j = y.left
    rw [e, ← h₁]; rfl
  · change Spec.map _ ≫ j = Spec.map _ ≫ Spec.map _ ≫ j
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_
    · rw [RingHom.comp_apply, (hh _).1, toDual_fst, toDual_fst, AlgHom.commutes]
    · rw [RingHom.comp_apply, (hh _).2, toDual_snd, toDual_snd]; exact hl _

end scheme
end OriginCotangentSpace
open OriginCotangentSpace

theorem cotangent : St_cotangent := by
  intro R _ _ X _
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, -⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (origin X (IsLocalRing.closedPoint R))) isOpen_univ
  replace hV : IsAffineOpen V := hV
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hV.fromSpec ≫ X.hom)
  let : Algebra R Γ(X.left, V) := φ.hom.toAlgebra
  obtain ⟨ε, hε⟩ := exists_augmentation X (A := Γ(X.left, V)) hV.fromSpec hφ.symm (by rw [hV.range_fromSpec]; exact hx)
  obtain ⟨Ω, _, _, d, hd⟩ := exists_universal ε
  exact ⟨Ω, _, _, lieData_of_universal X (A := Γ(X.left, V)) hV.fromSpec hφ.symm ε hε d hd⟩

theorem lie_free : St_lie_free := by
  intro R _ _ X _ g hg
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ := hg.exists_isStandardSmoothOfRelativeDimension (origin X (IsLocalRing.closedPoint R))
  obtain rfl : U = ⊤ := by
    refine (IsLocalRing.closed_point_mem_iff (R := R)).1 ?_
    have h : origin X ≫ X.hom = 𝟙 _ := (Over.w (1 : specAlongRingHom (RingHom.id R) ⟶ X)).trans (Spec.map_id _)
    have h' : X.hom (origin X (IsLocalRing.closedPoint R)) = IsLocalRing.closedPoint R := congr($h (IsLocalRing.closedPoint R))
    have := e hx
    rw [← h']; exact this
  let φ : CommRingCat.of R ⟶ Γ(X.left, V) := (Scheme.ΓSpecIso (.of R)).inv ≫ X.hom.appLE ⊤ V e
  have hφ : hV.fromSpec ≫ X.hom = Spec.map φ := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec X.hom hU hV e, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  have hs' : φ.hom.IsStandardSmoothOfRelativeDimension g :=
    hs.comp (.equiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv)
  let : Algebra R Γ(X.left, V) := φ.hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension g R Γ(X.left, V) := hs'.toAlgebra
  have : Algebra.IsStandardSmooth R Γ(X.left, V) := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth g
  obtain ⟨ε, hε⟩ := exists_augmentation X (A := Γ(X.left, V)) hV.fromSpec hφ (by rw [hV.range_fromSpec]; exact hx)
  have : Nontrivial Γ(X.left, V) := ε.toRingHom.domain_nontrivial
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := Γ(X.left, V)) g
  have : Module.Finite Γ(X.left, V) Ω[Γ(X.left, V)⁄R] := Module.finite_of_rank_eq_nat hr
  obtain ⟨d, hd⟩ := universal_of_basis ε (Module.finBasisOfFinrankEq _ _ (Module.finrank_eq_of_rank_eq hr))
  exact lieData_of_universal X (A := Γ(X.left, V)) hV.fromSpec hφ ε hε d hd

end MainClauses.AbelianCuspForms
