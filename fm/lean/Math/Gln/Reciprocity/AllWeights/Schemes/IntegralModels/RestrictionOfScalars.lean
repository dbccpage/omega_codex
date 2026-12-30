import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace ProjectiveRestrictionOfScalars

variable {K F : Type} [CommRing K] [CommRing F] {n M : ℕ} {T : Scheme.{0}}

def double {B : Type} [CommRing B] (σ : Fin (M + 1) ≃ Fin (n + 1) ⊕ Fin (n + 1)) (b : B) (a : Fin (n + 1) → B) (l : Fin (M + 1)) : B :=
  Sum.elim a (fun i => b * a i) (σ l)

variable (σ : Fin (M + 1) ≃ Fin (n + 1) ⊕ Fin (n + 1))

theorem map_double {B C : Type} [CommRing B] [CommRing C] (φ : B →+* C) (b : B) (a : Fin (n + 1) → B) :
    (fun l => φ (double σ b a l)) = double σ (φ b) fun l => φ (a l) := by
  funext l
  unfold double
  cases σ l with
  | inl i => rfl
  | inr i => exact map_mul φ b (a i)

theorem scale_double {B : Type} [CommRing B] (u b : B) (a : Fin (n + 1) → B) :
    (fun l => u * double σ b a l) = double σ b fun l => u * a l := by
  funext l
  unfold double
  cases σ l with
  | inl i => rfl
  | inr i => exact mul_left_comm u b (a i)

theorem double_inl {B : Type} [CommRing B] (b : B) (a : Fin (n + 1) → B) (i : Fin (n + 1)) : double σ b a (σ.symm (.inl i)) = a i := by
  rw [double, Equiv.apply_symm_apply, Sum.elim_inl]

theorem double_inr {B : Type} [CommRing B] (b : B) (a : Fin (n + 1) → B) (i : Fin (n + 1)) : double σ b a (σ.symm (.inr i)) = b * a i := by
  rw [double, Equiv.apply_symm_apply, Sum.elim_inr]

theorem exists_double (β : F) (s : T ⟶ Space F n) (r : T ⟶ Spec (.of F)) (t : T ⟶ Spec (.of K)) :
    ∃ μ : T ⟶ Space K M, μ ≫ Space.π K M = t ∧ ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (n + 1) → B) (ρ : CommRingCat.of F ⟶ B),
      HasCoords (g ≫ s) a → g ≫ r = Spec.map ρ → HasCoords (g ≫ μ) (double σ (ρ.hom β) a) := by
  have step : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (n + 1) → B) (b : B), HasCoords (g ≫ s) a →
      ∃ h : Spec B ⟶ Space K M, HasCoords h (double σ b a) ∧ h ≫ Space.π K M = g ≫ t := by
    intro B g a b ha
    obtain ⟨i, hi⟩ := ha.unit
    exact exists_of_coords (g ≫ t) (i := σ.symm (.inl i)) (by rwa [double_inl])
  obtain ⟨μ, hμ⟩ := exists_glue (X := T) (Y := Space K M)
    (fun B g h => ∃ (a : Fin (n + 1) → B) (ρ : CommRingCat.of F ⟶ B), HasCoords (g ≫ s) a ∧ g ≫ r = Spec.map ρ ∧
      HasCoords h (double σ (ρ.hom β) a) ∧ h ≫ Space.π K M = g ≫ t)
    (by
      rintro B C φ g h ⟨a, ρ, h₁, h₀, h₂, h₃⟩
      refine ⟨fun l => φ.hom (a l), ρ ≫ φ, ?_, ?_, ?_, ?_⟩
      · rw [Category.assoc]; exact h₁.comp φ
      · rw [Category.assoc, h₀, Spec.map_comp]
      · have := h₂.comp φ
        rw [map_double] at this
        exact this
      · rw [Category.assoc, h₃, Category.assoc])
    (by
      rintro B g h h' ⟨a, ρ, h₁, h₀, h₂, h₃⟩ ⟨a', ρ', h₁', h₀', h₂', h₃'⟩
      obtain ⟨u, hu, e⟩ := h₁.exists_unit h₁'
      obtain rfl : a' = fun l => u * a l := funext e
      obtain rfl : ρ = ρ' := Spec.map_injective (h₀.symm.trans h₀')
      rw [← scale_double] at h₂'
      exact (h₂.scale hu).ext h₂' (h₃.trans h₃'.symm))
    (by
      intro x
      obtain ⟨B, j, a, hj, hx, ha⟩ := exists_coords_near s x
      obtain ⟨ρ, hρ⟩ := Spec.map_surjective (j ≫ r)
      obtain ⟨h, h₁, h₂⟩ := step B j a (ρ.hom β) ha
      exact ⟨B, j, h, hj, hx, a, ρ, ha, hρ.symm, h₁, h₂⟩)
  refine ⟨μ, ProjectiveSpaceGluing.ext_near fun x => ?_, fun B g a ρ ha hρ => ?_⟩
  · obtain ⟨B, j, a, hj, hx, ha⟩ := exists_coords_near s x
    obtain ⟨ρ, hρ⟩ := Spec.map_surjective (j ≫ r)
    obtain ⟨h, h₁, h₂⟩ := step B j a (ρ.hom β) ha
    refine ⟨B, j, hj, hx, ?_⟩
    rw [← Category.assoc, hμ B j h ⟨a, ρ, ha, hρ.symm, h₁, h₂⟩, h₂]
  · obtain ⟨h, h₁, h₂⟩ := step B g a (ρ.hom β) ha
    rw [hμ B g h ⟨a, ρ, ha, hρ, h₁, h₂⟩]
    exact h₁

theorem ringHom_ext [Algebra K F] {β : F} (gen : Algebra.adjoin K {β} = ⊤) {B : Type} [CommRing B] {ρ ρ' : F →+* B}
    (base : ∀ k, ρ (algebraMap K F k) = ρ' (algebraMap K F k)) (e : ρ β = ρ' β) : ρ = ρ' := by
  refine RingHom.ext fun x => ?_
  have hx : x ∈ Algebra.adjoin K {β} := gen ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx, e]
  | algebraMap k => exact base k
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem double_inj [Algebra K F] {β : F} (gen : Algebra.adjoin K {β} = ⊤) {s : T ⟶ Space F n} {μ : T ⟶ Space K M}
    (base : μ ≫ Space.π K M = (s ≫ Space.π F n) ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)))
    (hμ : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (n + 1) → B) (ρ : CommRingCat.of F ⟶ B),
      HasCoords (g ≫ s) a → g ≫ s ≫ Space.π F n = Spec.map ρ → HasCoords (g ≫ μ) (double σ (ρ.hom β) a))
    {Z : Scheme.{0}} {u v : Z ⟶ T} (huv : u ≫ μ = v ≫ μ) : u ≫ s = v ≫ s := by
  have key : ∀ (B : CommRingCat.{0}) (g g' : Spec B ⟶ T) (a a' : Fin (n + 1) → B), HasCoords (g ≫ s) a → HasCoords (g' ≫ s) a' →
      g ≫ μ = g' ≫ μ → g ≫ s = g' ≫ s := by
    intro B g g' a a' ha ha' e
    obtain ⟨ρ, hρ⟩ := Spec.map_surjective (g ≫ s ≫ Space.π F n)
    obtain ⟨ρ', hρ'⟩ := Spec.map_surjective (g' ≫ s ≫ Space.π F n)
    have h := hμ B g a ρ ha hρ.symm
    have h' := hμ B g' a' ρ' ha' hρ'.symm
    rw [← e] at h'
    obtain ⟨w, hw, H⟩ := h.exists_unit h'
    obtain rfl : a' = fun l => w * a l := funext fun i => by
      simpa only [double_inl] using H (σ.symm (.inl i))
    obtain ⟨i, hi⟩ := ha'.unit
    have eβ : ρ.hom β = ρ'.hom β := by
      have := H (σ.symm (.inr i))
      rw [double_inr, double_inr, mul_left_comm w] at this
      exact (hi.mul_right_cancel this).symm
    have eK : CommRingCat.ofHom (algebraMap K F) ≫ ρ = CommRingCat.ofHom (algebraMap K F) ≫ ρ' := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, hρ, hρ', Category.assoc g, Category.assoc g', ← base, ← Category.assoc g, e, Category.assoc g']
    obtain rfl : ρ = ρ' := CommRingCat.hom_ext
      (ringHom_ext gen (fun k => RingHom.congr_fun (congrArg CommRingCat.Hom.hom eK) k) eβ)
    exact (ha.scale hw).ext ha' (by rw [Category.assoc g, Category.assoc g', ← hρ, ← hρ'])
  refine ProjectiveSpaceGluing.ext_near fun x => ?_
  obtain ⟨B, j, a, hj, hx, ha⟩ := exists_coords_near (u ≫ s) x
  refine ⟨B, j, hj, hx, ProjectiveSpaceGluing.ext_near fun y => ?_⟩
  obtain ⟨C, k, a', hk, hy, ha'⟩ := exists_coords_near (j ≫ v ≫ s) y
  refine ⟨C, k, hk, hy, ?_⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective k
  have := key C (Spec.map φ ≫ j ≫ u) (Spec.map φ ≫ j ≫ v) _ a' (by simpa only [Category.assoc] using ha.comp φ)
    (by simpa only [Category.assoc] using ha') (by simp only [Category.assoc, huv])
  simpa only [Category.assoc] using this

end ProjectiveRestrictionOfScalars

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [FiniteDimensional K F]

theorem isVariety_restrict {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {d : ℕ} (h : IsVariety d f) :
    IsVariety d (f ≫ Spec.map (CommRingCat.ofHom (algebraMap K F))) := by
  have := h.isProper
  obtain ⟨smooth, n, e, closed, he⟩ := h
  replace he : e ≫ Space.π F n = f := he
  let σ : Fin (n + 1 + n + 1) ≃ Fin (n + 1) ⊕ Fin (n + 1) := (finSumFinEquiv (m := n + 1) (n := n + 1)).symm
  let pb := Field.powerBasisOfFiniteOfSeparable K F
  obtain ⟨μ, base, hμ⟩ := ProjectiveRestrictionOfScalars.exists_double σ pb.gen e f (f ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)))
  refine ⟨?_, _, μ, (IsClosedImmersion.iff_isProper_and_mono μ).2 ⟨?_, ⟨fun u v huv => ?_⟩⟩, base⟩
  · have : Algebra.FormallyEtale K F := Algebra.FormallyEtale.of_isSeparable K F
    have : Algebra.FinitePresentation K F := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have : Etale (Spec.map (CommRingCat.ofHom (algebraMap K F))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr {})
    exact smoothOfRelativeDimension_comp d 0 f _
  · have := Space.isProper K (n + 1 + n)
    have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K F))) :=
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
    have : IsProper (μ ≫ Space.π K _) := by
      rw [base]
      infer_instance
    exact IsProper.of_comp μ (Space.π K _)
  · rw [← he] at base hμ
    exact (cancel_mono e).mp (ProjectiveRestrictionOfScalars.double_inj σ pb.adjoin_gen_eq_top base hμ huv)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
