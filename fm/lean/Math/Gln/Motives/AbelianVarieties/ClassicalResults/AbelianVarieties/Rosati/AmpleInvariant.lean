import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingDefs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.Polarisation

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory MonoidalCategory AlgebraicGeometry MainClauses.AbelianCuspForms MainClauses.AbelianCuspForms.FiniteExtensionDescent

theorem exists_norm {G M : Type*} [Group G] [CommMonoid M] (φ : G → M →* M) (H : Subgroup G) [H.FiniteIndex] (x : M)
    (mul : ∀ σ τ, φ σ (φ τ x) = φ (σ * τ) x) (fix : ∀ σ ∈ H, φ σ x = x) (P : M → Prop)
    (hP : ∀ a b, P a → P b → P (a * b)) (hx : ∀ σ, P (φ σ x)) : ∃ y, P y ∧ ∀ σ, φ σ y = y := by
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  have key : ∀ g : G, φ (g : G ⧸ H).out x = φ g x := fun g => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H g
    rw [e, ← mul, fix _ h.2]
  refine ⟨∏ q : G ⧸ H, φ q.out x, Finset.prod_induction_nonempty _ P hP ⟨(1 : G), Finset.mem_univ _⟩ fun q _ => hx _,
    fun σ => ?_⟩
  rw [map_prod]
  refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun q => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [key, mul, ← key]
  rfl

theorem exists_fixing_module {K : Type} [Field K] [CharZero K] (A : AbelianVariety K)
    (B : AbelianVariety (AlgebraicClosure K)) (pr : B.X.left ⟶ A.X.left) (hB : IsBaseChange (algebraMap _ _) A.X B.X pr)
    (𝓛 : B.X.left.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∃ H : Subgroup (GaloisGroup K), H.FiniteIndex ∧ ∀ σ ∈ H, ∀ s : B.X.left ⟶ B.X.left, s ≫ pr = pr →
      s ≫ B.X.hom = B.X.hom ≫ spec (σ : AlgebraicClosure K →+* AlgebraicClosure K) →
      Nonempty ((Scheme.Modules.pullback s).obj 𝓛 ≅ 𝓛) := by
  obtain ⟨F, hF, 𝓛F, -, h⟩ := Scheme.Modules.exists_intermediateField_isInvertible_nonempty_pullback_iso_of_isAlgebraic
    K (AlgebraicClosure K) A.X.hom ((Scheme.Modules.pullback hB.isPullback.isoPullback.inv).obj 𝓛) (h𝓛.pullback _)
  have : IsGalois K (AlgebraicClosure K) := {}
  refine ⟨F.fixingSubgroup, ⟨by rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩,
    fun σ hσ s hs hs' => ?_⟩
  obtain ⟨q, a1, a2⟩ := exists_stage (algebraMap K F) (algebraMap F (AlgebraicClosure K))
    (algebraMap K (AlgebraicClosure K)) (RingHom.ext fun _ => rfl) A.X.hom
  obtain ⟨e⟩ := h q a1 a2
  have hv : (σ : AlgebraicClosure K →+* AlgebraicClosure K).comp (algebraMap F (AlgebraicClosure K)) =
      algebraMap F (AlgebraicClosure K) :=
    RingHom.ext fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x.1 x.2
  have hc : s ≫ hB.isPullback.isoPullback.hom ≫ q = hB.isPullback.isoPullback.hom ≫ q :=
    twist_stage _ _ _ hv _ pr B.X.hom s (by rw [Category.assoc, a1, IsPullback.isoPullback_hom_fst])
      (by rw [Category.assoc, a2, ← Category.assoc, IsPullback.isoPullback_hom_snd]) hs hs'
  let j : (Scheme.Modules.pullback (hB.isPullback.isoPullback.hom ≫ q)).obj 𝓛F ≅ 𝓛 :=
    (compIso _ q _ rfl 𝓛F).symm ≪≫ (Scheme.Modules.pullback hB.isPullback.isoPullback.hom).mapIso e ≪≫
      cancelIso _ _ (Iso.hom_inv_id _) 𝓛
  exact ⟨(Scheme.Modules.pullback s).mapIso j.symm ≪≫ compIso s _ _ hc 𝓛F ≪≫ j⟩

theorem exists_conjugations {K L : Type} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{0}} {x : X ⟶ Spec (.of K)}
    {y : Y ⟶ Spec (.of L)} {pr : Y ⟶ X} (h : IsPullback pr y x (spec (algebraMap K L))) :
    ∃ c : (L ≃ₐ[K] L) → (Y ⟶ Y), (∀ σ, c σ ≫ pr = pr) ∧ (∀ σ, c σ ≫ y = y ≫ spec (σ : L →+* L)) ∧
      (∀ σ τ, c σ ≫ c τ = c (σ * τ)) ∧ ∀ σ, IsIso (c σ) := by
  have ex : ∀ σ : L ≃ₐ[K] L, ∃ s : Y ⟶ Y, s ≫ pr = pr ∧ s ≫ y = y ≫ spec (σ : L →+* L) := fun σ => by
    have hv : (σ : L →+* L).comp (algebraMap K L) = algebraMap K L := RingHom.ext fun a => σ.commutes a
    exact ⟨h.lift pr (y ≫ spec (σ : L →+* L))
      (by rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hv]; exact h.w),
      h.lift_fst _ _ _, h.lift_snd _ _ _⟩
  choose c c1 c2 using ex
  have mul : ∀ σ τ, c σ ≫ c τ = c (σ * τ) := fun σ τ => by
    apply h.hom_ext
    · rw [Category.assoc, c1, c1, c1]
    · rw [Category.assoc, c2, ← Category.assoc, c2, c2, Category.assoc, ← Spec.map_comp]
      rfl
  have one : c 1 = 𝟙 Y := by
    apply h.hom_ext
    · rw [c1, Category.id_comp]
    · rw [c2, Category.id_comp]
      exact (congrArg (y ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)
  exact ⟨c, c1, c2, mul, fun σ => ⟨c σ⁻¹, by rw [mul, mul_inv_cancel, one], by rw [mul, inv_mul_cancel, one]⟩⟩

theorem ampleInvariant (conj : StAmpleConj) : StAmpleInvariant := by
  intro K _ _ A B pr hB
  obtain ⟨𝓛, h𝓛, -⟩ := exists_symmetric B
  obtain ⟨H, _, hH⟩ := exists_fixing_module A B pr hB 𝓛 h𝓛.1
  obtain ⟨c, c1, c2, mul, iso⟩ := exists_conjugations hB.isPullback
  have hφ : ∀ (s : B.X.left ⟶ B.X.left) (𝓜 : B.X.left.Modules),
      Skeleton.monoidHom (Scheme.Modules.pullback s) (toSkeleton 𝓜) = toSkeleton ((Scheme.Modules.pullback s).obj 𝓜) :=
    fun s 𝓜 => Functor.mapSkeleton_obj_toSkeleton _ 𝓜
  obtain ⟨_, ⟨𝓜, h𝓜, rfl⟩, h⟩ := exists_norm (M := Skeleton B.X.left.Modules)
    (fun σ => Skeleton.monoidHom (Scheme.Modules.pullback (c σ))) H (toSkeleton 𝓛)
    (fun σ τ => by rw [hφ, hφ, hφ]; exact congr_toSkeleton_of_iso (compIso _ _ _ (mul σ τ) 𝓛))
    (fun σ hσ => by rw [hφ]; exact toSkeleton_eq_toSkeleton_iff.2 (hH σ hσ _ (c1 σ) (c2 σ)))
    (fun a => ∃ 𝓜, Ample B 𝓜 ∧ toSkeleton 𝓜 = a)
    (by
      rintro _ _ ⟨𝓜, h, rfl⟩ ⟨𝓝, h', rfl⟩
      exact ⟨𝓜 ⊗ 𝓝, ⟨h.1.tensor h'.1, h.2.tensor h'.2⟩, Skeleton.toSkeleton_tensorObj _ _⟩)
    (fun σ => ⟨_, conj _ σ.toRingEquiv B (c σ) 𝓛 (iso σ) (c2 σ) h𝓛, (hφ _ _).symm⟩)
  refine ⟨𝓜, h𝓜, fun σ s hs hs' => ?_⟩
  obtain rfl : s = c σ := hB.isPullback.hom_ext (hs.trans (c1 σ).symm) (hs'.trans (c2 σ).symm)
  exact toSkeleton_eq_toSkeleton_iff.1 ((hφ _ _).symm.trans (h σ))

end AbelianMotives.ClassicalResults₂.Rosati
