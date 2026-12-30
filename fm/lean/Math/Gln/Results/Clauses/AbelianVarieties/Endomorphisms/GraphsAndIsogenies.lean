import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

namespace MGraph
variable {K : Type} [Field K]

theorem isReduced (A : AbelianVariety K) : IsReduced A.X.left :=
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  inferInstance

theorem isMonHom_mul {A B : AbelianVariety K} (x y : A.X ⟶ B.X) [IsMonHom x] [IsMonHom y] : IsMonHom (x * y) :=
  haveI := isCommMonObj_of_isProper_of_geometricallyIntegral B.X
  inferInstanceAs (IsMonHom (CartesianMonoidalCategory.lift x y ≫ μ[B.X]))

theorem isMonHom_id_pow (A : AbelianVariety K) (m : ℕ) : IsMonHom (𝟙 A.X ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact inferInstanceAs (IsMonHom (CartesianMonoidalCategory.toUnit A.X ≫ η[A.X]))
  | succ m ih => rw [pow_succ]; exact isMonHom_mul _ _

theorem cancel {A B C : AbelianVariety K} (φ : B.X ⟶ A.X) [Surjective φ.left] (ξ ξ' : A.X ⟶ C.X) (h : φ ≫ ξ = φ ≫ ξ') : ξ = ξ' :=
  haveI := isReduced A
  Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated C.X.hom (by rw [Over.w, Over.w]) φ.left (congrArg (·.left) h))

theorem finite_points {L : Type} [Field L] [Algebra K L] {Z : Scheme.{0}} (s : Z ⟶ Spec (.of K)) [IsFinite s] :
    Finite {t : Spec (.of L) ⟶ Z // t ≫ s = Spec.map (CommRingCat.ofHom (algebraMap K L))} := by
  have : IsAffine Z := isAffine_of_isAffineHom s
  obtain ⟨a, ha⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ s)
  have hf : a.hom.Finite := (IsFinite.SpecMap_iff a).1 (ha ▸ inferInstance)
  let _ : Algebra K Γ(Z, ⊤) := a.hom.toAlgebra
  have : Module.Finite K Γ(Z, ⊤) := hf
  have key : ∀ t : {t : Spec (.of L) ⟶ Z // t ≫ s = Spec.map (CommRingCat.ofHom (algebraMap K L))},
      a ≫ Spec.preimage (t.1 ≫ Z.isoSpec.hom) = CommRingCat.ofHom (algebraMap K L) := fun t => Spec.map_injective <| by
    rw [Spec.map_comp, Spec.map_preimage, ha, Category.assoc, Iso.hom_inv_id_assoc, t.2]
  refine Finite.of_injective (β := Γ(Z, ⊤) →ₐ[K] L)
    (fun t => ⟨(Spec.preimage (t.1 ≫ Z.isoSpec.hom)).hom, fun x => congrArg (fun u : CommRingCat.of K ⟶ CommRingCat.of L => u.hom x) (key t)⟩) fun t t' e => ?_
  have e1 : Spec.preimage (t.1 ≫ Z.isoSpec.hom) = Spec.preimage (t'.1 ≫ Z.isoSpec.hom) := CommRingCat.hom_ext (congrArg AlgHom.toRingHom e)
  have e2 := congrArg Spec.map e1
  rw [Spec.map_preimage, Spec.map_preimage, cancel_mono] at e2
  exact Subtype.ext e2

theorem finite_ker {A B : AbelianVariety K} (φ : A.X ⟶ B.X) [IsFinite φ.left] : Finite {y : A.BarPt // y ≫ φ = 1} := by
  have : IsFinite (AbelianVariety.kerStr φ) := MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_hasPullback _ _) ‹_›
  have := finite_points (L := AlgebraicClosure K) (AbelianVariety.kerStr φ)
  let g : specAlong (algebraMap K (AlgebraicClosure K)) ⟶ Over.mk (𝟙 (Spec (.of K))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) (Category.comp_id _)
  have hw : ∀ y : {y : A.BarPt // y ≫ φ = 1}, y.1.left ≫ φ.left = g.left ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left := fun y =>
    congrArg (·.left) (y.2.trans (MonObj.comp_one g).symm)
  refine Finite.of_injective (β := {t : Spec (.of (AlgebraicClosure K)) ⟶ _ // t ≫ AbelianVariety.kerStr φ = Spec.map (CommRingCat.ofHom (algebraMap K _))})
    (fun y => ⟨pullback.lift _ _ (hw y), pullback.lift_snd _ _ _⟩) fun y y' e => Subtype.ext (Over.OverMorphism.ext ?_)
  exact ((pullback.lift_fst _ _ (hw y)).symm.trans (congrArg (·.1 ≫ pullback.fst _ _) e)).trans (pullback.lift_fst _ _ (hw y'))
end MGraph

theorem torsion (h₁ : St_torsion_dense) (h₂ : St_base_change) (h₃ : St_base_hom) (h₄ : St_conjugate) (h₅ : St_product) : St_torsion := by
  intro K _ _ A B ℓ φ hℓ hφ hy
  obtain ⟨A', pr, hA, -⟩ := h₂.1 K (AlgebraicClosure K) (algebraMap K _) A.X
  obtain ⟨B', qr, hB, -⟩ := h₂.1 K (AlgebraicClosure K) (algebraMap K _) B.X
  obtain ⟨hp, hu, hr⟩ := h₃ _ _ _ A.X B.X A'.X B'.X pr qr hA hB
  obtain ⟨e, he⟩ := hp _ (algebraMap (AlgebraicClosure K) (AlgebraicClosure K))
  obtain ⟨e', he'⟩ := (h₃ _ _ _ B.X B.X B'.X B'.X qr qr hB hB).1 _ (algebraMap (AlgebraicClosure K) (AlgebraicClosure K))
  obtain ⟨φ', hφ', -⟩ := hu φ
  obtain ⟨o, ho, -⟩ := hu 1
  obtain rfl := (hr 1 o ho).2.1 rfl
  obtain ⟨C, i, j, p, q, hi, hj, hp, hq, ip, jq, -⟩ := h₅ _ A' B'
  have h0 : ∀ y : A'.Pt, (∃ m : ℕ, y ^ ℓ ^ m = 1) → y ≫ φ' = 1 := fun y ⟨m, hm⟩ => e'.injective <| by
    rw [map_one, ← hy (e y) ⟨m, (map_pow e y _).symm.trans ((congrArg e hm).trans (map_one e))⟩]
    refine Over.OverMorphism.ext ((he' _).trans ?_)
    change (y.left ≫ φ'.left) ≫ qr = (e y).left ≫ φ.left
    rw [he, Category.assoc, Category.assoc, hφ']
  have h1 : p ≫ φ' ≫ j = 1 := h₁ _ C ℓ _ _ hℓ (Nat.cast_ne_zero.2 hℓ.ne_zero) fun y ⟨m, hm⟩ => by
    rw [MonObj.comp_one, ← Category.assoc, ← Category.assoc, h0 (y ≫ p) ⟨m, by rw [← MonObj.pow_comp, hm, MonObj.one_comp]⟩, MonObj.one_comp]
  have h2 : φ' = 1 := by
    have := congrArg (fun z => i ≫ z ≫ q) h1
    simp only [Category.assoc, jq, Category.comp_id, MonObj.one_comp, MonObj.comp_one] at this
    rwa [← Category.assoc, ip, Category.id_comp] at this
  have := (h₄ K _ A A' pr hA).1
  exact Over.OverMorphism.ext ((cancel_epi pr).1 (hφ'.symm.trans (h2 ▸ ho)))

theorem graph (h₁ : St_image) (h₂ : St_injective_closed) (h₃ : St_product) (h₄ : St_lift_point) : St_graph := by
  intro K _ _ A B C φ β hφ hβ hs
  refine ⟨MGraph.cancel φ, fun hk => ?_⟩
  obtain ⟨P, i, j, p, q, hi, hj, hp, hq, ip, jq, iq, jp, -⟩ := h₃ K A C
  obtain ⟨I, u, w, hu, hw, su, cw, e⟩ := h₁ K B P ((φ ≫ i) * (β ≫ j)) (MGraph.isMonHom_mul _ _)
  have e1 : u ≫ w ≫ p = φ := by
    rw [← Category.assoc, e, MonObj.mul_comp, Category.assoc, Category.assoc, ip, jp, MonObj.comp_one, Category.comp_id, _root_.mul_one]
  have e2 : u ≫ w ≫ q = β := by
    rw [← Category.assoc, e, MonObj.mul_comp, Category.assoc, Category.assoc, iq, jq, MonObj.comp_one, Category.comp_id, _root_.one_mul]
  have hl : LocallyOfFiniteType u.left :=
    haveI : LocallyOfFiniteType (u.left ≫ I.X.hom) := by rw [Over.w]; infer_instance
    locallyOfFiniteType_of_comp u.left I.X.hom
  have : IsClosedImmersion (w ≫ p).left := h₂ K I A (w ≫ p) inferInstance fun y hy => by
    obtain ⟨x, rfl⟩ := h₄ K _ _ B.X I.X u su hl y
    rw [Category.assoc, e1] at hy
    have h1 : (x ≫ u) ≫ w = 1 ≫ w := by
      rw [Category.assoc, e, MonObj.comp_mul, ← Category.assoc, ← Category.assoc, hy, hk x hy, MonObj.one_comp, MonObj.one_comp, MonObj.one_comp, _root_.mul_one]
    exact Over.OverMorphism.ext ((cancel_mono w.left).1 (congrArg (·.left) h1))
  have : Surjective (w ≫ p).left :=
    haveI : Surjective (u.left ≫ (w ≫ p).left) := (congrArg (fun z : B.X ⟶ A.X => Surjective z.left) e1).mpr hs
    Surjective.of_comp u.left _
  have := MGraph.isReduced A
  have : IsIso ((Over.forget _).map (w ≫ p)) := isIso_of_isClosedImmersion_of_surjective (w ≫ p).left
  have : IsIso (w ≫ p) := isIso_of_reflects_iso _ (Over.forget _)
  have : IsMonHom (inv (w ≫ p)) := inferInstanceAs (IsMonHom (asIso (w ≫ p)).inv)
  refine ⟨inv (w ≫ p) ≫ w ≫ q, inferInstance, ?_⟩
  rw [← e1, Category.assoc, IsIso.hom_inv_id_assoc, e2]

theorem simple_isogeny (h₁ : St_kernel) (h₂ : St_image) (h₃ : St_finite_hom) : St_simple_isogeny := by
  intro K _ _ A B φ hA hB hφ h1
  constructor
  · obtain ⟨C, j, hj, cj, e, hf, -⟩ := h₁ K A B φ hφ
    rcases hA.2 C j hj cj with h | h
    · exact h₃ K A B φ hφ (hf h)
    · exact absurd ((cancel_epi j).1 (e.trans (MonObj.comp_one j).symm)) h1
  · obtain ⟨I, q, i, -, hi, sq, ci, e⟩ := h₂ K A B φ hφ
    rcases hB.2 I i hi ci with h | h
    · exact absurd (by rw [← e, h, MonObj.comp_one]) h1
    · have : IsIso i.left := inferInstanceAs (IsIso ((Over.forget _).map i))
      rw [← e]
      exact inferInstanceAs (Surjective (q.left ≫ i.left))

theorem quasi_inverse (h₁ : St_graph) : St_quasi_inverse := by
  intro K _ _ A B φ hφ hf hs
  let H := (IsMonHom.monoidHom φ (specAlong (algebraMap K (AlgebraicClosure K)))).ker
  have : Finite H := MGraph.finite_ker φ
  obtain ⟨ψ, hψ, e⟩ := (h₁ K B A A φ (𝟙 A.X ^ Nat.card H) hφ (MGraph.isMonHom_id_pow A _) hs).2 fun y hy => by
    rw [MonObj.comp_pow, Category.comp_id]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨y, hy⟩ : H)))
  refine ⟨ψ, Nat.card H, hψ, Nat.card_pos, e, (h₁ K B A B φ φ hφ hφ hs).1 _ _ ?_⟩
  rw [← Category.assoc, e, MonObj.pow_comp, MonObj.comp_pow, Category.id_comp, Category.comp_id]

end MainClauses.AbelianCuspForms
