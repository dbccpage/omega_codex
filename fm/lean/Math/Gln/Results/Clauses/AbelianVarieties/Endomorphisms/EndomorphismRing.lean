import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory Polynomial

namespace EndomorphismRing
section
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C] {X Y : C} [GrpObj X] [GrpObj Y] [IsCommMonObj Y]

theorem isMonHom_one : IsMonHom (1 : X ⟶ Y) :=
  isMonHom_of_mul _ fun T x y => by simp only [MonObj.comp_one, _root_.mul_one]

theorem isMonHom_mul (φ ψ : X ⟶ Y) [IsMonHom φ] [IsMonHom ψ] : IsMonHom (φ * ψ) :=
  isMonHom_of_mul _ fun T x y => by
    simp only [MonObj.comp_mul, MonObj.mul_comp]
    exact mul_mul_mul_comm _ _ _ _

theorem isMonHom_zpow (φ : X ⟶ Y) [IsMonHom φ] (n : ℤ) : IsMonHom (φ ^ n) :=
  isMonHom_of_mul _ fun T x y => by
    simp only [GrpObj.comp_zpow, MonObj.mul_comp]
    exact mul_zpow _ _ _

variable (Y) in
def EndRing : Type _ := {φ : Y ⟶ Y // IsMonHom φ}

instance instIsMonHomValHom (φ : EndRing Y) : IsMonHom φ.1 := φ.2
instance : Add (EndRing Y) := ⟨fun φ ψ => ⟨φ.1 * ψ.1, isMonHom_mul _ _⟩⟩
instance : Mul (EndRing Y) := ⟨fun φ ψ => ⟨φ.1 ≫ ψ.1, inferInstance⟩⟩
instance : Neg (EndRing Y) := ⟨fun φ => ⟨φ.1⁻¹, inferInstance⟩⟩
instance : Zero (EndRing Y) := ⟨⟨1, isMonHom_one⟩⟩
instance : One (EndRing Y) := ⟨⟨𝟙 Y, inferInstance⟩⟩

instance : Ring (EndRing Y) :=
  Ring.ofMinimalAxioms (fun _ _ _ => Subtype.ext (_root_.mul_assoc _ _ _)) (fun _ => Subtype.ext (_root_.one_mul _)) (fun _ => Subtype.ext (inv_mul_cancel _))
    (fun _ _ _ => Subtype.ext (Category.assoc _ _ _)) (fun _ => Subtype.ext (Category.id_comp _)) (fun _ => Subtype.ext (Category.comp_id _))
    (fun _ _ _ => Subtype.ext (MonObj.comp_mul _ _ _)) (fun _ _ c => Subtype.ext (MonObj.mul_comp _ _ c.1))

theorem exists_ev (α : Y ⟶ Y) (hα : IsMonHom α) : ∃ ev : ℤ[X] → (Y ⟶ Y), ev 1 = 𝟙 Y ∧ ev Polynomial.X = α ∧
    ∀ F G, IsMonHom (ev F) ∧ ev (F + G) = ev F * ev G ∧ ev (F * G) = ev F ≫ ev G := by
  let a : EndRing Y := ⟨α, hα⟩
  refine ⟨fun F => (aeval a F).1, ?_, ?_, fun F G => ⟨(aeval a F).2, ?_, ?_⟩⟩
  · exact congrArg Subtype.val (map_one (aeval a : ℤ[X] →ₐ[ℤ] EndRing Y))
  · exact congrArg Subtype.val (aeval_X (R := ℤ) a)
  · exact congrArg Subtype.val (map_add (aeval a : ℤ[X] →ₐ[ℤ] EndRing Y) F G)
  · exact congrArg Subtype.val (map_mul (aeval a : ℤ[X] →ₐ[ℤ] EndRing Y) F G)
end

theorem finite_fibre {K : Type} [Field K] (A B : AbelianVariety K) (φ : A.X ⟶ B.X) [IsMonHom φ] [IsFinite (AbelianVariety.kerStr φ)] (a : A.X.left) :
    (φ.left ⁻¹' {φ.left a}).Finite := by
  let s := A.X.left.fromSpecResidueField a
  let T : Over (Spec (.of K)) := Over.mk (s ≫ A.X.hom)
  let s' : T ⟶ A.X := Over.homMk s rfl
  let e := (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left
  have he : e ≫ B.X.hom = 𝟙 _ := Over.w _
  let N : Over (Spec (.of K)) := Over.mk (pullback.snd (AbelianVariety.kerStr φ) T.hom ≫ T.hom)
  let n : N ⟶ T := Over.homMk (pullback.snd (AbelianVariety.kerStr φ) T.hom) rfl
  let k : N ⟶ A.X := Over.homMk (pullback.fst (AbelianVariety.kerStr φ) T.hom ≫ pullback.fst φ.left e) (by
    change (_ ≫ _) ≫ A.X.hom = _ ≫ T.hom
    rw [← pullback.condition, ← Over.w φ, Category.assoc, pullback.condition_assoc, he, Category.comp_id])
  let F : Over (Spec (.of K)) := Over.mk (pullback.fst φ.left (s ≫ φ.left) ≫ A.X.hom)
  let x : F ⟶ A.X := Over.homMk (pullback.fst φ.left (s ≫ φ.left)) rfl
  let t : F ⟶ T := Over.homMk (pullback.snd φ.left (s ≫ φ.left)) (by
    change _ ≫ s ≫ A.X.hom = _ ≫ A.X.hom
    rw [← Over.w φ, pullback.condition_assoc, Category.assoc])
  have h1 : x ≫ φ = (t ≫ s') ≫ φ := Over.OverMorphism.ext (pullback.condition.trans (Category.assoc _ _ _).symm)
  have h2 : (x / (t ≫ s')) ≫ φ = 1 := by rw [GrpObj.div_comp, h1, div_self']
  have h3 : (x / (t ≫ s')).left ≫ φ.left = F.hom ≫ e := by
    let c : F ⟶ Over.mk (𝟙 (Spec (.of K))) := Over.homMk F.hom (Category.comp_id _)
    exact congrArg (·.left) (h2.trans (MonObj.comp_one c).symm)
  let w₀ : F.left ⟶ N.left := pullback.lift (pullback.lift (x / (t ≫ s')).left F.hom h3) t.left ((pullback.lift_snd _ _ _).trans (Over.w t).symm)
  have hn : w₀ ≫ n.left = t.left := pullback.lift_snd _ _ _
  let w : F ⟶ N := Over.homMk w₀ (by rw [← Over.w n, ← Category.assoc, hn, Over.w])
  have h4 : w ≫ n = t := Over.OverMorphism.ext hn
  have h5 : w ≫ k = x / (t ≫ s') := Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _))
  have h6 : w ≫ (k * (n ≫ s')) = x := by rw [MonObj.comp_mul, h5, ← Category.assoc, h4, div_mul_cancel]
  have hN : Finite N.left := by
    have : IsFinite n.left := inferInstanceAs (IsFinite (pullback.snd (AbelianVariety.kerStr φ) T.hom))
    have hT : Finite T.left := inferInstanceAs (Finite (Spec (A.X.left.residueField a)))
    exact Set.finite_univ_iff.1 (n.left.finite_preimage Set.finite_univ)
  refine (Set.finite_range (k * (n ≫ s')).left).subset fun a' ha' => ?_
  have h7 : a' ∈ Set.range (pullback.fst φ.left (s ≫ φ.left)) := by
    rw [Scheme.Pullback.range_fst]
    refine ⟨IsLocalRing.closedPoint _, ?_⟩
    exact ((Scheme.Hom.comp_apply _ _ _).trans (congrArg φ.left (Scheme.fromSpecResidueField_apply a _))).trans (Eq.symm ha')
  obtain ⟨z, rfl⟩ := h7
  exact ⟨w.left z, (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun g : F ⟶ A.X => g.left z) h6)⟩
end EndomorphismRing

theorem end_ring : St_end_ring := fun _ _ _ _ _ _ _ =>
  ⟨fun _ x y => mul_comm x y, fun φ ψ _ _ => ⟨EndomorphismRing.isMonHom_mul φ ψ, EndomorphismRing.isMonHom_zpow φ⟩, EndomorphismRing.exists_ev⟩

theorem base_points : St_base_points := fun _ _ _ _ _ _ _ _ _ _ h T => h.points T _ rfl

theorem lift_point : St_lift_point := by
  intro K Ω _ _ _ f X Y q _ _ y
  let p : pullback q.left y.left ⟶ Spec (.of Ω) := pullback.snd q.left y.left
  have : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType (pullback.snd q.left y.left))
  have : Surjective p := inferInstanceAs (Surjective (pullback.snd q.left y.left))
  have : JacobsonSpace ↥(pullback q.left y.left) := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨z₀, -⟩ := p.surjective (IsLocalRing.closedPoint Ω)
  obtain ⟨z, -, hz⟩ := nonempty_inter_closedPoints (X := ↥(pullback q.left y.left)) ⟨z₀, Set.mem_univ _⟩ isClosed_univ.isLocallyClosed
  have h : (pointOfClosedPoint p z hz ≫ pullback.fst q.left y.left) ≫ q.left = y.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ y.left) (pointOfClosedPoint_comp p z hz)).trans (Category.id_comp _)
  refine ⟨Over.homMk (pointOfClosedPoint p z hz ≫ pullback.fst q.left y.left) ?_, Over.OverMorphism.ext h⟩
  rw [← Over.w q, ← Category.assoc, h, Over.w]

theorem finite_hom : St_finite_hom := by
  intro K _ A B φ _ _
  have : IsProper (φ.left ≫ B.X.hom) := by rw [Over.w]; infer_instance
  have : IsProper φ.left := IsProper.of_comp φ.left B.X.hom
  have : LocallyQuasiFinite φ.left := LocallyQuasiFinite.of_finite_preimage_singleton φ.left fun b => by
    rcases (φ.left ⁻¹' {b}).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · rw [h]; exact Set.finite_empty
    · rw [← show φ.left a = b from ha]; exact EndomorphismRing.finite_fibre A B φ a
  exact IsFinite.of_isProper_of_locallyQuasiFinite φ.left

end MainClauses.AbelianCuspForms
