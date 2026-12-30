import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.SubalgebraStagesLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.DescendFinitelyManyMorphisms

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange)
open VersalFamily (AV sp)

namespace Spread

theorem sp_comp {R S U : Type} [CommRing R] [CommRing S] [CommRing U] (a : R →+* S) (v : S →+* U) : sp v ≫ sp a = sp (v.comp a) :=
  (Spec.map_comp (CommRingCat.ofHom a) (CommRingCat.ofHom v)).symm

theorem mem_fix {c : Set ℂ} {σ : RingAut ℂ} : σ ∈ fix c ↔ ∀ x ∈ c, σ x = x :=
  ⟨fun h x hx => (mem_fixingSubgroup_iff _).1 h x hx, fun h => (mem_fixingSubgroup_iff _).2 h⟩

def Gen {S : Type} [CommRing S] (f : S →+* ℂ) : Prop := ∃ c : Finset ℂ, ∀ σ ∈ fix (c : Set ℂ), ∀ x, σ (f x) = f x

theorem Gen.fg {S : Type} [CommRing S] [Algebra S ℂ] (h : Gen (algebraMap S ℂ)) (T : Subalgebra S ℂ) (hT : T.FG) :
    Gen T.val.toRingHom := by
  classical
  obtain ⟨c, hc⟩ := h
  obtain ⟨t, rfl⟩ := hT
  refine ⟨c ∪ t, fun σ hσ x => ?_⟩
  rw [mem_fix] at hσ
  obtain ⟨x, hx⟩ := x
  change σ x = x
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hσ x (by simp [Finset.mem_coe.1 hx])
  | algebraMap r => exact hc σ (mem_fix.2 fun x hx => hσ x (by simp [Finset.mem_coe.1 hx])) r
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

section
variable {S T A : Type} [CommRing S] [CommRing T] [CommRing A] {X Y : Scheme.{0}} {x : X ⟶ Spec (.of S)} {b : Y ⟶ Spec (.of A)} {pr : Y ⟶ X}

theorem isPullback_stage {a : S →+* T} {v : T →+* A} {f : S →+* A} (e : v.comp a = f) (h : IsPullback pr b x (sp f))
    {q : Y ⟶ pullback x (sp a)} (h1 : q ≫ pullback.fst _ _ = pr) (h2 : q ≫ pullback.snd _ _ = b ≫ sp v) :
    IsPullback q b (pullback.snd x (sp a)) (sp v) :=
  IsPullback.of_right (by rw [h1, sp_comp, e]; exact h) h2 (IsPullback.of_hasPullback _ _)

theorem exists_stage {a : S →+* T} {v : T →+* A} {f : S →+* A} (e : v.comp a = f) (h : pr ≫ x = b ≫ sp f) :
    ∃ q : Y ⟶ pullback x (sp a), q ≫ pullback.fst _ _ = pr ∧ q ≫ pullback.snd _ _ = b ≫ sp v :=
  ⟨pullback.lift pr (b ≫ sp v) (by rw [Category.assoc, sp_comp, e, h]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

theorem conj_stage {a : S →+* T} {v : T →+* A} {q : Y ⟶ pullback x (sp a)} (h1 : q ≫ pullback.fst _ _ = pr)
    (h2 : q ≫ pullback.snd _ _ = b ≫ sp v) {σ : A →+* A} (hσ : ∀ t, σ (v t) = v t) {y z : Spec (.of A) ⟶ Y} (hy : y ≫ b = 𝟙 _) (hz : z ≫ b = 𝟙 _)
    (h : z ≫ pr = sp σ ≫ y ≫ pr) : z ≫ q = sp σ ≫ y ≫ q := by
  apply pullback.hom_ext
  · simpa only [Category.assoc, h1] using h
  · simp only [Category.assoc, h2, reassoc_of% hy, reassoc_of% hz, sp_comp]
    rw [show σ.comp v = v from RingHom.ext hσ]

variable [Algebra S A]

variable (S A) in
abbrev Idx : Type := {T : Subalgebra S A // T.FG}

instance : Nonempty (Idx S A) := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩

instance : IsDirected (Idx S A) (· ≤ ·) := ⟨fun T T' => ⟨⟨T.1 ⊔ T'.1, T.2.sup T'.2⟩, le_sup_left (a := T.1), le_sup_right (a := T.1)⟩⟩

variable (S A) in
def inc : Idx S A →o Subalgebra S A := ⟨fun T => T.1, fun _ _ h => h⟩

open SubalgebraStages in
theorem nonempty_isLimit (h : IsPullback pr b x (sp (algebraMap S A))) :
    Nonempty (IsLimit ((cone (inc S A) x).extend h.isoPullback.hom)) := by
  obtain ⟨hc⟩ := nonempty_isLimit_cone (inc S A) (fun a => ⟨⟨Algebra.adjoin S ↑({a} : Finset A), Subalgebra.fg_adjoin_finset _⟩,
    Algebra.subset_adjoin (by simp)⟩) x
  exact ⟨hc.extendIso _⟩

open SubalgebraStages in
theorem leg_spec (h : IsPullback pr b x (sp (algebraMap S A))) (i : Idx S A) :
    (h.isoPullback.hom ≫ leg (inc S A) x i) ≫ pullback.fst _ _ = pr ∧
      (h.isoPullback.hom ≫ leg (inc S A) x i) ≫ pullback.snd _ _ = b ≫ sp i.1.val.toRingHom := by
  constructor
  · rw [Category.assoc, leg_fst, h.isoPullback_hom_fst]
  · rw [Category.assoc, leg_snd, ← Category.assoc, h.isoPullback_hom_snd]; rfl

open SubalgebraStages in
theorem exists_open (h : IsPullback pr b x (sp (algebraMap S A))) (U : Y.Opens) (hU : IsCompact (U : Set Y)) :
    ∃ (T : Subalgebra S A) (q : Y ⟶ pullback x (sp (algebraMap S T))) (V : (pullback x (sp (algebraMap S T))).Opens), T.FG ∧
      q ≫ pullback.fst _ _ = pr ∧ q ≫ pullback.snd _ _ = b ≫ sp T.val.toRingHom ∧ IsCompact V.1 ∧ q ⁻¹ᵁ V = U := by
  obtain ⟨hc⟩ := nonempty_isLimit h
  have := @isAffineHom_diagram_map _ _ _ _ _ _ _ (inc S A) _ x
  obtain ⟨i, V, hV, e⟩ := exists_preimage_eq _ _ hc U hU
  exact ⟨i.unop.1, _, V, i.unop.2, (leg_spec h _).1, (leg_spec h _).2, hV, e⟩

open SubalgebraStages in
theorem exists_section [QuasiCompact x] [QuasiSeparated x] (h : IsPullback pr b x (sp (algebraMap S A))) (s : Γ(Y, ⊤)) :
    ∃ (T : Subalgebra S A) (q : Y ⟶ pullback x (sp (algebraMap S T))) (t : Γ(pullback x (sp (algebraMap S T)), ⊤)), T.FG ∧
      q ≫ pullback.fst _ _ = pr ∧ q ≫ pullback.snd _ _ = b ≫ sp T.val.toRingHom ∧ s = q.appTop t := by
  obtain ⟨hc⟩ := nonempty_isLimit h
  have := @isAffineHom_diagram_map _ _ _ _ _ _ _ (inc S A) _ x
  have := compactSpace_obj (inc S A) x
  have := quasiSeparatedSpace_obj (inc S A) x
  obtain ⟨i, t, e⟩ := exists_appTop_π_eq_of_isLimit _ _ hc s
  exact ⟨i.unop.1, _, t, i.unop.2, (leg_spec h _).1, (leg_spec h _).2, e⟩

theorem exists_hom [QuasiCompact x] [QuasiSeparated x] (h : IsPullback pr b x (sp (algebraMap S A))) {Z : Scheme.{0}}
    (z : Z ⟶ Spec (.of S)) [LocallyOfFinitePresentation z] {Λ : Type} [Finite Λ] (g : Λ → (Y ⟶ Z))
    (hg : ∀ i, g i ≫ z = b ≫ sp (algebraMap S A)) :
    ∃ (T : Subalgebra S A) (q : Y ⟶ pullback x (sp (algebraMap S T))) (g₀ : Λ → (pullback x (sp (algebraMap S T)) ⟶ Z)), T.FG ∧
      q ≫ pullback.fst _ _ = pr ∧ q ≫ pullback.snd _ _ = b ≫ sp T.val.toRingHom ∧
      ∀ i, g₀ i ≫ z = pullback.snd _ _ ≫ sp (algebraMap S T) ∧ q ≫ g₀ i = g i := by
  obtain ⟨T, hT, -, g₀, h0, h1⟩ := exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
    (fun _ : Λ => x) (fun _ => z) (fun i => h.isoPullback.inv ≫ pullback.lift (g i) b (hg i))
    (fun i => by rw [Category.assoc, pullback.lift_snd, h.isoPullback_inv_snd]) ∅
  have hv : T.val.toRingHom.comp (algebraMap S T) = algebraMap S A := RingHom.ext fun _ => rfl
  obtain ⟨q₁, a1, a2⟩ := exists_stage hv (pullback.condition (f := x))
  obtain ⟨q₂, b1, b2⟩ := exists_stage hv (pullback.condition (f := z))
  refine ⟨T, h.isoPullback.hom ≫ q₁, fun i => g₀ i ≫ pullback.fst _ _, hT, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [Category.assoc, a1, h.isoPullback_hom_fst]
  · rw [Category.assoc, a2, ← Category.assoc, h.isoPullback_hom_snd]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, h0]
  · rw [Category.assoc, ← Category.assoc q₁, h1 i q₁ q₂ a1 a2 b1 b2]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, b1, pullback.lift_fst]
end

theorem pt_w {Y : AV ℂ} (x : Y.Pt) : x.left ≫ Y.X.hom = 𝟙 (Spec (.of ℂ)) := (Over.w x).trans (Spec.map_id _)

end Spread
end AbelianMotives.ClassicalResults₂.HalfTwist₂
