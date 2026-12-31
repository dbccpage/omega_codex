import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Specialisation.SpreadingOutLemmas

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange)
open VersalFamily (AV sp)
open Spread

theorem stEquiv : StEquiv := by
  classical
  intro Y Y' M M' φ
  obtain ⟨c, hc⟩ := M.gen
  obtain ⟨c', hc'⟩ := M'.gen
  let R : Subring ℂ := ⨅ σ : fix ((c ∪ c' : Finset ℂ) : Set ℂ), RingHom.eqLocus (σ.1 : ℂ →+* ℂ) (RingHom.id ℂ)
  have hR : Gen (algebraMap R ℂ) := ⟨c ∪ c', fun σ hσ x => Subring.mem_iInf.1 x.2 ⟨σ, hσ⟩⟩
  let a : M.S →+* R := M.f.codRestrict R fun x => Subring.mem_iInf.2 fun σ =>
    hc σ.1 (mem_fix.2 fun y hy => mem_fix.1 σ.2 y (by simp [Finset.mem_coe.1 hy])) x
  let a' : M'.S →+* R := M'.f.codRestrict R fun x => Subring.mem_iInf.2 fun σ =>
    hc' σ.1 (mem_fix.2 fun y hy => mem_fix.1 σ.2 y (by simp [Finset.mem_coe.1 hy])) x
  have e : (algebraMap R ℂ).comp a = M.f := rfl
  have e' : (algebraMap R ℂ).comp a' = M'.f := rfl
  obtain ⟨q, a1, a2⟩ := exists_stage e M.base.isPullback.w
  obtain ⟨q', b1, b2⟩ := exists_stage e' M'.base.isPullback.w
  obtain ⟨T, r, g, hT, r1, r2, hg⟩ := exists_hom (isPullback_stage e M.base.isPullback a1 a2) (pullback.snd M'.𝒴.X.hom (sp a'))
    (fun _ : Unit => φ.left ≫ q') fun _ => by rw [Category.assoc, b2, Over.w_assoc]
  obtain ⟨d, hd⟩ := hR.fg T hT
  refine ⟨d, fun σ hσ x y h => ?_⟩
  have h1 := conj_stage a1 a2 (σ := (σ : ℂ →+* ℂ)) (fun t => hd σ hσ (algebraMap R T t)) (pt_w x) (pt_w y) h
  have h2 := conj_stage r1 r2 (σ := (σ : ℂ →+* ℂ)) (hd σ hσ) (pt_w x) (pt_w y) h1
  have k : φ.left ≫ M'.pr = r ≫ g () ≫ pullback.fst _ _ := by rw [← Category.assoc, (hg ()).2, Category.assoc, b1]
  have h3 := congrArg (· ≫ g () ≫ pullback.fst _ _) h2
  simp only [Category.assoc, ← k] at h3
  exact (Category.assoc _ _ _).trans (h3.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm))

end AbelianMotives.ClassicalResults₂.HalfTwist₂
