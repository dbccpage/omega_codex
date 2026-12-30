import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DirectSummandSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Proper

theorem IsRetraction.chg {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {N : ModuleCat.{0} Λ} {M : ModuleCat.{0} Λ'} (e : RestrictScalarsIdentification σ N M)
    {X Y : Scheme.{0}} {π : Y ⟶ X} {i : ℕ} : (∃ r, IsRetraction π M i r) → ∃ r, IsRetraction π N i r := fun ⟨r, h₁, h₂⟩ => by
  refine ⟨(e.chg X i).toAddMonoidHom.comp (r.comp (e.chg Y i).symm.toAddMonoidHom), fun x => ?_, fun γ δ hγ hδ h y => ?_⟩
  · obtain ⟨x, rfl⟩ := (e.chg X i).surjective x
    change e.chg X i (r ((e.chg Y i).symm _)) = _
    rw [← e.chg_pull, AddEquiv.symm_apply_apply, h₁]
  · obtain ⟨y, rfl⟩ := (e.chg Y i).surjective y
    change e.chg X i (r ((e.chg Y i).symm _)) = ConstantSheafCohomology.pull γ N i (e.chg X i (r ((e.chg Y i).symm _)))
    rw [← e.chg_pull, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, h₂ γ δ hγ hδ h, e.chg_pull]

theorem level : St_Unique → St_Level := fun U ℓ hℓ κ _ _ hl X _ _ f d _ π W h i n => by
  refine IsRetraction.chg (zmodPowRestrictScalars ℓ n) ?_
  rcases n with _ | m
  · have : Subsingleton (ZMod (ℓ ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero ℓ)
    have : Subsingleton (ConstantSheafCohomology X (ModuleCat.of (ZMod (ℓ ^ 0)) (ZMod (ℓ ^ 0))) i) := Module.subsingleton (ZMod (ℓ ^ 0)) _
    exact ⟨0, fun _ => this.elim _ _, fun _ _ _ _ _ _ => this.elim _ _⟩
  · have : Coef (ZMod (ℓ ^ (m + 1))) ℓ (m + 1) := ⟨hℓ.out, m.succ_pos, ⟨.refl _⟩⟩
    exact U _ κ hl f d π W h i

end MainClauses.ArithmeticGeometry.Proper
