import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements
import Gln.ZilberPink.SiegelEffective.AtypicalForm.BoundedDegreeForms

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.U
open SiegelZilberPink MvPolynomial

theorem indep_of (k1 : F.K1) (k2 : F.K2) (kr : F.KrullDimensionRank) (md : MOD) {g M : ℕ} {V : Set (Pt g)} (lv : IsAdmissibleLevel₃ g M) (hV : Sub M V) :
    ∃ J : Fin (dm M V + 1) → LevelCharacteristic g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (dm M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (thetaNull₂ M τ ∘ J) Q = 0) → Q = 0 := by
  classical
  have mo := md g M _ lv.1
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  have sub : V ⊆ siegel g := by obtain ⟨T, -, e⟩ := hV.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (mo.ne τ₀ (sub h₀))
  obtain ⟨pr, -, -⟩ := ((k2 _ _ _ _ _ mo).2 c₀).1 V hV ⟨τ₀, h₀, hc⟩
  have dm' : dm M V = _ := (kr _ _ _ _ _ mo).2 V c₀ hV ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, -⟩ := k1 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 dm'.le
  have mem : ∀ P, (∀ τ ∈ V, thetaNull₂ M τ c₀ ≠ 0 → aeval (F.rat (thetaNull₂ M) c₀ τ) P = 0) → P ∈ F.aff (thetaNull₂ M) c₀ V :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  clear dm' a1
  generalize dm M V = w at j hj
  refine ⟨Fin.cons c₀ j, fun k Q hQ h => by_contra fun h0 => ?_⟩
  have key : ∀ z : Fin w → ℂ, aeval z (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) =
      aeval (Fin.cons 1 z : Fin (w + 1) → ℂ) Q := fun z => by
    rw [comp_aeval_apply]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have R0 := hj (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) (mem _ fun τ a b => by
    have e := X.hom_scale hQ (thetaNull₂ M τ c₀)⁻¹ (thetaNull₂ M τ ∘ (Fin.cons c₀ j : Fin (w + 1) → LevelCharacteristic g M))
    rw [show aeval (thetaNull₂ M τ ∘ _) Q = 0 from h τ a, mul_zero] at e
    rw [aeval_rename, key, ← e]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [b]
    · simpa [F.rat] using div_eq_inv_mul _ _)
  obtain ⟨x, x0, hx⟩ := X.exists_one hQ h0 0
  have e := key (Fin.tail x)
  rw [R0, map_zero, ← x0, Fin.cons_self_tail] at e
  exact hx e.symm

theorem indep (fx : SiegelBackgroundResults) {g M : ℕ} {V : Set (Pt g)} (lv : IsAdmissibleLevel₃ g M) (hV : Sub M V) :
    ∃ J : Fin (dm M V + 1) → LevelCharacteristic g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (dm M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (thetaNull₂ M τ ∘ J) Q = 0) → Q = 0 :=
  indep_of fx.fK1 fx.fK2 fx.fKR fx.firstAuxiliaryFact lv hV

end SiegelEffective.U
