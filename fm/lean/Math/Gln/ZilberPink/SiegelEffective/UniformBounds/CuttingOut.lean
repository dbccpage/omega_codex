import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements
import Gln.ZilberPink.SiegelEffective.AtypicalForm.BoundedDegreeForms

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.U.FibrePowerCutStatement
open SiegelZilberPink MvPolynomial

theorem cut_tw (k1 : F.K1) (k2 : F.K2) (kr : F.KrullDimensionRank) (md : MOD) {g M ω R : ℕ} {𝒯} {W : Set (Pt g)} (lv : Lvl g M 𝒯)
    (hR : Big R) (hM : M ^ (2 * g) ≤ R) (hω : ω ≤ R) (hW : Sub M W) (hd : DegSt Set.univ M (dm M W) ω W) :
    CutBy Set.univ M (powerTower 11 R) W := by
  classical
  have mo := md g M _ lv
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ siegel g := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (mo.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((k2 _ _ _ _ _ mo).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have dm' : dm M W = _ := (kr _ _ _ _ _ mo).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := k1 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 dm'.le
  rw [← dm'] at a2
  have N : Fintype.card (LevelCharacteristic g M) ≤ R := by simpa [two_mul] using hM
  have mem : ∀ P, (∀ τ ∈ W, thetaNull₂ M τ c₀ ≠ 0 → aeval (F.rat (thetaNull₂ M) c₀ τ) P = 0) → P ∈ F.aff (thetaNull₂ M) c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  generalize F.aff (thetaNull₂ M) c₀ W = 𝔭 at pr hz hj mem
  generalize dm M W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨{P | Form Set.univ (powerTower 11 R) P ∧ P ∈ 𝔭}, fun P h => h.1, Set.Subset.antisymm (fun τ h => ?_) fun τ h => ?_⟩
  · refine ⟨sub h, ?_⟩
    rintro P ⟨⟨⟨n, -, p1⟩, -⟩, p2⟩
    exact (hz.ge h).2 P p2 n p1
  refine hz.le ⟨h.1, fun f f0 d hf => by_contra fun fy => ?_⟩
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (finSuccEquiv _).trans (finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', b1, b2, b3⟩ := X.cut_alg (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.rat, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := R) (lt_of_lt_of_le (by norm_num) hR)
    (fun a => by
      obtain ⟨n, P, p1, p2, ⟨⟨m, m1, m2⟩, -⟩, p4⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1.trans ((Nat.cast_le.1 p1).trans hω), rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, m2.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := X.hom_scale m2 (thetaNull₂ M τ c₀)⁻¹ (thetaNull₂ M τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (thetaNull₂ M τ ∘ _) P = 0 from p4 τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) (mo.ne τ h.1) hf ((ev f).2 f0) fy
  refine b3 (h.2 f' ⟨⟨⟨n, n1.trans ((?_ : Le 11 R _) hR), b1⟩, fun _ => trivial⟩, (ev f').1 b2⟩)
  have l0 : ∀ i, Le i R R := fun _ => .atom le_rfl
  have lN : ∀ i, Le i R (Fintype.card (LevelCharacteristic g M)) := fun _ => .atom N
  have l1 : ∀ i, Le (i + 1) R (w + 1) := fun _ => .add (.atom (a2.trans N)) .num
  have l2 : ∀ i, Le (i + 2) R (w + 1 + 1) := fun i => .add (l1 i) .num
  exact ((l2 8).mul (((l0 7).pow (lN 7)).mul ((Le.add (((l2 2).mul ((l2 1).mul .num)).mul ((lN 4).mul (l0 4))) .num).pow
    (l1 6))))

theorem cut_of (k1 : F.K1) (k2 : F.K2) (kr : F.KrullDimensionRank) (md : MOD) : FibrePowerCutStatement := fun _ _ _ _ _ lv hR hM hω hW hd => by
  obtain ⟨𝒢, h1, h2⟩ := cut_tw k1 k2 kr md lv.1 hR hM hω hW hd
  refine ⟨𝒢, fun P h => ?_, h2⟩
  obtain ⟨⟨n, a, b⟩, c⟩ := h1 P h
  exact ⟨⟨n, step0 hR (Le.mono (j := 11) fun _ => a), b⟩, c⟩

end SiegelEffective.U.FibrePowerCutStatement
