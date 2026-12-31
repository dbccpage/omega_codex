import Gln.ZilberPink.SiegelEffective.AtypicalForm.EquationsStatement
import Gln.ZilberPink.SiegelEffective.UniformBounds.CuttingOut
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.SpecialDimensionCount
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.NoetherianQuotients

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.X
open SiegelZilberPink MvPolynomial SpecialDimensionCount
variable {g M : ℕ}

theorem cut_union {ι : Type} {δ : ℕ} (Z : ι → Set (Pt g)) (h : ∀ i, CutBy Set.univ M δ (Z i)) (s : Finset ι) :
    CutBy Set.univ M (s.card * δ) (⋃ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by rintro _ rfl; exact ⟨⟨0, zero_le, isHomogeneous_one _ _⟩, fun _ => trivial⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨𝒢, a1, a2⟩ := ih
    obtain ⟨𝒢', b1, b2⟩ := h a
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, a2, b2]
    refine ⟨{R | ∃ P ∈ 𝒢, ∃ Q ∈ 𝒢', R = P * Q}, ?_, Set.ext fun τ => ⟨?_, fun c => ?_⟩⟩
    · rintro _ ⟨P, hP, Q, hQ, rfl⟩
      obtain ⟨m, m1, m2⟩ := (a1 P hP).1
      obtain ⟨n, n1, n2⟩ := (b1 Q hQ).1
      exact ⟨⟨m + n, by rw [add_mul, one_mul]; exact add_le_add m1 n1, m2.mul n2⟩, fun _ => trivial⟩
    · rintro (c | c) <;> refine ⟨c.1, ?_⟩ <;> rintro _ ⟨P, hP, Q, hQ, rfl⟩ <;> rw [map_mul]
      exacts [mul_eq_zero_of_right _ (c.2 Q hQ), mul_eq_zero_of_left (c.2 P hP) _]
    · refine or_iff_not_imp_left.2 fun d => ⟨c.1, fun P hP => by_contra fun e => d ⟨c.1, fun Q hQ => ?_⟩⟩
      exact (mul_eq_zero.1 ((map_mul _ P Q).symm.trans (c.2 _ ⟨P, hP, Q, hQ, rfl⟩))).resolve_left e

theorem cut_orb (f : SiegelBackgroundResults) {𝒯} (hl : Lvl g M 𝒯) {Γ : Subgroup (Sp g)} (hΓ : ∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ) {ω R : ℕ}
    (hR : Big R) (hM : M ^ (2 * g) ≤ R) (hM' : M ≤ R) (hω : ω ≤ R) {W : Set (Pt g)} (hW : Subvariety (forms Γ) W)
    (hd : DegSt Set.univ M (dim (forms Γ) W) ω W) : CutBy Set.univ M (powerTower 12 R) W := by
  classical
  have hno := (f.fKR _ _ _ _ _ (f.firstAuxiliaryFact g M 𝒯 hl)).1
  obtain ⟨-, -, hidx, -, hcl, hinv, -, -⟩ := f.fA2 g M 𝒯 hl
  have ia : NoetherianQuotients.IsAction (fun (γ : Sp g) τ => act γ.1 τ) Γ (siegel g) := fun τ hτ =>
    ⟨act_one_eq f.fL2 τ, fun γ _ => ⟨act_mem f.fL2 γ hτ, fun δ _ => act_mul_eq f.fL2 δ γ hτ⟩⟩
  have fo : NoetherianQuotients.FiniteOrbits (fun (γ : Sp g) τ => act γ.1 τ) Γ (siegel g) (F.fm (thetaNull₂ M)) := fun W hW =>
    ⟨finite_translates f.fL2 hidx hinv Γ hW, fun γ _ => hcl γ W hW⟩
  obtain ⟨Y, hY, rfl⟩ := NoetherianQuotients.exists_sat_eq (f.closedSetFormsComparison₂ g M 𝒯 hl Γ hΓ) f.fN1 hno ia fo hW
  have hs := NoetherianQuotients.closed_subset hY.1
  have e : dim (forms Γ) _ = U.dm M Y := NoetherianQuotients.dim_sat (f.closedSetFormsComparison₂ g M 𝒯 hl Γ hΓ) f.fN1 hno ia fo hY
  rw [e] at hd
  have c := U.FibrePowerCutStatement.cut_tw f.fK1 f.fK2 f.fKR f.firstAuxiliaryFact hl hR hM hω hY fun c => by
    obtain ⟨n, P, p1, p2, p3, p4⟩ := hd c
    exact ⟨n, P, p1, p2, p3, fun τ h => p4 τ (NoetherianQuotients.subset_sat ia hs h)⟩
  have := Fintype.ofFinite (Sp g ⧸ stab g M)
  have st : ∀ s ∈ stab g M, ∀ τ ∈ Y, act s.1 τ ∈ Y := fun s h τ h' => (hinv Y hY.1).le ⟨s, h, τ, h', rfl⟩
  obtain ⟨𝒢, a1, a2⟩ := cut_union (fun q : Sp g ⧸ stab g M => act q.out.1 '' Y) (fun q => cut_act f.fA2 f.fL2 hl _ c)
    (Finset.univ.filter fun q => ∃ γ ∈ Γ, q = γ)
  refine ⟨𝒢, fun P h => ?_, Eq.trans (Set.ext fun τ => ?_) a2⟩
  · obtain ⟨⟨n, a, b⟩, d⟩ := a1 P h
    refine ⟨⟨n, a.trans (Le.mul (j := 11) (Le.of_le ((Finset.card_le_univ _).trans
      (Nat.card_eq_fintype_card.symm.trans_le (index_le f.fA2 f.fL2 hl))) ?_) (fun _ => le_rfl) hR), b⟩, d⟩
    exact Le.pow (j := 9) (Le.mul (j := 8) (.atom hM) (Le.mul (j := 7) .num (Le.pow (j := 5) (.atom hM') .num)))
      (.atom hM)
  · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨γ, h, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (stab g M) γ
      refine ⟨γ, ⟨γ, h, rfl⟩, _, st _ (inv_mem s.2) τ' h', ?_⟩
      rw [← act_mul_eq f.fL2 _ _ (hs h'), k, mul_inv_cancel_right]
    · rintro ⟨_, ⟨γ, h, rfl⟩, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (stab g M) γ
      exact ⟨γ, h, _, st _ s.2 τ' h', by rw [k, act_mul_eq f.fL2 _ _ (hs h')]⟩

theorem effectiveCut_of (f : SiegelBackgroundResults) (hg : EffectiveGoodLevel) (h : Effective) : EffectiveCut :=
  fun g M h0 h1 Γ hΓ V hV δ D K hK hc W hW =>
  cut_orb f (hg g M h0 h1).lvl hΓ (ω := SiegelTowerBound g M δ 1 * D) (Nat.le_add_left _ _)
    (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) hW.1
    fun c => by
      obtain ⟨n, P, p1, p2, p3, p4⟩ := (((h g M h0 h1 Γ hΓ V hV).2 δ D 1 K one_pos hK hc).2.2 W hW).1 c
      exact ⟨n, P, by rwa [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at p1, p2, ⟨p3.1, fun _ => trivial⟩, p4⟩

end SiegelEffective.X
