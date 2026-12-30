import Mathlib
import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements
import Gln.ZilberPink.SiegelEffective.UniformBounds.ModularZeroSets
import Gln.ZilberPink.SiegelEffective.UniformBounds.NoetherianQuotients
import Gln.ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.WeaklySpecialDomains

variable {g : ℕ}

private theorem toQ_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B := by
  simpa [toQ] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem act_one_eq (hL2 : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  rw [(hL2 g).1, show toQ ((1 : Sp g) : Mat g ℤ) = 1 by simp [toQ]]
  exact ((hL2 g).2.2.1 τ).1

private theorem act_mem (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 τ ∈ siegel g := by
  obtain ⟨hq, hsp, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (hsp γ).1).2 τ hτ).1

private theorem act_mul_eq (hL2 : L2) (δ γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (δ * γ).1 τ = act δ.1 (act γ.1 τ) := by
  obtain ⟨hq, hsp, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, toQ_mul]
  exact ((hα _ (hsp γ).1).2 τ hτ).2.2 _ (hsp δ).1

private theorem act_neg_eq (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (-γ.1) τ = act γ.1 τ := by
  obtain ⟨hq, hsp, h1, hα⟩ := hL2 g
  have hm : (-1 : Mat g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : toQ (-γ.1) = -1 * toQ γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (hsp γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem orb_orb_stab (hL2 : L2) {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (hl : Lvl g M 𝒯)
    {Γ : Subgroup (Sp g)} (hΓ : stab g M ≤ Γ) {D : Set (Pt g)} (hD : D ⊆ siegel g) :
    orb Γ (orb (stab g M) D) = orb Γ D := by
  ext
  constructor
  · rintro ⟨γ, hγ, _, ⟨δ, hδ, τ, hτ, rfl⟩, rfl⟩
    exact ⟨γ * δ, mul_mem hγ (hΓ hδ), τ, hτ, (act_mul_eq hL2 γ δ (hD hτ)).symm⟩
  · rintro ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨γ, hγ, τ, ⟨1, one_mem _, τ, hτ, (act_one_eq hL2 τ).symm⟩, rfl⟩

private theorem finite_translates (hL2 : L2) {M : ℕ} (hst : (stab g M).FiniteIndex)
    (hinv : ∀ W, Closed (thForms M) W → orb (stab g M) W = W) (Γ : Subgroup (Sp g))
    {W : Set (Pt g)} (hW : Closed (thForms M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => act γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ siegel g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ stab g M, (fun τ => act s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ stab g M, (fun τ => act s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨act (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show act s.1 (act (s⁻¹).1 τ) = τ
    rw [← act_mul_eq hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, act_one_eq hL2]
  have := hst
  refine (Set.finite_range fun q : Sp g ⧸ stab g M => (fun τ => act q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (stab g M) γ
  refine ⟨(γ : Sp g ⧸ stab g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => act_mul_eq hL2 γ s (hWs hτ)

private theorem special_iff_sat (hL2 : L2) {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hl : Lvl g M 𝒯) {Γ : Subgroup (Sp g)} (hΓ : stab g M ≤ Γ) (S' : Set (Pt g)) :
    Special Γ S' ↔ ∃ S, Special (stab g M) S ∧ S' = F.sat (fun (γ : Sp g) τ => act γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, domain 𝔥 ⊆ siegel g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, hne, rfl⟩
    exact ⟨orb (stab g M) (domain 𝔥), ⟨𝔥, hne, rfl⟩, (orb_orb_stab hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, hne, rfl⟩, rfl⟩
    exact ⟨𝔥, hne, orb_orb_stab hL2 hl hΓ (hdom 𝔥)⟩

open SiegelEffective SiegelEffective.U in
theorem exists_subvariety_lift_level (x : SiegelEffective.SiegelBackgroundResults) (s7 : S7) (th : ThetaUpperBound) (st2 : FormZeroSetThetaClosed) (nm : ModularFormNorm) (int : LevelRatioIntegrality) {M M' : ℕ} (l : IsAdmissibleLevel₃ g M)
    (l' : IsAdmissibleLevel₃ g M') (d : M ∣ M') {W V' : Set (Pt g)} (hW : Sub M W) (hV : Closed (thForms M') V' ∨ V' = W)
    (h : W ⊆ orb (stab g M) V') : ∃ W', Sub M' W' ∧ W' ⊆ V' ∧ orb (stab g M) W' = W ∧ dm M' W' = dm M W ∧
      df M' W' = df M W := by
  obtain ⟨a1, -, -, -, -, a2, -⟩ := x.fA2 g M _ l.1
  obtain ⟨b1, -, b2, -, b3, b4, -⟩ := x.fA2 g M' _ l'.1
  choose ι hι using (int g M M' l'.1.1 (dvd_trans (by norm_num) l.1.2.1) d).1
  have le : stab g M' ≤ stab g M := fun γ hγ => (a1 γ).2 fun τ hτ => ((b1 γ).1 hγ τ hτ).imp fun s hs =>
    ⟨hs.1, funext fun c => by rw [hι, hs.2, Pi.smul_apply, Pi.smul_apply, hι]⟩
  have st := SiegelZilberPink.WeaklySpecialDomains.closed_forms_iff_closed_thetaForms x.fL2 x.fA2 x.fK3 s7 th st2 nm g
  have m := x.firstAuxiliaryFact g M' _ l'.1
  exact F.exists_subvariety_quotient (a := fun (γ : Sp g) τ => act γ.1 τ) x.fN1 (x.fKR _ _ _ _ _ m).1
    (fun τ hτ => ⟨act_one_eq x.fL2 τ, fun γ _ => ⟨act_mem x.fL2 γ hτ, fun δ _ => act_mul_eq x.fL2 δ γ hτ⟩⟩)
    (fun W hW => ⟨finite_translates x.fL2 b2 b4 _ hW, fun γ _ => b3 γ W hW⟩)
    (fun W => ((and_iff_left_of_imp (a2 W)).symm.trans (st M _ l.1 _ le_rfl W).symm).trans (st M' _ l'.1 _ le W))
    (fun S hS γ _ => (x.secondAuxiliaryFact g M' _ l'.1).2.1 S hS γ) (special_iff_sat x.fL2 l'.1 le)
    (x.fP3 _ _ _ _ _ _ _ _ _ m (x.fTS g M' _ l'.1 l'.2)).1 hW hV h

open SiegelEffective SiegelEffective.U in
theorem _root_.SiegelEffective.U.LevelChangeOfLocus.of (x : SiegelEffective.SiegelBackgroundResults) (s7 : S7) (th : ThetaUpperBound) (st2 : FormZeroSetThetaClosed) (nm : ModularFormNorm) : FibrePowerLevelOfParts :=
  fun int g M _ V l l' d hV => (exists_subvariety_lift_level x s7 th st2 nm int l l' d hV (.inr rfl)
    ((x.fA2 g M _ l.1).2.2.2.2.2.1 V hV.1).ge).imp fun _ h => ⟨h.1, h.2.2⟩

end SiegelZilberPink.WeaklySpecialDomains
