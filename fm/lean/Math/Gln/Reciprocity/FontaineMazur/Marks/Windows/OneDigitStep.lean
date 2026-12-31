import Gln.GaussianModel.AbcAndZeta.Lift.Residue.OneDigit

later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone ModP Filter ParabolicBundle LatticeBox
open scoped NNReal RealInnerProductSpace Topology
noncomputable section
namespace FiltrationCone.LocalFrame
variable {F R κ δ α : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ] [DecidableEq κ]
  {A : FiltrationCone F} {Φ : LocalFrame A R κ δ} {a c : κ → DigitProfile} {n : ℕ} {l l' : ℝ} {lo : ℝ≥0}
variable {Γ Γ' : Type} [AddCommGroup Γ] [AddCommGroup Γ'] [Fintype Γ] [Fintype Γ'] [Fintype δ]
  {ρ : R →+ Γ} {π : R →+ Γ'} {ϖ : R} {ϖ' : 𝓞 F}
namespace IsOneDigitExtension
variable (h : Φ.IsOneDigitExtension a c n l l' lo Γ π)
include h
variable {q B i : ℕ} [NeZero q] {k : ℝ} {X Y : SampleSpace → R}
  (box : IsBoxPair Φ.basis q B k X Y) (hW : IsLocal (Φ.pairSheetImages X Y))
  {θ : ℝ≥0} (hθ : θ ∈ Set.Ioc 0 1) (small : A.taylorNormLoss (linearPolynomialCoords κ)
    (Sum.elim a c) (Φ.pairSheetImages X Y) * pencilNorm a c +
      pencilNorm a c * (2 * √(Fintype.card δ) / k) ≤ θ ^ 2) (p_le : Φ.p ≤ B)
include box hθ small p_le
local notation "𝒞" => pencil A (toIsPencilProfile h) hW
local notation "𝐅" => info A
local notation "Test" => InterpolationProblem.IsInfoCondition (Fintype.card δ * (5 * Real.log q)) 𝒞
  (viewPoints ϖ' (ResiduePoint.p (place Φ)) q) (ResiduePoint.p (place Φ) * lo)
local notation "ε" => (ResiduePoint.p (place Φ) * lo * ((1 + Fintype.card κ * n) * θ ^ 2) : ℝ)
local notation "𝐂" => ((1 + ResiduePoint.p (place Φ)) *
  (ResiduePoint.p (place Φ) * (1 + Fintype.card κ * n) + 1) : ℝ)

omit [AddCommGroup Γ] in
theorem profileMass_le_inner_fibre_scaled {ξ : LimitBundleFiltration A}
    (meets : ξ.MeetsConditions Test ((𝒞).degree + lo * θ ^ 2))
    (cap : ∀ r {β} {Z : SampleSpace → β} {o : A}, IsOppositeInfo Z o →
      -(profileMass a + profileMass c) ≤ ⟪(Φ.redBundleFiltration ξ).fibre r, Φ.place.red o⟫)
    {s : R} (u : 𝓞 F) (image : ∀ k, Φ.hom s k = u) (mem : ↑u ∈ viewPoints ϖ' Φ.p q)
    (zero : Φ.toResidue u = 0) (hi : i ≤ 5) (fills : FillsBox Φ.basis (q ^ i) k (X + s • Y)) :
    profileMass a ≤ ⟪(Φ.redBundleFiltration ξ).fibre (Φ.toResidue 0),
      Φ.reducedInfo (coordMod Φ.basis (q ^ i) ∘ (X + s • Y))⟫ + 𝐂 * θ := by
  set ζ := Φ.redBundleFiltration ξ
  set t : ℝ≥0 := (1 + θ) * lo
  let U (v : Fin Φ.p) := coordMod Φ.basis (q ^ 4) ∘ (X + (v : R) • Y)
  have finite (v : Fin Φ.p) : Test (v : 𝓞 F) (t • 𝐅 (U v)) (t * profileMass a - ε) := by
    have short : CoordLE Φ.basis ((v : R) • Y) (B * q ^ 3) := Nat.cast_smul_eq_nsmul R v.1 Y ▸
      (box.nearBox_right.coordLE.nsmul v).mono (by grw [v.2, p_le, add_zero])
    exact h.isInfoCondition_coe box hW hθ small (by simp) (by simp [viewPoints]) (Nat.le_succ 4)
      (box.fillsBox_add_smul short)
  let K := coordMod Φ.basis (q ^ 3) ∘ Y
  have infinite := h.isInfoCondition_infty (ϖ' := ϖ') box hW small
  have flat (v) : Uniform (pair (U v) K) :=
    (box.uniformMod_add_smul _).uniform_pair_of_factorsThrough
    box.uniformMod_right.uniform (.comp_left .rfl _)
  have sum_le (v r) : ⟪ζ.fibre r, Φ.reducedInfo (U v)⟫ + ⟪ζ.fibre r, Φ.reducedInfo K⟫ ≤
      profileMass a + profileMass c :=
    Φ.inner_add_inner_le_of_coneAdd_eq (flat v) (Φ.red_info_pair (flat v)).symm (cap r)
  let y := 𝐅 (coordMod Φ.basis (q ^ i) ∘ (X + s • Y))
  have test : Test u (t • y) (t * profileMass a - ε) :=
    h.isInfoCondition_coe box hW hθ small image mem hi fills
  obtain ⟨lo_pos, θ_pos⟩ := And.intro h.lo_pos hθ.1
  have lt : lo < t := lt_mul_left lo_pos (lt_add_of_pos_right _ θ_pos)
  let L : ℝ := (t + Φ.p * lo) * (ε + lo * θ ^ 2) / (t - lo)
  have kept := calc t * profileMass a - ε
    _ ≤ localParabolicDegree (Φ.toResidue u) (Φ.place.red (t • y)) ζ + L :=
        meets.le_localParabolicDegree (by positivity) lt infinite finite (by simp) (sum_le · _) test
    _ ≤ t * ⟪ζ.fibre (Φ.toResidue 0), Φ.place.red y⟫ + L := by
        grw [zero, map_zero, localParabolicDegree_le_inner_fibre, Φ.red_smul,
          EuclideanCone.inner_smul_left, inner_comm]
  have lost := calc ε + L
    _ ≤ Φ.p * (ε + lo * θ ^ 2) + L := by
        grw [← le_mul_of_one_le_left (a := (Φ.p : ℝ)) (by positivity) (mod_cast Φ.prime.out.one_le),
          ← le_add_of_nonneg_right (show (0 : ℝ) ≤ lo * θ ^ 2 by positivity)]
    _ = t * (𝐂 * θ) := by
        simp only [L, t, one_add_mul, NNReal.coe_add, add_sub_cancel_left, NNReal.coe_mul]
        field
  exact le_of_mul_le_mul_left (a := (t : ℝ)) (by linarith only [kept, lost]) (by positivity)

theorem dist_sq_add_le_scaled {I} (hϖ : Φ.IsResidueStep ρ π I ϖ ϖ' q)
    (short : CoordLE Φ.basis (ϖ • Y) (B * q ^ 3)) {ξ : LimitBundleFiltration A} {N : A → ℝ}
    (sees : ∀ o b, (∀ s : 𝓞 F, b ≤ ⟪(𝒞).fibre s, o⟫) → b - N o ≤ ⟪ξ, .const o⟫)
    (free : ∀ {β} {Z : SampleSpace → β} {o}, IsOppositeInfo Z o → N o = 0)
    (meets : ξ.MeetsConditions Test ((𝒞).degree + lo * θ ^ 2)) :
    dist ((Φ.place.redBundleFiltration ξ).fibre (Φ.toResidue 0))
      (Φ.reducedInfo (pair (ρ ∘ X) (π ∘ Y))) ^ 2 +
      ((𝒞).norm ^ 2 - ‖ξ‖ ^ 2) ≤ 6 * (N (Φ.digitPoint A c Y) + 𝐂 * θ) := by
  set ζ := Φ.place.redBundleFiltration ξ
  replace sees {o b} (le : ∀ s : 𝓞 F, b ≤ ⟪(𝒞).fibre s, o⟫) (r) :
      b ≤ ⟪ζ.fibre r, Φ.place.red o⟫ + N o := by
    grw [← ζ.inner_const_le_inner_fibre, ← Φ.inner_const_le_redBundleFiltration,
      ← sees o b le, sub_add_cancel]
  have cap (r) {β} {Z : SampleSpace → β} {o : A} (ho : IsOppositeInfo Z o) :
      -(profileMass a + profileMass c) ≤ ⟪ζ.fibre r, Φ.place.red o⟫ := by
    simpa only [free ho, add_zero] using sees (neg_le_inner_fibre _ _ ho ·) r
  set y := Φ.digitPoint A c Y
  have residues : Uniform (pair (ρ ∘ X) (π ∘ Y)) := hϖ.uniform_pair box
  have reduces : Φ.place.red y = Φ.reducedInfo (π ∘ Y) :=
    h.reducedDigitPoint_eq box.independent.right residues.snd
  have product : profileInner c c = profileMass c :=
    IsIndicator.profileInner_self (h.isIndicator <| .inr ·)
  have long : ‖y‖ ^ 2 = profileInner c c := by
    rw [← Φ.norm_red, reduces, Φ.norm_red, residues.snd.norm_info_sq, product, h.profileMass_right]
  have seen (s : 𝓞 F) : profileMass c ≤ ⟪(𝒞).fibre s, y⟫ :=
    product.ge.trans <| profileInner_le_inner_digitPoint h.isCompactlySupported (hW.comp _) .inr rfl
      (funext fun _ => by simp) long.ge
  set w := ζ.fibre (Φ.toResidue 0)
  have count {i s} := h.profileMass_le_inner_fibre_scaled (i := i) (s := s) box hW hθ small p_le meets cap
  have far := count (q ^ 2) (by simp) (by simp [viewPoints])
    (by simp [(CharP.cast_eq_zero_iff _ Φ.p q).2 hϖ.dvd]) le_rfl box.fillsBox_add_sq_smul
  have zero := count (s := 0) 0 (by simp) (by simp [viewPoints]) (by simp) (by simp)
    (box.fillsBox_add_smul fun _ _ => by simp [mul_nonneg])
  have near := count ϖ' hϖ.hom_eq (by simp [viewPoints]) hϖ.toResidue_eq (by simp)
    (box.fillsBox_add_smul short)
  set z := Φ.reducedInfo (pair (ρ ∘ X) (π ∘ Y))
  have erased : profileMass a + profileMass c - ⟪w, z⟫ ≤
      3 * (profileMass c - ⟪w, Φ.reducedInfo (π ∘ Y)⟫ + 𝐂 * θ) := by
    linarith only [hϖ.sub_inner_reducedInfo_le box (cap _) (w := w), far, zero, near]
  have bottom : profileMass c ≤ ⟪w, Φ.reducedInfo (π ∘ Y)⟫ + N y := reduces ▸ sees seen _
  have norm_z : ‖z‖ ^ 2 = profileMass a + profileMass c := by
    rw [Φ.norm_red, h.norm_info_sq residues]
  have norm_sq : (𝒞).norm ^ 2 = profileMass a + profileMass c :=
    (Real.sq_sqrt (profileInner_nonneg ..)).trans h.profileInner_eq
  have norm_w : ‖w‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    grw [LimitBundleFiltration.norm_fibre_le, Φ.norm_redBundleFiltration]
    exact EuclideanCone.norm_nonneg _
  linarith only [dist_sq_eq w z, erased, bottom, norm_z, norm_sq, norm_w]
end IsOneDigitExtension
end FiltrationCone.LocalFrame
