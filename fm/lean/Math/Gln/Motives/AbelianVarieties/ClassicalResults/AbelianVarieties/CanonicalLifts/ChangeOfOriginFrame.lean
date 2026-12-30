import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.HolomorphicMapLinear

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix Metric
open ShtukaTheory.Abelian (Same HomologyBasisIndex intMat Family)
open ComplexMultiplication (Mx cls point Conj)
open SiegelFamily (Pts Frames Frame)
open SiegelFamily.Lift (same_symm same_trans same_iff)

namespace OriginFrameChange
variable {g n d : ℕ}

theorem same_mul {γ : HomogeneousSquareMatrix n ℂ} (u : IsUnit γ) {P Q : Fin (n + 1) → ℂ} (h : Same P Q) : Same (γ *ᵥ P) (γ *ᵥ Q) := by
  obtain ⟨hP, c, hc⟩ := h
  exact ⟨fun k => hP (mulVec_injective_iff_isUnit.2 u (k.trans (mulVec_zero γ).symm)), c, by rw [hc, mulVec_smul]⟩

theorem same_map (τ : ℂ →+* ℂ) {ι : Type} {P Q : ι → ℂ} (h : Same P Q) : Same (τ ∘ P) (τ ∘ Q) := by
  obtain ⟨hP, c, hc⟩ := h
  exact ⟨fun k => hP (funext fun i => τ.injective ((congrFun k i).trans (map_zero τ).symm)), τ c, funext fun i => by simp [hc]⟩

theorem aeval_comp {K L σ : Type} [Field K] [Field L] [CharZero K] [CharZero L] (h : K →+* L) (x : σ → K) (f : MvPolynomial σ ℚ) :
    MvPolynomial.aeval (h ∘ x) f = h (MvPolynomial.aeval x f) :=
  (DFunLike.congr_fun (MvPolynomial.comp_aeval x h.toRatAlgHom) f).symm

theorem cls_surjective : Function.Surjective (cls (g := g)) := fun t => by
  choose a ha using fun i => QuotientAddGroup.mk_surjective (t i)
  exact ⟨a, funext ha⟩

theorem of_torsion (F F' : Frame g n d) {γ : HomogeneousSquareMatrix n ℂ} (u : IsUnit γ)
    (h : ∀ a : HomologyBasisIndex g → ℚ, ∃ w', Same (γ *ᵥ F.θ (F.Ω fun i => a i)) (F'.θ w')) (w) : ∃ w', Same (γ *ᵥ F.θ w) (F'.θ w') := by
  have c (G : Frame g n d) : Continuous fun a : HomologyBasisIndex g → ℝ => G.θ (G.Ω a) :=
    (SiegelFamily.Lift.diff G).continuous.comp G.Ω.toLinearMap.continuous_of_finiteDimensional
  have : CompactSpace (closedBall (0 : HomologyBasisIndex g → ℝ) (1 / 2)) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let S : Set ((HomologyBasisIndex g → ℝ) × closedBall (0 : HomologyBasisIndex g → ℝ) (1 / 2)) := {q | ∀ i j,
    (γ *ᵥ F.θ (F.Ω q.1)) i * F'.θ (F'.Ω q.2) j = (γ *ᵥ F.θ (F.Ω q.1)) j * F'.θ (F'.Ω q.2) i}
  have c₁ (i) : Continuous fun q : (HomologyBasisIndex g → ℝ) × closedBall (0 : HomologyBasisIndex g → ℝ) (1 / 2) => (γ *ᵥ F.θ (F.Ω q.1)) i :=
    (continuous_apply i).comp (continuous_const.matrix_mulVec ((c F).comp continuous_fst))
  have c₂ (i) : Continuous fun q : (HomologyBasisIndex g → ℝ) × closedBall (0 : HomologyBasisIndex g → ℝ) (1 / 2) => F'.θ (F'.Ω q.2) i :=
    (continuous_apply i).comp ((c F').comp (continuous_subtype_val.comp continuous_snd))
  have hS : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ((c₁ i).mul (c₂ j)) ((c₁ j).mul (c₂ i))
  obtain ⟨b, rfl⟩ := F.Ω.surjective w
  have key : b ∈ Prod.fst '' S := by
    refine (DenseRange.piMap fun _ : HomologyBasisIndex g => Rat.denseRange_cast (𝕜 := ℝ)).induction_on b
      (isClosedMap_fst_of_compactSpace S hS) fun a => ?_
    obtain ⟨w', hw⟩ := h a
    obtain ⟨r, rfl⟩ := F'.Ω.surjective w'
    have hs : Same (F'.θ (F'.Ω r)) (F'.θ (F'.Ω fun i => r i - round (r i))) :=
      (same_iff F' _ _).2 fun i => ⟨round (r i), by simp⟩
    obtain ⟨-, k, hk⟩ := same_trans hw hs
    refine ⟨(fun i => a i, ⟨fun i => r i - round (r i), mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => abs_sub_round (r i))⟩), fun i j => ?_, rfl⟩
    simp only [hk, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨⟨b, r⟩, hq, rfl⟩ := key
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (F'.ne (F'.Ω r))
  refine ⟨F'.Ω r, (same_mul u ⟨F.ne _, 1, (one_smul _ _).symm⟩).1, (γ *ᵥ F.θ (F.Ω b)) j / F'.θ (F'.Ω r) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
  exact hq i j

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} (Φ : Frames X 3)

theorem moves_of_moved (lm : CanonicalThetaHeight.LMoved) {z z' : Pts X} {γ : HomogeneousSquareMatrix X.n ℂ} {b : HomologyBasisIndex g → ℝ} (u : IsUnit γ)
    (h : CanonicalThetaHeight.Moved (Φ.fr z) (Φ.fr z') (X.period z b) γ) : ∃ s, Moves X z z' γ b s := by
  obtain ⟨L, s, hs, hL, k⟩ := lm _ _ _ _ _ _ _ (by norm_num) u h
  rw [Φ.period, Φ.period] at hL
  refine ⟨s, hs, u, ⟨L.toLinearEquiv.toLinearMap, hL⟩, fun a => ?_⟩
  rw [← hL, add_comm a, map_add]
  exact same_trans (same_mul u (Φ.theta z _)) (same_trans (k _) (same_symm (Φ.theta z' _)))

omit Φ in
theorem on_comp {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] (h : K →+* L) {x : Fin X.m → K} :
    X.IsPointOfBase (h ∘ x) ↔ X.IsPointOfBase x :=
  forall₂_congr fun f _ => by rw [aeval_comp, map_eq_zero]

include Φ in
theorem conj (lm : CanonicalThetaHeight.LMoved) (cj : Conj X) {z z' : Fin X.m → ℂ} (on : X.IsPointOfBase z) (on' : X.IsPointOfBase z') {γ : HomogeneousSquareMatrix X.n ℂ} {s : Mx g ℤ}
    (m : Moves X z z' γ 0 s) (τ : ℂ →+* ℂ) : ∃ s', Moves X (τ ∘ z) (τ ∘ z') (γ.map τ) 0 s' := by
  obtain ⟨κ, hκ, -⟩ := cj z τ on
  obtain ⟨κ', hκ', -⟩ := cj z' τ on'
  have u : IsUnit (γ.map τ) := m.frame.map τ.mapMatrix
  let y : Pts X := ⟨τ ∘ z, (on_comp τ).2 on⟩
  let y' : Pts X := ⟨τ ∘ z', (on_comp τ).2 on'⟩
  have key (a b b' : HomologyBasisIndex g → ℚ) (h : κ (cls a) = cls b) (h' : κ' (cls (intMat ℚ s *ᵥ a)) = cls b') :
      Same (γ.map τ *ᵥ (Φ.fr y).θ (X.period y fun i => b i)) ((Φ.fr y').θ (X.period y' fun i => b' i)) := by
    have e : (intMat ℝ s *ᵥ fun i => (a i : ℝ)) = fun i => ((intMat ℚ s *ᵥ a) i : ℝ) := funext fun i => by simp [mulVec, dotProduct]
    have k := same_map τ (m.same fun i => a i)
    rw [add_zero, e] at k
    have e' : τ ∘ (γ *ᵥ point X z a) = γ.map τ *ᵥ (τ ∘ point X z a) := funext fun i => RingHom.map_mulVec τ _ _ i
    refine same_trans (same_mul u (same_symm (same_trans (hκ a b h) (Φ.theta y _)))) ?_
    rw [← e']
    exact same_trans k (same_trans (hκ' _ b' h') (Φ.theta y' _))
  refine moves_of_moved Φ lm (z := y) (z' := y') u ⟨of_torsion _ _ u fun b => ?_, ?_⟩
  · obtain ⟨a, h⟩ := (κ.surjective.comp cls_surjective) (cls b)
    obtain ⟨b', h'⟩ := cls_surjective (κ' (cls (intMat ℚ s *ᵥ a)))
    exact ⟨_, Φ.period y ▸ key a b b' h h'.symm⟩
  · have o : (fun i => ((0 : HomologyBasisIndex g → ℚ) i : ℝ)) = 0 := funext fun _ => Rat.cast_zero
    have := key 0 0 0 (map_zero κ) (by rw [mulVec_zero]; exact map_zero κ')
    rwa [o, map_zero (X.period y')] at this

theorem equal {z z' : Pts X} {s : Mx g ℤ} (m : Moves X z z' 1 0 s) : (Φ.fr z).Equal (Φ.fr z') := by
  have k (a) : Same ((Φ.fr z).θ (X.period z a)) ((Φ.fr z').θ (X.period z' (intMat ℝ s *ᵥ a))) := by
    have := m.same a
    rw [one_mulVec, add_zero] at this
    exact same_trans (same_symm (Φ.theta z _)) (same_trans this (Φ.theta z' _))
  refine ⟨fun w => ?_, fun w => ?_, by simpa using k 0⟩
  · obtain ⟨a, rfl⟩ := (X.period z).surjective w
    exact ⟨_, k a⟩
  · obtain ⟨b, rfl⟩ := (X.period z').surjective w
    obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 (m.unit.map (Int.castRingHom ℝ).mapMatrix) b
    exact ⟨_, same_symm (k a)⟩

end OriginFrameChange
open OriginFrameChange

theorem fSlide (lm : CanonicalThetaHeight.LMoved) : ShiftAndSlideOfConjugation := by
  intro ℓ _ g X Φ T cj
  refine ⟨fun z γ b on u => ?_, fun K _ _ O h x γ P on int u ⟨a, ha, hP⟩ => ?_⟩
  · have ne := (Φ.fr ⟨z, on⟩).ne (X.period z b)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    obtain ⟨-, z', -, -, -, m⟩ := T.move ℂ (RingHom.id ℂ) z ⟨z, on⟩ (X.period z b) _ γ Function.injective_id rfl ⟨i, Ne.isUnit hi⟩
      ⟨ne, 1, (one_smul _ _).symm⟩ u
    obtain ⟨s, hs⟩ := moves_of_moved Φ lm (z := ⟨z, on⟩) u m
    exact ⟨z', s, z'.2, hs⟩
  let z : Pts X := ⟨h ∘ x, (on_comp h).2 on⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (P i)
  have ne : P i ≠ 0 := fun k => hP.1 (funext fun j => by
    have := hi j
    simp only [k, map_zero, le_zero_iff, map_eq_zero] at this
    simp [this])
  have mem (j) : P j / P i ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hi j) zero_le
  have o : Same ((Φ.fr z).θ (X.period z fun i => a i)) ((Φ.fr z).θ (X.period z 0)) := by
    refine (same_iff _ _ _).2 fun i => ?_
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 (congrFun ha i)
    exact ⟨k, by simp [Φ.period, ← hk]⟩
  have sc : Same (h ∘ P) (h.comp O.subtype ∘ fun j => (⟨_, mem j⟩ : O)) :=
    ⟨hP.1, h (P i), funext fun j => by
      have : h (P j) = h (P i) * h (P j / P i) := by rw [← map_mul, mul_div_cancel₀ _ ne]
      exact this⟩
  obtain ⟨x', z', k, e, hJ, m⟩ := T.move O (h.comp O.subtype) (fun j => ⟨x j, int j⟩) z (X.period z 0) (fun j => ⟨_, mem j⟩) γ
    (h.injective.comp Subtype.val_injective) rfl ⟨i, 1, Subtype.ext (div_self ne).symm⟩
    (same_trans (same_symm sc) (same_trans hP (same_trans (Φ.theta z _) o))) u
  obtain ⟨s, hs⟩ := moves_of_moved Φ lm (u.map (h.comp O.subtype).mapMatrix) m
  obtain ⟨z', on'⟩ := z'
  obtain rfl : z' = h ∘ fun j => (x' j : K) := e
  refine ⟨fun j => x' j, (on_comp h).1 on', fun j => (x' j).2, fun τ => conj Φ lm cj z.2 on' hs τ, fun τ τ' s m => ?_⟩
  have J (τ : ℂ →+* ℂ) (f) (hf : f ∈ T.J k) : MvPolynomial.aeval (τ ∘ h ∘ fun j => (x' j : K)) f = 0 := by
    rw [aeval_comp, hJ f hf, map_zero]
  exact congrArg Subtype.val (T.unique k ⟨_, (on_comp τ).2 on'⟩ ⟨_, (on_comp τ').2 on'⟩ (J τ) (J τ') (equal Φ m))

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
