import Gln.ZilberPink.SiegelEffective.EffectiveHeightGeometry.ScaleBounds
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Endomorphisms
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Ideals
import Gln.ZilberPink.Siegel.HeightBound.GenericPoint.Gram
import Gln.ZilberPink.Siegel.HeightBound.GenericPoint.Steps.Part02
import Gln.ZilberPink.Siegel.HeightBound.Generation.Span
import Gln.ZilberPink.Siegel.HeightBound.Endomorphisms.TensorTrace
import Gln.ZilberPink.Siegel.HeightBound.Endomorphisms.Conjugation
import Gln.ZilberPink.Siegel.HeightBound.Endomorphisms.Orbits
import Gln.ZilberPink.Siegel.HeightBound.Endomorphisms.EndomorphismAlgebra
set_option autoImplicit false
noncomputable section
section
open Matrix
namespace SiegelZilberPink.SiegelHeightBound
theorem gram_n : EffectiveGramBound := by
  intro p _ R₀ hR hg₀
  refine ⟨2 * Fintype.card p ^ 2 + 4 * Fintype.card p + 1, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hg₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun B hB => ?_⟩
  set P := Fintype.card p with hP
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hPB : (P : ℝ) + 1 ≤ B ^ P := by
    have h1 : ((P + 1 : ℕ) : ℝ) ≤ ((2 ^ P : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := P)
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hB P)
  have hfac : ∀ n ≤ P, (n.factorial : ℝ) ≤ B ^ (P * P) := fun n hn => by
    have h1 : (n.factorial : ℝ) ≤ (P : ℝ) ^ P := by
      exact_mod_cast (Nat.factorial_le hn).trans (Nat.factorial_le_pow P)
    calc (n.factorial : ℝ) ≤ (P : ℝ) ^ P := h1
      _ ≤ (B ^ P) ^ P := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) P
      _ = B ^ (P * P) := by rw [← pow_mul]
  have hb1 : (1 : ℝ) ≤ (P : ℝ) * B ^ 2 + 1 := by
    have : (0 : ℝ) ≤ (P : ℝ) * B ^ 2 := by positivity
    linarith
  have hpow : ∀ n ≤ P, ((P : ℝ) * B ^ 2 + 1) ^ n ≤ B ^ (P * (P + 2)) := fun n hn => by
    have hB2 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
    have h1 : (P : ℝ) * B ^ 2 + 1 ≤ B ^ (P + 2) := by
      rw [pow_add]; nlinarith
    calc ((P : ℝ) * B ^ 2 + 1) ^ n ≤ ((P : ℝ) * B ^ 2 + 1) ^ P := pow_le_pow_right₀ hb1 hn
      _ ≤ (B ^ (P + 2)) ^ P := pow_le_pow_left₀ (by linarith) h1 P
      _ = B ^ (P * (P + 2)) := by rw [← pow_mul, mul_comm]
  constructor
  · intro n x hx hli t μ ht i
    have hnP : n ≤ P := by
      have := hli.fintype_card_le_finrank
      simpa [Module.finrank_fintype_fun_eq_card] using this
    have hp : Nonempty p := by
      rw [← Fintype.card_pos_iff, ← hP]; have := i.2; omega
    obtain ⟨a⟩ := hp
    have hμ : 0 ≤ μ := (abs_nonneg _).trans (ht a)
    have h := abs_coeff_le_gram_explicit B hB1 x hx hli t μ ht i
    have hn' : (n : ℝ) ≤ B ^ P := by
      have : (n : ℝ) ≤ P := by exact_mod_cast hnP
      linarith
    have hP' : (P : ℝ) ≤ B ^ P := by linarith
    refine h.trans ?_
    calc ((n : ℝ) * (n.factorial * ((P : ℝ) * B ^ 2 + 1) ^ n)) * ((P : ℝ) * B * μ)
        ≤ (B ^ P * (B ^ (P * P) * B ^ (P * (P + 2)))) * (B ^ P * B * μ) := by
          gcongr
          · exact hfac n hnP
          · exact hpow n hnP
      _ = B ^ (2 * P ^ 2 + 4 * P + 1) * μ := by
          rw [← pow_succ, ← pow_add, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          ring
  · intro s hs
    obtain ⟨Δ, hΔ, hΔb, hΔz⟩ := exists_gram_denominator_smul_mem_span B hB1 s hs
    refine ⟨Δ, hΔ, hΔb.trans ?_, hΔz⟩
    calc (P.factorial : ℝ) * ((P : ℝ) * B ^ 2 + 1) ^ P ≤ B ^ (P * P) * B ^ (P * (P + 2)) :=
          mul_le_mul (hfac P le_rfl) (hpow P le_rfl) (by positivity) (by positivity)
      _ = B ^ (P * P + P * (P + 2)) := (pow_add _ _ _).symm
      _ ≤ B ^ (2 * P ^ 2 + 4 * P + 1) := pow_le_pow_right₀ hB1 (by nlinarith)
end SiegelZilberPink.SiegelHeightBound
end

section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
theorem gp_n : OrbitGeneralPosition → EffectiveGramBound → GPn := by
  classical
  intro pos gram g R₀ hR hg₀
  let p := (SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)
  have b₀ : Fintype.card p ≤ SiegelEffective.E 1 R₀ := SiegelEffective.step0 hR (SiegelEffective.Le.card4 (SiegelEffective.Le.atom hg₀))
  obtain ⟨c₀, b₁, hc₀⟩ := gram p _ (hR.E 1) b₀
  rw [SiegelEffective.E_E] at b₁
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 2) b₀)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 2) b₁)
    refine SiegelEffective.up (SiegelEffective.step (k := 2) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  let u : MatrixTensorSquare₂ g ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ MatrixTensorSquare₂ g ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : LinearModFour fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (pow_add_one_mul_le_add_two_pow K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | DvdEntries l (φ (y (γ * w j)))}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ a b
  let ψ : (p → ℤ) →+ ℤ := (AddMonoidHom.mk' (fun z : MatrixTensorSquare₂ g ℤ => z a b) fun _ _ => rfl).comp
    (φ.comp ((AddMonoidHom.id _ + 4 • M).comp u'))
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) a b := fun ε => by
    rw [hM]
    rfl
  have h2 := hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _)
  have h3 : ∀ z ∈ Submodule.span ℤ ((fun j => u (y (w j))) '' s), (l : ℤ) ∣ ψ z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      rw [hψ]
      exact (Set.mem_toFinset.1 (hsub hj)) a b
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add]; exact dvd_add h h'
    | smul r _ _ h => rw [map_zsmul]; exact Dvd.dvd.mul_left h r
  have h4 := h3 _ h2
  rw [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  refine ((Nat.prime_iff_prime_int.1 hl).dvd_or_dvd h4).resolve_left fun h => hN ?_
  exact (Int.natCast_dvd_natCast.1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩))
end SiegelZilberPink.SiegelHeightBound
end

section
set_option linter.deprecated false
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g : ℕ}
theorem effectiveSpanBound_of : AdjointTensorIdentities → EffectiveSpanBound := by
  intro ten g R₀ hR hg₀
  obtain ⟨hmul, hone, -⟩ := ten g
  set N := Fintype.card (SymplecticIndex g × SymplecticIndex g) with hN
  refine ⟨Module.finrank ℝ (MatrixTensorSquare₂ g ℝ) + 2 * (N + 2), (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hg₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    rw [Module.finrank_matrix, Module.finrank_self, hN]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : Bd 1 (1 : MatrixTensorSquare₂ g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* Sp g, (∀ a ∈ A, Bd B (τ a).1 ∧ Bd B (τ a)⁻¹.1) → ∀ k γ, Word A k γ →
        Bd (B ^ ((N + 2) * k)) (AdjointTensor (τ γ)) ∧ Bd (B ^ ((N + 2) * k)) (AdjointTensor (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, hLA, rfl⟩
      suffices h : Bd (B ^ ((N + 2) * L.length)) (AdjointTensor (τ L.prod)) ∧ Bd (B ^ ((N + 2) * L.length)) (AdjointTensor (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨entryBound_mono h.1 this, entryBound_mono h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [hone] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => hLA x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (hLA δ List.mem_cons_self)
        have h6 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨entryBound_mono (entryBound_mul₂ (entryBound_adjointTensor h4 h5) h2) h6,
          entryBound_mono (entryBound_mul₂ h3 (entryBound_adjointTensor h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (MatrixTensorSquare₂ g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨entryBound_mono (entryBound_mul₂ (entryBound_mul₂ h2 hy) h4) ?_, entryBound_mono h2 h5, entryBound_mono h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (MatrixTensorSquare₂ g ℝ) * (k + 1))])
  set o : G → MatrixTensorSquare₂ g ℤ := fun γ => AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : MatrixTensorSquare₂ g ℤ, tR (a * b) = tR a * tR b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (MatrixTensorSquare₂ g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // Word A k γ} => tR (o γ))
  have wm : ∀ k m γ, k ≤ m → Word A k γ → Word A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := exists_succ_le_of_monotone_submodule U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, wm _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have hstep : ∀ a γ, tR (o (a * γ)) = tR (AdjointTensor (σ a)) * tR (o γ) * tR (AdjointTensor (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have hall : ∀ γ ∈ Submonoid.closure A, tR (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [hstep]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (tR (AdjointTensor (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (tR (AdjointTensor (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, hstep _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // Word A k γ} => tR (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => wm _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (hsp.symm.le (hall γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end SiegelZilberPink.SiegelHeightBound
end

section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem effectiveTensorProjectorBound_of : L1 → L3 → L4 → L5 → AdjointTensorIdentities → TensorPosDefForm → EffectiveTensorProjectorBound := fun l1 _ l4 l5 _ t2 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hg₀)
    refine SiegelEffective.upR (SiegelEffective.le_E_succ_of_realScaleLe (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, q1, q2, q3⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, a6⟩ := l5 g 𝔩 τ hn
  obtain ⟨b1, b2, b3, b4⟩ := a6 N v hp
  change ∀ Y, app (tR v) Y ∈ _ at b1
  change ∀ Y ∈ _, app (tR v) Y = _ at b2
  change ∀ Y Z, (app (tR v) Y * Z).trace = (Y * app (tR v) Z).trace at b3
  change ∀ Y, app (tR v) _ = _ * app (tR v) Y - app (tR v) Y * _ at b4
  change ∀ A B, vc A ⬝ᵥ H *ᵥ vc B = _ at q3
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have hv : tR v * tR v = (N : ℝ) • tR v := app_ext fun Y => by rw [app_mul, app_smul, b2 _ (b1 Y)]
  have hJ := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ rs 𝔩, ∀ B, vc Y ⬝ᵥ H *ᵥ vc B = (cx τ * Y * cx τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (isSymplecticLie_of_mem_realSpan₂ l4 hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * cx τ * B * cx τ) = Y * cx τ * B * cx τ := by
      linear_combination (norm := noncomm_ring) -(hJ * Y * cx τ * B * cx τ)
    rw [q3, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (tR v)ᵀ * H * tR v = (N : ℝ) • ((tR v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (b1 (un x)) (un y)
    have e2 := k _ (b1 (un x)) (app (tR v) (un y))
    rw [← b3, b2 _ (a1 _ (b1 (un x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (tR v *ᵥ x) ⬝ᵥ H *ᵥ (tR v *ᵥ y) = _ • ((tR v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (tR v)ᵀ * H = H * tR v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, transpose_eq_of_posSemidef₂ hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := proj_facts hH hN hs hv
  refine ⟨app_ext fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((l4 g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α 𝔩' hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [adTensorDifference_apply, app_sub, app_mul, app_adTensor, app_zero, b4, sub_self]
  · rw [q1, q1]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (tr_pos hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine bd_mono (bd_cast.1 (f2 _ (q2 B h).1 (q2 B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => app z (toR A)) hx
    simp only [adTensorDifference_apply, app_sub, app_mul, app_adTensor, app_zero, b2 _ (ratMatrixToReal_mem_realSpan hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((rs 𝔩).smul_mem_iff hN.ne').1 (e ▸ b1 _)
  · obtain ⟨c1, c2⟩ := hp.2 (app (AdjointTensor α⁻¹) A)
    have e : ∀ (β : Sp g) X, toQ (app (AdjointTensor β) X) = AdR ℚ β (toQ X) := fun β X => by
      rw [app_adjointTensor, toQ_mul, toQ_mul]; rfl
    rw [app_mul, app_mul, e]
    refine ⟨(mem_iff_adjointAction_mem_of_conjugate hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (AdR ℚ α⁻¹ Y) ((mem_iff_adjointAction_mem_of_conjugate hc _).2 (by rwa [adjointAction_adjointAction_inv]))
    rw [← trace_adjointAction α, adjointAction_map_mul, adjointAction_map_sub, adjointAction_adjointAction_inv, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← adjointAction_adjointAction_inv α (toQ A)]
    simp only [AdR, mul_smul_comm, smul_mul_assoc]
end SiegelZilberPink.SiegelHeightBound.G
end

section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem effectiveTensorCongruenceBound_of : CongruentFormsTraceBound → TensorPosDefForm → TensorProjectorBound → EffectiveTensorCommutatorBound := fun cong t2 t3 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, t3⟩ := t3 g
  set P : ℕ := Fintype.card (SymplecticIndex g × SymplecticIndex g) with hP
  obtain ⟨c, e₁, hc⟩ := SiegelEffective.exists_const_mul_pow_le_pow ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hg₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    rw [e₁, hP]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, q1, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := t3 𝔩 τ N v hn hp
  let φ : Module.End ℝ (MatrixTensorSquare₂ g ℝ) := LinearMap.mulRight ℝ (tR v) - LinearMap.mulLeft ℝ (tR v)
  have hφ : ∀ y, φ y = y * tR v - tR v * y := fun _ => rfl
  have hφ' : ∀ y, φ (tR y) = tR (y * v - v * y) := fun y => by rw [tR_sub, tR_mul, tR_mul, hφ]
  have cm : Commute (AdTensorDifference (cx τ) (cx τ)) φ := by
    ext1 y
    rw [adTensorDifference_apply] at d0
    simp only [Module.End.mul_apply, adTensorDifference_apply, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : realSpanTensor (Set.range x) = Submodule.span ℝ (Set.range fun i => tR (x i)) := by
    rw [realSpanTensor, ← Set.range_comp]; rfl
  let Gz : Matrix (Fin n) (Fin n) ℤ := of fun i j => bT (x i) (x j)
  let Az : Matrix (Fin n) (Fin n) ℤ := of fun i j => bT (x i * v - v * x i) (x j * v - v * x j)
  have := cong _ (bl (SymplecticTensorSquare g ℝ) (SymplecticTensorSquare g ℝ)) (thT (cx τ)) φ n (fun i => tR (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix Gz) ((Int.castRingHom ℝ).mapMatrix Az)
    (fun u w => (q1 u w).trans ((tr_symm (transpose_eq_of_posSemidef₂ hH.inv.posSemidef) (transpose_eq_of_posSemidef₂ hH.posSemidef) _ _).trans (q1 w u).symm))
    (fun u hu => (tr_pos hH.inv hH hu).trans_eq (q1 u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := tensorToReal_mem_realSpanTensor (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [thT, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨intCast_bT_eq_bT_tR _ _, by rw [hφ', hφ']; exact intCast_bT_eq_bT_tR _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact map_mem_of_mem_realSpanTensor φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix Gz).adjugate * (Int.castRingHom ℝ).mapMatrix Az).trace =
      ((Gz.adjugate * Az).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(Gz.adjugate * Az).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix Gz i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := bd_trace (bd_mul (bd_mul (bd_mul (bd_cast.2 (hx i)) bd_W) (bd_tr (bd_cast.2 (hx j)))) bd_W)
      refine ((congrArg abs (intCast_bT_eq_bT_tR (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => dvdEntries_mul_left _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => dvdEntries_mul_right (dvdEntries_mul_right (dvdEntries_mul_right (hl i) _) _) _ p p
end SiegelZilberPink.SiegelHeightBound.G
end

section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem commute_or_exists_bounded_dvd (spn : EffectiveSpanBound) (cg : EffectiveTensorCommutatorBound) (g R₀ : ℕ) (hR : SiegelEffective.Big R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ SiegelEffective.E 4 R₀ ∧
    ∀ (G : Type) [Group G] (σ σ' : G →* Sp g) (A : Set G)
    (y : MatrixTensorSquare₂ g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → Bd B y → GeneratorsBounded σ A B → GeneratorsBounded σ' A B → Nor 𝔥 τ → IsProj 𝔥 N v →
    (N : ℝ) ≤ B → Stab (AdTensorDifference (cx τ) (cx τ)) (tensorOrbit σ σ' A y) → (∀ z ∈ realSpanTensor (tensorOrbit σ σ' A y), z * tR v = tR v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ tensorOrbit σ σ' A y, DvdEntries l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, b₁, spn⟩ := spn g R₀ hR hg₀
  obtain ⟨c₂, b₂, cg⟩ := cg g R₀ hR hg₀
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 3) b₁)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 3) b₂)
    refine SiegelEffective.up (SiegelEffective.step (k := 3) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := spn G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => AdjointTensor (σ (w i)) * y * AdjointTensor (σ' (w i))⁻¹) ⊆ tensorOrbit σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : realSpanTensor (Set.range fun i => AdjointTensor (σ (w i)) * y * AdjointTensor (σ' (w i))⁻¹) = realSpanTensor (tensorOrbit σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (map_mem_of_mem_realSpanTensor LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (le_pow_succ_of_two_le hB _)) (hN.trans (le_pow_succ_of_two_le hB _))
    (fun i => bd_mono (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem r2_n : L1 → AdjointTensorIdentities → EffectiveSpanBound → TensorProjectorBound → EffectiveTensorCommutatorBound → R2n := fun l1 _ spn t3 cg g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := commute_or_exists_bounded_dvd spn cg g R₀ hR hg₀
  obtain ⟨_, -, t3⟩ := t3 g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := tensorOrbit (ρ false) (ρ false) A (adT ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (realSpanTensor Λ).comap (adL ℝ), AdR ℝ (ρ false γ) x ∈ (realSpanTensor Λ).comap (adL ℝ) := fun γ x hx => by
    change adT (_ : Mat g ℝ) ∈ realSpanTensor Λ
    rw [adTensor_adjointAction]; exact mul_mul_mem_realSpanTensor (adjointTensor_mul_mem_tensorOrbit (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (map_mem_of_mem_realSpanTensor _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, isSymplecticLie_map_intCast h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, m2, m3⟩ => ⟨m, m1, m2, fun l hl => m3 l ?_⟩
  · obtain ⟨Z, z1, z2⟩ := F.split false
    have m := tensorToReal_mem_realSpanTensor hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [conj_sub, tensorToReal_adTensor, cast_sub] at m ⊢
    have := z2 _ hU s hs _ m
    have e := z1 (γ * T * γ⁻¹)
    have e' := symplecticCast_inv_mul (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [adTensorDifference_apply, ← adTensor_commutator]
    change adT (_ : Mat g ℝ) ∈ realSpanTensor Λ at this
    convert this using 2
    unfold AdR at e
    generalize spR ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize spR ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (t3 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change adT (_ : Mat g ℝ) ∈ realSpanTensor Λ
    rw [← tensorToReal_adTensor]; exact tensorToReal_mem_realSpanTensor mem_tensorOrbit_self
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := isSymplecticLie_map_intCast h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := tr_pos a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * qf (s false) * xᵀᵀ * 1 = 0 := by
        unfold IsSymplecticLie at k
        rw [transpose_transpose, qf]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * cx (s false) * h2'
          - k * cx (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [conj_sub] using hl γ
theorem r1_n : L1 → AdjointTensorIdentities → EffectiveSpanBound → TensorProjectorBound → EffectiveTensorCommutatorBound → CommutingComplexStructuresLimit → R1n := fun l1 _ spn t3 cg fc g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := commute_or_exists_bounded_dvd spn cg g R₀ hR hg₀
  obtain ⟨_, -, t3⟩ := t3 g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := adjointTensor_mul_mem_pairOrbit (ρ := ρ) gen
  have sb : Stab (AdTensorDifference (cx b) (cx b)) (pairOrbit ρ A) := map_mem_of_mem_realSpanTensor _ _ (pairOrbit_induction
    (by rw [tR_one, adTensorDifference_apply, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((fc g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have ss : Stab (AdTensorDifference (cx (s false)) (cx (s false))) (pairOrbit ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (sb y hy)
    rwa [Dd_sub_sub, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : GeneratorsBounded (MonoidHom.fst (Sp g) (Sp g)) (pairGenerators ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : GeneratorsBounded (MonoidHom.snd (Sp g) (Sp g)) (pairGenerators ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (bd_mono bd_one (by linarith)) s1 s2 hn hp hN ss).imp
    (fun h => ⟨cx (s true) - cx (s false), isSymplecticLie_sub₂ ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (eq_of_complexStructure_commute l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, m2, m3⟩ => ⟨m, m1, m2, fun l v' hl => m3 l (dvdEntries_commutator_of_mem_pairOrbit hl)⟩
  · refine (t3 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [adTensor_adjointAction]
    refine mul_mul_mem_realSpanTensor (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (tensorToReal_mem_realSpanTensor mem_tensorOrbit_self)
    rwa [tR_one, adTensorDifference_apply, mul_one, one_mul, ← adTensor_sub, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e
end SiegelZilberPink.SiegelHeightBound.G
end

section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem end_n (l1 : L1) (l2 : L2) (l3 : L3) (l4 : L4) (l9 : L9) (l10 : TightHullExists) (l11 : SpecialDomainsAdmissible) (l12 : LieTransportOfStructure) (idl : EffectiveIdealBound) :
    EffectiveNormaliserIdealBound := fun g R₀ hR hg₀ => by
  obtain ⟨c, b₁, idl⟩ := idl g R₀ hR hg₀
  refine ⟨c, SiegelEffective.up b₁, fun G _ ρ 𝒯 𝔥 𝔥' N F s hs τ hτ ha ⟨x, x1, x2, x3⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, nor⟩ := core l1 l2 l3 l4 l12 F 𝔥.normalizer hs (realSpan_mono₂ 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, k1, k2, k3, k4⟩ := (l10 g 𝔫 _).1 (nor s hs)
  have pf := ((l10 g 𝔨 _).2 k2).2.1
  have hJ := ((l1 g).1 _ hn.1).1
  have an : ∀ Y, Y ∈ anti (s false) ↔ cx (s false) * Y + Y * cx (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ mt (s false) := k2.2 _ fun Y ⟨y1, y2⟩ => by
    have y3 := ((mem Y).1 (realSpan_mono₂ k1 y1)).2 1
    rw [map_one, adjointAction_one] at y3
    have y4 := commutator_mem_of_mem_realSpan (((l4 g).2.2.1 𝔥 Y).1 y3) _ ha.1.2.2
    have y5 := commutator_mem_of_mem_realSpan (x := cx (s false)) (U := rs (mt (s false))) (fun A hA => by
      have := commutator_mem_of_mem_realSpan (x := toR A) (U := rs (mt (s false))) (fun B hB => by
        have := ratMatrixToReal_mem_realSpan (ha.2 A hA B hB)
        rwa [ratMatrixToReal_sub, ratMatrixToReal_mul, ratMatrixToReal_mul] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ y4
    have y6 := (an Y).1 y2
    refine ((rs (mt (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert y5 using 1
    linear_combination (norm := noncomm_ring) hJ * Y + 3 * Y * hJ - 2 * y6 * cx (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (l11 g _).2.1 𝔥' ha'.1
  have m2 : 𝔨 ≤ 𝔥' := m1.trans (((l4 g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have m3 : mt (τ false) ≤ 𝔫.normalizer :=
    ((l4 g).2.2.2.2 _ ha'.1.1).2 _ (((l4 g).2.2.1 𝔫 _).2 (nor τ hτ).2.2)
  obtain ⟨N', n1, n2⟩ := idl 𝔥' 𝔨 _ N hn k2.1 m2 (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (jac pf (fun a h => k4 (jac pf (fun a h => m3 (ha'.2 y hy a (m2 h))) k1 a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => x3 ?_, k2, m1, n2, by exact_mod_cast n1⟩
  have := (((l9 g 𝔫 _ (nor s hs)).2.2.2.1 𝔨 k2.1).1.1 k3.symm.subset)
    ⟨commutator_mem_of_mem_realSpan (nor s hs).2.2 x ((mem x).2 ⟨x1, x2⟩), (an _).2 (by linear_combination (norm := noncomm_ring) hJ * x - x * hJ)⟩
  have z := map_mem_of_mem_realSpan (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm
end SiegelZilberPink.SiegelHeightBound.G
end
