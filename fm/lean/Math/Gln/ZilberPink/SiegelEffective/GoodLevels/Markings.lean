import Gln.ZilberPink.Siegel.GaloisAction.MarkingsExistence
import Gln.ZilberPink.Siegel.AxSchanuel.Assembly.Theta
import Gln.ZilberPink.Siegel.ModularFormStatements

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex

theorem gal1At (l1 : L1) (l2 : L2) {g M₁ M₂ : ℕ} (hB : ∀ M, 0 < M → M₁ ∣ M → 4 ∣ M ∧ ∃ 𝒯, Base g M 1 𝒯)
    (hC : ∀ L, 0 < L → M₂ ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
      σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ siegel g, ∃ τ' ∈ siegel g, ∃ κ : ℂ, κ ≠ 0 ∧
        ∀ y : SymplecticIndex g → ℤ, σ (th τ fun i => (y i : ℚ) / L) = κ * th τ' fun i => (((dg g k *ᵥ y) i : ℤ) : ℚ) / L)
    {M : ℕ} (hM : 0 < M) (hd : M₁ * M₂ ∣ M) : GaloisMarkingExistsAtLevel g M := by
  intro σ τ hτ
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have hLL : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have hLL2 : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (hLL h) 2)
  have hL1 : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => sig_root σ (hL2 n)
  have : ∀ n, ∃ t ∈ siegel g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ IntegralVectors (SymplecticIndex g) →
      σ (thC τ y) = s * thC t (mc (dg g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [th_div, th_div, ← mc_mulVec_cz, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs hv using this
  have : ∀ n, ∃ δ : Mat g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ MatrixCongruentMod (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, thC (t (n + 1)) y = κ * thC (t n) (mc δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := sig_root σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ IntegralVectors (SymplecticIndex g) → σ (thC τ (mc (dg g k') *ᵥ z)) = s m * thC (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (diagonalBlock_mul_congruent_one (hL2 n) (sig_dvd (hL2 m) (hLL2 hm) (hk m)) hk').exists_mulVec_eq_add_smul_of_congruent dvd_rfl hz
        rw [hv m _ (smul_intMatrix_mulVec_mem_integralVectors _ (smul_mem_integralVectors_of_dvd (hLL hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (datum l1 (ht m)).per hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, thetaNull_eq_complexTheta, thetaNull_eq_complexTheta, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (lev_mem (hL n) _), a (n + 1) n.le_succ _ (lev_mem (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := th_act l1 l2 γ (ht (n + 1)) (chi_cong l1 (B.cong γ hγ))
    rw [← e] at h
    have hsp := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.cong γ hγ with c | c
    · exact ⟨γ.1, hsp, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using hsp, cg_iff.2 (by rw [map_neg, cg_iff.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, complexTheta_neg, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → Mat g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have P1 : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, thC (t n) y = c * thC (t 0) (mc (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → Mat g ℤ := fun n => P n * dg g (k n)
  have v1 : ∀ a b, a ≤ b → MatrixCongruentMod (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : rho (2 * Lv a) (P a) = rho (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, cg_iff.1 ((d2 b).of_dvd (Nat.mul_dvd_mul_left 2 (hLL h))), map_one, mul_one]
    have h2 := (Cg_dg_of_cast_eq (g := g) (ex_div_eq (hL2 a) ((hk a).symm.trans (sig_dvd (hL2 b) (hLL2 h) (hk b))))).of_dvd (hL1 a)
    rw [cg_iff, map_mul, map_mul, h1, cg_iff.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ IntegralVectors (SymplecticIndex g) → σ (thC τ y) = s 0 * thC (t 0) (mc (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := P1 n
    have a : ∀ y, (Lv n : ℂ) • y ∈ IntegralVectors (SymplecticIndex g) → σ (thC τ y) = s n * c * thC (t 0) (mc (v n) *ᵥ y) := fun y hy => by
      rw [hv n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.chi τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [thetaNull_eq_complexTheta, ← map_ne_zero σ] at h0
    have hy := lev_mem hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).exists_mulVec_eq_add_smul_of_congruent (N := M) (by simp [Lv]) hy
    have a1 := hv 0 _ (smul_mem_integralVectors_of_dvd (hML 0) hy)
    have a2 := a _ (smul_mem_integralVectors_of_dvd (hML n) hy)
    rw [← one_mul (dg g (k 0)), ← P0, e, (datum l1 (ht 0)).per (smul_intMatrix_mulVec_mem_integralVectors _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let ix : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have i1 : ∀ N, 0 < N → N ∣ 2 * Lv (ix N) := fun N hN => by
    simp only [ix]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (ix N), mark_iff.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (ix N),
    sig_dvd (hL2 _) ((i1 N hN).trans (hL1 _)) (hk _), cg_iff.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (smul_mem_integralVectors_of_dvd ?_ hy)⟩, k 0, by simp [ix, v, P0, dg], ?_⟩
  · rcases le_total (ix N) (ix N') with h | h
    · exact (v1 _ _ h).of_dvd (i1 N (Nat.pos_of_dvd_of_pos b a))
    · exact cg_iff.2 (cg_iff.1 ((v1 _ _ h).of_dvd (b.trans (i1 N' a)))).symm
  · calc _ = (dg g (k (ix N)))ᵀ * ((P (ix N))ᵀ * J (Fin g) ℤ * P (ix N)) * dg g (k (ix N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(P1 _).1, transpose_diagonalTwist_mul_J_mul]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (i1 N' a)))
  · have := sig_dvd (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (hL1 0)) (hk 0)
    exact_mod_cast this


end SiegelZilberPink.ThetaGaloisAction

namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem asAt (j2 : J2) (a1d : A1d) (t3 : T3) (conn : ThetaConnectionExists) (asu : AxSchanuelUniformisation) {g M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hL : Lvl g M 𝒯) : ASat g M := by
  classical
  rintro τ c₀ ⟨hol, hs, t1, ht1, hne⟩ h0
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (upperTriangleCoords (τ t)) = τ t := fun t ht => (j2 g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, upperTriangleCoords (τ t) ∈ HS g := fun t ht => by
    show sym _ ∈ siegel g
    rw [hsym t ht]
    exact hs t ht
  have hJ : ∀ t ∈ ball (0 : ℂ) 1, SiegelComplexStructureOfCoords (upperTriangleCoords (τ t)) = cx (τ t) := fun t ht => by
    unfold SiegelComplexStructureOfCoords
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => upperTriangleCoords (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (hol p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (upperTriangleCoords (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, hsp, hnor, hev, s, hind, hdim⟩ := asu g _ U (fun t => upperTriangleCoords (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht1
    exact hne (by rw [← hsym _ ht1, ← hsym _ hz]; exact congrArg sym this))
  have h3 := t3 g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz hnor (a1d g 𝔫).1 hev
  refine ⟨𝔫, ⟨hs 0 hz, hsp, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← hJ 0 hz]
    exact hnor _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← hJ 0 hz, ← hJ t ht]
    exact (h3 t ht).2.1
  · have h1 := card_le_of_rk s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := card_le_of_rk s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (SiegelComplexStructureOfCoords (upperTriangleCoords (τ 0))) = anti (τ 0) := by rw [anti_eq, SiegelComplexStructureOfCoords, hsym 0 hz]
    unfold md rs
    rw [← h5]
    beta_reduce at hdim
    omega


end SiegelZilberPink.AxSchanuelOnArc
