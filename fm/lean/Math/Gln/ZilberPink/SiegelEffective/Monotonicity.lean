import Gln.ZilberPink.SiegelEffective.EffectiveHeightBound.PowerBounds

set_option autoImplicit false
noncomputable section
namespace SiegelEffective
open SiegelZilberPink MvPolynomial
variable {g M : ℕ}

theorem TightIdealReductionAt.mono {b b' : ℕ} (h : TightIdealReductionAt g M b) (hb : b ≤ b') : TightIdealReductionAt g M b' := fun τ k 𝔫 X h1 h2 h3 h4 h5 =>
  let ⟨τ₁, k₁, a, b, c, d⟩ := h τ k 𝔫 X h1 h2 h3 h4 h5
  ⟨τ₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)), c, fun N₁ e =>
    let ⟨N, k1, k2⟩ := d N₁ e; ⟨N, k1, k2.trans (Nat.pow_le_pow_right (by omega) hb)⟩⟩
theorem LemSat.mono {c C C' : ℝ} (h : LemSat g c C) (hC : C ≤ C') : LemSat g c C' := fun 𝔩 τ N h1 h2 h3 =>
  let ⟨v, k1, k2⟩ := h 𝔩 τ N h1 h2 h3; ⟨v, fun a b => (k1 a b).trans (by gcongr), k2⟩

theorem Bound.mono {C C' : ℕ → ℕ → ℕ} {κ κ' : ℕ} (h : Bound g M C κ) (hC : ∀ δ e, C δ e ≤ C' δ e) (h1 : ∀ δ, 1 ≤ C' δ 1)
    (hκ : κ ≤ κ') : Bound g M C' κ' := fun Γ hΓ V hV => ⟨(h Γ hΓ V hV).1, fun δ D e K he hK hc => by
  obtain ⟨a, b, c⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, _, k, -⟩ := hK
    exact le_trans Module.finrank_pos k
  have k1 : (C δ e : ℝ) * (D : ℝ) ^ (1 / (e : ℝ)) ≤ C' δ e * (D : ℝ) ^ (1 / (e : ℝ)) := by gcongr; exact hC δ e
  have k2 : ((C δ 1 * D : ℝ)) ^ κ ≤ (C' δ 1 * D : ℝ) ^ κ' :=
    (by gcongr; exact hC δ 1 : _ ≤ (C' δ 1 * D : ℝ) ^ κ).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos (h1 δ) hD) hκ)
  refine ⟨a, b.trans k1, fun W hW => ?_⟩
  obtain ⟨d, S, s1, γ, 𝔥, s2, s3⟩ := c W hW
  refine ⟨fun x => ?_, S, s1, γ, 𝔥, s2, fun A hA => Submodule.span_mono ?_ (s3 A hA)⟩
  · obtain ⟨e', P, p1, p2⟩ := d x
    exact ⟨e', P, p1.trans k1, p2⟩
  · rintro B ⟨b1, Z, b2, b3⟩
    exact ⟨b1, Z, b2, fun i j => (b3 i j).trans k2⟩⟩

theorem tw_le_ack (k x : ℕ) : powerTower k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, tw_succ, pow_add]
    have h1 : 2 ^ powerTower k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ powerTower k x = z at h1 ⊢
    omega
theorem E_le_ack {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, E_succ]
    refine (tw_le_ack _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem powerTower_mul_pow_eight_le (n : ℕ) {x b₁ b₂ δ e : ℕ} (bx : Big x) (x1 : b₁ ≤ x) (x2 : b₂ ≤ x) (x3 : δ ≤ x) (x4 : e ≤ x) :
    (powerTower 3 b₁ * (powerTower (n + 27) (δ + 1 + 16 * b₁ * e + b₂) + 1)) ^ 8 ≤ powerTower (n + 40) x := by
  have y1 : powerTower 3 b₁ ≤ powerTower (n + 31) x := (tw_mono 3 x1).trans (tw_mono_left (by omega) x)
  have y2 : powerTower (n + 27) (δ + 1 + 16 * b₁ * e + b₂) ≤ powerTower (n + 31) x := by
    have : Le 4 x (δ + 1 + 16 * b₁ * e + b₂) :=
      Le.add (Le.add (Le.add (Le.atom x3) Le.num) (Le.mul (Le.mul Le.num (Le.atom x1)) (Le.atom x4))) (Le.atom x2)
    rw [show n + 31 = n + 27 + 4 from rfl, ← tw_tw (n + 27) 4]
    exact tw_mono _ (this bx)
  have by' := bx.tw (n + 31)
  rw [show n + 40 = 9 + (n + 31) by ring, ← tw_tw 9]
  generalize powerTower (n + 31) x = y at *
  generalize powerTower 3 b₁ = z at *
  generalize powerTower (n + 27) _ = w at *
  have : Le 9 y ((z * (w + 1)) ^ 8) := Le.pow (Le.mul (Le.atom y1) (Le.add (Le.atom y2) Le.num)) Le.num
  exact this by'

theorem top (hq : ∀ g M, 0 < M → ∀ T, T ∈ QuarterTransversals g M ↔ SiegelHeightBound.Qtr T) : EffectiveTheoremFromIntermediates := by
  intro good frame lems pkg tc cnt est eqn ht cx g M hM hd
  have gd := good g M hM hd
  generalize hb : E 20 M = b at gd
  have bg := gd.big
  obtain ⟨e1, e2⟩ := est g M b gd
  have lv : SiegelHeightBound.IsGoodLevelWithMarking g M := ⟨dvd_trans ⟨4, rfl⟩ gd.dvd, ⟨_, gd.lvl, hq g M hM⟩, gd.gal, _, e1⟩
  have h := ht g M _ lv ⟨gd.mono (le_E 30 b), e1, (eqn g M b gd lv).mono (up le_rfl)⟩
  rw [E_E] at h
  have c := cx g M _ (bg.E _) (up0 _ gd.g_le) hM (up0 _ gd.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_E] at c
  have lo := gd.low.trans gd.le.1
  have t := tc g M _ (up0 _ lo) (pkg g M b gd)
  rw [E_E] at t
  have rp : (0 : ℝ) < N.red g := by exact_mod_cast N.red_pos g
  have f := frame g M _ N.IsJacobiReduced _ _ _ gd.lvl gd.gal gd.as (le_trans (by norm_num) (bg.E _)) (up0 _ gd.le.1) (up0 _ gd.le.2)
    (one_div_pos.2 rp) gd.red.1 gd.red.2.1 ((lems g _ b bg gd.g_le (one_div_pos.2 rp)
      (by rw [one_div, inv_inv]; exact_mod_cast gd.red.2.2)).mono (upR le_rfl)) c (cnt g M _ hM (up0 _ lo) t)
  have k : E 74 b ≤ kap M := by
    rw [← hb, E_E]
    exact (E_le_ack (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine f.mono (fun δ e => ?_) (fun δ => Nat.two_pow_pos _)
    (le_trans (step bg (Le.mul Le.num (Le.atom le_rfl))) k)
  unfold SiegelTowerBound
  generalize kap M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + e + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have x2 : E (1 + 2) b ≤ δ + e + κ := (up le_rfl).trans x1
  have x3 : δ ≤ δ + e + κ := by omega
  have x4 : e ≤ δ + e + κ := by omega
  have bx : Big (δ + e + κ) := (bg.E _).mono x1
  exact powerTower_mul_pow_eight_le _ bx x1 x2 x3 x4

end SiegelEffective
