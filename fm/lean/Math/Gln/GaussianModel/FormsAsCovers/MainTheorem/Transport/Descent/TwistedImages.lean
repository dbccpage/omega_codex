import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Descent.ConeTests

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing ZeroObject FormsAsCovers.Rate.Fast
open RamanujanBound.Descent hiding Pencil

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {P : Pencil D} {E F N M Q Y : D} {φ ψ γ a c ω B η μ : ℝ} {Z : ℕ → D} {j y z n : ℕ} {τ : D → ℝ} {g : Cost D}

variable (σ P) in
structure Images (φ : ℝ) (N Q : D) (Z : ℕ → D) : Prop where
  gentle : P.Gentle σ
  below (y : ℕ) : σ.below φ (P.tw y (Z y))
  quot (y : ℕ) : ∃ H, IsExt (Z y) N H ∧ σ.above (φ - π / 2) (P.tw y H) ∧ Nonempty (σ.hi (φ - π / 2) (P.tw y Q) ≅ P.tw y H)
  step {y z : ℕ} : y ≤ z → ∃ E, IsExt (Z y) (Z z) E ∧ σ.above (φ - π / 2) (P.tw y E) ∧ σ.below (φ - π / 2) (P.tw z E)

theorem exists_images (t : P.Gentle σ) (bF : σ.below φ F) : IsExt F N Q → ∃ Z, Images σ P φ N Q Z := by
  rintro ⟨f, q, tri⟩
  let s (y : ℕ) := σ.toSlicing.comap (P.T y)
  choose Z i h using fun y => IsTri.cocone (q ≫ (s y).hiπ (φ - π / 2) _)
  choose u v k e _ using fun y => tri.octahedral_cocone ((s y).isTri (φ - π / 2) _) (h y)
  have cuts (y : ℕ) : σ.Cuts (φ - π / 2) (P.tw y ((s y).lo (φ - π / 2) Q)) (P.tw y Q) (P.tw y ((s y).hi (φ - π / 2) Q)) :=
    ⟨((s y).isExt ..).map _, (s y).below_lo .., (s y).above_hi ..⟩
  refine ⟨Z, t, fun y => ((k y).isExt.map _).below₂ (t.below_tw y bF) (cuts y).below.mono,
    fun y => ⟨_, (h y).isExt, (cuts y).above, ⟨(cuts y).hiIso⟩⟩, fun {y z} l => ?_⟩
  have a : (s y).above (φ - π / 2) ((s z).hi (φ - π / 2) Q) := t.above_down (Int.ofNat_le.2 l) (cuts z).above
  obtain ⟨E, _, w⟩ := IsTri.cocone (a.desc ((s z).hiπ _ _))
  obtain ⟨_, _, x, -⟩ := (h y).octahedral_cocone w (s := i z) (by simpa using h z)
  obtain ⟨_, _, x', -⟩ := ((s y).isTri ..).octahedral_cocone w (s := (s z).loι (φ - π / 2) _) (by simpa using (s z).isTri ..)
  exact ⟨E, x.isExt, w.isExt.above₁ ((s y).above_hi ..) a, (x'.isExt.map _).below₃ (t.up (Int.ofNat_le.2 l) (cuts y).below) (cuts z).below⟩

variable (σ P) in
def Fibred (M N : D) (τ g : D → ℝ) (n : ℕ) (B γ : ℝ) : Prop := ∀ ⦃φ Z H⦄ ⦃y z : ℕ⦄, |φ| ≤ π / 12 → y ≤ z → z ≤ n → IsExt Z N H →
  σ.above (φ - π / 2) (P.tw z H) → σ.below φ (P.tw z Z) → Made σ M (P.tw z Z) → ∀ e > 0, ∃ Y, ∃ ψ ∈ Icc (φ - π / 6) (φ - π / 12),
    IsExt (P.tw y Z) (P.tw z Z) Y ∧ Made σ M Y ∧ low σ (φ - 7 * π / 12) Y ≤ γ ∧ τ (σ.hi ψ Y) ≤ B * σ.mass Y + g (σ.hi ψ Y) + e

theorem exists_fib_above (t : P.Gentle σ) {Z H : D} {θ} (j) (a : σ.above θ (P.tw y H)) : IsExt Z N H → ∃ K, IsExt K (P.fib j Z) (P.fib j N) ∧ σ.above θ K := by
  rintro ⟨i, _, s⟩
  obtain ⟨c, -, u⟩ := nine (s.map (P.T (y - 1))) ((s.map (P.T (y - 1))).map (P.T 1)) (P.natural j _)
  exact ⟨_, (u.of_iso (P.fib_tw ..).some (P.fib_tw ..).some (.refl _)).inv, ((ext_cone c).above₃ (θ := θ - π) (t.above_down (by simp) a)
    (a.of_iso (P.add (sub_add_cancel (y : ℤ) 1) H).symm).mono).shift _⟩

namespace Images
variable (h : Images σ P φ N Q Z)
include h

set_option quotPrecheck false
local notation "ρ" y:max => σ.proj φ (P.tw (y : ℕ) (Z y))
local notation "ι" y:max => σ.proj (φ - π / 2) (P.tw (y : ℕ) (Z y))
local notation "ρ'" y:max => P.slope (σ.proj φ) (Z y)
local notation "ι'" y:max => P.slope (σ.proj (φ - π / 2)) (Z y)

theorem concave (l : y ≤ z) : ρ y + (z - y) * ρ' z ≤ ρ z ∧ ρ z ≤ ρ y + (z - y) * ρ' y := by
  obtain ⟨E, t, a, b⟩ := h.step l
  obtain ⟨n, e⟩ := Int.le.dest (Int.ofNat_le.2 l)
  have lo := σ.proj_nonneg (θ := φ) ⟨a, (h.gentle.down (Int.ofNat_le.2 l) b).mono⟩
  have hi := σ.proj_nonneg (θ := φ - π) ⟨((h.gentle.above_tw n a).of_iso (P.add e E)).mono, b.mono⟩
  have add := σ.proj_additive φ
  rw [σ.proj_sub_pi] at hi
  constructor <;> linarith [add (t.map (P.T y)), add (t.map (P.T z)), P.additive_tw add y (Z z), P.additive_tw add z (Z z),
    P.additive_tw add y (Z y), P.additive_tw add z (Z y)]

theorem rise (y : ℕ) : ι y + ι' y ≤ ι (y + 1) := by
  obtain ⟨E, t, a, b⟩ := h.step (y.le_add_right 1)
  have add := σ.proj_additive (φ - π / 2)
  have e := P.additive_tw add (y + 1 : ℕ) (Z y)
  have e' := P.additive_tw add y (Z y)
  rw [Nat.cast_add_one (R := ℝ)] at e
  linarith [add (t.map (P.T (y + 1 : ℕ))), σ.proj_nonneg (θ := φ - π / 2) (E := P.tw (y + 1 : ℕ) E) ⟨((Turns.above h.gentle a).of_iso (P.add rfl E)).mono, b.mono⟩]

theorem slopes (v : P.vert σ N < γ) (y : ℕ) : -(3 * γ) ≤ ρ' y ∧ -(144 * γ) ≤ ι' y := by
  obtain ⟨j, v⟩ := (P.eventually_le v).exists
  obtain ⟨H, t, a, -⟩ := h.quot y
  obtain ⟨K, u, k⟩ := exists_fib_above h.gentle j a t
  have b := h.gentle.below_fib j (h.below y)
  simp only [← P.additive_fib (σ.proj_additive _) j]
  refine ⟨?_, by linarith [neg_low_le b, low_ext σ u (φ - 2 * π / 3) (φ - π / 2), low_eq_zero k _ le_rfl, low_le σ (φ - π / 2) (P.fib j N)]⟩
  have hi := σ.mass_hi_ext u.inv (w := π / 2) (a := φ) ⟨by angles, by angles⟩ le_rfl
  rw [cos_pi_div_two, σ.mass_hi_eq_zero.2 b] at hi
  linarith [σ.proj_additive φ u, σ.proj_additive φ (σ.isExt (φ + π / 2) K), σ.proj_nonneg (k.between_lo _),
    abs_le.1 (abs_proj σ φ (σ.hi (φ + π / 2) K)), abs_le.1 (abs_proj σ φ (P.fib j N)), σ.mass_hi_le φ ((P.fib j N)⟦(-1 : ℤ)⟧),
    σ.isNorm.shift (P.fib j N) (-1)]

theorem monotone (v : P.vert σ N < γ) : Monotone fun y : ℕ => ι y + 144 * γ * y :=
  monotone_nat_of_le_succ fun y => by rw [Nat.cast_add_one (R := ℝ)]; linarith [h.rise y, h.slopes v y]

theorem grows (v : P.vert σ N < γ) (l : y ≤ z) (top : z ≤ n) : ρ y ≤ ρ z + 3 * (n * γ) ∧ ι y ≤ ι z + 144 * (n * γ) := by
  have e : (z - y) * γ ≤ n * γ := mul_le_mul_of_nonneg_right (by rify at top; linarith [y.cast_nonneg (α := ℝ)]) (((P.isSemi σ).nonneg N).trans v.le)
  have := h.monotone v l
  exact ⟨by linarith [h.concave l, mul_le_mul_of_nonneg_left (h.slopes v z).1 (sub_nonneg.2 (Nat.cast_le.2 l))], by linarith⟩

theorem window (l : y ≤ z) (u : IsExt (P.tw y (Z z)) (P.tw z (Z z)) Y) (lo : low σ (φ - 7 * π / 12) Y ≤ γ) (m' : φ - π / 6 ≤ ψ) (m : ψ ≤ φ - π / 12) :
    σ.below (φ + π / 2) (P.tw y (Z z)) ∧ σ.mass Y ≤ ρ z - ρ y + 7 * ((z - y) * ι' z) + 9 * γ ∧
    ∃ G E, IsExt (P.tw y (Z y)) (P.tw z (Z z)) G ∧ IsExt E G (σ.hi ψ Y) ∧ σ.mass G ≤ ρ z - ρ y + 7 * (ι z - ι y) + 1296 * γ ∧
      σ.mass E ≤ 4 * (ρ z - ρ y - (z - y) * ρ' z) + 31 * ((z - y) * ι' z) + 1727 * (ι z - ι y) + 373283 * γ := by
  obtain ⟨E, t, a, b⟩ := h.step l
  replace t := t.map (P.T y)
  have b' : σ.below (φ + π / 2) (P.tw y E) := (h.gentle.down (Int.ofNat_le.2 l) b).mono
  have bY : σ.below φ Y := u.below₃ (t.below₂ (h.below y).mono b') (h.below z)
  have pr θ : σ.proj θ Y = (z - y) * P.slope (σ.proj θ) (Z z) := by
    have := σ.proj_additive θ u
    rw [P.additive_tw (σ.proj_additive θ), P.additive_tw (σ.proj_additive θ)] at this; linarith
  obtain ⟨G, tG, tE⟩ := t.assoc u
  obtain ⟨R, t₁, t₂⟩ := tE.assoc' (σ.isExt ψ Y)
  have lG : low σ (φ - 2 * π / 3) G ≤ 144 * γ := by
    linarith [low_ext σ tE (φ - 2 * π / 3) (φ - 7 * π / 12), low_eq_zero a (φ - 7 * π / 12)]
  have lY := (low_mono σ Y (φ - 2 * π / 3) (φ - 7 * π / 12)).trans lo
  have bG := tG.below₃ (h.below y) (h.below z)
  refine ⟨t.below₂ (h.below y).mono b', by linarith [mass_le_proj bY, pr φ, pr (φ - π / 2), h.concave l], G, R, tG, t₂,
    by linarith [mass_le_proj bG, σ.proj_additive φ tG, σ.proj_additive (φ - π / 2) tG], ?_⟩
  have oY := (low_mono σ Y _ _ m).trans (low_le_six bY)
  rw [low] at oY
  have cut := σ.isExt ψ Y
  linarith [mass_le_wide (t₁.below₂ b' (σ.below_lo _ Y).mono), low_ext σ t₂.inv (φ - π / 3) (φ - π / 6),
    low_eq_zero ((σ.above_hi ψ Y).shift (θ := φ) (-1)) (φ - π / 6), low_le_proj bG,
    pr φ, pr (φ - π / 2), σ.proj_additive φ tG, σ.proj_additive φ t₂, σ.proj_additive φ cut,
    σ.proj_additive (φ - π / 2) tG, σ.proj_additive (φ - π / 2) t₂, σ.proj_additive (φ - π / 2) cut,
    abs_le.1 (abs_proj σ φ (σ.lo ψ Y)), abs_le.1 (abs_proj σ (φ - π / 2) (σ.lo ψ Y))]

variable (small : |φ| ≤ π / 12) (good : ∀ y ≤ n, IsPart σ M (P.tw y N) ∧ Light σ g c ω 1 (P.tw y N))
include small good

theorem part (l : y ≤ n) : IsPart σ M (P.tw y (Z y)) ∧ Light σ g c ω 2 (P.tw y (Z y)) := by
  obtain ⟨H, t, a, -⟩ := h.quot y
  obtain ⟨_, _⟩ := abs_le.1 small
  exact ⟨(good y l).1.sub (t.map _) (h.below y).mono a.mono, (good y l).2.sub (t.map _) (h.below y) a⟩

variable (next : OnCones σ M τ g a) (fib : Fibred σ P M N τ g n B (144 * (n * γ))) (B0 : 0 ≤ B) (ω0 : 0 < c ^ 12 * ω)
include next fib B0 ω0

theorem test_window (l : y ≤ z) (top : z ≤ n) :
    |τ (P.tw z (Z z)) - τ (P.tw y (Z y))| ≤ a * (ρ z - ρ y + 7 * (ι z - ι y) + 1296 * (144 * (n * γ))) + c ^ 12 * ω ∧
    τ (P.tw z (Z z)) ≤ τ (P.tw y (Z y)) + B * (ρ z - ρ y + 7 * ((z - y) * ι' z) + 9 * (144 * (n * γ))) +
      a * (4 * (ρ z - ρ y - (z - y) * ρ' z) + 31 * ((z - y) * ι' z) + 1727 * (ι z - ι y) + 373283 * (144 * (n * γ))) + 3 * (c ^ 12 * ω) := by
  obtain ⟨H, t, hi, -⟩ := h.quot z
  obtain ⟨⟨p, i⟩, q, j⟩ := And.intro (h.part small good (l.trans top)) (h.part small good top)
  obtain ⟨Y, ψ, ⟨m, m'⟩, u, made, lo, test⟩ := fib small l top t hi (h.below z) q.1 _ ω0
  obtain ⟨b, mY, G, E, tG, tE, mG, mE⟩ := h.window l u lo m m'
  obtain ⟨_, _⟩ := abs_le.1 small
  obtain ⟨S, v, w⟩ := u.assoc' (σ.isExt ψ Y)
  have k := j.quot w (v.below₂ b (σ.below_lo ψ Y).mono) (σ.above_hi ψ Y)
  have e := next.three p q ⟨made.hi ψ, ((u.below₃ b (h.below z)).between_hi ψ).mono⟩ tG tE ((i.right tG j).left tE k) mE
  refine ⟨by simpa only [next.additive tG, add_sub_cancel_left] using next.two p q tG (i.right tG j) mG, ?_⟩
  linarith [abs_le.1 e, next.additive tG, next.additive tE, (k.mono 12).le, mul_le_mul_of_nonneg_left mY B0]

theorem test_le (v : P.vert σ N < γ) {K J k : ℕ} (K2 : 2 ≤ K) (hn : n = K * (2 ^ (J + 1) * 1)) (hk : 2 * k ≤ n) (flat : ι n - ι 0 ≤ η) (total : ρ n - ρ 0 ≤ μ)
    (fine : μ ≤ K * η) (start : (K + 1) * |ρ' 0| ≤ η) (stop : ρ n - ρ k ≤ η) (slack : 10 ^ 8 * ((J + 1) * K * (n * γ)) ≤ η) :
    τ (P.tw k (Z k)) ≤ τ (P.tw (0 : ℕ) (Z 0)) + B * (μ + 20 * η) + a * (2000 * η) + 3 * ((J + 1) * K) * (c ^ 12 * ω) := by
  have γ0 := ((P.isSemi σ).nonneg N).trans v.le
  have s0 : 0 ≤ n * γ := by positivity
  have K1 : (2 : ℝ) ≤ K := mod_cast K2
  have a0 := next.nonneg
  have tiny : n * γ ≤ (J + 1) * K * (n * γ) := le_mul_of_one_le_left s0 (by nlinarith [J.cast_nonneg (α := ℝ)])
  let V (y : ℕ) := (ρ y - y * ρ' y) / K
  obtain ⟨y, z, -, first, half, top, -, -, main⟩ := ladder (h.monotone v) (κ := 7 * B + 31 * a) (by positivity) K2 one_pos hn
    (φ := fun y => τ (P.tw y (Z y)) - B * ρ y - a * (16 * V y + 1727 * ι y)) (e := (9 * B + 373283 * a) * (144 * (n * γ)) + 3 * (c ^ 12 * ω))
    fun y z _ l top short _ _ _ => by
      have d : (0 : ℝ) ≤ z - y := sub_nonneg.2 (mod_cast l)
      have i : (z - y) * ι' z ≤ (z - y) * (ι (z + 1) + 144 * γ * (z + 1 : ℕ) - (ι z + 144 * γ * z)) :=
        mul_le_mul_of_nonneg_left (by rw [Nat.cast_add_one (R := ℝ)]; linarith [h.rise z]) d
      have j : ρ z - ρ y - (z - y) * ρ' z ≤ 4 * (V z - V y) := by
        obtain rfl | lt := l.eq_or_lt
        · simp
        obtain ⟨c₁, c₂⟩ := h.concave l
        have p : 0 ≤ ρ' y - ρ' z := nonneg_of_mul_nonneg_right (by linarith) (sub_pos.2 (Nat.cast_lt.2 lt) : (0 : ℝ) < z - y)
        rify [l] at short
        rw [← sub_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right short p]
      linarith [(h.test_window small good next fib B0 ω0 l top).2, mul_le_mul_of_nonneg_left i B0, mul_le_mul_of_nonneg_left i a0, mul_le_mul_of_nonneg_left j a0]
  have yn : y ≤ n := by grw [hn, ← Nat.succ_le_of_lt (Nat.one_lt_two_pow J.succ_ne_zero)]; omega
  have g₁ := h.grows v y.zero_le yn
  have g₂ := h.grows v yn le_rfl
  have g₃ := h.grows (n := n) v k.zero_le (by omega)
  have g₄ := h.grows v top le_rfl
  have begin : ρ y - ρ 0 ≤ η := by
    have := (h.concave y.zero_le).2
    have e : y * ρ' 0 ≤ (K + 1) * |ρ' 0| := by grw [le_abs_self (ρ' 0)]; gcongr; norm_cast; omega
    rw [Nat.cast_zero (R := ℝ)] at this; linarith
  have dV : V z - V y ≤ 2 * η := by
    have := (h.concave y.zero_le).1
    have e : z * γ ≤ n * γ := by gcongr
    rw [Nat.cast_zero (R := ℝ)] at this
    rw [← sub_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (h.slopes v z).1 z.cast_nonneg, mul_le_mul_of_nonneg_right K1 (by linarith : 0 ≤ η)]
  have e₁ := abs_le.1 (h.test_window small good next fib B0 ω0 y.zero_le yn).1
  have e₂ := abs_le.1 (h.test_window small good next fib B0 ω0 (by omega : k ≤ z) top).1
  have b₁ : ρ z - ρ y + 14 * (ι n - ι 0 + 144 * (n * γ)) + 1296 * ((J + 1) * K * (n * γ) - n * γ) ≤ μ + 20 * η := by linarith
  have b₂ : ρ y - ρ 0 + 7 * (ι y - ι 0) + (ρ z - ρ k + 7 * (ι z - ι k)) + 2 * 1296 * 144 * (n * γ) + 16 * (V z - V y) + 1727 * (ι z - ι y) +
      62 * (ι n - ι 0 + 144 * (n * γ)) + 373283 * 144 * ((J + 1) * K * (n * γ) - n * γ) ≤ 2000 * η := by
    simp only [Nat.cast_zero] at begin flat g₁ g₃ ⊢
    linarith only [begin, stop, flat, dV, g₁.2, g₂.2, g₃.2, g₄, slack, tiny, s0]
  simp only [Nat.cast_zero] at main b₁ b₂ e₁ ⊢
  linarith only [mul_le_mul_of_nonneg_left b₁ B0, mul_le_mul_of_nonneg_left b₂ a0, main, e₁.2, e₂.1, ω0]

end Images

end FormsAsCovers.Summit.Transport
