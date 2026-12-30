import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Sector

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {P : Pencil D} {E F N X Q : D} {θ φ γ : ℝ} {Z : ℕ → D} {j y z : ℕ}

theorem Pencil.Gentle.above_down (t : P.Gentle σ) {a b : ℤ} (l : a ≤ b) (h : σ.above θ (P.tw b E)) : σ.above θ (P.tw a E) :=
  (below_imp_iff (σ := σ.toSlicing.comap (P.T a)) (τ := σ.toSlicing.comap (P.T b))).1 (fun _ => t.up l) E h

theorem Pencil.low_tw (P : Pencil D) (y : ℕ) (E) (b a : ℝ) (l : b + π / 12 ≤ a := by angles) :
    low σ b (P.tw y E) ≤ 144 * low σ a E + 144 * y * P.vert σ E :=
  sub_le_iff_le_add'.1 <| P.le_mul_vert σ (by positivity) fun j => by
    obtain ⟨Y, t, k⟩ := P.exists_near σ j y E
    linarith [low_ext σ t b a l, low_le σ a Y]

theorem Pencil.test_tw (P : Pencil D) {τ A} (h : Shear.IsTest σ τ A) (p : 0 ≤ A) (y : ℕ) (E) : |τ (P.tw y E) - τ E| ≤ A * y * P.vert σ E :=
  P.le_mul_vert σ (by positivity) fun j => by
    obtain ⟨Y, t, k⟩ := P.exists_near σ j y E
    grw [h.additive t, add_sub_cancel_left, h.bound, k, mul_assoc]

variable (σ P) in
structure Chain (φ : ℝ) (N Q : D) (Z : ℕ → D) : Prop where
  gentle : P.Gentle σ
  narrow : σ.Between (φ - π / 6) φ N
  below (y : ℕ) : σ.below φ (P.tw y (Z y))
  quot (y : ℕ) : ∃ H, IsExt (Z y) N H ∧ σ.above (φ - π / 2) (P.tw y H) ∧ σ.rk φ (P.tw y H) ≤ σ.rk φ (P.tw y Q)
  step {y z : ℕ} : y ≤ z → ∃ E, IsExt (Z y) (Z z) E ∧ σ.above (φ - π / 2) (P.tw y E) ∧ σ.below (φ - π / 2) (P.tw z E)

theorem exists_chain (t : P.Gentle σ) (f : F ⟶ N) (p : N ⟶ X) (bF : σ.below φ F) (bN : σ.Between (φ - π / 6) φ N) :
    ∃ Z, Chain σ P φ N (cone f) Z ∧ ∀ y : ℕ, ∃ C, IsExt (Z y) X C ∧
      σ.mass (P.tw y C) ≤ low σ (φ - π / 2) (P.tw y (cone f)) + σ.mass (P.tw y (cone (f ≫ p))) := by
  let s (y : ℕ) := σ.toSlicing.comap (P.T y)
  choose Z i h using fun y => IsTri.cocone (toCone f ≫ (s y).hiπ (φ - π / 2) _)
  choose u v k e _ using fun y => (tri_cone f).octahedral_cocone ((s y).isTri (φ - π / 2) _) (h y)
  have cuts (y : ℕ) : σ.Cuts (φ - π / 2) (P.tw y ((s y).lo (φ - π / 2) (cone f))) (P.tw y (cone f)) (P.tw y ((s y).hi (φ - π / 2) (cone f))) :=
    ⟨((s y).isExt ..).map _, (s y).below_lo .., (s y).above_hi ..⟩
  refine ⟨Z, ⟨t, bN, fun y => ((k y).isExt.map _).below₂ (t.below_tw y bF) (cuts y).below.mono,
    fun y => ⟨_, (h y).isExt, (cuts y).above, by simp [σ.rk_cuts (cuts y)]⟩, fun {y z} l => ?_⟩, fun y => ⟨_, ext_cone (i y ≫ p), ?_⟩⟩
  · have a : (s y).above (φ - π / 2) ((s z).hi (φ - π / 2) (cone f)) := t.above_down (Int.ofNat_le.2 l) (cuts z).above
    obtain ⟨E, _, w⟩ := IsTri.cocone (a.desc ((s z).hiπ _ _))
    obtain ⟨_, _, x, -⟩ := (h y).octahedral_cocone w (s := i z) (by simpa using h z)
    obtain ⟨_, _, x', -⟩ := ((s y).isTri ..).octahedral_cocone w (s := (s z).loι (φ - π / 2) _) (by simpa using (s z).isTri ..)
    exact ⟨E, x.isExt, w.isExt.above₁ ((s y).above_hi ..) a, (x'.isExt.map _).below₃ (t.up (Int.ofNat_le.2 l) (cuts y).below) (cuts z).below⟩
  · have x := (ext_comp (f := u y) (g := i y ≫ p) (h := f ≫ p) (by rw [reassoc_of% e y])).iso₁ (k y).coneIso
    rw [low, σ.mass_iso (cuts y).loIso]; exact σ.isNorm.le₃ (x.map _)

namespace Chain
variable (h : Chain σ P φ N Q Z)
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

theorem start : 0 ≤ ρ 0 ∧ 0 ≤ ι 0 := by
  obtain ⟨H, t, a, -⟩ := h.quot 0
  have b : σ.Between (φ - π / 6) φ (P.tw (0 : ℕ) (Z 0)) := ⟨(t.map _).above₁ (h.narrow.above.of_iso (P.zero N).symm) a, h.below 0⟩
  exact ⟨σ.proj_nonneg b.mono, σ.proj_nonneg b.mono⟩

theorem exists_quot (y : ℕ) : ∃ H, IsExt (P.tw y (Z y)) (P.tw y N) H ∧ σ.Between (φ - π / 2) φ H ∧ σ.proj φ H ≤ σ.rk φ (P.tw y Q) := by
  obtain ⟨H, t, a, l⟩ := h.quot y
  have b : σ.Between (φ - π / 2) φ (P.tw y H) := ⟨a, (t.map _).below₃ (h.below y) (h.gentle.below_tw y h.narrow.below)⟩
  exact ⟨_, t.map _, b, σ.rk_eq_proj (θ := φ) b.mono ▸ l⟩

theorem bounds (v : P.vert σ N ≤ γ) (y : ℕ) : ρ y ≤ σ.mass N + y * γ ∧ ι y ≤ σ.proj (φ - π / 2) N + y * γ ∧
    low σ (φ - 2 * π / 3) (P.tw y (Z y)) ≤ 20736 * (y * γ) := by
  obtain ⟨H, t, b, -⟩ := h.exists_quot y
  have := mul_le_mul_of_nonneg_left v y.cast_nonneg
  have k θ := (abs_le.1 (P.test_tw (Shear.isTest_proj σ θ) zero_le_one y N)).2
  refine ⟨?_, ?_, ?_⟩
  · linarith [σ.proj_additive φ t, σ.proj_nonneg (θ := φ) b.mono, k φ, Shear.proj_le_mass σ φ N]
  · linarith [σ.proj_additive (φ - π / 2) t, σ.proj_nonneg (θ := φ - π / 2) b.mono, k (φ - π / 2)]
  · linarith [low_ext σ t.inv (φ - 2 * π / 3) (φ - π / 3), low_eq_zero (b.above.shift (θ := φ) (-1)) (φ - π / 3),
      P.low_tw (σ := σ) y N (φ - π / 3) (φ - π / 6), low_eq_zero h.narrow.above _ le_rfl]

theorem fib (v : σ.mass (P.fib j N) ≤ γ) (y : ℕ) : low σ (φ - 7 * π / 12) (P.fib j (Z y)) ≤ 144 * γ ∧ -(3 * γ) ≤ ρ' y ∧ -(144 * γ) ≤ ι' y ∧
    σ.mass (P.fib j (Z y)) ≤ ρ' y + 7 * ι' y + 1296 * γ := by
  obtain ⟨H, ⟨i, _, t⟩, a, -⟩ := h.quot y
  obtain ⟨c, -, u⟩ := nine (t.map (P.T (y - 1))) ((t.map (P.T (y - 1))).map (P.T 1)) (P.natural j _)
  replace u := (u.of_iso (P.fib_tw ..).some (P.fib_tw ..).some (.refl _)).inv
  have k : σ.above (φ - π / 2) ((cone c)⟦(-1 : ℤ)⟧) := ((ext_cone c).above₃ (θ := φ - 3 * π / 2) (h.gentle.above_down (by simp) a)
    (a.of_iso (P.add (sub_add_cancel (y : ℤ) 1) H).symm).mono).shift _
  have b := h.gentle.below_fib j (h.below y)
  have l : low σ (φ - 7 * π / 12) (P.fib j (Z y)) ≤ 144 * γ := by
    linarith [low_ext σ u (φ - 7 * π / 12) (φ - π / 2), low_eq_zero k _ le_rfl, low_le σ (φ - π / 2) (P.fib j N)]
  have l' := (low_mono σ _ (φ - 2 * π / 3) (φ - 7 * π / 12)).trans l
  simp only [← P.additive_fib (σ.proj_additive _) j]
  refine ⟨l, ?_, by linarith [neg_low_le b], by linarith [mass_le_proj b]⟩
  have hi := σ.mass_hi_ext u.inv (w := π / 2) (a := φ) ⟨by angles, by angles⟩ le_rfl
  rw [cos_pi_div_two, σ.mass_hi_eq_zero.2 b] at hi
  linarith [σ.proj_additive φ u, σ.proj_additive φ (σ.isExt (φ + π / 2) ((cone c)⟦(-1 : ℤ)⟧)), σ.proj_nonneg (k.between_lo _),
    abs_le.1 (abs_proj σ φ (σ.hi (φ + π / 2) ((cone c)⟦(-1 : ℤ)⟧))), abs_le.1 (abs_proj σ φ (P.fib j N)), σ.mass_hi_le φ ((P.fib j N)⟦(-1 : ℤ)⟧),
    σ.isNorm.shift (P.fib j N) (-1)]

theorem slopes (v : P.vert σ N < γ) (y : ℕ) : -(3 * γ) ≤ ρ' y ∧ -(144 * γ) ≤ ι' y ∧ P.vert σ (Z y) ≤ ρ' y + 7 * ι' y + 1296 * γ :=
  let ⟨j, l⟩ := (P.eventually_le v).exists; let ⟨_, a, b, c⟩ := h.fib l y; ⟨a, b, (P.vert_le σ j _).trans c⟩

theorem window (l : y ≤ z) {s : List ℕ} (e : s.length = (z - y : ℝ)) (v : ∀ j ∈ s, σ.mass (P.fib j N) ≤ γ)
    (u : IsExt (P.tw y (Z z)) (P.tw z (Z z)) (P.fibs (Z z) s)) : σ.below (φ + π / 2) (P.tw y (Z z)) ∧
    ∃ G E, IsExt (P.tw y (Z y)) (P.tw z (Z z)) G ∧ IsExt E G (σ.hi (φ - π / 6) (P.fibs (Z z) s)) ∧ low σ (φ - 2 * π / 3) G ≤ 20736 * ((z - y) * γ) ∧
      σ.mass E ≤ 4 * (ρ z - ρ y - (z - y) * ρ' z) + 11 * ((z - y) * ι' z) + 1727 * (ι z - ι y) + 53749872 * ((z - y) * γ) := by
  obtain ⟨E, t, a, b⟩ := h.step l
  replace t := t.map (P.T y)
  have b' : σ.below (φ + π / 2) (P.tw y E) := (h.gentle.down (Int.ofNat_le.2 l) b).mono
  have lo := P.fibre_sum_le_length_mul (E := Z z) (l := s) (low σ (φ - 7 * π / 12)) (low_eq_zero (.zero (isZero_zero D)) _ le_rfl) (fun _ _ => (low_biprod ..).le)
    fun j m => (h.fib (v j m) z).1
  have bY : σ.below φ (P.fibs (Z z) s) := u.below₃ (t.below₂ (h.below y).mono b') (h.below z)
  have pr θ : σ.proj θ (P.fibs (Z z) s) = (z - y) * P.slope (σ.proj θ) (Z z) := by
    have := σ.proj_additive θ u
    rw [P.additive_tw (σ.proj_additive θ), P.additive_tw (σ.proj_additive θ)] at this; linarith
  generalize P.fibs (Z z) s = Y at *
  rw [e] at lo
  obtain ⟨G, tG, tE⟩ := t.assoc u
  obtain ⟨R, t₁, t₂⟩ := tE.assoc' (σ.isExt (φ - π / 6) Y)
  have lG : low σ (φ - 2 * π / 3) G ≤ 20736 * ((z - y) * γ) := by
    linarith [low_ext σ tE (φ - 2 * π / 3) (φ - 7 * π / 12), low_eq_zero a (φ - 7 * π / 12)]
  refine ⟨t.below₂ (h.below y).mono b', G, R, tG, t₂, lG, ?_⟩
  have oY := low_le_proj bY
  rw [low] at oY
  have cut := σ.isExt (φ - π / 6) Y
  linarith [mass_le_wide (t₁.below₂ b' (σ.below_lo _ Y).mono), low_ext σ t₂.inv (φ - π / 3) (φ - π / 6),
    low_eq_zero ((σ.above_hi (φ - π / 6) Y).shift (θ := φ) (-1)) (φ - π / 6), low_le_proj (tG.below₃ (h.below y) (h.below z)),
    low_mono σ Y (φ - 2 * π / 3) (φ - 7 * π / 12), pr φ, pr (φ - π / 2), σ.proj_additive φ tG, σ.proj_additive φ t₂, σ.proj_additive φ cut,
    σ.proj_additive (φ - π / 2) tG, σ.proj_additive (φ - π / 2) t₂, σ.proj_additive (φ - π / 2) cut,
    abs_le.1 (abs_proj σ φ (σ.lo (φ - π / 6) Y)), abs_le.1 (abs_proj σ (φ - π / 2) (σ.lo (φ - π / 6) Y))]

end Chain
end FormsAsCovers.Rate.Fast
