import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Chain
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.GeometricSequence

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {P : Pencil D} {E F N X Q M : D} {φ γ w q c ω m η a b A B : ℝ} {Z : ℕ → D} {p y z n : ℕ} {St : D → Prop} {g τ : D → ℝ}

variable (σ P) in
inductive Made (φ : ℝ) (X : D) : ℕ → D → Prop
  | base : Made φ X 0 X
  | zero : Made φ X 0 0
  | iso {k l A B} : Made φ X k A → (A ≅ B) → k ≤ l → Made φ X l B
  | sum {k A B} : Made φ X k A → Made φ X k B → Made φ X (k + 1) (A ⊞ B)
  | sub {k A E B} : Made φ X k E → IsExt A E B → σ.below φ A → σ.above (φ - π / 2) B → Made φ X (k + 1) A
  | quot {k A E B} : Made φ X k A → Made φ X k E → IsExt A E B → σ.below φ A → Made φ X (k + 1) B
  | hi {k E} (θ) : Made φ X k E → θ ≤ φ → Made φ X (k + 1) (σ.hi θ E)
  | up {k E} : Made φ X k E → σ.below φ E → Made φ X (k + 1) (P.tw 1 E)

theorem Made.mono (h : Made σ P φ X y E) (l : y ≤ z := by omega) : Made σ P φ X z E := h.iso (.refl _) l

theorem Made.tw (h : Made σ P φ X z E) (t : P.Gentle σ) (b : σ.below φ E) (y : ℕ) : Made σ P φ X (z + y) (P.tw y E) := by
  induction y with
  | zero => exact h.iso (P.zero E).symm le_rfl
  | succ y ih => exact (ih.up (t.below_tw y b)).iso (P.add rfl E) le_rfl

theorem Made.made_fibreSum (h : ∀ j, Made σ P φ X z (P.fib j E)) (l : List ℕ) : Made σ P φ X (z + l.length) (P.fibs E l) := by
  induction l with
  | nil => exact Made.zero.mono
  | cons j l ih => exact ih.sum (h j).mono

variable (σ) in
structure Good (φ : ℝ) (St : D → Prop) (g : D → ℝ) (ω : ℝ) (E : D) : Prop where
  mem : St E
  below : σ.below φ E
  gauge : g E ≤ ω
  low : low σ (φ - 2 * π / 3) E ≤ ω

variable (σ P) in
def OnFibres (τ : D → ℝ) (B : ℝ) : Prop := ∀ V ψ, ∃ᶠ j in atTop, |τ (σ.hi ψ (P.fib j V))| ≤ B * σ.mass (P.fib j V)

variable (σ P) in
structure Small (g : D → ℝ) (w q γ ω m : ℝ) (p n : ℕ) (N : D) : Prop where
  vert : P.vert σ N < γ
  gauge : g N ≤ ω
  mass : σ.mass N ≤ m
  le_ω : n * γ ≤ ω
  le_m : n * γ ≤ m
  narrow : w * m ≤ ω
  short : q ≤ w * p

theorem Small.pos (s : Small σ P g w q γ ω m p n N) : 0 < γ := ((P.isSemi σ).nonneg N).trans_lt s.vert

theorem Small.slack (s : Small σ P g w q γ ω m p n N) (l : y ≤ n) : 0 ≤ y * γ ∧ y * γ ≤ n * γ ∧ n * γ ≤ ω ∧ n * γ ≤ m :=
  have := s.pos; ⟨by positivity, by gcongr, s.le_ω, s.le_m⟩

theorem Small.powers (s : Small σ P g w q γ ω m p n N) (l : 1 ≤ c) : 0 ≤ ω ∧ ω ≤ c * ω ∧ c * ω ≤ c ^ 2 * ω ∧ c ^ 2 * ω ≤ c ^ 3 * ω := by
  have : 0 ≤ ω := by linarith [s.slack le_rfl]
  exact ⟨this, le_mul_of_one_le_left this l, by gcongr; nlinarith, by gcongr <;> simp [l]⟩

variable (G : IsGauge σ P g w q c) (s : Small σ P g w q γ ω m p n N) (st : Made σ P φ M 3 N)

include G s in
theorem Small.gauge_tw (l : y ≤ n) : g (P.tw y N) ≤ 2 * (c * ω) := by
  have := zero_le_one.trans G.one_le
  have : y * c * P.vert σ N ≤ c * ω := by grw [s.vert.le, ← s.le_ω, ← (s.slack l).2.1]; linarith
  linarith [G.tw y N, s.gauge, s.powers G.one_le]

include G s st in
theorem Small.good (t : P.Gentle σ) (b : σ.Between (φ - π / 6) φ N) (l : y ≤ n) : Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) (P.tw y N) := by
  have := s.powers G.one_le
  refine ⟨(st.tw t b.below y).mono, t.below_tw y b.below, by linarith [s.gauge_tw G l], ?_⟩
  grw [P.low_tw y N (φ - 2 * π / 3) (φ - π / 6), low_eq_zero b.above _ le_rfl, s.vert.le]; linarith [s.slack l]

namespace Chain
variable (h : Chain σ P φ N Q Z)

set_option quotPrecheck false
local notation "ρ" y:max => σ.proj φ (P.tw (y : ℕ) (Z y))
local notation "ι" y:max => σ.proj (φ - π / 2) (P.tw (y : ℕ) (Z y))
local notation "ρ'" y:max => P.slope (σ.proj φ) (Z y)
local notation "ι'" y:max => P.slope (σ.proj (φ - π / 2)) (Z y)

include h s in
theorem sizes (l : y ≤ n) : 0 ≤ ρ y - y * ρ' y ∧ -(3 * m) ≤ y * ρ' y ∧ ρ y ≤ 2 * m ∧ σ.mass (P.tw y (Z y)) ≤ 200000 * m := by
  have := h.bounds s.vert.le y
  have := s.slack l
  have k := (h.concave y.zero_le).1
  rw [Nat.cast_zero (R := ℝ)] at k
  exact ⟨by linarith [h.start], by linarith [mul_le_mul_of_nonneg_left (h.slopes s.vert y).1 y.cast_nonneg], by linarith [s.mass],
    by linarith [s.mass, mass_le_proj (h.below y), Shear.proj_le_mass σ (φ - π / 2) N]⟩

include h s in
theorem fibres_le {d : ℝ} (d0 : 0 ≤ d) (k : d ≤ y) (l : y ≤ n) (t : d * ι' y ≤ 300 * m) : d * (ρ' y + 7 * ι' y + 1296 * γ) ≤ 4000 * m := by
  have := mul_le_mul_of_nonneg_right k (show 0 ≤ ρ' y + 1296 * γ by linarith [h.slopes s.vert y, s.pos])
  linarith [h.sizes s l, s.slack l]

include h st in
theorem made (l : y ≤ n) : Made σ P φ M (n + 4) (P.tw y (Z y)) :=
  let ⟨_, u, b, _⟩ := h.exists_quot y; ((st.tw h.gentle h.narrow.below y).sub u (h.below y) b.above).mono

include h s G st

theorem good (k : p ≤ y) (l : y ≤ n) (t : p * ι' y ≤ 300 * m) :
    Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) (P.tw y (Z y)) ∧ g (P.tw y (Z y)) ≤ 210000 * (c ^ 2 * ω) ∧ q * P.vert σ (Z y) ≤ 4000 * ω := by
  obtain ⟨H, u, b, -⟩ := h.exists_quot y
  have w0 := G.w_nonneg
  have c0 := zero_le_one.trans G.one_le
  have := (P.isSemi σ).nonneg (Z y)
  have := s.powers G.one_le
  have v : q * P.vert σ (Z y) ≤ 4000 * ω := by
    grw [s.short, mul_assoc, (h.slopes s.vert y).2.2, h.fibres_le s p.cast_nonneg (Nat.cast_le.2 k) l t]; linarith [s.narrow]
  have : g (P.tw y (Z y)) ≤ 210000 * (c ^ 2 * ω) := by
    grw [G.cut u (h.below y).mono b.above, s.gauge_tw G l, P.vert_tw, v, (h.sizes s l).2.2.2, mul_left_comm w, s.narrow]; linarith
  exact ⟨⟨(h.made st l).mono, h.below y, by linarith, by linarith [h.bounds s.vert.le y, s.slack l]⟩, this, v⟩

variable (add : TriAdditive τ) (fib : OnFibres σ P τ B) (a0 : 0 ≤ a) (B0 : 0 ≤ B)
  (next : ∀ {X Y C}, IsExt X Y C → Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) X → Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) Y → |τ C| ≤ a * σ.mass C + b)
include add fib a0 B0 next

theorem test_window (k : p ≤ y) (l : y ≤ z) (top : z ≤ n) (ty : p * ι' y ≤ 300 * m) (tz : p * ι' z ≤ 300 * m) (t : (z - y) * ι' z ≤ 300 * m) :
    τ (P.tw z (Z z)) ≤ τ (P.tw y (Z y)) + B * ((z - y) * (ρ' z + 7 * ι' z + 1296 * γ)) +
      a * (4 * (ρ z - ρ y - (z - y) * ρ' z) + 11 * ((z - y) * ι' z) + 1727 * (ι z - ι y) + 53749872 * ((z - y) * γ)) + b := by
  obtain ⟨J, e, v, u⟩ := P.exists_fibre_sum_isExt ((fib (Z z) (φ - π / 6)).and_eventually (P.eventually_le s.vert)) (z - y) (a := y) (b := z) (by omega) (Z z)
  replace e : J.length = (z - y : ℝ) := by rw [e, Nat.cast_sub l]
  obtain ⟨bZ, C, E, tC, tE, lC, mE⟩ := h.window l e (fun j m => (v j m).2) u
  obtain ⟨gy, ly, -⟩ := h.good G s st k (l.trans top) ty
  obtain ⟨gz, lz, vz⟩ := h.good G s st (k.trans l) top tz
  have z0 := isZero_zero D
  have l0 : IsZero (σ.lo (φ - π / 6) 0) := isZero_lo.2 (.zero z0)
  have mY := P.fibre_sum_le_length_mul (E := Z z) (l := J) σ.mass (σ.mass_zero z0) (by simp) fun j m => (h.fib (v j m).2 z).2.2.2
  have hi E : τ (σ.hi (φ - π / 6) E) = τ E - τ (σ.lo (φ - π / 6) E) := by linarith [add (σ.isExt (φ - π / 6) E)]
  have tY := P.fibre_sum_le_length_mul (E := Z z) (l := J) (fun E => τ (σ.hi (φ - π / 6) E)) (by simp [hi, add.zero z0, add.zero l0])
    (fun A B => by simp only [hi, add.iso (σ.nonempty_lo_biprod _ A B).some, add.biprod]; linarith)
    fun j m => (le_abs_self _).trans ((v j m).1.trans (mul_le_mul_of_nonneg_left (h.fib (v j m).2 z).2.2.2 B0))
  have V := P.isSemi σ
  have vY := P.fibre_sum_le_length_mul (E := Z z) (l := J) (fun E => P.vert σ (σ.lo (φ - π / 6) E)) ((V.iso l0.isoZero).trans V.zero)
    (fun A B => (V.iso (σ.nonempty_lo_biprod _ A B).some).trans_le (V.le_add (.biprod ..))) fun j _ => h.gentle.vert_lo_fib j _ _
  have mz := h.made st top
  have len : J.length ≤ z := Nat.cast_le (α := ℝ).1 (by simp [e])
  have sY := Made.made_fibreSum (fun j => mz.mono.quot ((mz.up gz.below).iso (P.add rfl _) le_rfl) (P.ext j rfl _) gz.below) J
  generalize P.fibs (Z z) J = Y at *
  rw [e] at mY tY
  replace mY := mY.trans (h.fibres_le s (by simpa) (by simp) top t)
  obtain ⟨S, t₁, t₂⟩ := u.assoc' (σ.isExt (φ - π / 6) Y)
  have w0 := G.w_nonneg
  have q0 := G.q_nonneg
  have c0 := zero_le_one.trans G.one_le
  have := s.powers G.one_le
  have mS : σ.mass S ≤ 204000 * m := by linarith [σ.isNorm.le₁ t₂, σ.mass_hi_le (φ - π / 6) Y, h.sizes s top]
  have vS : P.vert σ S ≤ P.vert σ (Z z) := by linarith [V.le_add t₁, P.vert_tw σ y (Z z)]
  have gS : g S ≤ 420000 * (c ^ 3 * ω) := by
    grw [G.cut t₂ (t₁.below₂ bZ (σ.below_lo _ Y).mono).mono (σ.above_hi _ Y), lz, mS, vS, vz, mul_left_comm w, s.narrow]; linarith
  have err := next tE.rot ⟨((h.made st (l.trans top)).quot mz tC gy.below).mono,
    tC.below₃ gy.below gz.below, by linarith [G.le₃ tC], by linarith [s.slack top, s.slack (l.trans top)]⟩
    ⟨(sY.hi _ (by angles)).mono, (u.below₃ bZ gz.below).hi _, by linarith [G.le₃ t₂],
      by linarith [low_eq_zero (σ.above_hi (φ - π / 6) Y) (φ - 2 * π / 3)]⟩
  rw [add.shift_one, abs_neg, σ.isNorm.shift] at err
  linarith [add tC, add tE, le_abs_self (τ E), mul_le_mul_of_nonneg_left mE a0]

theorem exists_ends {K J : ℕ} (K2 : 2 ≤ K) (p0 : 0 < p) (hn : n = K * (2 ^ (J + 1) * p)) (flat : σ.proj (φ - π / 2) N ≤ η) (slack : n * γ ≤ η)
    (fine : m / K ≤ η) : ∃ y z, y ≤ (K + 1) * p ∧ y ≤ n ∧ n ≤ 2 * z ∧ z ≤ n ∧ Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) (P.tw y (Z y)) ∧
      Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) (P.tw z (Z z)) ∧ -(144 * η) ≤ ι z ∧
        τ (P.tw z (Z z)) ≤ τ (P.tw y (Z y)) + B * (4000 * m) + a * (6 * 10 ^ 7 * η) + ((J + 1) * K - 1) * b := by
  let I (y : ℕ) := ι y + 144 * γ * y
  have γ0 := s.pos
  have rise y : ι' y + 144 * γ ≤ I (y + 1) - I y := by simp only [I, Nat.cast_add_one (R := ℝ)]; linarith [h.rise y]
  have mono : Monotone I := monotone_nat_of_le_succ fun y => by linarith [rise y, h.slopes s.vert y]
  have I0 y : 0 ≤ I y := le_trans (by simpa [I] using h.start.2) (mono y.zero_le)
  have In : I n ≤ σ.proj (φ - π / 2) N + 145 * (n * γ) := by simp only [I]; linarith [h.bounds s.vert.le n]
  have Im : I n ≤ 146 * m := by linarith [s.mass, s.le_m, Shear.proj_le_mass σ (φ - π / 2) N]
  have le {d : ℝ} (d0 : 0 ≤ d) y : d * ι' y ≤ d * (I (y + 1) - I y) := mul_le_mul_of_nonneg_left (by linarith [rise y]) d0
  have typ {y} (t : p * (I (y + 1) - I y) ≤ I n - I 0) : p * ι' y ≤ 300 * m := by linarith [le p.cast_nonneg y, I0 0, I0 n]
  have K0 : (0 : ℝ) < K := by positivity
  obtain ⟨y, z, y0, y1, z0, z1, ty, tz, key⟩ := ladder (e := b) (κ := 7 * B + 11 * a) (φ := fun y => τ (P.tw y (Z y)) - B * (ρ y + 1296 * γ * y) -
      a * (16 * ((ρ y - y * ρ' y) / K) + 1727 * ι y + 53749872 * γ * y)) mono (by positivity) K2 p0 hn fun y z k l top near ty tz t => by
    have d0 : (0 : ℝ) ≤ z - y := by simpa
    have := h.test_window G s st add fib a0 B0 next k l top (typ ty) (typ tz) (by linarith [le d0 z, I0 0, I0 n])
    obtain ⟨c₁, c₂⟩ := h.concave l
    have past : ρ z - ρ y - (z - y) * ρ' z ≤ 4 * ((ρ z - z * ρ' z) / K - (ρ y - y * ρ' y) / K) := by
      obtain rfl | lt := l.eq_or_lt; · simp
      have : ρ' z ≤ ρ' y := le_of_mul_le_mul_left (a := (z - y : ℝ)) (by linarith) (by simpa)
      have := mul_le_mul_of_nonneg_right (show (K * (z - y) : ℝ) ≤ 4 * y from mod_cast near) (sub_nonneg.2 this)
      rw [← sub_div, ← mul_div_assoc, le_div_iff₀ K0]; linarith [mul_le_mul_of_nonneg_left c₂ K0.le]
    linarith [mul_le_mul_of_nonneg_left past a0, mul_le_mul_of_nonneg_left c₁ B0, mul_le_mul_of_nonneg_left (le d0 z) a0, mul_le_mul_of_nonneg_left (le d0 z) B0]
  have big : K * (2 * p) ≤ n := by rw [hn]; gcongr; exact Nat.le_self_pow (by simp) 2
  have y2 : y ≤ n := by nlinarith
  have := s.slack y2; have := s.slack z1; have := h.sizes s y2; have := h.sizes s z1
  have iy := I0 y; have iz := I0 z
  simp only [I] at iy iz
  refine ⟨y, z, y1, y2, z0, z1, (h.good G s st y0 y2 (typ ty)).1, (h.good G s st (by nlinarith) z1 (typ tz)).1, by linarith, ?_⟩
  have e₁ : ρ z + 1296 * γ * z - (ρ y + 1296 * γ * y) + 14 * (I n - I 0) ≤ 4000 * m := by linarith [I0 0]
  have d₁ : (ρ z - z * ρ' z) / K ≤ 5 * (m / K) := by rw [← mul_div_assoc]; gcongr; linarith
  have d₂ : 0 ≤ (ρ y - y * ρ' y) / K := div_nonneg (by linarith) K0.le
  have e₂ : 16 * ((ρ z - z * ρ' z) / K - (ρ y - y * ρ' y) / K) + 1727 * (ι z - ι y) + 53749872 * γ * (z - y) + 22 * (I n - I 0) ≤ 6 * 10 ^ 7 * η := by
    linarith [I0 0, h.bounds s.vert.le z]
  linarith [mul_le_mul_of_nonneg_left e₁ B0, mul_le_mul_of_nonneg_left e₂ a0]

end Chain

include G s st in
theorem descend_slice (t : P.Gentle σ) (test : Shear.IsTest σ τ A) (fib : OnFibres σ P τ B) (a0 : 0 ≤ a) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (next : ∀ {X Y C}, IsExt X Y C → Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) X → Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) Y → |τ C| ≤ a * σ.mass C + b)
    (f : F ⟶ N) (u : N ⟶ X) (bF : σ.below φ F) (bN : σ.Between (φ - π / 6) φ N) (bX : σ.Between (φ - π / 6) φ X) (sX : Small σ P g w q γ ω m p n X)
    (stX : Made σ P φ M 3 X) {K J k : ℕ} (K2 : 2 ≤ K) (p0 : 0 < p) (hn : n = K * (2 ^ (J + 1) * p)) (hk : 2 * k ≤ n) (flat : σ.proj (φ - π / 2) N ≤ η)
    (slack : n * γ ≤ η) (fine : m / K ≤ η) (graph : σ.mass (cone (f ≫ u)) ≤ η) (vF : ((K + 1) * p : ℕ) * P.vert σ F ≤ η) (spans : σ.rk φ (P.tw k (cone f)) ≤ η) :
    τ N ≤ τ X + B * (4000 * m) + a * (10 ^ 8 * η) + ((J + 1) * K + 1) * b + 2 * A * ω := by
  obtain ⟨Z, h, first⟩ := exists_chain t f u bF bN
  obtain ⟨y, z, y1, y2, z0, z1, gy, gz, iz, key⟩ := h.exists_ends G s st test.additive fib a0 B0 next K2 p0 hn flat slack fine
  have V := P.isSemi σ
  have sl {N y} (s : Small σ P g w q γ ω m p n N) (l : y ≤ n) : y * P.vert σ N ≤ n * γ := by grw [s.vert.le, (s.slack l).2.1]
  have η0 : 0 ≤ η := (σ.mass_nonneg _).trans graph
  obtain ⟨C, tC, mC⟩ := first y
  obtain ⟨H, tH, bH, -⟩ := h.exists_quot z
  replace vF : y * P.vert σ F ≤ η := le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 y1) (V.nonneg F)) vF
  replace mC : σ.mass (P.tw y C) ≤ 22000 * η := by
    have : σ.above (φ - π / 6) ((cone u)⟦(-1 : ℤ)⟧) := (ext_cone u).inv.above₁ bN.above bX.above
    linarith [P.low_tw (σ := σ) y (cone f) (φ - π / 2) (φ - π / 3), low_ext σ (ext_comp (f := f) (g := u) rfl).inv (φ - π / 3) (φ - π / 6),
      low_eq_zero this _ le_rfl, low_le σ (φ - π / 6) (cone (f ≫ u)), P.mass_tw σ y (cone (f ≫ u)), sl s y2, sl sX y2,
      mul_le_mul_of_nonneg_left (V.le₃ (ext_cone f)) y.cast_nonneg, mul_le_mul_of_nonneg_left (V.le₃ (ext_cone (f ≫ u))) y.cast_nonneg]
  have mH : σ.mass H ≤ 200 * η := by
    obtain ⟨H', t', -, l⟩ := h.exists_quot k
    have kz : k ≤ z := by omega
    have tw θ y := abs_le.1 (P.test_tw (Shear.isTest_proj σ θ) zero_le_one y N)
    linarith [mass_le_quadrant σ bH (by ring), σ.proj_additive φ tH, σ.proj_additive (φ - π / 2) tH, σ.proj_additive φ t', tw φ k, tw φ z, tw (φ - π / 2) z,
      sl s z1, sl s (kz.trans z1), (h.concave kz).1, mul_le_mul_of_nonneg_left (h.slopes s.vert z).1 (show (0 : ℝ) ≤ z - k by simpa), s.slack z1,
      s.slack (kz.trans z1)]
  have tw {N y} (s : Small σ P g w q γ ω m p n N) (l : y ≤ n) : |τ (P.tw y N) - τ N| ≤ A * ω := by grw [P.test_tw test A0, mul_assoc, sl s l, s.le_ω]
  linarith [abs_le.1 (next (tC.map _) gy (sX.good G stX t bX y2)), abs_le.1 (next tH gz (s.good G st t bN z1)), test.additive (tC.map (P.T y)),
    test.additive tH, abs_le.1 (tw s z1), abs_le.1 (tw sX y2), mul_le_mul_of_nonneg_left mC a0, mul_le_mul_of_nonneg_left mH a0, mul_nonneg a0 η0]

end FormsAsCovers.Rate.Fast
