import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Slice
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {P : Pencil D} {E N O T X Y C : D} {θ φ α w q c ω m a b e A B : ℝ} {k n : ℕ} {g τ μ : D → ℝ}
open Shear (Natural IsTest)

theorem proj_le_width (h : σ.Between (φ - α) φ E) (p : 0 ≤ α) (l : α ≤ π) : σ.proj (φ - π / 2) E ≤ α * σ.mass E := by
  by_cases z : IsZero E; · simp [(σ.proj_additive _).zero z, σ.mass_zero z]
  obtain ⟨-, t, ⟨_, _⟩, e⟩ := σ.proj_sector h z
  grw [e, show t - (φ - π / 2) = π / 2 - (φ - t) by ring, cos_pi_div_two_sub, sin_le (by linarith), mul_comm, ← σ.norm_Z_le]; gcongr; linarith

theorem IsSemi.slice (h : IsSemi μ) (σ : Stability D) (l : θ ≤ φ) (E) : μ (σ.slice θ φ E) ≤ μ (σ.lo θ E) + μ (σ.lo φ E) := h.le₃ (σ.cuts_lo l E).1

variable (σ P) in
def Next (g τ : D → ℝ) (M : D) (n : ℕ) (a b e : ℝ) : Prop := ∀ ⦃φ X Y C⦄, IsExt X Y C → Made σ P φ M n X → Made σ P φ M n Y →
  σ.Between (φ - 5 * π / 6) φ X → σ.Between (φ - 5 * π / 6) φ Y → |τ C| ≤ a * σ.mass C + b * (g X + g Y) + e

theorem Next.good {M} (h : Next σ P g τ M (n + 1) a b e) (t : P.Gentle σ) (G : IsGauge σ P g w q c) (test : IsTest σ τ A) (q0 : 0 < q) (ω0 : 0 < ω)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (A0 : 0 ≤ A) : IsExt X Y C → Good σ φ (Made σ P φ M n) g ω X → Good σ φ (Made σ P φ M n) g ω Y →
      |τ C| ≤ a * σ.mass C + (14406 * c * (a + b + A) * ω + e) := by
  rintro ⟨u, _, s⟩ x y
  have pick {X} (x : g X ≤ ω) : ∃ j, σ.mass (P.fib j X) < 2 * ω / q :=
    exists_lt_of_ciInf_lt ((lt_div_iff₀' (a := P.vert σ X) q0).2 (by linarith [G.ge X, mul_nonneg G.w_nonneg (σ.mass_nonneg X)]))
  obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro (pick x.gauge) (pick y.gauge)
  obtain ⟨θ, ⟨l, l'⟩, k⟩ := exists_cuts σ (fun b : Bool => P.x (cond b i j) (cond b X Y)) (c := fun _ => 2 * ω / q) (fun _ => by positivity)
    (Bool.rec hj.le hi.le) one_half_pos (φ - 5 * π / 6) 0
  have top : θ ≤ φ - 2 * π / 3 := by linarith [pi_gt_three]
  have cω := le_mul_of_one_le_left ω0.le G.one_le
  have key (b) (x : g (cond b X Y) ≤ ω) : g (σ.hi θ (cond b X Y)) ≤ 7203 * (c * ω) := by
    have := k 0 le_rfl b
    rw [Nat.cast_zero, zero_mul, add_zero] at this
    linarith [G.le₃ (σ.isExt θ (cond b X Y)), G.lo (θ := θ) (k := 7200) x (by grw [P.vert_le σ (cond b i j), t.fib_lo, this]; field_simp; norm_num)]
  have := h (ext_cone (σ.hiMap θ u)) (x.mem.hi θ (by angles)) (y.mem.hi θ (by angles)) (x.below.between_hi θ).mono (y.below.between_hi θ).mono
  have cut := (ext_cut σ θ u).iso₂ s.coneIso
  have small : σ.mass (cone (σ.loMap θ u)) ≤ 2 * (c * ω) := (σ.isNorm.le₃ (ext_cone _)).trans
    ((add_le_add ((low_mono σ X _ _ top).trans x.low) ((low_mono σ Y _ _ top).trans y.low)).trans (by linarith))
  have kx : g (σ.hi θ X) ≤ _ := key true x.gauge
  have ky : g (σ.hi θ Y) ≤ _ := key false y.gauge
  grw [test.additive cut, abs_add_le, this, test.bound, σ.isNorm.le₃ cut, small, kx, ky]
  linarith [mul_nonneg (add_nonneg a0 A0) (ω0.le.trans cω)]

theorem Pencil.Gentle.rk_slice (t : P.Gentle σ) {ι : Type} [Fintype ι] {ν : ι → _} {y} (hν : ∀ j, Natural (P.T k) (ν j)) (nat : Natural (P.T k) y) (f : O ⟶ N)
    {γ : ι → (T ⟶ O)} {i : T ⟶ N} (e : ∑ j, (γ j ≫ f) ≫ ν j N = i ≫ y N) (θ φ) :
    σ.rk φ (P.tw k (cone (σ.sliceMap θ φ f))) ≤ σ.mass (cone (σ.loMap φ i)) + σ.mass (cone (y (σ.lo φ N))) := by
  have r := Shear.slice_relation (σ := σ) (ι := Option ι) (ν := fun j => j.elim (fun E => -y E) ν) (γ := fun j => j.elim i (γ · ≫ f)) (fun _ _ => t.above_tw k)
    (Option.rec (fun _ _ f => by simp [nat f]) hν) (by simp [← e]) θ φ
  replace r : (σ.hiπ θ _ ≫ ∑ j, σ.sliceMap θ φ (γ j) ≫ ν j _) ≫ (P.T k).map (σ.sliceMap θ φ f) = (σ.loMap φ i ≫ y _) ≫ (P.T k).map (σ.hiπ θ _) := by
    simp only [Fintype.sum_option, Option.elim, Preadditive.sum_comp, sliceMap, loMap_comp, hiMap_comp, Category.assoc, Preadditive.comp_neg, ← hν _ _, ← nat _,
      neg_add_eq_zero] at r ⊢
    simp [← r]
  have b {E} : σ.below φ E → σ.below φ (P.tw k E) := t.below_tw k
  grw [← σ.rk_iso (coneMap (P.T k) _), σ.rk_le₃ (ext_comp r), σ.rk_of_below ((ext_cone _).below₃ (σ.below_lo φ T) (b (σ.between_slice θ φ O).2)),
    σ.rk_le₂ (ext_comp rfl), σ.rk_of_below (((b ((σ.below_lo φ N).lo θ)).shift (θ := φ - π) 1).of_iso ((σ.isTri θ _).map (P.T k)).coneIso'.symm),
    σ.rk_le_mass, σ.isNorm.le_add (ext_comp rfl)]
  simp

variable (σ P) in
structure Roof (k : ℕ) (η : ℝ) (f : O ⟶ X ⊞ X) : Prop where
  graph : σ.mass (cone (f ≫ biprod.fst)) ≤ η
  spans : ∃ (T : D) (n : ℕ) (γ : Fin n → (T ⟶ O)) (ν : Fin n → _), (∀ i, Natural (P.T k) (ν i)) ∧ σ.mass (cone (∑ i, γ i ≫ f ≫ ν i _)) ≤ η

set_option maxHeartbeats 800000 in
theorem descend_slices (t : P.Gentle σ) (G : IsGauge σ P g w q c) (test : IsTest σ τ A) (fib : OnFibres σ P τ B) (next : Next σ P g τ X (2 * n + 8) a b e)
    (q0 : 0 < q) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (A0 : 0 ≤ A) (B0 : 0 ≤ B) {f : O ⟶ X ⊞ X} {η η' γ δ κ ω' : ℝ} (roof : Roof σ P k η f) (η0 : 0 < η) {K J p : ℕ}
    (K2 : 2 ≤ K) (p0 : 0 < p) (hn : n = K * (2 ^ (J + 1) * p)) (hk : 2 * k ≤ n) (α0 : 0 < α) (α1 : α ≤ π / 6) (hκ : κ = 1 + 6 / α * 5) (mass : σ.mass X ≤ m)
    (vX : P.vert σ X < γ) (vO : P.vert σ O < δ) (gX : g X ≤ ω') (qγ : q * γ ≤ ω') (short : q ≤ w * p) (h₁ : 4 * c * (2 + 144 * κ) * ω' ≤ ω)
    (h₂ : n * (600 * κ * γ) ≤ ω) (h₃ : w * (2 * m) ≤ ω) (h₄ : 2 * κ * η + ω ≤ η') (h₅ : η' ≤ 2 * m) (h₆ : 2 * m / K ≤ η')
    (h₇ : ((K + 1) * p : ℕ) * (288 * κ * δ) ≤ η') (u : ℝ) (S : ℕ) : τ X ≤ A * (low σ (u + α) X + σ.mass (σ.hi (u + S * α) X)) + a * (2 * 10 ^ 8 * α * m) +
      S * (B * (8000 * m) + a * (10 ^ 8 * η') + ((J + 1) * K + 1) * (14406 * c * (a + b + A) * (10 ^ 6 * (c ^ 3 * ω)) + e) + 2 * A * ω) := by
  have V := P.isSemi σ
  have γ0 := (V.nonneg X).trans_lt vX
  have δ0 := (V.nonneg O).trans_lt vO
  have κ0 : 0 < κ := hκ ▸ by positivity
  have c0 := zero_lt_one.trans_le G.one_le
  have ω0 : 0 < ω := h₂.trans_lt' (by subst hn; positivity)
  obtain ⟨jX, hX⟩ := exists_lt_of_ciInf_lt vX
  obtain ⟨jO, hO⟩ := exists_lt_of_ciInf_lt vO
  obtain ⟨j, hN⟩ := exists_lt_of_ciInf_lt (show P.vert σ (X ⊞ X) < 2 * γ by linarith [V.le_add (.biprod X X)])
  obtain ⟨y, nat, pow⟩ := P.pow j k
  obtain ⟨T, _, β, ν, hν, sp⟩ := roof.spans
  obtain ⟨T', i, s'⟩ := IsTri.cocone (y _ ≫ toCone (∑ i, β i ≫ f ≫ ν i _))
  obtain ⟨l, rel⟩ := (tri_cone (∑ i, β i ≫ f ≫ ν i _)).lift (i ≫ y _) (by simpa using s'.zero)
  have hi : σ.mass (cone i) ≤ η := (σ.mass_iso s'.coneIso).trans_le sp
  let F : Fin 5 → Σ A B : D, A ⟶ B := ![⟨_, _, f ≫ biprod.fst⟩, ⟨_, _, i⟩, ⟨_, _, P.x jX X⟩, ⟨_, _, P.x j (X ⊞ X)⟩, ⟨_, _, P.x jO O⟩]
  obtain ⟨s, ⟨s₀, s₁⟩, typ⟩ := exists_cuts σ (fun j => (F j).2.2) (c := ![η, η, 2 * γ, 2 * γ, δ]) (fun j => by fin_cases j <;> simpa)
    (fun j => by fin_cases j; exacts [roof.graph, hi, hX.le.trans (show γ ≤ 2 * γ by linarith), hN.le, hO.le]) α0 u S
  rw [Fintype.card_fin, Nat.cast_ofNat, ← hκ] at typ
  generalize hE : B * (8000 * m) + a * (10 ^ 8 * η') + _ + _ = E
  have step (v) (lt : v < S) : τ (σ.lo (s + (v + 1 : ℕ) * α) X) - a * (2 * 10 ^ 8 * α * σ.mass (σ.lo (s + (v + 1 : ℕ) * α) X)) ≤
      τ (σ.lo (s + v * α) X) - a * (2 * 10 ^ 8 * α * σ.mass (σ.lo (s + v * α) X)) + E := by
    have x := typ v lt.le; have z := typ (v + 1) lt
    have eq : s + (v + 1 : ℕ) * α = s + v * α + α := by push_cast; ring
    generalize s + (v + 1 : ℕ) * α = φ at z eq ⊢; generalize s + v * α = θ at x eq ⊢
    have le : θ ≤ φ := by linarith only [eq, α0]
    have κη := mul_pos κ0 η0
    have small {N j} (gN : g N ≤ 2 * ω') (mN : σ.mass N ≤ 2 * m) (x : σ.mass (cone (σ.loMap θ (P.x j N))) ≤ κ * (2 * γ))
        (z : σ.mass (cone (σ.loMap φ (P.x j N))) ≤ κ * (2 * γ)) : Small σ P g w q (600 * κ * γ) ω (2 * m) p n (σ.slice θ φ N) := by
      have v {θ} (x : σ.mass (cone (σ.loMap θ (P.x j N))) ≤ κ * (2 * γ)) : P.vert σ (σ.lo θ N) ≤ 144 * (κ * (2 * γ)) := by grw [P.vert_le σ j, t.fib_lo, x]
      have lo {θ} x := G.lo (θ := θ) (k := 144 * κ) gN (by grw [v x, ← qγ]; linarith only)
      exact ⟨by linarith only [V.slice σ le N, v x, v z, mul_pos κ0 γ0], by linarith only [G.slice σ le N, lo x, lo z, h₁], (σ.mass_slice_le ..).trans mN, h₂,
        by linarith only [h₂, h₄, h₅, κη], h₃, short⟩
    have pos := mul_nonneg α0.le (σ.mass_nonneg (σ.slice θ φ (X ⊞ X)))
    have key := descend_slice (η := α * σ.mass (σ.slice θ φ (X ⊞ X)) + η') G (small (N := X ⊞ X) (by linarith only [gX, G.le_add (.biprod X X)]) (by simpa [← two_mul]) (x 3) (z 3))
      (((Made.base.sum .base).sub (σ.isExt φ _) (σ.below_lo ..) (σ.above_hi ..).mono).hi θ le) t test fib a0 A0 B0
      (next.good t G test q0 (by positivity) a0 b0 A0) (σ.sliceMap θ φ f) (σ.sliceMap θ φ biprod.fst) (σ.between_slice ..).2 (σ.between_slice ..).mono
      (σ.between_slice ..).mono (small (N := X) (by linarith only [gX, G.nonneg X]) (by linarith only [mass, σ.mass_nonneg X]) (x 2) (z 2))
      ((Made.base.sub (σ.isExt φ _) (σ.below_lo ..) (σ.above_hi ..).mono).hi θ le).mono K2 p0 hn hk
      (by linarith only [proj_le_width (α := α) (φ := φ) (σ.between_slice θ φ (X ⊞ X)).mono α0.le (by angles), h₄, κη, ω0])
      (by linarith only [pos, h₂, h₄, κη]) (by linarith only [pos, h₆]) (by
        have x : σ.mass (cone (σ.loMap θ (f ≫ biprod.fst))) ≤ κ * η := x 0
        have z : σ.mass (cone (σ.loMap φ (f ≫ biprod.fst))) ≤ κ * η := z 0
        rw [mass_cone_lo] at x z
        rw [sliceMap, sliceMap, ← hiMap_comp, ← loMap_comp]
        linarith only [mass_cone_slice σ (f ≫ biprod.fst) le, x, z, σ.mass_nonneg (σ.lo (θ - π) (cone (f ≫ biprod.fst))), pos, h₄, ω0]) (by
        have x : σ.mass (cone (σ.loMap θ (P.x jO O))) ≤ κ * δ := x 4
        have z : σ.mass (cone (σ.loMap φ (P.x jO O))) ≤ κ * δ := z 4
        grw [V.slice σ le, P.vert_le σ jO, P.vert_le σ jO, t.fib_lo, t.fib_lo, x, z]; linarith only [h₇, pos]) (by
        have x : σ.mass (cone (σ.loMap φ i)) ≤ κ * η := z 1
        have z : σ.mass (cone (σ.loMap φ (P.x j (X ⊞ X)))) ≤ κ * (2 * γ) := z 3
        grw [t.rk_slice hν nat f (γ := (l ≫ β ·)) (i := i) (by simp [← rel, Preadditive.comp_sum]), pow _ σ.isNorm, t.fib_lo, x, z, show k ≤ n by omega]
        linarith only [pos, h₂, h₄, κη, ω0])
    have add := test.additive
    have two θ := (add.iso (σ.nonempty_lo_biprod θ X X).some).trans (add.biprod ..)
    rw [σ.mass_slice le, ← low, ← low, low_biprod, low_biprod, low, low] at key
    linarith only [key, hE, add (σ.cuts_lo le X).1, add (σ.cuts_lo le (X ⊞ X)).1, two θ, two φ]
  have all (v) (l : v ≤ S) : τ (σ.lo (s + v * α) X) - a * (2 * 10 ^ 8 * α * σ.mass (σ.lo (s + v * α) X)) ≤ A * low σ (u + α) X + v * E := by
    induction v with
    | zero => grw [test.le, ← σ.mass_nonneg (σ.lo _ X) |> mul_le_mul_of_nonneg_left (a := 2 * 10 ^ 8 * α) <| by positivity, ← low_mono σ X s (u + α)]; simp [low]
    | succ v ih => rw [Nat.cast_add_one, add_one_mul _ E, ← Nat.cast_add_one]; linarith only [ih (by omega), step v l]
  have last := sub_le_iff_le_add.1 (all S le_rfl)
  grw [σ.mass_lo_le, mass] at last
  have : σ.mass (σ.hi (s + S * α) X) ≤ σ.mass (σ.hi (u + S * α) X) := σ.antitone_mass_hi X (by linarith only [s₀])
  grw [test.additive (σ.isExt (s + S * α) X), last, test.le (σ.hi _ X), this]; linarith only

theorem descend (c1 : 1 ≤ c) (R : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∃ η > 0, ∃ C : ℕ, 0 < C ∧ ∀ {σ : Stability D} {P : Pencil D} {g τ w q A B a b e m ω X O} {f : O ⟶ X ⊞ X}
    {p J k : ℕ}, P.Gentle σ → IsGauge σ P g w q c → IsTest σ τ A → OnFibres σ P τ B → Next σ P g τ X (C * (2 ^ J * p) + 8) a b e → Roof σ P k (η * m) f →
    0 < q → 0 ≤ a → 0 ≤ b → 0 ≤ e → 0 ≤ A → 0 ≤ B → 0 < m → q ≤ w * p → k ≤ 2 ^ J * p → σ.mass X ≤ m → C * p * P.vert σ O ≤ m →
    g X + w * m + 2 ^ J * p * P.vert σ X ≤ ω → ω ≤ η * m →
      τ X ≤ (C * B + ε * a) * m + C * (J + 1) * ((a + b + A) * ω + e) + A * (low σ (-R) X + σ.mass (σ.hi R X)) := by
  obtain ⟨α, α0, α1, α2⟩ : ∃ α > 0, α ≤ π / 6 ∧ α ≤ ε / (4 * 10 ^ 8) := ⟨min _ _, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨S, S0, hS⟩ := (exists_nat_gt (max 0 ((2 * R + α) / α))).imp fun _ => max_lt_iff.1
  obtain ⟨ζ, ζ0, ζ1, ζ2⟩ : ∃ ζ > 0, ζ ≤ 2 ∧ ζ ≤ ε / (2 * 10 ^ 8 * S) := ⟨min _ _, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨K, K2, hK⟩ := (exists_nat_ge (max 2 (2 / ζ))).imp fun _ => max_le_iff.1
  obtain ⟨κ, κ0, hκ⟩ : ∃ κ > 0, κ = 1 + 6 / α * 5 := ⟨_, by positivity, rfl⟩
  obtain ⟨Λ, Λ0, Λ1, Λ2⟩ : ∃ Λ ≥ 2, 4 * c * (2 + 144 * κ) ≤ Λ ∧ 1200 * K * κ ≤ Λ := ⟨max _ (max _ _), le_max_left .., le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩
  have big (x : ℝ) : ∀ᶠ C : ℕ in atTop, x ≤ C := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨C, C0, C1, C2, C3, C4, C5⟩ := ((eventually_gt_atTop 0).and <| (eventually_ge_atTop (4 * K)).and <| (big (576 * (K + 1) * κ / ζ)).and <| (big (8000 * S)).and <|
    (big (S * (K + 1))).and (big (S * ((K + 1) * 14406 * 10 ^ 6 * c ^ 4 + 2) * Λ))).exists
  refine ⟨ζ / (2 * κ + Λ), by positivity, C, C0, fun {σ P g τ w q A B a b e m ω X O f p J k} t G test fib next roof q0 a0 b0 e0 A0 B0 m0 short hk mass vO hω small => ?_⟩
  have w0 := pos_of_mul_pos_left (q0.trans_le short) p.cast_nonneg
  have p0 : (0 : ℝ) < p := pos_of_mul_pos_right (q0.trans_le short) w0.le
  have v0 := (P.isSemi σ).nonneg X
  have wm := mul_pos w0 m0
  have pv : 0 ≤ 2 ^ J * p * P.vert σ X := by positivity
  have ω0 : 0 < ω := by linarith [G.nonneg X]
  have K0 : (0 : ℝ) < K := by linarith
  have le : 2 * (K * (2 ^ (J + 1) * p)) + 8 ≤ C * (2 ^ J * p) + 8 := by grw [← C1]; exact le_of_eq (by ring)
  have key := descend_slices (ω := Λ * ω) (ω' := ω) (η' := ζ * m) (γ := min (ω / q) (ω / (2 ^ J * p))) (δ := 2 * m / (C * p)) (K := K) (J := J) t G test fib
    (fun _ _ _ _ t x y => next t (x.mono le) (y.mono le)) q0 a0 b0 A0 B0 roof (by positivity) (mod_cast K2) (mod_cast p0) rfl
    (by grw [hk, ← show 1 ≤ K from mod_cast K0]; exact le_of_eq (by ring)) α0 α1 hκ mass
    (lt_min ((lt_div_iff₀' q0).2 (by linarith [G.ge X, mul_nonneg w0.le (σ.mass_nonneg X)])) ((lt_div_iff₀' (by positivity)).2 (by linarith [G.nonneg X])))
    ((lt_div_iff₀' (by positivity)).2 (by linarith)) (by linarith) (by grw [min_le_left]; field_simp; rfl) short (by gcongr)
    (by grw [min_le_right, ← Λ2]; push_cast; exact le_of_eq (by field_simp; ring)) (by grw [Λ0]; linarith [G.nonneg X])
    (by grw [small]; exact le_of_eq (by field_simp)) (by gcongr) (by grw [← hK]; exact le_of_eq (by field_simp))
    (by grw [← C2]; push_cast; exact le_of_eq (by field_simp; ring)) (-R - α) S
  have hi : σ.mass (σ.hi (-R - α + S * α) X) ≤ σ.mass (σ.hi R X) := σ.antitone_mass_hi X (by linarith only [(div_lt_iff₀ α0).1 hS])
  have one : (J + 1) * K + 1 ≤ (J + 1) * (K + 1 : ℝ) := by linarith only [J.cast_nonneg (α := ℝ)]
  have two : 2 * A ≤ 2 * ((J + 1) * (a + b + A)) := by nlinarith only [J.cast_nonneg (α := ℝ), a0, b0, A0]
  grw [sub_add_cancel, hi, one, two, α2] at key
  rw [le_div_iff₀ (by positivity)] at ζ2
  linarith only [key, mul_le_mul_of_nonneg_left ζ2 (mul_nonneg a0 m0.le), mul_le_mul_of_nonneg_left C3 (mul_nonneg B0 m0.le),
    mul_le_mul_of_nonneg_left C4 (show 0 ≤ (J + 1) * e by positivity), mul_le_mul_of_nonneg_left C5 (show 0 ≤ (J + 1) * (a + b + A) * ω by positivity)]

end FormsAsCovers.Rate.Fast
