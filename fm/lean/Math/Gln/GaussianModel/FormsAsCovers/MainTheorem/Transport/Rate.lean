import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.SingleRound
import Gln.GaussianModel.FormsAsCovers.Sheaf.Growth.UniformBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (Summit.convex P).Convex} {ι : Type} [Fintype ι] {t : Test H} {D : Set (P → ℝ)}
  {h h' f Z : Deg H} {b θ : ι → ℝ} {a c s w x K B : ℝ} {n n' e : ℕ} {E : Y.Cx H} {g g' : ∀ ⦃Y : X.Over⦄, Y.Cx H → ℝ}

theorem Bounded.mono (k : Bounded X t D h g) (l : ∀ ⦃Y : X.Over⦄ (E : Y.Cx H), g E ≤ g' E) : Bounded X t D h g' := fun _ E f => (k f).trans (l E)

theorem OnFibres.mono (k : OnFibres X t D h f c n B g) (m : n' ≤ n) (l : ∀ ⦃Y : X.Over⦄ (E : Y.Cx H), g E ≤ g' E) : OnFibres X t D h f c n' B g' := fun Y =>
  let ⟨σ, L, r, e, k⟩ := k Y
  ⟨σ, L, r, e, k.imp_right (.imp_right fun p _ A a b c j le z => (p a b c j (le.trans m) z).trans (add_le_add le_rfl (l A)))⟩

theorem Dom.more (k : Dom (Y.all.rich H) (x • h) Z) (n : h ∈ (Y.all.rich H).nef) (m : h' - h ∈ (Y.all.rich H).nef) (p : 0 ≤ s) (l : x ≤ s) :
    Dom (Y.all.rich H) (s • h') Z := (k.of_le n l).mono (smul_sub s h' h ▸ (Y.all.rich H).nef.smul_mem p m)

theorem AreSmall.more (k : AreSmall Y D (x • h)) (n : h ∈ (Y.all.rich H).nef) (m : h' - h ∈ (Y.all.rich H).nef) (p : 0 ≤ s) (l : x ≤ s) : AreSmall Y D (s • h') :=
  fun Z z => (k Z z).imp_right (.imp fun _ => .imp_right (·.more n m p l))

theorem gauges_mul : gauges h (x * b ·) θ E = x * gauges h b θ E := by simp only [gauges, Finset.mul_sum, mul_assoc]

def enlargementConstant (d : ℕ) : ℝ := cost d 1 * cost d 1 * (1 + cost d 1) * (1 + cost d 1)

theorem cost_const_one_le_slip (d) : cost d 1 ≤ enlargementConstant d := by
  have := cost_one_le_constant d 1
  exact le_trans (by simp) (show cost d 1 * 1 * 1 * 1 ≤ _ by unfold enlargementConstant; gcongr <;> linarith)

theorem gauges_less (n : h ∈ (Y.all.rich H).nef) (l : h' - h ∈ (Y.all.rich H).nef) (k : Weighs b θ x) (one : 1 ≤ s) (le : s * x ≤ 1) :
    gauges h b θ E ≤ enlargementConstant d * gauges h' b (s * θ ·) E := gauges_le k fun i => by
  have κ := cost_twist_constant_pos d 1
  have p := k.pos i
  have q := (k.mul (by linarith) le).le i
  have r := le_mul_of_one_le_left p.le one
  have n' : h' ∈ (Y.all.rich H).nef := by simpa using add_mem l n
  have e := gauge_less (E := E) n l (.zero n') p.le (r.trans q)
  rw [gauge, thinAt, (isSize_thin ..).iso (Shear.twZero rfl E), (isSize_size h).iso (Shear.twZero rfl E)] at e
  refine e.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_assoc ..).symm)
  have z := size_nonneg h' E
  unfold gauge
  linarith [thinAt_mono n' r (by linarith) E, mul_le_mul_of_nonneg_right r z, show 0 ≤ cost d 1 * (s * θ i * size h' E) by positivity]

theorem Bounded.more (k : Bounded X t D h fun _ E => a * size h E + gauges h b θ E) (n : IsConvex h.1) (l : IsConvex (h' - h).1) (a0 : 0 ≤ a) (wt : Weighs b θ x)
    (one : 1 ≤ s) (le : s * x ≤ 1) (big : enlargementConstant d ≤ w) : Bounded X t D h' fun _ E => cost d 1 * a * size h' E + gauges h' (w * b ·) (s * θ ·) E := fun Y E f => by
  have n' : h' ∈ (Y.all.rich H).nef := by simpa using (Y.all.rich H).nef.add_mem (x := h' - h) (y := h) l n
  have := (wt.mul (zero_lt_one.trans_le one) le).gauges_nonneg (h := h') (E := E)
  refine (k (f.less l)).trans ?_
  dsimp only
  grw [gauges_mul, ← big, ← gauges_less (h := h) n l wt one le, size_le (K := 1) n' (a := h) (by rw [one_smul]; exact .of_nef n l)]
  linarith

namespace Polar
variable (p : Polar X n e w h f Z)
include p

theorem fibre_nonneg : 0 ≤ f.1 := fun _ => (le_max_left ..).trans_eq (p.fibre _).symm

theorem isConvex_fibre : IsConvex f.1 := funext p.fibre ▸ Divisors.sup_mem (Divisors.unit_mem (zero_mem _)) (Divisors.unit_mem (X.unit n p.φ))

theorem step {i j e' : ℕ} (l : i < j) (few : 2 * e ≤ e') : Nonempty (Polar X n e' w (h + i • f) (j • f) Z) := by
  classical
  have f0 := p.fibre_nonneg
  have nef : f ∈ (X.self.all.rich H).nef := p.isConvex_fibre
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  have sup (G : Grand.Val (X.E n)) : (p.vertices ∪ p.vertices.image (· + i • p.φ)).sup' (p.nonempty.mono Finset.subset_union_left) G =
      p.vertices.sup' p.nonempty G + i * max 0 (G p.φ) := by
    rw [Finset.sup'_union p.nonempty (p.nonempty.image _), Finset.sup'_image, mul_max_of_nonneg _ _ i.cast_nonneg, add_max]
    simp [Function.comp_def, Finset.sup'_add]
  have vol (m : ℕ) : X.vol (p.Q + m • f.1) = (X.chart n).variety.vol ((fun G : Grand.Val _ => p.vertices.sup' p.nonempty G) + m • Grand.Toric.seg p.φ) := by
    have : Grand.IsPolytope fun G : Grand.Val _ => p.vertices.sup' p.nonempty G := ⟨_, _, rfl⟩
    rw [X.vol_eq (by fun_prop)]; congr 1; ext; simp [p.polytope, p.fibre, Grand.Toric.seg, max_comm]
  have more : (w • h.1 + f.1) ≤ w • (h + i • f).1 + ((i + k + 1) • f).1 := fun y => by
    have := f0 y; have := p.nonneg.2.2.2
    have : 0 ≤ (w * i + i + k) * f.1 y := mul_nonneg (by positivity) (f0 y)
    simp; linarith
  refine ⟨⟨(i + k + 1) • p.φ, fun y => ?_, _, p.nonempty.mono Finset.subset_union_left, by grw [Finset.card_union_le, Finset.card_image_le (f := (· + i • p.φ)), p.few]; omega,
    p.big.imp fun _ => .imp_right fun l G => (l G).trans (by rw [sup]; exact le_add_of_nonneg_right (by positivity)), p.Q + i • f.1,
    fun y => by rw [sup]; simp [p.polytope, p.fibre], ?_, p.h₀ + i • f, Divisors.add_mem p.convex (nsmul_mem nef i), ?_, add_le_add p.le le_rfl, p.error,
    ⟨add_nonneg p.nonneg.1 (nsmul_nonneg f0 i), p.nonneg.2⟩, fun y => by have := p.ge y; simp at this ⊢; linarith,
    p.denominator.mono (sub_le_sub_right more _), p.h₁ + i • f.1, ⟨add_le_add p.near.1 le_rfl, fun y => by have := p.near.2 y; simp at this ⊢; linarith⟩,
    p.compare.1.mono (add_le_add (le_of_eq (by push_cast; abel)) more), p.compare.2.mono (add_le_add (le_of_eq (by push_cast; abel)) more)⟩⟩
  · generalize i + k + 1 = m; simp [p.fibre, mul_max_of_nonneg]
  · have wide := p.wide
    have z := vol 0
    rw [zero_smul, zero_smul, add_zero, add_zero] at z
    rw [← one_smul ℕ f.1, vol, one_smul, z] at wide
    rw [add_assoc, Submodule.coe_smul_of_tower, ← add_smul, vol, vol, Sheaf.Growth.vol_nsmul_seg _ ⟨_, _, rfl⟩, Sheaf.Growth.vol_nsmul_seg _ ⟨_, _, rfl⟩]
    have : 0 ≤ (X.chart n).variety.vol fun G : Grand.Val _ => p.vertices.sup' p.nonempty G := ENNReal.toReal_nonneg
    push_cast; nlinarith [k.cast_nonneg (α := ℝ)]
  · exact ((p.dom.add (.refl (nsmul_mem nef i))).add (.zero (nsmul_mem nef (2 * i + k)))).congr

end Polar

def HasClears (d : ℕ) (K C : ℝ) : Prop := ∀ ε > 0, ∃ δ > (0 : ℝ), ∃ C', ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃H : (convex P).Convex⦄ ⦃h Z : Deg H⦄,
  X.IsBig H → IsAmple (X.self.all.rich H) h → 0 ≤ Z.1 → Dom (X.self.all.rich H) (δ • h) Z → Clears X h Z K C C' ε

variable (X) in
def HasRate (c δ : ℝ) (C n e C' : ℕ) : Prop := ∀ ⦃H : (convex P).Convex⦄, X.IsBig H → ∀ ℓ ≥ (2 : ℕ), ∀ (k : ℕ) ⦃w : ℝ⦄ ⦃h f Z : Deg H⦄, Polar X n e w h f Z →
  w ≤ δ * (2 ^ ℓ)⁻¹ → IsAmple (X.self.all.rich H) h → Dom (X.self.all.rich H) (δ • h) Z → ∀ ⦃t : Test H⦄ ⦃D⦄ ⦃ι : Type⦄ [Fintype ι] ⦃b θ : ι → ℝ⦄ ⦃A B : ℝ⦄,
  AreSmall X.self D (δ • h) → Weighs b θ (8 ^ k)⁻¹ → 0 ≤ A → 0 ≤ B → (∃ i, θ i = (2 ^ ℓ)⁻¹ ∧ A + B ≤ b i) →
  Bounded X t D h (fun _ E => A * size h E + gauges h b θ E) → Bounded X t (insert Z.1 D) h (fun _ E => B * size h E + gauges h b θ E) →
  (∀ p > (0 : ℕ), p ≤ 2 ^ (k * ℓ ^ C') → OnFibres X t D (h + (C * p) • f) (p • f) c (2 ^ ℓ ^ C') B fun _ => gauges h b θ) →
  ∀ ⦃h' : Deg H⦄, IsConvex (h' - h - (C * 2 ^ (k * ℓ ^ C')) • f).1 →
    Bounded X t D h' fun _ E => δ⁻¹ * ((B + A / 2 ^ k) * size h' E + (ℓ ^ C') ^ k * gauges h' b (8 ^ k * θ ·) E)

set_option maxHeartbeats 1600000 in
theorem exists_rate {Q : ℝ} (clears : HasClears d K Q) (Q1 : 1 ≤ Q) (c1 : 1 ≤ c) (K1 : 1 ≤ K) : ∃ η > 0, ∀ δ' > 0, ∃ δ > 0, ∃ C, ∀ ⦃P : Type⦄ [Divisors P]
    ⦃X : Summit.Model P d⦄, HasRoofs X K η δ' → ∀ n e, ∃ C', HasRate X c δ C n e C' := by
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, (Q + 1) * ε = 1 / 2 := ⟨1 / 2 / (Q + 1), by positivity, by field_simp⟩
  have ε1 : ε ≤ 1 := by nlinarith
  obtain ⟨η, η0, round⟩ := exists_round d c1 K1 ε0
  refine ⟨η, η0, fun δ' pos => ?_⟩
  obtain ⟨C, C0, hC, round⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (swell d c)).and (round δ' pos))).exists
  have C1 : (1 : ℝ) ≤ C := mod_cast C0
  obtain ⟨δ₁, δ1, Q', clears⟩ := clears (C : ℝ)⁻¹ (by positivity)
  have κ1 := cost_one_le_constant d 1
  have μ1 := κ1.trans (cost_const_one_le_slip d)
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * ((Q + 1) * C + Q * cost d 1) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = R + enlargementConstant d := ⟨_, rfl⟩
  have W0 : 0 < W := by linarith
  obtain ⟨V, V₁, V₂, V₃, V₄, V₅, V₆, V₇⟩ : ∃ V : ℝ, K ≤ V ∧ c ≤ V ∧ Q ≤ V ∧ δ₁⁻¹ ≤ V ∧ cost d 1 * R ≤ V ∧ cost d 1 * cost d 1 ≤ V ∧ enlargementConstant d * W ≤ V :=
    Eventually.exists (f := atTop) (by simp only [eventually_and, eventually_ge_atTop, and_self])
  have V0 : 0 < V := by linarith
  refine ⟨V⁻¹, by positivity, C, fun P _ X roofs n e => ?_⟩
  obtain ⟨T, round⟩ := round roofs
  obtain ⟨C₁, hT, round⟩ := ((eventually_ge_atTop T).and (round n (2 * e + 2 * C))).exists
  obtain ⟨N, hN⟩ := exists_nat_ge (Q' * (2 * C * enlargementConstant d + 1))
  obtain ⟨C', poly⟩ : Rate.Match.Poly fun ℓ => N * ℓ ^ C₁ + (ℓ ^ C₁ + ℓ + 2) := by fun_prop
  refine ⟨C', fun H big ℓ two k w h f Z polar narrow ample dom t D ι _ b θ A B small wt A0 B0 ⟨i, hi, heavy⟩ all boundary fibres h' far => ?_⟩
  replace poly := poly ℓ two
  dsimp only at poly
  have ℓ1 (j : ℕ) : (1 : ℝ) ≤ ℓ ^ j := one_le_pow₀ (mod_cast (by omega : 1 ≤ ℓ))
  have nef (m : ℕ) : m • f ∈ (X.self.all.rich H).nef := nsmul_mem (by exact polar.isConvex_fibre) m
  have gap (m : ℕ) : h + m • f - h ∈ (X.self.all.rich H).nef := by simpa using nef m
  have main (j) (l : j ≤ k) : ∃ p > (0 : ℕ), p ≤ 2 ^ (j * ℓ ^ C') ∧ Bounded X t D (h + (C * p) • f) fun _ E =>
      (R * B + cost d 1 * (A / 2 ^ j)) * size (h + (C * p) • f) E + gauges (h + (C * p) • f) (W * (ℓ ^ C') ^ j * b ·) (8 ^ j * θ ·) E := by
    induction j with
    | zero =>
      refine ⟨1, one_pos, by simp, (all.more (s := 1) (w := W) ample.nef (gap _) A0 wt le_rfl (by rw [one_mul]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp)))
        (by linarith only [hW, R0])).mono fun _ E => ?_⟩
      simp only [pow_zero, div_one, mul_one]
      linarith only [mul_nonneg (mul_nonneg R0.le B0) (size_nonneg (h + C • f) E)]
    | succ j ih =>
      obtain ⟨p, p0, le, ih⟩ := ih (by omega)
      obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 ^ (ℓ ^ C₁ + ℓ) := ⟨_, rfl⟩
      refine ⟨p * (1 + 2 * q), by positivity, ?_, ?_⟩
      · rw [add_one_mul, pow_add]
        exact Nat.mul_le_mul le (le_trans (by have := (ℓ ^ C₁ + ℓ).two_pow_pos; rw [pow_add _ _ 2]; omega) (Nat.pow_le_pow_right two_pos (le_of_add_le_right poly)))
      have s1 : (1 : ℝ) ≤ 8 ^ j := one_le_pow₀ (by simp)
      have s2 : (8 : ℝ) ^ j * (8 ^ k)⁻¹ ≤ 1 / 8 := by
        rw [mul_inv_le_iff₀ (by positivity)]
        linarith only [pow_le_pow_right₀ (by simp : (1 : ℝ) ≤ 8) l, pow_succ (8 : ℝ) j]
      have w1 : W ≤ W * (ℓ ^ C') ^ j := le_mul_of_one_le_right W0.le (one_le_pow₀ (ℓ1 _))
      have a1 : R * B + cost d 1 * (A / 2 ^ j) + B ≤ W * (ℓ ^ C') ^ j * b i := by
        grw [← heavy, ← w1, div_le_self A0 (one_le_pow₀ one_le_two), cost_const_one_le_slip, hW]; nlinarith only [μ1, R0, A0, B0]
      have a0 : 0 ≤ R * B + cost d 1 * (A / 2 ^ j) := by positivity
      rw [show R * B + cost d 1 * (A / 2 ^ (j + 1)) = (R * B + (R * B + cost d 1 * (A / 2 ^ j))) / 2 by ring, pow_succ _ j, ← mul_assoc W, pow_succ' 8]
      generalize R * B + cost d 1 * (A / 2 ^ j) = a at *
      generalize W * (ℓ ^ C') ^ j = U at *
      generalize (8 : ℝ) ^ j = s at *
      have U1 : enlargementConstant d ≤ U := by linarith only [w1, hW, R0]
      have U0 : 0 < U := by linarith only [w1, W0]
      have weighs {U s x : ℝ} (p : 0 ≤ U) (q : 0 < s) (l : s * (8 ^ k)⁻¹ ≤ x) : Weighs (U * b ·) (s * θ ·) x :=
        { wt.mul q l with nonneg i := mul_nonneg p (wt.nonneg i) }
      have first := round big ℓ two (M := 2 * C) (f := p • f) (mul_smul (2 * C) p f ▸ (polar.step (i := C * p) (by nlinarith only [C0, p0]) le_self_add).some)
        (by omega) (le_add_self.trans ((Nat.lt_pow_self two).le.trans Nat.lt_two_pow_self.le))
        (by grw [narrow, V₁, mul_inv_cancel_left₀ V0.ne']) (ample.add (nef _)) (nef p) (by rw [mul_smul, add_sub_cancel_right]; exact ample.nef)
        (dom.more ample.nef (gap _) (by positivity) (inv_anti₀ (by positivity) V₁)) (q := q) (2 ^ ℓ)⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)⟩
        (by rw [hq, pow_add]; push_cast; field_simp; rfl) (h' := h + (C * (p * (1 + 2 * q))) • f) (by module)
        (small.more ample.nef (gap _) (by positivity) (inv_anti₀ (by positivity) V₂)) (weighs U0.le (by positivity) (by linarith only [s2])) a0 B0 ih
        ((fibres p p0 (by grw [le, (by omega : j ≤ k)])).mono (Nat.pow_le_pow_right two_pos (by omega)) fun Y E => by
          have := (wt.mul (a := 2 * s) (by positivity) le_rfl).gauges_nonneg (h := h + (C * p) • f) (E := E)
          simp only [gauges_mul, ← mul_assoc]
          grw [← U1]; exact gauges_less ample.nef (gap _) wt (by linarith only [s1]) (by linarith only [s2]))
      generalize C * (p * (1 + 2 * q)) = m at first ⊢
      refine (clears big (ample.add (nef m)) polar.nonneg.2.1 (dom.more ample.nef (gap _) δ1.le (inv_le_of_inv_le₀ δ1 V₄)) (a := C * B + ε * a)
        (a' := C * (C * B + ε * a)) (weighs (U := (2 * C * enlargementConstant d + 1) * ℓ ^ C₁ * U) (s := 4 * s) (by positivity) (by positivity) (by linarith only [s2]))
        (by positivity) (by positivity) (mul_nonneg (cost_twist_constant_pos d 1).le B0) (small.more ample.nef (gap _) (by positivity) (inv_anti₀ (by positivity) V₃))
        (first.mono fun Y E => ?_) (boundary.more ample.nef (gap m) B0 wt (by linarith only [s1]) (by linarith only [s2])
          (U1.trans (le_mul_of_one_le_left U0.le (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) (ℓ1 _)))))).mono fun Y E => ?_
      · have g0 : 0 ≤ gauge (h + m • f) (2 ^ ℓ)⁻¹ E := gauge_nonneg (by positivity)
        have e₁ : T * thinAt (h + m • f) (2 ^ ℓ)⁻¹ E ≤ ℓ ^ C₁ * gauge (h + m • f) (2 ^ ℓ)⁻¹ E := mul_le_mul (mod_cast hT.trans (Nat.lt_pow_self two).le)
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (size_nonneg ..))) (thin_nonneg ..) (by positivity)
        have e₂ : b i * gauge (h + m • f) (2 ^ ℓ)⁻¹ E ≤ enlargementConstant d * gauges (h + m • f) b (4 * s * θ ·) E := hi ▸
          (Finset.single_le_sum (f := fun i => b i * gauge (h + m • f) (θ i) E) (fun i _ => mul_nonneg (wt.nonneg i) (gauge_nonneg (wt.pos i).le))
            (Finset.mem_univ i)).trans (gauges_less (ample.add (nef m)).nef (by simp) wt (by linarith only [s1]) (by linarith only [s2]))
        have e₃ : (C * B + ε * a) * gauge (h + m • f) (2 ^ ℓ)⁻¹ E ≤ C * U * (enlargementConstant d * gauges (h + m • f) b (4 * s * θ ·) E) := by
          grw [← e₂, ε1, C1, ← mul_add, add_comm B, a1]; linarith only
        have := size_nonneg (h + m • f) E
        have : 0 ≤ along (h + m • f) Z E := loss_nonneg ..
        have : 0 ≤ thinAt (h + m • f) (2 ^ ℓ)⁻¹ E := thin_nonneg ..
        simp only [gauges_mul, ← mul_assoc (4 : ℝ)]
        grw [hC]
        linarith only [mul_le_mul_of_nonneg_left e₁ (by positivity : 0 ≤ C * B + ε * a), mul_le_mul_of_nonneg_left e₃ (zero_le_one.trans (ℓ1 C₁))]
      · have g0 := (wt.mul (a := 8 * s) (by positivity) le_rfl).gauges_nonneg (h := h + m • f) (E := E)
        simp only [gauges_mul, show ∀ x, 2 * (4 * s * x) = 8 * s * x from fun _ => by ring]
        refine add_le_add (le_of_eq (congrArg (· * _) ?_)) ?_
        · rw [inv_mul_cancel_left₀ (by positivity), hR]; linear_combination a * hε
        · rw [mul_comm U]; simp only [← mul_assoc]; gcongr; grw [hN]; exact mod_cast le_of_add_le_left poly
  obtain ⟨p, -, le, main⟩ := main k le_rfl
  obtain ⟨r, eq⟩ := le.dest
  have wt' := wt.mul (a := 8 ^ k) (x := 1) (by positivity) mul_inv_le_one
  refine (main.more (s := 1) (x := 1) (ample.add (nef _)).nef (h' := h') ?_ (by positivity) { wt' with nonneg i := mul_nonneg (by positivity) (wt.nonneg i) } le_rfl
    (by simp) le_rfl).mono fun Y E => ?_
  · rw [show h' - (h + (C * p) • f) = h' - h - (C * 2 ^ (k * ℓ ^ C')) • f + (C * r) • f by rw [← eq]; module]
    exact Divisors.add_mem far (nef _)
  · have g0 := wt'.gauges_nonneg (h := h') (E := E)
    have := size_nonneg h' E
    simp only [gauges_mul, one_mul, inv_inv]
    linarith only [mul_le_mul_of_nonneg_right V₅ (by positivity : 0 ≤ B * size h' E), mul_le_mul_of_nonneg_right V₆ (by positivity : 0 ≤ A / 2 ^ k * size h' E),
      mul_le_mul_of_nonneg_right V₇ (mul_nonneg (by positivity : (0 : ℝ) ≤ (ℓ ^ C') ^ k) g0)]

end FormsAsCovers.Summit.Transport
