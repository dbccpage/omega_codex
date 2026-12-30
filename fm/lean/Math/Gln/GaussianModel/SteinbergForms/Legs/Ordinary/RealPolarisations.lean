import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.PassageToModels

noncomputable section
namespace SteinbergForms.Legs
open Abelian hiding Model
open GaussianFoundations Maass Theta Ordinary Filter Topology Matrix
open GaussianFoundations.Motives (GalQ)
open Fintype (card)
open scoped ComplexOrder

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {τ : Scale} {s t ν w δ ε C : ℝ} {G H : Matrix ι ι ℂ}

def Above (δ : ℝ) (G H : Matrix ι ι ℂ) : Prop := (H - G).PosSemidef ∧ ((1 + δ) • G - H).PosSemidef

omit [Fintype ι] in
theorem Above.smul (h : Above δ G H) (p : 0 ≤ s) : Above δ (s • G) (s • H) := by
  simpa only [Above, smul_sub, smul_comm s (1 + δ)] using And.intro (h.1.smul p) (h.2.smul p)

variable {L : Lin} [World L] (W : AllFields τ L)

namespace Problem

structure Approx (x : Problem V ι α) {A : Torus V ι} (z : Polarised A) (w : ℝ) (a : α → V × ℝ) (s C δ : ℝ) : Prop where
  torus : x.A = A
  w_pos : 0 < w
  s_pos : 0 < s
  lattice : z.Λ = x.Λ
  site (k) : (a k).1 - x.site k ∈ x.Λ
  ideal (k) (n : ℝ) : z.ideal ((a k).2 * n) = x.polarised.ideal (s * x.order k * n)
  above : Above δ (w • z.pol) (s • x.H)
  bounded (k) : |(a k).2| ^ card ι ≤ C * (w ^ card ι * z.size)

variable [Finite α]

def Near (x : Problem V ι α) (c : Config L α) (γ : GalQ) (s δ ε : ℝ) : Prop :=
  0 < s ∧ ∀ t ν, |t - s| ≤ δ * s → |ν - s| ≤ 2 * δ * s → c.Below (x.config W γ t ν) ε ∧ (x.config W γ t ν).Below c ε

variable {W} in
theorem Near.congr {x : Problem V ι α} {c c' : Config L α} {γ} (h : x.Near W c γ s δ ε) (e : c'.Equiv c) : x.Near W c' γ s δ ε := by
  have (Y : α → L.Sub Unit) : c'.count Y = c.count Y := e id Y
  simpa only [Near, Config.Below, this] using h

variable [HasAdic W] [Nonempty ι]

theorem below_orders [Fintype α] {A : Torus V ι} [A.Algebraic] (z : Polarised A) (γ) (p : 0 < w) {a : α → V × ℝ} (h : ∀ k, |(a k).2| ^ card ι ≤ C * (w ^ card ι * z.size))
    (s0 : 0 ≤ s) (t0 : 0 ≤ t) (t2 : t ≤ 2) (l : |t - s| ≤ δ) : ((z.family W γ w).comap fun k => ((a k).1, s * (a k).2)).Below
      ((z.family W γ w).comap fun k => ((a k).1, t * (a k).2)) (card α * (δ * 2 ^ (card ι - 1) * |C|)) := by
  have := (abs_nonneg _).trans l
  refine (Config.below_sum _ _ _).mono ((Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (nsmul_eq_mul ..))
  obtain o | o := le_total (a k).2 0
  · rw [z.ker_of_nonpos W γ w _ (mul_nonpos_of_nonneg_of_nonpos t0 o), excess_eq_zero₂.2 le_top]; positivity
  obtain le | le := le_total t s
  · rw [excess_eq_zero₂.2 (z.ker_anti W γ w _ (by gcongr))]; positivity
  have : 0 < z.size := mul_pos (Torus.vol_pos z.posDef) (Finset.prod_pos fun i _ => z.weight_pos i)
  grw [z.excess_ker_le W γ p _ (by positivity) (by gcongr), div_le_iff₀ (by positivity), ← sub_mul, (le_abs_self _).trans l, t2, mul_assoc _ |C|, ← le_abs_self C, ← h k,
    abs_of_nonneg o, ← pow_sub_one_mul (Fintype.card_ne_zero (α := ι))]
  apply le_of_eq; ring

variable (V ι α C) in
theorem eventually_near (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ {x : Problem V ι α} {A : Torus V ι} {z : Polarised A} {w a s}, x.Approx z w a s C δ →
    ∀ γ : GalQ, x.Near W ((z.family W γ w).comap a) γ s δ ε := by
  classical
  have := Fintype.ofFinite α
  have small {f : ℝ → ℝ} (c : ContinuousAt f 0) (z : f 0 = 0) : ∀ᶠ δ in 𝓝[>] 0, f δ ≤ ε / 3 := (c.eventually_le_const (by rw [z]; positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT one_half_pos, small (f := fun δ => card α * (2 * δ * 2 ^ (card ι - 1) * |C|)) (by fun_prop) (by simp),
    small (f := fun δ => 1 - ((1 - δ) / (1 + δ) ^ 2) ^ card ι) (by fun_prop (disch := simp)) (by simp)] with δ ⟨δ0, δ1⟩ one two x A z w a s h γ
  obtain rfl := h.torus
  have s0 := h.s_pos
  have w0 := h.w_pos
  refine ⟨s0, fun t ν ht hν => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ u, u * s = t := ⟨_, div_mul_cancel₀ _ s0.ne'⟩
  obtain ⟨ν, rfl⟩ : ∃ u, u * s = ν := ⟨_, div_mul_cancel₀ _ s0.ne'⟩
  rw [← sub_one_mul, abs_mul, abs_of_pos s0, mul_le_mul_iff_left₀ s0] at ht hν
  obtain ⟨t1, t2⟩ := _root_.abs_le.1 ht
  obtain ⟨ν1, ν2⟩ := _root_.abs_le.1 hν
  have d0 : 0 < 1 - δ := by linarith
  have key (y : Polarised x.A) {u t : ℝ} {o : α → ℝ} (u0 : 0 < u) (t1 : 1 - δ ≤ t) (t2 : t ≤ 1 + δ) (e : z.Λ = y.Λ) (l : Above δ (t • w • z.pol) (u • y.pol))
      (i : ∀ k n, z.ideal (ν * (a k).2 * n) = y.ideal (o k * n)) (Y) :
      |((z.family W γ ((1 - δ) * w)).comap fun k => ((a k).1, ν * (a k).2)).count Y - ((y.family W γ u).comap fun k => ((a k).1, o k)).count Y| ≤ ε / 3 := by
    have lower : (u • y.pol - ((1 - δ) * w) • z.pol).PosSemidef := by
      convert l.1.add (z.posDef.posSemidef.smul (mul_nonneg (sub_nonneg.2 t1) w0.le)) using 1; module
    have upper : (((1 + δ) ^ 2 * w) • z.pol - u • y.pol).PosSemidef := by
      convert l.2.add (z.posDef.posSemidef.smul (mul_nonneg (sub_nonneg.2 t2) (show 0 ≤ (1 + δ) * w by positivity))) using 1; module
    have det {y : Polarised x.A} {u : ℝ} (p : 0 < u) : 0 < x.A.vol z.Λ (u • y.pol) := Torus.vol_pos (y.posDef.smul p)
    have le : 1 - x.A.vol z.Λ (((1 - δ) * w) • z.pol) / x.A.vol z.Λ (u • y.pol) ≤ ε / 3 := by
      have := (Polarised.below_of_le W γ u0 (by positivity) e.symm upper Empty.elim (ν := 0) (ν' := 0) nofun).nonneg
      rw [sub_nonneg, ← e, div_le_one (det (by positivity))] at this
      grw [← two, ← div_le_div_of_nonneg_left (det (by positivity)).le (det u0) this]
      have := Torus.vol_pos (A := x.A) (Λ := z.Λ) z.posDef
      simp only [Torus.vol_smul, mul_pow, div_pow]; apply le_of_eq; field
    exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ((Polarised.below_of_le W γ (by positivity) u0 e lower _ fun k n _ => (i k n).le).mono le Y),
      sub_le_iff_le_add'.2 ((Polarised.below_of_ge W γ (by positivity) u0 e lower _ fun k n _ => (i k n).ge).mono le Y)⟩
  have A := key z w0 (t := 1) (by linarith) (by linarith) rfl ⟨by simpa using .zero, by simpa [add_smul] using (z.posDef.posSemidef.smul w0.le).smul δ0.le⟩ fun _ _ => rfl
  have B := key x.polarised (u := t * s) (t := t) (o := fun k => ν * s * x.order k) (by nlinarith) (by linarith) (by linarith) h.lattice
    (mul_smul t s x.H ▸ h.above.smul (by linarith)) fun k n => by convert h.ideal k (ν * n) using 2 <;> ring
  have E (Y) : ((x.polarised.family W γ (t * s)).comap fun k => ((a k).1, ν * s * x.order k)).count Y = (x.config W γ (t * s) (ν * s)).count Y :=
    Config.equiv_of_ker (c := (x.polarised.family W γ (t * s)).comap fun k => ((a k).1, ν * s * x.order k)) (c' := x.config W γ (t * s) (ν * s))
      (funext fun k => x.polarised.ker_congr W γ _ _ (h.site k)) id Y
  have U := below_orders W z γ w0 h.bounded zero_le_one (by linarith) (by linarith) hν
  have D := below_orders W z γ w0 h.bounded (s := ν) (by linarith) zero_le_one one_le_two ((abs_sub_comm ..).trans_le hν)
  simp only [one_mul] at U D
  constructor <;> intro Y <;> linarith [_root_.abs_le.1 (A Y), _root_.abs_le.1 (B Y), E Y, U Y, D Y]

variable (V ι) in
def Ordinarily {B : Type*} (c : Config L α) (c' : B → Config L α) (R : B → Prime → ℝ → Prop) (size C h δ ε : ℝ) : Prop :=
  ∃ (x : Problem V ι α) (γ : GalQ) (s H : ℝ) (p₀ : ℕ), x.Near W c γ s δ ε ∧ x.HeightLe p₀ H ∧ 0 ≤ H ∧ H * s < C * size ∧ p₀ < C ∧
    ∀ b P u, R b P u → C ≤ P.p → ∃ (γ' : GalQ) (Q : QPlace), (γ'⁻¹ • P).Has Q ∧ (∀ z, Q.v ((γ'⁻¹ * γ) z) = Q.v z) ∧ ∃ (y : Problem V ι α) (Δ r : ℝ),
      y.Near W (c' b) γ' (r * s) δ ε ∧ 0 < u ∧ h * u ≤ Δ * s ∧ Specialises Q (γ'⁻¹ * γ : GalQ) y x Δ δ r

omit [Finite α] [Nonempty ι] in
theorem Specialises.shallower {x y : Problem V ι α} {Q σ Δ Δ' r} (h : Specialises Q σ y x Δ δ r) (l : Δ' ≤ Δ) : Specialises Q σ y x Δ' δ r := by
  have (n : ℕ) : Q.v Q.p ^ (Δ * n) ≤ Q.v Q.p ^ (Δ' * n) :=
    NNReal.rpow_le_rpow_of_exponent_ge (Q.v.pos_iff.2 (Nat.cast_ne_zero.2 Q.prime.ne_zero)) Q.v_lt.le (by gcongr)
  obtain ⟨K, m, m', C, p, h⟩ := h
  exact ⟨K, m, m', C, p, h.mono fun n ⟨n', a, b, g, r, ρ, c, d, e⟩ => ⟨n', a, b, g, r, ρ, c, d, fun F f =>
    ⟨(e F f).1, (e F f).2.1, fun a x y k μ i v => ((e F f).2.2 a x y k μ i v).trans (this n)⟩⟩⟩

theorem reduces {B B' : Type*} {c : B → Config L α} {c' : B' → Config L α} {size R}
    (h : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∃ C, ∃ h > 0, ∀ b, Ordinarily V ι W (c b) c' (R b) (size b) C h δ ε) : Reduces W c c' size R := fun ε e => by
  obtain ⟨δ, ⟨C, h, h0, k⟩, δ0, δ1⟩ := ((h _ (half_pos e)).and (Ioo_mem_nhdsGT (show 0 < min 1 (ε / 4) by positivity))).exists
  rw [lt_min_iff] at δ1
  refine ⟨C, h, h0, fun b => ?_⟩
  obtain ⟨x, γ, s, H, p₀, ⟨s0, near⟩, height, H0, lt, large, k⟩ := k b
  obtain ⟨I, equiv, ht, spec⟩ := height.exists_model W γ s0 δ0 δ1.1 (le_trans (by positivity) lt.le) lt
  obtain ⟨u, d⟩ := near s ((1 - δ) * s) (by simp; positivity) (by rw [_root_.abs_le]; constructor <;> nlinarith)
  refine ⟨I, ((equiv.below id).trans d).mono (by linarith), (u.trans (equiv.symm.below id)).mono (by linarith), ht, fun b' P u r l => ?_⟩
  obtain ⟨γ', Q, has, val, y, Δ, r, ⟨r0, near⟩, u0, le, k⟩ := k b' P u r l
  obtain ⟨t, close, J, below, congr⟩ := spec y γ' P Q (h * u / s) r has (has.p_eq ▸ Nat.cast_lt.1 (large.trans_le l)) val (by positivity) (pos_of_mul_pos_left r0 s0.le)
    (k.shallower ((div_le_iff₀ s0).2 le))
  exact ⟨J, ((near t _ close (by rw [_root_.abs_le]; constructor <;> nlinarith)).1.trans below).mono (by linarith), div_mul_cancel₀ (h * u) s0.ne' ▸ congr⟩

end SteinbergForms.Legs.Problem
