import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.RealPolarisations
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.Statement
import Gln.GaussianModel.SteinbergForms.Legs.Places.AlgebraicIntegerPrimes
import Gln.GaussianModel.SteinbergForms.Theta.Torus.PolarisationClasses

noncomputable section
namespace SteinbergForms.Legs
open Abelian hiding Model
open GaussianFoundations Maass Theta Ordinary Filter Topology Matrix
open GaussianFoundations.Motives (GalQ)
open Fintype (card)
open scoped ComplexOrder

theorem Prime.Has.frobenius {P : Prime} {Q σ} (h : P.Has Q) (f : P.IsFrob σ) : Q.Frobenius 1 σ := fun x l => by
  obtain ⟨K, m⟩ := (Heights.eventually_mem x).exists
  obtain ⟨s, a, near, b⟩ := exists_near_one Q (fun _ : Unit => m) (fun _ => l) 1
  have key {y} (m : y ∈ Heights.fieldIntegers K) : Q.v (σ y - y ^ Q.p) < 1 := h.p_eq ▸ (h.mem_iff _).1 (f ⟨y, by convert! (Heights.mem_fieldIntegers.1 m).2⟩)
  have one : Q.v s = 1 := by simpa using Q.v.map_one_sub_of_lt (near.trans_lt (by simpa using Q.v_lt))
  have two : Q.v (σ s) = 1 := by simpa [one] using Q.v.map_eq_of_sub_lt (x := s ^ Q.p) (by simpa [one] using key a)
  rw [← one_mul (Q.v _), ← two, ← map_mul, two]
  convert Q.v.map_sub_lt (key (b ())) (y := (σ s - s ^ Q.p) * x ^ Q.p) (by grw [map_mul, map_pow, l]; simpa using key a) using 2; simp; ring

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {τ : Scale} {s c w δ ε C : ℝ} {G H : Matrix ι ι ℂ} {a : α → V × ℝ}

theorem eventually_above (p : G.PosDef) (d : 0 < δ) : ∀ᶠ X : _ × _ in 𝓝 (G, (1 + δ / 2) • G), X.1.IsHermitian → X.2.IsHermitian → Above δ X.1 X.2 := by
  have h := eventually_posDef (p.smul (half_pos d))
  filter_upwards [(Continuous.tendsto' (f := fun X : _ × Matrix ι ι ℂ => X.2 - X.1) (by fun_prop) (G, (1 + δ / 2) • G) _ (by module)).eventually h,
    (Continuous.tendsto' (f := fun X : Matrix ι ι ℂ × Matrix ι ι ℂ => (1 + δ) • X.1 - X.2) (by fun_prop) (G, (1 + δ / 2) • G) _ (by module)).eventually h] with X a b x y
  exact ⟨(a (y.sub x)).posSemidef, (b ((x.smul (.all _)).sub y)).posSemidef⟩

theorem exists_above (z : Polarised A) (p : 0 < w) (d : 0 < δ) : ∃ H, A.Ample z.Λ H ∧ ∃ s > (0 : ℝ), ∀ᶠ G in 𝓝 z.pol, G.IsHermitian → Above δ (w • G) (s • H) := by
  obtain ⟨H, h⟩ := exists_classes A z.Λ .factorial (Submodule.smul_mem _ (1 + δ / 2) (Submodule.smul_mem _ w z.real))
  obtain ⟨i, a, k⟩ := ((h.ample ((z.posDef.smul p).smul (by positivity))).and (h.tendsto.eventually
    ((continuous_swap.tendsto (_, _)).eventually (eventually_above (z.posDef.smul p) d)).curry_nhds)).exists
  exact ⟨_, a, _, inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos i)),
    (((continuous_const_smul w).tendsto _).eventually k).mono fun _ k g => k (g.smul (.all _)) (a.posDef.1.smul (.all _))⟩

theorem size_scale (z : Polarised A) (t) : (z.scale t).size = z.size := by simp [Polarised.size, Torus.vol_smul]; field

theorem ideal_scale (z : Polarised A) (t ν) : (z.scale t).ideal ν = z.ideal (ν * Real.exp t) := by
  ext; simp [Polarised.mem_ideal, Finsupp.weight_eq_sum, ← mul_div_assoc, ← Finset.sum_div, div_lt_iff₀, Real.exp_pos]

theorem exists_bounded [Finite α] (z : Polarised A) (p : 0 < w) (o : α → ℝ) : ∃ C, ∀ k, |o k| ^ card ι ≤ C * (w ^ card ι * z.size) := by
  have : 0 < z.size := mul_pos (Torus.vol_pos z.posDef) (Finset.prod_pos fun i _ => z.weight_pos i)
  simpa only [← div_le_iff₀ (mul_pos (pow_pos p _) this)] using Finite.exists_le _

namespace Problem

@[simps] def of [A.Algebraic] (z : Polarised A) (a : α → V × ℝ) (ample : A.Ample z.Λ H) (s : ℝ) : Problem V ι α :=
  { z with A, H, ample, site k := (a k).1, order k := (a k).2 / s }

theorem approx_of [A.Algebraic] {z : Polarised A} (ample : A.Ample z.Λ H) (p : 0 < w) (q : 0 < s) (h : Above δ (w • z.pol) (s • H))
    (b : ∀ k, |(a k).2| ^ card ι ≤ C * (w ^ card ι * z.size)) : (of z a ample s).Approx z w a s C δ :=
  ⟨rfl, p, q, rfl, by simp, fun k n => by rw [of_order, mul_div_cancel₀ _ q.ne']; rfl, h, b⟩

theorem Approx.scale {x : Problem V ι α} {z : Polarised A} (h : x.Approx z w a s C δ) (t) : x.Approx (z.scale t) w a (Real.exp t * s) C δ :=
  ⟨h.torus, h.w_pos, mul_pos (Real.exp_pos t) h.s_pos, h.lattice, h.site, fun k n => by rw [ideal_scale, mul_assoc, h.ideal]; congr 1; ring,
    by rw [Polarised.scale_pol, smul_comm, mul_smul]; exact h.above.smul (Real.exp_nonneg t), size_scale z t ▸ h.bounded⟩

variable {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] [Finite α] [Nonempty ι]

def Gives (y : Problem V ι α) (c : Config L α) (γ : GalQ) (s C δ : ℝ) : Prop :=
  ∃ (A : Torus V ι) (z : Polarised A) (w : ℝ) (a : _), y.Approx z w a s C δ ∧ c.Equiv ((z.family W γ w).comap a)

omit [HasAdic W] [Finite α] [Nonempty ι] in
theorem Approx.gives {x : Problem V ι α} {z : Polarised A} (h : x.Approx z w a s C δ) (γ : GalQ) (t) :
    x.Gives W (((z.scale t).family W γ w).comap a) γ (Real.exp t * s) C δ := ⟨_, _, _, _, h.scale t, .refl _⟩

variable (V ι α C) in
theorem eventually_gives (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ {x : Problem V ι α} {c γ s}, x.Gives W c γ s C δ → x.Near W c γ s δ ε :=
  (eventually_near V ι α C W e).mono fun _ h _ _ _ _ ⟨_, _, _, _, a, e⟩ => (h a _).congr e

theorem reduces_fixed {B : Type*} {c : GalQ × ℝ → Config L α} {c' : B → Config L α} {R} (C)
    (h : ∀ δ ∈ Set.Ioo 0 1, ∃ (x : Problem V ι α) (s : ℝ), (∀ b, x.Gives W (c b) b.1 (Real.exp b.2 * s) C δ) ∧ ∃ h > 0, ∃ p₀ : ℕ, ∀ b b' P u, R b b' P u → p₀ < P.p →
      ∃ (γ : GalQ) (Q : QPlace), (γ⁻¹ • P).Has Q ∧ (∀ z, Q.v ((γ⁻¹ * b.1) z) = Q.v z) ∧ ∃ (y : Problem V ι α) (r : ℝ),
        y.Gives W (c' b') γ (r * (Real.exp b.2 * s)) C δ ∧ 0 < u ∧ Specialises Q (γ⁻¹ * b.1 : GalQ) y x (h * u / Real.exp b.2) δ r) :
    Reduces W c c' (Real.exp ·.2) R := by
  refine reduces (V := V) (ι := ι) W fun ε e => ?_
  filter_upwards [eventually_gives V ι α C W e, Ioo_mem_nhdsGT one_pos] with δ near m
  obtain ⟨x, s, g, h, h0, p₁, k⟩ := h δ m
  obtain ⟨H, H0, p₀, height⟩ := x.exists_heightLe₂
  obtain ⟨C, l, l₀, l₁⟩ := ((eventually_gt_atTop (H * s)).and ((eventually_gt_atTop (p₀ : ℝ)).and (eventually_gt_atTop (p₁ : ℝ)))).exists
  have s0 : 0 < s := by simpa using (near (g (1, 0))).1
  refine ⟨C, h * s, by positivity, fun b => ⟨x, _, _, H, p₀, near (g b), height, H0.le, by nlinarith [Real.exp_pos b.2], l₀, fun b' P u r le => ?_⟩⟩
  obtain ⟨γ, Q, has, val, y, r, g, u0, k⟩ := k b b' P u r (Nat.cast_lt.1 (l₁.trans_le le))
  refine ⟨γ, Q, has, val, y, _, r, near g, u0, le_of_eq ?_, k⟩
  field

end Problem

theorem isPoint {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] [Finite α] [Nonempty ι] [A.Algebraic] (z : Polarised A) (p : 0 < w) (a : α → V × ℝ) :
    IsPoint W fun γ t => ((z.scale t).family W γ w).comap a := by
  classical
  obtain ⟨C, bound⟩ := exists_bounded z p (a · |>.2)
  have key {δ} (d : 0 < δ) : ∃ (x : Problem V ι α) (s : ℝ), x.Approx z w a s C δ :=
    let ⟨_, ample, _, q, h⟩ := exists_above z p d
    ⟨_, _, Problem.approx_of ample p q (h.self_of_nhds z.posDef.1) bound⟩
  refine ⟨?_, fun ε e => ?_, Problem.reduces_fixed (V := V) (ι := ι) W C fun δ m => ?_, Problem.reduces_fixed (V := V) (ι := ι) W C fun δ m => ?_⟩
  · obtain ⟨K, h⟩ := z.exists_uniform_level W (a · |>.1)
    filter_upwards [eventually_fixes (Heights.fld K).subtype] with u fix γ t
    have e (γ) := (z.family_scale W γ t p).comap a
    exact (((e _).trans ((h (γ * u : GalQ) γ (fun x m => congrArg γ (fix ⟨x, Subfield.subset_closure m⟩)) (Real.exp t * w) (by positivity)).comap
      fun k => (k, Real.exp t * (a k).2))).trans (e _).symm).below id
  · obtain ⟨δ, near, d : 0 < δ⟩ := ((Problem.eventually_near V ι α C W (half_pos e)).and self_mem_nhdsWithin).exists
    obtain ⟨x, s, h⟩ := key d
    filter_upwards [(Real.continuous_exp.tendsto 0).eventually (eventually_abs_sub_lt _ d)] with u l γ t
    obtain ⟨s0, one⟩ := near (h.scale t) γ
    obtain ⟨t0, two⟩ := near (h.scale (t + u)) γ
    have : |Real.exp (t + u) * s - Real.exp t * s| ≤ δ * (Real.exp t * s) := by
      rw [Real.exp_add, mul_right_comm, ← mul_sub_one, abs_mul, abs_of_pos s0, mul_comm, ← Real.exp_zero]; gcongr
    exact add_halves ε ▸ (two _ _ (by rw [sub_self, abs_zero]; positivity) (by rw [sub_self, abs_zero]; positivity)).1.trans (one _ _ this (by nlinarith)).2
  · obtain ⟨x, s, g⟩ := key m.1
    obtain ⟨h, h0, p₀, k⟩ := x.frobenius_up m.1 m.2.le
    refine ⟨x, s, fun b => g.gives W b.1 b.2, h, h0, p₀, ?_⟩
    rintro ⟨γ, t⟩ ⟨γ', _⟩ P _ ⟨f, rfl : _ = t + _, rfl⟩ l
    obtain ⟨Q, has⟩ := (γ'⁻¹ • P).exists_has
    have f : Q.Frobenius 1 (γ'⁻¹ * γ : GalQ) := has.frobenius (by simpa [mul_assoc] using f.conj γ'⁻¹)
    refine ⟨γ', Q, has, f.v_eq, x, Q.p, ?_, Real.exp_pos _, by simpa using k Q _ (has.p_eq ▸ l.le) f⟩
    convert! g.gives W γ' (t + Real.log P.p) using 1
    rw [Real.exp_add, Real.exp_log (mod_cast P.p.2.pos), has.p_eq, Prime.smul_p]; ring
  obtain ⟨x, s, g⟩ := key m.1
  obtain ⟨h, h0, p₀, k⟩ := x.frobenius_down m.1 m.2.le
  refine ⟨x, s, fun b => g.gives W b.1 b.2, h, h0, p₀, ?_⟩
  rintro ⟨γ, _⟩ ⟨γ', t⟩ P _ ⟨f, rfl : _ = t + _, rfl⟩ l
  obtain ⟨Q, has⟩ := (γ'⁻¹ • P).exists_has
  have f : Q.Frobenius 1 (γ⁻¹ * γ' : GalQ) := has.frobenius (by simpa [div_eq_mul_inv] using f.conj γ'⁻¹)
  have e : Real.exp (t + Real.log P.p) = Real.exp t * Q.p := by rw [Real.exp_add, Real.exp_log (mod_cast P.p.2.pos), has.p_eq, Prime.smul_p]
  have := Q.prime.pos
  refine ⟨γ', Q, has, fun z => by simpa using (f.v_eq ((γ'⁻¹ * γ) z)).symm, x, (Q.p : ℝ)⁻¹, ?_, Real.exp_pos _, ?_⟩
  · convert! g.gives W γ' t using 1; rw [e]; field
  convert k Q _ (γ'⁻¹ * γ : GalQ) (has.p_eq ▸ l.le) f (by simp) using 1; rw [e]; field

end SteinbergForms.Legs
