import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.SeparationOfVariables
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.GammaFactor
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.LocalCharacters

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open NumberField GaussianFoundations.Ideles Filter Topology ComplexConjugate
open MeasureTheory hiding integral
open Complex (I exp)

variable {h k : ℝ → ℂ} {f g : ℂ → ℂ} {m n : ℝ} {r q : ℝ → ℝ}

structure Continues (h : ℝ → ℂ) (g : ℂ → ℂ) : Prop where
  meromorphic : Meromorphic g
  eq : ∀ᵐ t : ℝ, g (-5 + t * I) = h t

namespace Continues

theorem congr (a : Continues h f) (e : ∀ᵐ t, h t = k t) : Continues k f := ⟨a.1, EventuallyEq.trans a.2 e⟩
theorem unique (a : Continues h f) (b : Continues h g) : Mostly fun s => f s = g s := mostly_eq a.1 b.1 (EventuallyEq.trans a.2 (.symm b.2))
theorem const (c) : Continues (fun _ => c) fun _ => c := ⟨.const c, .of_forall fun _ => rfl⟩
theorem mul (a : Continues h f) (b : Continues k g) : Continues (fun t => h t * k t) fun s => f s * g s := ⟨a.1.mul b.1, EventuallyEq.mul a.2 b.2⟩
theorem div (a : Continues h f) (b : Continues k g) : Continues (fun t => h t / k t) fun s => f s / g s := ⟨a.1.div b.1, EventuallyEq.div a.2 b.2⟩

theorem prod {ι : Type} (s : Finset ι) {h : ι → ℝ → ℂ} {g : ι → ℂ → ℂ} (a : ∀ i ∈ s, Continues (h i) (g i)) :
    Continues (fun t => ∏ i ∈ s, h i t) fun z => ∏ i ∈ s, g i z :=
  ⟨fun z => .fun_prod fun i m => (a i m).1 z, (s.eventually_all.2 fun i m => (a i m).2).mono fun _ => Finset.prod_congr rfl⟩

theorem add (a : Continues h f) (u : ℝ) : Continues (fun t => h (u + t)) fun s => f (s + u * I) :=
  ⟨meromorphic_add a.1 _, (ae_add a.2 u).mono fun t e => by rw [← e]; push_cast; ring_nf⟩

theorem continues_exp (k : ℂ) : Continues (fun t => exp (k * t * I)) fun s => exp (k * (s + 5)) :=
  ⟨meromorphic_of_entire (by fun_prop), .of_forall fun t => by ring_nf⟩

theorem ne (a : Continues h f) : Mostly (f · ≠ 0) ↔ ∀ᵐ t, h t ≠ 0 := by
  refine ⟨fun n => by filter_upwards [a.2, n.ae (-5)] with t e n; rwa [← e], fun n => (mostly_or a.1).resolve_left fun z => ?_⟩
  obtain ⟨t, e, n, z⟩ := (a.2.and (n.and (z.ae (-5)))).exists
  exact n (e ▸ z)

end Continues

def Turns (h : ℝ → ℂ) (m : ℝ) (r : ℝ → ℝ) : Prop := ∃ g, Continues h g ∧ HasRate (fun t => g (1 / 2 + t * I)) m r

namespace Turns

theorem hasRate : Turns h m r → Continues h f → HasRate (fun t => f (1 / 2 + t * I)) m r := fun ⟨_, a, b⟩ c => b.congr ((a.unique c).ae _)
theorem unique (a : Turns h m r) : Turns h n q → m = n ∧ r = q := fun ⟨_, b, c⟩ => (a.hasRate b).unique c

theorem mul : Turns h m r → Turns k n q → Turns (fun t => h t * k t) (m + n) fun t => r t + q t :=
  fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, b.mul d⟩

theorem prod {ι : Type} (s : Finset ι) {h : ι → ℝ → ℂ} {m : ι → ℝ} {r : ι → ℝ → ℝ} (a : ∀ i ∈ s, Turns (h i) (m i) (r i)) :
    Turns (fun t => ∏ i ∈ s, h i t) (∑ i ∈ s, m i) fun t => ∑ i ∈ s, r i t := by
  choose! g a b using a
  exact ⟨_, .prod s a, .prod s b⟩

theorem add (u) : Turns h m r → Turns (fun t => h (u + t)) m fun t => r (u + t) :=
  fun ⟨_, a, b⟩ => ⟨_, a.add u, (b.add u).congr (.of_forall fun t => by push_cast; ring_nf)⟩

theorem turns_const_mul_exp {c : ℂ} (n : c ≠ 0) (k : ℝ) : Turns (fun t => c * exp (-(k * t * I))) (Real.log ‖c‖ - 11 / 2 * k) fun _ => k := by
  refine ⟨_, ((Continues.const c).mul (.continues_exp (-k))).congr (by simp), ?_⟩
  convert HasRate.hasRate_const_mul_exp (mul_ne_zero n (Complex.exp_ne_zero (-(11 / 2 * k)))) k using 1
  · ext t; rw [mul_assoc c, ← Complex.exp_add]; ring_nf
  · simp [Real.log_mul, n, Complex.norm_exp, sub_eq_add_neg]

end Turns

variable [Datum] {S : Finset (Place E)} {α : Place E → Fin 3 → ℂ}

@[simp] theorem Types.inl_mem {v} : .inl v ∈ placesWithInfinite S ↔ v ∈ S := Finset.inl_mem_disjSum
@[simp] theorem Types.inr_mem {w} : .inr w ∈ placesWithInfinite S := by simp [placesWithInfinite]

namespace Twists

variable (T : Twists S α)

def outer (χ : Global) : ℝ := Real.log (conductor S χ) + T.d

def Nonzero : Prop := ∀ χ (t : ℝ), T.L χ (6 + t * I) ≠ 0

theorem continues (χ) : Continues (fun t => T.L χ (-5 + t * I) / conj (T.L χ (6 + t * I))) fun s => T.L χ s / mirror (T.L χ) s :=
  have a := meromorphic_of_entire (T.entire χ)
  .div ⟨a, .of_forall fun _ => rfl⟩ ⟨meromorphic_mirror a, .of_forall fun t => by convert mirror_line (f := T.L χ) (-5) t using 4 <;> norm_num⟩

theorem continues_ratio (χ) : Continues (T.ratio χ) fun s => T.L χ s / mirror (T.L χ) s * exp (3 * T.outer χ * (s + 5)) := (T.continues χ).mul (.continues_exp _)

variable {T} (ne : T.Nonzero)
include ne

theorem Nonzero.mostly (χ) : Mostly (T.L χ · ≠ 0) := mostly_ne (meromorphic_of_entire (T.entire χ)) (T.entire χ _).continuousAt (ne χ 0)
theorem Nonzero.ratio (χ) : ∀ᵐ t, T.ratio χ t ≠ 0 := ((ne.mostly χ).ae (-5)).mono fun t n => by simp [Twists.ratio, n, ne χ t]

theorem Nonzero.norm (χ) : ∀ᵐ t : ℝ, ‖T.L χ (1 / 2 + t * I) / mirror (T.L χ) (1 / 2 + t * I)‖ = 1 :=
  ((ne.mostly χ).ae (1 / 2)).mono fun t n => by rwa [mirror_half, norm_div, Complex.norm_conj, div_self_eq_one₀, norm_ne_zero_iff]

end Twists

namespace Factors

variable [HasDense] {F : Factors S α} (ne : F.Nonzero) {p : Spot}
include ne

theorem exists_continues (hp : p ∈ placesWithInfinite S) (θ) : ∃ g, Continues (fun t => F.γ p (twist θ t)) g ∧ Mostly (g · ≠ 0) := by
  classical
  have base : ∀ p : placesWithInfinite S, ∃ θ g, Continues (fun t => F.γ p (twist θ t)) g := by
    rintro ⟨v | w, m⟩
    · obtain ⟨n, h⟩ := F.deep v (by simpa using m)
      obtain ⟨θ, l⟩ := Types.exists_depth v n
      obtain ⟨k, -, e⟩ := h θ l
      exact ⟨θ, _, ((Continues.const (F.γ (.inl v) θ)).mul (.continues_exp (-(3 * k)))).congr (.of_forall fun t => .trans (by simp) (e t).symm)⟩
    · obtain ⟨g, a, e⟩ := F.real w 1
      exact ⟨1, g, a.1, .of_forall e⟩
  lift p to placesWithInfinite S using hp
  choose η g a using base
  obtain ⟨u, χ, e⟩ := (HasDense.out (placesWithInfinite S) (Function.update η p θ)).nonempty
  obtain ⟨c, k⟩ := F.product χ
  have k (t) : F.ratio χ t = F.γ p (twist θ (u p + t)) * (c * ∏ x ∈ {p}ᶜ, F.γ x.1 (twist (η x) (u x + t))) := by
    rw [k, ← Finset.prod_coe_sort, Fintype.prod_eq_mul_prod_compl p, e, Function.update_self, twist_twist, mul_left_comm]
    congr 2
    exact Finset.prod_congr rfl fun x m => by rw [e, Function.update_of_ne (by simpa using m), twist_twist]
  have b := (((F.continues_ratio χ).div ((Continues.const c).mul (.prod {p}ᶜ fun x _ => (a x).add (u x)))).congr
    ((ne.ratio χ).mono fun t n => div_eq_of_eq_mul (right_ne_zero_of_mul (k t ▸ n)) (k t))).add (-u p)
  exact ⟨_, b.congr (by simp), b.ne.2 ((ae_add (ne.ratio χ) _).mono fun t n => left_ne_zero_of_mul (k _ ▸ n))⟩

theorem exists_turns (hp : p ∈ placesWithInfinite S) (θ) : ∃ m r, Turns (fun t => F.γ p (twist θ t)) m r := by
  classical
  obtain ⟨g, c, m, a, e⟩ : ∃ g c m, Continues (fun t => F.γ p (twist θ t)) g ∧ ∀ᵐ t : ℝ, ‖g (1 / 2 + t * I)‖ = Real.exp (c * t + m) := by
    obtain ⟨η, rfl⟩ := Function.surjective_eval (β := fun p => Char (loc p).K) p θ
    choose g a n using fun p : placesWithInfinite S => exists_continues ne p.2 (η p)
    refine (exists_exponential (σ := 1 / 2) (fun p => (a p).1) n ((HasDense.out (placesWithInfinite S) (η ·)).mono ?_) ⟨p, hp⟩).elim
      fun c ⟨m, e⟩ => ⟨_, c, m, a ⟨p, hp⟩, e⟩
    rintro u ⟨χ, e⟩
    obtain ⟨c, k⟩ := F.product χ
    obtain ⟨t, n⟩ := (ne.ratio χ).exists
    have n := left_ne_zero_of_mul (k t ▸ n)
    have := (Continues.prod .univ fun x _ => (a x).add (u x)).unique (((F.continues_ratio χ).div (.const c)).congr (.of_forall fun t => by
      rw [k, mul_div_cancel_left₀ _ n, ← Finset.prod_coe_sort]; simp only [e, twist_twist]))
    use Real.exp (3 * F.outer χ * (1 / 2 + 5)) / ‖c‖
    filter_upwards [this.ae (1 / 2), ne.norm χ] with t e o
    simp only [add_comm (u _), Complex.ofReal_add, add_mul, ← add_assoc]
    rw [e, norm_div, norm_mul, o]; simp [Complex.norm_exp]
  suffices c = 0 from (exists_rate (σ := 1 / 2) (m := m) a.1 (by simpa only [this, zero_mul, zero_add] using e)).elim fun r b => ⟨m, r, g, a, b⟩
  obtain v | w := p
  · obtain ⟨u, n, k⟩ := Types.exists_period (v := v) θ
    have := a.unique ((a.add u).congr (.of_forall fun t => congrArg _ (add_comm t u ▸ k t)))
    obtain ⟨t, x, y, z⟩ := (e.and ((ae_add e u).and (this.ae (1 / 2)))).exists
    rw [add_comm u, Complex.ofReal_add, add_mul, ← add_assoc, ← z, x] at y
    simpa [n] using y
  · obtain ⟨f, b, k⟩ := F.real w θ
    refine b.slope_eq (m := m) ?_
    filter_upwards [e, (a.unique ⟨b.1, .of_forall k⟩).ae (1 / 2)] with t e k
    rwa [← k]

theorem exists_rates : ∃ m r : ∀ p, Char (loc p).K → ℝ, ∀ p ∈ placesWithInfinite S, ∀ θ,
    Turns (fun t => F.γ p (twist θ t)) (m p θ) (fun t => r p (twist θ t)) ∧ ∀ t, m p (twist θ t) = m p θ := by
  choose! m r a using fun p => exists_turns ne (p := p)
  refine ⟨m, fun p θ => r p θ 0, fun p hp θ => ?_⟩
  have e (t) := (a p hp (twist θ t)).unique (by simpa only [twist_twist] using (a p hp θ).add t)
  exact ⟨by simpa only [e, add_zero] using a p hp θ, fun t => (e t).1⟩

end Factors

end SteinbergRankThree.Analysis.Standard
