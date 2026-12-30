import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Planes.LegScaling
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace RankTwoForms
open GaussianFoundations Filter Topology MeasureTheory Finset Real

class Weight.IsIntegral {α : Type} [MeasurableSpace α] (w : Weight α) : Prop where
  out : ∃ μ : Measure α, IsProbabilityMeasure μ ∧ ∀ f, Measurable f → Bdd f → w f = ∫ a, f a ∂μ

theorem Bdd.integral {α β : Type} [MeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ] {f : α → β → ℝ} (b : Bdd fun z : α × β => f z.1 z.2) :
    Bdd fun a => ∫ b, f a b ∂μ := let ⟨_, h⟩ := b; ⟨_, fun a => norm_integral_le_of_norm_le_const (f := f a) (.of_forall fun b => h (a, b))⟩

namespace Weight.IsIntegral
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (w : Weight α) [h : w.IsIntegral] {f : β → α → ℝ}

instance (μ : Measure α) [IsProbabilityMeasure μ] : (ofMeasure μ).IsIntegral := ⟨μ, ‹_›, fun _ m b => ofMeasure_apply (b.integrable m.aestronglyMeasurable)⟩

instance (a : α) : (dirac a).IsIntegral := ⟨.dirac a, inferInstance, fun _ m _ => (integral_dirac' _ _ m.stronglyMeasurable).symm⟩

instance [Fintype α] [Nonempty α] [MeasurableSingletonClass α] : (uniform α).IsIntegral :=
  ⟨(Fintype.card α : ENNReal)⁻¹ • .count, ⟨by simp [ENNReal.inv_mul_cancel]⟩, fun _ _ _ => by simp [uniform_apply, div_eq_inv_mul]⟩

protected theorem map {e : α → β} (m : Measurable e) : (w.map e).IsIntegral := let ⟨μ, _, h⟩ := h
  ⟨μ.map e, ⟨by simp [Measure.map_apply m]⟩, fun _ k b => (h _ (k.comp m) (b.comp e)).trans (integral_map m.aemeasurable k.aestronglyMeasurable).symm⟩

theorem measurable (m : Measurable fun z : β × α => f z.1 z.2) (b : Bdd fun z : β × α => f z.1 z.2) : Measurable fun x => w (f x) := by
  obtain ⟨μ, _, h⟩ := h
  convert (m.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable with x
  exact h _ (m.comp measurable_prodMk_left) (b.comp (x, ·))

theorem integral (ν : Measure β) [IsFiniteMeasure ν] (m : Measurable fun z : β × α => f z.1 z.2) (b : Bdd fun z : β × α => f z.1 z.2) :
    ∫ x, w (f x) ∂ν = w fun a => ∫ x, f x a ∂ν := by
  obtain ⟨μ, _, h⟩ := h
  rw [h _ (m.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable (Bdd.integral (b.comp Prod.swap)),
    ← integral_integral_swap (f := f) (b.integrable m.aestronglyMeasurable)]
  congr 1 with x; exact h _ (m.comp measurable_prodMk_left) (b.comp (x, ·))

instance prod (v : Weight β) [k : v.IsIntegral] : (w.prod v).IsIntegral := by
  obtain ⟨μ, _, h⟩ := h
  have ⟨ν, _, e⟩ := k.out
  refine ⟨μ.prod ν, inferInstance, fun f m b => ?_⟩
  rw [prod_apply, h _ (measurable v m b) (bdd_apply v b), integral_prod _ (b.integrable m.aestronglyMeasurable)]
  congr 1 with x; exact e _ (m.comp measurable_prodMk_left) (b.comp _)

instance pow : ∀ n, (w.pow n).IsIntegral
  | 0 => inferInstanceAs (dirac _).IsIntegral
  | n + 1 => have := pow n; .map _ (measurable_pi_iff.2 (Fin.cases measurable_fst fun j => (measurable_pi_apply j).comp measurable_snd))

end Weight.IsIntegral

namespace Points.Blocks
open Planes
variable {e e' : RayPrime → ℝ} {c : ℝ} {n : ℕ}

def Rare (e : RayPrime → ℝ) : Prop := Tendsto (fun t => ∑ p ∈ primesIn 1 t, log p / p * max (e p) 0) atTop (𝓝 0)

namespace Rare

theorem of_le {u : ℝ → ℝ} (t : Tendsto u atTop (𝓝 0)) (h : ∀ᶠ t in atTop, ∑ p ∈ primesIn 1 t, log p / p * max (e p) 0 ≤ u t) : Rare e :=
  squeeze_zero' (.of_forall fun _ => by positivity) h t

theorem mono (h : Rare e) (l : ∀ᶠ p in cofinite, e' p ≤ e p) : Rare e' :=
  of_le h <| (eventually_primesIn l 1).mono fun _ l => by gcongr with p m; exact l p m

theorem add (h : Rare e) (k : Rare e') : Rare fun p => e p + e' p := of_le (by simpa using Tendsto.add h k) <| .of_forall fun _ => by
  simp only [← sum_add_distrib, ← mul_add]; gcongr; grind

theorem mul (h : Rare e) (p : 0 ≤ c) : Rare fun p => c * e p := of_le (by simpa using h.const_mul c) <| .of_forall fun _ => by
  simp only [mul_sum, mul_left_comm c, mul_max_of_nonneg _ _ p, mul_zero, le_rfl]

theorem sum_le (t) (h : ∀ p ∈ primesIn 1 t, e p ≤ c) (p : 0 ≤ c) : ∑ p ∈ primesIn 1 t, log p / p * max (e p) 0 ≤ classDeg * log 4 * exp 1 * c := by
  grw [← sum_primesIn_le 1 t, sum_mul]; gcongr with q m; exact max_le (h q m) p

theorem of_tendsto (h : Tendsto e cofinite (𝓝 0)) : Rare e := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (by positivity), fun ε p => ?_⟩
  obtain ⟨c, p, l⟩ := exists_pos_mul_lt p (classDeg * log 4 * exp 1)
  exact (eventually_primesIn (h.eventually_le_const p) 1).mono fun t h => (sum_le t h p.le).trans_lt l

theorem mean {T : Type} [MeasurableSpace T] (w : Weight T) [i : w.IsIntegral] {e : RayPrime → T → ℝ} (h : ∀ B, Rare (e · B))
    (m : ∀ p, Measurable (e p)) (b : Bdd fun z : _ × T => e z.1 z.2) : Rare fun p => w (e p) := by
  obtain ⟨μ, _, i⟩ := i
  have ⟨C, c, l⟩ := b.exists_pos
  have b p : Bdd (e p) := b.comp (p, ·)
  have := tendsto_integral_filter_of_norm_le_const (μ := μ) (.of_forall fun _ => by fun_prop)
    ⟨_, .of_forall fun t => .of_forall fun B => (abs_of_nonneg (by positivity)).trans_le (sum_le t (fun p _ => le_of_abs_le (l (p, B))) c.le)⟩ (.of_forall h)
  refine of_le (integral_zero T ℝ ▸ this) (.of_forall fun t => ?_)
  rw [← i _ (by fun_prop) (by fun_prop)]
  simp only [Weight.map_sum, Weight.const_mul]; gcongr with p
  exact max_le (w.mono (fun _ => le_max_left ..) (b p)) (w.nonneg fun _ => le_max_right ..)

end Rare

theorem sum_range_mod (f : ℕ → ℝ) (p n : ℕ) : ∑ x ∈ range (p * n), f (x % p) = n * ∑ x ∈ range p, f x := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [mul_add_one, sum_range_add, h, Nat.cast_succ, add_one_mul]
    exact congrArg _ (sum_congr rfl fun x m => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 m)])

theorem slopes_mod (p : RayPrime) (f : ℕ → ℝ) : (slopes p fun x => f (x % p)) = (p : ℝ)⁻¹ * ∑ x ∈ range p, f x := by
  have := prime_pos p
  rw [slopes, Weight.map_apply, Weight.uniform_apply, Fin.sum_univ_eq_sum_range (fun x => f (x % p)), Fintype.card_fin,
    ← mul_pow_sub_one p.2.ne_zero, sum_range_mod]
  push_cast; field_simp

theorem slopes_eq_le (p : RayPrime) (y : ℕ) : (slopes p fun x => if x % p = y then 1 else 0) ≤ (p : ℝ)⁻¹ := by
  rw [slopes_mod p fun x => if x = y then 1 else 0, sum_ite_eq']; split <;> simp

instance (p : RayPrime) : (slopes p).IsIntegral :=
  have : Nonempty (Fin (p.1 ^ p.1)) := ⟨0, pow_pos p.2.pos _⟩
  .map _ .of_discrete

theorem Rare.residues {d : RayPrime → (Fin n → ℕ) → ℝ} {C : ℝ} (pos : ∀ p ζ, 0 ≤ d p ζ)
    (h : ∀ t ≥ 1, ∀ ζ : Fin n → ℕ, (∀ j, ζ j ≤ exp t) → ∀ S : Finset RayPrime, ∑ p ∈ S, log p / √p * d p ζ ≤ C * t) :
    Rare fun p => (slopes p).pow n fun x => d p fun j => x j % p := by
  have sum (p : RayPrime) (f : (Fin n → ℕ) → ℝ) :
      ((slopes p).pow n fun x => f fun j => x j % p) = (p : ℝ)⁻¹ ^ n * ∑ ζ ∈ Fintype.piFinset fun _ => range p, f ζ := by
    clear * -
    induction n with
    | zero => simp; congr; subsingleton
    | succ n h =>
      have (x) (y : Fin n → ℕ) : (fun j => (Fin.cons x y : _ → ℕ) j % p) = Fin.cons (x % p) fun j => y j % p := Fin.comp_cons (· % p.1) ..
      simp only [Weight.pow_succ_apply, this, fun x => h fun y => f (Fin.cons x y), Weight.const_mul]
      rw [slopes_mod p fun x => ∑ y ∈ _, f (Fin.cons x y), pow_succ, mul_assoc, ← sum_product']; congr 2
      exact sum_equiv (Fin.consEquiv fun _ => ℕ) (by simp [Fin.forall_fin_succ]) fun _ _ => rfl
  have lim : Tendsto (fun t => (t + 2) / exp (t / 2)) atTop (𝓝 0) := by
    have k n := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.atTop_div_const two_pos)
    convert ((k 1).add (k 0)).const_mul 2 using 2 <;> simp [exp_neg]; ring
  refine of_le (mul_zero (exp 1 ^ n * |C|) ▸ lim.const_mul _) ((eventually_ge_atTop 0).mono fun t o => ?_)
  let Z := Fintype.piFinset fun _ : Fin n => range ⌊exp (t + 1)⌋₊
  calc _ ≤ ∑ p ∈ primesIn 1 t, (exp (t / 2))⁻¹ * (log p / √p) * ((exp t)⁻¹ ^ n * ∑ ζ ∈ Z, d p ζ) := sum_le_sum fun p m => by
        have q := prime_pos p
        have lo := (le_log_iff_exp_le q).1 (mem_primesIn.1 m).1
        have := sum_nonneg (s := Fintype.piFinset fun _ => range p) fun ζ _ => pos p ζ
        rw [sum, max_eq_left (by positivity), exp_half, show log p / p = (√p)⁻¹ * (log p / √p) by field_simp; rw [sq_sqrt q.le, mul_comm]]
        gcongr
        · exact fun _ _ _ => pos ..
        · exact Fintype.piFinset_subset _ _ fun _ => range_mono (Nat.le_floor ((log_le_iff_le_exp q).1 (mem_primesIn.1 m).2.le))
    _ = (exp (t / 2))⁻¹ * (exp t)⁻¹ ^ n * ∑ ζ ∈ Z, ∑ p ∈ primesIn 1 t, log p / √p * d p ζ := by
      rw [sum_comm]; simp only [mul_sum]; congr! 2; ring
    _ ≤ (exp (t / 2))⁻¹ * (exp t)⁻¹ ^ n * ∑ ζ ∈ Z, |C| * (t + 2) := by
      gcongr with ζ m
      grw [← le_abs_self]
      exact h _ (by linarith) ζ (fun j => (Nat.lt_of_lt_floor (mem_range.1 (Fintype.mem_piFinset.1 m j))).le.trans (by simp)) _
    _ ≤ _ := by
      simp only [Z, sum_const, Fintype.card_piFinset_const, card_range, nsmul_eq_mul, Nat.cast_pow]
      grw [Nat.floor_le (exp_pos _).le, exp_add, mul_pow, inv_pow]; apply le_of_eq; generalize exp 1 = e; field_simp

end Points.Blocks
end RankTwoForms
