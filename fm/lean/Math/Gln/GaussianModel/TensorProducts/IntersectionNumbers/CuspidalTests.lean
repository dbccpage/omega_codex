import Gln.GaussianModel.TensorProducts.IntersectionNumbers.CycleProducts
import Gln.GaussianModel.TensorProducts.Crossing.Main
import Gln.GaussianModel.TensorProducts.Hodge.Product

noncomputable section
namespace GaussianTensorProducts.Number
open Grand Grand.Limit Real Theory Finset MeasureTheory

variable {I P ι κ : Type} {n N : I → ℕ} [Fintype I] [Setting I n P] {R α β : ι → ℝ} {𝒯 : Theory R P} {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ v : ℝ} {X X' : ι → Loc P} {a b : ι → ℝ → ℝ} {u B : ι → P → ℝ} {y : ι → Cls P} {q : ι → ℕ}

variable (A) in
def trace (q j : ℕ) : ℂ := ∏ k, ∑ i, A k (place q) i ^ j

variable (𝒯 N A F v ρ) in
structure Forms : Prop where
  vector (k) : IsVector (N k) (A k) (F k)
  volume : HasVolume P N F v
  level (k i) : N k ∈ 𝒯.levels (fun _ => chain k) i
  pos : 0 < ρ
  short : ρ ≤ 1 / 8
  primes (i) : 𝒯.good i ⊆ placesOver {q | 5 ≤ q}

theorem Forms.comp (f : Forms N 𝒯 F A ρ v) (e : κ → ι) : Forms N (𝒯.comp e) F A ρ v := { f with level := fun k _ => f.level k _, primes := fun _ => f.primes _ }

theorem prod_power {q : ℕ} (pos : 0 < q) (j) : ∏ k, Cross.power q j (A k (place q)) = (exp ((half n - 1) * (j * log q) / 2) : ℝ) * trace A q j := by
  simp only [Cross.power, prod_mul_distrib, trace, prod_pow_eq_pow_sum, ← sum_mul]
  rw [← Complex.ofReal_pow, show √(q : ℝ) = exp (log q / 2) by rw [exp_half, exp_log (by positivity)], ← exp_nat_mul, half, Nat.cast_add, Nat.cast_mul]
  congr 3; push_cast; ring

theorem join_profiles {S} (x : Placed 𝒯 ρ α X) (x' : Placed 𝒯 ρ β X') (sa : Shape R (ρ / 2) α a) (sb : Shape R (ρ / 2) β b) (s : Primes 𝒯 S fun i => {q i})
    {j : ι → ℕ} (only : ∀ i (k : ℤ), |α i - β i - k * log (q i)| ≤ ρ → k = j i)
    (h : Evals R 𝒯.good B (fun i => dv (u i) * (Loc.conj (shaped ρ (α i) (a i) (X i)) * shaped ρ (β i) (b i) (X' i))) (fun i => own {q i} 1 (strip ρ (α i))) y) :
    letI c i σ := exp (half n / 2 * σ) * a i σ * (exp (half n / 2 * (σ - j i * log (q i))) * b i (σ - j i * log (q i)))
    Evals R 𝒯.good B (fun i => dv (u i) * (cut (strip ρ (α i)) * lab (fun p => c i (spot (α i) p)) * (Loc.conj (X i) * X' i)))
      (fun i => own {q i} 1 (strip ρ (α i))) y := by
  obtain ⟨g, Q, bQ, le⟩ := x'.fits_own_strip x s (.const 1) fun _ => le_rfl
  have st := x.conj.supportedTest.tame.step
  have st' := x'.supportedTest.tame.step
  refine Evals.null (𝒯 := 𝒯.full) h ((slim_abs_of_good g).div_const (c := fun i => big (Q i)) (.inv_of_le one_pos fun _ => one_le_big _) fun _ => (big_pos _).le)
    (.of_zero (fun i => by simp only [shaped, map_mul, Loc.conj_cut, Loc.conj_label]; tame) fun i p m r => ?_)
    (.of_le_mul bQ.big fun i p _ => (mul_div_cancel₀ _ (big_pos _).ne').ge)
  simp only [shaped, map_mul, Loc.conj_cut, Loc.conj_label, Pi.mul_apply, Pi.sub_apply, cut_apply, label_apply₂, profile, Complex.conj_ofReal]
  rw [boole_mul, ite_eq_right_iff, lt_div_iff₀' (big_pos _)]
  intro lt
  have z := r.coe_nonneg
  have below : r < strip ρ (α i) p / 2 := by
    rw [own, abs_of_nonneg (le_min (strip_nonneg x.pos p) (by simp [fibreWeight_nonneg]))] at lt; nlinarith [(lt_min_iff.1 lt).1, two_le_big (Q i)]
  have o : 0 < zp (q i) p := (fibreWeight_nonneg ..).lt_of_ne fun e => lt.not_ge (by simpa [own, ← e, strip_nonneg x.pos] using mul_nonneg (big_pos (Q i)).le z)
  obtain ⟨σ, l, k, -⟩ := exists_of_strip (α := α i) (p := p) x.pos x.short (by linarith)
  have iff {σ'} := tau_ne_zero_iff (s := σ') (s.prime i _ (mem_singleton_self _)) o k
  rw [ite_eq_left below, ite_eq_left (show r < strip ρ (α i) p by linarith), spot_eq (α := α i) k (by linarith [x.short])]
  by_cases na : a i σ = 0; · simp [na]
  by_cases nb : b i (σ - j i * log (q i)) = 0
  · split_ifs with c; swap; · simp [nb]
    obtain ⟨σ', l', k', -⟩ := exists_of_strip (α := β i) (p := p) x.pos x.short (by linarith)
    suffices b i σ' = 0 by simp [spot_eq (α := β i) k' (by linarith [x.short]), nb, this]
    obtain ⟨d, rfl⟩ := iff.1 k'
    by_contra ne
    have e := only i (-d) (by have := abs_le.1 (sa.around i _ na); have := abs_le.1 (sb.around i _ ne); rw [abs_le]; push_cast; constructor <;> linarith)
    exact ne (by simpa [neg_eq_iff_eq_neg.1 e, sub_eq_add_neg] using nb)
  · have k' : tau p (σ - j i * log (q i)) ≠ 0 := iff.2 ⟨-j i, by simp [sub_eq_add_neg]⟩
    have l' := sb.around i _ nb
    have := le i p m ⟨_, by linarith [x.pos], k'⟩
    rw [spot_eq (α := β i) k' (by linarith [x.short]), ite_eq_left (lt_of_mul_lt_mul_left (lt.trans_le (this.trans
      (mul_le_mul_of_nonneg_right (le_big _) (by linarith [strip_nonneg (α := β i) x.pos p])))) (big_pos _).le)]
    simp only [Complex.ofReal_mul, map_mul]; ring

variable [Nonempty I] (f : Forms N 𝒯 F A ρ v)
include f

theorem Forms.placed (b : Bounded R fun i => exp |α i|) (x : 𝒯.full.IsProduct F ρ α X) : Placed 𝒯 ρ α X :=
  have r : 𝒯.full.HasVerticalGraphs fun i => |α i| + 1 := hasVerticalGraphs_full (fun i _ m => z_of_over (f.primes i m)) (fun _ => by positivity) (bounded_exp b 1 1 (by simp))
  ⟨f.pos, f.short, f.primes, b, x.isTest f.pos f.short (r.slim_strip_of_le f.pos fun _ => by linarith [f.short]), x.lives_near f.pos⟩

theorem Forms.crosses (x : 𝒯.full.IsProduct F ρ α X) (x' : 𝒯.full.IsProduct F ρ β X') (le : ∀ i, β i ≤ α i) :
    Crosses 𝒯 {q | ∀ k, ¬q ∣ N k} (trace A) ((-1) ^ (half n - 1) * v) ρ α β X X' := by
  intro κ e q ω a b B y s w two sa sb o h
  have pr (k) := s.prime k _ (mem_singleton_self _)
  have long (k) : 4 * (ρ / 2) < log (q k) := by linarith [log_two_gt_d9, log_le_log two_pos (Nat.ofNat_le_cast.2 (pr k).two_le), f.short]
  have ex (k) : ∃ j : ℕ, ∀ d : ℤ, |α (e k) - β (e k) - d * log (q k)| ≤ ρ → d = j := by
    by_cases! c : ∀ d : ℤ, ρ < |α (e k) - β (e k) - d * log (q k)|
    · exact ⟨0, fun d l => ((c d).not_ge l).elim⟩
    obtain ⟨d, l⟩ := c
    have := long k; have := f.pos; have := le (e k)
    refine ⟨d.toNat, fun d' l' => ?_⟩
    rw [abs_le] at l l'
    have : (-1 : ℝ) < d ∧ (d : ℝ) < d' + 1 ∧ (d' : ℝ) < d + 1 := by refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    have : -1 < d ∧ d < d' + 1 ∧ d' < d + 1 := mod_cast this
    omega
  choose j only using ex
  have t := (f.comp e).placed sa.bounded (x.comp e)
  replace h := join_profiles t ((f.comp e).placed sb.bounded (x'.comp e)) sa sb s only h
  refine .by_cases (fun k => |α (e k) - β (e k) - j k * log (q k)| ≤ 2 * (ρ / 2)) ?_ ?_
  · let i : {k // |α (e k) - β (e k) - j k * log (q k)| ≤ 2 * (ρ / 2)} → κ := (·.1)
    have ea := sa.exp_mul (by linarith [f.short]) (half n / 2)
    have eb := sb.exp_mul (by linarith [f.short]) (half n / 2)
    obtain ⟨K, bK, lip⟩ := ea.lip.mul (eb.lip.shift fun k => j k * log (q k))
    refine (IsProduct.crossing (𝒯 := (𝒯.comp e).comp i) (q := (q ·.1)) (j := (j ·.1))
      (a := fun k σ => (exp (half n / 2 * σ) * a k σ * (exp (half n / 2 * (σ - j k * log (q k))) * b k (σ - j k * log (q k))) : ℝ))
      ((x.comp e).comp i) ((x'.comp e).comp i) f.vector f.volume (fun k _ => f.level k _) f.pos f.short (pr ·.1)
      (let ⟨_, b, l⟩ := s.le; (b.comp i).of_nonneg (by simp) fun k => l _ _ (mem_singleton_self _)) (s.good ·.1 _ (mem_singleton_self _)) (s.mem ·.1 _ (mem_singleton_self _))
      (fun k => k.2.trans (by linarith [f.short]))
      ⟨sa.bounded.comp i, fun ne => ea.around _ _ (left_ne_zero_of_mul (Complex.ofReal_ne_zero.1 ne)), _, bK.comp i, fun k σ σ' => by
        rw [← Complex.ofReal_sub, Complex.norm_real]; exact (lip k σ').2 σ⟩
      (fun _ _ ne => eb.around _ _ (right_ne_zero_of_mul (Complex.ofReal_ne_zero.1 ne))) (w.comp i) (two ·.1) ((s.good_own_of_bounded (.const 1) t.good).comp i)
      (.of_le_mul (.const 1) fun k p _ => by simp [own, abs_of_nonneg, strip_nonneg f.pos, fibreWeight_nonneg, i])
      (fun k p z l _ => by simp only [own, zs_singleton_eq_zp, one_mul]; exact min_eq_right (by nlinarith [two (i k)])) (NegligibleOn.comp o i)
      ((h.comp i).congr (fun k => by unfold deep; simp only [zs_singleton_eq_zp, i]) (fun _ _ _ => rfl) fun _ => rfl) (sb.bounded.comp i)).congr fun ⟨k, l⟩ => ?_
    have : ∫ σ, ((exp (half n / 2 * σ) * a k σ * (exp (half n / 2 * (σ - j k * log (q k))) * b k (σ - j k * log (q k))) : ℝ) : ℂ) * (exp (-(half n * σ)) : ℝ) =
        (exp (-(half n * (j k * log (q k)) / 2)) * overlap (a k) (b k) (j k * log (q k)) : ℝ) := by
      simp only [← Complex.ofReal_mul]
      rw [overlap, ← integral_const_mul, integral_complex_ofReal]
      congr 2 with σ
      rw [show -(half n * (j k * log (q k)) / 2) = half n / 2 * σ + half n / 2 * (σ - j k * log (q k)) + -(half n * σ) by ring, exp_add, exp_add]; ring
    dsimp only [i]
    rw [this, prod_power (pr k).pos, crossAt_eq (sa.around k) (sb.around k) (long k) l,
      show -(j k * log (q k)) / 2 = (half n - 1) * (j k * log (q k)) / 2 + -(half n * (j k * log (q k)) / 2) by ring, exp_add]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]; ring
  · let i : {k // ¬|α (e k) - β (e k) - j k * log (q k)| ≤ 2 * (ρ / 2)} → κ := (·.1)
    have zero (k : {k // ¬|α (e k) - β (e k) - j k * log (q k)| ≤ 2 * (ρ / 2)}) (σ r r' : ℝ) : r * a (i k) σ * (r' * b (i k) (σ - j (i k) * log (q (i k)))) = 0 := by
      refine by_contra fun ne => k.2 ?_
      have := abs_le.1 (sa.around _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul ne)))
      have := abs_le.1 (sb.around _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul ne)))
      rw [abs_le]; constructor <;> linarith
    refine (((h.comp i).unique (y' := fun _ => 0) (((h.sub h).comp i).congr (fun k => by simp only [zero]; simp) (by simp) (by simp))).negligible_of_error_of_over
      (NegligibleOn.comp o i)).deg.congr fun k => ?_
    rw [crossAt_eq_zero (p := q k) (sa.around k) (sb.around k) fun d => not_le.1 fun l => k.2 (Nat.cast_injective (R := ℤ) (only k d (by push_cast; linarith)) ▸ l)]
    simp [i]

end GaussianTensorProducts.Number
