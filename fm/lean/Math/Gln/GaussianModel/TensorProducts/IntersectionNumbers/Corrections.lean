import Gln.GaussianModel.TensorProducts.IntersectionNumbers.PointCapacity
import Gln.GaussianModel.TensorProducts.IntersectionNumbers.CycleProducts

noncomputable section
namespace GaussianTensorProducts.Number
open Grand Grand.Limit Real Theory Finset Filter Asymptotics

variable {I P ι K : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R L Q c : ι → ℝ} {𝒯 : Theory R P} {ρ : ℝ} {X X' : ι → Loc P} {ζ ζ' : ι → Cls P}
  {S : ι → Finset ℕ} {A : Set ℕ} {q : ℕ} {α : ι → K → ℝ}

def whole {α : K → ℝ} {L S Q ω} (s : Stumps P ρ α L S Q ω) (q : ℕ) (c : ℝ) (a : K) (p : P) : ℝ := s.own a p + s.rest a p - s.shift a q * trunkStump q c p

variable (s : Primes 𝒯 A S) (mem : ∀ i, q ∈ S i) (b : Bounded R Q) (one : ∀ i, 1 ≤ Q i) (z : ∀ i, 1 ≤ c i)
include s mem b one z

theorem exists_slight (pr : q.Prime) {a : K} (x : Placed 𝒯 ρ (α · a) X) : ∀ᶠ M in wide R, ∀ i, ∀ ω ≥ 1, ∀ t : Stumps P ρ (α i) (L i) (S i) (Q i) ω,
    Slight ρ (α i a) (S i) (M i) (M i / ω) fun p => t.rest a p - t.shift a q * trunkStump q (c i) p := by
  obtain ⟨D, bD, dom⟩ := (normed_curve (R := R) (P := P) (q := q) z).2
  obtain ⟨Z, bZ, size⟩ := ((Normed.const (R := R) (convex_z.add convex_z').isDivisor).add s.normed)
  filter_upwards [wide_ge (b.mul (((bZ.mul (.const 4)).add bD).add (((bounded_exp x.bounded 1 1 fun _ => le_rfl).add (.const 1)).mul (.const 2))))] with M big i ω w t
  obtain ⟨s₁, H, s₂, d⟩ := dom i
  have Q0 := zero_le_one.trans (one i)
  have D0 := mul_nonneg Q0 s₁.nonneg
  have Z0 := mul_nonneg Q0 (size i).1.nonneg
  have E0 := mul_nonneg Q0 (exp_nonneg (1 * |α i a| + 1))
  have sh := (t.shift_le a q).trans (div_le_self Q0 w)
  replace big := big i
  have small : SizeLE (fun p => t.rest a p - t.shift a q * trunkStump q (c i) p) (M i / ω) := ((t.rest_size a).sub (s₁.mul_left _)).mono <| by
    have := s₁.nonneg
    grw [norm_eq_abs, t.shift_le a q, div_mul_eq_mul_div, ← add_div]; gcongr; linarith
  refine ⟨⟨small.mono (div_le_self (by linarith) w), _, (SizeLE.add (M := 4 * Q i * Z i) (((size i).1.const_mul (by positivity)).of_le fun p => ?_)
    (s₂.const_mul Q0)).mono (by linarith), (t.rest_dom a).sub (d.mul sh)⟩, small, fun p => ?_, fun p ⟨σ, l, k⟩ => ?_⟩
  · have u := mul_nonneg Q0 (add_nonneg (z_nonneg p) (z'_nonneg p))
    have v := t.total_nonneg p
    refine abs_le_abs_of_nonneg (mul_nonneg (by positivity) (by linarith [t.total_le p])) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  · grw [abs_sub, abs_mul, t.rest_le, sh, (trunkStump_le (z i) p).1, le_of_abs_le (trunkStump_le (z i) p).2, primeFibre_le_setFibre (mem i), ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (setFibre_nonneg ..)
  · have := tau_nonneg p σ
    have le : |σ| ≤ 1 * |α i a| + 1 := by linarith [abs_sub_abs_le_abs_sub σ (α i a), x.short]
    grw [abs_sub, abs_mul, t.rest_le_tau ⟨by linarith [x.pos], k⟩, sh, (trunkStump_le (z i) p).1, le_of_abs_le (curve_le pr (z i) k), le, strip_eq x.pos x.short k l]
    nlinarith

theorem eventually_stumps (pr : q.Prime) {a a' : K} (x : Placed 𝒯 ρ (α · a) X) (x' : Placed 𝒯 ρ (α · a') X') (h : Bdd R ζ) (h' : Bdd R ζ') :
    ∀ᶠ ω in wide R, ∀ (t : ∀ i, Stumps P ρ (α i) (L i) (S i) (Q i) (ω i)) {o e o' e' : ι → Cls P},
      letI Cuts a X o e := Normed R (fun i => whole (t i) q (c i) a) ∧ Evals R 𝒯.good (fun i => zs (S i)) X (fun i => own (S i) (ω i) (strip ρ (α i a))) o ∧
        Evals R 𝒯.good (fun i => zs (S i)) X (fun i => whole (t i) q (c i) a) e
      Cuts a X o e → Cuts a' X' o' e' → (fun i => deg (star (ζ i + (e i - o i)) * (ζ' i + (e' i - o' i))) - deg (star (ζ i) * ζ' i)) =O[⊤] fun _ => (1 : ℝ) := by
  obtain ⟨M, bM, m, m'⟩ := (wide_bounded.and ((exists_slight (L := L) s mem b one z pr x).and (exists_slight (L := L) s mem b one z pr x'))).exists
  filter_upwards [eventually_slight x x' s bM h h', wide_bounded, wide_ge (.const 1)] with ω key w big t o e o' e' u u'
  have aux {a X o e} (x : Placed 𝒯 ρ (α · a) X) (m : ∀ i, Slight ρ (α i a) (S i) (M i) (M i / ω i) fun p => (t i).rest a p - (t i).shift a q * trunkStump q (c i) p)
      (g : Normed R fun i => whole (t i) q (c i) a) (ho : Evals R 𝒯.good (fun i => zs (S i)) X (fun i => own (S i) (ω i) (strip ρ (α i a))) o)
      (he : Evals R 𝒯.good (fun i => zs (S i)) X (fun i => whole (t i) q (c i) a) e) :
      Evals R 𝒯.good (fun i => zs (S i)) X (fun i p => (t i).rest a p - (t i).shift a q * trunkStump q (c i) p) fun i => e i - o i := by
    have fo := x.fits_own_strip x s w big
    have fr : Fits 𝒯 _ _ _ := ⟨(Normed.actual ⟨_, bM, (m · |>.norm)⟩ 𝒯).good, _, bM, fun i p _ => (m i).fits p⟩
    have eq (i) (p : P) : p ∈ near ρ (α i a) → whole (t i) q (c i) a p = own (S i) (ω i) (strip ρ (α i a)) p + ((t i).rest a p - (t i).shift a q * trunkStump q (c i) p) :=
      fun ⟨σ, l, k⟩ => by rw [whole, own, strip_eq x.pos x.short k l, (t i).associatedObject_eq ⟨by linarith [x.pos], k⟩]; ring
    have fw := fo.of_add fr (g.actual 𝒯).good eq
    exact x.supportedTest.congr_right ⟨fw.good.sub fo.good, _, bM, fun i p _ k => by rw [eq i p k, add_sub_cancel_left]; exact (m i).fits p k⟩ fr
      (x.supportedTest.evals_sub fw fo he ho) fun i p _ k => by rw [eq i p k, add_sub_cancel_left]
  have k (i) := m i _ (big i) (t i)
  have k' (i) := m' i _ (big i) (t i)
  exact key k k' (aux x k u.1 u.2.1 u.2.2) (aux x' k' u'.1 u'.2.1 u'.2.2) s.isOver s.isOver

end GaussianTensorProducts.Number
