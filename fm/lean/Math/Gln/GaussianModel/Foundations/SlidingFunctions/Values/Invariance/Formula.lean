import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Reduction
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.GridRounding
import Gln.GaussianModel.Foundations.Motives.Ramps.Limit

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Alike
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Marks (Term Kind midTerm shares)
variable {I α : Type*} {Q : I → Prop} {E : Term I}

def All (Q : I → Prop) : Term I → Prop
  | .leaf i => Q i
  | .sup s t | .inf s t => All Q s ∧ All Q t

theorem All.eval_eq [Lattice α] {x y : I → α} (h : All Q E) (k : ∀ i, Q i → x i = y i) : E.eval x = E.eval y := by
  induction E with
  | leaf i => exact k i h
  | sup s t a b | inf s t a b => simp only [Term.eval, a h.1, b h.2]

theorem All.sum_le {f : I → ℝ} {c : ℝ} (h : All (f · ≤ c) E) : E.sum f ≤ E.size * c := by
  induction E with
  | leaf i => simpa [All] using h
  | sup s t a b | inf s t a b => simp only [Term.sum, Term.size]; linarith [a h.1, b h.2]

theorem All.imp {Q' : I → Prop} (h : All Q E) (k : ∀ i, Q i → Q' i) : All Q' E := by
  induction E with
  | leaf i => exact k i h
  | sup s t a b | inf s t a b => exact ⟨a h.1, b h.2⟩

theorem nearly_all {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Q : I → Ω → Prop} {e : ℝ} (h : ∀ i, Nearly μ e (Q i))
    (E : Term I) : Nearly μ (E.size * e) fun x => All (Q · x) E := by
  induction E with
  | leaf i => exact (h i).le (by simp)
  | sup s t a b | inf s t a b => exact (a.and b).le (add_mul ..).ge

@[simp] def inputs (a b c d : ℕ → α) : Kind × ℕ → α
  | (.lower, k) => a k
  | (.upper, k) => b k
  | (.test, k) => c k
  | (.twist, k) => d k

def part (N τ : ℝ) : ℝ := min 1 (max 0 ((τ + N) / (2 * N)))

theorem part_mem (N τ : ℝ) {h : ℝ} (p : 0 ≤ h) : part N τ * h ∈ Icc 0 h :=
  ⟨by unfold part; positivity, mul_le_of_le_one_left p (min_le_left ..)⟩

def IsGrid (N : ℝ) (τ : ℕ → ℝ) : Prop := ∀ k : ℕ, τ k ∈ Icc (-2 * N - (N ^ 3)⁻¹ + k * (N ^ 3)⁻¹) (-2 * N + k * (N ^ 3)⁻¹)

def pairs (N : ℕ) : Finset (ℕ × ℕ) := .range (N ^ 5) ×ˢ .range (N ^ 5)

theorem card_pairs (N : ℕ) : ((pairs N).card : ℝ) = N ^ 10 := by simp [pairs, ← pow_add]

def total (N : ℕ) (a : ℕ × ℕ → ℝ) : ℝ := ((N : ℝ) ^ 3)⁻¹ ^ 2 * ∑ i ∈ pairs N, a i

def combine (N : ℕ) (a : ℕ × ℕ → ℝ) : ℝ := (total N a - 2 * N * (8 * N - 3 * ((N : ℝ) ^ 3)⁻¹)) / 2

structure Sizes (M : ℝ) (N : ℕ) : Prop where
  one_le : 1 ≤ M
  le : 288 * M ^ 4 ≤ N

namespace Sizes
variable {M : ℝ} {N : ℕ} (s : Sizes M N)
include s

theorem pos : 0 < M := one_pos.trans_le s.one_le
theorem mul_le : 288 * M ≤ N := by linarith [s.le, le_self_pow₀ s.one_le four_ne_zero]
theorem big : (288 : ℝ) ≤ N := by linarith [s.mul_le, s.one_le]
theorem le' : M ≤ N := by linarith [s.mul_le, s.one_le]
theorem pos' : (0 : ℝ) < N := s.pos.trans_le s.le'
theorem gap (m n : ℕ) (l : m < n := by norm_num) : 288 * (N : ℝ) ^ m ≤ N ^ n := by
  grw [s.big, ← pow_succ']; exact pow_le_pow_right₀ (s.one_le.trans s.le') l

theorem total_sub {a b : ℕ × ℕ → ℝ} (h : ∀ i ∈ pairs N, |a i - b i| ≤ ((N : ℝ) ^ 11)⁻¹) : |total N a - total N b| ≤ M⁻¹ := by
  have := s.pos; have := s.pos'
  grw [total, total, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_sq, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ _ h, nsmul_eq_mul,
    card_pairs, s.le']
  field_simp; linarith [s.gap 0 6]

theorem all {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Q : ℕ × ℕ → Ω → Prop}
    (h : ∀ i ∈ pairs N, Nearly μ ((N : ℝ) ^ 11)⁻¹ (Q i)) : Nearly μ M⁻¹ fun x => ∀ i ∈ pairs N, Q i x :=
  (Nearly.all _ h).le (by have := s.pos; have := s.pos'; grw [card_pairs, s.le']; field_simp; rfl)

theorem size_le {i} (m : i ∈ pairs N) : (midTerm i).size ≤ N ^ 11 :=
  (Marks.size_midTerm (Finset.mem_range.1 (Finset.mem_product.1 m).1)).trans (by push_cast; linarith [s.gap 10 11, s.gap 0 10])

variable {L : Lin} [World L] {τ : ℕ → ℝ} {x y z : L.SubspaceFlag} (g : IsGrid N τ) (sy : y.LawSupportedIn (Icc (-M) M)) (my : y.mean = 0)
  (sz : z.LawSupportedIn (Icc (-M) M)) (mz : z.mean = 0)
include g sy my sz mz

theorem read_pair : |pair y z + 4 * N ^ 2 - total N fun i => rk (y (τ i.1) ⊓ z (τ i.2))| ≤ M⁻¹ := by
  have := s.pos; have := s.pos'
  have l : Icc (-M) M ⊆ Icc (-2 * N) (-2 * N + (N ^ 5 : ℕ) * ((N : ℝ) ^ 3)⁻¹) :=
    Icc_subset_Icc (by linarith [s.le']) (by push_cast; field_simp; nlinarith [s.le', s.big])
  have k := (Marks.rounds_of_mem g y).pair (by simp) (Marks.rounds_of_mem g z) (by positivity) (by positivity) (by positivity) (sy.mono l) (sz.mono l) my mz
  have : 4 * ((N : ℝ) ^ 3)⁻¹ ^ 2 + 8 * N * ((N : ℝ) ^ 3)⁻¹ ≤ M⁻¹ := by grw [s.le']; field_simp; linarith [s.gap 0 5, s.gap 4 5]
  rw [abs_le, total, pairs]; constructor <;> linarith [k.1, k.2, inv_pos.2 s.pos]

variable [Sheaves L] [Places L]

theorem read_mid (sx : x.LawSupportedIn (Icc (-M) M)) (mx : x.mean = 0) (v : L.Place) {a b : ℝ} (p : 0 < a) (e : b = 2 * N * a) :
    |midRampPairing v a y z x - combine N fun i => rk ((midTerm i).eval (inputs (fun k => redAt v b (y (τ k))) (fun k => redAt v b (z (τ k)))
      (fun k => redAt v b (x (τ k))) fun k => twistAt v b (part N (τ k) * b)))| ≤ 2 * M⁻¹ := by
  have := s.pos; have := s.pos'; have q : 0 < b := by rw [e]; positivity
  have one := (RampLaws.abs_sub_midRampPairing (v := v) (N := b) p s.pos sy sz sx (by rw [e]; field_simp; linarith [s.mul_le])).trans (c := M⁻¹)
    (by rw [e]; field_simp; linarith [s.le])
  rw [mid, pair_smul_left _ _ (by norm_num), RampLaws.rampFlag, RampLaws.rampFlag, add_comm (RampLaws.base ..), add_comm (RampLaws.base ..)] at one
  have hat {y : L.SubspaceFlag} (k : y.LawSupportedIn (Icc (-M) M)) := (k.map (redMap v b)).mono (Icc_subset_Icc (neg_le_neg s.le') s.le')
  have two := (Marks.pair_mid_le (n := N ^ 5) (δ := ((N : ℝ) ^ 3)⁻¹) (N := N) (x := inputs (fun k => redAt v b (y (τ k))) (fun k => redAt v b (z (τ k)))
      (fun k => redAt v b (x (τ k))) fun k => twistAt v b (part N (τ k) * b))
    (f := fun | .lower => RampLaws.hat v b y | .upper => RampLaws.hat v b z | .test => RampLaws.hat v b x | .twist => RampLaws.base v b a)
    (by simp) (by positivity) (by field_simp; linarith [s.gap 0 4]) (by push_cast; field_simp; linarith [s.big])
    (by rintro (_ | _ | _ | _); exacts [hat sy, hat sz, hat sx, by convert RampLaws.lawSupportedIn_base q p using 3 <;> rw [e] <;> field_simp])
    (by rintro (_ | _ | _ | _) <;> simp [(isSpec_redMap _ _).mean, mx, my, mz, RampLaws.mean_base q p]) (by
      rintro (_ | _ | _ | _)
      iterate 3 exact Marks.rounds_of_mem g _
      convert Marks.rounds_of_mem g (RampLaws.base v b a) using 2 with k
      rw [RampLaws.base_apply q p, ← twistAt_clamp q, inputs, part, min_mul_of_nonneg _ _ q.le, max_mul_of_nonneg _ _ q.le, one_mul, zero_mul]
      congr 3; rw [e]; field_simp)).trans (c := M⁻¹) (by grw [s.le']; field_simp; linarith [s.big])
  rw [combine, total, pairs]; rw [abs_le] at one two ⊢; constructor <;> linarith [inv_pos.2 s.pos]

end Sizes

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {h P : ℝ} {z : Z}

theorem same {x : I → L.Sub Unit} {U : ∀ ω, I → A.Red h z ω} (a : A.Allows h (Z.pos z) P) (m : All (fun i => A.Matches h z P (x i) (U · i)) E)
    (n : E.size ≤ A.R) : Nearly (window D 1 P) (6 * E.size ^ 2 * A.ε) fun ω => |shares (A.K h z) x E - rk (E.eval (U ω))| ≤ 12 * E.size ^ 2 * A.ε := by
  have this (i) : ∃ X V, A.Matches h z P X V ∧ (A.Matches h z P (x i) (U · i) → x i = X ∧ ∀ ω, U ω i = V ω) := by
    by_cases k : A.Matches h z P (x i) (U · i)
    exacts [⟨_, _, k, by simp⟩, ⟨_, _, a.average z 0, (absurd · k)⟩]
  choose X V k e using this
  refine (Stage.Matches.same a k E n).imp fun ω l => ?_
  rwa [shares, m.eval_eq (y := (X · ⊔ A.K h z)) fun i q => by rw [(e i q).1], m.eval_eq fun i q => (e i q).2 ω]

end GaussianFoundations.SlidingFunctions.Cells.Alike
