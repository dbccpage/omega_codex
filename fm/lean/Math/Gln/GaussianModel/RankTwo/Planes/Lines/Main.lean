import Gln.GaussianModel.RankTwo.Planes.Lines.CorrelationTransfer
import Gln.GaussianModel.RankTwo.Planes.Lines.InequivalentLattices

noncomputable section
namespace RankTwoForms.Planes.Lines
open GaussianFoundations Maass Lattices Letters Sheets Finset Filter Topology
open Codes (Sums)
open scoped BigOperators MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {d : ℕ} {A : ℝ} {X : Script W d A} (ρ : Reader W X.T X.S X.J)

def Rigid (B : G) (r : Leg) (h ε : ℝ) : Prop := ∃ (C : ℝ) (cost : ℕ → L.Div → ℝ), ∀ᶠ ζ : ℕ in atTop, Sums W (cost ζ) (C * Real.log ζ) ∧
  ∀ V, Modulus W V → 0 ≤ cost ζ V ∧ ∀ Q u, Tied W V h X.lip d ⟨B, r, 1, ζ⟩ Q u →
    𝔼 k, 𝔼 t, distAt V (ρ.cell (X.word ⟨B, r, 1, ζ⟩ (k * u)) t) (ρ.cell (X.word Q k) t) ≤ ε + cost ζ V

structure Pair (c : ℝ) (g : G) where
  B : G
  r : Leg
  h : ℝ
  one_le : ((1 : Leg) : ℝ) ≤ r
  pos : 0 < h
  rigid : Rigid ρ B r h (c / 1000)
  rigid' : Rigid ρ (B * g) r h (c / 1000)
  E : Stage d → X.T → L.Sub Unit
  on (k t) : On ρ.Uᶜ (E k t) ∧ Bdl (E k t)
  own : ∀ᶠ ζ : ℕ in atTop, 7 * c ≤ 𝔼 k, meet (ρ.cell (X.word ⟨B, r, 1, ζ⟩ k)) (E k)
  other (u) : down u = level g → ∀ᶠ ζ : ℕ in atTop, 𝔼 k, meet (ρ.cell (X.word ⟨B * g, r, 1, ζ⟩ (k * u))) (E k) ≤ 2 * c

variable {ρ} in
theorem Excess.rigid {K δ h} {r : Leg} (Y : Excess X ρ K) (d : 0 < δ) (e : 2 * (K + 1) * h ≤ δ ^ 2) {B} (o : ((1 : Leg) : ℝ) ≤ r) (l : Regular Y.toRules h r B) :
    Rigid ρ B r h δ := by
  refine ⟨K * (3 * r) / δ, fun ζ V => Y.defect V ⟨B, r, 1, ζ⟩ / δ, ?_⟩
  filter_upwards [l, eventually_bound B o] with ζ l z
  refine ⟨fun S V m p => ?_, fun V m => ⟨div_nonneg (Y.defect_nonneg ..) d.le, fun _ _ => Y.dist_le d e l m⟩⟩
  simp only [← mul_div_assoc, ← sum_div]; grw [Y.uniform.sums z.size S V m p]; exact le_of_eq (by ring)

theorem eventually_mul_le (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ h in 𝓝 0, a * h ≤ b :=
  ((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const p

variable (W) in
theorem exists_pairs [Alphabets] (marks : Letters.HasMarks L) {S : Set G} (fin : S.Finite) (alien : ∀ g ∈ S, Alien g) :
    ∃ d, ∃ A ≥ 1, ∃ c > 0, ∃ X : Script W d A, ∀ ρ, ∀ g ∈ S, Nonempty (Pair (X := X) ρ c g) := by
  obtain ⟨A, a, c, p, H⟩ := exists_barycentre_correlation W marks fin alien
  let K := (A + 100 * (A + 1)) * sizeConst
  have δ : 0 < c / 1000 := by positivity
  obtain ⟨h, k, sq, stable, near⟩ := ((eventually_mul_le (2 * (K + 1)) (pow_pos δ 2)).and ((eventually_mul_le (A * (2 * K + 1)) (div_pos p three_pos)).and
    (eventually_mul_le (K / (c / 1000) + 4 * (A + 1)) δ))).exists_gt
  obtain ⟨R₁, small⟩ := (fin.eventually_all.2 fun g _ => eventually_ge_atTop (size g)).exists
  obtain ⟨R₀, regular⟩ := exists_regular W K R₁ k
  obtain ⟨M, many, n⟩ := ((((tendsto_natCast_atTop_atTop.const_mul_atTop k).atTop_mul_const k).eventually_ge_atTop (6 * Real.exp R₀)).and (eventually_ne_atTop 0)).exists
  have : NeZero M := ⟨n⟩
  obtain ⟨d, X, H⟩ := H R₀ M
  refine ⟨d, A, a, c, p, X, fun ρ g m => ?_⟩
  obtain ⟨Y : Excess X ρ K⟩ := nonempty_excess X ρ
  obtain ⟨r, z, o, top, regular⟩ := regular _ Y.uniform
  obtain ⟨B, b, l, l'⟩ := regular g (small g m)
  replace many : 6 * r ≤ h * M * h := le_trans (by unfold Leg.toReal; gcongr; exact (Real.le_norm_self _).trans ((norm_fst_le r.log).trans top)) many
  choose E on own other using fun k => H ρ r z o top B k b
  have low {B} (l) := (mul_le_mul_of_nonneg_left (Y.unstable_le (B := B) k o many l) (zero_le_one.trans a)).trans ((mul_assoc ..).ge.trans stable)
  have move {B} (l) := Y.transfer (B := B) k o many l δ sq fun k t => (on k t).2
  have o' := Leg.coe_one.trans_le o
  refine ⟨B, r, h, o', k, Y.rigid δ sq o' l, Y.rigid δ sq o' l', E, on, (move l 1).mono fun ζ m => ?_, fun u e => ?_⟩
  · have := le_expect univ_nonempty fun k _ => own k
    simp only [expect_add_distrib, ← mul_expect, mul_one] at this m
    linarith [neg_le_of_abs_le m, low l]
  have := expect_le_expect (s := univ) fun k _ => other k g m u e
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect] at this
  exact (move l' u).mono fun ζ m => by linarith [le_of_abs_le m, low l, (congrArg (A * ·) (expect_shift u _)).trans_le (low l')]

end RankTwoForms.Planes.Lines
