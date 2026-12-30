import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.DirectionalInstability
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix Filter Topology Cls Gaussian Chains MeasureTheory
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {S : Chains ι} [L : Fact S.Lawful] {t β C e : ℝ}

def Law.toMean {X Y : Type} {w : X → ℝ} (P : Law Y) (u : Y → X) (p : ∀ x, 1 ≤ w x) : Mean w where
  val := ⟨⟨fun φ => P.mean fun y => φ (u y), by simp [Law.mean, mul_add, Finset.sum_add_distrib]⟩, by simp [Law.mean, Finset.mul_sum, mul_left_comm]⟩
  one_le := p
  one := by simpa [Law.mean] using P.total
  nonneg _ l := P.zero_le_mean fun y => l (u y)

namespace Chains

def excess (F : Cls ι → ℝ) (G Q : Form ι) (t : ℝ) (Z : Cls ι) : ℝ := F Z - Q Z Z + t⁻¹ * (F Z - G Z Z)

def cost (F : Cls ι → ℝ) (G Q : Form ι) (t : ℝ) (s : ι → ℝ) : ℝ :=
  G (line true s + line false s) (line true s + line false s) + excess F G Q t (line true s) + excess F G Q t (line false s)

variable (S) in
def unmix (t : ℝ) (c : S.Chain) (s : ι → ℝ) : ℝ := -⨅ d : Set.Ici c, cost (S.chainSigmaSq d) (S.g d).formBilinear S.M.formBilinear t s

theorem cost_chainAuxTerm_nonneg (p : 0 < t) (c s) : 0 ≤ cost (S.chainSigmaSq c) (S.g c).formBilinear S.M.formBilinear t s :=
  have n f : 0 ≤ excess (S.chainSigmaSq c) (S.g c).formBilinear S.M.formBilinear t (line f s) := add_nonneg (sub_nonneg.2 (bounds_M.le c (nonneg_line f s)))
    (mul_nonneg (inv_pos.2 p).le (sub_nonneg.2 (bounds_g.le c (nonneg_line f s))))
  add_nonneg (add_nonneg (Law.formBilinear_self_nonneg ..) (n _)) (n _)

theorem le_unmix (p : 0 < t) {c d} (l : c ≤ d) (s) : -S.unmix t c s ≤ cost (S.chainSigmaSq d) (S.g d).formBilinear S.M.formBilinear t s :=
  (neg_neg _).trans_le (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => cost_chainAuxTerm_nonneg p _ s⟩ (⟨d, l⟩ : Set.Ici c))

theorem has_excess (μ : State S κ) (f s) :
    μ.Has (fun x => excess (S.chainSigmaSq x.1) (S.g x.1).formBilinear S.M.formBilinear t (line f (x.2 *ᵥ s))) (excess μ.meanInstability μ.G μ.Q t (line f s)) := by
  simp only [← push_line]
  have h := μ.has_instability_push (nonneg_line f s)
  exact (h.sub (μ.has_form bounds_M _ _)).add ((h.sub (μ.has_form bounds_g _ _)).mul _)

theorem cost_has_mixingFunctional (μ : State S κ) (s) : μ.Has (fun x => cost (S.chainSigmaSq x.1) (S.g x.1).formBilinear S.M.formBilinear t (x.2 *ᵥ s)) (cost μ.meanInstability μ.G μ.Q t s) :=
  (((μ.has_form bounds_g _ _).congr fun x => by simp only [push_add, push_line]).add (has_excess μ _ s)).add (has_excess μ _ s)

theorem gauge_unmix (p : 0 < t) : S.Gauge (S.unmix t) 2 where
  smul c r s := by
    rw [unmix, unmix, mul_neg, Real.mul_iInf_of_nonneg ((even_two_mul 2).pow_nonneg r)]
    congr! 3 with d
    simp only [cost, excess, line_smul, ← smul_add, map_smul, LinearMap.smul_apply, smul_eq_mul, (L.out.isHeat d).smul (nonneg_line _ s) (sq_nonneg r)]
    ring
  anti s c d l := neg_le.1 (le_ciInf fun e => le_unmix p (l.trans e.2) s)
  tame s := by
    obtain e | ⟨⟨c⟩⟩ := isEmpty_or_nonempty S.Chain
    · exact .of_norm_le fun x => e.elim x.1
    refine .of_le (cost_has_mixingFunctional (t := t) (Mean.dirac (c, 0) S.one_le_size) s).1 fun x => le_trans (abs_of_nonpos ?_).le (le_unmix p le_rfl _)
    exact neg_nonpos.2 (le_ciInf fun _ => cost_chainAuxTerm_nonneg p _ _)

theorem gap_le (p : 0 < t) (c f s) : S.gap c f s ^ 2 ≤ excess (S.chainSigmaSq c) (S.g c).formBilinear S.M.formBilinear t (line f s) + t * (1 + S.fourth f c s) := by
  have h := L.out.gap_sq c f s
  have k := two_mul_le_add_mul_sq (a := √(S.M.formBilinear (line f s) (line f s))) (b := S.σ₀ c (line f s)) p
  rw [Real.sq_sqrt (Law.formBilinear_self_nonneg ..)] at k
  simp only [Law.form_eq] at h
  rw [excess, L.out.chainSigmaSq_eq c (nonneg_line f s)]
  linarith [mul_le_mul_of_nonneg_left (S.form_le_fourth f c s) p.le, sq_nonneg (S.σ₀ c (line f s))]

theorem mix_bound (p : 0 < t) (b : 0 ≤ β) (c s) :
    S.unmix t c s ≤ β ^ 2 / 3 + 2 * t + t * (S.fourth true c s + S.fourth false c s) - 2 * β / 3 * S.mix c s := by
  refine neg_le.1 (le_ciInf fun d => ?_)
  have h := mul_le_mul_of_nonneg_left (L.out.mix_le s d.2) b
  have k := Real.sq_sqrt ((S.g d).formBilinear_self_nonneg (line true s + line false s))
  have n (x : ℝ) := sq_nonneg (x - β / 3)
  rw [Law.form_eq] at h
  have g f : _ ≤ _ + t * (1 + S.fourth f c s) := gap_le p d.1 f s
  unfold cost
  linarith [g true, g false, n (S.gap d true s), n (S.gap d false s),
    n √((S.g d).formBilinear (line true s + line false s) (line true s + line false s))]

theorem GaussianMixingBounds.good [DecidableEq ι] {c r} (h : S.GaussianMixingBounds c r β C e) (e1 : e ≤ 1) (p : 0 < t) (b : 0 ≤ β) (l : t * (1 + max C 1) ≤ β ^ 2 / 12) :
    ∃ μ : State S ι, μ.Good (S.unmix t) (β ^ 2 / 6) (max C 1) e ∅ := by
  let μ : State S ι := Mean.dirac (c, r • 1) S.one_le_size
  have a φ s : μ.along φ s = φ c (r • s) := congrArg (φ c) (by simp [smul_mulVec])
  have i {φ q} (g : S.Gauge φ q) (k : Continuous (φ c)) : Integrable (fun s => φ c (r • s)) (gauss ι) := by
    simpa only [g.smul c r] using (Gaussian.integrable (.of_smul _ k (g.smul c) (by have := g.le; omega)) k.aestronglyMeasurable).const_mul _
  have j f := i (S.gauge_fourth f) (by fun_prop)
  refine ⟨μ, fun f => ?_, by simp, ?_, fun f => ⟨_, j f, fun s => (a _ s).le, (h.moment f).trans (le_max_left ..)⟩,
    ⟨_, i S.gauge_both (by unfold both Law.mean deg; fun_prop), fun s => (a _ s).le, h.opposite⟩,
    _, i S.gauge_normSq (by unfold normSq; fun_prop), fun s => (a _ s).le, le_trans ?_ h.small⟩
  · have n f : Nonneg (r ^ 2 • Pi.single f 1 : Cls ι) := (nonneg_single f .one).smul (sq_nonneg r)
    have k := L.out.bogomolov c (n f) (n !f)
    rw [← smul_add, show (Pi.single f 1 + Pi.single (!f) 1 : Cls ι) = 1 by funext g; cases f <;> cases g <;> simp] at k
    have k := Eq.trans_le (a := 0) (by cases f <;> simp [Law.form, Law.bracket, Law.mean, deg, h.traceless]) k
    have o := L.out.σ_nonneg c ((nonneg_one (ι := ι)).smul (sq_nonneg r))
    show S.σ c (push (r • 1) _) ^ 2 ≤ e
    rw [smul_push, one_push]
    linarith [h.sigmaSqLe, pow_le_of_le_one o (h.sigmaSqLe.trans e1) two_ne_zero]
  · have m : Integrable (fun s => 2 * β / 3 * S.mix c (r • s)) (gauss ι) := by
      obtain rfl | b := b.eq_or_lt
      · simp
      · exact (Integrable.of_integral_ne_zero (b.trans_le h.mixes).ne').const_mul _
    have k := ((j true).fun_add (j false)).const_mul t
    have k' := (integrable_const (β ^ 2 / 3 + 2 * t)).fun_add k
    refine ⟨_, k'.sub m, fun s => (a _ s).trans_le (mix_bound p b c _), ?_⟩
    rw [integral_sub' k' m, integral_add (integrable_const _) k, integral_const_mul, integral_const_mul, integral_add (j true) (j false)]
    have x f : t * ∫ s, S.fourth f c (r • s) ∂gauss ι ≤ t * max C 1 := mul_le_mul_of_nonneg_left ((h.moment f).trans (le_max_left ..)) p.le
    simp only [integral_const, probReal_univ, one_smul]
    linarith [x true, x false, mul_le_mul_of_nonneg_left h.mixes b]
  · have k := (Mean.Has.sum .univ fun i : ι => wick₂ (Pi.single i r) (Pi.single i r)).congr (ψ := fun s => S.normSq c (r • s)) fun s => by
      simp only [single_dotProduct]; rfl
    rw [← (Gaussian.has k.1 (Continuous.aestronglyMeasurable (by unfold normSq; fun_prop))).2, k.2]
    simp [sq]

end Chains

namespace State
variable {μ : State S κ}

def coupling (μ : State S κ) : ℝ := 2 * (μ.G.total true false - μ.Q.total true false)

namespace Good
variable (h : μ.Good (S.unmix t) β C (e ^ 2) .univ)
include h

theorem one_le {g} (b : S.Bounds g) (f f') : |μ.form g (Pi.single f 1) (Pi.single f' 1)| ≤ e ^ 2 := by
  have k f := (μ.form_le b (nonneg_single f .one)).trans (h.cold f)
  linarith [k f, k f', (μ.isMoment b).abs_le (Pi.single f 1) (Pi.single f' 1)]

theorem same (f) : |μ.G.total f f - μ.Q.total f f| ≤ 2 * e ^ 2 := by
  have n : Nonneg (Pi.single f 1 : Cls κ) := nonneg_single f .one
  have x := μ.bogomolov n n
  rw [(μ.isMoment bounds_M).bracket_one, (μ.isMoment bounds_g).bracket_one, ← two_smul ℝ (Pi.single f 1), μ.isHeat.smul n zero_le_two] at x
  exact abs_le.2 ⟨by linarith [h.full f trivial, sq_nonneg e], by linarith [h.cold f, (μ.isMoment bounds_M).nonneg (Pi.single f 1), sq_nonneg e]⟩

variable (c : 1 ≤ C) (e0 : 0 < e) (e1 : e ≤ 1 / 8)
include c e0 e1

theorem meanInstability_sub_le {α : Type} [Fintype α] [DecidableEq α] (f) (s : α → ℝ) :
    (μ.avg α).meanInstability (line f s) - (μ.avg α).Q (line f s) (line f s) ≤ 83 * C * e * (s ⬝ᵥ s) ^ 2 ∧
    (μ.avg α).meanInstability (line f s) - (μ.avg α).G (line f s) (line f s) ≤ 83 * C * e * (s ⬝ᵥ s) ^ 2 := by
  rw [μ.instability_avg_line, μ.form_line bounds_M, μ.form_line bounds_g, ← sub_mul, ← sub_mul]
  have p := pow_le_of_le_one e0.le (by linarith) two_ne_zero
  have a := (abs_le.1 (h.one_le bounds_M f f)).2
  have : e * (μ.Q (Pi.single f 1) (Pi.single f 1) + 2 * μ.Q.total f f) ≤ e * (3 * C) :=
    mul_le_mul_of_nonneg_left (by linarith [h.total_le c f]) e0.le
  constructor <;> refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _) <;>
    linarith [μ.direction e0 e1 h.cold f, le_mul_of_one_le_left e0.le c, h.full f trivial, (μ.isMoment bounds_g).nonneg (Pi.single f 1)]

theorem coupling_le : |μ.coupling| ≤ 8 * C := by
  have p := pow_le_of_le_one e0.le (by linarith) two_ne_zero
  rw [coupling, mul_sub]
  refine (abs_sub ..).trans ((add_le_add ((μ.isMoment bounds_g).energy_le _ _) ((μ.isMoment bounds_M).energy_le _ _)).trans ?_)
  have k f := (abs_le.1 (h.same f)).2
  linarith [k true, k false, h.total_le c true, h.total_le c false]

theorem le_coupling (p : 0 < t) : β ≤ 2 * μ.coupling + (5 + 332 * C + 166 * C * t⁻¹) * e := by
  let ν := μ.avg Unit
  have a := h.mixes.avg (gauge_unmix p) (1 : Unit → ℝ)
  have b := h.both.avg S.gauge_both (1 : Unit → ℝ)
  have a' : 0 ≤ _ + ν.along (S.unmix t) 1 := ((cost_has_mixingFunctional ν 1).add (ν.has ((gauge_unmix p).tame 1))).nonneg fun x =>
    neg_le_iff_add_nonneg.1 (le_unmix p le_rfl _)
  have b' : ν.along S.both 1 = ν.Q (line true 1 + line false 1) (line true 1 + line false 1) :=
    ((ν.has_form bounds_M _ _).congr fun x => by simp only [push_add, push_line, Chains.both, sq]; rfl).2
  have k f := h.meanInstability_sub_le c e0 e1 f (1 : Unit → ℝ)
  have l f := mul_le_mul_of_nonneg_left (k f).2 (inv_pos.2 p).le
  have m f := ν.form_le bounds_g (nonneg_line f 1)
  have x := μ.form_line bounds_M true false (1 : Unit → ℝ)
  have y := μ.form_line bounds_g true false (1 : Unit → ℝ)
  simp only [show (1 : Unit → ℝ) ⬝ᵥ 1 = 1 by simp] at a b k l x y
  simp only [cost, excess, map_add, LinearMap.add_apply, (ν.isMoment bounds_M).comm (line false 1) (line true 1),
    (ν.isMoment bounds_g).comm (line false 1) (line true 1)] at a' b'
  unfold coupling
  simp only [ν] at a' b' m
  linarith [(k true).1, (k false).1, l true, l false, m true, m false, pow_le_of_le_one e0.le (by linarith) two_ne_zero,
    (abs_le.1 (h.one_le bounds_M true false)).1, (abs_le.1 (h.one_le bounds_g true false)).2]

end Good
end State

end SteinbergRankThree.Isogeny
