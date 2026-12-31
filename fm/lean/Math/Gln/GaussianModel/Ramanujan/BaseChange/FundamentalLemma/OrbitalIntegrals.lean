import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.LatticeMobiusInversion
import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.UnitMatching

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Lemma
open NumberField MeasureTheory GaussianFoundations.Ideles Matrix Filter Topology Metric Quadratic RamanujanBound.Lat
attribute [-simp] Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_lt_iff Valued.toNormedField.norm_le_one_iff
variable {n d f : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {v : Place E} {w : Place L} {ψ : AddChar (Loc v) ℂ} {c : Loc v}
  {t : Fin n → (Loc v)ˣ} {X : Mat n (Loc v)} {g g' : GL (Fin n) (Loc w)} {h : Hecke n}

abbrev CompletionIntegers₄ (w : Place L) := w.adicCompletionIntegers L

abbrev LocalLattices₂ (n : ℕ) (w : Place L) := Lat (CompletionIntegers₄ w) (Loc w) n

abbrev base (n : ℕ) (w : Place L) : LocalLattices₂ n w := std ..

theorem mem_range_iff {x : Loc w} : x ∈ (algebraMap (CompletionIntegers₄ w) (Loc w)).range ↔ ‖x‖ ≤ 1 :=
  ⟨fun ⟨y, e⟩ => e ▸ mem_integers.1 y.2, fun l => ⟨⟨x, mem_integers.2 l⟩, rfl⟩⟩

theorem smul_base_le : g • base n w ≤ base n w ↔ Whole g.1 := by simp only [smul_std_le, mem_range_iff, Whole]

@[simp] theorem val_zpow (x : (Loc w)ˣ) (a : ℤ) : val (x ^ a) = a * val x := by
  rw [val_eq_iff, Units.val_zpow_eq_zpow_val, norm_zpow, norm_val, ← _root_.zpow_mul]; ring_nf

theorem val_unit_mul (u : (CompletionIntegers₄ w)ˣ) (a : ℤ) : val (u.map (algebraMap _ (Loc w)).toMonoidHom * unifUnit (CompletionIntegers₄ w) (Loc w) ^ a) = a := by
  have pos (u : (CompletionIntegers₄ w)ˣ) : 0 ≤ val (u.map (algebraMap _ (Loc w)).toMonoidHom) := norm_le_one_iff.1 (mem_integers.1 u.1.2)
  have e (u : (CompletionIntegers₄ w)ˣ) (x : (Loc w)ˣ) (a : ℤ) : val (u.map (algebraMap _ (Loc w)).toMonoidHom * x ^ a) = a * val x := by
    rw [val_mul, (pos u).antisymm' (by simpa only [map_inv, val_inv, neg_nonneg] using pos u⁻¹), zero_add, val_zpow]
  obtain ⟨x, one⟩ := exists_val w 1
  obtain ⟨_, _, rfl⟩ := exists_unit_mul (CompletionIntegers₄ w) x
  rw [e] at one ⊢
  rw [Int.eq_one_of_mul_eq_one_left ((norm_le_one_iff (x := unifUnit (CompletionIntegers₄ w) _)).1 (mem_range_iff.1 ⟨unif _, rfl⟩)) one, mul_one]

@[simp high] theorem val_unif (a : ℤ) : val (unifUnit (CompletionIntegers₄ w) (Loc w) ^ a) = a := by simpa [-val_zpow] using val_unit_mul (w := w) 1 a

theorem val_det : val g.det = -(g • base n w).level := (exists_det (CompletionIntegers₄ w) g).elim fun _ e => e ▸ val_unit_mul ..

theorem scalar_smul (x : (Loc w)ˣ) : GeneralLinearGroup.scalar (Fin n) x • base n w = (base n w).scale (val x) := by
  obtain ⟨u, a, rfl⟩ := exists_unit_mul (CompletionIntegers₄ w) x
  rw [val_unit_mul, mul_comm, map_mul, mul_smul]
  exact congrArg (scale a) (smul_std_eq.2 ⟨.scalar _ u, GeneralLinearGroup.map_scalar ..⟩)

variable (n w) in
abbrev factor : Hecke n := euler n ((√(residues (CompletionIntegers₄ w) : ℝ) : ℝ) ^ (n - 1))

variable (n w c f) in
structure Side where
  hom : Mat n (Loc w) →* Mat n (Quad c)
  norm : (Loc w)ˣ → (Loc v)ˣ
  val_norm (x) : val (norm x) = f * val x
  det (g : GL (Fin n) (Loc w)) : (hom g.1).det.norm = norm g.det
  scalar : ∀ x X, move (hom (GeneralLinearGroup.scalar _ x).1) X = (norm x).1 • X
  integral : ∀ {g}, Whole g → ∀ i j, ‖hom g i j‖ ≤ 1
  le : ‖c‖ ≤ 1

namespace Side
variable (S : Side n f w c)

def IsIntegralOnLattice (X : Mat n (Loc v)) (A : LocalLattices₂ n w) : Prop := Whole (move (S.hom A.rep.1) X)

theorem whole_of_le (l : g • base n w ≤ g' • base n w) (k : Whole (move (S.hom g'.1) X)) : Whole (move (S.hom g.1) X) := by
  rw [← smul_le_smul (g := g'⁻¹), inv_smul_smul, smul_smul, smul_base_le] at l
  simpa only [← move_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel_left] using k.move S.le (S.integral l)

theorem antitone_on : Antitone (S.IsIntegralOnLattice X) := fun _ _ l => S.whole_of_le (by simpa)

theorem on_smul : S.IsIntegralOnLattice X (g • base n w) ↔ Whole (move (S.hom g.1) X) := ⟨S.whole_of_le (by simp), S.whole_of_le (by simp)⟩

theorem norm_det : ‖(S.hom g.1).det.norm‖ = (pnorm v : ℝ) ^ (f * (g • base n w).level) := by rw [S.det, norm_val, S.val_norm, val_det]; simp

def sum (h : Hecke n) (X : Mat n (Loc v)) : ℂ := rise h (fun A : LocalLattices₂ n w => whole (move (S.hom A.rep.1) X)) (base n w)

theorem sum_one : S.sum 1 = whole := funext fun X => by
  simp only [sum, map_one, Module.End.one_apply, whole]
  congr! 1; simpa using! S.on_smul (X := X) (g := 1)

variable (ψ t) in
def mean : Hecke n →ₗ[ℂ] ℂ :=
  .proj (base n w) ∘ₗ .applyₗ (fun A : LocalLattices₂ n w => orb ψ c (fun X => whole (move (S.hom A.rep.1) X)) t) ∘ₗ rise.toLinearMap

theorem mean_eq (s : SelfDual ψ) : S.mean ψ t h = orb ψ c (S.sum h) t := by
  obtain ⟨T, k, e⟩ := rise_finite h (base n w)
  unfold sum; simp only [e]
  exact (e _).trans (orb_sum s (fun A : LocalLattices₂ n w => step_move step_whole (Units.map S.hom A.rep)) T k).symm

theorem step_sum : Step (S.sum h) := by
  obtain ⟨T, k, e⟩ := rise_finite h (base n w)
  unfold sum; simp only [e]
  rw [← Finset.sum_fn]
  exact (steps _).sum_mem fun A _ => (steps _).smul_mem (k A) (step_move step_whole (Units.map S.hom A.rep))

theorem sharp (u : Unramified ψ c) (e : HasDegree d h) : Sharp ψ c (f * d) (S.sum h) := by
  obtain ⟨k, e⟩ := rise_above e (base n w)
  unfold sum; simp only [e]
  refine .sum u (fun A m => ?_) k
  rw [mem_above] at m
  refine sharp_move u (Units.map S.hom A.rep⁻¹) (S.integral (smul_base_le.1 ((smul_le_smul (g := A.rep)).1 (by simpa using m.1)))) ?_
  rw [Units.coe_map, S.det, norm_val, S.val_norm, map_inv, val_inv, val_det, rep_smul, m.2]; simp

theorem sum_factor (e : HasDegree d h) (z : ∀ A ∈ above d (base n w), ∃ D, ¬D ≤ A ∧ ∀ B, A ≤ B → S.IsIntegralOnLattice X B → S.IsIntegralOnLattice X (B ⊔ D)) : S.sum (h * factor n w) X = 0 := by
  rw [sum, map_mul]
  exact rise_eq_zero e fun A m => (z A m).elim fun _ k => rise_euler (S.antitone_on (X := X)) k.1 k.2

abbrev test (h : Hecke n) (m : ℤ) (X : Mat n (Loc v)) : ℂ := atOne (CompletionIntegers₄ w) h m fun g : GL (Fin n) (Loc w) => basic c (move (S.hom g.1) X)

theorem orb_test (s : SelfDual ψ) (m) :
    orb ψ c (S.test h m) t = atOne (CompletionIntegers₄ w) h m fun g : GL (Fin n) (Loc w) => orb ψ c (fun X => basic c (move (S.hom g.1) X)) t := by
  obtain ⟨T, k, e, -⟩ := exists_sum h m (CompletionIntegers₄ w) (Loc w)
  unfold test; simp only [e]
  exact orb_sum s (fun g => step_move step_basic (Units.map S.hom g)) T k

theorem orb_atOne (s : SelfDual ψ) (e : HasDegree d h) {m : ℤ} {x : (Loc w)ˣ} (k : val x = -m + d) :
    orb ψ c (S.test h m) t = (if ∑ i, val (S.norm x * t i) = f * ((n - 1) * d : ℕ) then 1 else 0) * S.mean ψ (S.norm x • t) (turn h) := by
  have rep (g : GL (Fin n) (Loc w)) (X) : basic c (move (S.hom (g • base n w).rep.1) X) = basic c (move (S.hom g.1) X) := by
    simp only [basic_eq, disc_move, norm_mul, norm_det, rep_smul, whole]
    congr! 2; exact S.on_smul
  have (X : Mat n (Loc v)) : atOne (CompletionIntegers₄ w) h m (fun g : GL (Fin n) (Loc w) => basic c (move (S.hom g.1) X)) =
      rise (turn h) (fun A : LocalLattices₂ n w => basic c (move (S.hom A.rep.1) ((S.norm x).1 • X))) (base n w) := by
    rw [atOne_apply, act_eq_rise e, scale_scale, ← k, ← scalar_smul, rise_smul]
    refine congrArg (rise _ · _) (funext fun A => ?_)
    rw [← S.scalar, ← move_mul, ← map_mul, ← Units.val_mul, ← rep (_ * _), mul_smul, rep_smul]
  rw [S.mean_eq s, ← orb_congr (Φ := fun X => rise (turn h) (fun A : LocalLattices₂ n w => basic c (move (S.hom A.rep.1) X)) (base n w))]
  · simp only [orb, this, ← move_smul, show unitDiagonal (S.norm x • t) = (S.norm x).1 • unitDiagonal t from diagonal_smul (S.norm x).1 fun i => (t i).1]
  obtain ⟨z, e⟩ := rise_above (degree_turn e) (base n w)
  intro X l
  simp only [sum, e, Finset.mul_sum, basic_eq, mul_left_comm (z _)]
  refine Finset.sum_congr rfl fun A a => congrArg (· * _) (if_congr ?_ rfl rfl)
  rw [disc_move, norm_mul, norm_det, l, norm_val, ← zpow_add₀ (pnorm_pos v).ne', zpow_eq_one_iff_right₀ (pnorm_pos v).le (one_lt_pnorm' v).ne',
    rep_smul, (mem_above.1 a).2, level_std, zero_add, val_prod, add_neg_eq_zero, eq_comm]; rfl

end RamanujanBound.Change.Lemma.Side
