import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Rigidity

noncomputable section

namespace SteinbergForms.Canonical.Model

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filling Finset
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {u v w : RationalModelWeight} {S : Set Site}

theorem wt_apply (w : RationalModelWeight) : wt n w = .std n (w ·) := rfl

theorem wt_single (k δ) : wt n (Pi.single k δ) = .single (.coord k 0) δ := by fin_cases k <;> simp [wt_apply, Filling.Divisor.std_apply]

namespace Rationals
variable (R : Rationals Y)

def Generates (S : Set Site) (v w : RationalModelWeight) : Prop := ∃ (J : Type) (_ : Fintype J) (f : J → Y.Pt → Bop K),
  (∀ j, f j ∈ R.ring ∧ Y.Integral (wt n w - wt n v) (f j) ∧ Off S (f j)) ∧ lat (Y.frame (wt n w)) ≤ univ.sup fun j => (Y.act (wt n v) _ (f j)).act (ball 0)

variable {R} in
theorem Generates.trans (l : Y.sites ⊆ S) : R.Generates S u v → R.Generates S v w → R.Generates S u w := by
  rintro ⟨I, _, f, a, x⟩ ⟨J, _, g, b, y⟩
  refine ⟨J × I, inferInstance, fun p => g p.1 * f p.2, fun p => ⟨mul_mem (b _).1 (a _).1, (b _).2.1.mul (a _).2.1, (b _).2.2.mul (a _).2.2⟩, y.trans (Finset.sup_le fun j _ => ?_)⟩
  grw [← act_lat ⟨(b j).2.1.mem, (b j).2.2.mono l⟩, x, act_finsetSup]
  exact Finset.sup_le fun i _ => le_sup_of_le (mem_univ (j, i)) (by rw [Y.act_mul (b j).2.1.mem (a i).2.1.mem ((b j).2.2.mono l) ((a i).2.2.mono l), act_comp])

variable (c : S.Countable) (l : Y.sites ⊆ S)
include c l

theorem generates_step {k} {δ : ℚ} (p : 0 ≤ δ) (wide : n * δ ≤ v k) : R.Generates S v (v + Pi.single k δ) := by
  choose a m b _ ia ib e using fun i : Fin n => R.unit (D := Pi.single k (Pi.single 0 δ) - Pi.single k (Pi.single i δ)) (by simp)
  obtain ⟨g, o⟩ := Y.exists_off_family (b := Sum.elim a b) c (Sum.rec (fun i => ⟨_, (ia i).mem⟩) fun i => ⟨_, (ib i).mem⟩)
  have pos i : 0 ≤ Finsupp.single (Wall.coord (n := n) k i) (δ : ℝ) := by simpa using p
  have flat i : Y.gauss.height (.single (.coord k i) δ) = 0 := by rw [← Poles.div_single, height_div]
  have move {D f} (h : Y.Integral D f) : Y.Integral D (g • f) := Fibre.integral_iff.1 ((Fibre.integral_iff.2 h).vanishes.perm g).integral
  have int i : Y.Integral (wt n (v + Pi.single k δ) - wt n v) (g • a i) := move <| mul_one (a i) ▸
    (ia i).mul (Fibre.integral_iff.1 (flat i ▸ Y.gauss.vanishes_one (pos i)).integral) (by simp [wt_single])
  refine ⟨_, inferInstance, (g • a ·), fun i => ⟨R.smul_mem g (m i), int i, o (.inl i)⟩, ?_⟩
  rw [← Y.gauss_lattice, Y.graded.lattice_eq (k := k) (e := fun _ => δ) (fun _ => rfl) (by simp [p]) (by simp [wt_apply, -map_add]; norm_cast; linarith)]
  refine sup_mono_fun fun i _ => ?_
  have one : Y.Acts (wt n (v + Pi.single k δ) - .single (.coord k i) δ) _ 1 := .one (sub_le_self _ (pos i))
  have x : Y.Acts (wt n v) _ (g • a i) := ⟨(int i).mem, (o (.inl i)).mono l⟩
  have y : Y.Acts (wt n (v + Pi.single k δ) - .single (.coord k i) δ) (wt n v) (g • b i) :=
    ⟨by convert (move (ib i)).mem using 2; simp [wt_single]; abel, (o (.inr i)).mono l⟩
  rw [Y.gauss.lattice_inf_part (pos i) (sub_add_cancel ..), flat, neg_zero, twist_zero, Y.gauss_lattice, act_lat one,
    ← Y.gauss.act_congr (x.mul y) one ((e i).mono fun _ h => by simp [← smul_mul', h]), Y.act_mul x.mem y.mem x.off y.off, act_comp]
  exact act_mono _ (Y.act_le (by convert move (ib i) using 1; simp [wt_single]; abel) y.off)

theorem generates_side {k} {t : ℚ} (p : 0 ≤ t) (z : 0 < v k) : R.Generates S v (v + Pi.single k t) := by
  obtain ⟨N, big⟩ := exists_nat_ge (n * t / v k)
  obtain ⟨δ, q, rfl⟩ : ∃ δ, 0 ≤ δ ∧ t = (N + 1) * δ := ⟨t / (N + 1), by positivity, by field_simp⟩
  have wide : n * δ ≤ v k := le_of_mul_le_mul_left (by linarith [(div_le_iff₀ z).1 big]) N.cast_add_one_pos
  clear p big
  induction N with
  | zero => simpa using R.generates_step c l q wide
  | succ N ih => simpa [add_mul (_ + 1 : ℚ), add_assoc v, ← Pi.single_add] using ih.trans l (R.generates_step (k := k) c l q (by simp; nlinarith))

theorem exists_generators (p : ∀ k, 0 < v k) (le : v ≤ w) : R.Generates S v w := by
  convert (R.generates_side c l (sub_nonneg.2 (le 0)) (p 0)).trans l (R.generates_side (k := 1) c l (sub_nonneg.2 (le 1)) (by simpa using p 1))
  ext k; fin_cases k <;> simp

end Rationals

end SteinbergForms.Canonical.Model
