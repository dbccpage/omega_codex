import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Heights
import Gln.GaussianModel.RationalPoints.Construction.Restriction.Quadratic
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.PositiveMixture
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι κ : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ] [FiniteDimensional ℝ U]

namespace Piece
variable (P : Piece c U) (Q : Mixture U) (X : L.Sub ι)

def mix : ℝ := Q.eval (P.ht · X)

def Nearly (s e : ℝ) : Prop := ∀ A, P.Fin A → P.mix Q X ≤ P.mix Q A + s * dist X A + e

structure IsSmoothing₂ (b : ℝ) (Y : L.Sub ι) : Prop where
  fin : P.Fin X
  le {A} : P.Fin A → P.mix Q X + b * dist X Y ≤ P.mix Q A + b * dist A Y

variable {P Q X} {X' Y : L.Sub ι} {s b : ℝ} {S : Set Site}

theorem IsSmoothing₂.nearly (h : P.IsSmoothing₂ Q X' s Y) (p : 0 ≤ s) (l : s ≤ b) (X) : P.Nearly Q X s (P.mix Q X + b * dist X Y - (P.mix Q X' + s * dist X' Y)) :=
  fun A a => by linear_combination h.le a + s * dist_triangle_left A Y X + dist X Y * l

def htForm (P : Piece c U) (X : L.Sub ι) : Form U := P.vars.form P.probe (P.bot : L.Sub ι) - P.vars.form P.probe X + P.rk X • P.form

theorem Fin.htForm_apply (h : P.Fin X) (x) : P.htForm X x = P.ht x X := by
  simp [htForm, Piece.ht, Vars.form_apply h.fin h.le_ambient_pow, Vars.form_apply (P.fin_bot (ι := ι)).fin P.has_bot.le_ambient_pow, mul_comm]

theorem eventually_ht (P : Piece c U) (X : L.Sub ι) (x) {ε : ℝ} (p : 0 < ε) : ∀ᶠ A in 𝓝 X, P.Fin A → P.ht x X ≤ P.ht x A + ε := by
  have o := (P.vars.isClosed_deg (ι := ι) (P.probe x) (P.vars.deg (P.probe x) X + ε / 2)).isOpen_compl.mem_nhds (x := X) fun h => by linarith [h.2]
  have r := ((continuous_rk.tendsto X).const_mul (P.form x)).eventually_const_lt (sub_lt_self _ (half_pos p))
  filter_upwards [o, r] with A o r a
  simp only [Piece.ht, Piece.rk]; linarith [not_le.1 fun h => o ⟨a.fin x, h⟩]

theorem eventually_mix (P : Piece c U) (Q) (X : L.Sub ι) {ε : ℝ} (p : 0 < ε) : ∀ᶠ A in 𝓝 X, P.Fin A → P.mix Q X ≤ P.mix Q A + ε := by
  unfold mix
  induction Q using Mixture.induction generalizing ε with
  | zero => simp [p.le]
  | add Q R h k => filter_upwards [h (half_pos p), k (half_pos p)] with A h k a; simp only [Mixture.eval_add]; linarith [h a, k a]
  | single x t =>
    obtain ⟨δ, d, l⟩ := exists_pos_mul_lt p t
    filter_upwards [P.eventually_ht X x d] with A h a
    simp only [Mixture.eval_smul, Mixture.eval_dirac]; linear_combination (t : ℝ) * h a + l.le

theorem isClosed_mix (P : Piece c U) (pos : Q.Positive (forms U)) (t : ℝ) : IsClosed {X : L.Sub ι | P.Fin X ∧ P.mix Q X ≤ t} := by
  refine isClosed_iff_frequently.2 fun X h => ⟨⟨isClosed_iff_frequently.1 P.isClosed_has X (h.mono fun _ h => h.1.1), fun x => ?_⟩, ?_⟩
  · obtain ⟨C, p, l⟩ := pos.exists_bound (.dirac x)
    refine (isClosed_iff_frequently.1 (P.vars.isClosed_deg (P.probe x)
      (-(C * (t + Q.eval fun v => |P.form v| * (Nat.card ι * P.size) - P.vars.deg (P.probe v) (P.bot : L.Sub ι))))) X (h.mono fun A ⟨a, m⟩ => ⟨a.fin x, ?_⟩)).1
    have e : ⇑(-P.vars.form P.probe A) = fun v => -P.vars.deg (P.probe v) A := funext fun v => by simp [Vars.form_apply a.fin a.le_ambient_pow]
    have l := l _ (e ▸ Form.mem _) fun v => neg_nonneg.2 (Vars.deg_nonpos (a.fin v) a.le_ambient_pow)
    rw [Mixture.eval_dirac] at l
    grw [neg_le, l, ← m, mix, ← Mixture.eval_fun_add]
    refine mul_le_mul_of_nonneg_left (Q.eval_mono fun v => ?_) p
    rw [Piece.ht]; linarith [mul_le_mul (neg_le_abs (P.form v)) a.rk_le a.rk_nonneg (abs_nonneg _)]
  · refine le_of_forall_pos_le_add fun ε p => ?_
    obtain ⟨A, a, l⟩ := (h.and_eventually (P.eventually_mix Q X p)).exists
    linarith [l a.1, a.2]

theorem Fin.perm (h : P.Fin X) (v : P.vars.sites ⊆ S) (lo : On S P.lo) (hi : On S P.hi) {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) :
    P.Fin (perm g X) ∧ ∀ x, P.ht x (perm g X) = P.ht x X := by
  have k := Vars.copy_self (V := P.vars) fun s m => f s (v m)
  have a x := k.agree (ι := ι) (P.probe x)
  have m := And.intro h.sh h.le_ambient_pow
  refine ⟨⟨⟨k.sh_iff.2 h.sh, (On.fixed (Class.pow _ lo) f).ge.trans ((GaussianFoundations.perm g).mono h.bot_le),
    ((GaussianFoundations.perm g).mono h.le_top).trans (On.fixed (Class.pow _ hi) f).le⟩, fun x => ((a x).fin m).2 (h.fin x)⟩, fun x => ?_⟩
  have := (a x).deg m (h.fin x)
  simp_all [Piece.ht, Piece.rk]

theorem exists_smooths (pos : Q.Positive (forms U)) (p : 0 ≤ b) (v : P.vars.sites ⊆ S) (n : S.Countable) (lo : On S P.lo) (hi : On S P.hi) (o : On S Y) :
    ∃ X, On S X ∧ P.IsSmoothing₂ Q X b Y := by
  let F : Super (L.Sub ι) := Super.subContinuous
    { P := P.Fin, d := fun X => -P.mix Q X, nonempty := ⟨_, P.fin_bot⟩, sup := .sup, inf := .inf
      super := fun h k => by have := Q.eval_mono (h.ht_sup_add_inf k); simp only [Mixture.eval_fun_add] at this; simp only [mix]; linarith
      bounded := ⟨_, fun X h => neg_le_neg (Q.eval_mono h.le_ht)⟩
      closed := fun t => by simpa only [le_neg (a := t)] using P.isClosed_mix (ι := ι) pos (-t) }
    (fun X => b * dist X Y) (by fun_prop) (fun _ => by positivity) fun {X X'} h k => by
      have s := Q.eval_mono (Fin.ht_sup_add_inf h k)
      simp only [Mixture.eval_fun_add] at s
      simp only [mix, dist_eq_two_mul_excess]; linear_combination s + 2 * b * Super.excess_submodular₃ X X' Y - b * GaussianFoundations.rk_sup_add_inf X X'
  have d X : F.d X = -P.mix Q X - b * dist X Y := rfl
  have m : P.Fin (F.best 0) := F.best_mem 0
  have l {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) : perm g (F.best 0) ≤ F.best 0 := by
    obtain ⟨a, e⟩ := m.perm v lo hi f
    have r := (perm g).dist_eq (F.best 0) Y
    rw [On.fixed o f] at r
    exact F.le_best a (by simp only [Super.gap, F.H_eq, d, mix, e, r]; simp)
  refine ⟨F.best 0, ⟨S, le_rfl, n, fun g f => (l f).antisymm ?_⟩, m, fun {A} a => ?_⟩
  · simpa [← perm_mul] using (perm g).mono (l (g := g⁻¹) fun s m => Equiv.Perm.inv_eq_iff_eq.2 (f s m).symm)
  · linarith [F.le_H a 0, F.H_eq 0, d A, d (F.best 0)]

end Piece

namespace Stage
variable (W : Stage c U) (Q : Mixture U) (X : W.J → L.Sub ι)

def mix : ℝ := Q.eval (W.ht · X)
def htForm : Form U := ∑ j, W.weight j • (W j).htForm (X j)

theorem mix_eq : W.mix Q X = W.sum fun j => (W j).mix Q (X j) := by
  simp only [mix, Piece.mix, Stage.ht, sum, Mixture.eval_fun_sum, Mixture.eval_const_mul]

end Stage

namespace Stages
variable {W : Stages c U I} {X : W.Family ι}

theorem Fin.htForm_apply (h : W.Fin X) (n x) : (W n).htForm (X n) x = (W n).ht x (X n) := by
  simp [Stage.htForm, Stage.ht, Stage.sum, (h.piece _ _).htForm_apply]

theorem Has.exists_smooths (h : W.Has X) {Q : I → Mixture U} (pos : ∀ n, (Q n).Positive (forms U)) {b : ℝ} (p : 0 ≤ b) :
    ∃ Y, W.Fin Y ∧ ∀ n j, (W n j).IsSmoothing₂ (Q n) (Y n j) b (X n j) := by
  choose Y o s using fun n j => Piece.exists_smooths (pos n) p (W.subset n j) W.countable (W.on_lo n j) (W.on_hi n j) (h.on n j)
  exact ⟨Y, .of (fun n j => (s n j).fin) o, s⟩

end Stages
end GaussianFoundations.Points.Construction.Flat
