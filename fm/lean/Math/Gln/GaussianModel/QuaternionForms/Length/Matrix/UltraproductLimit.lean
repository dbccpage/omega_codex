import Gln.GaussianModel.QuaternionForms.Length.Matrix.Module
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Basic.TightLimits

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

variable {α ι κ μ F : Type} {E : α → Type} [∀ n, VField (E n)] [VField F] {l : Filter α} {U : Ultrafilter α} (Λ : Lim U E F)
  {a a' : ∀ n, Matrix ι κ (E n)} {b : ∀ n, Matrix κ μ (E n)} {s s' r : ℝ} {C : ℝ≥0∞}

protected def Tight (l : Filter α) (a : ∀ n, Matrix ι κ (E n)) : Prop := ∀ i j, Tight l (a · i j)

def lim (a : ∀ n, Matrix ι κ (E n)) : Matrix ι κ F := .of fun i j => Λ (a · i j)

@[simp] theorem lim_apply (i j) : lim Λ a i j = Λ (a · i j) := rfl
theorem Tight.add (h : Mx.Tight l a) (k : Mx.Tight l a') : Mx.Tight l fun n => a n + a' n := fun i j => (h i j).add (k i j)
theorem Tight.sub (h : Mx.Tight l a) (k : Mx.Tight l a') : Mx.Tight l fun n => a n - a' n := fun i j => (h i j).sub (k i j)
theorem Tight.smul {c : ∀ n, E n} (h : Mx.Tight l a) (k : QuaternionForms.Tight l c) : Mx.Tight l fun n => c n • a n := fun i j => k.mul (h i j)
theorem Tight.mul [Fintype κ] (h : Mx.Tight l a) (k : Mx.Tight l b) : Mx.Tight l fun n => a n * b n := fun i j => .sum fun m _ => (h i m).mul (k m j)

theorem MatrixLaw.lies_entry (k : Lies .univ a) (i j) : Lies .univ (a · i j) := Family.lies_of k fun _ _ e => congrFun₂ e i j

theorem Tight.of_v (h : ∀ᶠ n in l, s ≤ Mx.v (a n)) (k : Lies .univ a := by exact Nominal.lies _) : Mx.Tight l a :=
  fun i j => .of_eventually (h.mono fun _ h => le_v.1 h i j) (MatrixLaw.lies_entry k i j)

@[simp] theorem lim_zero : lim Λ (fun _ => (0 : Matrix ι κ _)) = 0 := by ext; simp
@[simp] theorem lim_neg : lim Λ (fun n => -a n) = -lim Λ a := by ext; simp

@[simp] theorem lim_diagonal [DecidableEq ι] (d : ∀ n, ι → E n) : lim Λ (fun n => diagonal (d n)) = diagonal fun i => Λ (d · i) := by
  ext i j; by_cases i = j <;> simp [*]

@[simp] theorem lim_one [DecidableEq ι] : lim Λ (fun _ => (1 : Matrix ι ι _)) = 1 := by simpa using lim_diagonal Λ (ι := ι) fun _ _ => 1
theorem lim_add (h : Mx.Tight U a) (k : Mx.Tight U a') : lim Λ (fun n => a n + a' n) = lim Λ a + lim Λ a' := Matrix.ext fun i j => Λ.map_add (h i j) (k i j)
theorem lim_sub (h : Mx.Tight U a) (k : Mx.Tight U a') : lim Λ (fun n => a n - a' n) = lim Λ a - lim Λ a' := Matrix.ext fun i j => Λ.map_sub (h i j) (k i j)
theorem lim_smul {c : ∀ n, E n} (h : Mx.Tight U a) (k : Tight U c) : lim Λ (fun n => c n • a n) = Λ c • lim Λ a := Matrix.ext fun i j => Λ.map_mul k (h i j)
theorem lim_copy (g : 𝔖) : lim Λ (fun n => g • a n) = g • lim Λ a := Matrix.ext fun _ _ => Λ.map_smul g _

theorem lim_mul [Fintype κ] (h : Mx.Tight U a) (k : Mx.Tight U b) : lim Λ (fun n => a n * b n) = lim Λ a * lim Λ b :=
  Matrix.ext fun i j => (Λ.map_sum fun m _ => (h i m).mul (k m j)).trans (Finset.sum_congr rfl fun m _ => Λ.map_mul (h i m) (k m j))

theorem le_v_lim {t : EReal} (h : ∀ᶠ n in U, t ≤ Mx.v (a n)) : t ≤ Mx.v (lim Λ a) := le_v.2 fun i j => Λ.le_v (h.mono fun _ h => le_v.1 h i j)

variable [Fintype ι] [Fintype κ]

theorem Tight.of_pole (f : C ≠ ∞) (h : ∀ᶠ n in l, Mx.pole (a n) ≤ C) (k : Lies .univ a := by exact Nominal.lies _) : Mx.Tight l a :=
  fun i j => .of_pole f (h.mono fun _ => (poleAt_entry_le 0 _ i j).trans) (MatrixLaw.lies_entry k i j)

theorem Tight.lies (h : Mx.Tight l a) : Lies .univ a :=
  (lies_pi.2 fun i => lies_pi.2 fun j => (h i j).lies).of fun _ e => funext fun n => Matrix.ext fun i j => congrFun₃ e i j n

theorem Tight.exists_like (h : Mx.Tight U a) : ∃ c, Tight U c ∧ (∀ n, Like (a n) (c n) ∧ Mx.v (a n) ≤ v (c n)) ∧ Like (lim Λ a) (Λ c) := by
  classical
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨_, .zero, fun n => ⟨⟨by simp [Subsingleton.elim (a n) 0]⟩, by simp⟩, ⟨by simp [Subsingleton.elim (lim Λ a) 0]⟩⟩
  let P {E : Type} [VField E] (a : Matrix ι κ E) (c : E) (S T : Matrix ι ι E) (x : Matrix κ ι E) (y : Matrix ι κ E) :=
    0 ≤ Mx.v S ∧ 0 ≤ Mx.v T ∧ 0 ≤ Mx.v x ∧ 0 ≤ Mx.v y ∧ S * a * x = diagonal (fun _ => c) ∧ T * diagonal (fun _ : ι => c) * y = a
  have like {E : Type} [VField E] {a c S T x y} : P (E := E) a c S T x y → Like a c := fun ⟨p, q, r, t, e, f⟩ => ⟨fun s => by
    simpa using ((congrArg _ f).ge.trans (MatrixLaw.rks_mid q t s _)).antisymm ((congrArg _ e).ge.trans (MatrixLaw.rks_mid p r s _))⟩
  obtain ⟨w, m, k⟩ := Family.choice (P := fun n (w : _ × _ × _ × _ × _) => P (a n) w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) h.lies (fun n => by
    obtain ⟨S, c, r, -, e⟩ := MatrixLaw.exists_lat_scalar (a n)
    obtain ⟨y, p, h⟩ := lat_le_lat.1 e.le
    obtain ⟨x, q, k⟩ := lat_le_lat.1 e.ge
    exact ⟨(c, S, S, x, y), r.left, r.left, q, p, k.symm, by rw [Matrix.mul_assoc, ← h, r.cancel]⟩) (fun g n w f k => by
    have : (diagonal fun _ : ι => g • w.1) = g • diagonal fun _ => w.1 := diagonal_smul g _
    rw [← f]; simpa only [P, Prod.smul_fst, Prod.smul_snd, v_copy, this, ← copy_mul, smul_left_cancel_iff] using k)
  have S := Tight.of_v (l := U) (s := 0) (.of_forall fun n => (k n).1) (Family.lies_of m fun _ _ e => (congrArg (·.2.1) e :))
  have T := Tight.of_v (l := U) (s := 0) (.of_forall fun n => (k n).2.1) (Family.lies_of m fun _ _ e => (congrArg (·.2.2.1) e :))
  have x := Tight.of_v (l := U) (s := 0) (.of_forall fun n => (k n).2.2.1) (Family.lies_of m fun _ _ e => (congrArg (·.2.2.2.1) e :))
  have y := Tight.of_v (l := U) (s := 0) (.of_forall fun n => (k n).2.2.2.1) (Family.lies_of m fun _ _ e => (congrArg (·.2.2.2.2) e :))
  have k' := k
  choose p q r t e f using k'
  have c : Tight U fun n => (w n).1 := by simpa [e] using (S.mul h).mul x i i
  have d : Mx.Tight U fun n => diagonal fun _ : ι => (w n).1 := by simpa [e] using (S.mul h).mul x
  refine ⟨_, c, fun n => ⟨like (k n), le_v_diagonal.1 (e n ▸ MatrixLaw.v_mid (p n) (r n) le_rfl) i⟩,
    like ⟨le_v_lim Λ (.of_forall p), le_v_lim Λ (.of_forall q), le_v_lim Λ (.of_forall r), le_v_lim Λ (.of_forall t), ?_, ?_⟩⟩
  · rw [← lim_mul Λ S h, ← lim_mul Λ (S.mul h) x]; simp [e]
  · rw [← lim_diagonal, ← lim_mul Λ T d, ← lim_mul Λ (T.mul d) y]; simp [f]

namespace Tight
variable (h : Mx.Tight U a)
include h

theorem rks_le (p : s < s') (k : ∀ᶠ n in U, Mx.rks s' (a n) ≤ r) : Mx.rks s (lim Λ a) ≤ r := by
  obtain ⟨c, t, e, f⟩ := h.exists_like Λ
  simp only [f.rks, (e _).1.rks] at k ⊢
  obtain z | z := (Nat.cast_nonneg (α := ℝ) (card ι)).eq_or_lt
  · simpa [← z] using k
  · simp only [← le_div_iff₀' z] at k ⊢; exact (Λ.lawTo t).rks_le p k

theorem le_rks (k : ∀ᶠ n in U, r ≤ Mx.rks s (a n)) : r ≤ Mx.rks s (lim Λ a) := by
  obtain ⟨c, t, e, f⟩ := h.exists_like Λ
  simp only [f.rks, (e _).1.rks] at k ⊢
  obtain z | z := (Nat.cast_nonneg (α := ℝ) (card ι)).eq_or_lt
  · simpa [← z] using k
  · simp only [← div_le_iff₀' z] at k ⊢; exact (Λ.lawTo t).le_rks k

theorem rk_le (k : ∀ᶠ n in U, rk (a n) ≤ r) : rk (lim Λ a) ≤ r :=
  le_of_tendsto' (tendsto_rks_atTop _) fun s => h.rks_le Λ (lt_add_one s) (k.mono fun _ => (rks_le_rk ..).trans)

theorem tendsto_lenTo (s : ℝ) : Tendsto (fun n => Mx.lenTo s (a n)) U (𝓝 (Mx.lenTo s (lim Λ a))) := by
  obtain ⟨c, t, e, f⟩ := h.exists_like Λ
  simp only [f.lenTo, (e _).1.lenTo]; exact ((Λ.lawTo t).tendsto_lenTo s).const_mul _

theorem len_le_liminf : Mx.len (lim Λ a) ≤ liminf (fun n => Mx.len (a n)) U := by
  obtain ⟨c, t, e, f⟩ := h.exists_like Λ
  simp only [f.len, (e _).1.len]; grw [ENNReal.liminf_const_mul_of_ne_top (by simp), (Λ.lawTo t).len_le_liminf]

theorem poleAt_le_liminf (s : ℝ) : Mx.poleAt s (lim Λ a) ≤ liminf (fun n => Mx.poleAt s (a n)) U := by
  obtain ⟨c, t, e, f⟩ := h.exists_like Λ
  simp only [f.poleAt, (e _).1.poleAt]
  rw [ENNReal.liminf_const_mul_of_ne_top (by simp)]; exact mul_le_mul_right ((Λ.lawTo t).lintegral_le continuous_id _) _

theorem tendsto_poleAt (k : ∀ᶠ n in U, r ≤ Mx.v (a n)) (s : ℝ) : Tendsto (fun n => Mx.poleAt s (a n)) U (𝓝 (Mx.poleAt s (lim Λ a))) := by
  obtain ⟨c, t, e, f⟩ := h.exists_like Λ
  simp only [f.poleAt, (e _).1.poleAt]
  exact ENNReal.Tendsto.const_mul ((Λ.lawTo t).tendsto_lintegral (s := r) (s' := s) continuous_id (fun _ m => m.2) measurableSet_Iio
    (k.mono fun n k x p q => (rks_eq_zero_of_le (k.trans (e n).2) (by grind)).le)) (by simp)

theorem tendsto_rk (k : ∀ᶠ n in U, Mx.rks s (a n) = rk (a n)) : Tendsto (fun n => rk (a n)) U (𝓝 (rk (lim Λ a))) := by
  obtain ⟨c, t, e, f⟩ := h.exists_like Λ
  simp only [f.rk, (e _).1.rk, (e _).1.rks] at k ⊢
  by_cases z : (card ι : ℝ) = 0
  · simp [z, tendsto_const_nhds]
  · exact ((Λ.lawTo t).tendsto_rank (k.mono fun _ => mul_left_cancel₀ z)).const_mul _

end Tight
end QuaternionForms.Mx
