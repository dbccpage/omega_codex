import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace RankTwoForms.Component.Column
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {α : Type} {T : Set Site} {I F Y Z : K.Mod Unit} {N A k : K.Sub Unit} {Θ c : ℝ} {s t : Finset α}

def van (D : α → K.Sub Unit) (Θ : ℝ) (s : Finset α) : K.Mod Unit := s.inf fun r => ball Θ ⊔ sub (D r)

theorem ball_le_van (D : α → K.Sub Unit) (Θ s) : ball Θ ≤ van D Θ s := Finset.le_inf fun _ _ => le_sup_left

theorem van_mono {D D' : α → K.Sub Unit} (l : ∀ r, D r ≤ D' r) (i : s ⊆ t) : van D Θ t ≤ van D' Θ s :=
  (inf_mono i).trans (inf_mono_fun fun r _ => by grw [l r])

theorem lies_van {D : α → K.Sub Unit} (Θ s) (o : ∀ r, On T (D r) := by sites) : Lies T (van D Θ s) := by unfold van; sites

@[simp] theorem move_van (g) (D : α → K.Sub Unit) : move g (van D Θ s) = van (fun r => perm g (D r)) Θ s := by
  unfold van; induction s using Finset.cons_induction <;> simp [*]

theorem len_smul_sup_sub (I : K.Mod Unit) (A) (Y Z : K.Mod Unit) (w : Y ≲ Z := by within) (h : Apart (I.prod (sub A)) (Y.prod Z) := by sites) :
    len (I • Y) (I • Z ⊔ sub A) = frk (I ⊔ sub A) * len Y Z := by
  have e : (I ⊔ sub A) • Z = (I • Z ⊔ sub A) ⊓ sub (span Z) := by
    rw [sup_smul_eq, sup_inf_assoc_of_le _ (smul_le_span ..)]; simp [inf_comm]
  rw [← len_smul_right _ Y Z, e, len_inf_of_le ((smul_le_span ..).trans (sub.mono w.span_le)), sup_smul_eq, len_sup_of_le (by simp [inf_le_of_right_le])]

theorem len_lat_smul (l : A ≤ N) (Y Z : K.Mod Unit) (w : Y ≲ Z := by within) (h : Apart ((sub N).prod (sub A)) (Y.prod Z) := by sites) :
    len (lat N • Y) (Z ⊔ sub A) = exc N A * len Y Z := by
  rw [← lat_sup_sub, ← len_smul_sup_sub _ A Y Z, lat_smul (Y := Z), ← len_inf_of_le (smul_le_span_pow (lat N) Y)]
  simp [sup_comm _ (sub A), sup_inf_assoc_of_le _ (sub.mono l)]

theorem len_ball_sup (k : K.Sub Unit) (h : 0 ≤ Θ) : len (ball 0) (ball Θ ⊔ sub k) = Θ * exc ⊤ k := by
  rw [← lat_sup_sub, ← len_twist_eq_fibreRank _ h, len_sup_of_le] <;> simp

theorem len_point (l : A ≤ N) (k : K.Sub Unit) (p : 0 ≤ Θ) (h : Apart ((sub N).prod (sub A)) (sub k) := by sites) :
    len (lat N) (ball Θ ⊔ sub (k ⊔ A)) = Θ * (exc ⊤ k * exc N A) := by
  have := len_lat_smul l (ball 0) (ball Θ ⊔ sub k)
  rw [len_ball_sup k p] at this
  simp [sup_assoc] at this ⊢; linarith

theorem len_van_le_mul (D : α → K.Sub Unit) (s) (l : Y ≤ ball 0) (h : 1 ≤ Θ) : Θ * len Y (van D 1 s) ≤ len Y (van D Θ s) := by
  have e {θ} (p : 0 ≤ θ) : len Y (van D θ s) = θ * frk (van D 0 s) - len (van D 0 s) (Y ⊔ twist θ (van D 0 s)) := by
    have : van D θ s = twist θ (van D 0 s) := by
      unfold van; induction s using Finset.cons_induction with | empty => simp | cons _ _ _ e => simp [← e]
    rw [← len_twist_eq_fibreRank _ p, len_eq_of_le_left (l.trans (ball_le_van D 0 s)) (twist _ _), this]; ring
  have := len_sup_twist_div_anti (van D 0 s) Y one_pos h
  rw [div_le_iff₀ (by positivity)] at this
  rw [e zero_le_one, e (zero_le_one.trans h)]; linarith

theorem mul_len_le_step {V B : K.Sub Unit} (l : B ≤ V) (f : F ≤ lat V) (y : Y ≤ ball 0) (z : ball Θ ⊔ sub (k ⊔ A) ≤ Z) (g : exc (span Y) A ≤ c)
    (_ : Apart ((sub V).prod (sub B)) (Y.prod Z)) (_ : Apart (((sub V).prod (sub B)).prod (F.prod (sub k))) (Y.prod (sub A))) :
    exc V B * len Y Z ≤ len (F • Y) (Z ⊔ sub B) + c * len (lat V) (F ⊔ (ball Θ ⊔ sub (k ⊔ B))) := by
  have oM : Apart (ball Θ ⊔ sub (k ⊔ B)) (Y.prod (sub A)) := by sites
  have m : (ball Θ ⊔ sub (k ⊔ B)) ⊔ sub A ≤ Z ⊔ sub B := by simp only [Hom.map_sup] at z ⊢; order
  have b : ball Θ ≤ ball Θ ⊔ sub (k ⊔ B) := le_sup_left
  generalize ball Θ ⊔ sub (k ⊔ B) = M at *
  have v : Y • lat V ≤ lat V := smul_le_self y
  have u : Y • F ≤ F := smul_le_self y
  have o : Y • (M ⊓ lat V) ≤ M := (smul_le_self y).trans inf_le_left
  have w : lat V ≲ F ⊔ M ⊓ lat V := by within
  have e := len_smul_sup_sub Y A _ _ w
  rw [fibreRank_sup_sub _ _, show len (lat V) (F ⊔ M ⊓ lat V) = len (lat V) (F ⊔ M) by rw [← sup_inf_assoc_of_le _ f, len_inf']] at e
  have t := len_triangle (Y • lat V) (Y • (F ⊔ M ⊓ lat V) ⊔ sub A) (Z ⊔ sub B) ((Within.rfl.smul w).trans_le le_sup_left) (by rw [smul_sup_eq]; within)
  rw [e, smul_sup_eq, sup_assoc, len_sup_of_le (by order)] at t
  have := len_nonneg (lat V) (F ⊔ M)
  grw [← len_lat_smul l Y Z, ← mul_eq_smul, mul_comm, mul_eq_smul, t, g, add_comm, ← mul_eq_smul, mul_comm, mul_eq_smul]

theorem mul_sum_le_len {V : K.Sub Unit} {k A B : α → K.Sub Unit} {Z : α → K.Mod Unit} (s : Finset α) (l : ∀ r, B r ≤ V) (y : Y ≤ ball 0)
    (z : ∀ r, ball Θ ⊔ sub (k r ⊔ A r) ≤ Z r) (g : ∀ r, exc (span Y) (A r) ≤ c) (_ : On T V) (_ : ∀ r, On T (B r)) (_ : ∀ r, On T (k r)) (_ : Lies Tᶜ Y)
    (_ : ∀ r, On Tᶜ (A r)) (a : ∀ r, Apart ((sub V).prod (sub (B r))) (Z r)) :
    ∑ r ∈ s, exc V (B r) * len Y (Z r) ≤ len (lat V • Y) (s.inf fun r => Z r ⊔ sub (B r)) +
      c * (∑ r ∈ s, len (lat V) (ball Θ ⊔ sub (k r ⊔ B r)) - len (lat V) (van (fun r => k r ⊔ B r) Θ s)) := by
  induction s using Finset.cons_induction with
  | empty => simp [van]
  | cons r s _ ih =>
    have b := ball_le_van (fun r => k r ⊔ B r) Θ s
    have o : Lies T (van (fun r => k r ⊔ B r) Θ s) := lies_van ..
    have i : van (fun r => k r ⊔ B r) Θ s ≤ s.inf fun r => Z r ⊔ sub (B r) := inf_mono_fun fun r _ => by
      have := z r; simp only [Hom.map_sup] at this ⊢; clear * - this; order
    rw [van, inf_cons, inf_cons, ← van, sum_cons, sum_cons]
    generalize van (fun r => k r ⊔ B r) Θ s = M, (s.inf fun r => Z r ⊔ sub (B r)) = J at *
    specialize z r; specialize a r
    have v : lat V • Y ≤ Y := smul_le_self (lat_le_ball V)
    have f : (lat V ⊓ M) • Y ≤ lat V • Y ⊓ J := le_inf (smul_le_left inf_le_left) ((smul_le_pow y).trans (by simpa using inf_le_of_right_le i))
    have := mul_len_le_step (F := lat V ⊓ M) (l r) inf_le_left y z (g r) (by sites) (by sites)
    grw [f] at this
    rw [inf_comm _ J, inf_comm _ M, len_inf_eq _ J _, len_inf_eq _ M _, len_eq_of_le_left (inf_le_left : lat V ⊓ M ≤ _) (ball Θ ⊔ _)]
    linarith

end RankTwoForms.Component.Column
