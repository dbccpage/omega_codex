import Gln.GaussianModel.Ramanujan.Labels.Digits.SplitDensities
import Gln.GaussianModel.Ramanujan.Labels.Digits.ConditionalEntropy

noncomputable section

namespace RamanujanBound.Labels.Digits
open GaussianFoundations GaussianFoundations.Galois Gauss Entropy Finset Real

variable {L : Lin} [Ranked L] {X X' ι : Type} [Fintype X] [Fintype X'] [Fintype ι] (M : Gauss.Model L X) {β η : ℝ} {w n : ℕ}

def below (n : ℕ) (k : ι → ℕ) (e : ι × Fin n) : ℝ := if e.2.1 < k e.1 then 1 else 0

theorem exists_grading {P : ι → ℕ → Var X} (h : Chains P n) : ∃ (v : ι × Fin n → ℝ) (u : Label L (ι × Fin n → ℝ)), (∀ e, 0 ≤ v e) ∧
    u.law = normal v ∧ (∀ k : ι → ℕ, (∀ ν, k ν ≤ n) → HasWeight u (M.flag (⨆ ν, P ν (k ν))) (below n k ⬝ᵥ ·)) ∧
      ∀ k : ι → ℕ, (∀ ν, k ν ≤ n) → below n k ⬝ᵥ v = ∑ ν, (P ν (k ν)).H := by
  obtain ⟨u, law, s⟩ := M.chains h
  refine ⟨_, u, fun e => sub_nonneg.2 (Var.H_mono (h.le e.1 e.2 e.2.2)), law, fun k l => ?_, fun k l => ?_⟩
  · simpa [dotProduct, below, sum_filter] using s k l
  · simp only [dotProduct, below, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
    refine sum_congr rfl fun ν _ => ?_
    have : {i ∈ range n | i < k ν} = range (k ν) := by ext; have := l ν; simp; omega
    rw [Fin.sum_univ_eq_sum_range fun i => if i < k ν then (P ν (i + 1)).H - (P ν i).H else 0, ← sum_filter, this,
      sum_range_sub fun i => (P ν i).H]
    simp [h.zero]

def pull {f : X → X'} (h : Uniform f) : Gauss.Model L X' where
  flag P := M.flag (P.comap f)
  chains {ι _ P n} c := by
    have : Chains (fun ν i => (P ν i).comap f) n :=
      ⟨by simp [c.zero], fun ν i l => Var.comap_mono f (c.le ν i l), by simp only [← Var.comap_iSup, Var.H_comap h, c.indep]⟩
    simpa only [Var.H_comap h, Var.comap_iSup] using M.chains this

variable [Complete L]

def partialFlagSum (P : ℕ → Var X) : ℕ → GaussianFoundations.Flag (L.Sub Unit)
  | 0 => 0
  | w + 1 => partialFlagSum P w + M.flag (P w)

def state (β : ℝ) (w : ℕ) (P : ℕ → Var X) : Density L := expState (partialFlagSum M P w) (β / w)

variable {P P' : ℕ → Var X}

theorem state_congr {M' : Gauss.Model L X'} {P' : ℕ → Var X'} (h : ∀ i < w, M.flag (P i) = M'.flag (P' i)) : state M β w P = state M' β w P' := by
  refine congrArg (expState · _) ?_
  induction w with
  | zero => rfl
  | succ w ih => rw [partialFlagSum, partialFlagSum, ih fun i l => h i (by omega), h w (by omega)]

theorem state_in {C : Class L} (c : C.Closed) (h : ∀ i, (M.flag (P i)).In (C ·)) (t) : C ((state M β w P).step t) := by
  refine expState_in ?_ _ _
  induction w with
  | zero => intro t; by_cases h : t ≤ 0 <;> simp [partialFlagSum, Flag.zero_apply, h, C.top, C.bot]
  | succ w ih => exact ih.add (h w) ⟨C.bot, C.top, C.inf, C.sup⟩ (c _)

theorem weighs_state {E : Type} [Fintype E] {v : E → ℝ} {u : Label L (E → ℝ)} (p : ∀ e, 0 ≤ v e) (law : u.law = normal v) (hβ : 0 < β) (hw : 0 < w)
    (P : ℕ → Var X) (c : ℕ → E → ℝ) (h : ∀ i < w, HasWeight u (M.flag (P i)) (c i ⬝ᵥ ·)) :
    Weighs u (state M β w P) (tilt v ((β / w) • ∑ i ∈ range w, c i)) := by
  refine weighs_tilt p law ?_ (by positivity)
  clear hw
  induction w with
  | zero => simpa [partialFlagSum] using hasWeight_zero
  | succ w ih => simpa only [sum_range_succ, add_dotProduct, partialFlagSum] using hasWeight_add (ih fun i l => h i (by omega)) (h w (by omega))

variable (hβ : 0 < β) (hw : 0 < w)
include hβ hw

theorem state_bot : (state M β w fun _ => ⊥).step 1 = ⊤ := by
  obtain ⟨v, u, p, law, s, -⟩ := exists_grading M (P := fun (_ : Unit) _ => ⊥) (n := 0) ⟨by simp, by simp, by simp⟩
  rw [(weighs_state M p law hβ hw _ (fun _ => below 0 0) fun _ _ => by simpa using s 0 (by simp)).step]
  simp [tilt, form, dotProduct]

theorem state_sup (m : Monotone P) (m' : Monotone P') (indep : ∀ i, (P i ⊔ P' i).H = (P i).H + (P' i).H) {s t : ℝ} (ht : 0 < t) :
    (state M β w P).step s ⊓ (state M β w P').step t ≤ (state M β w fun i => P i ⊔ P' i).step (s * t) := by
  let Q (ν : Bool) : ℕ → Var X | 0 => ⊥ | i + 1 => bif ν then P i else P' i
  have c : Chains Q w := ⟨fun _ => rfl, by rintro (_ | _) (_ | i) _; exacts [bot_le, m' i.le_succ, bot_le, m i.le_succ], by
    cases w <;> simp [Q, iSup_bool_eq, indep]⟩
  obtain ⟨v, u, p, law, h, -⟩ := exists_grading M c
  have a := weighs_state M p law hβ hw P (fun i => below w (bif · then i + 1 else 0)) fun i l => by
    simpa [Q, iSup_bool_eq] using h (bif · then i + 1 else 0) (by simpa)
  have b := weighs_state M p law hβ hw P' (fun i => below w (bif · then 0 else i + 1)) fun i l => by
    simpa [Q, iSup_bool_eq] using h (bif · then 0 else i + 1) (by simpa)
  have d := weighs_state M p law hβ hw (fun i => P i ⊔ P' i) (fun i => below w fun _ => i + 1) fun i l => by
    simpa [Q, iSup_bool_eq] using h (fun _ => i + 1) (by simpa)
  rw [a.step, b.step, d.step, ← u.inter (measurableSet_le measurable_const a.1) (measurableSet_le measurable_const b.1)]
  refine u.mono (measurableSet_le measurable_const d.1) fun g l => (mul_le_mul l.1 l.2 ht.le (a.3 g)).trans_eq ?_
  simp only [tilt, ← exp_add, form, dotProduct, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine congrArg exp (sum_congr rfl ?_)
  rintro ⟨_ | _, e⟩ - <;> simp [below, -sum_boole]

theorem distance_merge (l : ∀ i, P i ≤ P' i) (l' : ∀ i, P' i ≤ P (i + 1)) (sum : ∑ i ∈ range w, ((P' i).H - (P i).H) ≤ η) :
    (state M β w P).distance (state M β w P') ≤ β / w * √η := by
  obtain ⟨Q, z, e, e'⟩ : ∃ Q : ℕ → Var X, Q 0 = ⊥ ∧ (∀ i, Q (2 * i + 1) = P i) ∧ ∀ i, Q (2 * i + 2) = P' i :=
    ⟨fun | 0 => ⊥ | m + 1 => if m % 2 = 0 then P (m / 2) else P' (m / 2), rfl, by simp, fun i => by simp [show (2 * i + 1) / 2 = i by omega]⟩
  have c : Chains (fun _ : Unit => Q) (2 * w) := ⟨fun _ => z, by
    rintro - (_ | m) -
    · simp [z]
    obtain ⟨i, rfl | rfl⟩ := m.even_or_odd'
    · rw [e, e']; exact l i
    · rw [e']; exact (l' i).trans (e _).ge, by simp⟩
  obtain ⟨v, u, p, law, h, var⟩ := exists_grading M c
  have a := weighs_state M p law hβ hw P (fun i => below _ fun _ => 2 * i + 1) fun i l => by simpa [e] using h (fun _ => 2 * i + 1) fun _ => by omega
  have b := weighs_state M p law hβ hw P' (fun i => below _ fun _ => 2 * i + 2) fun i l => by simpa [e'] using h (fun _ => 2 * i + 2) fun _ => by omega
  refine (distance_tilt p law a b).trans ?_
  rw [← smul_sub, ← sum_sub_distrib]
  generalize hd : ∑ i ∈ range w, (below (2 * w) (fun _ : Unit => 2 * i + 2) - below (2 * w) fun _ => 2 * i + 1) = d
  have sq (x) : d x ^ 2 = d x := by
    have h (m : ℕ) : ∑ i ∈ range m, (below _ (fun _ => 2 * i + 2) x - below _ (fun _ => 2 * i + 1) x) = if x.2.1 % 2 = 1 ∧ x.2.1 < 2 * m then 1 else 0 := by
      induction m with
      | zero => simp
      | succ w ih => rw [sum_range_succ, ih]; simp only [below]; split_ifs <;> first | omega | norm_num
    simp only [← hd, Finset.sum_apply, Pi.sub_apply]; rw [h]; simp
  have : form v ((β / w) • d) = (β / w) ^ 2 * d ⬝ᵥ v := by simp [form, dotProduct, mul_sum, mul_pow, sq, mul_assoc]
  rw [this, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), ← hd, sum_dotProduct]
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ((sum_congr rfl fun i m => ?_).trans_le sum)) (by positivity)
  rw [mem_range] at m
  rw [sub_dotProduct, var _ fun _ => by omega, var _ fun _ => by omega]; simp [e, e']

theorem distance_sup (m : Monotone P) (m' : Monotone P') (h : ∀ i < w, extra (P' i) (P i) ≤ η) :
    (state M β w P).distance (state M β w fun i => P' i ⊔ P i) ≤ β * √η := by
  let R (k i : ℕ) := if i < k then P i else P' i ⊔ P i
  have (k) (l : k ≤ w) : (state M β w (R k)).distance (state M β w (R 0)) ≤ k * (β / w * √η) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (distance_trans (distance_merge M hβ hw (η := η) (fun i => ?_) (fun i => ?_) ?_) (ih (by omega))).trans_eq (by push_cast; ring)
      · simp only [R]; split_ifs <;> first | omega | simp
      · simp only [R]
        split_ifs <;> first | omega | exact m i.le_succ | exact (m i.le_succ).trans le_sup_right | exact m'.sup m i.le_succ
      · rw [sum_eq_single_of_mem k (mem_range.2 l)]
        · simpa [R, extra] using h k l
        · intro i _ n; simp only [R]; split_ifs <;> first | omega | simp
  rw [state_congr M (M' := M) (P' := R w) fun i l => by simp [R, l]]
  exact (this w le_rfl).trans_eq (by field_simp)

theorem distance_near (m : Monotone P) (m' : Monotone P') (h : ∀ i < w, extra (P' i) (P i) ≤ η) (h' : ∀ i < w, extra (P i) (P' i) ≤ η) :
    (state M β w P).distance (state M β w P') ≤ 2 * (β * √η) := by
  rw [two_mul]
  refine distance_trans (distance_sup M hβ hw m m' h) ?_
  rw [distance_comm]; simpa only [sup_comm] using distance_sup M hβ hw m' m h'

theorem distance_weave (m : Monotone P) (m' : Monotone P') (h : ∀ i < 2 * w, extra (P' i) (P (i + 1)) ≤ η)
    (h' : ∀ i < 2 * w, extra (P i) (P' (i + 1)) ≤ η) {θ : ℝ} (short : extra (P' (2 * w)) (P' 0) ≤ θ) :
    (state M β w fun i => P (2 * i + 1)).distance (state M β w fun i => P' (2 * i + 1)) ≤ 2 * (β * √η + β / w * √θ) := by
  have tel : ∑ i ∈ range w, ((P' (2 * (i + 1))).H - (P' (2 * i)).H) ≤ θ := by
    rw [sum_range_sub fun i => (P' (2 * i)).H]; simpa [extra, m' (Nat.zero_le _)] using short
  have a := distance_sup M hβ hw (P := fun i => P (2 * i + 1)) (P' := fun i => P' (2 * i)) (fun _ _ _ => m (by omega)) (fun _ _ _ => m' (by omega))
    fun i l => h _ (by omega)
  have b := distance_merge M hβ hw (P := fun i => P' (2 * i) ⊔ P (2 * i + 1)) (P' := fun i => P (2 * i + 1) ⊔ P' (2 * (i + 1))) (η := θ)
    (fun i => sup_le (le_sup_of_le_right (m' (by omega))) le_sup_left) (fun i => sup_le (le_sup_of_le_right (m (by omega))) le_sup_left)
    ((sum_le_sum fun i _ => by
      have l : P' (2 * i) ≤ P' (2 * (i + 1)) := m' (by omega)
      linarith [Var.H_sup_add_le (le_sup_left (b := P (2 * i + 1))) l,
        Var.H_mono (sup_le_sup_right (le_sup_right (a := P' (2 * i)) (b := P (2 * i + 1))) (P' (2 * (i + 1))))]).trans tel)
  have c := distance_sup M hβ hw (P' := fun i => P (2 * i + 1)) (P := fun i => P' (2 * (i + 1))) (fun _ _ _ => m' (by omega)) (fun _ _ _ => m (by omega))
    fun i l => h' _ (by omega)
  have d := distance_merge M hβ hw (P := fun i => P' (2 * i + 1)) (P' := fun i => P' (2 * (i + 1))) (fun i => m' (by omega)) (fun i => m' (by omega))
    ((sum_le_sum fun i _ => sub_le_sub_left (Var.H_mono (m' (by omega))) _).trans tel)
  rw [distance_comm] at c d
  exact (distance_trans a (distance_trans b (distance_trans c d))).trans_eq (by ring)

end RamanujanBound.Labels.Digits
