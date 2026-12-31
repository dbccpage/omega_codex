import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms.Instability
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Chain
open GaussianFoundations Lin.Sub Finset
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} {V : ι → Twist τ ν}
  (C : Chain K V) (i : Fin C.n) {Z : Cls ν} (a : ι → ℝ) (S : Subsheaf K ν ι)

theorem summand_le {L : Lin} {p q : Set ι} (h : p ⊆ q) : (summand p : L.Sub ι) ≤ summand q := fun x => by
  simp only [summand]; simpa [funext_iff] using fun (k : ∀ i ∉ p, x i = 0) i n => k i (mt (@h i) n)

theorem rk_summand_eq {L : Lin} [Ranked L] (p : Set ι) : rk (summand p : L.Sub ι) = p.ncard := by
  have := rk_exact (.pull ((↑) : ↥pᶜ → ι)) (⊤ : L.Sub ι)
  rw [show Lin.Sub.map (.pull ((↑) : ↥pᶜ → ι)) (⊤ : L.Sub ι) = ⊤ from top_unique fun x _ => by simpa using! Subtype.val_injective.surjective_comp_right x,
    top_inf_eq, rk_top, rk_top, Nat.card_coe_set_eq, ← p.ncard_add_ncard_compl, Nat.cast_add] at this
  exact add_right_cancel this

theorem summand_empty_eq {L : Lin} [Ranked L] : (summand ∅ : L.Sub ι) = ⊥ := by rw [← rk_eq_zero, rk_summand_eq]; simp

theorem summand_univ_eq {L : Lin} [Ranked L] : (summand .univ : L.Sub ι) = ⊤ := eq_of_le_of_rk_le le_top (by simp [rk_summand_eq])

def jump (F : Set ι → ℝ) (u : ℝ) : ℝ := F {j | u ≤ a j} - F {j | u < a j}

omit [Fintype ι] in
theorem sum_jump_upper (F : Set ι → ℝ) (s : Finset ℝ) (h : ∀ u ∈ s, ∀ j, u ≤ a j → a j ∈ s) : ∑ u ∈ s, jump a F u = F {j | a j ∈ s} - F ∅ ∧
    ((∀ p, F ∅ ≤ F p) → ∀ c, (∀ u ∈ s, c ≤ u) → c * (F {j | a j ∈ s} - F ∅) ≤ ∑ u ∈ s, u * jump a F u) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert u s l ih =>
    obtain ⟨e, k⟩ := ih (by grind)
    have n : u ∉ s := fun m => (l u m).false
    have o (j) : u < a j ↔ a j ∈ s := ⟨fun m => mem_of_mem_insert_of_ne (h u (mem_insert_self ..) j m.le) m.ne', l _⟩
    rw [sum_insert n, sum_insert n, e, jump, show {j | u ≤ a j} = {j | a j ∈ insert u s} by grind, show {j | u < a j} = {j | a j ∈ s} from Set.ext o]
    exact ⟨by ring, fun p c m => by nlinarith [k p u fun v m => (l v m).le, m u (mem_insert_self ..), p {j | a j ∈ insert u s}]⟩

theorem sum_jump_ge (F : Set ι → ℝ) (w : ℝ) : ∑ u ∈ univ.image a with w ≤ u, jump a F u = F {j | w ≤ a j} - F ∅ := by
  rw [(sum_jump_upper a F _ (by grind)).1]; simp

theorem sum_jump (F : Set ι → ℝ) : ∑ u ∈ univ.image a, jump a F u = F .univ - F ∅ := by rw [(sum_jump_upper a F _ (by simp)).1]; simp

theorem sum_mul_jump_le {F G : Set ι → ℝ} (h : F ≤ G) (e : F ∅ = G ∅) (f : F .univ = G .univ) :
    ∑ u ∈ univ.image a, u * jump a F u ≤ ∑ u ∈ univ.image a, u * jump a G u := by
  obtain ⟨c, l⟩ := (univ.image a).bddBelow
  rw [← sub_nonneg, ← sum_sub_distrib]
  refine le_trans (by simp [e, f]) (((sum_jump_upper a (G - F) _ (by simp)).2 (fun p => by simpa [e] using h p) c l).trans_eq ?_)
  exact sum_congr rfl fun u _ => by simp only [jump, Pi.sub_apply]; ring

open Classical in
theorem sum_mul_jump (w : ι → ℝ) (φ : ℝ → ℝ) : ∑ u ∈ univ.image a, φ u * jump a (fun p => ∑ j with j ∈ p, w j) u = ∑ j, φ (a j) * w j := by
  refine sum_image' _ fun j _ => ?_
  simp only [jump, sum_filter, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun k _ => by grind

theorem bot_le_gr : C.bot i ≤ C.gr i S := le_sup_right

theorem gr_le_top : C.gr i S ≤ C.top i := sup_le inf_le_right (C.bot_le_top i)

theorem gr_mono : Monotone (C.gr i) := fun _ _ h => sup_le_sup_right (inf_le_inf_right _ h) _

theorem gr_empty : C.gr i (summand ∅) = C.bot i := by simp [gr, summand_empty_eq]

theorem gr_univ : C.gr i (summand .univ) = C.top i := by simp [gr, summand_univ_eq, bot_le_top]

theorem sum_rk_gr : ∑ i, (rk (C.gr i S) - rk (C.bot i)) = rk S := by
  simp only [gr, rk_inf_sup_sub (C.bot_le_top _), C.sum_sub fun X => rk (S ⊓ X)]; simp

theorem part_eq_jump : C.part i a = jump a fun p => rk (C.gr i (summand p)) := rfl

theorem part_nonneg (u) : 0 ≤ C.part i a u := sub_nonneg.2 (rk_mono (C.gr_mono i (summand_le fun _ => le_of_lt (α := ℝ))))

theorem sum_part : ∑ u ∈ univ.image a, C.part i a u = C.size i := by rw [part_eq_jump, sum_jump, gr_empty, gr_univ, size]

theorem sum_part_ge (w : ℝ) : ∑ u ∈ univ.image a with w ≤ u, C.part i a u = rk (C.gr i (summand {j | w ≤ a j})) - rk (C.bot i) := by
  rw [part_eq_jump, sum_jump_ge, gr_empty]

def joint (φ : Fin C.n → ℝ → ℝ) : ℝ := (∑ i, ∑ u ∈ univ.image a, C.part i a u * φ i u) / Fintype.card ι

theorem joint_mono {φ ψ : Fin C.n → ℝ → ℝ} (h : ∀ i u, φ i u ≤ ψ i u) : C.joint a φ ≤ C.joint a ψ := by
  unfold joint; gcongr; exacts [C.part_nonneg .., h ..]

theorem joint_add (φ ψ : Fin C.n → ℝ → ℝ) : C.joint a (fun i u => φ i u + ψ i u) = C.joint a φ + C.joint a ψ := by
  simp only [joint, mul_add, sum_add_distrib, add_div]

theorem joint_mul (c : ℝ) (φ : Fin C.n → ℝ → ℝ) : C.joint a (fun i u => c * φ i u) = c * C.joint a φ := by
  simp only [joint, mul_left_comm _ c, ← mul_sum, mul_div_assoc]

theorem joint_right (φ : ℝ → ℝ) : C.joint a (fun _ u => φ u) = (∑ j, φ (a j)) / Fintype.card ι := by
  classical
  have := sum_mul_jump a (fun _ => 1) φ
  have e (p : Set ι) : ∑ j with j ∈ p, (1 : ℝ) = ∑ i, (rk (C.gr i (summand p)) - rk (C.bot i)) := by
    rw [sum_rk_gr, rk_summand_eq, Set.ncard_eq_toFinset_card']; simp
  simp only [mul_one, e, jump, ← sum_sub_distrib, sub_sub_sub_cancel_right, mul_sum] at this
  rw [joint, sum_comm, ← this]; simp only [part, mul_comm]

theorem gap_sq_eq (Z) : C.gap Z ^ 2 = C.joint (fun j => (V j).cls.deg Z) fun i u => ((C.slope i).deg Z - u) ^ 2 :=
  Real.sq_sqrt <| div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (C.part_nonneg ..) (sq_nonneg _)) (Nat.cast_nonneg _)

variable [Nonempty ι]

theorem joint_left (φ : Cls ν → ℝ) : C.joint a (fun i _ => φ (C.slope i)) = C.g.mean φ := by simp only [joint, ← sum_mul, sum_part, mean_g]

theorem joint_M (Z) (φ : ℝ → ℝ) : C.joint (fun j => (V j).cls.deg Z) (fun _ u => φ u) = (chains K V).M.mean fun M => φ (M.deg Z) := by
  rw [joint_right, div_eq_inv_mul, mul_sum]; rfl

theorem joint_le_sqrt {φ ψ : Fin C.n → ℝ → ℝ} (h : ∀ i u, φ i u ^ 2 ≤ ψ i u) : C.joint a φ ≤ √(C.joint a ψ) := by
  have := C.joint_mono a (φ := fun i u => 2 * C.joint a φ * φ i u) (ψ := fun i u => ψ i u + C.joint a φ ^ 2) fun i u => by
    linarith [h i u, sq_nonneg (φ i u - C.joint a φ)]
  rw [joint_mul, joint_add, C.joint_right a fun _ => _] at this
  exact Real.le_sqrt_of_sq_le (by simp at this; linarith)

theorem tail_le (Z) {T : ℝ} (p : 0 < T) : C.g.mean (fun M => max (|M.deg Z| - T) 0 ^ 2) ≤
    2 * C.gap Z ^ 2 + 2 * (chains K V).M.mean (fun M => M.deg Z ^ 4) / T ^ 2 := by
  rw [← C.joint_left fun j => (V j).cls.deg Z, gap_sq_eq, ← C.joint_M Z (· ^ 4), mul_div_right_comm, ← joint_mul, ← joint_mul, ← joint_add]
  refine C.joint_mono _ fun i u => ?_
  generalize (C.slope i).deg Z = g
  have k : |u| - T ≤ u ^ 2 / T := by rw [le_div_iff₀ p]; nlinarith [sq_abs u, abs_nonneg u, sq_nonneg (|u| - T)]
  have : max (|g| - T) 0 ≤ |g - u| + u ^ 2 / T := max_le (by linarith [abs_sub_abs_le_abs_sub g u]) (by positivity)
  grw [this, add_sq_le, sq_abs]; exact le_of_eq (by ring)

def cross (Z : Cls ν) : ℝ := C.joint (fun j => (V j).cls.deg Z) fun i u => (C.slope i).deg Z * u

theorem gap_sq_add (Z) : C.gap Z ^ 2 + 2 * C.cross Z = C.g.form Z Z + (chains K V).M.form Z Z := by
  rw [gap_sq_eq, cross, Law.form, Law.form, ← C.joint_left fun j => (V j).cls.deg Z, ← C.joint_M Z fun u => u * u, ← joint_mul, ← joint_add, ← joint_add]
  congr! 3; ring

theorem le_mul_of_forall {x p q : ℝ} (a : 0 ≤ p) (b : 0 ≤ q) (h : ∀ c > 0, 2 * c * x ≤ p ^ 2 + c ^ 2 * q ^ 2) : x ≤ p * q :=
  le_mul_of_forall_lt₀ fun r k s l => by
    have u := a.trans_lt k; have v := b.trans_lt l
    refine le_of_mul_le_mul_left ((h (r / s) (by positivity)).trans ?_) (by positivity)
    grw [k.lt, l.lt]; exact le_of_eq (by field_simp; ring)

variable [Complete K]

omit [Nonempty ι] in
theorem gr_mem {S} (s : Algebraic V S) : C.gr i S ∈ between V (C.bot i) (C.top i) :=
  ⟨(s.inf (C.alg_top i)).sup (C.alg_bot i), C.bot_le_gr i S, C.gr_le_top i S⟩

omit [Nonempty ι] in
theorem le_sum_deg_gr {S} (s : Algebraic V S) (z : Z.Nonneg) : (cls V S).deg Z ≤ ∑ i, (cls V (C.gr i S) - cls V (C.bot i)).deg Z := by
  refine le_trans ?_ (sum_le_sum fun i _ => deg_inf_sub_le (C.alg_bot i) (C.alg_top i) (C.bot_le_top i) z s)
  rw [← deg_of_sum, C.sum_sub fun X => cls V (S ⊓ X)]; simp

theorem form_sub_cross_le (z : Z.Nonneg) (n : C.spread Z ≠ ⊤) (e : Fin C.n → ℝ) {c : ℝ} (p : 0 < c) :
    2 * c * ((chains K V).M.form Z Z - C.cross Z) ≤ C.σ₀ Z ^ 2 + c ^ 2 * C.joint (fun j => (V j).cls.deg Z) fun i u => (e i - u) ^ 2 := by
  classical
  rw [Law.form, ← C.joint_M Z fun u => u * u, joint_right, cross, σ₀_sq]
  set a := fun j => (V j).cls.deg Z
  let F (i p) := (cls V (C.gr i (summand p))).deg Z
  have h (i) := pair_le_spread (C.bot_le_top i) (ENNReal.sum_ne_top.1 n i (mem_univ i)) (univ.image a) (· - e i) (jump a (F i)) (C.part i a)
    (by simp [sum_jump, F, gr_empty, gr_univ, deg_of_sub]) (C.sum_part i a) (fun w u => by
      simpa only [le_sub_iff_add_le, sum_sub_distrib, ← mul_sum, sum_part_ge, sum_jump_ge, F, gr_empty, deg_of_sub]
        using le_gain z (C.gr_mem i (algebraic_summand {j | w + e i ≤ a j})) u) p
  have d (p : Set ι) : ∑ j with j ∈ p, a j = (cls V (summand p : Subsheaf K ν ι)).deg Z := by
    rw [← deg_of_sum, ← cls_summand (K := K)]; simp
  have k := sum_mul_jump_le a (F := fun p => ∑ j with j ∈ p, a j) (fun p => (d p).trans_le (C.le_sum_deg_gr (algebraic_summand p) z))
    (by simp only [gr_empty, deg_of_sub]; simp) (by simp only [gr_univ, ← deg_of_sum, C.sum_sub (cls V)]; simp [deg_of_sum, a])
  rw [sum_mul_jump a a fun u => u] at k
  simp only [jump, deg_of_sub, ← sum_sub_distrib, sub_sub_sub_cancel_right, mul_sum] at k
  simp only [joint, ← sub_div, ← mul_div_assoc, ← add_div]; gcongr ?_ / _
  grw [k, sum_comm, ← sum_sub_distrib, mul_sum, mul_sum, spread, ENNReal.toReal_sum (ENNReal.sum_ne_top.1 n), ← sum_add_distrib]
  refine sum_le_sum fun i _ => le_trans (le_of_eq ?_) ((h i).trans_eq (by simp only [sub_sq_comm (e i)]))
  have o : ∑ u ∈ univ.image a, e i * (jump a (F i) u - (C.slope i).deg Z * C.part i a u) = 0 := by
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_part, mul_comm _ (C.size i), size_mul_deg_slope, sum_jump]; simp [F, gr_empty, gr_univ, deg_of_sub]
  congr 1; rw [← sub_eq_zero, ← o, ← size, ← deg_slope, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by simp only [jump, F]; ring

theorem form_le_σ_sq (z : Z.Nonneg) (n : C.spread Z ≠ ⊤) : (chains K V).M.form Z Z ≤ C.σ Z ^ 2 := by
  linarith [C.form_sub_cross_le z n (fun i => (C.slope i).deg Z) one_pos, C.gap_sq_eq Z, C.gap_sq_add Z, C.σ_sq Z]

theorem gap_sq_le (z : Z.Nonneg) (n : C.spread Z ≠ ⊤) :
    C.gap Z ^ 2 ≤ C.g.form Z Z - (chains K V).M.form Z Z + 2 * C.σ₀ Z * √((chains K V).M.form Z Z) := by
  have p : 0 ≤ (chains K V).M.form Z Z := sum_nonneg fun i _ => mul_nonneg (Law.nonneg _ i) (mul_self_nonneg _)
  have := le_mul_of_forall (p := C.σ₀ Z) (Real.sqrt_nonneg _) (Real.sqrt_nonneg ((chains K V).M.form Z Z)) fun c q =>
    (C.form_sub_cross_le z n (fun _ => 0) q).trans_eq (by rw [Real.sq_sqrt p, joint_M]; simp [Law.form, sq])
  linarith [C.gap_sq_add Z]
