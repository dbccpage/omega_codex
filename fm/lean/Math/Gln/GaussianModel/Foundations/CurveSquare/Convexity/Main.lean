import Gln.GaussianModel.Foundations.CurveSquare.Convexity.Sum
import Gln.GaussianModel.Foundations.CurveSquare.Convexity.Convolution
import Gln.GaussianModel.Foundations.CurveSquare.Energy

namespace GaussianFoundations.Rules.Square
open Filter Topology MeasureTheory Function GaussianFoundations.Flow GaussianFoundations.Rules.Convex
open scoped Pointwise
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {ρ φ ψ : Z → ℝ} {a c c' t : ℝ}

theorem Below.mono (h : C.Below ψ a c) (l : c ≤ c') : C.Below ψ a c' := ⟨h.1, fun a' p => (h.2 a' p).trans l⟩
theorem Fin.below (h : C.Fin ψ) (p : 0 ≤ a) : C.Below ψ a (C.E ψ) := ⟨h.1, fun _ => h.defect_le p⟩

variable [C.Wide]

theorem fin_of_below (h : ∀ a > 0, C.Below ψ a c) : C.Fin ψ ∧ C.E ψ ≤ c :=
  fin_of_defect (h 1 one_pos).1 fun a p a' p' =>
    have h := h (a + 1) (by positivity)
    (defect_mono h.1 p p' (by simp) le_rfl).trans (h.2 a' p')

theorem Below.smul (h : C.Below ψ a c) (p : 0 < t) : C.Below (t • ψ) (t * a) (t ^ 2 * c) :=
  ⟨h.1.smul p.le, fun a' _ => by rw [← mul_div_cancel₀ a' p.ne', defect_smul h.1 p]; gcongr; exact h.2 _ (by positivity)⟩

theorem Below.shift (h : C.Below ψ a c) (u : Z) : C.Below (Z.shift u ψ) a (Z.exp u * c) :=
  have p := Z.exp_pos u
  ⟨h.1.shift u, fun a' _ => by rw [← mul_div_cancel₀ a' p.ne', defect_shift h.1]; gcongr; exact h.2 _ (by positivity)⟩

theorem Below.of_approx {K : Set Z} (k : IsCompact K) (o : IsOpenProfile ψ) (h : ∀ ε > 0, ∃ φ, C.Below φ a c ∧ support φ ⊆ K ∧ Z.dist₁ φ ψ ≤ ε) :
    C.Below ψ a c := by
  choose f b s d using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have t := squeeze_zero (fun _ => dist₁_nonneg) d tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨o, fun a' p => defect_le_of_tendsto o (.of_forall fun n => ⟨(b n).1, (b n).2 a' p⟩) t
    (tendsto_comass k o.profile (.of_forall fun n => ⟨(b n).1.profile, s n⟩) t)⟩

variable (C) in
theorem convex_below (p : 0 < a) (c : ℝ) : Convex ℝ {ψ | C.Below ψ a c} := by
  intro φ h ψ h' s t hs ht e
  have k (n : ℕ) : ∀ k : ℕ, k ≤ 2 ^ n → C.Below (φ + (k / 2 ^ n : ℝ) • (ψ - φ)) a c := by
    induction n with
    | zero => rintro (_ | _ | k) l <;> simp_all
    | succ n ih =>
      intro k l
      obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i ≤ 2 ^ n ∧ j ≤ 2 ^ n ∧ i + j = k := ⟨k / 2, k - k / 2, by omega⟩
      convert ((ih i hi).add (ih j hj) p).smul one_half_pos using 1
      exacts [by push_cast; module, by ring, by ring]
  refine Below.of_approx (IsCompact.union h.1.4 h'.1.4) ((h.1.smul hs).add (h'.1.smul ht)) fun ε hε => ?_
  have := ((((tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).sub_const t).abs.mul_const (Z.dist₁ ψ φ))
  obtain ⟨n, hn⟩ := (this.eventually_le_const (u := ε) (by simpa)).exists
  refine ⟨_, k n ⌊t * 2 ^ n⌋₊ (Nat.floor_le_of_le (by simp; linarith)), support_subset_iff'.2 fun σ m => ?_, le_of_eq_of_le ?_ hn⟩
  · simp [image_eq_zero_of_notMem_tsupport (mt Or.inl m), image_eq_zero_of_notMem_tsupport (mt Or.inr m)]
  · simp only [dist₁, ← integral_const_mul, ← abs_mul, eq_sub_of_add_eq e]
    congr; ext σ; congr 1; simp; ring

instance subadditive : C.Subadditive where
  out {φ ψ} h h' := by
    have unit {ψ s} (h : C.Fin ψ) (l : √(C.E ψ) < s) : 0 < s ∧ ∀ a > 0, C.Below (s⁻¹ • ψ) a 1 := by
      have p := (Real.sqrt_nonneg _).trans_lt l
      obtain ⟨f, e⟩ := h.smul (inv_pos.2 p).le
      exact ⟨p, fun a q => (f.below q.le).mono (by rw [e, inv_pow]; exact inv_mul_le_one_of_le₀ (Real.lt_sq_of_sqrt_lt l).le (sq_nonneg s))⟩
    have k {s t} (l : √(C.E φ) < s) (l' : √(C.E ψ) < t) : C.Fin (φ + ψ) ∧ √(C.E (φ + ψ)) ≤ s + t := by
      obtain ⟨p, x⟩ := unit h l; obtain ⟨q, y⟩ := unit h' l'
      obtain ⟨f, e⟩ := fin_of_below fun a r => C.convex_below r 1 (x a r) (y a r)
        (by positivity : 0 ≤ s / (s + t)) (by positivity : 0 ≤ t / (s + t)) (by field_simp)
      replace f := f.smul (add_pos p q).le
      rw [show (s + t) • ((s / (s + t)) • s⁻¹ • φ + (t / (s + t)) • t⁻¹ • ψ) = φ + ψ by match_scalars <;> field_simp] at f
      exact ⟨f.1, Real.sqrt_le_iff.2 ⟨by positivity, f.2.trans_le (mul_le_of_le_one_right (sq_nonneg _) e)⟩⟩
    exact ⟨(k (lt_add_one _) (lt_add_one _)).1, le_add_of_forall_lt fun s l t l' => (k l l').2⟩

theorem below_conv (o : IsOpenProfile ψ) (r : IsOpenProfile ρ) (one : mass ρ = 1) (p : 0 < a) (h : ∀ z ∈ tsupport ρ, C.Below (Z.shift z ψ) a c) :
    C.Below (conv ψ ρ) a c := by
  refine .of_approx (IsCompact.mul o.4 r.4) (isOpen_conv o r.profile) fun ε hε => ?_
  obtain ⟨δ, hδ, near⟩ := conv_near o.profile hε
  let S := {φ | C.Below φ a c} ∩ {φ | support φ ⊆ tsupport ψ * tsupport ρ}
  have convex : Convex ℝ S := (C.convex_below p c).inter fun φ h χ h' s t _ _ _ =>
    (support_add ..).trans (Set.union_subset ((support_const_smul_subset s φ).trans h) ((support_const_smul_subset t χ).trans h'))
  have mem z (m : z ∈ tsupport ρ) : Z.shift z ψ ∈ S := ⟨h z m, fun σ n => ⟨_, subset_tsupport ψ n, z, m, inv_mul_cancel_right σ z⟩⟩
  suffices ∃ φ ∈ S, Z.dist₁ (conv ψ ρ) (mass ρ • φ) ≤ ε * mass ρ from this.imp fun φ k => ⟨k.1.1, k.1.2, by simpa [one, dist₁_comm] using k.2⟩
  refine thin_induction r hδ (fun ρ => ∃ φ ∈ S, Z.dist₁ (conv ψ ρ) (mass ρ • φ) ≤ ε * mass ρ) ?_ fun α β z m q thin ⟨φ, s, d⟩ => ?_
  · obtain ⟨z, n⟩ := exists_ne_zero_of_integral_ne_zero (one.trans_ne one_ne_zero)
    exact ⟨_, mem z (subset_tsupport _ n), by simp [dist₁, conv]⟩
  obtain ⟨χ, s', e⟩ := convex.exists_mem_add_smul_eq s (mem z m) (mass_nonneg q) (mass_nonneg thin.1)
  have := dist₁_sum_le .univ (f := ![conv ψ α, conv ψ β]) (g := ![mass α • φ, mass β • Z.shift z ψ])
    (_root_.Fin.forall_fin_two.2 ⟨(isOpen_conv o q).profile.2, (isOpen_conv o thin.1).profile.2⟩)
    (_root_.Fin.forall_fin_two.2 ⟨s.1.1.profile.2.smul (mass α), (o.profile.shift z).2.smul (mass β)⟩)
  refine ⟨χ, s', ?_⟩
  rw [mass_add q thin.1, e, conv_add o q thin.1, mul_add]
  exact le_trans (by simpa using this) (add_le_add d (near z β thin.1 fun _ => thin.3))

theorem Fin.conv_open (f : C.Fin ψ) (r : IsOpenProfile ρ) : C.Fin (conv ψ ρ) := by
  obtain e | p := (mass_nonneg r.profile).eq_or_lt'
  · convert Fin.zero (C := C)
    exact funext fun z => integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg r.1 r.profile.2).1 e).mono fun y e => by simp [e])
  obtain ⟨m, hm⟩ := r.4.bddAbove_image Z.continuous_exp.continuousOn
  have k := fin_of_below fun a q => below_conv f.1 (r.smul (inv_pos.2 p).le) (by simp [p.ne']) q fun z s =>
    ((f.below q.le).shift z).mono (mul_le_mul_of_nonneg_right (hm ⟨z, closure_mono (support_const_smul_subset _ ρ) s, rfl⟩) f.nonneg)
  simpa [conv_smul, p.ne'] using (k.1.smul p.le).1

instance oneWidth [C.Flat] : C.OneWidth where
  out {ψ a c} o p h := by
    have ball := isCompact_closedBall (1 : Z) 1
    obtain ⟨m, hm⟩ := ball.bddAbove_image (Z.continuous_exp.mul_const c).continuousOn
    refine (fin_of_below (c := m) fun b q => .of_approx (IsCompact.mul o.4 ball) o fun ε hε => ?_).1
    obtain ⟨δ, hδ, near⟩ := conv_near o.profile hε
    obtain ⟨χ, fin, one, small⟩ : ∃ χ, C.Fin χ ∧ mass χ = 1 ∧ ∀ σ, χ σ ≠ 0 → dist σ 1 ≤ δ ∧ dist σ 1 ≤ 1 := by
      obtain ⟨χ, bump, pr, co, s, one, near⟩ := C.exists_bump (lt_min hδ one_pos)
      have p := mass_pos pr co one
      exact ⟨(mass χ)⁻¹ • χ, by simpa using (Elementary.bump 1 bump pr co s (inv_pos.2 p)).fin, by simp [p.ne'],
        fun σ n => le_min_iff.1 (near σ (right_ne_zero_of_mul n))⟩
    have s : support χ ⊆ Metric.closedBall 1 1 := fun σ n => (small σ n).2
    have f : C.Fin (conv ψ χ) := by simpa [adj_conv] using (fin.adj.conv_open o.adj).adj
    have k := below_conv o fin.1 one p fun z n => (Below.shift ⟨o, h⟩ z).mono (hm ⟨z, closure_minimal s ball.isClosed n, rfl⟩)
    exact ⟨_, (f.below q.le).mono (le_of_tendsto (Flat.out f p) ((eventually_ge_atTop 0).mono k.2)), support_conv.trans (Set.mul_subset_mul_left s),
      by simpa [one] using near 1 χ fin.profile fun σ n => (small σ n).1⟩

end GaussianFoundations.Rules.Square
