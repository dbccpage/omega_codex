import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorCalculus
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.FactorExchanges.SaturatedExchanges
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Denominators

namespace SteinbergRankThree.Bundles

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Equiv Lin.Sub
open GaussianFoundations.Laurent (Op)

variable {K F : Lin} [Tensor K] [ValuedField K] [Tensor F] [Datum] [SaturatedField K] {e : Bop K} {r : ℝ}

theorem exists_swap (g : Perm Site) {R : Set Site} (c : R.Countable) (f : ∀ s ∈ R, g s = s) (A : Finset (Bop K)) :
    ∃ θ : (Bop K)ˣ, θ.1.On Rᶜ ∧ ∀ a ∈ A, θ * a = g • a * θ :=
  let ⟨θ, _, _, o, h⟩ := exists_integral_swap c f fun a : A => a.1
  ⟨θ, o, fun a m => h ⟨a, m⟩⟩

omit [SaturatedField K] [Datum] in
@[simp] theorem range_asOp (a : Bop K) : (asOp a).range = a.val.range := by
  ext; rw [Op.range, mem_map_snd]; simp

theorem exists_idempotent_part_of_rank_le (i : e * e = e) (p : 0 ≤ r) (l : r ≤ e.rank) :
    ∃ f : Bop K, f * f = f ∧ e * f = f ∧ f.rank = r ∧ f.lattice = lat f.val.range := by
  obtain ⟨x, -, k, -, rfl⟩ := Laurent.exists_part (f := asOp e) (by rw [← map_mul, i]) p (by simpa)
  obtain ⟨f, s, t, h⟩ := Lam.exists_projection x.range
  refine ⟨f, h f s.le, asOp_inj.1 (Op.ext fun v => ?_), congrArg rk s, s ▸ t⟩
  obtain ⟨w, q⟩ := Op.mem_range.1 (((range_asOp f).trans s).le (x := fun _ => asOp f v) (Op.mem_range.2 ⟨v, rfl⟩))
  rw [map_mul, Op.mul_apply, ← q, ← Op.mul_apply, k]

theorem exists_factor_through_idempotent (i : e * e = e) {a : Bop K} (l : a.rank ≤ e.rank) : ∃ b c, b * e * c = a := by
  obtain ⟨f, j, k, r, t⟩ := exists_idempotent_part_of_rank_le i a.rank_nonneg l
  obtain ⟨u, -, h⟩ := exists_act_lat (core_eq_bot a.lattice_within) (A := f.val.range) (by rwa [a.span_lattice])
  rw [← t, Bop.lattice, ← act_comp] at h
  let b := Bop.mk (u * f.val) (a.exists_divisible.imp fun _ => h.trans_le)
  obtain ⟨c, -, q⟩ := (Bop.lattice_le_iff (b := b)).1 h.ge
  have : b * f = b := Bop.ext (by rw [map_mul, Bop.val_mk, mul_assoc, ← map_mul, j])
  exact ⟨b, f * c, by rw [← mul_assoc, mul_assoc b, k, this, ← q]⟩

theorem norm_le_rank (κ : Bop K →+* Op F) (a : Bop K) : ‖κ a‖ ≤ a.rank := by
  have mono {a e : Bop K} (i : e * e = e) (l : a.rank ≤ e.rank) : ‖κ a‖ ≤ ‖κ e‖ := by
    obtain ⟨b, c, rfl⟩ := exists_factor_through_idempotent i l
    rw [map_mul]; refine (rk_mono Op.range_mul_le).trans ?_
    simpa only [Op.rk_ker, Op.rk_range, sub_le_sub_iff_left] using rk_mono (show (κ e).ker ≤ (κ (b * e)).ker from fun _ => by simp +contextual)
  have split {e : Bop K} {r} (i : e * e = e) (p : 0 ≤ r) (l : r ≤ e.rank) :
      ∃ a b : Bop K, a * a = a ∧ b * b = b ∧ a.rank = r ∧ e.rank = a.rank + b.rank ∧ ‖κ e‖ = ‖κ a‖ + ‖κ b‖ := by
    obtain ⟨f, j, k, rfl, -⟩ := exists_idempotent_part_of_rank_le i p l
    have t : f * e * f = f := by rw [mul_assoc, k, j]
    have s : f * e * e = f * e := by rw [mul_assoc, i]
    obtain ⟨a, b, x, y, p, q, r, rfl⟩ : ∃ a b, a * a = a ∧ b * b = b ∧ a * b = 0 ∧ b * a = 0 ∧ Bop.rank a = f.rank ∧ a + b = e := by
      refine ⟨f * e, e - f * e, ?_, ?_, ?_, ?_, (f.rank_mul_le_left e).antisymm (by simpa [t] using (f * e).rank_mul_le_left f), ?_⟩ <;>
        simp [mul_sub, sub_mul, ← mul_assoc, i, k, s, t]
    refine ⟨a, b, x, y, r, Bop.rank_add_of_orthogonal x y p q, ?_⟩
    apply_fun κ at x y p q; simp only [map_mul, map_zero] at x y p q
    have : (κ a).range ⊓ (κ b).range = ⊥ := bot_unique fun v ⟨a, b⟩ => Laurent.unit_fun_eq.2 <| by
      rw [← (Op.mem_range_idem x).1 a, ← (Op.mem_range_idem y).1 b, ← Op.mul_apply, p]; rfl
    simpa [this, ← Op.range_add x y p q] using rk_sup_add_inf (κ a).range (κ b).range
  have one : ‖κ 1‖ = 1 := by simp [← Op.rk_range]
  have same {a b : Bop K} (i : a * a = a) (j : b * b = b) (h : a.rank = b.rank) := (mono j h.le).antisymm (mono i h.ge)
  have small (n : ℕ) : ∀ e : Bop K, e * e = e → |‖κ e‖ - e.rank| ≤ (1 / 2) ^ n := by
    induction n with intro e i
    | zero => exact abs_sub_le_of_nonneg_of_le (rk_nonneg _) (by simpa using rk_le_one (κ e).range) e.rank_nonneg (by simpa using e.rank_le_one)
    | succ n h =>
    wlog l : e.rank ≤ 1 / 2 generalizing e
    · obtain ⟨a, b, x, y, r, s, t⟩ := split (mul_one 1) e.rank_nonneg (by simpa using e.rank_le_one)
      have := this b y; have := same x i r; rw [Bop.rank_one] at s; grind
    obtain ⟨f, -, j, -, q, -⟩ := split (r := 2 * e.rank) (mul_one 1) (by simpa using e.rank_nonneg) (by rw [Bop.rank_one]; linarith)
    obtain ⟨a, b, x, y, r, s, t⟩ := split j e.rank_nonneg (by linarith [e.rank_nonneg])
    have := abs_le.1 (h f j); have := same x i r; have := same y i (by linarith)
    rw [pow_succ, abs_le]; constructor <;> linarith
  obtain ⟨e, -, i, q⟩ := Bop.exists_proj a.val.range
  have q : e.rank = a.rank := congrArg rk q
  have := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) one_half_lt_one) (small · e i)
  linarith [mono i q.ge, le_of_abs_le this]

theorem exists_fEmb [Complete F] (κ : Bop K →+* Op F) (h : ∀ (g : Perm Site) a, κ (g • a) = g • κ a) :
    ∃ j : SitedFieldEmbedding K F, ∀ a, j (Bop.val a).graph = (κ a).graph := by
  simpa using exists_fEmb_of_dense denseRange_asOp (b := κ) (by simpa using norm_le_rank κ) fun g a => ⟨g • a, by simp [h]⟩

end SteinbergRankThree.Bundles
