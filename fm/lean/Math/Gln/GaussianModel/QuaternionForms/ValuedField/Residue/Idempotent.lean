import Gln.GaussianModel.QuaternionForms.ValuedField.Splitting.Splittings

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {E E' : Type} [VField E] [VField E'] {β ι : Type*} [MulAction 𝔖 β] {z : β}
variable {a e f : E} {r : ℝ}
open Valued.Basic

namespace Valued.Residue

theorem rank_conj {e f : 𝒪 E} {u : (𝒪 E)ˣ} (h : e * u = u * f) : ‖(e : E)‖ = ‖(f : E)‖ := by
  have k := (𝒪.isUnit_iff_within.1 u.isUnit).unit
  rw [← rank_mul_unit k, ← 𝒪.coe_mul, h, 𝒪.coe_mul, rank_unit_mul k]

theorem rank_sum {e : ι → E} (o : OrthogonalIdempotents e) (S : Finset ι) : ‖∑ i ∈ S, e i‖ = ∑ i ∈ S, ‖e i‖ := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S m h =>
    rw [Finset.sum_cons, Finset.sum_cons, ← h]
    exact rank_add (o.idem i) o.isIdempotentElem_sum (o.mul_sum_of_notMem m)
      (by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun j l => o.ortho (ne_of_mem_of_not_mem l m))

end Valued.Residue
open Valued.Residue

theorem 𝒪.exists_conj_const {e : 𝒪 E} (i : e * e = e) :
    ∃ (u : (𝒪 E)ˣ) (c : Const E), c * c = c ∧ ‖c‖ = ‖(e : E)‖ ∧ e * u = u * 𝒪.ofConst E c := by
  have j : (e : E) * e = e := mod_cast i
  obtain ⟨b, g, c, h, w, m, k, q⟩ := exists_splits_const 0 (e : E)
  have p : e * b * e = (e : E) := (norm_sub_eq_zero_iff.1 (by rw [h.rank_rest, rks_idem j le_rfl, sub_self])).symm
  lift b to 𝒪 E using by simpa using h.inv
  lift g to 𝒪 E using w.le
  lift c to Const E using m
  replace p : e * b * e = e := mod_cast p
  replace q : e * b * g = g * ofConst E c := ext q
  obtain ⟨u, l⟩ := (IsUnit.of_mul_eq_one (a := 1 - e + e * b) (1 + e - e * b)
    (by linear_combination (norm := noncomm_ring) (p - i) * (1 - b))).mul (isUnit_iff_within.2 w)
  have : e * u = u * ofConst E c := by
    rw [l]; linear_combination (norm := noncomm_ring) (1 - e + e * b) * q + (i * (b + b - 1) - p * b) * g
  exact ⟨u, c, mod_cast k, (rank_conj this).symm, this⟩

theorem 𝒪.exists_conj {e f : 𝒪 E} (i : e * e = e) (j : f * f = f) (l : ‖(e : E)‖ = ‖(f : E)‖) : ∃ u : (𝒪 E)ˣ, e * u = u * f := by
  obtain ⟨u, c, i, p, h⟩ := exists_conj_const i
  obtain ⟨w, d, j, q, k⟩ := exists_conj_const j
  obtain ⟨_, ⟨g, rfl⟩, m⟩ := exists_conjugate i j (by rw [p, q, l])
  exact ⟨u * g.map (ofConst E : Const E →* 𝒪 E) * w⁻¹,
    (((SemiconjBy.mul_left h.symm (SemiconjBy.map m.symm (ofConst E))).mul_left (SemiconjBy.units_inv_symm_left k.symm)).eq).symm⟩

theorem exists_isometry_conj (i : e * e = e) (j : f * f = f) (h : 0 ≤ v e) (k : 0 ≤ v f) (l : ‖e‖ = ‖f‖) : ∃ u, Within 0 0 u ∧ e * u = u * f :=
  let ⟨u, q⟩ := 𝒪.exists_conj (e := .mk e h) (f := .mk f k) (𝒪.ext i) (𝒪.ext j) l
  ⟨_, 𝒪.isUnit_iff_within.1 u.isUnit, congrArg 𝒪.val q⟩

theorem Valued.Residue.exists_part_const (j : f * f = f) (k : f ∈ consts E) (p : 0 ≤ r) (l : r ≤ ‖f‖) :
    ∃ e ∈ consts E, e * e = e ∧ f * e = e ∧ e * f = e ∧ ‖e‖ = r := by
  lift f to Const E using k
  obtain ⟨e, h⟩ := exists_part (f := f) (mod_cast j) p l
  exact ⟨e, e.mem, mod_cast h⟩

theorem exists_part_int (j : f * f = f) (k : 0 ≤ v f) (p : 0 ≤ r) (l : r ≤ ‖f‖) : ∃ e, 0 ≤ v e ∧ e * e = e ∧ f * e = e ∧ e * f = e ∧ ‖e‖ = r := by
  obtain ⟨c, m, i, -, -, q⟩ := exists_part_const (mul_one (1 : E)) (one_mem _) (norm_nonneg f) (by simp [GaussianFoundations.Laurent.rank_le_one])
  obtain ⟨e, n, ee, ce, ec, rfl⟩ := exists_part_const i m p (q ▸ l)
  obtain ⟨u, w, h⟩ := exists_isometry_conj j i k (v_const_nonneg m) q.symm
  obtain ⟨x, ux, xu, vx⟩ := exists_int_inv w
  obtain rfl : f = u * c * x := by rw [← h, assoc ux, mul_one]
  refine ⟨u * e * x, le_v_mid w.le (v_const_nonneg n) vx, ?_⟩
  simp [← mul_assoc, assoc xu, assoc ee, assoc ce, assoc ec, rank_mul_unit (.of_mul_eq_one u xu), rank_unit_mul w.unit]

theorem exists_factor_int (j : f * f = f) (k : 0 ≤ v f) (l : ‖f‖ ≤ rks 0 a) : ∃ x y, 0 ≤ v x ∧ 0 ≤ v y ∧ x * a * y = f := by
  obtain ⟨b, h⟩ := exists_splits 0 a
  obtain ⟨e, ve, i, p, -, q⟩ := exists_part_int h.idem_left h.left (norm_nonneg f) (h.rank_left ▸ l)
  obtain ⟨u, w, c⟩ := exists_isometry_conj i j ve k q
  obtain ⟨x, -, xu, vx⟩ := exists_int_inv w
  exact ⟨x, b * e * u, vx, le_v_mid (by simpa using h.inv) ve w.le, by linear_combination (norm := noncomm_ring) x * p * u + x * c + xu * f⟩

theorem Valued.Residue.exists_conj_complete [Fintype ι] {e f : ι → 𝒪 E} (o : CompleteOrthogonalIdempotents e) (o' : OrthogonalIdempotents f)
    (l : ∀ i, ‖(e i : E)‖ = ‖(f i : E)‖) : ∃ u : (𝒪 E)ˣ, ∀ i, e i * u = u * f i := by
  classical
  choose u h using fun i => 𝒪.exists_conj (o.idem i) (o'.idem i) (l i)
  have p i : e i * ∑ j, u j * f j = u i * f i := by simp [← h, Finset.mul_sum, ← mul_assoc, o.mul_eq]
  have q i : (∑ j, u j * f j) * f i = u i * f i := by simp [Finset.sum_mul, mul_assoc, o'.mul_eq]
  obtain ⟨w, k⟩ := IsUnit.of_mul_eq_one (a := ∑ j, u j * f j) (∑ j, f j * ↑(u j)⁻¹) (by
    simp only [Finset.mul_sum, ← mul_assoc, q]; simpa [← h] using o.complete)
  exact ⟨w, fun i => by rw [k, p, q]⟩

theorem 𝒪.exists_conj_family [Fintype ι] {e f : ι → 𝒪 E} (o : OrthogonalIdempotents e) (o' : OrthogonalIdempotents f)
    (l : ∀ i, ‖(e i : E)‖ = ‖(f i : E)‖) : ∃ u : (𝒪 E)ˣ, ∀ i, e i * u = u * f i := by
  have k {e : ι → 𝒪 E} (o : OrthogonalIdempotents e) : ‖((1 - ∑ i, e i : 𝒪 E) : E)‖ = 1 - ∑ i, ‖(e i : E)‖ := by
    have o := o.map (incl E).toRingHom
    rw [← incl_apply, map_sub, map_sum, map_one]
    exact (rank_one_sub o.isIdempotentElem_sum).trans (congrArg _ (rank_sum o _))
  obtain ⟨u, h⟩ := exists_conj_complete (.option o) (CompleteOrthogonalIdempotents.option o').toOrthogonalIdempotents
    (Option.rec ((k o).trans (.trans (by simp [l]) (k o').symm)) l)
  exact ⟨u, fun i => h (some i)⟩

namespace Valued.Residue
variable {b c : E} {s : ℝ}

theorem exists_splits_rest (h : Splits s a b) (r : ℝ) : ∃ c, Splits r (a - a * b * a) c ∧ b * a * c = 0 ∧ c * a * b = 0 := by
  obtain ⟨c, k⟩ := exists_splits r (a - a * b * a)
  have p : (1 - a * b) * (a - a * b * a) = a - a * b * a := by simp [mul_sub, sub_mul, ← mul_assoc, assoc₃ h.quasi]
  have q : (a - a * b * a) * (1 - b * a) = a - a * b * a := by simp [mul_sub, sub_mul, ← mul_assoc, assoc₃ h.quasi]
  refine ⟨(1 - b * a) * c * (1 - a * b), ?_, by simp [mul_sub, sub_mul, ← mul_assoc, h.quasi, assoc₃ h.quasi]⟩
  generalize a - a * b * a = x at k p q
  have w : x * ((1 - b * a) * c * (1 - a * b)) * x = x * c * x := by simp only [← mul_assoc, q, assoc p]
  refine ⟨by simp only [← mul_assoc, assoc p, assoc q, assoc₃ k.quasi], ?_, ?_, le_v_mid (int_one_sub h.right) k.inv (int_one_sub h.left),
    w ▸ k.rest, w ▸ k.null⟩
  · simpa only [← mul_assoc, q] using v_mul_nonneg k.left (int_one_sub h.left)
  · simpa only [mul_assoc, p] using v_mul_nonneg (int_one_sub h.right) k.right

theorem exists_splits_above (h : Splits s a b) (l : s ≤ r) :
    ∃ c, Splits r a c ∧ b * a * c = b ∧ c * a * b = b ∧ dist b c = rks r a - rks s a := by
  obtain ⟨c, k, p, q⟩ := exists_splits_rest h r
  have p' : (a - a * b * a) * c = a * c := by simp [sub_mul, assoc₃ p]
  have q' : c * (a - a * b * a) = c * a := by simp [mul_sub, ← mul_assoc, q]
  have i : c * a * c = c := q' ▸ k.quasi
  have w : a - a * (b + c) * a = a - a * b * a - (a - a * b * a) * c * (a - a * b * a) := by rw [p', assoc q']; noncomm_ring
  refine ⟨b + c, ⟨by simp [mul_add, add_mul, p, q, i, h.quasi], ?_, ?_, le_v_add (le_v_of_le h.inv (neg_le_neg l)) k.inv, w ▸ k.rest, w ▸ k.null⟩,
    by simp [mul_add, add_mul, p, q, h.quasi, k.rank, h.rks_rest, l]⟩
  · rw [mul_add, ← p']; exact le_v_add h.left k.left
  · rw [add_mul, ← q']; exact le_v_add h.right k.right

end Valued.Residue

theorem exists_quasi_int (a : E) : ∃ b, a * b * a = a ∧ b * a * b = b ∧ 0 ≤ v (a * b) ∧ 0 ≤ v (b * a) := by
  obtain ⟨b₀, h₀⟩ := exists_splits 0 a
  choose! F h _ _ d using fun (n : ℕ) b (h : Splits n a b) => exists_splits_above h (lt_add_one _).le
  let b : ℕ → E := Nat.rec b₀ F
  have k (n : ℕ) : Splits n a (b n) := by
    induction n with
    | zero => simpa using! h₀
    | succ n i => simpa using! h n _ i
  have d n : dist (b n) (b (n + 1)) = rks (n + 1 : ℕ) a - rks n a := by simpa using! d n _ (k n)
  obtain ⟨c, t⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist (f := b) <| summable_of_sum_range_le (c := 1) (by simp) fun n => by
    simp only [Nat.succ_eq_add_one, d, Finset.sum_range_sub fun n : ℕ => rks n a]
    exact (sub_le_self _ (rks_nonneg ..)).trans (rks_le_one ..)
  refine ⟨c, tendsto_nhds_unique ((t.const_mul a).mul_const a) (tendsto_iff_norm_sub_tendsto_zero.2 ?_),
    tendsto_nhds_unique ((t.mul_const a).mul t) (t.congr fun n => (k n).quasi.symm),
    (isClosed_le_v 0).mem_of_tendsto (t.const_mul a) (.of_forall fun n => (k n).left),
    (isClosed_le_v 0).mem_of_tendsto (t.mul_const a) (.of_forall fun n => (k n).right)⟩
  simpa [norm_sub_rev _ a, (k _).rank_rest] using ((tendsto_rks_atTop a).comp tendsto_natCast_atTop_atTop).const_sub ‖a‖

theorem exists_quasi_int_apart (h : a ⫫ z) : ∃ b, a * b * a = a ∧ b * a * b = b ∧ 0 ≤ v (a * b) ∧ 0 ≤ v (b * a) ∧ b ⫫ z := by
  obtain ⟨b, p⟩ := exists_quasi_int a
  obtain ⟨g, i, k⟩ := h.exists_copy b
  exact ⟨g • b, by rw [← i]; simp only [← smul_mul', v_smul, p, k, and_self]⟩

theorem exists_idem_image (a : E) : ∃ e, 0 ≤ v e ∧ e * e = e ∧ e * a = a ∧ a ∣ e ∧ ‖e‖ = ‖a‖ :=
  let ⟨b, q, _, h, _⟩ := exists_quasi_int a; ⟨a * b, h, by rw [← mul_assoc, q], q, ⟨b, rfl⟩, rank_mul_quasi q⟩

theorem isClosed_divides (a : E) : IsClosed {b | a ∣ᵥ b} := by
  obtain ⟨c, q, -, -, h⟩ := exists_quasi_int a
  have : {b | a ∣ᵥ b} = {b | 0 ≤ v (c * b) ∧ b = a * (c * b)} := Set.ext fun b =>
    ⟨fun ⟨x, p, e⟩ => by simpa [e, ← mul_assoc, q] using v_mul_nonneg h p, fun k => ⟨_, k⟩⟩
  exact this ▸ ((isClosed_le_v 0).preimage (continuous_const_mul c)).inter (isClosed_eq continuous_id (by fun_prop))

end QuaternionForms
