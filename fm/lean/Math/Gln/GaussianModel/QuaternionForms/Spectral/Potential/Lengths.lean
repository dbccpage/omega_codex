import Gln.GaussianModel.QuaternionForms.Spectral.Potential.Continuous
import Gln.GaussianModel.QuaternionForms.ValuedField.Row.Results
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {R R' : Type} [NRing R] [NRing R'] {K K' : Set (Pt R)} {x : Pt R} {a : R} {s c ε : ℝ} {α : Type*} {μ ν : Measure (Pt R)}
  {u w : Pt R → ℝ}

protected theorem IsContinuousPotential.len (h : ∀ x ∈ K, Within 0 s (x a)) : IsContinuousPotential K fun x => (x.len a).toReal :=
  (IsContinuousPotential.lenTo s a).congr fun x m => by simp only [← Pt.len_hom, len_eq_lenTo ((h x m).rks_eq_one le_rfl)]; simp

namespace Potential

def Doubly (K : Set (Pt R)) (a : R) : Prop := ∃ C, ∀ x ∈ K, Within 0 C (x a)

theorem isPow_pt {n b} (p : IsPow a n b) (x : Pt R) : IsPow (x a) n (x b) := p.map ((𝒪.incl _).comp x.hom)

theorem len_eq (h : Within 0 s (x a)) : x.len a = .ofReal (x.lenTo s a) := by
  rw [← Pt.len_hom, len_eq_lenTo (h.rks_eq_one le_rfl), Pt.lenTo_hom]

theorem Doubly.eventually (h : Doubly K a) : ∀ᶠ C in atTop, ∀ x ∈ K, Within 0 C (x a) :=
  let ⟨C, h⟩ := h; (eventually_ge_atTop C).mono fun _ l x m => (h x m).mono le_rfl l

variable [HasConst R]

theorem exists_row (a b : R) : ∃ d, ∀ x : Pt R, IsRow (x a) (x b) (x d) := by
  obtain ⟨k, _, c, h⟩ := HasConst.out (R := R)
  obtain ⟨γ, -, -, e⟩ := h.exists_row (a := a) (b := b) (z := (1 : R)) one_apart.symm one_apart.symm
  exact ⟨_, fun x => e _ x.hom⟩

theorem exists_mul (a : R) (p : 0 ≤ c) : ∃ b, (∀ K, Doubly K a → Doubly K b) ∧ ∀ x : Pt R, x.len b = .ofReal c * x.len a := by
  obtain ⟨k, _, j, -⟩ := HasConst.out (R := R)
  obtain ⟨n, l⟩ := exists_nat_gt c
  have pos := p.trans_lt l
  obtain ⟨e, ⟨i, r⟩, q⟩ := (one_apart (A := R) (z := a ^ n)).exists_fresh
    (exists_idempotent (R := k) (div_nonneg p pos.le) ((div_le_one pos).2 l.le)) fun g _ e h => by simpa [← smul_mul'] using h
  have i (x : Pt R) : x (j e) * x (j e) = x (j e) := by simp [← 𝒪.coe_mul, ← map_mul, i]
  have q (x : Pt R) : x (j e) ⫫ x (a ^ n) := (𝒪.coe_apart (x.hom.apart (𝒪.coe_apart (x.hom.apart (j.apart q))).symm)).symm
  have r (x : Pt R) : ‖x (j e)‖ = c / n := ((x.hom.comp j).rank_coe_map e).trans r
  have val (x : Pt R) : x (j e * a ^ n + (1 - j e)) = x (j e) * x (a ^ n) + (1 - x (j e)) * 1 := by simp
  refine ⟨j e * a ^ n + (1 - j e), fun K ⟨C, h⟩ => ⟨n * C, fun x m => ?_⟩, fun x => ?_⟩
  · have w : Within 0 (n * C) (x (a ^ n)) := by simpa using (h x m).pow n
    exact val x ▸ within_mix (i x) (𝒪.v_nonneg _) (q x) one_apart.symm w (within_one.mono le_rfl w.le_bound)
  · rw [← Pt.len_hom, val, len_mix (i x) (𝒪.v_nonneg _) (q x) one_apart.symm, r, len_one, mul_zero, add_zero]
    simp only [map_pow, 𝒪.coe_pow]
    rw [len_pow (𝒪.v_nonneg _), Pt.len_hom, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' pos.le, div_mul_cancel₀ _ pos.ne']

theorem exists_min (a b : R) (q : 0 ≤ s) (p : 0 < ε) : ∃ d, (∀ K, Doubly K b → Doubly K d) ∧
    ∀ x : Pt R, x.len d ≤ min (x.len a) (x.len b) ∧ min (.ofReal (x.lenTo s a)) (.ofReal (x.lenTo s b)) ≤ x.len d + .ofReal ε := by
  obtain ⟨n, l⟩ := exists_nat_gt ((2 * s / ε) ^ 2)
  have pos : (0 : ℝ) < n := (sq_nonneg _).trans_lt l
  have l : 2 * s * √n ≤ n * ε := by
    grw [(div_le_iff₀ p).1 (Real.le_sqrt_of_sq_le l.le), mul_right_comm, Real.mul_self_sqrt pos.le]
  obtain ⟨a', pa, -⟩ := exists_isPow a n a
  obtain ⟨b', pb, -⟩ := exists_isPow b n a
  obtain ⟨d, r⟩ := exists_row a' b'
  obtain ⟨d', k, e⟩ := exists_mul d (inv_pos.2 pos).le
  refine ⟨d', fun K ⟨C, h⟩ => k K ⟨n * C, fun x m => ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · simpa using (r x).within (r := 0) (𝒪.v_nonneg _) ((h x m).isPow (isPow_pt pb x))
  · rw [e, ENNReal.ofReal_inv_of_pos pos, ENNReal.ofReal_natCast, ENNReal.inv_mul_le_iff (mod_cast pos.ne') (by simp), mul_min,
      ← x.len_isPow pa, ← x.len_isPow pb]
    simpa only [Pt.len_hom] using le_min (r x).left.len_le (r x).right.len_le
  · have := (r x).le_lenTo_isPow (isPow_pt pa x) (isPow_pt pb x) (𝒪.v_nonneg _) (𝒪.v_nonneg _) q (n * min (x.lenTo s a) (x.lenTo s b))
    simp only [Pt.lenTo_hom, min_self] at this
    grw [e, ← x.lenTo_le_len (n * min (x.lenTo s a) (x.lenTo s b)) d, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add_le, ← ENNReal.ofReal_min]
    refine ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.1 ((le_inv_mul_iff₀ pos).2 ?_))
    linarith

theorem exists_near (h : IsBasicPotential u) (k : Pt.Anchored K) (p : 0 < ε) :
    ∃ a, Doubly K a ∧ ∀ x ∈ K, .ofReal (u x) ≤ x.len a + .ofReal ε ∧ x.len a ≤ .ofReal (u x) := by
  induction h generalizing ε with
  | lenTo s a =>
    obtain l | l := le_or_gt s 0
    · exact ⟨1, ⟨0, by simp [within_one]⟩, fun x _ => by simp [← Pt.lenTo_hom, lenTo_of_nonpos l]⟩
    obtain ⟨t, h, l⟩ := exists_between (max_lt l (sub_lt_self s p))
    obtain ⟨q, h⟩ := max_lt_iff.1 h
    obtain ⟨τ, w⟩ := k t s q.le l
    obtain ⟨d, r⟩ := exists_row a τ
    refine ⟨d, ⟨s, fun x m => by simpa [q.le] using (r x).within (r := 0) (𝒪.v_nonneg _) (w x m)⟩, fun x m => ?_⟩
    simp only [← Pt.len_hom, ← Pt.lenTo_hom]
    refine ⟨?_, (r x).len_le_lenTo (w x m)⟩
    grw [← (r x).lenTo_le_len (w x m).le, ← ENNReal.ofReal_add_le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [lenTo_sub_le q.le l.le (x a), rks_nonneg t (x a)])
  | add hu hw i j =>
    obtain ⟨a, ⟨C, wa⟩, i⟩ := i (half_pos p)
    obtain ⟨b, ⟨D, wb⟩, j⟩ := j (half_pos p)
    refine ⟨a * b, ⟨C + D, fun x m => by simpa using (wa x m).mul (wb x m)⟩, fun x m => ?_⟩
    rw [ENNReal.ofReal_add (hu.nonneg x) (hw.nonneg x), Pt.len_mul]
    refine ⟨?_, add_le_add (i x m).2 (j x m).2⟩
    grw [(i x m).1, (j x m).1, add_add_add_comm, ← ENNReal.ofReal_add (half_pos p).le (half_pos p).le, add_halves]
  | min _ _ i j =>
    obtain ⟨a, wa, i⟩ := i (half_pos p)
    obtain ⟨b, wb, j⟩ := j (half_pos p)
    obtain ⟨C, q, ha, hb⟩ := ((eventually_ge_atTop 0).and (wa.eventually.and wb.eventually)).exists
    obtain ⟨d, w, l⟩ := exists_min a b q (half_pos p)
    refine ⟨d, w K wb, fun x m => ?_⟩
    rw [ENNReal.ofReal_min]
    refine ⟨?_, (l x).1.trans (min_le_min (i x m).2 (j x m).2)⟩
    grw [(i x m).1, (j x m).1, min_add_add_right, len_eq (ha x m), len_eq (hb x m), (l x).2, add_assoc,
      ← ENNReal.ofReal_add (half_pos p).le (half_pos p).le, add_halves]
  | @const_mul c _ q _ i =>
    obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p c
    obtain ⟨a, w, i⟩ := i p
    obtain ⟨b, k, e⟩ := exists_mul a q
    refine ⟨b, k K w, fun x m => ?_⟩
    rw [e, ENNReal.ofReal_mul q]
    exact ⟨by grw [(i x m).1, mul_add, ← ENNReal.ofReal_mul q, l], by grw [(i x m).2]⟩

end Potential

open Potential in
theorem IsContinuousPotential.exists_len [HasConst R] (h : IsContinuousPotential K u) (k : Pt.Anchored K') (l : K ⊆ K') (p : 0 < ε) :
    ∃ (a : R) (C : ℝ), (∀ x ∈ K', Within 0 C (x a)) ∧ ∀ x ∈ K, .ofReal (u x) ≤ x.len a ∧ x.len a ≤ .ofReal (u x + ε) := by
  have q := half_pos p
  obtain ⟨w, b, i⟩ := exists_basic h q
  obtain ⟨a, ⟨C, d⟩, j⟩ := exists_near (b.add (basic_const q.le)) k q
  refine ⟨a, C, d, fun x m => ⟨?_, (j x (l m)).2.trans (ENNReal.ofReal_le_ofReal (by linarith [(i x m).2]))⟩⟩
  grw [(i x m).1]
  simpa [ENNReal.ofReal_add (b.nonneg x) q.le] using (j x (l m)).1

end QuaternionForms
