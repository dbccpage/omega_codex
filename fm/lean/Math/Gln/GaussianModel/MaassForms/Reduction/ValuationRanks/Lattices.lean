import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Scales
import Mathlib.RingTheory.Idempotents

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory
open GaussianFoundations.Places (val)
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {ϖ : Powers v} {E : SubField L} {J : Type} [Fintype J] {s t : ℝ}
  {d : J → L.Map Unit Unit} {K : J → L.Sub Unit} {φ ψ τ : Aut L} {P : L.Map Unit Unit}

variable (v) in
def integers : Subring (L.Map Unit Unit) where
  carrier := {a | pol (val v) a ≤ 0}
  one_mem' := pol_one.le
  zero_mem' := pol_zero.le
  mul_mem' h k := (pol_comp ..).trans (add_nonpos h k)
  add_mem' h k := (pol_add ..).trans (add_nonpos h k)
  neg_mem' h := by simpa using (HasValue.zero.sub (exists_value h).choose_spec).pol_eq.le

theorem Powers.r_sum {a : J → L.Map Unit Unit} (h : ∀ j, ϖ.r s (a j) ≤ 0) : ϖ.r s (∑ j, a j) ≤ 0 :=
  Finset.sum_induction a (ϖ.r s · ≤ 0) (fun a b x y => (ϖ.r_add s a b).trans (add_nonpos x y)) (by simp) fun j _ => h j

variable (v d K) in
structure IsSum (φ : Aut L) : Prop where
  pol : pol (val v) φ.1 ≤ 0
  range (j) : (φ.1 * d j).range = K j
  induced (j) : ∃ q ∈ integers v, ∀ u, q (φ.1 (d j u)) = d j u

variable (d) in
structure IsSplitting : Prop extends CompleteOrthogonalIdempotents d where
  const (j) : Neutral.HasMap (d j)

theorem IsSum.r_le (h : IsSum v d K φ) (c : IsSplitting d) (m : ∀ j u, ψ.1 (d j u) ∈ K j) (l : ϖ.r s ψ.1 ≤ 0) : ϖ.r s (φ⁻¹ * ψ).1 ≤ 0 := by
  rw [← mul_one (φ⁻¹ * ψ).1, ← c.complete, Finset.mul_sum]
  refine Powers.r_sum fun j => ?_
  obtain ⟨q, p, e⟩ := h.induced j
  refine le_of_eq_of_le (congrArg _ (Lin.Map.ext fun u => ?_)) ((ϖ.r_comp_left s p).trans ((ϖ.r_comp_right s (pol_neutral (c.const j)).le).trans l))
  obtain ⟨w, -, k⟩ := Lin.Map.mem_image.1 ((h.range j).ge (m j u))
  simp only [Units.val_mul, Lin.Map.mul_apply, Lin.Map.comp_apply, ← k, e]; exact DFunLike.congr_fun φ.inv_mul _

theorem IsSum.bounded (h : IsSum v d K φ) (c : IsSplitting d) (m : ∀ j u, ψ.1 (d j u) ∈ K j) (b : ψ ∈ ϖ.bounded) : φ ∈ ϖ.bounded := by
  obtain ⟨s, t, lo, hi⟩ := b
  exact ⟨0, -(s + -t), (ϖ.r_at_zero _).trans_le h.pol, by simpa [← Lin.Map.mul_eq_comp] using (ϖ.r_comp ..).trans (add_nonpos (h.r_le c m lo) hi)⟩

theorem Powers.law_proj (p : P ∈ integers v) (i : P * P = P) : ϖ.law P = (rk P.range).toNNReal • .dirac 0 := Powers.HasLaw.eq (s := 0) (fun s t l => by
  obtain a | a := le_or_gt s 0 <;> obtain b | b := le_or_gt t 0
  · simp [ϖ.r_of_nonpos p, a, b, Measure.real, (l.trans_le b).not_ge]
  · rw [ϖ.r_of_nonpos p a, ϖ.r_proj p (DFunLike.congr_fun i) b]; exact ⟨by positivity, by simpa using mul_le_of_le_one_right (rk_nonneg P.range) (measureReal_le_one (μ := .dirac (0 : ℝ)))⟩
  · linarith
  · simp [ϖ.r_proj p (DFunLike.congr_fun i), a, b, a.le, b.le, Measure.real]) (by rwa [r_at_zero])

variable [HasCopies L]

theorem IsSum.len_le (h : IsSum v d K φ) (c : IsSplitting d) (m : ∀ j u, ψ.1 (d j u) ∈ K j) (b : ψ ∈ ϖ.bounded) (p : ψ.1 ∈ integers v) : ϖ.len φ.1 ≤ ϖ.len ψ.1 := by
  have a := h.bounded c m b
  have := Powers.le_len (mul_mem (inv_mem a) b) (h.r_le c m ((ϖ.r_at_zero _).trans_le p))
  rw [Powers.len_mul (inv_mem a) b, Powers.len_inv a] at this; linarith

theorem exists_dilation (b : τ ∈ ϖ.bounded) (p : P ∈ integers v) (e : P * P = P) (i : Indep P.graph τ.1.graph) :
    ∃ g ∈ ϖ.bounded, g.1 = 1 - P + τ.1 * P ∧ ϖ.len g.1 = rk P.range * ϖ.len τ.1 := by
  have c : Commute P τ.1 := Lin.Map.ext fun u => by simpa using apply_diag i u
  have idem (u) : P (P u) = P u := DFunLike.congr_fun e u
  have inv {τ : Aut L} (c : Commute P τ⁻¹.1) : (1 - P + τ.1 * P) * (1 - P + τ⁻¹.1 * P) = 1 := by
    ext1 u; have := DFunLike.congr_fun c.eq; have := DFunLike.congr_fun τ.mul_inv; simp only [Lin.Map.mul_apply] at *; simp [*]
  have k : ϖ.LiesIn τ (min b.choose 0) (max b.choose_spec.choose 0) := b.choose_spec.choose_spec.mono (by simp) (by simp)
  have low {s a} (l : s ≤ 0) (h : ϖ.r s a ≤ 0) : ϖ.r s (1 - P + a * P) ≤ 0 :=
    (ϖ.r_add ..).trans (add_nonpos (ϖ.r_of_nonpos (pol_one_sub p) l).le ((ϖ.r_comp_right s p).trans h))
  refine ⟨⟨_, _, inv c.units_inv_right, inv (τ := τ⁻¹) c⟩, ⟨_, _, low (by simp) k.1, low (by simp) k.2⟩, rfl, ?_⟩
  have law : ϖ.law (1 - P + τ.1 * P) = ϖ.law (τ.1.comp P) + ϖ.law (1 - P) := Powers.HasLaw.eq (fun s t l => by
    have (s : ℝ) : ϖ.r s (1 - P + τ.1 * P) = ϖ.r s (τ.1.comp P) + ϖ.r s (1 - P) := by
      rw [ϖ.r_split s p p idem fun u => by simpa [idem] using apply_diag i (P u)]; congr 2 <;> ext1 <;> simp [idem]
    rw [measureReal_add_apply, measureReal_add_apply, this, this]
    constructor <;> linarith [ϖ.hasLaw ((ϖ.r_comp_right _ p).trans k.1) l, ϖ.hasLaw (ϖ.r_of_nonpos (pol_one_sub p) le_rfl).le l]) (low (by simp) k.1)
  have := ϖ.law_tens i ⟨0, 1, (ϖ.r_of_nonpos p le_rfl).le, (ϖ.r_proj p idem one_pos).ge⟩ k.1
  rw [diag_unit, Powers.law_proj p e, ENNReal.smul_def, Measure.conv_smul_left, Measure.dirac_zero_conv] at this
  rw [Powers.len, Units.val_mk, law, this, Powers.law_proj (pol_one_sub p) (IsIdempotentElem.one_sub e),
    integral_add_measure ((Powers.Bounded.of_mem b).integrable.smul_measure (by simp)) (integrable_dirac (by simp)).smul_measure_nnreal]
  simp [Powers.len, NNReal.smul_def]

include v in
theorem exists_idempotent (n : Neutral.HasMap P) (e : P * P = P) (lo : 0 ≤ t) (hi : t ≤ rk P.range) :
    ∃ Q, Neutral.HasMap Q ∧ Q * Q = Q ∧ P * Q = Q ∧ Q * P = Q ∧ rk Q.range = t ∧ rk (P - Q).range = rk P.range - t := by
  obtain ⟨C, c, -, l, rfl⟩ := (Integers.rich le_rfl).exists_between (t := t) (Class.bot _) (n.image (Class.top _)) bot_le (by simpa) hi
  obtain ⟨q, m, k⟩ := exists_proj v (.of_le le_rfl) c
  replace e (u) : P (P u) = P u := DFunLike.congr_fun e u
  have fix (u) (m : u ∈ C) : P u = u := by obtain ⟨u, -, rfl⟩ := Lin.Map.mem_image.1 (l m); exact e u
  have im : q.image P.range = C := by ext u; simpa using ⟨fun ⟨_, h⟩ => h ▸ k.mem _, fun m => ⟨u, by rw [fix u m, k.fix m]⟩⟩
  refine ⟨q.comp P, m.comp n, by ext1; simp [fix, k.mem, k.fix], by ext1; simp [fix, k.mem], by ext1; simp [e], by simp [im], ?_⟩
  rw [← q.rk_exact P.range, im, add_sub_cancel_right]; congr 1; ext u
  simpa using ⟨fun ⟨w, h⟩ => h ▸ ⟨⟨w - q (P w), by simp [fix, k.mem]⟩, by simp [k.fix, k.mem]⟩, fun ⟨⟨w, h⟩, z⟩ => ⟨w, by simp [h, z]⟩⟩

include v in
theorem exists_splitting {r : J → ℝ} (p : ∀ j, 0 ≤ r j) (e : ∑ j, r j = 1) : ∃ d : J → L.Map Unit Unit, IsSplitting d ∧ ∀ j, rk (d j).range = r j := by
  classical
  suffices ∀ s : Finset J, ∃ (d : J → L.Map Unit Unit) (P : L.Map Unit Unit), Neutral.HasMap P ∧ P * P = P ∧ ∑ j ∈ s, d j + P = 1 ∧ ∑ j ∈ s, r j + rk P.range = 1 ∧
      ∀ j ∈ s, Neutral.HasMap (d j) ∧ rk (d j).range = r j ∧ d j * P = 0 ∧ P * d j = 0 ∧ ∀ i ∈ s, d j * d i = if j = i then d j else 0 by
    obtain ⟨d, P, -, -, a, b, c⟩ := this .univ
    obtain rfl : P = 0 := Lin.Map.ext fun u => mem_bot.1 ((rk_eq_zero.1 (by linarith : rk P.range = 0)).le (by simp))
    exact ⟨d, ⟨⟨OrthogonalIdempotents.iff_mul_eq.2 (by grind), by simpa using a⟩, by grind⟩, by grind⟩
  refine Finset.induction ⟨0, 1, .one, by simp⟩ fun j s m ⟨d, P, n, i, a, b, c⟩ => ?_
  obtain ⟨Q, n', i', x, y, r₁, r₂⟩ := exists_idempotent (v := v) n i (p j) (by
    linarith [Finset.sum_insert (f := r) m, Finset.sum_le_univ_sum_of_nonneg (s := insert j s) p])
  have o (k) (m : k ∈ s) : d k * Q = 0 ∧ Q * d k = 0 := ⟨by rw [← x, ← mul_assoc]; simp [c k m], by rw [← y, mul_assoc]; simp [c k m]⟩
  refine ⟨Function.update d j Q, P - Q, n.sub n', by simp [mul_sub, sub_mul, *], ?_, by rw [Finset.sum_insert m]; linarith, ?_⟩
  · rw [Finset.sum_insert m, Finset.sum_update_of_notMem m, ← a]; simp; abel
  · have ne (k) (h : k ∈ s) : k ≠ j ∧ j ≠ k := by grind
    simp +contextual [mul_sub, sub_mul, i', x, y, n', r₁, ne, o, c]

variable (v) in
theorem exists_isSum (const : constants L ≤ E) (c : IsSplitting d) (m : ∀ j, E (K j)) (r : ∀ j, rk (K j) = rk (d j).range) (top : ∀ X, (∀ j, K j ≤ X) → X = ⊤) :
    ∃ φ ∈ autOver E.toClass, IsSum v d K φ := by
  classical
  choose i q mi nq p im e using fun j => exists_lattice v const (m j) (c.const j) (r j)
  have mul (j k u) : d j (d k u) = if j = k then d j u else 0 := by rw [← Lin.Map.mul_apply, c.mul_eq]; split <;> rfl
  have sum (j u) : (∑ k, i k) (d j u) = i j u := by
    rw [Lin.Map.sum_apply, Fintype.sum_eq_single j fun k n => by simp [e, mul, n]]; simpa [e, mul] using (e j u _).1 rfl
  have range (j) : ((∑ k, i k) * d j).range = K j := by
    ext x; simp only [Lin.Map.mem_image, Lin.Map.mul_apply, sum, e]
    simpa [eq_comm] using fun _ : x ∈ K j => (im j).le (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩)
  have s := (∑ k, i k).surjective_iff.2 (top _ fun j => (range j).ge.trans ((Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top)))
  exact ⟨(Lin.Map.isUnit_iff.2 ⟨(Lin.Map.injective_iff_surjective _ rfl).2 s, s⟩).unit, .sum fun j _ => mi j, (integers v).sum_mem fun j _ => p j, range,
    fun j => ⟨q j, (pol_neutral (nq j)).le, fun u => ((e ..).1 (sum j u).symm).2⟩⟩

theorem exists_bounded_near (const : constants L ≤ E) (m : φ ∈ autOver E.toClass) (p : φ.1 ∈ integers v) (z : 0 ≤ s) :
    ∃ ψ ∈ autOver E.toClass ⊓ ϖ.bounded, rk (ψ.1 - φ.1).range ≤ 1 - ϖ.r s φ.1 := by
  obtain ⟨c, mc, k⟩ := ϖ.exists_smith (.of_le const) m s
  obtain ⟨d, n, idem, -, -, r, -⟩ := exists_idempotent (v := v) (P := 1) .one (by simp) (rk_nonneg (c.comp φ.1).ker) (by simp [rk_le_one])
  replace idem (u) : d (d u) = d u := DFunLike.congr_fun idem u
  have a := (c.comp φ.1).rk_ker_add_range
  obtain ⟨i, q, -, nq, pi, im, e⟩ := exists_lattice v const ((mc.comp m).preimage E.bot) n r.symm
  obtain ⟨i', q', mi, nq', pi', -, e'⟩ := exists_lattice v const (mc.preimage E.bot) n (by
    rw [Lin.Map.range, Lin.Map.image_comp, ← Lin.Map.range, φ.1.surjective_iff.1 (Lin.Map.isUnit_iff.1 φ.isUnit).2] at a; linarith [c.rk_ker_add_range])
  let ψ := φ.1 * (c * φ.1) + i' * q * (1 - c * φ.1)
  have inv : (c + i * q' * (1 - φ.1 * c)) * ψ = 1 := Lin.Map.ext fun u => by
    have h (u) := (e' u _).1 rfl; simp only [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at h
    obtain ⟨w, -, x⟩ := Lin.Map.mem_image.1 (im.le (Lin.Map.mem_image.2 ⟨u - c (φ.1 u), mem_top, rfl⟩))
    have : i (d (q (u - c (φ.1 u)))) = u - c (φ.1 u) := (e ..).2 ⟨by simp [k.inv], by simp only [← x, idem]⟩
    simp [ψ, h, k.inv, -map_sub, this]
  have j : Function.Injective ψ := Function.LeftInverse.injective (g := ⇑(c + i * q' * (1 - φ.1 * c))) (DFunLike.congr_fun inv :)
  have u := Lin.Map.isUnit_iff.2 ⟨j, (ψ.injective_iff_surjective rfl).1 j⟩
  have int {a b c} (x : a ∈ integers v) (y : Neutral.HasMap b) (z : c ∈ integers v) : a * b * (1 - c) ∈ integers v :=
    mul_mem (mul_mem x (pol_neutral y).le) (sub_mem (one_mem _) z)
  refine ⟨u.unit, ⟨.add (.comp m (mc.comp m)) (.comp (mi.comp (nq.mono const)) (.sub .one (mc.comp m))), 0, s,
    (ϖ.r_at_zero _).trans_le (add_mem (mul_mem p k.source) (int pi' nq k.source)), ?_⟩, ?_⟩
  · rw [Units.inv_eq_of_mul_eq_one_left (u := u.unit) inv]
    exact (ϖ.r_add ..).trans (add_nonpos k.r_inv (ϖ.r_of_nonpos (int pi nq' k.target) (by simpa)).le)
  · have l : (c.comp φ.1).range ≤ (ψ - φ.1).ker := by simp [SetLike.le_def, ψ, k.inv]
    have := (ψ - φ.1).rk_ker_add_range; simp only [Nat.card_unique, Nat.cast_one] at this
    rw [u.unit_spec]; linarith [rk_mono l, k.rk_source]

end
end Maass.Reduction.ValuationRanks.Valuations
