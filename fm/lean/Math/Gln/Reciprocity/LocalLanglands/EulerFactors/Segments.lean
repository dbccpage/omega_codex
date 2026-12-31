import Gln.Reciprocity.LocalLanglands.EulerFactors.PeriodicDivisorSeparation

open Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace LocalLanglandsTheory

namespace EulerFactorSegments

theorem segc_cons_eq_sum_add (q : ℝ) (y : ℂ × ℕ) (b : Multiset (ℂ × ℕ)) (s : ℂ) :
    (segmentPointCount q (y ::ₘ b) s : ℤ) = (∑ i ∈ Finset.range (y.2 + 1),
      if (q : ℂ) ^ s = y.1 * (q : ℂ) ^ ((i : ℂ) - (y.2 : ℂ) / 2) then (1 : ℤ) else 0) + segmentPointCount q b s := by
  simp [segmentPointCount]

theorem segc_zero_eq_zero (q : ℝ) (s : ℂ) : segmentPointCount q 0 s = 0 := by simp [segmentPointCount]

theorem diff_cons {q : ℝ} (hq : 1 < q) (y : ℂ × ℕ) (b : Multiset (ℂ × ℕ)) (s : ℂ) :
    (segmentPointCount q (y ::ₘ b) s : ℤ) - segmentPointCount q (y ::ₘ b) (s - 1) =
      ((if (q : ℂ) ^ s = y.1 * (q : ℂ) ^ (-((y.2 : ℂ) / 2)) then (1 : ℤ) else 0) -
        if (q : ℂ) ^ s = y.1 * (q : ℂ) ^ ((y.2 : ℂ) / 2 + 1) then (1 : ℤ) else 0) + ((segmentPointCount q b s : ℤ) - segmentPointCount q b (s - 1)) := by
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  set f : ℕ → ℤ := fun i => if (q : ℂ) ^ s = y.1 * (q : ℂ) ^ ((i : ℂ) - (y.2 : ℂ) / 2) then (1 : ℤ) else 0 with hf
  have e : ∀ i : ℕ, (if (q : ℂ) ^ (s - 1) = y.1 * (q : ℂ) ^ ((i : ℂ) - (y.2 : ℂ) / 2) then (1 : ℤ) else 0) = f (i + 1) := by
    intro i
    have : (((i + 1 : ℕ) : ℂ) - (y.2 : ℂ) / 2) = ((i : ℂ) - (y.2 : ℂ) / 2) + 1 := by push_cast; ring
    simp only [hf, this]
    rw [cpow_add _ _ h0, cpow_sub s 1 h0, cpow_one, ← mul_assoc]
    simp only [div_eq_iff h0]
  have t := Finset.sum_range_sub' f (y.2 + 1)
  rw [Finset.sum_sub_distrib] at t
  have e0 : f 0 = if (q : ℂ) ^ s = y.1 * (q : ℂ) ^ (-((y.2 : ℂ) / 2)) then (1 : ℤ) else 0 := by simp [hf]
  have e1 : f (y.2 + 1) = if (q : ℂ) ^ s = y.1 * (q : ℂ) ^ ((y.2 : ℂ) / 2 + 1) then (1 : ℤ) else 0 := by
    have : (((y.2 + 1 : ℕ) : ℂ) - (y.2 : ℂ) / 2) = (y.2 : ℂ) / 2 + 1 := by push_cast; ring
    simp only [hf, this]
  rw [segc_cons_eq_sum_add, segc_cons_eq_sum_add, Finset.sum_congr rfl fun i _ => e i, ← e0, ← e1]
  linarith

theorem hasDiv_exp (c a : ℂ) (ha : a ≠ 0) :
    HasDiv (fun s => 1 - c * exp (a * s)) fun s => if c * exp (a * s) = 1 then 1 else 0 := by
  have an : ∀ s, AnalyticAt ℂ (fun s => 1 - c * exp (a * s)) s := fun s => by fun_prop
  refine ⟨fun s _ => (an s).meromorphicAt, fun s => ?_⟩
  rw [(an s).meromorphicOrderAt_eq]
  beta_reduce
  split_ifs with h
  · have hd : HasDerivAt (fun s => 1 - c * exp (a * s)) (-(c * (exp (a * s) * (a * 1)))) s :=
      ((((hasDerivAt_id s).const_mul a).cexp).const_mul c).const_sub 1
    rw [(an s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [h]) (by
      rw [hd.deriv, ← mul_assoc, h]; simpa using ha)]
    rfl
  · rw [(an s).analyticOrderAt_eq_zero.2 (sub_ne_zero.2 (Ne.symm h))]
    rfl

theorem HasDiv.mul' {f g : ℂ → ℂ} {d e : ℂ → ℤ} (hf : HasDiv f d) (hg : HasDiv g e) : HasDiv (f * g) fun s => d s + e s :=
  ⟨hf.1.mul hg.1, fun s => by
    rw [meromorphicOrderAt_mul (hf.1 s trivial) (hg.1 s trivial), hf.2, hg.2]; rfl⟩

theorem HasDiv.div' {f g : ℂ → ℂ} {d e : ℂ → ℤ} (hf : HasDiv f d) (hg : HasDiv g e) : HasDiv (f / g) fun s => d s - e s :=
  ⟨hf.1.div hg.1, fun s => by
    rw [meromorphicOrderAt_div (hf.1 s trivial) (hg.1 s trivial), hf.2, hg.2]; rfl⟩

theorem cpow_eq {q : ℝ} (hq : 1 < q) (z : ℂ) : (q : ℂ) ^ z = exp ((Real.log q : ℝ) * z) := by
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  rw [cpow_def_of_ne_zero h0, ofReal_log (by linarith)]

theorem hasDiv_euler {q : ℝ} (hq : 1 < q) (b : Multiset (ℂ × ℕ)) (hb : ∀ y ∈ b, ‖y.1‖ = 1) :
    HasDiv (ratio (euler q b)) (fun s => segmentPointCount q b s - segmentPointCount q b (s - 1)) := by
  induction b using Multiset.induction_on with
  | empty =>
    have : ratio (euler q 0) = fun _ => 1 := by funext s; simp [ratio, euler]
    rw [this]
    exact ⟨fun s _ => analyticAt_const.meromorphicAt, fun s => by simp [segc_zero_eq_zero, meromorphicOrderAt_const]⟩
  | cons y b ih =>
    have hl : ((Real.log q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
    have hy : y.1 * conj y.1 = 1 := by rw [mul_conj', hb y (by simp)]; simp
    set L : ℂ := ((Real.log q : ℝ) : ℂ) with hL
    have hcL : conj L = L := conj_ofReal _
    have h := HasDiv.mul' (HasDiv.div' (hasDiv_exp (y.1 * exp (L * (-((y.2 : ℂ) / 2)))) (-L) (neg_ne_zero.2 hl))
      (hasDiv_exp (conj y.1 * exp (-(L * ((y.2 : ℂ) / 2 + 1)))) L hl)) (ih fun z hz => hb z (by simp [hz]))
    convert h using 1
    · funext s
      simp only [ratio, euler, Multiset.map_cons, Multiset.prod_cons, map_mul, Pi.mul_apply, Pi.div_apply]
      rw [mul_div_mul_comm]
      congr 2
      · rw [cpow_eq hq, mul_assoc, ← exp_add]; congr 3; ring
      · rw [cpow_eq hq, mul_assoc, ← exp_add, map_sub, map_mul, ← exp_conj, map_one]; congr 3
        simp only [← hL, map_mul, hcL, map_neg, map_add, map_sub, map_one, conj_conj, map_div₀, conj_natCast, conj_ofNat]
        ring
    · funext s
      rw [diff_cons hq]
      simp only [cpow_eq hq, ← hL]
      congr 2
      · apply if_congr _ rfl rfl
        rw [neg_mul, exp_neg, mul_inv_eq_one₀ (exp_ne_zero _), eq_comm]
      · apply if_congr _ rfl rfl
        rw [exp_neg]
        have := exp_ne_zero (L * ((y.2 : ℂ) / 2 + 1))
        generalize exp (L * ((y.2 : ℂ) / 2 + 1)) = A at this
        generalize exp (L * s) = E
        constructor
        · rintro rfl; field_simp; linear_combination hy
        · intro h; field_simp at h; linear_combination y.1 * h - E * hy

theorem re_eq {q : ℝ} (hq : 1 < q) {u v s z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : u * (q : ℂ) ^ s = v * (q : ℂ) ^ z) : s.re = z.re := by
  have := congrArg norm h
  rw [norm_mul, norm_mul, hu, hv, norm_cpow_eq_rpow_re_of_pos (by linarith), norm_cpow_eq_rpow_re_of_pos (by linarith), one_mul, one_mul] at this
  exact (Real.rpow_right_inj (by linarith) hq.ne').1 this

theorem exists_of_ne {q : ℝ} {b : Multiset (ℂ × ℕ)} {s : ℂ} (h : segmentPointCount q b s ≠ 0) :
    ∃ y ∈ b, ∃ i ≤ y.2, (q : ℂ) ^ s = y.1 * (q : ℂ) ^ ((i : ℂ) - (y.2 : ℂ) / 2) := by
  by_contra hn
  push Not at hn
  refine h (Multiset.sum_eq_zero fun x hx => ?_)
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i hi => hn y hy i (by simpa [Nat.lt_succ_iff] using hi)

theorem count_eq {q : ℝ} (hq : 1 < q) (x : ℂ × ℕ) (hx : ‖x.1‖ = 1) (s : ℂ) (hs : (q : ℂ) ^ s = x.1 * (q : ℂ) ^ (-((x.2 : ℂ) / 2)))
    (b : Multiset (ℂ × ℕ)) (hb : ∀ y ∈ b, ‖y.1‖ = 1) : (segmentPointCount q b s : ℤ) - segmentPointCount q b (s - 1) = b.count x := by
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  induction b using Multiset.induction_on with
  | empty => simp [segc_zero_eq_zero]
  | cons y b ih =>
    have hy := hb y (by simp)
    rw [diff_cons hq, ih fun z hz => hb z (by simp [hz]), hs, Multiset.count_cons, if_neg (c := _ = _ * (q : ℂ) ^ (_ + 1))]
    · by_cases hxy : x = y
      · subst hxy; simp [add_comm]
      · rw [if_neg hxy, if_neg]
        · simp
        · intro h
          have h1 := re_eq hq hx hy h
          have h2 : x.2 = y.2 := by simpa using h1
          rw [h2] at h
          exact hxy (Prod.ext (mul_right_cancel₀ (by simp [h0]) h) h2)
    · intro h
      have h1 := re_eq hq hx hy h
      simp at h1
      have : (0 : ℝ) ≤ x.2 := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ y.2 := Nat.cast_nonneg _
      linarith

def chi (y : ℂ × ℤ) : Multiplicative ℕ × Circle →* ℂ where
  toFun g := y.1 ^ g.1.toAdd * (g.2 : ℂ) ^ y.2
  map_one' := by simp
  map_mul' g h := by simp [pow_add, mul_zpow]; ring

theorem chi_inj : Function.Injective chi := by
  intro x y h
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1, 1)
  have h2 := DFunLike.congr_fun h (1, Circle.exp (Real.pi / ((x.2 : ℝ) - y.2)))
  simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, pow_one, Circle.coe_one, one_zpow, mul_one, toAdd_one, pow_zero, one_mul,
    Circle.coe_exp] at h1 h2
  refine Prod.ext h1 ?_
  by_contra hne
  have h3 : ((x.2 : ℂ) - y.2) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne
  rw [← exp_int_mul, ← exp_int_mul, ← div_eq_one_iff_eq (exp_ne_zero _), ← exp_sub, ← sub_mul] at h2
  push_cast at h2
  rw [← mul_assoc, mul_div_cancel₀ _ h3, exp_pi_mul_I] at h2
  norm_num at h2

theorem eq_of_sums (w w' : Multiset (ℂ × ℤ)) (hw : ∀ y ∈ w, y.1 ≠ 0) (hw' : ∀ y ∈ w', y.1 ≠ 0)
    (h : ∀ (j : ℕ) (t : ℂ), ‖t‖ = 1 → (w.map fun y => y.1 ^ (j + 1) * t ^ y.2).sum = (w'.map fun y => y.1 ^ (j + 1) * t ^ y.2).sum) :
    w = w' := by
  have li := (linearIndependent_monoidHom (Multiplicative ℕ × Circle) ℂ).comp chi chi_inj
  have key := linearIndependent_iff'.1 li (w.toFinset ∪ w'.toFinset) (fun y => ((w.count y : ℂ) - w'.count y) * y.1) (by
    funext g
    have := h g.1.toAdd g.2 (Circle.norm_coe _)
    rw [Finset.sum_multiset_map_count, Finset.sum_multiset_map_count,
      Finset.sum_subset (Finset.subset_union_left (s₂ := w'.toFinset)) (fun y _ hy => by
        rw [Multiset.count_eq_zero.2 (by simpa using hy), zero_smul]),
      Finset.sum_subset (s₁ := w'.toFinset) (Finset.subset_union_right (s₁ := w.toFinset)) (fun y _ hy => by
        rw [Multiset.count_eq_zero.2 (by simpa using hy), zero_smul]), ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    rw [Finset.sum_apply, Pi.zero_apply, ← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [chi, Function.comp, Pi.smul_apply, MonoidHom.coe_mk, OneHom.coe_mk, smul_eq_mul, nsmul_eq_mul]
    ring)
  ext y
  by_cases hy : y ∈ w.toFinset ∪ w'.toFinset
  · have h0 : y.1 ≠ 0 := by
      rcases Finset.mem_union.1 hy with h | h
      · exact hw y (by simpa using h)
      · exact hw' y (by simpa using h)
    have := sub_eq_zero.1 ((mul_eq_zero.1 (key y hy)).resolve_right h0)
    exact_mod_cast this
  · simp only [Finset.mem_union, Multiset.mem_toFinset, not_or] at hy
    rw [Multiset.count_eq_zero.2 hy.1, Multiset.count_eq_zero.2 hy.2]

def symPowerWeights₂ (b : Multiset (ℂ × ℕ)) : Multiset (ℂ × ℤ) :=
  b.bind fun y => (Finset.range (y.2 + 1)).val.map fun i : ℕ => (y.1, (y.2 : ℤ) - 2 * i)

theorem sum_map_symPowerWeights {M : Type} [AddCommMonoid M] (b : Multiset (ℂ × ℕ)) (F : ℂ × ℤ → M) :
    ((symPowerWeights₂ b).map F).sum = (b.map fun y => ∑ i ∈ Finset.range (y.2 + 1), F (y.1, (y.2 : ℤ) - 2 * i)).sum := by
  simp only [symPowerWeights₂, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map]
  rfl

end EulerFactorSegments
open EulerFactorSegments

theorem s_seg : St_seg := by
  intro q b hq hb
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  refine ⟨hasDiv_euler hq b hb, ⟨((b.map (·.2)).sum : ℕ), fun s hs => ?_⟩, fun p f hp hf hpf => ⟨fun s => ?_, ?_⟩,
    fun b' hb' e => ?_, fun w hw h => ?_⟩
  · obtain ⟨y, hy, i, hi, h⟩ := exists_of_ne hs
    have h1 := re_eq hq (u := 1) (by simp) (hb y hy) (by rw [one_mul]; exact h)
    have h2 : y.2 ≤ (b.map (·.2)).sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hy)
    have h3 : (y.2 : ℝ) ≤ ((b.map (·.2)).sum : ℕ) := by exact_mod_cast h2
    have h4 : (i : ℝ) ≤ y.2 := by exact_mod_cast hi
    have h5 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    simp only [sub_re, natCast_re, div_ofNat_re] at h1
    rw [abs_le]; constructor <;> linarith
  · have hl : ((Real.log p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (EulerFactorSegments.log_pos hp).ne'
    have : (q : ℂ) ^ (s + 2 * Real.pi * I / Real.log p) = (q : ℂ) ^ s := by
      rw [cpow_add _ _ h0, cpow_eq hq (_ / _), hpf, Real.log_pow, ofReal_mul, ofReal_natCast, mul_assoc, mul_div_cancel₀ _ hl,
        exp_nat_mul_two_pi_mul_I, mul_one]
    simp only [segmentPointCount, this]
  · refine ⟨b.toFinset.biUnion fun y => (Finset.range (y.2 + 1)).biUnion fun i : ℕ =>
      Polynomial.nthRootsFinset f (y.1 * (q : ℂ) ^ ((i : ℂ) - (y.2 : ℂ) / 2)), fun s hs => ?_⟩
    obtain ⟨y, hy, i, hi, h⟩ := exists_of_ne (q := q) (b := b) (s := s) (fun h => hs (by simp [h]))
    simp only [Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_range, Polynomial.mem_nthRootsFinset hf]
    refine ⟨y, hy, i, by omega, ?_⟩
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [← h, cpow_eq hq, ← ofReal_natCast p, cpow_eq hp1, ← exp_nat_mul, hpf, Real.log_pow, ofReal_mul, ofReal_natCast, mul_assoc]
  · ext x
    by_cases hx : ‖x.1‖ = 1
    · have hl : ((Real.log q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
      have hx0 : x.1 * (q : ℂ) ^ (-((x.2 : ℂ) / 2)) ≠ 0 := mul_ne_zero (by rintro h; simp [h] at hx) (by simp [h0])
      have hs : (q : ℂ) ^ (log (x.1 * (q : ℂ) ^ (-((x.2 : ℂ) / 2))) / Real.log q) = x.1 * (q : ℂ) ^ (-((x.2 : ℂ) / 2)) := by
        rw [cpow_eq hq (_ / _), mul_div_cancel₀ _ hl, exp_log hx0]
      have a := count_eq hq x hx _ hs b hb
      rw [e, count_eq hq x hx _ hs b' hb'] at a
      exact_mod_cast a.symm
    · rw [Multiset.count_eq_zero.2 fun h => hx (hb x h), Multiset.count_eq_zero.2 fun h => hx (hb' x h)]
  · obtain rfl : w = symPowerWeights₂ b := by
      refine eq_of_sums _ _ hw (fun y hy => ?_) fun j t ht => ?_
      · simp only [symPowerWeights₂, Multiset.mem_bind, Multiset.mem_map] at hy
        obtain ⟨z, hz, i, -, rfl⟩ := hy
        intro h1
        have := hb z hz
        simp only at h1
        simp [h1] at this
      · rw [h j t ht, sum_map_symPowerWeights]
        congr 1
        refine Multiset.map_congr rfl fun y _ => ?_
        rw [← Finset.sum_flip, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ y.2 := by simpa [Nat.lt_succ_iff] using hi
        have ht0 : t ≠ 0 := by rintro rfl; simp at ht
        have hc : conj t = t⁻¹ := (inv_eq_conj ht).symm
        simp only
        rw [hc, Nat.sub_sub_self hi', inv_pow, ← zpow_natCast, ← zpow_natCast t (y.2 - i), ← zpow_natCast t i, ← zpow_neg, ← zpow_add₀ ht0]
        congr 2
        push_cast [hi']
        ring
    refine ⟨fun s => ?_, fun hz => ?_⟩
    · have e : ∀ (P : ℂ × ℤ → Prop) (w : Multiset (ℂ × ℤ)), (w.filter P).card = (w.map fun y => if P y then 1 else 0).sum := by
        intro P w
        induction w using Multiset.induction_on with
        | empty => simp
        | cons y w ih => by_cases hy : P y <;> simp [hy, ih, add_comm]
      rw [e, sum_map_symPowerWeights, segmentPointCount]
      congr 1
      refine Multiset.map_congr rfl fun y _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (-(((y.2 : ℤ) - 2 * i : ℤ) : ℂ) / 2) = (i : ℂ) - (y.2 : ℂ) / 2 := by push_cast; ring
      simp only [this]
    · have hm : ∀ y ∈ b, y.2 = 0 := fun y hy => by
        have := hz (y.1, (y.2 : ℤ) - 2 * (0 : ℕ)) (Multiset.mem_bind.2 ⟨y, hy, Multiset.mem_map.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩)
        simpa using this
      rw [symPowerWeights₂, Multiset.map_bind]
      conv_lhs => rw [← Multiset.map_id b, ← Multiset.bind_singleton]
      refine Multiset.bind_congr fun y hy => ?_
      have := hm y hy
      obtain ⟨u, m⟩ := y
      simp only at this
      subst this
      simp

end LocalLanglandsTheory
