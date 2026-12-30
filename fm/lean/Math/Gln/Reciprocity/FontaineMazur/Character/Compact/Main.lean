import Gln.Reciprocity.FontaineMazur.Character.Compact.Defs
import Gln.Reciprocity.FontaineMazur.Character.Compact.Multiplicity
import Gln.Reciprocity.FontaineMazur.Character.Compact.PerfectGroup

open MeasureTheory
open scoped ComplexConjugate

namespace FontaineMazurTheory.Character

open Compact

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsHaarMeasure]
  [IsProbabilityMeasure μ] {S T : Subgroup K} {r : ℕ} {f χ : K → ℂ}

theorem integral_conjugate (f : K → ℂ) (x : K) : ∫ k, f (x⁻¹ * k * x) ∂μ = ∫ k, f k ∂μ := Compact.integral_conjugate f x

theorem IsTrace.exists_unitary (h : IsTrace ⊤ f) (hf : Continuous f) :
    ∃ (n : ℕ) (U : K →* Matrix.unitaryGroup (Fin n) ℂ), Continuous U ∧ ∀ k, f k = (U k).1.trace := by
  obtain ⟨n, U, hU, inv, eq⟩ := Compact.exists_unitary (S := ⊤) isOpen_univ h hf
  refine ⟨n, (U.codRestrict _ fun k => ?_).comp (Subgroup.topEquiv (G := K)).symm.toMonoidHom,
    (hU.comp (continuous_id.subtype_mk _)).subtype_mk _, fun k => eq ⟨k, trivial⟩⟩
  simp [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← inv, ← map_mul]

namespace IsBlock

theorem dot_eq (h : IsBlock μ S r f) (mem : χ ∈ translates f) : r * (S.index * dot μ χ f) = χ 1 := by
  have := h.finite
  have key := reproducing (μ := μ) (s := S.index * r ^ 2) h.continuous (mod_cast h.finrank_le)
    (by rw [mul_right_comm, h.norm_eq]; simp [h.one]) mem
  simp [h.one] at key
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 h.pos.ne') (by linear_combination key)

theorem dot_summand (h : IsBlock μ S r f) (sum : IsSummand S χ (r • f)) : r * (S.index * dot μ χ f) = χ 1 :=
  h.dot_eq (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => nsmul_mem (translate_mem f g) r) sum.mem_translates)

theorem eq_of_one_le (h : IsBlock μ S r f) (cont : Continuous χ) (norm : S.index * dot μ χ χ = 1)
    (le : 1 ≤ (S.index * dot μ f χ).re) : f = χ := by
  have pos : (0 : ℝ) < S.index := Nat.cast_pos.2 (Nat.pos_of_ne_zero (finiteIndex h.isOpen).index_ne_zero)
  refine eq_of_dot_le (μ := μ) h.continuous cont (le_of_mul_le_mul_left ?_ pos)
  replace norm := congrArg Complex.re norm
  rw [dot_self, Complex.ofReal_re]
  simp at le norm
  linarith [h.norm_eq]

theorem isTrace_smul (h : IsBlock μ S r f) : IsTrace S (r • f) := by
  have := h.finite
  let V := translates f ⊓ Submodule.pi (S : Set K)ᶜ fun _ => ⊥
  have move {e} (he : e ∈ V) {g} (hg : g ∈ S) : (fun x => e (g * x)) ∈ V :=
    ⟨translate_mem_of_mem he.1 g, fun k hk => he.2 _ ((S.mul_mem_cancel_left hg).not.2 hk)⟩
  obtain ⟨n, e, -, mem, normal, expand⟩ := exists_orthonormal μ V fun _ m => continuous_of_mem h.continuous m.1
  have he j := continuous_of_mem h.continuous (mem j).1
  have kernel g y : ∑ j, e j (g * y) * conj (e j y) = S.index * res S (fun _ => r * f g) y := by
    by_cases hy : y ∈ S
    · rw [res_of_mem hy, ← h.conj y hy, mul_assoc y⁻¹, expand _ (move ⟨self_mem_translates f, h.zero⟩ (inv_mem hy)) (g * y)]
      simp only [Finset.mul_sum, dot_translate]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := congrArg (starRingEnd ℂ) (h.dot_eq (move (mem j) hy).1)
      simp only [map_mul, map_natCast, conj_dot, mul_one] at this
      rw [← this]; ring
    · simp [res_of_notMem hy, fun j => show e j y = 0 from (mem j).2 y hy]
  refine ⟨fun k hk => by simp [h.zero k hk], n, ⟨⟨fun g => .of fun j l => dot μ (fun x => e j (g * x)) (e l), ?_⟩, fun a b => ?_⟩, fun g => ?_⟩
  · ext j l; simp [normal, Matrix.one_apply]
  · ext j l
    have : (fun x => e j ((a * b : S) * x)) = ∑ i, dot μ (fun x => e j (a * x)) (e i) • fun x => e i (b * x) := by
      ext x; simpa [mul_assoc] using expand _ (move (mem j) a.2) (b * x)
    simp only [Matrix.of_apply, Matrix.mul_apply, this]
    rw [dot_sum_left (fun i => by fun_prop) (he l)]; simp only [dot_smul_left]
  · change _ = ∑ j, ∫ y, e j (g * y) * conj (e j y) ∂μ
    rw [← integral_finset_sum _ fun j _ => integrable (by fun_prop)]
    simp [kernel, integral_const_mul, integral_res_const μ h.isOpen]

theorem integral_eq_zero (h : IsBlock μ S r f) (tr : IsTrace S f) (hr : r ≠ 1) : ∫ k, f k ∂μ = 0 := by
  have cont := continuous_res h.isOpen (continuous_const (y := (1 : ℂ)))
  have one {g : K → ℂ} (zero : ∀ k ∉ S, g k = 0) : dot μ g (res S fun _ => 1) = ∫ k, g k ∂μ :=
    integral_congr_ae (.of_forall fun k => by by_cases hk : k ∈ S <;> simp [res_of_mem, zero, hk])
  obtain ⟨m, hm⟩ := exists_dot_eq μ h.isOpen tr h.continuous ((isTrace_monoidHom 1).restrict le_top) cont
  change _ * dot μ f (res S fun _ => 1) = _ at hm
  obtain rfl | pos := m.eq_zero_or_pos
  · simpa [one h.zero, (finiteIndex h.isOpen).index_ne_zero] using hm
  have := h.eq_of_one_le cont (by rw [one fun _ => res_of_notMem, integral_res_const μ h.isOpen]) (hm ▸ Nat.one_le_cast.2 pos)
  simpa [h.one, res_of_mem S.one_mem, hr] using congrFun this 1

theorem isTrace_of_neat (h : IsBlock μ S r f)
    (dense : (S : Set K) ⊆ closure {k | k ∈ S ∧ ∃ Z : Multiset ℂ, IsNeat Z ∧ ∀ i : ℕ, f (k ^ i) = (Z.map (· ^ i)).sum}) :
    IsTrace S f := by
  obtain ⟨χ, irr, cont, le⟩ := exists_multiplicity μ h.isOpen h.isTrace_smul (h.continuous.nsmul r)
    (by simp [h.one, h.pos.ne']) h.pos (Subtype.dense_iff.2 (dense.trans (closure_mono fun k ⟨hk, Z, neat, eq⟩ =>
      ⟨⟨k, hk⟩, ⟨Z, neat, by simp [eq]⟩, rfl⟩)))
  rw [← Nat.cast_smul_eq_nsmul ℂ, dot_smul_left] at le
  refine h.eq_of_one_le cont (dot_irreducible μ h.isOpen irr cont) (le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 h.pos)) ▸ irr.isTrace
  simpa [mul_left_comm] using le

theorem isTrace_of_dvd (h : IsBlock μ S r f) (dvd : ∀ χ, IsSummand S χ (r • f) → Continuous χ → ∃ m : ℤ, r * m = χ 1) :
    IsTrace S f := by
  have := finiteIndex h.isOpen
  obtain ⟨_ | N, χ, hχ, eq⟩ := h.isTrace_smul.exists_eq_sum
  · simpa [h.one, h.pos.ne'] using congrFun eq 1
  obtain ⟨irr, sum⟩ := hχ 0
  have cont := sum.continuous (h.continuous.nsmul r)
  obtain ⟨m, hm⟩ := dvd _ sum cont
  obtain ⟨d, hd, -⟩ := irr.isTrace.exists_rank
  have pos : 0 < m := by
    have ne := irr.one_ne_zero
    rw [hd] at hm ne
    norm_cast at hm ne
    exact pos_of_mul_pos_right (a := (r : ℤ)) (by omega) (by omega)
  have eq := congrArg (starRingEnd ℂ) (mul_left_cancel₀ (Nat.cast_ne_zero.2 h.pos.ne') ((h.dot_summand sum).trans hm.symm))
  simp only [map_mul, map_natCast, map_intCast, conj_dot] at eq
  exact h.eq_of_one_le cont (dot_irreducible μ h.isOpen irr cont) (by rw [eq]; exact_mod_cast pos) ▸ irr.isTrace

theorem isTrace_of_restrict (h : IsBlock μ S r f) (le : T ≤ S) (h' : IsBlock μ T r (res T f))
    (tr : IsTrace T (res T f)) : IsTrace S f := h.isTrace_of_dvd fun χ sum cont => by
  have sum' := sum.restrict le
  rw [show res T (r • f) = r • res T f from Set.indicator_const_smul _ r f] at sum'
  obtain ⟨m, hm⟩ := exists_dot_eq μ h'.isOpen sum'.left (continuous_res h'.isOpen cont) tr h'.continuous
  exact ⟨m, by simpa [hm, res_of_mem T.one_mem] using h'.dot_summand sum'⟩

theorem isTrace_of_perfect {Q : Type} [Group Q] [Finite Q] {π : K →* Q} (onto : Function.Surjective π)
    (isOpen : IsOpen (π.ker : Set K)) {S : Subgroup Q} (h : IsBlock μ (S.comap π) r f) (ne : S ≠ ⊥) (perfect : ⁅S, S⁆ = S)
    (tr : ∀ T < S, IsTrace (T.comap π) (res (T.comap π) f)) : IsTrace (S.comap π) f := h.isTrace_of_dvd fun χ sum cont => by
  have := Fintype.ofFinite Q
  have hf := h.continuous
  obtain ⟨m, hm⟩ := integral_mem_of_perfect (μ := μ) onto isOpen ne perfect (F := fun k => χ k * conj (f k)) (by fun_prop)
    (fun x hx k => by simp only [h.conj x hx, sum.left.conj x hx]) (A := (Int.castAddHom ℂ).range) fun T lt => by
      have hT := Subgroup.isOpen_mono (Subgroup.ker_le_comap π T) isOpen
      obtain ⟨m, hm⟩ := exists_dot_eq μ hT (sum.left.restrict (Subgroup.comap_mono lt.le)) (continuous_res hT cont)
        (tr T lt) (continuous_res hT hf)
      refine ⟨m, (Int.cast_natCast m).trans (hm.symm.trans (congrArg _ (integral_congr_ae (.of_forall fun k => ?_))))⟩
      by_cases hk : k ∈ T.comap π
      exacts [by simp [res_of_mem hk], by simp [res_of_notMem hk]]
  rw [res, Set.indicator_eq_self.2 (Function.support_subset_iff'.2 fun k hk => by simp [h.zero k hk])] at hm
  exact ⟨m, (congrArg _ hm).trans (h.dot_summand sum)⟩

end IsBlock

end FontaineMazurTheory.Character
