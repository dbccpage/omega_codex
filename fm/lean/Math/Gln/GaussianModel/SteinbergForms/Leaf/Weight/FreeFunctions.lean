import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Period.MooreDeterminant
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.SmithNormalForm
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter MvPolynomial
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {S ι : Type} {𝒰 : Ultrafilter S} {t : ι → S → ℂ_[ℓ]}

theorem exists_pow_near {c : ℂ_[ℓ]} (h : ‖c‖₊ ≤ 1) : ∃ i j : ℕ, i ≠ j ∧ ‖c ^ i - c ^ j‖₊ < 1 := by
  obtain ⟨a, d⟩ := (InC.dense (K := Cl)).exists_dist_lt c one_pos
  replace d : ‖c - toC a‖₊ < 1 := (dist_eq_norm ..).ge.trans_lt d
  have l := (nn_le_iff d.le).1 h
  have e (i : ℕ) : ‖c ^ i - toC a ^ i‖₊ < 1 := by
    rw [← geom_sum₂_mul, nnnorm_mul]
    exact mul_lt_of_le_one_of_lt (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun _ _ => by simpa using mul_le_one' (pow_le_one' h _) (pow_le_one' l _)) d
  obtain ⟨𝕜, m⟩ := (Coef.eventually_mem a).exists
  obtain ⟨_, -, φ, s, t⟩ := (𝕜.isCompact_le 1).tendsto_subseq (x := (a ^ ·)) fun i => ⟨pow_mem m i, (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) ((norm_toC a).ge.trans l))⟩
  obtain ⟨i, k⟩ := Metric.cauchySeq_iff'.1 t.cauchySeq 1 one_pos
  have : ‖toC (a ^ φ (i + 1) - a ^ φ i)‖₊ < 1 := (norm_toC _).trans_lt ((dist_eq_norm ..).ge.trans_lt (k (i + 1) (by simp)))
  exact ⟨_, _, (s i.lt_add_one).ne', by simpa using nn_sub_lt (nn_add_lt (e (φ (i + 1))) this) (e (φ i))⟩

theorem Free.eventually_norm {E : Type} [NormedField E] {t : ι → S → E} {l : Filter S} (h : Free l t) (i) : ∀ᶠ z in l, ‖t i z‖₊ = 1 := by simpa using h (X i) (by simp)

theorem Free.of_near {E : Type} [NormedField E] [IsUltrametricDist E] {t g : ι → S → E} [Finite ι] {l : Filter S} (h : Free l t) (k : ∀ i, ∀ᶠ z in l, ‖t i z - g i z‖₊ < 1) : Free l g := fun F o => by
  filter_upwards [h F o, eventually_all.2 k, eventually_all.2 h.eventually_norm] with z e k b
  suffices ∀ F : MvPolynomial ι ℤ, ‖aeval (g · z) F‖₊ ≤ 1 ∧ ‖aeval (t · z) F - aeval (g · z) F‖₊ < 1 from
    (this F).1.eq_of_not_lt fun l => (nn_add_lt (this F).2 l).ne (by simpa)
  intro F; induction F using MvPolynomial.induction_on with
  | C a => simpa using IsUltrametricDist.nnnorm_intCast_le_one ..
  | add _ _ a b => simpa [add_sub_add_comm] using ⟨nn_add_le a.1 b.1, nn_add_lt a.2 b.2⟩
  | mul_X F i a =>
    refine ⟨by simpa using mul_le_one' a.1 ((nn_le_iff (k i).le).1 (b i).le), ?_⟩
    convert nn_add_lt (r := 1) (a := (aeval (t · z) F - aeval (g · z) F) * t i z) (by simpa [b] using a.2)
      (((nnnorm_mul ..).trans_le (mul_le_of_le_one_left' a.1)).trans_lt (k i)) using 2
    simp; ring

theorem Free.eventually_ne (h : Free (𝒰 : Filter S) t) {P : MvPolynomial ι ℂ_[ℓ]} (o : P ≠ 0) : ∀ᶠ z in 𝒰, aeval (t · z) P ≠ 0 := by
  classical
  let B : Subring (S → ℂ_[ℓ]) :=
    { carrier := {f | ∀ᶠ z in 𝒰, ‖f z‖₊ ≤ 1}
      mul_mem' a b := (a.and b).mono fun _ h => by simpa using mul_le_one' h.1 h.2
      add_mem' a b := (a.and b).mono fun _ h => nn_add_le h.1 h.2
      one_mem' := by simp
      zero_mem' := by simp
      neg_mem' := by simp }
  obtain ⟨E, _, ψ, e⟩ : ∃ (E : Type) (_ : Field E) (ψ : B →+* E), ∀ f, ψ f = 0 ↔ ∀ᶠ z in 𝒰, ‖f.1 z‖₊ < 1 := by
    let I : Ideal B :=
      { carrier := {f | ∀ᶠ z in 𝒰, ‖f.1 z‖₊ < 1}
        add_mem' a b := (a.and b).mono fun _ h => nn_add_lt h.1 h.2
        zero_mem' := by simp
        smul_mem' c _ a := (a.and c.2).mono fun z h => ((nnnorm_mul (c.1 z) _).trans_le (mul_le_of_le_one_left' h.2)).trans_lt h.1 }
    have : I.IsPrime := ⟨I.ne_top_iff_one.2 fun h => by simpa using h.exists, fun h => Ultrafilter.eventually_or.1 <| Eventually.mono h fun z h => by
      contrapose! h; simpa using one_le_mul h.1 h.2⟩
    exact ⟨I.ResidueField, _, algebraMap .., fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  have : CharP E ℓ := (CharP.charP_iff_prime_eq_zero ell_prime).2 <| map_natCast ψ ℓ ▸ (e _).2 (.of_forall fun _ => (Roots.norm_ell (K := ℂ_[ℓ])).trans_lt ell_inv_lt)
  let := ZMod.algebra E ℓ
  let T (i) : B := ⟨t i, (h.eventually_norm i).mono fun _ => le_of_eq⟩
  have i : AlgebraicIndependent (ZMod ℓ) (ψ <| T ·) := algebraicIndependent_iff.2 fun F z => by_contra fun o => by
    obtain ⟨F, rfl⟩ := map_surjective (Int.castRingHom (ZMod ℓ)) ZMod.intCast_surjective F
    obtain ⟨z, a, b⟩ := (((e (aeval T F)).1 ((comp_aeval_apply T ψ.toIntAlgHom F).trans ((aeval_map_algebraMap (ZMod ℓ) ..).symm.trans z))).and (h F o)).exists
    let := Ring.toIntAlgebra ℂ_[ℓ]
    exact a.ne ((congrArg _ (comp_aeval_apply T ((Pi.evalRingHom _ z).comp B.subtype).toIntAlgHom F)).trans b)
  obtain ⟨a, m, M⟩ := P.support.exists_max_image (‖P.coeff ·‖₊) (support_nonempty.2 o)
  have l (b) : ‖P.coeff b / P.coeff a‖₊ ≤ 1 := by
    by_cases h : P.coeff b = 0; exacts [by simp [h], by simpa using div_le_one_of_le₀ (M b (by simpa)) zero_le]
  let C (b) : B := ⟨fun _ => P.coeff b / P.coeff a, .of_forall fun _ => l b⟩
  let c (b) : algebraicClosure (ZMod ℓ) E := ⟨ψ (C b), by
    obtain ⟨i, j, n, h⟩ := exists_pow_near (l b)
    exact mem_algebraicClosure_iff.2 ⟨.X ^ i - .X ^ j, fun e => by simpa [n] using congrArg (·.coeff i) e, by simpa using (e (C b ^ i - C b ^ j)).2 (.of_forall fun _ => h)⟩⟩
  refine Ultrafilter.eventually_not.2 fun z => ?_
  have := i.algebraicClosure.eq_zero_of_aeval_eq_zero (∑ b ∈ P.support, monomial b (c b)) <| by
    simpa [aeval_monomial, c, Finsupp.prod] using (e (∑ b ∈ P.support, C b * ∏ i ∈ b.support, T i ^ b i)).2 <| z.mono fun z h => by
      rw [aeval_eq_eval, eval_eq] at h; simp [C, T, div_mul_eq_mul_div, ← Finset.sum_div, h]
  rw [mem_support_iff] at m
  obtain ⟨z, k⟩ := ((e (C a)).1 (by simpa [coeff_sum, m, c, Subtype.ext_iff] using congrArg (·.coeff a) this)).exists
  simp [C, m] at k

end SteinbergForms.Leaf
