import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius

noncomputable section
namespace ShtukaTheory
open Abelian NumberField

variable {p q : ℕ} {σ τ : GalQ} {v : AbsoluteValue Qbar ℝ}

theorem AlgebraicPrime.IsFrob.toAbs {v : AlgebraicPrime} (h : v.IsFrob σ) : Abelian.IsFrob v.abs v.p σ := fun _ => h.abs_lt

theorem AlgebraicPrime.IsInertia.toAbs {v : AlgebraicPrime} (h : v.IsInertia σ) : Abelian.IsFrob v.abs 1 σ :=
  fun _ k => by simpa using h.abs_lt k

namespace Abelian

theorem IsFrob.isFrob_of_isFrob_abs {v : AlgebraicPrime} (hp : v.p.Prime) (h : IsFrob v.abs v.p σ) : v.IsFrob σ :=
  ⟨hp, fun _ k => h _ (AlgebraicPrime.abs_le_one hp k)⟩

theorem IsFrob.isInertia {v : AlgebraicPrime} (hp : v.p.Prime) (h : IsFrob v.abs 1 σ) : v.IsInertia σ :=
  ⟨hp, fun _ k => by simpa using h _ (AlgebraicPrime.abs_le_one hp k)⟩

theorem IsPrimeOver.abs_le_one (h : IsPrimeOver p v) {x : Qbar} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let O : ValuationSubring Qbar :=
    { carrier := {x | v x ≤ 1}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' a b := (h.ultra _ _).trans (max_le a b)
      mul_mem' {x y} a b := (v.map_mul x y).trans_le ((mul_le_of_le_one_left (v.nonneg _) a).trans b)
      neg_mem' := by simp
      mem_or_inv_mem' x := (le_total (v x) 1).imp_right fun h => by simpa using inv_le_one_of_one_le₀ h }
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (K := Qbar) hx.tower_top
  exact y.2

theorem IsPrimeOver.exists_algebraicPrime (h : IsPrimeOver p v) : ∃ w : AlgebraicPrime, w.p = p ∧ w.abs = v := by
  let P : Ideal (𝓞 Qbar) :=
    { carrier := {x | v x < 1}
      zero_mem' := by simp
      add_mem' a b := (h.ultra _ _).trans_lt (max_lt a b)
      smul_mem' c x a := (v.map_mul c x).trans_lt
        ((mul_le_of_le_one_left (v.nonneg _) (h.abs_le_one c.2)).trans_lt a) }
  have mem {x : 𝓞 Qbar} : x ∈ P ↔ v x < 1 := Iff.rfl
  have : P.IsPrime := by
    refine ⟨by simp [Ideal.ne_top_iff_one, mem], fun {x y} e => ?_⟩
    simp only [mem] at e ⊢
    by_contra! n
    exact (one_le_mul_of_one_le_of_one_le n.1 n.2).not_gt ((v.map_mul x y).symm.trans_lt e)
  have one : (1 : ℝ) < p := by exact_mod_cast h.prime.one_lt
  obtain ⟨w, rfl, e⟩ := AlgebraicPrime.exists_of_ideal h.prime P
    (mem.2 <| by simpa [h.apply_eq] using inv_lt_one_of_one_lt₀ one)
  have e {x} (hx : IsIntegral ℤ x) : v x < 1 ↔ w.abs x < 1 := e ⟨x, hx⟩
  have key (a) (ha : w.abs a ≤ 1) : v a < 1 ↔ w.abs a < 1 := by
    obtain ⟨b, hb, u, k⟩ := AlgebraicPrime.exists_mul_isIntegral h.prime ha
    have u' : v b = 1 := (h.abs_le_one hb).antisymm (not_lt.1 fun l => ((e hb).1 l).ne u)
    simpa [u, u'] using e k
  obtain ⟨c, -, k⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 <|
    (AbsoluteValue.isEquiv_iff_lt_one_iff (v := v) (w := w.abs)).2 fun a => by
      rcases le_or_gt (w.abs a) 1 with ha | ha
      · exact key a ha
      have l : w.abs a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ha
      have := (key a⁻¹ l.le).2 l
      rw [map_inv₀, inv_lt_one₀ (v.pos (by rintro rfl; norm_num at ha))] at this
      exact iff_of_false this.not_gt ha.not_gt
  have := congrFun k w.p
  rw [h.apply_eq, AlgebraicPrime.abs_p h.prime] at this
  obtain rfl : c = 1 := (Real.rpow_right_inj (by positivity) (inv_lt_one_of_one_lt₀ one).ne).1
    (this.trans (Real.rpow_one _).symm)
  exact ⟨w, rfl, AbsoluteValue.ext fun a => by simpa using (congrFun k a).symm⟩

end Abelian
end ShtukaTheory
