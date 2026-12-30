import Gln.GaussianModel.Varieties.BlockProducts
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HilbertPolynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties
open MvPolynomial GaussianCohomology RamanujanBound RamanujanBound.Variety Module Filter Asymptotics

theorem finrank_prod_le {k B ι : Type} [Field k] [CommRing B] [Algebra k B] (V : ι → Submodule k B) (h : ∀ i, (V i).FG) (s : Finset ι) :
    (∏ i ∈ s, V i).FG ∧ finrank k ↥(∏ i ∈ s, V i) ≤ ∏ i ∈ s, finrank k (V i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Submodule.one_eq_span]; exact ⟨Submodule.fg_span_singleton _, (finrank_span_le_card _).trans (by simp)⟩
  | cons i s n ih =>
    have := Module.Finite.iff_fg.2 ih.1; have := Module.Finite.iff_fg.2 (h i)
    rw [Finset.prod_cons, Finset.prod_cons]
    refine ⟨(h i).mul ih.1, ?_⟩
    rw [← Submodule.mulMap_range]
    exact (LinearMap.finrank_range_le _).trans (finrank_tensorProduct.trans_le (Nat.mul_le_mul_left _ ih.2))

theorem exists_finrank_deg_le {k : Type} [Field k] {X : Variety k} [X.Projective] {d h} (p : X.PureDim d) (a : X.Polarises h) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, finrank k (X.deg (n • h)) ≤ C * (n + 1) ^ d := by
  have c : X.Coherent X.O := .of_finite
  obtain ⟨P, l, e⟩ := c.exists_polynomial (fun x _ => p.dim_le x) 0 h
  have : (fun n : ℕ => (finrank k (X.deg (n • h)) : ℝ)) =O[atTop] fun n => (n + 1 : ℝ) ^ d := by
    refine ((Polynomial.isBigO_atTop_of_degree_le (P.map (algebraMap ℚ ℝ)) ((.X + .C 1) ^ d) ?_).comp_tendsto
      tendsto_natCast_atTop_atTop).congr' ?_ (.of_forall (by simp))
    · rw [Polynomial.degree_pow, Polynomial.degree_X_add_C]; simpa using Polynomial.degree_le_of_natDegree_le l
    · filter_upwards [a.eventually_good X.O 0] with n g
      have := e n
      rw [natCast_zsmul, g.euler, zero_add] at this
      exact (Polynomial.eval_natCast_map ..).trans (by simp [← show (finrank k (X.deg (n • h)) : ℚ) = P.eval (n : ℚ) from mod_cast this])
  obtain ⟨C, pos, b⟩ := bound_of_isBigO_nat_atTop this
  exact ⟨C, pos, fun n => by simpa [abs_of_pos (n.cast_add_one_pos (α := ℝ))] using b (x := n) (by positivity)⟩

namespace Embedded
variable {X : Variety Qbar} {S : Blocks} (e : Embedded X S)

def linear (i : S.ι) : Submodule Qbar X.A := .span Qbar (.range (e.system i).val)

theorem linear_pow_le (i) (n : ℕ) : e.linear i ^ n ≤ X.deg (n • (e.system i).deg) := by
  induction n with
  | zero => simpa [Submodule.one_le] using X.one_mem
  | succ n ih => exact Submodule.mul_le.2 fun _ a _ b => X.mul_mem (ih a) (Submodule.span_le.2 (Set.range_subset_iff.2 (e.system i).mem) b) (succ_nsmul ..).symm

theorem deg_le_prod (g) : X.deg (e.degree g) ≤ ∏ i, e.linear i ^ (g i).toNat := by
  have mem {ι : Type} (s : Finset ι) {V : ι → Submodule Qbar X.A} {x : ι → X.A} (h : ∀ i, x i ∈ V i) : ∏ i ∈ s, x i ∈ ∏ i ∈ s, V i := by
    induction s using Finset.cons_induction with
    | empty => exact Submodule.one_le.1 le_rfl
    | cons i s _ ih => simpa only [Finset.prod_cons] using Submodule.mul_mem_mul (h i) ih
  rw [e.deg_eq]
  rintro _ ⟨f, h, rfl⟩
  rw [f.as_sum, map_sum]
  refine sum_mem fun d m => ?_
  rw [monomial_eq, ← smul_eq_C_mul, map_smul, Finsupp.prod_pow, Fintype.prod_sigma, AlgHom.toLinearMap_apply, map_prod]
  refine Submodule.smul_mem _ _ (mem _ fun i => ?_)
  have : g i = ((∑ j, d ⟨i, j⟩ : ℕ) : ℤ) := by
    simp [← h (mem_support_iff.1 m), Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sigma, Pi.single_apply]
  rw [this, Int.toNat_natCast, ← Finset.prod_pow_eq_pow_sum, map_prod]
  exact mem _ fun j => map_pow e.reduce .. ▸ Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self (f := (e.system i).val) j)) _

theorem exists_finrank_linear_le (i) : ∃ C > (0 : ℝ), ∀ n : ℕ, finrank Qbar ↥(e.linear i ^ n) ≤ C * (n + 1) ^ (S.factor i).d := by
  obtain ⟨Y, ⟨o⟩⟩ : ∃ Y : Variety Qbar, Nonempty (Embedded Y (S.factor i).blocks) := ⟨_, ⟨Blocks.embedded ..⟩⟩
  refine (exists_finrank_deg_le o.smooth.2 (o.polarises (u := 1) (by simp))).imp fun C h => ⟨h.1, fun n => le_trans (Nat.cast_le.2 ?_) (h.2 n)⟩
  let φ := (o.lift (fun _ => e.system i) fun _ => e.aeval_system i).alg
  have : e.linear i = (o.linear ()).map φ.toLinearMap := by
    rw [linear, linear, Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span _ <| .range ·) (funext fun j => ((o.lift_reduce (fun _ => e.system i) (fun _ => e.aeval_system i) (.X ⟨(), j⟩)).trans (aeval_X ..)).symm)
  rw [this, ← Submodule.map_pow]
  have := Module.Finite.iff_fg.2 (Y.fg_deg (n • o.unit 1))
  exact have := Submodule.finiteDimensional_of_le (S₂ := Y.deg (n • o.unit 1)) (o.linear_pow_le () n)
    (Submodule.finrank_map_le ..).trans (Submodule.finrank_mono (o.linear_pow_le () n))

theorem exists_finrank_le (L : S.ι → ℝ) : ∃ C > (0 : ℝ), ∀ (u : S.ι → ℕ) (g : S.ι → ℤ), (∀ i, 0 < u i) → (∀ i, g i ≤ L i * u i) →
    finrank Qbar (X.deg (e.degree g)) ≤ C * S.vol (u ·) := by
  choose C pos h using e.exists_finrank_linear_le
  refine ⟨∏ i, C i * (|L i| + 1) ^ (S.factor i).d, Finset.prod_pos fun i _ => mul_pos (pos i) (by positivity), fun u g p l => ?_⟩
  obtain ⟨fg, b⟩ := finrank_prod_le (fun i => e.linear i ^ (g i).toNat) (fun _ => (Submodule.fg_span (Set.finite_range _)).pow _) .univ
  have := Module.Finite.iff_fg.2 fg
  refine (Nat.cast_le.2 ((Submodule.finrank_mono (e.deg_le_prod g)).trans b)).trans ?_
  rw [Nat.cast_prod, Blocks.vol, ← Finset.prod_mul_distrib]
  gcongr with i
  rw [mul_assoc, ← mul_pow]
  refine (h ..).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (pos i).le)
  rw [add_mul, one_mul, ← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max]
  exact add_le_add (max_le ((l i).trans (by gcongr; exact le_abs_self _)) (by rw [Int.cast_zero]; positivity)) (Nat.one_le_cast.2 (p i))

end Embedded

namespace Blocks
variable (S : Blocks)

abbrev sections (g : S.ι → ℤ) : Submodule Qbar S.Ring := (S.forms Qbar g).map S.reduce.toLinearMap

instance (g) : Module.Finite Qbar (S.sections g) := Module.Finite.iff_fg.2 ((S.var Qbar).fg_deg g)

theorem exists_finrank_le (L : S.ι → ℝ) : ∃ C > (0 : ℝ), ∀ (u : S.ι → ℕ) (g : S.ι → ℤ), (∀ i, 0 < u i) → (∀ i, g i ≤ L i * u i) →
    finrank Qbar (S.sections g) ≤ C * S.vol (u ·) := (S.embedded Qbar).exists_finrank_le L

theorem exists_finrank_ceil_le (a : S.ι → ℝ) : ∃ C > (0 : ℝ), ∀ u : S.ι → ℕ, (∀ i, 0 < u i) →
    finrank Qbar (S.sections fun i => ⌈a i * u i⌉) ≤ C * S.vol (u ·) :=
  (S.exists_finrank_le (a · + 1)).imp fun _ h => ⟨h.1, fun u p => h.2 u _ p fun i => by
    linarith [Int.ceil_lt_add_one (a i * u i), Nat.one_le_cast (α := ℝ).2 (p i)]⟩

end Blocks
end GaussianVarieties
