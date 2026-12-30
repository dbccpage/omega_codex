import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.JetExchange
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences

noncomputable section

namespace SteinbergRankThree.Coordinates.Values
open Filter Maass Maass.Adic MvPolynomial Finset

section
variable {R : Type} [CommRing R]

theorem sum_choose (r : Fin 3 →₀ ℕ) : ∑ j ∈ Iic r, (-1 : R) ^ j.degree * ∏ t, ((r t).choose (j t) : R) = if r = 0 then 1 else 0 := by
  have e (n : ℕ) : ∑ k ∈ range (n + 1), (-1 : R) ^ k * n.choose k = if n = 0 then 1 else 0 := by
    simpa using congrArg (Int.cast (R := R)) (Int.alternating_sum_range_choose (n := n))
  trans ∏ t, ∑ k ∈ range (r t + 1), (-1 : R) ^ k * (r t).choose k
  · rw [prod_univ_sum]
    exact sum_equiv Finsupp.equivFunOnFinite (by simp [Finsupp.le_def]) fun j _ => by
      simp [prod_mul_distrib, prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
  simp only [e, Fintype.prod_boole, Finsupp.ext_iff, Finsupp.zero_apply]; congr

theorem taylor_back (f : Pol R) {s : Finset (Fin 3 →₀ ℕ)} (q k) (h : ∀ j ≤ k, j ∈ s) :
    ∑ j ∈ s, (-1) ^ j.degree * (monomial (j + q) 1 * hasse j f).coeff k = if k = q then f.coeff 0 else 0 := by
  simp only [coeff_monomial_mul', one_mul, mul_ite, mul_zero]
  by_cases l : q ≤ k; swap
  · rw [ite_eq_right (by rintro rfl; simp at l)]; exact sum_eq_zero fun j _ => ite_eq_right fun h => l (le_add_self.trans h)
  obtain ⟨r, rfl⟩ := le_iff_exists_add'.1 l
  rw [← sum_filter, show s.filter (· + q ≤ r + q) = Iic r by ext j; simpa using fun l => h j (le_add_right l)]
  trans (∑ j ∈ Iic r, (-1 : R) ^ j.degree * ∏ t, ((r t).choose (j t) : R)) * f.coeff r
  · rw [sum_mul]; refine sum_congr rfl fun j l => ?_
    obtain ⟨c, rfl⟩ := le_iff_exists_add'.1 (mem_Iic.1 l)
    simp [add_assoc, coeff_hasse, mul_assoc]
  rw [sum_choose]; by_cases e : r = 0 <;> simp [e]

end

variable [Datum] {σ : Scale} {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] (z : Fin 3 → F)

abbrev Jet := D × (Fin 3 →₀ ℕ)

def jet (p : Jet) : Pol F →ₗ[F] F := lcoeff F p.2 ∘ₗ (shifted (site z (matL p.1))).toLinearMap

theorem jet_apply (p : Jet) (f) : jet z p f = (shifted (site z (matL p.1)) f).coeff p.2 := rfl

def mover (e : Jet → Pol F) (s : Finset (Fin 3 →₀ ℕ)) (p q : Jet) : Pol F →ₗ[F] Pol F :=
  ∑ j ∈ s, (-1 : F) ^ j.degree • LinearMap.mulRight F (e (q.1, j + q.2)) ∘ₗ hasse j ∘ₗ hasse p.2 ∘ₗ (shifted (site z (matL (p.1 - q.1)))).toLinearMap

theorem coeff_mover (e : Jet → Pol F) (s p q f v n) : (shifted v (mover z e s p q f)).coeff n =
    ∑ j ∈ s, (-1) ^ j.degree * (shifted v (hasse j (hasse p.2 (shifted (site z (matL (p.1 - q.1))) f)) * e (q.1, j + q.2))).coeff n := by
  simp [mover, coeff_sum, -map_sub, -map_mul]

open Classical in
theorem jet_mover {e : Jet → Pol F} {s} {p q r : Jet} (h : ∀ t, ∀ k ≤ r.2, jet z (r.1, k) (e t) = if (r.1, k) = t then 1 else 0)
    (l : r.1 = q.1 → ∀ j ≤ r.2, j ∈ s) (f) : jet z r (mover z e s p q f) = if r = q then jet z p f else 0 := by
  have k (j g) : (shifted (site z (matL r.1)) (g * e (q.1, j))).coeff r.2 =
      (monomial j (if r.1 = q.1 then 1 else 0) * shifted (site z (matL r.1)) g).coeff r.2 := by
    rw [mul_comm, map_mul, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x m => congrArg (· * _) ((h _ x.1 (le_self_add.trans (Finset.HasAntidiagonal.mem_antidiagonal.1 m).le)).trans ?_)
    simp only [coeff_monomial, Prod.mk.injEq]; grind
  simp only [jet_apply, coeff_mover, k, Prod.ext_iff]
  by_cases c : r.1 = q.1; swap; simp [c]
  simp only [c, ite_true, true_and, shifted_hasse]
  rw [taylor_back _ _ _ (l c)]; simp [coeff_hasse, shifted_shifted]

theorem mover_mem_below {e : Jet → Pol F} {d d' : ℝ} {f} (b : f ∈ below F d) (h : ∀ t, e t ∈ below F d') (s p q) : mover z e s p q f ∈ below F (d + d') := by
  rw [mover, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (mul_mem_below (hasse_mem_below (hasse_mem_below (shifted_mem_below b _) _) _) (h _))

variable [IsUltrametricDist F] {z} {ζ : Fin 3 → F} {m : σ → ℕ} {e : σ → Jet → Pol F} {s : σ → Finset (Fin 3 →₀ ℕ)} {p q : σ → Jet} {f : σ → Pol F}
  (n : ∀ i, (s i).Nonempty) (c : ∀ i, matL ((p i).1 - (q i).1) ∈ matricesWithRowsInSubgroup (m i))
include n c

theorem tame_mover (h : ∀ t : σ → Jet, Tame z m fun i => e i (t i)) (t : Tame z m f) : Tame z m fun i => mover z (e i) (s i) (p i) (q i) (f i) := by
  have (i : σ) := (n i).to_subtype
  simp only [Tame, coeff_mover, ← sum_coe_sort (s _)]
  exact moderate_sum_seq fun j => moderate_mul (.of_le_one (by simp))
    ((((t.shifted_site (.of_forall c)).hasse fun i => (p i).2).hasse fun i => j i).mul (h _))

theorem vanishes_mover (h : ∀ t : σ → Jet, Tame z m fun i => shifted ζ (e i (t i))) {A A' : Addr → ℝ} (v : Vanishes z m ζ A f)
    (l : ∀ i, ∀ j ∈ s i, ∀ u, 0 < A' u → A' u * σ.N i + (p i).2.degree + j.degree ≤ A (u + addr ((p i).1 - (q i).1)) * σ.N i) :
    Vanishes z m ζ A' fun i => mover z (e i) (s i) (p i) (q i) (f i) := by
  have (i : σ) := (n i).to_subtype
  simp only [Vanishes, coeff_mover, ← sum_coe_sort (s _)]
  refine null_sum_seq fun j => null_mul (.of_le_one (by simp)) (Vanishes.mul (vanishes_iff.2 fun C => ?_) (h _))
  filter_upwards [vanishes_iff.1 v C] with i v a ha k hk
  have l := l i _ (j i).2 (addr a) (pos_of_mul_pos_left (hk.trans_le' (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have v := v (a + ((p i).1 - (q i).1)) (by rw [map_add]; exact add_mem ha (c i)) (k + j i + (p i).2) (by simp only [map_add]; push_cast; linarith)
  simp only [shifted_hasse, coeff_hasse, norm_mul, shifted_shifted]
  grw [IsUltrametricDist.norm_natCast_le_one, IsUltrametricDist.norm_natCast_le_one, one_mul, one_mul, add_right_comm, ← map_add, ← map_add]
  exact v

end SteinbergRankThree.Coordinates.Values
