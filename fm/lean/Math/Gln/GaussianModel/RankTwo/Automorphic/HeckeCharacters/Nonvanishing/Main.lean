import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.Nonvanishing.Twist
import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.Nonvanishing.Landau
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.MeanSquare
import Gln.GaussianModel.RankTwo.Automorphic.Primes.RiemannRamanujan
import Gln.GaussianModel.RankTwo.Automorphic.Primes.HeckeResidues
import Gln.GaussianModel.RankTwo.Automorphic.Primes.ConvolutionPole

noncomputable section
namespace Automorphic
open Filter Topology ComplexConjugate Primes
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F}

namespace Opposite

theorem exists_zeta (S : Finset (Place F)) : ∃ Z, Differentiable ℂ Z ∧ ∀ s, 1 < s.re → HasValue S (fun _ _ => 1) s (Z s / (s - 1)) := by
  classical
  obtain ⟨m, τ, E, h⟩ := (1 : Hecke F).exists_E
  obtain ⟨rfl, t⟩ := h.isPower_iff.1 GaussianFoundations.Statement.Hecke.isPower_one
  refine ⟨_, h.mild.1.mul (differentiable_poly 0 S 1 1), fun s l => ?_⟩
  obtain ⟨a, p, q⟩ := hasValue_pow (S := S) (α := 1) l (fun v _ => by simpa using (one_lt_pnorm v).le) (by simpa using summable_pnorm F l)
  have k : HasProd (fun v : Place F => (poly 0 v 1 1 s)⁻¹) _ := ((1 : Hecke F).hasProd l).congr_fun fun v => by
    simp [poly, GaussianFoundations.Statement.Hecke.term_apply, GaussianFoundations.Statement.Hecke.one_χ v.ne_bot, Complex.cpow_neg]
  have := q.unique ((hasProd_change (p := fun _ => True) (q := (· ∉ S)) (S := S) (poly 0 · 1 1 s) (poly 0 · 1 1 s)
    ((Equiv.subtypeUnivEquiv fun _ => trivial).hasProd_iff.2 k :) (fun _ o => ⟨trivial, o, rfl⟩)
    fun _ _ => poly_unit (by simp) (one_pos.trans l)).congr_fun (by simp [poly]))
  have n : s - 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simpa)
  simpa [this, h.eq l, ← t, Finset.filter_not, mul_assoc, n] using p

variable [HasStandard] [HasSaving] [HasFourth]

theorem hasValue_form {S : Finset (Place F)} {s : ℂ} (o : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) (l : 1 < s.re) :
    HasValue S (fun v k => f.α v ^ k + f.β v ^ k) s (partialL f S s) := by
  have k (α : Place F → ℂ) (g : ∀ v ∉ S, ‖α v‖ < √(pnorm v : ℝ)) (le : ∀ v, ‖α v‖ ≤ rootSize f v) := hasValue_pow (S := S) (α := α) l
    (fun v n => (g v n).le.trans (by simp [(one_lt_pnorm v).le]))
    ((summable_fourth f (j := 1) (by simp) l).of_nonneg_of_le (fun _ => by positivity) fun v => by grw [pow_one, le])
  obtain ⟨b, p, q⟩ := k f.α (fun v n => (generic (o v n)).1) (norm_α_le f)
  obtain ⟨c, r, t⟩ := k f.β (fun v n => (generic (o v n)).2) (norm_β_le f)
  rw [(hasProd_partialL f o l).unique ((q.mul t).congr_fun fun v => by simp [poly, Finset.prod_range_succ])]
  exact p.add r

variable [Known.RankinSelberg] (f)

theorem ne_zero_at_one : ∀ᶠ S in atTop, partialL f S 1 ≠ 0 := by
  filter_upwards [eventually_outside (eventually_level f), Known.RankinSelberg.out f] with S o ⟨G, g, _, e⟩ z
  obtain ⟨Z, y, k⟩ := exists_zeta S
  obtain ⟨L, d, h⟩ : ∃ L, Differentiable ℂ L ∧ ∀ s, 1 < s.re → HasValue S (fun v k => f.α v ^ k + f.β v ^ k) s ((s - 1) * L s) := by
    refine ⟨_, differentiableOn_univ.1 ((Complex.differentiableOn_dslope (c := 1) univ_mem).2 (differentiable_partialL f S).differentiableOn), fun s l => ?_⟩
    rw [← smul_eq_mul (s - 1), sub_smul_dslope, z, sub_zero]
    exact hasValue_form o l
  refine singular (fun v n => norm_det f (o v n)) (((y.mul d).mul (b := conj ∘ L ∘ conj) fun s => by simpa using (d (conj s)).conj_conj).differentiableOn.mul g) fun s l => ?_
  have n : s - 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simpa)
  have r : HasValue S (fun v k => (‖f.α v ^ k + f.β v ^ k‖ ^ 2 : ℝ)) s (G s / (s - 1)) := ⟨_, (e s l).1.hasSum.congr_fun fun x => by
    simp [logSeries, Known.logTerm, Finset.sum_range_succ, ← Complex.cpow_nat_mul, add_comm]; ring, by rw [(e s l).2, mul_div_cancel_left₀ _ n]⟩
  convert (((k s l).add (h s l)).add (h (conj s) l).star).add r using 1
  · ext v k; simp only [Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_one]; ring
  simp; field_simp

theorem residue_eigenvalue : Residue (f.α + f.β) 0 0 := by
  classical
  obtain ⟨R, o⟩ := (eventually_outside (eventually_level f)).exists
  have one := without_zero (S := R) (c := fun v => sym (f.α v) (f.β v)) fun _ => sym_zero
  obtain ⟨S, E, sub, n⟩ := ((euler_of_moment one (HasSaving.second f o)).and ((eventually_ge_atTop R).and (ne_zero_at_one f))).exists
  replace o v (n : v ∉ S) := o v (mt (@sub v) n)
  have a := (differentiable_partialL f S).analyticAt (1 + (0 : ℝ) * Complex.I)
  refine residue_congr (E.residue (A := fun _ => 1) analyticAt_const (by simp [analyticOrderAt_eq_top, NeBot.ne]) a fun s l => ?_)
    (Eventually.mono (degOne_le R.eventually_cofinite_notMem) fun v (o : v ∉ R) => by simp [o]) ?_
  · have u := (HasSaving.second f o).summable one_le_two l
    rw [one_mul, without_without, Finset.union_eq_left.2 sub, ← coeff_eq]
    rw [show coeff f S = euler fun v => sym (if v ∈ S then 0 else f.α v) (if v ∈ S then 0 else f.β v) from
      congrArg euler (funext fun v => by split <;> rfl)] at u ⊢
    refine ((hasProd_subtype_iff_mulIndicator (f := fun v => (poly 1 v (f.α v) (f.β v) s)⁻¹) (s := {v | v ∉ S})).1 (hasProd_partialL f o l)).unique
      ((hasProd_sym (Complex.ne_zero_of_one_lt_re l) u).congr_fun fun v => ?_)
    by_cases o : v ∈ S
    exacts [by simp [o, eulerFactor_one], by simp [o, factor_eq]]
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticAt_const.analyticOrderAt_eq_zero.2 one_ne_zero, a.analyticOrderAt_eq_zero.2 (by simpa), sub_self]

end Opposite

theorem not_meanSquare_hecke [HasStandard] [HasSaving] [HasFourth] [Known.RankinSelberg] (f : Eigenform F) (ψ : Hecke F) :
    ¬MeanSquare (f.α + f.β + fun v => ψ.χ v.asIdeal) 0 := fun h => by
  obtain ⟨g, e⟩ := Opposite.exists_twist f ψ⁻¹
  have r := Opposite.residue_eigenvalue g
  have m : MeanSquare (g.α + g.β + 1) 0 := h.congr <| Eventually.mono (degOne_le (eventually_not_dvd ψ.ne_bot)) fun v n => by
    have u := ψ.norm_eq _ v.ne_bot (isCoprime_place.2 n)
    rw [← one_mul ‖_‖, ← u, ← Complex.norm_conj, ← norm_mul]; simp [e, mul_add, Complex.conj_mul', u, -norm_mul]
  have := residue_le (((mean_eigenvalue g 0).add (mean_one 0)).add (r.mul 2)) (fun v => by simp [Complex.sq_norm, Complex.normSq_add, -Complex.ofReal_pow])
    (fun _ => sq_nonneg _) ((m 1 one_pos).eventually_le_const (u := 1) (by simp))
  norm_num at this

end Automorphic
