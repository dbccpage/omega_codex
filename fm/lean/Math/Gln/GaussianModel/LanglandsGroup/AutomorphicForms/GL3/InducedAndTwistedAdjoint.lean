import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations
import Gln.GaussianModel.Foundations.Motives.Arithmetic.RegularRepresentation
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

namespace LanglandsGroupTheory.RankThree
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory.Statement
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (primesAbove eventually_primesAbove)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {d : ℕ} {γ : ℕ → Multiset ℂ}

theorem roots_of_traces {A : Matrix (Fin d) (Fin d) ℂ} {t : Multiset ℂ} (h : ∀ j : ℕ, (A ^ j).trace = (t.map (· ^ j)).sum) : A.charpoly.roots = t :=
  Motives.Arithmetic.eq_of_power_sums fun j => (Motives.Induction.trace_pow A j).symm.trans (h j)

theorem charpoly_of_isConj {a b : Matrix.unitaryGroup (Fin d) ℂ} (h : IsConj a b) : b.1.charpoly = a.1.charpoly := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]

theorem pnorm_rat {p} {v : Place ℚ} (m : v ∈ primesAbove ℚ p) : pnorm v = p := by
  obtain ⟨f, a, b, e⟩ := Maass.Legs.exists_pnorm_eq_pow (Maass.Legs.mem_primesAbove.1 m)
  obtain rfl : f = 1 := by rw [Module.finrank_self] at b; omega
  exact e.trans (pow_one _)

theorem represents_rat {β : Place ℚ → Multiset ℂ} (h : Represents Θ β) (ρ : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ)
    (k : ∀ᶠ p : Nat.Primes in cofinite, ∃ z, IsFrobenius N p z ∧ (ρ z).1.charpoly.roots = γ p) : Represents Θ fun v : Place ℚ => γ (pnorm v) := by
  obtain ⟨⟨Y, M⟩, ⟨⟨Λ⟩, -⟩, le⟩ := (h.eventually.and (Maass.Legs.eventually_le_covers N)).exists
  obtain ⟨f, r⟩ := Maass.Legs.exists_restricts M N le
  refine ⟨Y, M, Λ, d, (ρ.comp f).comp ⟨Λ.group.subtype, continuous_subtype_val⟩, eventually_primesAbove.1 ?_⟩
  filter_upwards [k, eventually_conj N ρ Motives.Local.noSmall_unitary] with p ⟨z, frob, e⟩ conj v m u ⟨_, q, θ, n, frob', pow⟩
  obtain rfl : q = p := Subtype.ext ((pnorm_rat n).symm.trans (pnorm_rat m))
  rw [primeDegree, pnorm_rat m, ArithmeticFunction.cardFactors_apply_prime q.2, pow_one] at pow
  obtain ⟨g, c⟩ := conj z _ frob (frob'.restrict r)
  rw [pnorm_rat m, ← e]
  exact congrArg _ (charpoly_of_isConj (isConj_iff.2 ⟨ρ g, by simpa [← pow] using! c.symm⟩))

theorem represents_induced {k : Type} [Field k] [NumberField k] {ψ : Place k → ℂ} (h : Represents Θ fun v => {ψ v})
    (e : ∀ᶠ p : Nat.Primes in cofinite, 0 ∉ γ p ∧ ∀ s : ℂ,
      ((γ p).map fun z => 1 - z * (p.1 : ℂ) ^ (-s)).prod = ∏ v ∈ primesAbove k p, (1 - ψ v * (pnorm v : ℂ) ^ (-s))) :
    Represents Θ fun v : Place ℚ => γ (pnorm v) := h.induce <| e.mono fun p ⟨zero, e⟩ w m => by
  rw [pnorm_rat m]
  refine ⟨zero, fun x => ?_⟩
  obtain rfl | ne := eq_or_ne x 0
  · simp [(primeDegree_pos _).ne']
  obtain ⟨s, rfl⟩ : ∃ s : ℂ, (p.1 : ℂ) ^ (-s) = x := ⟨-(Complex.log x / (Real.log p.1 : ℝ)), by
    rw [neg_neg, Complex.cpow_def_of_ne_zero (mod_cast p.2.ne_zero), ← Complex.natCast_log,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 p.2.log_pos.ne'), Complex.exp_log ne]⟩
  exact (e s).trans (Finset.prod_congr rfl fun v m => by
    rw [pnorm_eq_pow m, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]; simp)

theorem symmetric_pair (a b : ℂ) : symmetric 2 {a, b} = {a * a, a * b, b * b} := by
  classical
  have (s : Multiset ℂ) (two : s.card = 2) : ∃ x y, s = {x, y} ∧ symmetric 2 s = {x * x, x * y, y * y} := by
    have e : Fin 2 ≃ s := (Fintype.equivFinOfCardEq (s.card_coe.trans two)).symm
    refine ⟨e 0, e 1, ?_, ?_⟩
    · exact s.map_univ_coe.symm.trans (by rw [← Multiset.map_univ_val_equiv e]; rfl)
    rw [symmetric, ← Multiset.map_univ_val_equiv (Sym.equivCongr e),
      show (Finset.univ : Finset (Sym (Fin 2) 2)).val = {⟨{0, 0}, rfl⟩, ⟨{0, 1}, rfl⟩, ⟨{1, 1}, rfl⟩} by decide]
    change ({(e 0).1 * ((e 0).1 * 1), (e 0).1 * ((e 1).1 * 1), (e 1).1 * ((e 1).1 * 1)} : Multiset ℂ) = _
    simp only [mul_one]
  obtain ⟨x, y, e, h⟩ := this {a, b} rfl
  obtain ⟨rfl, k⟩ | ⟨-, c, k, l⟩ := Multiset.cons_eq_cons.1 e
  · rwa [← Multiset.singleton_inj.1 k] at h
  obtain ⟨⟨rfl, -⟩, rfl, -⟩ := And.intro ((Multiset.singleton_eq_cons_iff _).1 k) ((Multiset.singleton_eq_cons_iff _).1 l)
  rw [h, mul_comm b y]
  exact Multiset.coe_reverse [_, _, _]

theorem eventually_ne_zero {E : Type} [Field E] [NumberField E] {α : Place E → Multiset ℂ} (h : Represents Θ α) : ∀ᶠ v in cofinite, 0 ∉ α v := by
  obtain ⟨_, _, Λ, _, ρ, h⟩ := h
  filter_upwards [h, Λ.eventually_exists] with v h ⟨u, frob⟩ m
  exact (Matrix.UnitaryGroup.det_isUnit (ρ u)).ne_zero (by rw [Matrix.det_eq_prod_roots_charpoly, h u frob, Multiset.prod_eq_zero m])

theorem represents_adjoint {α β μ ν : Place ℚ → ℂ} {t : Place ℚ → Multiset ℂ} (h : Represents Θ fun v => {α v, β v}) (m : Represents Θ fun v => {μ v})
    (n : Represents Θ fun v => {ν v}) (e : ∀ᶠ v in cofinite, (t v).map (μ v * ·) = ({α v / β v, 1, β v / α v} : Multiset ℂ).map (ν v * ·)) :
    Represents Θ t := (((h.symmetric 2).tensor (h.exterior 2).dual).tensor (n.tensor m.dual)).congr <| by
  filter_upwards [e, eventually_ne_zero h, eventually_ne_zero m] with v e a m
  obtain ⟨a, b⟩ : α v ≠ 0 ∧ β v ≠ 0 := by simpa [eq_comm] using a
  replace m : μ v ≠ 0 := by simpa [eq_comm] using m
  replace e := congr(($e).map ((μ v)⁻¹ * ·))
  simp only [Multiset.map_map, Function.comp_def, inv_mul_cancel_left₀ m, Multiset.map_id'] at e
  rw [e, symmetric_pair, show exterior 2 {α v, β v} = {α v * (β v * 1)} from rfl]
  change ({_, _, _} : Multiset ℂ) = {_, _, _}
  congr 1 <;> [skip; congr 1] <;> [skip; skip; congr 1] <;> dsimp only <;> field_simp

end LanglandsGroupTheory.RankThree
