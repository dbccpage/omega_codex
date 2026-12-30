import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.Roots
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.RiemannZerosAndPoles
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.SymmetricPowers

namespace SteinbergRankThree.Full.Cases

open ComplexConjugate Filter Finset Maass.Legs Automorphic.Tower SteinbergRankThree.Full.Statement
open Analysis (Place pnorm Hecke IsChar Weil)
open AutomorphicGLn.Statement (RationalCuspForms)

variable {K G : Type} [Field K] [NumberField K] [Group G] [TopologicalSpace G] {Q : RationalCuspForms} {π : Q.Form} {χ : G → ℂ}

theorem below_eq {v : Place K} {p : Nat.Primes} : AutomorphicGLn.Statement.below v = p.1 ↔ v ∈ primesAbove K p := by
  have e {p : Nat.Primes} (m : v ∈ primesAbove K p) : AutomorphicGLn.Statement.below v = p.1 :=
    congr(($(pnorm_eq_pow m)).minFac).trans (p.2.pow_minFac (degree_pos v).ne')
  obtain ⟨q, m⟩ := exists_mem_primesAbove v
  exact ⟨fun h => (Subtype.ext ((e m).symm.trans h) : q = p) ▸ m, e⟩

theorem isChar_det (h : IsChar 2 χ) : IsChar 1 fun g => (χ g ^ 2 - χ (g ^ 2)) / 2 := by
  obtain ⟨ρ, c, u, t⟩ := h
  refine (Automorphic.isChar_one_iff.2 ⟨c.matrix_det, fun g => CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (u g)), by simp⟩).of_eq rfl fun g => ?_
  simp only [← t, sq, map_mul, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

variable [MeasurableSpace G] (H : Q.RationalCuspFormHypotheses) (W : Weil K G)
include H

theorem riemann_of_weil {κ : Type} {J : Finset κ} {n} (c : IsChar n χ) (γ : Place K → κ → ℂ)
    (roots : ∀ᶠ v in cofinite, (∀ j, ‖γ v j‖ = 1) ∧ ∀ k : ℕ, χ (W.Fr v ^ k) = ∑ j ∈ J, γ v j ^ k)
    (e : ∀ᶠ p : Nat.Primes in cofinite, ∀ s : ℂ, ((Q.α π p).map fun z => 1 - z * (p.1 : ℂ) ^ (-s)).prod =
      ∏ v ∈ primesAbove K p, ∏ j ∈ J, (1 - γ v j * (pnorm v : ℂ) ^ (-s))) : Riemann Q π ∧ Ramanujan Q π := by
  have fin := eventually_cofinite.1 (e.and (eventually_primesAbove.2 roots))
  let S := fin.toFinset.image (·.1)
  have good (p : Nat.Primes) (out : p.1 ∉ S) := not_not.1 fun n => out (mem_image_of_mem _ ((fin.mem_toFinset (a := p)).2 n))
  obtain ⟨L, poles, d, prod, zeros⟩ := W.riemann (J := J) c (fun v => ∃ p : Nat.Primes, p.1 ∉ S ∧ v ∈ primesAbove K p) γ
    (fun v ⟨p, out, m⟩ => ((good p out).2 v m).1) (.and (eventually_primesAbove.1 <|
      (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually S.eventually_cofinite_notMem).mono fun p out v m => ⟨p, out, m⟩) (roots.mono fun _ h => h.2))
  refine Input.riemann_of_product (S := S) (poles := poles) H (fun p prime out z m => not_lt.1 fun l => ?_) d (fun s l => ?_) zeros
  · obtain ⟨e, unit⟩ := good ⟨p, prime⟩ out
    have ne : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans l)
    have q : 0 < Real.log p := Real.log_pos (mod_cast prime.one_lt)
    let s := Complex.log z / (Real.log p : ℝ)
    have pos : 0 < s.re := by rw [Complex.div_ofReal_re, Complex.log_re]; exact div_pos (Real.log_pos l) q
    have pow : (p : ℂ) ^ s = z := by
      rw [Complex.cpow_def_of_ne_zero (mod_cast prime.ne_zero), ← Complex.natCast_log, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 q.ne'), Complex.exp_log ne]
    obtain ⟨v, m, e⟩ := prod_eq_zero_iff.1 ((e s).symm.trans (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, m, by simp [Complex.cpow_neg, pow, ne]⟩)))
    obtain ⟨j, -, e⟩ := prod_eq_zero_iff.1 e
    replace e := congr(‖$(sub_eq_zero.1 e)‖)
    rw [norm_mul, (unit v m).1, one_mul, norm_one, Complex.norm_natCast_cpow_of_pos (mod_cast Automorphic.pnorm_pos v)] at e
    exact e.not_gt (Real.rpow_lt_one_of_one_lt_of_neg (by linarith [Automorphic.two_le_pnorm v]) (neg_lt_zero.2 pos))
  let i (x : Σ p : {p : ℕ // p.Prime ∧ p ∉ S}, primesAbove K ⟨p, p.2.1⟩) : {v // ∃ p : Nat.Primes, p.1 ∉ S ∧ v ∈ primesAbove K p} := ⟨x.2, ⟨_, x.1.2.1⟩, x.1.2.2, x.2.2⟩
  have b : i.Bijective := ⟨fun x y e => have e : x.2.1 = y.2 := congr(($e).1)
    Sigma.subtype_ext (Subtype.ext ((below_eq.2 x.2.2).symm.trans (congr(AutomorphicGLn.Statement.below $e).trans (below_eq.2 y.2.2)))) e,
    fun ⟨v, p, out, m⟩ => ⟨⟨⟨p.1, p.2, out⟩, v, m⟩, rfl⟩⟩
  refine ((Equiv.ofBijective i b).hasProd_iff.2 (prod s (by linarith))).sigma fun p => ?_
  rw [Cover.Statement.factor, Multiset.prod_map_inv, (good ⟨p, p.2.1⟩ p.2.2).1]
  simp only [← prod_inv_distrib]
  exact Finset.hasProd _ _

include W in
theorem riemann_of_induced {ψ : Place K → ℂ} (c : IsCharacter ψ) (e : ∀ᶠ p in large, ∀ s : ℂ,
    ((Q.α π p).map fun z => 1 - z * (p : ℂ) ^ (-s)).prod = ∏ᶠ (v : Place K) (_ : AutomorphicGLn.Statement.below v = p), (1 - ψ v * (pnorm v : ℂ) ^ (-s))) :
    Riemann Q π ∧ Ramanujan Q π := by
  obtain ⟨φ, a⟩ := isCharacter_iff.1 c
  obtain ⟨χ, c, b⟩ := W.hecke φ
  refine riemann_of_weil (J := {()}) H W c (fun v _ => ψ v) ?_ ((eventually_map.1 e).mono fun p e s => ?_)
  · filter_upwards [a, b] with v a b; simp [a, ← b, c.norm_eq, c.map_pow]
  · simpa only [e, prod_singleton] using finprod_cond_eq_prod_of_cond_iff _ fun _ => below_eq

omit W in
theorem riemann_of_adjoint (W : Weil ℚ G) (c : IsChar 2 χ) {α β μ ν : Place ℚ → ℂ} (m : IsCharacter μ) (n : IsCharacter ν)
    (roots : ∀ᶠ v in cofinite, (‖α v‖ = 1 ∧ ‖β v‖ = 1) ∧ ∀ k : ℕ, χ (W.Fr v ^ k) = α v ^ k + β v ^ k)
    (e : ∀ᶠ v in cofinite, (Q.α π (pnorm v)).map (μ v * ·) = ({α v / β v, 1, β v / α v} : Multiset ℂ).map (ν v * ·)) :
    Riemann Q π ∧ Ramanujan Q π := by
  have hecke {μ : Place ℚ → ℂ} (m : IsCharacter μ) : ∃ x, IsChar 1 x ∧ ∀ᶠ v in cofinite, μ v = x (W.Fr v) :=
    (isCharacter_iff.1 m).elim fun φ a => (W.hecke φ).imp fun x h => ⟨h.1, EventuallyEq.trans a (EventuallyEq.symm h.2)⟩
  obtain ⟨⟨x, cx, m⟩, y, cy, n⟩ := And.intro (hecke m) (hecke n)
  obtain ⟨σ, k, sym⟩ := Automorphic.Curve.exists_symmetric c 2
  refine riemann_of_weil (J := univ) H W (((k.mul (isChar_det c).star).mul cy).mul cx.star) (fun v j => (μ v)⁻¹ * (ν v * ![α v / β v, 1, β v / α v] j)) ?_ ?_
  · filter_upwards [roots, m, n] with v ⟨u, r⟩ m n
    refine ⟨fun j => by fin_cases j <;> simp [m, n, cx.norm_eq, cy.norm_eq, u], fun j => ?_⟩
    have a : α v ≠ 0 := norm_ne_zero_iff.1 (by simp [u])
    have b : β v ≠ 0 := norm_ne_zero_iff.1 (by simp [u])
    have r' : χ ((W.Fr v ^ j) ^ 2) = (α v ^ j) ^ 2 + (β v ^ j) ^ 2 := by simp only [← pow_mul, r]
    simp only [Pi.mul_apply, Pi.star_apply, RCLike.star_def, ← Complex.inv_eq_conj ((isChar_det c).norm_eq _), ← Complex.inv_eq_conj (cx.norm_eq _)]
    rw [sym _ _ _ (r j) r', r, r', cx.map_pow, cy.map_pow, ← m, ← n, show ∀ a b : ℂ, ((a + b) ^ 2 - (a ^ 2 + b ^ 2)) / 2 = a * b from fun _ _ => by ring]
    simp [Automorphic.sym, sum_range_succ, Fin.sum_univ_three, mul_pow, div_pow]
    field_simp; ring
  filter_upwards [eventually_primesAbove.2 (e.and m)] with p e s
  have norm := GaussianFoundations.Theta.pnorm_ratPrimes p
  generalize (GaussianFoundations.Theta.ratPrimes p).1 = v at norm
  obtain ⟨e, m⟩ := e v (mem_primesAbove_of_eq norm)
  have ne : μ v ≠ 0 := norm_ne_zero_iff.1 (by simp [m, cx.norm_eq])
  replace e := congr(($e).map ((μ v)⁻¹ * ·))
  simp only [Multiset.map_map, Function.comp_def, inv_mul_cancel_left₀ ne, Multiset.map_id'] at e
  rw [show primesAbove ℚ p = {v} from eq_singleton_iff_unique_mem.2 ⟨mem_primesAbove_of_eq norm, fun w m => ?_⟩, ← norm, e]
  · simp [Fin.prod_univ_three, mul_assoc]
  obtain ⟨f, a, b, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 m)
  obtain rfl : f = 1 := by rw [Module.finrank_self] at b; omega
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (by rwa [pow_one, ← norm, GaussianFoundations.Theta.pnorm_rat, GaussianFoundations.Theta.pnorm_rat] at e))

end SteinbergRankThree.Full.Cases
