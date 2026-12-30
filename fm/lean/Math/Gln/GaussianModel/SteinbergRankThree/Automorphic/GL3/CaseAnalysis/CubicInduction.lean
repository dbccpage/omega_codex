import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.Roots
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.OrthogonalEigenvalues
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Defs
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions

namespace SteinbergRankThree.Full.Cases

open ComplexConjugate Filter Finset Maass.Legs Automorphic.Tower SteinbergRankThree.Full.Statement
open Analysis (Place pnorm IsChar IsUnitary)
open Automorphic (ind isChar_one)

variable {K G : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Group G] [TopologicalSpace G] {d : ℕ}

theorem degree_eq {p} {v w : Place K} (a : v ∈ primesAbove K p) (b : w ∈ primesAbove K p) : degree v = degree w := by
  have e {v : Place K} (m : v ∈ primesAbove K p) : v.asIdeal.LiesOver (.span {(p.1 : ℤ)}) :=
    (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.1 p.2)).2 (by simpa using m)
  have := e a
  have := e b
  simp only [degree, pnorm, ← Ideal.pow_inertiaDeg p.1, Ideal.inertiaDeg_eq_of_isGaloisGroup (.span {(p.1 : ℤ)}) v.asIdeal w.asIdeal Gal(K/ℚ)]

theorem exists_eigenvalues (A : Matrix (Fin d) (Fin d) ℂ) : ∃ z : Fin d → ℂ, (∀ i, z i ∈ spectrum ℂ A) ∧ ∀ j : ℕ, (A ^ j).trace = ∑ i, z i ^ j := by
  classical
  let e : Fin d ≃ A.charpoly.roots := Fintype.equivOfCardEq (by simp [IsAlgClosed.card_roots_eq_natDegree])
  refine ⟨fun i => e i, fun i => Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots Multiset.coe_mem), fun j => ?_⟩
  rw [GaussianFoundations.Motives.Induction.trace_pow, ← Multiset.map_univ]
  exact (e.sum_comp fun z => (z : ℂ) ^ j).symm

open Classical in
noncomputable def extend {H : Subgroup G} (f : H → ℂ) (g : G) : ℂ := if h : g ∈ H then f ⟨g, h⟩ else 0

omit [TopologicalSpace G] in
theorem ind_eq {H : Subgroup G} [Fintype (G ⧸ H)] {f : H → ℂ} (g) : ind f g = ∑ c : G ⧸ H, extend f (c.out⁻¹ * g * c.out) := finsum_eq_sum_of_fintype _

variable {frob : ℕ → G} {H : Subgroup G} {Fr : Place K → H} {f ω : H → ℂ} (h : Above frob H Fr) (three : Module.finrank ℚ K = 3)
  (sum : ∀ᶠ p : Nat.Primes in cofinite, ∑ v ∈ primesAbove K p, Real.logb p (pnorm v) = Module.finrank ℚ K)
include h three sum

theorem ind_split (c : IsChar d f) : ∀ᶠ p : Nat.Primes in cofinite, ind (1 : H → ℂ) (frob p) ≠ 0 → (∀ v ∈ primesAbove K p, pnorm v = p) ∧
    #(primesAbove K p) = 3 ∧ ∀ j > 0, ind f (frob p ^ j) = ∑ v ∈ primesAbove K p, f (Fr v ^ (j : ℕ)) := by
  have e {d} {f : H → ℂ} (c : IsChar d f) : ∀ᶠ p : Nat.Primes in cofinite, ∀ j > 0,
      ind f (frob p ^ j) = ∑ v ∈ primesAbove K p, if degree v ∣ j then degree v * f (Fr v ^ (j / degree v)) else 0 :=
    (eventually_map.1 (large_iff.2 (h.induce c))).mono fun p e j pos =>
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.log_pos (Nat.one_lt_cast.2 p.2.one_lt)).ne') ((e j pos).trans (localSum_eq _ pos))
  filter_upwards [e c, e isChar_one, sum] with p e one sum ne
  obtain ⟨w, mem, ne⟩ := exists_ne_zero_of_sum_ne_zero (one 1 one_pos ▸ (pow_one (frob p)).symm ▸ ne)
  have deg (v) (m : v ∈ primesAbove K p) : degree v = 1 := (degree_eq m mem).trans (Nat.dvd_one.1 (ite_ne_right_iff.1 ne).1)
  have norm (v) (m : v ∈ primesAbove K p) : pnorm v = p := by rw [pnorm_eq_pow m, deg v m, pow_one]
  rw [sum_congr rfl fun v m => by rw [norm v m, Real.logb_self_eq_one (mod_cast p.2.one_lt)], sum_const, nsmul_one, three] at sum
  exact ⟨norm, mod_cast sum, fun j pos => (e j pos).trans (sum_congr rfl fun v m => by simp [deg v m])⟩

variable [IsTopologicalGroup G] {α : ℕ → Multiset ℂ} {β : Place K → Fin 3 → ℂ}

theorem exists_solves (dense : IsDense frob) (base : IsBaseChange α β) (u : ∀ᶠ v in cofinite, IsUnitary (β v)) (c : IsChar 1 ω)
    (central : ∀ᶠ v in cofinite, ω (Fr v) = ∏ i, β v i) (ρ : H →ₜ* Matrix.unitaryGroup (Fin d) ℂ) (pos : 0 < d)
    (near : ∀ ε > 0, ∀ᶠ v in cofinite, (pnorm v).Prime → ∀ z ∈ spectrum ℂ (ρ (Fr v)).1, ∃ i, ‖z - β v i‖ < ε) :
    ∃ η ω Φ n, Solves frob (fun p => (α p).sum) η ω Φ n := by
  have index := h.index.trans three
  have := H.fintypeOfIndexNeZero (by omega)
  have card : Fintype.card (G ⧸ H) = 3 := Fintype.card_eq_nat_card.trans index
  have nonneg (g : G) : 0 ≤ (extend (H := H) 1 g).re := by unfold extend; split <;> simp
  have one {g} (m : g ∈ H) : 0 < (ind (1 : H → ℂ) g).re := by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul H 1
    rw [ind_eq, Complex.re_sum]
    exact sum_pos' (fun _ _ => nonneg _) ⟨(1 : G), mem_univ _, by simp [e, extend, H.mul_mem (H.mul_mem (H.inv_mem k.2) m) k.2]⟩
  have same : ∀ᶠ p : Nat.Primes in cofinite, ∀ v ∈ primesAbove K p, pnorm v = p → α p = {β v 0, β v 1, β v 2} ∧ ω (Fr v) = (α p).prod :=
    (eventually_primesAbove.2 (central.and base)).mono fun p h v m e => by
      have b : α p = {β v 0, β v 1, β v 2} := by simpa using (h v m).2 p 1 p.2 (by simpa)
      exact ⟨b, by simp [b, (h v m).1, Fin.prod_univ_three, mul_assoc]⟩
  have value : ∀ᶠ p in large, ind (1 : H → ℂ) (frob p) ≠ 0 → ind ω (frob p) = 3 * (α p).prod ∧ ‖(α p).prod‖ = 1 := eventually_map.2 <| by
    filter_upwards [same, ind_split h three sum c] with p same s ne
    obtain ⟨norm, card, e⟩ := s ne
    obtain ⟨v, m⟩ := card_pos.1 (card ▸ three_pos)
    refine ⟨?_, (same v m (norm v m)).2 ▸ c.norm_eq _⟩
    rw [← pow_one (frob _), e 1 one_pos, sum_congr rfl fun v m => by rw [pow_one, (same v m (norm v m)).2]]; simp [card]
  have Ω : IsChar 3 (ind ω) := by simpa [three] using h.isChar c
  have re (g) : (ind (1 : H → ℂ) g * ((9 : ℝ) - ind ω g * conj (ind ω g))).re = (ind (1 : H → ℂ) g).re * (9 - ‖ind ω g‖ ^ 2) := by
    simp [Complex.mul_conj, Complex.sq_norm]
  have zero := dense _ ((Virtual.char (h.isChar isChar_one)).mul ((Virtual.const 9).sub ((Virtual.char Ω).mul (Virtual.char Ω).star)))
    (fun g => re g ▸ mul_nonneg (by rw [ind_eq, Complex.re_sum]; exact sum_nonneg fun _ _ => nonneg _) (by nlinarith [show ‖ind ω g‖ ≤ 3 from Ω.norm_le g, norm_nonneg (ind ω g)]))
    ((Density.const 0).congr (value.mono fun p e => by
      rw [re]; by_cases z : ind (1 : H → ℂ) (frob p) = 0 <;> norm_num [z, e]))
  have full {g} (m : g ∈ H) : ‖ind ω g‖ = 3 := by
    nlinarith [(mul_eq_zero.1 (re g ▸ zero g)).resolve_left (one m).ne', norm_nonneg (ind ω g)]
  have : H.Normal := ⟨fun g m x => by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul H x⁻¹
    by_contra out
    refine (full m).not_lt (ind_eq (f := ω) g ▸ (norm_sum_le _ _).trans_lt ?_)
    refine (sum_lt_sum (ι := G ⧸ H) (g := 1) (fun _ _ => by unfold extend; split <;> simp [c.norm_eq]) ⟨(x⁻¹ : G), mem_univ _, ?_⟩).trans_eq (by simp [card])
    rw [extend, dite_eq_right, norm_zero]; exact one_pos
    exact fun m => out (by simpa [e, mul_assoc] using H.mul_mem (H.mul_mem k.2 m) (H.inv_mem k.2))⟩
  obtain ⟨η, char, cube, mem⟩ := exists_kernel h.isOpen index
  obtain ⟨ω', c', ext⟩ := exists_extension char cube Ω three_pos fun g m => full (mem g m)
  have t : IsChar d fun g => (ρ g).1.trace := ⟨(Submonoid.subtype _).comp ρ.1, continuous_subtype_val.comp ρ.2, fun g => (ρ g).2, fun _ => rfl⟩
  refine ⟨η, ω', _, _, char, cube, c', h.isChar t, by rw [three]; omega, fun ε o => eventually_map.2 ?_⟩
  filter_upwards [eventually_map.1 value, same, ind_split h three sum t, eventually_primesAbove.2 (u.and (near (min (1 / 2) (ε / 5)) (by positivity)))]
    with p value same s near m
  have ne : ind (1 : H → ℂ) (frob p) ≠ 0 := Complex.ne_zero_of_re_pos (one (mem _ m))
  obtain ⟨norm, card, e⟩ := s ne
  choose z spec pow using fun v => exists_eigenvalues (ρ (Fr v)).1
  rw [mul_left_cancel₀ three_ne_zero ((ext _ m).symm.trans (value ne).1)]
  refine ⟨_, primesAbove K p ×ˢ univ, fun x => z x.1 x.2, by simp [card, three], fun j pos => (e j pos).trans (by simp [sum_product, pow]), fun ⟨v, i⟩ m => ?_⟩
  replace m := (mem_product.1 m).1
  obtain ⟨k, l⟩ := (near v m).2 (norm v m ▸ p.2) _ (spec v i)
  rw [lt_min_iff] at l
  have unit : ‖z v i‖ = 1 := open scoped Matrix.Norms.L2Operator in spectrum.norm_eq_one_of_unitary (ρ (Fr v)).2 (spec v i)
  have b := (same v m (norm v m)).1
  refine ⟨unit, (norm_hecke_le b (near v m).1 (by rw [b]; fin_cases k <;> simp) unit l.1.le).trans ?_⟩
  grw [l.2]; nlinarith [norm_nonneg (α p).sum]

end SteinbergRankThree.Full.Cases
