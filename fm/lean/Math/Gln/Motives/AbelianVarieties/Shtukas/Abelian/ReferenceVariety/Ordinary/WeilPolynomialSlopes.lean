import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ClassicalStatements
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Ordinary.DegreeOne
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Ordinary.Exterior

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Ordinary
open Polynomial

variable {P Q : ℤ[X]} {p f d k : ℕ} {v : AlgebraicPrime} {a : Qbar}

theorem aeval_ringHom {K L : Type*} [CommRing K] [CommRing L] [Algebra ℤ K] [Algebra ℤ L] (e : K →+* L) (a : K) (P : ℤ[X]) :
    aeval (e a) P = e (aeval a P) := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem roots_map_int {K : Type*} [Field K] (e : Qbar →+* K) (P : ℤ[X]) :
    (P.map (Int.castRingHom K)).roots = (P.aroots Qbar).map e := by
  rw [aroots_def, ← (IsAlgClosed.splits _).roots_map, Polynomial.map_map]
  congr 2
  exact Subsingleton.elim _ _

section
variable {K n : Type} [Field K] [Fintype n] [DecidableEq n] {F : Matrix n n K} (hP : F.charpoly = P.map (Int.castRingHom K))
include hP

theorem charpoly_map_int {L : Type} [Field L] (i : K →+* L) : (F.map i).charpoly = P.map (Int.castRingHom L) := by
  rw [Matrix.charpoly_map, hP, Polynomial.map_map, Subsingleton.elim (i.comp _) (Int.castRingHom L)]

variable [CharZero K]

theorem monic_of_charpoly : P.Monic :=
  monic_of_injective (f := Int.castRingHom K) Int.cast_injective (hP ▸ F.charpoly_monic)

theorem natDegree_of_charpoly : P.natDegree = Fintype.card n := by
  rw [← F.charpoly_natDegree_eq_dim, hP, (monic_of_charpoly hP).natDegree_map]

theorem aroots_pow (hQ : (F ^ f).charpoly = Q.map (Int.castRingHom K)) : Q.aroots Qbar = (P.aroots Qbar).map (· ^ f) := by
  let e : Qbar →+* AlgebraicClosure K := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have := roots_charpoly_pow (F.map (algebraMap K (AlgebraicClosure K))) f
  rw [← Matrix.map_pow, charpoly_map_int hP, charpoly_map_int hQ, roots_map_int e, roots_map_int e] at this
  exact Multiset.map_injective e.injective (this.trans (by simp))

theorem slopes_pow (hQ : (F ^ f).charpoly = Q.map (Int.castRingHom K)) (h : Slopes p 1 P) : Slopes p f Q := by
  intro v hv a ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 (aroots_pow hP hQ ▸ mem_aroots.2 ⟨(monic_of_charpoly hQ).ne_zero, ha⟩)
  obtain e | e := h v hv b (mem_aroots.1 hb).2 <;> simp [e]
end

theorem esymm_cons (a : Qbar) (s : Multiset Qbar) (k : ℕ) : (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp [Multiset.esymm, Multiset.sum_map_mul_left]

theorem esymm_near (hp : v.p.Prime) {u w : Multiset Qbar} (hu : ∀ a ∈ u, v.abs a ≤ 1) (hw : ∀ a ∈ w, v.abs a < 1) (k : ℕ) :
    v.abs ((u + w).esymm k - u.esymm k) < 1 := by
  obtain _ | k := k
  · simp [Multiset.esymm]
  induction w using Multiset.induction with
  | empty => simp
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := Multiset.forall_mem_cons.1 hw
    refine AlgebraicPrime.abs_sub_lt_trans hp ?_ (ih hw)
    rw [Multiset.add_cons, esymm_cons, add_sub_cancel_left, map_mul]
    have : (u + w).esymm k ∈ v.valuationRingAtPrime hp := multiset_sum_mem _ <| Multiset.forall_mem_map_iff.2 fun t ht =>
      multiset_prod_mem _ fun b hb =>
        (Multiset.mem_add.1 (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hb)).elim (hu b) fun h => (hw b h).le
    exact (mul_le_of_le_one_right (v.abs.nonneg _) this).trans_lt ha

def unitRoots (v : AlgebraicPrime) (P : ℤ[X]) : Multiset Qbar := (P.aroots Qbar).filter (v.abs · = 1)

def smallRoots (v : AlgebraicPrime) (P : ℤ[X]) : Multiset Qbar := (P.aroots Qbar).filter (¬ v.abs · = 1)

theorem unit_add_small (v : AlgebraicPrime) (P : ℤ[X]) : unitRoots v P + smallRoots v P = P.aroots Qbar := Multiset.filter_add_not _ _

theorem card_unit_add_small (v : AlgebraicPrime) (P : ℤ[X]) : (unitRoots v P).card + (smallRoots v P).card = P.natDegree := by
  rw [← Multiset.card_add, unit_add_small, IsAlgClosed.card_aroots_eq_natDegree]

theorem abs_prod_unitRoots (v : AlgebraicPrime) (P : ℤ[X]) : v.abs (unitRoots v P).prod = 1 := by
  rw [map_multiset_prod]
  exact Multiset.prod_eq_one (Multiset.forall_mem_map_iff.2 fun _ h => (Multiset.mem_filter.1 h).2)

theorem dvd_coeff_iff (hp : v.p.Prime) (hP : P.Monic) (h : k ≤ P.natDegree) :
    (v.p : ℤ) ∣ P.coeff (P.natDegree - k) ↔ v.abs ((unitRoots v P).esymm k) < 1 := by
  rw [← AlgebraicPrime.abs_lt_one_congr hp (esymm_near hp (u := unitRoots v P) (w := smallRoots v P)
    (fun a ha => (Multiset.mem_filter.1 ha).2.le) (fun a ha =>
      (AlgebraicPrime.abs_le_one hp ⟨P, hP, (mem_aroots.1 (Multiset.mem_filter.1 ha).1).2⟩).lt_of_ne (Multiset.mem_filter.1 ha).2) k),
    unit_add_small, aroots_def, esymm_roots (hP.map _) (by rwa [hP.natDegree_map]), hP.natDegree_map]
  simp [AlgebraicPrime.abs_intCast_lt_iff hp]

theorem le_card_unitRoots (hp : v.p.Prime) (hP : P.Monic) (h : k ≤ P.natDegree)
    (nd : ¬ (v.p : ℤ) ∣ P.coeff (P.natDegree - k)) : k ≤ (unitRoots v P).card := by
  contrapose! nd
  simp [dvd_coeff_iff hp hP h, Multiset.esymm, Multiset.powersetCard_eq_empty _ nd]

theorem coeff_zero_sq (hP : P.Monic) (weil : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = p ^ f) :
    P.coeff 0 ^ 2 = ((p : ℤ) ^ f) ^ P.natDegree := by
  have := congrArg Complex.normSq ((IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))).coeff_zero_eq_prod_roots_of_monic (hP.map _))
  rw [map_mul, map_multiset_prod, ← aroots_def, Multiset.map_congr rfl fun z hz =>
    (Complex.normSq_eq_norm_sq z).trans (weil z (mem_aroots.1 hz).2), Multiset.map_const', Multiset.prod_replicate,
    IsAlgClosed.card_aroots_eq_natDegree] at this
  exact Int.cast_injective (α := ℝ) (by simpa [sq] using this)

theorem prod_smallRoots (hp : v.p.Prime) (hP : P.Monic) (deg : P.natDegree = 2 * d)
    (weil : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = v.p ^ f) : ((smallRoots v P).map v.abs).prod = ((v.p : ℝ) ^ f)⁻¹ ^ d := by
  have e := congrArg v.abs ((IsAlgClosed.splits (P.map (algebraMap ℤ Qbar))).coeff_zero_eq_prod_roots_of_monic (hP.map _))
  rw [← aroots_def, ← unit_add_small v, Multiset.prod_add, map_mul, map_mul, abs_prod_unitRoots, map_pow, v.abs.map_neg,
    map_one, one_pow, one_mul, one_mul, map_multiset_prod, coeff_map, eq_intCast] at e
  rw [← e, ← sq_eq_sq₀ (v.abs.nonneg _) (by positivity), ← map_pow, ← Int.cast_pow, coeff_zero_sq hP weil, deg, pow_mul']
  simp [AlgebraicPrime.abs_p hp]

theorem le_abs_root (hp : v.p.Prime) (hP : P.Monic) (weil : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = v.p ^ f)
    (ha : aeval a P = 0) : ((v.p : ℝ) ^ f)⁻¹ ≤ v.abs a := by
  obtain ⟨e⟩ : Nonempty (Qbar →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩
  obtain ⟨g, hg⟩ := exists_gal_comp e ((starRingEnd ℂ).comp e)
  have : a * g a = v.p ^ f := e.injective <| by
    rw [map_mul, hg, RingHom.comp_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      weil _ (by rw [aeval_ringHom, ha, map_zero])]
    simp
  rw [← inv_pow, ← AlgebraicPrime.abs_p hp, ← map_pow, ← this, map_mul]
  exact mul_le_of_le_one_right (v.abs.nonneg _) (AlgebraicPrime.abs_le_one hp (isIntegral_gal g ⟨P, hP, ha⟩))

theorem slopes_iff (hp : p.Prime) (hf : 0 < f) (hP : P.Monic) (deg : P.natDegree = 2 * d)
    (weil : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = p ^ f) : Slopes p f P ↔ ¬ (p : ℤ) ∣ P.coeff d := by
  have pos : 0 < ((p : ℝ) ^ f)⁻¹ := by have := hp.pos; positivity
  have lt : ((p : ℝ) ^ f)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (mod_cast hp.one_lt) hf.ne')
  have mid : P.natDegree - d = d := by omega
  constructor
  · intro h
    obtain ⟨v, rfl⟩ : ∃ v : AlgebraicPrime, v.p = p := ⟨_, AlgebraicPrime.base_p (.inr hp)⟩
    have e := prod_smallRoots hp hP deg weil
    rw [Multiset.map_congr (s := smallRoots v P) rfl fun a ha =>
      (h v rfl a (mem_aroots.1 (Multiset.mem_filter.1 ha).1).2).resolve_left (Multiset.mem_filter.1 ha).2,
      Multiset.map_const', Multiset.prod_replicate, pow_right_inj₀ pos lt.ne] at e
    have c : d = (unitRoots v P).card := by have := card_unit_add_small v P; omega
    rw [← mid, dvd_coeff_iff hp hP (by omega), c]
    simp [Multiset.esymm, abs_prod_unitRoots]
  · rintro h v rfl a ha
    refine or_iff_not_imp_left.2 fun ne => (le_abs_root hp hP weil ha).antisymm' ?_
    obtain ⟨w, hw⟩ := Multiset.exists_cons_of_mem (s := smallRoots v P)
      (Multiset.mem_filter.2 ⟨mem_aroots.2 ⟨hP.ne_zero, ha⟩, ne⟩)
    have le := le_card_unitRoots (k := d) hp hP (by omega) (by rwa [mid])
    have c := card_unit_add_small v P
    have e := prod_smallRoots hp hP deg weil
    simp only [hw, Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons] at c e
    have low := Multiset.prod_map_le_prod_map₀ (s := w) _ v.abs (fun _ _ => pos.le) fun b hb =>
      le_abs_root hp hP weil (mem_aroots.1 (Multiset.mem_filter.1 (hw ▸ Multiset.mem_cons_of_mem hb : b ∈ smallRoots v P)).1).2
    rw [Multiset.map_const', Multiset.prod_replicate] at low
    refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left low (v.abs.nonneg a)).trans ?_) (pow_pos pos _)
    rw [e, ← pow_succ']
    exact pow_le_pow_of_le_one pos.le lt.le (by omega)

variable {ℓ : ℕ} [Fact ℓ.Prime] (V : WeightOne ℓ)

theorem exists_weil {σ : V.H} (le : V.p₀ ≤ v.p) (h : v.IsFrob σ) : ∃ P : ℤ[X], (V.ρ σ).charpoly = P.map (Int.castRingHom _) ∧
    P.Monic ∧ P.natDegree = V.d ∧ ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = v.p ^ 1 := by
  obtain ⟨P, hP, weil⟩ := V.weil (f := 1) (σ := σ) (v.isPrimeOver h.1) le (by simpa using h.toAbs)
  exact ⟨P, hP, monic_of_charpoly hP, by simpa using natDegree_of_charpoly hP, weil⟩

theorem even_dim : Even V.d := by
  obtain ⟨v, σ, le, h⟩ := exists_isFrob_mem V.isOpen V.p₀
  obtain ⟨P, -, hP, deg, weil⟩ := exists_weil V le h
  have := congrArg (fun n : ℤ => n.natAbs.factorization v.p) (coeff_zero_sq hP weil)
  simp [deg, h.1.factorization_self] at this
  exact this ▸ even_two_mul _

end ShtukaTheory.Abelian.Reference.Ordinary
