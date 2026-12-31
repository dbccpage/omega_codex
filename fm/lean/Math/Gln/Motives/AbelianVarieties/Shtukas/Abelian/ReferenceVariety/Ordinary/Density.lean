import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Ordinary.WeilPolynomialSlopes
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Ordinary.Integral
import Gln.Motives.AbelianVarieties.Weights.Galois.CyclotomicCharacter

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Ordinary
open Polynomial Filter Weights.Statement Weights.Field

variable {P : ℤ[X]} {d k : ℕ} {v : AlgebraicPrime}

section
variable {K n : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n] {F : Matrix n n K}
  (hP : F.charpoly = P.map (Int.castRingHom K))
include hP

theorem isIntegral_prod {p : ℕ} (hp : p ≠ 0) {t : Multiset Qbar} (ht : t ∈ (P.aroots Qbar).powersetCard k)
    (hk : k ≤ Fintype.card n) (h : IsIntegral ℤ ((p : K)⁻¹ • wedge k F)) : IsIntegral ℤ ((p : Qbar)⁻¹ * t.prod) := by
  let L := AlgebraicClosure K
  obtain ⟨e⟩ : Nonempty (Qbar →+* L) := ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩
  have root : e t.prod ∈ (wedge k (F.map (algebraMap K L))).charpoly.roots := by
    rw [roots_charpoly_wedge _ hk, charpoly_map_int hP, roots_map_int e, Multiset.powersetCard_map, map_multiset_prod]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ ht)
  have sp := (spectrum.smul_mem_smul_iff (r := Units.mk0 (p : L)⁻¹ (by simpa))).2
    (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots root))
  obtain ⟨Q, mon, hQ⟩ : IsIntegral ℤ ((p : L)⁻¹ • wedge k (F.map (algebraMap K L))) := by
    obtain ⟨Q, mon, hQ⟩ := h
    have : (p : L)⁻¹ • wedge k (F.map (algebraMap K L)) = (algebraMap K L).mapMatrix ((p : K)⁻¹ • wedge k F) := by
      ext; simp [wedge_map]
    exact ⟨Q, mon, by rw [this, Subsingleton.elim (algebraMap ℤ _) ((algebraMap K L).mapMatrix.comp (algebraMap ℤ _)),
      ← hom_eval₂, hQ, map_zero]⟩
  have := spectrum.subset_polynomial_aeval _ (Q.map (algebraMap ℤ L)) ⟨_, sp, rfl⟩
  simp only [Units.smul_def, Units.val_mk0, aeval_map_algebraMap, eval_map_algebraMap] at this
  rw [← aeval_def] at hQ
  rw [hQ, spectrum.mem_iff, sub_zero] at this
  refine ⟨Q, mon, by_contra fun ne => this (IsUnit.map _ (Ne.isUnit ?_))⟩
  rwa [← aeval_def, ← map_eq_zero e, ← aeval_ringHom, map_mul, map_inv₀, map_natCast] at ne

theorem dvd_coeff (hp : v.p.Prime) (deg : P.natDegree = 2 * d) (weil : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = v.p ^ 1)
    (hk : k < d) (h : IsIntegral ℤ ((v.p : K)⁻¹ • wedge (k + 1) F)) : (v.p : ℤ) ∣ P.coeff (P.natDegree - k) := by
  by_contra nd
  have mon := monic_of_charpoly hP
  have one : (1 : ℝ) < v.p := mod_cast hp.one_lt
  obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.1
    ((Nat.choose_pos (le_card_unitRoots hp mon (by omega) nd)).trans_eq (Multiset.card_powersetCard _ _).symm)
  obtain ⟨le, rfl⟩ := Multiset.mem_powersetCard.1 ht
  obtain ⟨w, hw⟩ := Multiset.le_iff_exists_add.1 (le.trans (Multiset.filter_le _ _))
  have unit : v.abs t.prod = 1 := by
    rw [map_multiset_prod]
    exact Multiset.prod_eq_one (Multiset.forall_mem_map_iff.2 fun _ h => (Multiset.mem_filter.1 (Multiset.mem_of_le le h)).2)
  have up := Multiset.prod_map_le_prod_map₀ (s := w) v.abs (fun _ => (v.p : ℝ)⁻¹) (fun _ _ => v.abs.nonneg _) fun a ha => by
    have := AlgebraicPrime.abs_le_one hp <| isIntegral_prod hP hp.ne_zero (t := t + {a})
      (Multiset.mem_powersetCard.2 ⟨by simpa [hw], by simp⟩) (by rw [← natDegree_of_charpoly hP]; omega) h
    rw [← mul_one (_ : ℝ)⁻¹, le_inv_mul_iff₀ (by positivity)]
    simpa [unit, AlgebraicPrime.abs_p hp] using this
  have e := congrArg (fun s => v.abs s.prod) ((unit_add_small v P).trans hw)
  simp only [Multiset.prod_add, map_mul, unit, abs_prod_unitRoots, one_mul] at e
  rw [← map_multiset_prod, ← e, map_multiset_prod, prod_smallRoots hp mon deg weil, Multiset.map_const',
    Multiset.prod_replicate, pow_one, pow_le_pow_iff_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ one)] at up
  have c := congrArg Multiset.card hw
  rw [IsAlgClosed.card_aroots_eq_natDegree, Multiset.card_add] at c
  omega
end

open Finset in
theorem densityOne_notMem {A : Set ℕ} (h : ∀ ε > 0, DensityLE A ε) :
    DensityOne (fun p : Nat.Primes => p.val) fun p => p.val ∉ A := by
  classical
  refine (densityOne_iff tendsto_primeVal).2 (.of_bound fun ε hε => (h ε hε).mono fun x hx => ?_)
  have all := Weights.Purity.card_primes (fun _ => True) x
  simp only [and_true, filter_true] at all
  rw [← all, ← Weights.Purity.card_primes] at hx
  simp only [not_not, Real.norm_natCast]
  exact hx

variable {ℓ : ℕ} [Fact ℓ.Prime] (V : WeightOne ℓ)

def twisted (k : ℕ) : V.H →* Matrix (Subsets (Fin V.d) k) (Subsets (Fin V.d) k) ℚ_[ℓ] where
  toFun σ := (Weights.cyc ℓ σ : ℚ_[ℓ])⁻¹ • wedge k (V.ρ σ)
  map_one' := by simp
  map_mul' σ τ := by simp [smul_smul]

def Divides (k p : ℕ) : Prop := ∀ (v : AlgebraicPrime) (σ : V.H) (P : ℤ[X]), v.p = p → v.IsFrob σ →
  (V.ρ σ).charpoly = P.map (Int.castRingHom _) → (p : ℤ) ∣ P.coeff (V.d - k)

theorem divides_pred (hA : MostPrimesBoundEveryPrime ℓ 5) (hd : V.d = 2 * d) (hk : k < d)
    (h : DensityOne (fun p : Nat.Primes => p.val) fun p => Divides V (k + 1) p) : ∀ᶠ p in atTop, Divides V k p := by
  have frob {v : AlgebraicPrime} {σ : V.H} (le : V.p₀ ≤ v.p) (F : v.IsFrob σ) :
      twisted V (k + 1) σ = (v.p : ℚ_[ℓ])⁻¹ • wedge (k + 1) (V.ρ σ) := by
    simp [twisted, Weights.Galois.cyc_frobenius F.1 (V.lt_p₀.trans_le le).ne' F.isFrobenius]
  refine ((eventually_isIntegral hA V.isOpen (twisted V (k + 1)) (C := V.d.choose (V.d - (k + 1)))
    (θ := V.d - (V.d - (k + 1))) ?_ ?_ (densityOne_mono tendsto_primeVal h ?_)).and (eventually_ge_atTop V.p₀)).mono ?_
  · exact ((continuous_subtype_val.comp (Weights.Galois.continuous_cyc.comp continuous_subtype_val)).inv₀ fun σ =>
      (((Group.isUnit σ.1).map (Weights.cyc ℓ)).map PadicInt.Coe.ringHom).ne_zero).smul ((continuous_wedge _).comp V.continuous)
  · filter_upwards [eventually_ge_atTop V.p₀]
    rintro _ le v σ rfl i
    simp [twisted, Weights.Galois.cyc_inertia i.1 (V.lt_p₀.trans_le le).ne' i.isInertia,
      (V.unramified (v.isPrimeOver i.1) le i.toAbs).snd]
  · filter_upwards [tendsto_primeVal.eventually_ge_atTop V.p₀]
    rintro ⟨_, hp⟩ le dvd v σ (rfl : v.p = _) F
    obtain ⟨P, hP, mon, deg, weil⟩ := exists_weil V le F
    obtain ⟨a, ha⟩ := dvd v σ P rfl F hP
    have one : (1 : ℝ) ≤ v.p := mod_cast hp.pos
    refine ⟨(-1) ^ (k + 1) * a, ?_, ?_⟩
    · rw [frob le F, Matrix.trace_smul, trace_wedge (by rw [Fintype.card_fin]; omega), hP, Fintype.card_fin, coeff_map, ha,
        inv_smul_eq_iff₀ (mod_cast hp.ne_zero)]
      simp [mul_left_comm]
    refine le_trans ?_ (deg ▸ coeff_le_of_roots_le (f := algebraMap ℤ ℂ) (B := v.p) (V.d - (k + 1)) mon (IsAlgClosed.splits _)
      (fun z hz => by nlinarith [weil z (mem_aroots.1 hz).2, norm_nonneg z]) |>.trans_eq (mul_comm _ _))
    simpa [ha] using le_mul_of_one_le_left (abs_nonneg (a : ℝ)) one
  · rintro _ ⟨int, le⟩ v σ P rfl F hP
    obtain ⟨Q, hQ, -, deg, weil⟩ := exists_weil V le F
    obtain rfl := map_injective (Int.castRingHom ℚ_[ℓ]) Int.cast_injective (hP.symm.trans hQ)
    exact deg ▸ dvd_coeff hP F.1 (deg.trans hd) weil hk (frob le F ▸ int v σ rfl F)

theorem of_theoremA (hA : MostPrimesBoundEveryPrime ℓ 5) : OrdinaryTheorem ℓ := by
  intro V
  by_contra! h
  obtain ⟨_ | d, hd⟩ := (even_dim V).two_dvd
  · exact V.pos.ne' hd
  have top := divides_pred V hA hd d.lt_succ_self <| densityOne_mono tendsto_primeVal (densityOne_notMem h) <| by
    filter_upwards [tendsto_primeVal.eventually_ge_atTop V.p₀]
    rintro ⟨_, hp⟩ le out v σ P (rfl : v.p = _) F hP
    obtain ⟨Q, hQ, mon, deg, weil⟩ := exists_weil V le F
    obtain rfl := Polynomial.map_injective (Int.castRingHom ℚ_[ℓ]) Int.cast_injective (hP.symm.trans hQ)
    rw [show V.d - (d + 1) = d + 1 by omega]
    exact by_contra fun nd => out ⟨v, σ, P, rfl, F, hP, (slopes_iff hp one_pos mon (deg.trans hd) weil).2 nd⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 <| Nat.decreasingInduction (motive := fun k _ => ∀ᶠ p in atTop, Divides V k p)
    (fun k hk ih => divides_pred V hA hd (by omega) (densityOne_of_eventually tendsto_primeVal (tendsto_primeVal.eventually ih)))
    top d.zero_le
  obtain ⟨v, σ, le, F⟩ := exists_isFrob_mem V.isOpen (max N V.p₀)
  obtain ⟨P, hP, mon, deg, -⟩ := exists_weil V (le_of_max_le_right le) F
  have := hN _ (le_of_max_le_left le) v σ P rfl F hP
  rw [Nat.sub_zero, ← deg, mon.coeff_natDegree] at this
  exact F.1.not_dvd_one (mod_cast this)

end ShtukaTheory.Abelian.Reference.Ordinary
