import Gln.Motives.AbelianVarieties.Weights.Purity.Defs
import Gln.Motives.AbelianVarieties.Weights.Purity.EigenvalueMultisets
import Gln.Motives.AbelianVarieties.Weights.Purity.ConjugateBounds
import Gln.Motives.AbelianVarieties.Weights.NumberField.InductionToRationals
import Gln.Motives.AbelianVarieties.Weights.NumberField.TraceSystems

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Weights.Purity
open Weights.Statement Weights.Rep Weights.Field Module Filter Polynomial UniqueFactorizationMonoid

variable {ℓ p₀ : ℕ} [Fact ℓ.Prime]

theorem secondWeightTheoremNumberField_of_secondWeightTheorem (hC : PurityOfConstituents ℓ p₀) : PurityOfConstituentsNumberField ℓ p₀ := by
  intro K V _ _ _ _ _ ρ θ h sm A B hAB
  let P (w : ℤ) (σ : NumberFieldGaloisGroup K) (z : PadicAlgCl ℓ) :=
    ∀ v, IsLargeUnramifiedPlace ℓ p₀ ρ v → IsFrobeniusAt v σ → Conj z (‖·‖ = (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ))
  have mixed : Mixed P (spec ((overClosure (ind ρ)).comp (toQ K))) := by
    obtain ⟨l, e, hl⟩ := exists_series (overClosure (ind ρ))
    refine ⟨l.map (· ∘ toQ K), funext fun σ => (congrFun e (toQ K σ)).trans (by simp [Pi.multiset_sum_apply]),
      Multiset.forall_mem_map_iff.2 fun a ha => ?_⟩
    obtain ⟨ia, -, A, B, hAB, mem⟩ := hl a ha
    obtain ⟨w, hw⟩ := hC _ (ind ρ) θ (isGaloisRep_ind h) (mostlySmall_ind sm) A B hAB
    refine ⟨ia.isSpec.comp _, w, fun σ z hz v g f => ?_⟩
    obtain ⟨F, i, hF, hi, e⟩ := toQ_frobenius f
    rw [Function.comp, mem, e, map_mul, show overClosure (ind ρ) i = 1 by
      rw [overClosure, MonoidHom.comp_apply, (good_ind g).2.2.2 i hi, map_one], mul_one, ← mem, ia.isSpec.pow] at hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    have c : Conj y (‖·‖ = (below v : ℝ) ^ (w / 2 : ℝ)) := hw _ F (good_ind g) hF y ((mem _ _).1 hy)
    rw [placeNorm_eq_below_pow, Nat.cast_pow, ← Real.rpow_pow_comm (by positivity)]
    induction resDegree v with
    | zero => simpa using conj_rat (k := PadicAlgCl ℓ) (q := 1) (P := (‖·‖ = 1)) (by simp)
    | succ n ih => exact pow_succ y n ▸ ih.mul c fun a b ha hb => by rw [norm_mul, ha, hb, pow_succ]
  obtain ⟨j, inj, hj⟩ := exists_into_ind ρ
  obtain ⟨m, hm, e⟩ := spec_of_injective (ρ := overClosure ρ) (τ := (overClosure (ind ρ)).comp (toQ K))
    (j.baseChange _) (Module.Flat.lTensor_preserves_injective_linearMap j inj) fun σ x => by
      induction x with
      | tmul c x => exact congrArg (c ⊗ₜ[ℚ_[ℓ]] ·) (hj σ x).symm
      | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨w, hw⟩ := mixed_iff.1 ((e ▸ mixed).of_add (isSpec _) hm) A B hAB
  exact ⟨w, fun v σ g f z hz => hw σ z hz v g f⟩

variable {K M k : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Field k] [CharZero k]

theorem eventually_good_place_of_isGaloisRep {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V}
    (h : IsNumberFieldGaloisRepresentation ρ) (p₀ : ℕ) : ∀ᶠ v in cofinite, IsLargeUnramifiedPlace ℓ p₀ ρ v := by
  obtain ⟨N, hN⟩ := ((eventually_cofinite.1 h.2).image below).bddAbove
  filter_upwards [tendsto_below.eventually_gt_atTop (p₀ + ℓ + N + (NumberField.discr K).natAbs)] with v hv
  refine ⟨_, below_prime v, by omega, by omega, (natCast_mem_iff (below_prime v) v).2 rfl, fun d => ?_,
    fun v' mem => by_contra fun n => ?_⟩
  · have := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero K)) (Int.natCast_dvd.1 d)
    omega
  · have := hN ⟨v', n, (natCast_mem_iff (below_prime v) v').1 mem⟩
    omega

theorem exists_int_multiple {Q : M[X]} (mon : Q.Monic) (h : ∀ i, IsIntegral ℤ (Q.coeff i)) :
    ∃ P : (integralClosure ℤ M)[X], P.Monic ∧ P.map (algebraMap _ M) = Q := by
  obtain ⟨P, e, -, m⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure ℤ M) M)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, h i⟩, rfl⟩) mon
  exact ⟨P, m, e⟩

theorem Conj.one_le {z : k} {r : ℝ} (h : Conj z (‖·‖ = r)) (hr : 0 < r) (hz : IsIntegral ℤ z) : 1 ≤ r := by
  by_contra! lt
  have e (c : ℂ) : aeval c (minpoly ℚ z) = aeval c (minpoly ℤ z) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, aeval_map_algebraMap]
  have all := h.2
  simp only [e] at all
  obtain ⟨c, hc⟩ := (conj_of_root (minpoly.ne_zero hz) (minpoly.aeval ℤ z)).exists
  refine lt.not_ge (all c hc ▸ one_le_norm_root (minpoly.monic hz) (fun z => hr.ne ?_)
    (fun c hc => (all c hc).trans_le lt.le) hc)
  simpa using all 0 (by simp [aeval_def, z])

theorem systemPurity (hC : PurityOfConstituentsNumberField ℓ p₀) : SystemPurity ℓ := by
  intro K M _ _ _ _ d Q ρ h ι A B hAB
  obtain ⟨W, _, _, _, R, θ, gal, sm, hπ⟩ := exists_restrictScalars h
  obtain ⟨π, surj, hπ⟩ := hπ ι
  obtain ⟨m, hm, e⟩ := spec_of_surjective π surj hπ
  have mixed : Mixed (fun (w : ℤ) σ z => ∀ v, IsLargeUnramifiedPlace ℓ p₀ R v → IsFrobeniusAt v σ →
      Conj z (‖·‖ = (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ))) (spec (overClosure R)) :=
    mixed_iff.2 fun A B hAB => (hC K W R θ gal sm A B hAB).imp fun w hw σ z hz v g f => hw v σ g f z hz
  obtain ⟨w, hw⟩ := mixed_iff.1 ((e ▸ mixed).of_add (isSpec _) hm) A B hAB
  have w0 : 0 ≤ w := by
    obtain ⟨C, small⟩ := h.small
    obtain ⟨v, g, ch, small, mon, -⟩ :=
      ((eventually_good_place_of_isGaloisRep gal p₀).and ((h.charpoly ι).and (small.and (eventually_monic h)))).exists
    obtain ⟨σ, f⟩ := exists_isFrobeniusAt v
    obtain ⟨a, ia, -, e, mem⟩ := exists_subquotient hAB
    obtain ⟨c, -, e'⟩ := spec_of_injective (ρ := B.toRepresentation) (τ := ρ ι) _ B.toSubmodule.injective_subtype
      fun _ _ => rfl
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (ia.ne_zero σ)
    have root : ((Q v).map ι).IsRoot z := ch σ f ▸ isRoot_of_mem_roots (show z ∈ spec (ρ ι) σ by simp [e', e, hz])
    have := (hw σ z ((mem σ z).1 hz) v g f).one_le (Real.rpow_pos_of_pos (mod_cast (two_le_norm_place v).trans_lt' two_pos) _)
      (.of_aeval_monic_of_isIntegral_coeff (mon.map ι)
        (natDegree_pos_iff_degree_pos.2 (degree_pos_of_root (mon.map ι).ne_zero root)).ne'
        (by rw [root.eq_zero]; exact isIntegral_zero) fun i => by rw [Polynomial.coeff_map]; exact (small i).1.map ι.toIntAlgHom)
    rw [← Real.rpow_zero (ResidueFieldSize v), Real.rpow_le_rpow_left_iff (mod_cast two_le_norm_place v)] at this
    exact_mod_cast (by linarith : (0 : ℝ) ≤ w)
  lift w to ℕ using w0
  exact ⟨w, (eventually_good_place_of_isGaloisRep gal p₀).mono fun v g σ f z hz => hw σ z hz v g f⟩

attribute [local instance high] Classical.propDecidable

theorem conj_iff_roots {P : M[X]} (irr : Irreducible P) (ι : M →+* k) {z : k} (hz : z ∈ (P.map ι).roots)
    (R : ℂ → Prop) : Conj z R ↔ ∀ e, ∀ α ∈ rootsIn e P, R α := by
  have := Fact.mk irr
  have := (AdjoinRoot.powerBasis irr.ne_zero).finite
  have : NumberField (AdjoinRoot P) := .of_module_finite M _
  have root := (mem_roots_map irr.ne_zero).1 hz
  rw [← AdjoinRoot.lift_root root, conj_map, @conj_iff _ _ _ _ _ (NumberField.isAlgebraic _)]
  simp only [rootsIn, mem_roots_map irr.ne_zero]
  exact ⟨fun h e α hα => by simpa using h (AdjoinRoot.lift e α hα),
    fun h E => h (E.comp (AdjoinRoot.of P)) _ (by rw [← hom_eval₂, AdjoinRoot.eval₂_root, map_zero])⟩

theorem monic_weightPart (Q : M[X]) (r : ℝ) : (weightPart Q r).Monic :=
  Multiset.prod_induction Monic _ (fun _ _ => Monic.mul) monic_one fun P hP =>
    have h := Multiset.mem_of_mem_filter hP
    normalize_normalized_factor P h ▸ monic_normalize (irreducible_of_normalized_factor P h).ne_zero

theorem weightPart_dvd {Q : M[X]} (h : Q ≠ 0) (r : ℝ) : weightPart Q r ∣ Q :=
  (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans (prod_normalizedFactors h).dvd

theorem roots_weightPart (Q : M[X]) (r : ℝ) (ι : M →+* k) :
    ((weightPart Q r).map ι).roots = (Q.map ι).roots.filter fun z => Conj z (‖·‖ = r) := by
  rcases eq_or_ne Q 0 with rfl | h
  · simp [weightPart]
  rw [← show ((normalizedFactors Q).prod.map ι).roots = (Q.map ι).roots from
    ((prod_normalizedFactors h).map (mapRingHom ι)).roots_eq, weightPart]
  have irr := irreducible_of_normalized_factor (a := Q)
  generalize normalizedFactors Q = s at irr
  have mul {P : M[X]} {s} (h : ∀ x ∈ P ::ₘ s, Irreducible x) :
      ((P ::ₘ s).prod.map ι).roots = (P.map ι).roots + (s.prod.map ι).roots := by
    have := Polynomial.map_ne_zero (f := ι) (Multiset.prod_ne_zero fun z => not_irreducible_zero (h 0 z))
    rw [Multiset.prod_cons, Polynomial.map_mul] at this ⊢
    exact roots_mul this
  induction s using Multiset.induction with
  | empty => simp
  | cons P s ih =>
    obtain ⟨hP, hs⟩ := Multiset.forall_mem_cons.1 irr
    rw [mul irr, Multiset.filter_add, ← ih hs]
    by_cases c : ∀ e, ∀ α ∈ rootsIn e P, ‖α‖ = r
    · rw [Multiset.filter_cons_of_pos _ (by exact c),
        mul (Multiset.forall_mem_cons.2 ⟨hP, fun x hx => hs x (Multiset.mem_of_mem_filter hx)⟩),
        Multiset.filter_eq_self.2 fun z hz => (conj_iff_roots hP ι hz (‖·‖ = r)).2 c]
    · rw [Multiset.filter_cons_of_neg _ (by exact c),
        Multiset.filter_eq_nil.2 fun z hz => mt (conj_iff_roots hP ι hz (‖·‖ = r)).1 c, zero_add]

theorem hasWeight_part (Q : Place K → M[X]) (w : ℕ) : HasWeight (part Q w) ∅ w := fun v _ e α hα => by
  rw [rootsIn, part, roots_weightPart] at hα
  exact (Multiset.of_mem_filter hα).2 α (minpoly.aeval ℚ α)

end Weights.Purity
