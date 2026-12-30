import Gln.Reciprocity.FontaineMazur.Automorphy.Descent.Orthogonality
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Induced

noncomputable section

open NumberField IsDedekindDomain Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Completion.Descent

open Character Character.Euler

variable {E : Type} [Field E] [NumberField E]

theorem residueDegree_rat (v : Place ℚ) : residueDegree v = 1 :=
  le_antisymm ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_primesAbove_singleton.2 rfl)).trans
    ((sum_residueDegree_le ℚ v.residueChar_prime).trans (by simp))) (residueDegree_pos v)

theorem primesAbove_rat (v : Place ℚ) : primesAbove ℚ {v.residueChar} = {v} :=
  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 (mem_primesAbove_singleton.2 rfl))
    (by simpa [residueDegree_rat] using sum_residueDegree_le ℚ v.residueChar_prime)).symm

theorem under_eq_iff {w : Place E} {v : Place ℚ} : w.under (𝓞 ℚ) = v ↔ w.residueChar = v.residueChar := by
  rw [← Finset.mem_singleton, ← primesAbove_rat, mem_primesAbove_singleton, w.residueChar_under]

theorem inertiaDeg_rat (w : Place E) : w.asIdeal.inertiaDeg (𝓞 ℚ) = residueDegree w := by
  have : w.asIdeal.LiesOver (w.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  rw [residueDegree, Ideal.inertiaDeg_tower (R := ℤ) (w.under (𝓞 ℚ)).asIdeal w.asIdeal, ← residueDegree, residueDegree_rat, one_mul]

theorem tendsto_under : Tendsto (fun w : Place E => w.under (𝓞 ℚ)) cofinite cofinite := fun _ h =>
  (tendsto_residueChar.eventually (eventually_above h)).mono fun w k => k _ w.residueChar_under

theorem exists_place {P : Place E → Prop} (h : ∀ᶠ w in cofinite, P w) : ∃ w, P w := by
  obtain ⟨p, hp, k⟩ := (Nat.infinite_setOf_prime.frequently_cofinite.and_eventually (eventually_above h)).exists
  have : Fact p.Prime := ⟨hp⟩
  exact (exists_residueChar_eq E p).imp k

theorem HasInner.primeMean {x y : Place ℚ → ℂ} {m : ℝ} (h : HasInner x y m) {f : ℕ → ℝ}
    (eq : ∀ᶠ v in cofinite, (x v * conj (y v)).re = f v.residueChar) : PrimeMean f m := by
  refine PrimeMean.congr h ((eventually_above eq).mono fun p k hp => ?_)
  have := Fact.mk hp
  obtain ⟨v, rfl⟩ := exists_residueChar_eq ℚ p
  rw [Finset.sum_filter, primesAbove_rat, Finset.sum_singleton, if_pos (residueDegree_rat v), k v rfl]

variable (E) in
private theorem eventually_unramified : ∀ᶠ p : ℕ in cofinite, ¬(p : ℤ) ∣ discr E :=
  (discr E).natAbs.divisors.eventually_cofinite_notMem.mono fun p h => by simpa [Int.natCast_dvd, discr_ne_zero E] using h

theorem exists_fieldSums_eq (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [IsGalois ℚ E] (α : ℕ → Multiset ℂ) :
    ∃ d : ℝ, ∀ᶠ w : Place E in cofinite, residueDegree w = 1 → fieldSums (baseChange E α) w.residueChar 1 = d * (baseChange E α w).sum := by
  obtain ⟨_⟩ : Nonempty (Algebra E Ω) := ⟨(IsAlgClosed.lift : E →ₐ[ℚ] Ω).toRingHom.toAlgebra⟩
  refine ⟨ind (Traces.Galois.inclusion Ω E).range 1 1, (tendsto_residueChar.eventually (eventually_unramified E)).mono fun w good one => ?_⟩
  rw [← pow_zero (Primes.frob Ω w.residueChar), ind_pow_eq_sum (τ := 1) (c := fun _ => 1) (fun _ _ _ => rfl) w.residueChar_prime good
    (Primes.isFrobenius_frob Ω w.residueChar_prime) fun _ _ _ _ => rfl, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [mem_primesAbove_singleton] at hv
  have : v.asIdeal.LiesOver (.span {(w.residueChar : ℤ)}) := hv ▸ v.liesOver_span_residueChar
  have same : residueDegree v = residueDegree w := Ideal.inertiaDeg_eq_of_isGaloisGroup (.span {(w.residueChar : ℤ)}) _ _ Gal(E/ℚ)
  simp [powerSum, baseChange, same, one, hv]

private theorem of_sat {S : RamanujanSelberg.RealIsobaricSum E} (unitary : S.Unitary) {v : Place E} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters v a) :
    (∀ i, RamanujanSelberg.Sat v (S.f i).φ (satake (S.f i) v)) ∧ ∑ i, satake (S.f i) v = a := by
  obtain ⟨b, sat, rfl⟩ := h
  simpa [satake_eq (sat _), unitary _] using sat

private theorem tempered {S : RamanujanSelberg.RealIsobaricSum E} (unitary : S.Unitary) {Z : System E} (h : ∀ᶠ v in cofinite, S.HasIsobaricSatakeParameters v (Z v) ∧ ∀ z ∈ Z v, ‖z‖ = 1)
    (i : Fin S.r) : (S.f i).IsTemperedAtAlmostAllPlaces :=
  h.mono fun _ k => ⟨_, (of_sat unitary k.1).1 i, fun z hz => k.2 z ((of_sat unitary k.1).2 ▸ Multiset.mem_sum.2 ⟨i, by simp, hz⟩)⟩

theorem exists_induction (h : RamanujanSelberg.C1 ℚ E) (g : RamanujanSelberg.Form E) {Z : System E} (sat : ∀ᶠ w in cofinite, RamanujanSelberg.Sat w g.φ (Z w))
    (unit : ∀ w, ∀ z ∈ Z w, ‖z‖ = 1) : ∃ (r : ℕ) (f : Fin r → RamanujanSelberg.Form ℚ), (∀ i, (f i).IsTemperedAtAlmostAllPlaces) ∧
      ∀ᶠ v in cofinite, ∑ i, trace (f i) v = fieldSums Z v.residueChar 1 := by
  obtain ⟨S, -, unitary, all, -⟩ := h g
  have induced : ∀ᶠ v : Place ℚ in cofinite, S.HasIsobaricSatakeParameters v (∑ w ∈ primesAbove E {v.residueChar}, (Z w).bind (Polynomial.nthRoots (residueDegree w))) := by
    filter_upwards [tendsto_residueChar.eventually ((eventually_above sat).and (eventually_unramified E))] with v k
    have := all v Z fun w e => ⟨w.ramificationIdx_ringOfIntegers_rat.trans (by_contra fun ne =>
      k.2 ((dvd_discr_iff_exists_ramificationIdx_ne_one E v.residueChar_prime).2 ⟨w, under_eq_iff.1 e, ne⟩)), k.1 w (under_eq_iff.1 e)⟩
    rw [show {w : Place E | w.under (𝓞 ℚ) = v} = primesAbove E {v.residueChar} from
      Set.ext fun w => under_eq_iff.trans mem_primesAbove_singleton.symm, finsum_mem_coe_finset] at this
    simpa only [inertiaDeg_rat] using this
  refine ⟨S.r, S.f, tempered unitary (induced.mono fun v k => ⟨k, fun z hz => ?_⟩), induced.mono fun v k => ?_⟩
  · simp only [Multiset.mem_sum, Multiset.mem_bind, Polynomial.mem_nthRoots (residueDegree_pos _)] at hz
    obtain ⟨w, -, _, mem, rfl⟩ := hz
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (residueDegree_pos w).ne').1 (by simpa using unit w _ mem)
  simp only [trace]
  rw [← Multiset.sum_sum, (of_sat unitary k).2, Multiset.sum_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have roots := Poles.sum_nthRoots (residueDegree_pos w) 1
  simp only [pow_one, Multiset.map_id'] at roots
  simp only [Multiset.sum_bind, roots, powerSum]
  split_ifs <;> simp [Multiset.sum_map_mul_left]

structure IsBaseChange {r : ℕ} (f : RamanujanSelberg.Form ℚ) (g : Fin r → RamanujanSelberg.Form E) : Prop where
  rank : ∑ i, (g i).n = f.n
  tempered : ∀ i, (g i).IsTemperedAtAlmostAllPlaces
  sat : ∀ w a, RamanujanSelberg.Sat (w.under (𝓞 ℚ)) f.φ a → (∀ i, RamanujanSelberg.Sat w (g i).φ (satake (g i) w)) ∧ ∑ i, satake (g i) w = a.map (· ^ residueDegree w)

variable {f : RamanujanSelberg.Form ℚ} {r : ℕ} {g : Fin r → RamanujanSelberg.Form E} {B : RamanujanSelberg.Form E}

theorem exists_isBaseChange (h : RamanujanSelberg.BaseChangeExists ℚ E) (hf : f.IsTemperedAtAlmostAllPlaces) : ∃ (r : ℕ) (g : Fin r → RamanujanSelberg.Form E), IsBaseChange f g := by
  obtain ⟨S, rank, unitary, all, -⟩ := h f
  simp only [inertiaDeg_rat] at all
  exact ⟨S.r, S.f, rank, tempered unitary ((tendsto_under.eventually (eventually_sat hf)).mono fun w k =>
    ⟨all w _ k.1, Multiset.forall_mem_map_iff.2 fun z hz => by simp [k.2 z hz]⟩), fun w a k => of_sat unitary (all w a k)⟩

theorem IsBaseChange.exists_hasInner (h : IsBaseChange f g) (hf : f.IsTemperedAtAlmostAllPlaces) (hB : B.IsTemperedAtAlmostAllPlaces) :
    ∃ m ≥ 0, HasInner (trace B) (fun w => trace f (w.under (𝓞 ℚ))) m ∧ ∀ i, B = g i → 1 ≤ m := by
  choose m nonneg inner _ using fun i => Descent.exists_hasInner hB (h.tempered i)
  refine ⟨_, Finset.sum_nonneg fun i _ => nonneg i, (HasInner.sum inner).congr ?_, ?_⟩
  · filter_upwards [tendsto_under.eventually (eventually_sat hf)] with w k one
    simp [trace, ← Multiset.sum_sum, (h.sat w _ k.1).2, one]
  · rintro i rfl
    exact (PrimeMean.unique (hasInner_self hB) (inner i)).trans_le (Finset.single_le_sum (fun i _ => nonneg i) (by simp))

end FontaineMazurTheory.Automorphy.Completion.Descent
