import Gln.GaussianModel.Foundations.Hecke.Equidistribution
import Gln.GaussianModel.Foundations.Ideles.Main
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

noncomputable section
namespace GaussianFoundations.Motives.Fields
open NumberField Filter Topology Finset
open Ideles (Place pnorm DegOne)
open scoped Classical
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {p : ℕ}

theorem pnorm_eq_iff (hp : p.Prime) {v : Place K} : pnorm v = p ↔ (p : 𝓞 K) ∈ v.asIdeal ∧ ∀ x, x - x ^ p ∈ v.asIdeal := by
  let _ := Ideal.Quotient.field v.asIdeal
  have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have e : pnorm v = Fintype.card (𝓞 K ⧸ v.asIdeal) := Nat.card_eq_fintype_card (α := 𝓞 K ⧸ v.asIdeal)
  constructor
  · rintro rfl
    exact ⟨Ideal.absNorm_mem _, fun x => Ideal.Quotient.eq.1 (by rw [e, map_pow, FiniteField.pow_card])⟩
  rintro ⟨m, h⟩
  have : CharP (𝓞 K ⧸ v.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
  have a := Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) p _).1 (FiniteField.cast_card_eq_zero _))
  have b := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) ((FiniteField.forall_pow_eq_one_iff (𝓞 K ⧸ v.asIdeal) _).1 fun u => by
    obtain ⟨x, e⟩ := Ideal.Quotient.mk_surjective u.1
    refine mul_eq_right.1 ((pow_sub_one_mul hp.ne_zero u).trans (Units.ext ?_))
    simpa [e] using (Ideal.Quotient.eq.2 (h x)).symm)
  have := hp.one_lt
  omega

variable (K p) in
def ones : Set (Ideal (𝓞 K)) := {P | P.IsPrime ∧ (p : 𝓞 K) ∈ P ∧ ∀ x, x - x ^ p ∈ P}

theorem ones_eq (hp : p.Prime) : ones K p = (·.1.asIdeal) '' {v : DegOne K | pnorm v.1 = p} := by
  refine subset_antisymm (fun P h => ?_) (Set.image_subset_iff.2 fun v e => ⟨v.1.isPrime, (pnorm_eq_iff hp).1 e⟩)
  have e := (pnorm_eq_iff (v := ⟨P, h.1, by rintro rfl; exact hp.ne_zero (by simpa using h.2.1)⟩) hp).2 h.2
  exact ⟨⟨_, e.symm ▸ hp⟩, e, rfl⟩

theorem finite_ones (hp : p.Prime) : (ones K p).Finite :=
  ones_eq (K := K) hp ▸ ((finite_pnorm_le K p).subset fun _ e => (Nat.cast_le (α := ℝ)).2 e.le).image _

theorem ncard_ones_le (hp : p.Prime) : (ones K p).ncard ≤ Module.finrank ℚ K := by
  have := Fact.mk hp
  have := Fintype.ofFinite ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
  rw [← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank (.span {(p : ℤ)})]
  refine (Set.ncard_le_ncard (s := ones K p) (t := (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) fun P ⟨i, m, _⟩ => ⟨i, Arithmetic.liesOver hp m⟩).trans ?_
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  exact sum_le_sum fun P _ => Nat.mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)

omit [NumberField K] [NumberField F] in
theorem comap_ones (f : 𝓞 F →+* 𝓞 K) {P} (h : P ∈ ones K p) : P.comap f ∈ ones F p :=
  ⟨h.1.comap f, by simpa using h.2.1, fun x => by simpa using h.2.2 (f x)⟩

theorem eventually_two {f g : 𝓞 F →+* 𝓞 K} (ne : f ≠ g) : ∀ᶠ p : ℕ in atTop, p.Prime → (ones K p).Nonempty → 2 ≤ (ones F p).ncard := by
  obtain ⟨x, ne⟩ := DFunLike.ne_iff.1 ne
  refine (eventually_gt_atTop (Ideal.span {f x - g x}).absNorm).mono fun p l hp ⟨P, h⟩ =>
    (Set.one_lt_ncard (finite_ones hp)).2 ⟨_, comap_ones f h, _, comap_ones g h, fun e => l.not_ge ?_⟩
  obtain ⟨v, rfl, rfl⟩ := (ones_eq hp).le h
  obtain ⟨w, c, (k : w.1.asIdeal = _)⟩ := (ones_eq hp).le (comap_ones f h)
  have := Fact.mk hp
  obtain ⟨n, (d : n • _ = _)⟩ := mem_zmultiples_of_prime_card (G := 𝓞 F ⧸ w.1.asIdeal) (g' := Ideal.Quotient.mk _ x) c one_ne_zero
  have m : x - n ∈ v.1.asIdeal.comap f := k ▸ Ideal.Quotient.eq.1 (by simpa using d.symm)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa [sub_eq_zero] using ne))
    (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using sub_mem (Ideal.mem_comap.1 m) (Ideal.mem_comap.1 (e.le m)))))

def stretch (a : ℝ) : Finset ℕ := {p ∈ Iic ⌊Real.exp (a + 1)⌋₊ | p.Prime ∧ Real.log p ∈ Set.Ioc a (a + 1)}

theorem mem_stretch {a} : p ∈ stretch a ↔ p.Prime ∧ Real.log p ∈ Set.Ioc a (a + 1) :=
  mem_filter.trans (and_iff_right_of_imp fun h => mem_Iic.2 (Nat.le_floor (Real.le_exp_of_log_le h.2.2)))

variable (K) in
theorem tendsto_ones : Tendsto (fun a => ∑ p ∈ stretch a, (ones K p).ncard * (Real.log p / p)) atTop (𝓝 1) := by
  refine (HeckeCharacters₂.tendsto_window K zero_le_one).congr fun a => ?_
  have fin := (finite_log_le K (a + 1)).subset (t := {v | Real.log (pnorm v.1) ∈ Set.Ioc a (a + 1)}) fun _ h => h.2
  rw [primeMass, finsum_mem_eq_finite_toFinset_sum _ fin, ← sum_fiberwise_of_maps_to' (t := stretch a) (g := fun v : DegOne K => pnorm v.1)
    (fun v m => mem_stretch.2 ⟨v.2, fin.mem_toFinset.1 m⟩) fun p => Real.log p / p]
  refine sum_congr rfl fun p m => ?_
  obtain ⟨hp, m⟩ := mem_stretch.1 m
  rw [sum_const, nsmul_eq_mul, ones_eq hp, Set.ncard_image_of_injective _ fun _ _ e => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext e),
    ← Set.ncard_coe_finset]
  congr 3; ext v
  exact mem_filter.trans (and_iff_right_of_imp (by rintro rfl; exact fin.mem_toFinset.2 m))

theorem hom_eq_of_ones (h : ∀ᶠ p : ℕ in atTop, p.Prime → (ones F p).Nonempty) (f g : 𝓞 F →+* 𝓞 K) : f = g := by
  by_contra ne
  obtain ⟨n, h⟩ := eventually_atTop.1 (h.and (eventually_two ne))
  refine absurd (le_of_tendsto_of_tendsto (((tendsto_ones ℚ).const_mul (Module.finrank ℚ K : ℝ)).add (tendsto_ones K))
    ((tendsto_ones F).const_mul (Module.finrank ℚ K : ℝ)) ?_) (by simp)
  filter_upwards [eventually_ge_atTop (n : ℝ)] with a l
  simp only [mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul]
  refine sum_le_sum fun p m => mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨hp, m⟩ := mem_stretch.1 m
  obtain ⟨one, two⟩ := h p ((Nat.cast_le (α := ℝ)).1 (by linarith [m.1, Real.log_le_self p.cast_nonneg]))
  norm_cast
  grw [ncard_ones_le (K := ℚ) hp, Module.finrank_self]
  obtain e | e := (ones K p).eq_empty_or_nonempty
  · grw [← Nat.succ_le_of_lt ((Set.ncard_pos (finite_ones hp)).2 (one hp))]; simp [e]
  · grw [ncard_ones_le (K := K) hp, ← two hp e]; omega

theorem eq_top_of_frobenius {H : Subgroup GalQ} (o : (H : Set GalQ) ∈ 𝓝 1) (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ σ ∈ H, IsFrobenius p σ) : H = ⊤ := by
  obtain ⟨E, _, _, s⟩ := GalQ.exists_field o
  let F := IntermediateField.fixedField H
  have le : F ≤ E := (IntermediateField.fixedField_le s).trans (InfiniteGalois.fixedField_fixingSubgroup E).le
  let i := IntermediateField.inclusion le
  have : NumberField F := { to_finiteDimensional := .of_injective i.toLinearMap i.injective }
  have ones p : (∃ σ ∈ H, IsFrobenius p σ) → (ones F p).Nonempty := fun ⟨σ, m, 𝔭, _, a, b⟩ => ⟨𝔭.under _, inferInstance, by simpa, fun x => by
    have e : σ • algebraMap _ (𝓞 Qbar) x = algebraMap _ _ x := RingOfIntegers.ext (x.1.2 ⟨σ, m⟩)
    simpa [e] using b (algebraMap _ _ x)⟩
  refine top_unique fun g _ => (InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen (H.isOpen_of_mem_nhds o)⟩).le fun x => ?_
  have e : (GalQ.res E g : E →+* E).comp i.toRingHom = i.toRingHom := IsFractionRing.ringHom_ext (A := 𝓞 F) fun x =>
    congr(($(hom_eq_of_ones (h.mono fun p k => ones p ∘ k)
      (RingOfIntegers.mapRingHom ((GalQ.res E g : E →+* E).comp i.toRingHom)) (RingOfIntegers.mapRingHom i.toRingHom)) x).1)
  exact (AlgEquiv.restrictNormalHom_apply E g (i x)).symm.trans congr(($e x).1)

end GaussianFoundations.Motives.Fields
