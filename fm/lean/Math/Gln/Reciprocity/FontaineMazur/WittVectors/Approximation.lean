import Gln.Reciprocity.FontaineMazur.WittVectors.AxApproximation
import Gln.Reciprocity.FontaineMazur.WittVectors.Embeddings
import Gln.Reciprocity.FontaineMazur.WittVectors.Different

noncomputable section

open NumberField IsDedekindDomain FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods

namespace FontaineMazurTheory.Witt

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {d k J : ℕ}

def IsNarrow (d : ℕ) (N : Level Ω) : Prop := ∀ γ ∉ N, ∃ H, N.toSubgroup ≤ H ∧ H.index ≤ d ∧ γ ∉ H

variable (Ω) in
def narrow (d : ℕ) : Filter Gal(Ω/ℚ) where
  sets := {s | ∃ N : Level Ω, IsNarrow d N ∧ ∀ γ ∈ N, γ ∈ s}
  univ_sets := ⟨⟨⊤, Subgroup.normal_top⟩, fun _ h => (h trivial).elim, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨N, h, mem⟩ sub => ⟨N, h, fun γ hγ => sub (mem γ hγ)⟩
  inter_sets := fun ⟨N, h, mem⟩ ⟨N', h', mem'⟩ => ⟨N ⊓ N', fun γ hγ => (not_and_or.1 hγ).elim
    (fun out => (h γ out).imp fun _ => .imp_left fun le _ h => le h.1) fun out => (h' γ out).imp fun _ => .imp_left fun le _ h => le h.2,
    fun γ hγ => ⟨mem γ hγ.1, mem' γ hγ.2⟩⟩

theorem eventually_narrow {H : Subgroup Gal(Ω/ℚ)} (isOpen : IsOpen (H : Set Gal(Ω/ℚ))) (le : H.index ≤ d) : ∀ᶠ γ in narrow Ω d, γ ∈ H := by
  have := H.quotient_finite_of_isOpen isOpen
  have := H.finiteIndex_of_finite_quotient
  refine ⟨⟨⟨H.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen isOpen))⟩,
    H.normalCore_normal⟩, fun γ out => ?_, fun _ h => H.normalCore_le h⟩
  obtain ⟨b, hb⟩ := not_forall.1 out
  exact ⟨H.comap (MulAut.conj b).toMonoidHom, fun _ h => h b, (H.index_comap_of_surjective (MulAut.conj b).surjective).trans_le le, hb⟩

theorem IsNarrow.exponent_le {N : Level Ω} (h : IsNarrow d N) :
    ((discr N.Fixed).natAbs.factorization ℓ / Module.finrank ℚ N.Fixed : ℝ) ≤ (1 + Nat.log ℓ d) * 2 := by
  rw [div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
  norm_cast
  refine (differentLE_of_index (N.res_surjective.forall.2 fun γ ne => ?_)).factorization_le hℓ.out
  obtain ⟨H, le, index, out⟩ := h γ (mt N.res_eq_one.2 ne)
  rw [← N.ker_res] at le
  exact ⟨H.map N.res, (H.index_map_eq N.res_surjective le).trans_le index, by rwa [← Subgroup.mem_comap, Subgroup.comap_map_eq_self le]⟩

theorem index_stabilizer_eq (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L] (x : L) :
    (MulAction.stabilizer Gal(L/K) x).index = (minpoly K x).natDegree := by
  rw [MulAction.index_stabilizer, ← Polynomial.card_rootSet_eq_natDegree (K := L) (IsGalois.separable K x) (IsGalois.splits K x),
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  congr 1
  ext y
  rw [← Normal.minpoly_eq_iff_mem_orbit, ← isConjRoot_iff_mem_minpoly_rootSet (IsGalois.integral K x), isConjRoot_def, eq_comm]

variable [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl ℓ)

open Polynomial in
theorem exists_ringOfIntegersToZbar_near (y : PadicAlgClosureIntegers₄ ℓ) : ∃ a : 𝓞 Ω, ringOfIntegersToZbar e a - y ∈ ball ℓ 1 ∧
    (MulAction.stabilizer Gal(Ω/ℚ) (a : Ω)).index ≤ (MulAction.stabilizer (PeriodRingTheory.GalK ℚ_[ℓ]) y.1).index := by
  have int : IsIntegral ℤ_[ℓ] y.1 := y.2
  have monic := minpoly.monic int
  have pos := minpoly.natDegree_pos int
  simp only [index_stabilizer_eq, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[ℓ] int, monic.natDegree_map]
  set f := minpoly ℤ_[ℓ] y.1
  have : Fact (1 < ℓ ^ f.natDegree) := ⟨Nat.one_lt_pow pos.ne' hℓ.out.one_lt⟩
  obtain ⟨g, eq, degree, hg⟩ := lifts_and_natDegree_eq_and_monic (f := Int.castRingHom _)
    (mem_lifts_of_surjective ZMod.intCast_surjective _) (monic.map (PadicInt.toZModPow f.natDegree))
  rw [monic.natDegree_map] at degree
  obtain ⟨h, hh⟩ : C ((ℓ : ℤ_[ℓ]) ^ f.natDegree) ∣ g.map (algebraMap ℤ _) - f := (C_dvd_iff_dvd_coeff ..).2 fun i => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
    simpa [sub_eq_zero] using congrArg (coeff · i) eq
  have small : ‖aeval y.1 g‖ ≤ (ℓ : ℝ)⁻¹ ^ f.natDegree := by
    have := congrArg (aeval y.1) hh
    rw [map_sub, aeval_map_algebraMap, minpoly.aeval, sub_zero] at this
    grw [this, map_mul, norm_mul, ← aeval_subalgebra_coe h, isIntegral_iff_norm_le.1 (aeval y h).2]
    simp [norm_ell]
  obtain ⟨z, root, near⟩ := PeriodRingTheory.exists_root_near (h := g.map (algebraMap ℤ _)) (by rwa [hg.natDegree_map, degree]) y.1
  rw [(hg.map _).leadingCoeff, norm_one, one_mul, hg.natDegree_map, degree, eval_map_algebraMap, norm_sub_rev] at near
  rw [RingHom.ext_int (algebraMap ℤ _) (e.comp (algebraMap ℤ Ω)), ← map_map, (IsAlgClosed.splits _).roots_map] at root
  obtain ⟨a, mem, rfl⟩ := Multiset.mem_map.1 root
  replace root := (mem_aroots.1 mem).2
  refine ⟨⟨a, g, hg, root⟩, (le_of_pow_le_pow_left₀ pos.ne' (by positivity) (near.trans small)).trans (Real.rpow_neg_one _).ge, ?_⟩
  rw [← degree, ← hg.natDegree_map (algebraMap ℤ ℚ)]
  exact natDegree_le_natDegree (minpoly.min ℚ a (hg.map _) (by rwa [aeval_map_algebraMap]))

theorem exists_narrow_modEq {H : Subgroup (PeriodRingTheory.GalK ℚ_[ℓ])} (index : H.index ∈ Set.Ioc 0 d) {Y : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)}
    (fixed : ∀ g ∈ H, ∀ i < k, g • Y.coeff i = Y.coeff i) : ∃ b : WittVector ℓ (𝓞 Ω), (∀ᶠ γ in narrow Ω d, conj γ b = b) ∧
      WittVector.map (ringOfIntegersToZbar e) b ≡ Y [SMOD vanishing k (ball ℓ 2⁻¹)] := by
  choose a near le using fun i => exists_ringOfIntegersToZbar_near e (Y.coeff i)
  refine ⟨.mk ℓ fun i => if i < k then a i else 0, ?_, modEq_of_coeff (by norm_num) fun i hi => by simpa [hi] using near i⟩
  filter_upwards [(Set.finite_Iio k).eventually_all.2 fun i hi => eventually_narrow (stabilizer_isOpen_of_isIntegral (a i : Ω))
    ((le i).trans ((Nat.le_of_dvd index.1 (Subgroup.index_dvd_of_le fun g hg => congrArg Subtype.val (fixed g hg i hi))).trans index.2))] with γ h
  refine WittVector.ext fun i => ?_
  by_cases hi : i < k <;> simp [hi]
  exact RingOfIntegers.ext (h i hi)

theorem exists_approximation (hJ : 8 * k * ℓ ^ k ≤ 2 ^ J) (N₀ : Level Ω) (hd : 4 ^ (J * k) * N₀.toSubgroup.index ≤ d)
    (f : Gal(Ω/ℚ) → WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) (level : ∀ γ, ∀ ν ∈ N₀, f (γ * ν) ≡ f γ [SMOD vanishing k (ball ℓ 1)])
    (moves : ∀ g γ, f (Periods.restrict e g * γ) ≡ conj g (f γ) [SMOD vanishing k (ball ℓ 1)]) :
    ∃ b : WittVector ℓ (𝓞 Ω), (∀ᶠ γ in narrow Ω d, conj γ b = b) ∧
      ∀ γ, WittVector.map (ringOfIntegersToZbar e) (conj γ b) ≡ f γ [SMOD vanishing k (ball ℓ 2⁻¹)] := by
  have half := vanishing_anti (ℓ := ℓ) (k := k) (show (2⁻¹ : ℝ) ≤ 1 by norm_num)
  have := N₀.toSubgroup.quotient_finite_of_isOpen N₀.isOpen
  have pos := Nat.pos_of_ne_zero N₀.toSubgroup.index_ne_zero_of_finite
  have dvd : (N₀.toSubgroup.comap (Periods.restrict e)).index ∣ N₀.toSubgroup.index := by
    rw [Subgroup.index_comap]; exact Subgroup.relIndex_dvd_index_of_normal ..
  have each (q : Gal(Ω/ℚ) ⧸ N₀.toSubgroup) : ∃ b : WittVector ℓ (𝓞 Ω), (∀ᶠ γ in narrow Ω d, conj γ b = b) ∧
      ∀ γ : Gal(Ω/ℚ), q = γ → WittVector.map (ringOfIntegersToZbar e) b ≡ f γ [SMOD vanishing k (ball ℓ 2⁻¹)] := by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨H, le, index, Y, fixed, eq⟩ := exists_fixed_modEq hJ (N₀.toSubgroup.comap (Periods.restrict e)) fun g hg =>
      (moves g γ).symm.trans (by simpa [← mul_assoc] using level γ _ (N₀.isNormal'.conj_mem' _ hg γ))
    refine (exists_narrow_modEq e (H := H) (Y := Y) (k := k) ?_ fun g hg i _ => congrArg (·.coeff i) (fixed g hg)).imp fun b =>
      .imp_right fun h γ' same => (h.trans eq.symm).trans (by simpa using ((level γ _ (QuotientGroup.eq.1 same)).mono half).symm)
    rw [← Subgroup.relIndex_mul_index le]
    exact ⟨mul_pos index.1 (Nat.pos_of_dvd_of_pos dvd pos), (Nat.mul_le_mul index.2 (Nat.le_of_dvd pos dvd)).trans hd⟩
  choose t fixed near using each
  obtain ⟨N, hN, mem⟩ := (Filter.eventually_all.2 fixed).and (eventually_narrow (H := N₀.toSubgroup) N₀.isOpen
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hd))
  obtain ⟨x, hx, value⟩ := exists_interpolation e N (fun γ => (t γ).coeff) (fun γ i ν hν => congrArg (·.coeff i) ((mem ν hν).1 γ))
    fun γ ν hν => by rw [QuotientGroup.mk_mul_of_mem γ (mem ν hν).2]
  refine ⟨.mk ℓ x, ⟨N, hN, fun ν hν => WittVector.ext fun i => hx i ν hν⟩, fun γ => ?_⟩
  obtain ⟨g, hg⟩ := value γ
  have := conj_modEq g⁻¹ (((modEq_of_coeff (X := WittVector.map (ringOfIntegersToZbar e) (conj (Periods.restrict e g * γ) (.mk ℓ x))) (by norm_num)
    fun i _ => by exact map_sub (ringOfIntegersToZbar e) .. ▸ hg i).trans (near _ (Periods.restrict e g * γ) rfl)).trans ((moves g γ).mono half))
  rw [conj_mul, map_conj_restrict] at this
  simpa only [← conj_mul, inv_mul_cancel, conj_one] using this

end FontaineMazurTheory.Witt
