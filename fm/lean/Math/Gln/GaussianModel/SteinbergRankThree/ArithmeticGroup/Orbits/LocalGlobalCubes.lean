import Gln.GaussianModel.RankTwo.BaseField.Existence.Takagi.Frobenius
import Gln.GaussianModel.Foundations.Ideles.FiniteCompletions

namespace SteinbergRankThree

open NumberField GaussianFoundations.Ideles Filter Polynomial MulAction Takagi

theorem Orbits.smul_eq_self {H X : Type*} [Group H] [Finite H] [Finite X] [MulAction H X] [IsPretransitive H X] (h : ∀ g : H, ∃ x : X, g • x = x)
    (g : H) (x : X) : g • x = x := by
  classical
  have := Fintype.ofFinite H
  have := Fintype.ofFinite X
  by_contra ne
  have lt := Finset.sum_lt_sum (s := .univ) (f := fun _ : H => 1) (g := fun g => Fintype.card (fixedBy X g))
    (fun g _ => Fintype.card_pos_iff.2 (nonempty_subtype.2 (h g)))
    ⟨1, Finset.mem_univ _, Fintype.one_lt_card_iff.2 ⟨⟨g • x, one_smul ..⟩, ⟨x, one_smul ..⟩, fun e => ne congr($(e).1)⟩⟩
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, ← Fintype.card_eq_sum_ones] at lt
  exact lt.not_ge (mul_le_of_le_one_left' (Fintype.card_le_one_iff_subsingleton.2 ((pretransitive_iff_subsingleton_quotient H X).1 ‹_›)))

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exists_pow_of_residues (p : n.Prime) {a : 𝓞 K} (h : ∀ᶠ v : Place K in cofinite, ∃ b, b ^ n - a ∈ v.asIdeal) : ∃ b : K, b ^ n = a := by
  by_contra! no
  have irr := X_pow_sub_C_irreducible_of_prime p no
  have monic := monic_X_pow_sub_C (a : K) p.ne_zero
  set f := X ^ n - C (a : K)
  obtain ⟨M, _, _, _, _, split⟩ : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsGalois K M), (f.map (algebraMap K M)).Splits :=
    ⟨f.SplittingField, _, .of_module_finite K _, _, {}, SplittingField.splits f⟩
  have root {x : M} : x ∈ f.rootSet M ↔ x ^ n = algebraMap K M a := by rw [monic.mem_rootSet]; simp [f, sub_eq_zero]
  have : IsPretransitive Gal(M/K) (f.rootSet M) := ⟨fun x y => .imp (fun _ => Subtype.ext) <| (Normal.minpoly_eq_iff_mem_orbit M).1 <|
    (minpoly.eq_of_irreducible_of_monic irr (monic.mem_rootSet.1 y.2) monic).symm.trans (minpoly.eq_of_irreducible_of_monic irr (monic.mem_rootSet.1 x.2) monic)⟩
  let int (x : f.rootSet M) : 𝓞 M := ⟨x, .of_pow p.pos (root.1 x.2 ▸ a.isIntegral_coe.algebraMap)⟩
  have apart (x y) : ∀ᶠ P in away M, P ≠ ⊤ → int x - int y ∈ P → x = y := by
    by_cases e : x = y
    · simp [e]
    · exact (eventually_notMem (a := int x - int y) fun z => e (Subtype.ext congr($(sub_eq_zero.1 z).1))).mono fun _ h t m => (h t m).elim
  have good := (eventually_all_finite h).2 fun (v : Place K) _ => show ∀ᶠ 𝔭 in away K, 𝔭 ≠ v.asIdeal from
    let ⟨_, m, z⟩ := v.asIdeal.ne_bot_iff.1 v.ne_bot; (eventually_notMem z).mono fun _ h e => h (e ▸ v.isPrime.ne_top) (e ▸ m)
  have fix (g : Gal(M/K)) : ∃ x : f.rootSet M, g • x = x := by
    obtain ⟨P, ⟨max, prime, frob⟩, good, apart⟩ :=
      ((chebotarev g).and_eventually ((tendsto_under.eventually good).and (eventually_all.2 fun x => eventually_all.2 (apart x)))).exists
    obtain ⟨b, m⟩ : ∃ b, b ^ n - a ∈ P.under (𝓞 K) := not_not.1 fun k => good ⟨P.under _, inferInstance, fun e => prime.ne_zero (by simp [e])⟩ k rfl
    have e : algebraMap _ (𝓞 M) (b ^ n - a) = ∏ x, (algebraMap _ _ b - int x) := RingOfIntegers.coe_injective <| by
      classical
      have := split.eval_eq_prod_roots_of_monic (monic.map _) (algebraMap K M b)
      rw [← (nodup_roots irr.separable.map).dedup] at this
      rw [map_prod]
      refine .trans (by simp [f]; rfl) (this.trans (Finset.prod_subtype (f.aroots M).toFinset (by simp [rootSet_def]) _))
    obtain ⟨x, -, m⟩ := Ideal.IsPrime.prod_mem_iff.1 (e ▸ Ideal.mem_comap.1 m : _ ∈ P)
    have k := add_mem (GaussianFoundations.Artin.frob_iff.1 frob (algebraMap _ _ b - int x)) (P.pow_mem_of_mem m _ prime.pos)
    rw [sub_add_cancel, smul_sub, smul_algebraMap] at k
    exact ⟨x, apart _ _ max.ne_top (sub_sub_sub_cancel_left (G := 𝓞 M) .. ▸ sub_mem m k)⟩
  obtain ⟨x, -⟩ := fix 1
  obtain ⟨b, e⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x.1).2 fun g => congr($(Orbits.smul_eq_self fix g x).1)
  exact no b ((algebraMap K M).injective (by rw [map_pow, e, root.1 x.2]))

theorem exists_pow_of_local (p : n.Prime) {a : K} (h : ∀ᶠ v : Place K in cofinite, ∃ b : v.adicCompletion K, b ^ n = algebraMap K _ a) :
    ∃ b, b ^ n = a := by
  obtain ⟨d, z, c, e⟩ : ∃ d ≠ 0, ∃ c : 𝓞 K, c = a * d ^ n := by
    obtain ⟨c, d, m, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
    have z : algebraMap _ K d ≠ 0 := by simpa using m
    exact ⟨_, z, c * d ^ (n - 1), by rw [← mul_pow_sub_one p.ne_zero, ← mul_assoc, div_mul_cancel₀ _ z]; simp⟩
  refine (exists_pow_of_residues p (a := c) (h.mono fun v ⟨b, h⟩ => ?_)).elim fun b h => ⟨b / d, by simp [div_pow, h, e, z]⟩
  obtain ⟨b, h⟩ : ∃ b : v.adicCompletion K, b ^ n = algebraMap K _ c := ⟨b * algebraMap K _ d, by rw [e, mul_pow, h, map_mul, map_pow]⟩
  obtain ⟨ε, pos, near⟩ := Metric.continuous_iff.1 (continuous_pow n) b 1 one_pos
  refine (exists_int_near v ((pow_le_one_iff_of_nonneg (norm_nonneg b) p.ne_zero).1 (by rw [← norm_pow, h]; exact norm_int_le v c)) pos).imp
    fun x lt => (norm_int_lt_iff v _).1 ?_
  simpa only [dist_eq_norm, h, map_sub, map_pow] using near _ ((dist_eq_norm' ..).trans_lt lt)

end SteinbergRankThree
