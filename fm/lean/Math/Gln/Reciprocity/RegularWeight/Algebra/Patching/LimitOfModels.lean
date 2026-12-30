import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LevelCommutativeAlgebra
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.TameEquations
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Algebra.Patching.CompleteLocalDomain
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.Algebra.Patching.UltrafilterPoints
import Gln.Reciprocity.RegularWeight.Algebra.Patching.TruncatedPowerSeries
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
section

open scoped Matrix
open DerivedPatching DerivedPatching.GradedMatrixComplexes DerivedPatching.At IsLocalRing Filter NormFunctor.UltralimitOfActions NormFunctor.MinimalComplexGrading
open Ideal.Quotient (mk factor)

namespace NormFunctor.GhostMapNullHomotopy
variable {A : Type} [CommRing A] [IsLocalRing A] {U : Ultrafilter ℕ} {H : ℕ → Type} [∀ n, CommRing (H n)]
  {s : ∀ n, A →+* H n} {I : ℕ → Ideal A} {D N : ℕ} {dg : Fin N → ℕ} {Cn : ∀ n, Cx (H n)}
  {Dn : ∀ n, SquareMatrix₉ N (A ⧸ I n)} {Tn : ∀ n, H n → SquareMatrix₉ N (A ⧸ I n)} {G : ℕ → Prop}

omit [IsLocalRing A] in
theorem nul_pow_succ_of_forall_mem_An0_bot {n : ℕ} (hdg : ∀ i, dg i ≤ D) (hF : TermsFreeOverQuotient (Cn n) (s n) (I n))
    (hact : Act (s n) (mk (I n)) dg (Dn n) (Tn n))
    (hann : ∀ (𝔟 : Ideal A) (h𝔟 : I n ≤ 𝔟) j,
      Ann (factor h𝔟) dg (Dn n) (Tn n) j = (Cn n).QuotientCohomologyAnnihilator (𝔟.map (s n)) j)
    {b : H n} (hb : ∀ j, b ∈ (Cn n).QuotientCohomologyAnnihilator ⊥ j) : IsMatrixNullHomotopic dg (Dn n) (Tn n (b ^ (D + 1))) := by
  have kil : ∀ j, KillsCohomology₃ dg (Dn n) (Tn n b) j := fun j => by
    have h3 : b ∈ (Cn n).QuotientCohomologyAnnihilator ((I n).map (s n)) j := annihilator_cohomology_subset_map hF j (hb j)
    rw [← hann (I n) le_rfl j] at h3
    have h4 : KillsCohomology₃ dg ((Dn n).map (factor (le_refl (I n)))) ((Tn n b).map (factor (le_refl (I n)))) j := h3
    rw [Ideal.Quotient.factor_eq] at h4
    simpa using h4
  have h5 := DerivedPatching.C.ghostM _ _ D dg (Dn n) (fun _ => Tn n b) hact.dif hdg fun _ => ⟨hact.chn _, kil⟩
  have e : (List.ofFn fun _ : Fin (D + 1) => Tn n b).prod = Tn n b ^ (D + 1) := by
    simp [List.ofFn_const, pow_succ']
  rw [e] at h5
  exact isMatrixNullHomotopic_of_sub h5 (act_pow hact b (D + 1))

theorem core (ul : ∀ a : ℕ → A, ∃ L, ∀ r, ∀ᶠ n in (U : Filter ℕ), L - a n ∈ maximalIdeal A ^ r)
    (sep : ∀ x : A, (∀ r, x ∈ maximalIdeal A ^ r) → x = 0)
    (fS : ∀ r, Finite (A ⧸ maximalIdeal A ^ r))
    (hI : ∀ r, ∀ᶠ n in (U : Filter ℕ), I n ≤ maximalIdeal A ^ r)
    (hdg : ∀ i, dg i ≤ D) (hG : ∀ᶠ n in (U : Filter ℕ), G n)
    (hF : ∀ n, G n → TermsFreeOverQuotient (Cn n) (s n) (I n))
    (hact : ∀ n, G n → Act (s n) (mk (I n)) dg (Dn n) (Tn n))
    (hann : ∀ n, G n → ∀ (𝔟 : Ideal A) (h𝔟 : I n ≤ 𝔟) j,
      Ann (factor h𝔟) dg (Dn n) (Tn n) j = (Cn n).QuotientCohomologyAnnihilator (𝔟.map (s n)) j) :
    ∃ (d : SquareMatrix₉ N A) (τ : (∀ n, H n) → SquareMatrix₉ N A), Act (RingHom.pi s) (RingHom.id _) dg d τ ∧
    (∀ f : ∀ n, H n, (∀ᶠ n in (U : Filter ℕ), ∀ j, f n ∈ (Cn n).QuotientCohomologyAnnihilator ⊥ j) → IsMatrixNullHomotopic dg d (τ (f ^ (D + 1)))) ∧
    (∀ (J : Ideal A) (r : ℕ), maximalIdeal A ^ r ≤ J → ∀ f j, KillsCohomology₃ dg (d.map (mk J)) ((τ f).map (mk J)) j ↔
      ∀ᶠ n in (U : Filter ℕ), f n ∈ (Cn n).QuotientCohomologyAnnihilator (J.map (s n)) j) ∧
    ∀ k, ∃ (c : ℕ) (𝔨 : ∀ n, Ideal (H n)), (∀ n, Finite (H n ⧸ 𝔨 n) ∧ Nat.card (H n ⧸ 𝔨 n) ≤ c) ∧
      ∀ f : ∀ n, H n, (∀ᶠ n in (U : Filter ℕ), f n ∈ 𝔨 n) →
        IsMatrixNullHomotopic dg (d.map (mk (maximalIdeal A ^ k))) ((τ f).map (mk (maximalIdeal A ^ k))) := by
  obtain ⟨d, hd⟩ := ex_lim ul Dn
  choose τ hτ using fun f : ∀ n, H n => ex_lim ul fun n => Tn n (f n)
  refine ⟨d, τ, lim_act sep hI ul hd hτ (hG.mono hact), fun f hf => ?_, fun J r hJ f j => ?_, fun k => ?_⟩
  · exact nullHomotopic_of_ultralimit sep hI ul hd (hτ _) ((hG.and hf).mono fun n hn =>
      nul_pow_succ_of_forall_mem_An0_bot hdg (hF n hn.1) (hact n hn.1) (hann n hn.1) hn.2)
  · have key : ∀ᶠ n in (U : Filter ℕ), (KillsCohomology₃ dg (d.map (mk J)) ((τ f).map (mk J)) j ↔
        f n ∈ (Cn n).QuotientCohomologyAnnihilator (J.map (s n)) j) :=
      ((hd.ev hI hJ).and (((hτ f).ev hI hJ).and hG)).mono fun n ⟨⟨a, h1⟩, ⟨_, h2⟩, h3⟩ => by
        rw [h1, h2, ← hann n h3 _ a j]; exact Iff.rfl
    refine ⟨fun hk => key.mono fun n h => h.1 hk, fun hk => ?_⟩
    obtain ⟨n, h1, h2⟩ := (key.and hk).exists
    exact h1.2 h2
  · have fk := fS k
    have ex : ∀ n, ∃ 𝔨 : Ideal (H n), (Finite (H n ⧸ 𝔨) ∧
        Nat.card (H n ⧸ 𝔨) ≤ Nat.card (SquareMatrix₉ N (A ⧸ maximalIdeal A ^ k))) ∧
        (G n → ∀ a : I n ≤ maximalIdeal A ^ k, ∀ b ∈ 𝔨,
          IsMatrixNullHomotopic dg ((Dn n).map (factor a)) ((Tn n b).map (factor a))) := fun n => by
      by_cases hg : G n ∧ I n ≤ maximalIdeal A ^ k
      · exact ⟨NullHomotopicIdeal₂ (act_map_ringHom (hact n hg.1) (factor hg.2)), finite_quotient_nullHomotopic_ideal _, fun _ _ _ hb => hb⟩
      · have : Subsingleton (H n ⧸ (⊤ : Ideal (H n))) := Ideal.Quotient.subsingleton_iff.2 rfl
        exact ⟨⊤, ⟨inferInstance, by rw [Nat.card_of_subsingleton (0 : H n ⧸ ⊤)]; exact Nat.card_pos⟩,
          fun h a => absurd ⟨h, a⟩ hg⟩
    choose 𝔨 h1 h2 using ex
    refine ⟨_, 𝔨, h1, fun f hf => ?_⟩
    obtain ⟨n, ⟨a, e1⟩, ⟨_, e2⟩, hn, hfn⟩ :=
      ((hd.ev hI le_rfl).and (((hτ f).ev hI le_rfl).and (hG.and hf))).exists
    rw [e1, e2]
    exact h2 n hn a _ hfn
end NormFunctor.GhostMapNullHomotopy
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation Filter DerivedPatching NormFunctor.MinimalComplexGrading
open Ideal.Quotient (mk factor)

theorem NormFunctor.C.patched_limit_complex (hM : NormFunctor.C.MinimalModelOverFiniteQuotient) : NormFunctor.C.Pat := by
  intro l _ E h D _ U H _ s 𝒯 fd
  have cp := (mvPowerSeriesCompleteLocal fd (Fin h)).complete
  have ul : ∀ a : ℕ → PS E h, ∃ L, ∀ r, ∀ᶠ n in (U : Filter ℕ), L - a n ∈ maximalIdeal (PS E h) ^ r :=
    fun a => DerivedPatching.UltrafilterChevalleyLimit.exists_ultrafilter_limit_adic fd (mvPowerSeriesCompleteLocal fd (Fin h)) U a
  have fS : ∀ r, Finite (PS E h ⧸ maximalIdeal (PS E h) ^ r) := PolarisedDeformation.ca2.fin_pow fd (mvPowerSeriesCompleteLocal fd (Fin h))
  have : IsHausdorff (maximalIdeal (PS E h)) (PS E h) := cp.toIsHausdorff
  have sep : ∀ x : PS E h, (∀ r, x ∈ maximalIdeal (PS E h) ^ r) → x = 0 := fun x hx =>
    haus_eq (I := maximalIdeal (PS E h)) fun r => by simpa using hx r
  have f1 : Finite (PS E h ⧸ maximalIdeal (PS E h)) := by simpa using fS 1
  have hκ : ∀ r, ∀ᶠ n in (U : Filter ℕ), r ≤ 𝒯.κ n := fun r => 𝒯.lim.eventually_ge_atTop r
  have hI : ∀ r, ∀ᶠ n in (U : Filter ℕ), maximalIdeal (PS E h) ^ 𝒯.κ n ≤ maximalIdeal (PS E h) ^ r :=
    fun r => (hκ r).mono fun n hn => Ideal.pow_le_pow_right hn
  obtain ⟨n₀, g₀⟩ := 𝒯.good.exists
  have ee : ∀ j, ∃ e, 𝒯.c j = Nat.card (PS E h ⧸ maximalIdeal (PS E h)) ^ e := fun j => by
    have := (g₀.2.1 j).1
    rw [← (g₀.2.1 j).2]
    exact h_card (C := 𝒯.C n₀) (s := s n₀) _ j
  choose e he using ee
  obtain ⟨N, dg, hdg, hcard⟩ := exists_degree_function_card_fiber_eq D e
  have hc : ∀ j, 𝒯.c j = Nat.card (PS E h ⧸ maximalIdeal (PS E h)) ^
      (Finset.univ.filter fun i => dg i = j).card := fun j => by
    rw [hcard]
    split_ifs with hj
    · exact he j
    · rw [pow_zero]; exact g₀.2.2 j (not_le.1 hj)
  let G : ℕ → Prop := fun n => (TermsFreeOverQuotient (𝒯.C n) (s n) (maximalIdeal (PS E h) ^ 𝒯.κ n) ∧
    Card (𝒯.C n) ((maximalIdeal (PS E h)).map (s n)) 𝒯.c D) ∧ 1 ≤ 𝒯.κ n
  have ex : ∀ n, ∃ p : SquareMatrix₉ N (PS E h ⧸ maximalIdeal (PS E h) ^ 𝒯.κ n) ×
      (H n → SquareMatrix₉ N (PS E h ⧸ maximalIdeal (PS E h) ^ 𝒯.κ n)), G n →
      Act (s n) (mk _) dg p.1 p.2 ∧ ∀ (𝔟 : Ideal (PS E h)) (h𝔟 : maximalIdeal (PS E h) ^ 𝒯.κ n ≤ 𝔟) j,
        Ann (factor h𝔟) dg p.1 p.2 j = (𝒯.C n).QuotientCohomologyAnnihilator (𝔟.map (s n)) j := fun n => by
    by_cases hg : G n
    · obtain ⟨dn, τn, h1, h2⟩ := hM _ _ (s n) (maximalIdeal (PS E h) ^ 𝒯.κ n) (maximalIdeal (PS E h))
        (𝒯.C n) N dg inferInstance (fS _) ⟨_, le_rfl⟩ (Ideal.pow_le_self (by have := hg.2; omega))
        hg.1.1 fun j => ⟨(hg.1.2.1 j).1, by rw [(hg.1.2.1 j).2, hc]⟩
      exact ⟨(dn, τn), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(0, fun _ => 0), fun g => absurd g hg⟩
  choose p hp using ex
  obtain ⟨d, τ, h1, h2, h3, h4⟩ := NormFunctor.GhostMapNullHomotopy.core (Dn := fun n => (p n).1) (Tn := fun n => (p n).2)
    (Cn := 𝒯.C) (G := G) (D := D) ul sep fS hI hdg (𝒯.good.and (hκ 1)) (fun n g => g.1.1)
    (fun n g => (hp n g).1) fun n g => (hp n g).2
  exact ⟨N, dg, d, τ, h1, hdg, h2, fun f j r => h3 _ r le_sup_right f j, h4⟩
end
section

open DerivedPatching DerivedPatching.MinimalModelAnnihilator IsLocalRing

namespace NormFunctor.MinimalModelFiniteLocal
theorem exists_grading_card_fiber_eq (D : ℕ) (e : ℕ → ℕ) (he : ∀ j, D < j → e j = 0) : ∃ (n : ℕ) (dg : Fin n → ℕ),
    (∀ i, dg i ≤ D) ∧ ∀ j, (Finset.univ.filter fun i => dg i = j).card = e j := by
  let E := Fintype.equivFin (Σ a : Fin (D + 1), Fin (e a))
  refine ⟨_, fun i => ((E.symm i).1 : ℕ), fun i => Nat.lt_succ_iff.1 (E.symm i).1.2, fun j => ?_⟩
  rw [Finset.card_filter, Equiv.sum_comp E.symm (fun x => if ((x.1 : Fin (D + 1)) : ℕ) = j then 1 else 0),
    Fintype.sum_sigma]
  have h : ∀ b : Fin (D + 1), (∑ _x : Fin (e b), if (b : ℕ) = j then 1 else 0) = if (b : ℕ) = j then e b else 0 :=
    fun b => by split_ifs <;> simp
  refine Eq.trans (Finset.sum_congr rfl fun b _ => h b)
    (?_ : ∑ b : Fin (D + 1), (if (b : ℕ) = j then e b else 0) = e j)
  by_cases hj : j ≤ D
  · rw [Finset.sum_eq_single (⟨j, Nat.lt_succ_iff.2 hj⟩ : Fin (D + 1))]
    · simp
    · intro b _ hb
      rw [if_neg fun e' => hb (Fin.ext e')]
    · simp
  · rw [he j (not_le.1 hj)]
    exact Finset.sum_eq_zero fun b _ => if_neg fun (e' : (b : ℕ) = j) => hj (e' ▸ Nat.lt_succ_iff.1 b.2)

theorem pow_card {A T : Type} [CommRing A] [CommRing T] (C : Cx T) (s : A →+* T) (𝔪 : Ideal A) [𝔪.IsMaximal]
    [Finite A] (j : ℕ) (hf : Finite (C.H (𝔪.map s) j)) :
    ∃ e, Nat.card (C.H (𝔪.map s) j) = Nat.card (A ⧸ 𝔪) ^ e := by
  let := Ideal.Quotient.field 𝔪
  obtain ⟨e⟩ := GaussianEliminationComplex.card_Q C s 𝔪 j
  have : Finite (LinearMap.ker ((GaussianEliminationComplex.barC (GaussianEliminationComplex.toA C s) 𝔪).d j) ⧸
      ((GaussianEliminationComplex.barC (GaussianEliminationComplex.toA C s) 𝔪).B j).submoduleOf (LinearMap.ker ((GaussianEliminationComplex.barC (GaussianEliminationComplex.toA C s) 𝔪).d j))) :=
    Finite.of_equiv _ e
  let := Fintype.ofFinite (LinearMap.ker ((GaussianEliminationComplex.barC (GaussianEliminationComplex.toA C s) 𝔪).d j) ⧸
      ((GaussianEliminationComplex.barC (GaussianEliminationComplex.toA C s) 𝔪).B j).submoduleOf (LinearMap.ker ((GaussianEliminationComplex.barC (GaussianEliminationComplex.toA C s) 𝔪).d j)))
  have : Finite (A ⧸ 𝔪) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let := Fintype.ofFinite (A ⧸ 𝔪)
  have h1 := Module.card_eq_pow_finrank (K := A ⧸ 𝔪) (V := LinearMap.ker ((GaussianEliminationComplex.barC (GaussianEliminationComplex.toA C s) 𝔪).d j) ⧸
      ((GaussianEliminationComplex.barC (GaussianEliminationComplex.toA C s) 𝔪).B j).submoduleOf (LinearMap.ker ((GaussianEliminationComplex.barC (GaussianEliminationComplex.toA C s) 𝔪).d j)))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact ⟨_, h1⟩

theorem max_nil (A : Type) [CommRing A] [IsLocalRing A] [Finite A] : ∃ r, maximalIdeal A ^ r = ⊥ := by
  have h := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at h
  exact h
end NormFunctor.MinimalModelFiniteLocal

open NormFunctor.KilledComplexFreeness NormFunctor.MinimalModelFiniteLocal in
theorem NormFunctor.C.minimal_model_over_finite_local_quotient : NormFunctor.C.MinimalModelOverFiniteQuotient := by
  intro A T _ _ s 𝔞 𝔪A C n dg hmax hfin ⟨r, hr⟩ hle hF hH
  have ht : Tor C (𝔞.map s) := tor_of hF
  let π := Ideal.Quotient.mk (𝔞.map s)
  let s' : A ⧸ 𝔞 →+* T ⧸ 𝔞.map s := Ideal.Quotient.lift 𝔞 (π.comp s) fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem s ha)
  have hs : ∀ a, s' (Ideal.Quotient.mk 𝔞 a) = π (s a) := fun a => rfl
  have hmp : ∀ 𝔟 : Ideal A, (𝔟.map (Ideal.Quotient.mk 𝔞)).map s' = (𝔟.map s).map π := fun 𝔟 => by
    rw [Ideal.map_map, Ideal.map_map]
    rfl
  let m' := 𝔪A.map (Ideal.Quotient.mk 𝔞)
  have hmax' : m'.IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hmax).resolve_left
      fun e => hmax.ne_top ?_
    have : (Ideal.Quotient.mk 𝔞 1) ∈ m' := by simp [m', e]
    exact (Ideal.eq_top_iff_one _).2 ((Ideal.mem_quotient_iff_mem hle).1 this)
  have hr' : m' ^ r = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hr
  have hcard : Nat.card ((A ⧸ 𝔞) ⧸ m') = Nat.card (A ⧸ 𝔪A) :=
    Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE hle).toEquiv
  obtain ⟨d, τ, hA, -, -, hAnn⟩ := DerivedPatching.C.minimal_model_exists (A ⧸ 𝔞) (T ⧸ 𝔞.map s) s' ⊥ m' (fun _ => qc ht) n dg hmax' hfin
    bot_le ⟨r, hr'⟩ (fun _ => fr_of hF ht hs) (eqv_self _ (Ideal.map_bot)) (fun j => by
      obtain ⟨e⟩ := h_equiv ht (𝔪A.map s) j
      have := (hH j).1
      rw [hmp]
      exact ⟨Finite.of_equiv _ e, by rw [← Nat.card_congr e, (hH j).2, hcard]⟩)
  refine ⟨d true, fun f => τ true (π f), act_pull hs (hA true), fun 𝔟 h𝔟 j => ?_⟩
  ext f
  have h1 := mk_mem_annihilator_quotient_iff ht (𝔟.map s) j f
  rw [← hmp, ← hAnn true (𝔟.map (Ideal.Quotient.mk 𝔞))] at h1
  rw [← h1]
  let E := DoubleQuot.quotQuotEquivQuotOfLE h𝔟
  have hE' : ∀ x : A ⧸ 𝔞, Ideal.Quotient.factor h𝔟 x = E (Ideal.Quotient.mk _ x) := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  show KillsCohomology₃ dg _ _ j ↔ KillsCohomology₃ dg _ _ j
  rw [← killsCohomology_map_ringEquiv_iff E]
  have e : ∀ Y : SquareMatrix₉ n (A ⧸ 𝔞), Y.map (Ideal.Quotient.factor h𝔟) =
      (Y.map (Ideal.Quotient.mk (𝔟.map (Ideal.Quotient.mk 𝔞)))).map E := fun Y => by
    ext a b
    exact hE' _
  rw [e, e]

open NormFunctor.KilledComplexFreeness NormFunctor.MinimalModelFiniteLocal in
theorem NormFunctor.C.ghost_lemma_big_complexes : NormFunctor.C.GhostQ := by
  intro A T _ _ _ _ s C c D hF hC f hf 𝔟 j
  obtain ⟨r, hr⟩ := max_nil A
  have hq : 1 < Nat.card (A ⧸ maximalIdeal A) := by
    have : Finite (A ⧸ maximalIdeal A) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Nontrivial (A ⧸ maximalIdeal A) := Ideal.Quotient.nontrivial_iff.2 (maximalIdeal.isMaximal A).ne_top
    exact Finite.one_lt_card
  choose e he using fun j => pow_card C s (maximalIdeal A) j (hC.1 j).1
  obtain ⟨n, dg, hD, hcnt⟩ := exists_grading_card_fiber_eq D e fun j hj => by
    have h1 := (he j).symm.trans ((hC.1 j).2.trans (hC.2 j hj))
    exact Nat.pow_right_injective hq (by simpa using h1)
  obtain ⟨d, τ, hA, -, -, hAnn⟩ := DerivedPatching.C.minimal_model_exists A T s ⊥ (maximalIdeal A) (fun _ => C) n dg
    (maximalIdeal.isMaximal A) ‹_› bot_le ⟨r, hr⟩ (fun _ => hF) (eqv_self _ Ideal.map_bot)
    (fun j => ⟨(hC.1 j).1, by rw [he j, hcnt j]⟩)
  have hb : Function.Bijective (Ideal.Quotient.mk (⊥ : Ideal A)) :=
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 (Ideal.mk_ker), Ideal.Quotient.mk_surjective⟩
  have hk : ∀ j, KillsCohomology₃ dg (d true) (τ true f) j := fun j => by
    have h1 := hf j
    rw [← Ideal.map_bot (f := s), ← hAnn true ⊥ j] at h1
    exact GradedMatrixComplexes.kil_of_kil_map_of_bijective hb h1
  have hg := DerivedPatching.C.ghostM A n D dg (d true) (fun _ => τ true f) (hA true).dif hD
    fun _ => ⟨(hA true).chn _, hk⟩
  rw [List.ofFn_const, List.prod_replicate] at hg
  have hn : IsMatrixNullHomotopic dg (d true) (τ true (f ^ (D + 1))) := GradedMatrixComplexes.isMatrixNullHomotopic_of_sub hg (GradedMatrixComplexes.act_pow (hA true) f (D + 1))
  rw [← hAnn true 𝔟 j]
  exact GradedMatrixComplexes.killsCohomology_of_isMatrixNullHomotopic (GradedMatrixComplexes.isMatrixNullHomotopic_map _ hn) j
end
section

open scoped Matrix
open DerivedPatching CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace NormFunctor.QuotientActionDimensionBound
open DerivedPatching.GradedMatrixComplexes
section
variable {A P : Type} [CommRing A] [CommRing P] {n : ℕ} {dg : Fin n → ℕ} {d : SquareMatrix₉ n A} {σ : A →+* P}
  {τ : P → SquareMatrix₉ n A} (h : Act σ (RingHom.id A) dg d τ) {𝔄 : Ideal P}

theorem kil_of_nul_sub {B : Type} [CommRing B] {e X Y : SquareMatrix₉ n B} {j : ℕ} (hX : KillsCohomology₃ dg e X j)
    (hY : IsMatrixNullHomotopic dg e (Y - X)) : KillsCohomology₃ dg e Y j := fun v h1 h2 => by
  obtain ⟨u, hu⟩ := hX v h1 h2
  obtain ⟨w, hw⟩ := exists_coboundary_of_isMatrixNullHomotopic hY h2
  refine ⟨u + w, ?_⟩
  rw [Matrix.mulVec_add, ← hu, ← hw, Matrix.sub_mulVec]
  abel

include h in
theorem nul_sub_of_sub_mem (h𝔄 : (𝔄 : Set P) = nullHomotopicSet dg d τ) {f g : P} (e : f - g ∈ 𝔄) :
    IsMatrixNullHomotopic dg d (τ f - τ g) := by
  have m : IsMatrixNullHomotopic dg d (τ (f - g)) := by
    rw [← SetLike.mem_coe, h𝔄] at e
    exact e
  have := isMatrixNullHomotopic_add (h.add g (f - g)) m
  rw [add_sub_cancel] at this
  have e2 : τ f - (τ g + τ (f - g)) + τ (f - g) = τ f - τ g := by abel
  rwa [e2] at this

def lq (𝔄 : Ideal P) (q : P ⧸ 𝔄) : P := Function.surjInv Ideal.Quotient.mk_surjective q

theorem mk_lq (q : P ⧸ 𝔄) : Ideal.Quotient.mk 𝔄 (lq 𝔄 q) = q :=
  Function.surjInv_eq Ideal.Quotient.mk_surjective q

def tq (τ : P → SquareMatrix₉ n A) (𝔄 : Ideal P) (q : P ⧸ 𝔄) : SquareMatrix₉ n A := τ (lq 𝔄 q)

theorem lq_sub {f : P} {q : P ⧸ 𝔄} (e : Ideal.Quotient.mk 𝔄 f = q) : lq 𝔄 q - f ∈ 𝔄 := by
  rw [← Ideal.Quotient.eq, mk_lq, e]

include h in
theorem act_q (h𝔄 : (𝔄 : Set P) = nullHomotopicSet dg d τ) :
    Act ((Ideal.Quotient.mk 𝔄).comp σ) (RingHom.id A) dg d (tq τ 𝔄) where
  dif := h.dif
  chn _ := h.chn _
  add p q := by
    have := isMatrixNullHomotopic_add (nul_sub_of_sub_mem h h𝔄 (lq_sub (f := lq 𝔄 p + lq 𝔄 q) (q := p + q)
      (by rw [map_add, mk_lq, mk_lq]))) (h.add (lq 𝔄 p) (lq 𝔄 q))
    rw [sub_add_sub_cancel] at this
    exact this
  mul p q := by
    have := isMatrixNullHomotopic_add (nul_sub_of_sub_mem h h𝔄 (lq_sub (f := lq 𝔄 p * lq 𝔄 q) (q := p * q)
      (by rw [map_mul, mk_lq, mk_lq]))) (h.mul (lq 𝔄 p) (lq 𝔄 q))
    rw [sub_add_sub_cancel] at this
    exact this
  sc b := by
    have := isMatrixNullHomotopic_add (nul_sub_of_sub_mem h h𝔄 (lq_sub (f := σ b) (q := Ideal.Quotient.mk 𝔄 (σ b)) rfl)) (h.sc b)
    rw [sub_add_sub_cancel] at this
    exact this

include h in
theorem ann_q (h𝔄 : (𝔄 : Set P) = nullHomotopicSet dg d τ) {B : Type} [CommRing B] (s : A →+* B) (j : ℕ) (f : P) :
    Ideal.Quotient.mk 𝔄 f ∈ Ann s dg d (tq τ 𝔄) j ↔ f ∈ Ann s dg d τ j := by
  have N := isMatrixNullHomotopic_map s (nul_sub_of_sub_mem h h𝔄 (lq_sub (f := f) rfl))
  rw [Matrix.map_sub _ (map_sub s)] at N
  refine ⟨fun k => kil_of_nul_sub k ?_, fun k => kil_of_nul_sub k N⟩
  have := isMatrixNullHomotopic_neg N
  rwa [neg_sub] at this

theorem ann_of_mem (h𝔄 : (𝔄 : Set P) = nullHomotopicSet dg d τ) {B : Type} [CommRing B] (s : A →+* B) (j : ℕ) {f : P}
    (hf : f ∈ 𝔄) : f ∈ Ann s dg d τ j := by
  rw [← SetLike.mem_coe, h𝔄] at hf
  exact killsCohomology_of_isMatrixNullHomotopic (isMatrixNullHomotopic_map s hf) j
end

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem norm_int {h : ℕ} {Q : Type} [CommRing Q] (σ : PS E h →+* Q) (hf : σ.Finite) (y : Q →+* Ql l)
    (hy : ∀ a, y (σ a) = (cc E h a : OE E)) (u : Q) : ‖y u‖ ≤ 1 := by
  obtain ⟨p, pm, pe⟩ := hf.to_isIntegral u
  let φ : PS E h →+* Ol l := (Subring.inclusion (T := (Ol l).toSubring) inf_le_right).comp (cc E h)
  have c : (algebraMap (Ol l) (Ql l)).comp φ = y.comp σ := RingHom.ext fun a => (hy a).symm
  have i : IsIntegral (Ol l) (y u) := ⟨p.map φ, pm.map φ, by
    rw [Polynomial.eval₂_map, c, ← Polynomial.hom_eval₂, pe, map_zero]⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 i
  rw [← hz]
  exact (mem_padicClosureIntegers_iff_norm_le_one₂.1 z.2)

theorem dim_one {h : ℕ} {Q : Type} [CommRing Q] (σ : PS E h →+* Q) (hf : σ.Finite) (y : Q →+* Ql l)
    (hy : ∀ a, y (σ a) = (cc E h a : OE E)) : (1 : WithBot ℕ∞) ≤ ringKrullDim (Q ⧸ RingHom.ker y) := by
  have hI : RingHom.ker y ⊔ Ideal.span {(l : Q)} ≠ ⊤ := fun e => by
    obtain ⟨u, hu⟩ := DerivedPatching.RegularSequencesModulo.mem_adj.1 ((Ideal.eq_top_iff_one _).1 e)
    rw [RingHom.mem_ker, map_sub, map_one, map_mul, map_natCast, sub_eq_zero] at hu
    have := congrArg norm hu
    rw [norm_one, norm_mul] at this
    have := mul_le_mul_of_nonneg_left (norm_int σ hf y hy u) (norm_nonneg (l : Ql l))
    linarith [norm_l (l := l)]
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hI
  have le : RingHom.ker y ≤ M := le_sup_left.trans hIM
  have : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  have dl := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective le)
    (r := Ideal.Quotient.mk _ (l : Q)) (mem_nonZeroDivisors_of_ne_zero (by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, map_natCast]; exact l_ne))
    (by rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact hIM (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have : Nontrivial (Q ⧸ M) := Ideal.Quotient.nontrivial_iff.2 hM.ne_top
  refine le_trans ?_ dl
  rw [add_comm]
  simpa using add_le_add_right (ringKrullDim_nonneg_of_nontrivial (R := Q ⧸ M)) (1 : WithBot ℕ∞)
end
end NormFunctor.QuotientActionDimensionBound
end
end
section

open DerivedPatching CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation DerivedPatching.RegularSequencesModulo NormFunctor.QuotientActionDimensionBound

theorem NormFunctor.C.depthM (hN : NormFunctor.C.OperatorsModHomotopyFiniteArtinRees) : NormFunctor.C.Depth := by
  intro l _ E h N a d₀ P _ σ dg d τ y fd act hy hex hbd
  have := noethO fd
  have : IsNoetherianRing (PS E h) := inferInstance
  obtain ⟨𝔄, h𝔄, hfin, -⟩ := hN (PS E h) P σ N dg d τ act
  have act' := act_q act h𝔄
  have : IsNoetherianRing (P ⧸ 𝔄) := by
    let _ := ((Ideal.Quotient.mk 𝔄).comp σ).toAlgebra
    have : Module.Finite (PS E h) (P ⧸ 𝔄) := hfin
    exact IsNoetherianRing.of_finite (PS E h) (P ⧸ 𝔄)
  have yA : ∀ f ∈ 𝔄, y f = 0 := fun f hf => by
    obtain ⟨j, hj⟩ := hex
    exact RingHom.mem_ker.1 (hj (ann_of_mem h𝔄 (cc E h) j hf))
  let y' := Ideal.Quotient.lift 𝔄 y yA
  have hy' : ∀ f, y' (Ideal.Quotient.mk 𝔄 f) = y f := fun f => Ideal.Quotient.lift_mk _ _ _
  have hyσ : ∀ o, y' (((Ideal.Quotient.mk 𝔄).comp σ) o) = (cc E h o : OE E) := fun o =>
    (hy' (σ o)).trans (hy o)
  have yp : (RingHom.ker y').IsPrime := RingHom.ker_isPrime _
  have hq : (RingHom.ker y').comap ((Ideal.Quotient.mk 𝔄).comp σ) = RingHom.ker (cc E h) := by
    ext o
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, hyσ]
    exact ⟨fun e => Subtype.ext e, fun e => by rw [e]; rfl⟩
  have cs : Function.Surjective (cc E h) := fun o => ⟨MvPowerSeries.C o, by simp [cc]⟩
  have tr : ∀ j, Ann (cc E h) dg d (tq τ 𝔄) j ⊆ RingHom.ker y' → Ann (cc E h) dg d τ j ⊆ RingHom.ker y :=
    fun j hj f hf => by
      have := hj ((ann_q act h𝔄 (cc E h) j f).2 hf)
      rw [SetLike.mem_coe, RingHom.mem_ker, hy'] at this
      exact this
  have tr' : ∀ j, Ann (cc E h) dg d τ j ⊆ RingHom.ker y → Ann (cc E h) dg d (tq τ 𝔄) j ⊆ RingHom.ker y' :=
    fun j hj q hq => by
      rw [← mk_lq q] at hq ⊢
      have := hj ((ann_q act h𝔄 (cc E h) j _).1 hq)
      rw [SetLike.mem_coe, RingHom.mem_ker] at this ⊢
      rw [hy']
      exact this
  have hA : ∀ j, AnJ act' ((RingHom.ker y').comap ((Ideal.Quotient.mk 𝔄).comp σ)) j ≤ RingHom.ker y' →
      a ≤ j ∧ j ≤ a + d₀ := fun j hj => hbd j (tr j (by rw [← annihilator_ker_eq act' (cc E h) cs j, ← hq]; exact hj))
  have hX : ∀ i, MvPowerSeries.X i ∈ (RingHom.ker y').comap ((Ideal.Quotient.mk 𝔄).comp σ) := fun i => by
    rw [hq, RingHom.mem_ker]
    simp [cc]
  have Q : HasRegularSequenceModulo ((RingHom.ker y').comap ((Ideal.Quotient.mk 𝔄).comp σ)) h ⊥ ∧
      ∃ i, AnJ act' ⊥ i ≤ RingHom.ker y' := by
    have := variables_regular_descending_induction (O := OE E) (ι := Fin h) (Q := fun k J =>
      HasRegularSequenceModulo ((RingHom.ker y').comap ((Ideal.Quotient.mk 𝔄).comp σ)) k J ∧ ∃ i, AnJ act' J i ≤ RingHom.ker y')
      ⟨trivial, by
        obtain ⟨j, hj⟩ := hex
        refine ⟨j, ?_⟩
        have := tr' j hj
        rw [← annihilator_ker_eq act' (cc E h) cs j] at this
        exact this⟩
      fun k J a r ⟨d1, i, hi⟩ => ⟨⟨MvPowerSeries.X a, hX a, r, d1⟩, exists_cohomologyAnnihilator_le_of_sup act' r yp hi⟩
    simpa using this
  obtain ⟨b, hb⟩ := Q.2
  have bb := (hA b (cohomologyAnnihilator_comap_le act' yp ⊥ hb)).2
  have h1 : ((1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim ((P ⧸ 𝔄) ⧸ RingHom.ker y') := by
    exact_mod_cast dim_one ((Ideal.Quotient.mk 𝔄).comp σ) hfin y' hyσ
  obtain ⟨x, x1, x2, -, x4⟩ := main act' yp (fun q => ringKrullDim ((P ⧸ 𝔄) ⧸ q)) a
    (fun p q hp lt => by
      obtain ⟨r, r1, r2⟩ := SetLike.exists_of_lt lt
      exact ringKrullDim_succ_le_of_surjective _ (Ideal.Quotient.factor_surjective lt.le)
        (r := Ideal.Quotient.mk p r)
        (mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]))
        (by simpa [Ideal.Quotient.eq_zero_iff_mem] using r1))
    h1 (fun j hj => (hA j hj).1) h ⊥ b Q.1 hb
  have : x.IsPrime := x1
  let f := (Ideal.Quotient.mk x).comp (Ideal.Quotient.mk 𝔄)
  have fs : Function.Surjective f := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  refine ⟨RingHom.ker f, RingHom.ker_isPrime f, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · have := x2 (Ideal.Quotient.eq_zero_iff_mem.1 hp)
    rw [RingHom.mem_ker, hy'] at this
    exact this
  · rw [← h𝔄] at hp
    show Ideal.Quotient.mk x (Ideal.Quotient.mk 𝔄 p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
  · rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective fs)]
    exact le_trans (by exact_mod_cast (by omega : h - d₀ + 1 ≤ h + a - b + 1)) x4
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter
open DerivedPatching (SquareMatrix₉ RaisesDegreeBy Dif IsMatrixChainMap IsMatrixNullHomotopic KillsCohomology₃ Act Ann Cx cc)

namespace NormFunctor.NakayamaNullHomotopy

variable {A B P : Type} [CommRing A] [CommRing B] [CommRing P] {n : ℕ} {dg : Fin n → ℕ} {d : SquareMatrix₉ n A}
  {σ : B →+* P} {s : B →+* A} {τ : P → SquareMatrix₉ n A}

theorem kil_mul_left (h : Act σ s dg d τ) {f : P} (g : P) {j : ℕ} (hf : KillsCohomology₃ dg d (τ f) j) :
    KillsCohomology₃ dg d (τ (g * f)) j := by
  have e := DerivedPatching.GradedMatrixComplexes.ann_H h j
  have h1 : f ∈ Module.annihilator P (DerivedPatching.GradedMatrixComplexes.H h j) := by
    have : f ∈ {f | KillsCohomology₃ dg d (τ f) j} := hf
    rw [← e] at this
    exact this
  have h2 : g * f ∈ Module.annihilator P (DerivedPatching.GradedMatrixComplexes.H h j) := Ideal.mul_mem_left _ g h1
  have : g * f ∈ {f | KillsCohomology₃ dg d (τ f) j} := by
    rw [← e]
    exact h2
  exact this

theorem nul_pow_succ_of_forall_kil (h : Act σ s dg d τ) {m : ℕ} (hm : ∀ i, dg i ≤ m) {f : P} (hf : ∀ j, KillsCohomology₃ dg d (τ f) j) :
    IsMatrixNullHomotopic dg d (τ (f ^ (m + 1))) := by
  have h1 := DerivedPatching.C.ghostM A n m dg d (fun _ => τ f) h.dif hm fun _ => ⟨h.chn f, hf⟩
  have h2 : (List.ofFn fun _ : Fin (m + 1) => τ f).prod = τ f ^ (m + 1) := by simp [pow_succ']
  rw [h2] at h1
  exact DerivedPatching.GradedMatrixComplexes.isMatrixNullHomotopic_of_sub h1 (DerivedPatching.GradedMatrixComplexes.act_pow h f (m + 1))

theorem ex_supp (h : Act σ s dg d τ) {𝔭 : Ideal P} [𝔭.IsPrime] (hn : {f | IsMatrixNullHomotopic dg d (τ f)} ⊆ 𝔭) :
    ∃ j, ∀ f, KillsCohomology₃ dg d (τ f) j → f ∈ 𝔭 := by
  classical
  by_contra hc
  simp only [not_exists, not_forall] at hc
  choose g hg hp using hc
  let m := Finset.univ.sup dg
  have hm : ∀ i, dg i ≤ m := fun i => Finset.le_sup (Finset.mem_univ i)
  let F : P := ∏ j ∈ Finset.range (m + 1), g j
  have hF : ∀ j, KillsCohomology₃ dg d (τ F) j := fun j => by
    by_cases hj : j ∈ Finset.range (m + 1)
    · have e : F = (∏ i ∈ (Finset.range (m + 1)).erase j, g i) * g j :=
        (Finset.prod_erase_mul _ _ hj).symm
      rw [e]
      exact kil_mul_left h _ (hg j)
    · intro v hv _
      have : v = 0 := funext fun i => hv i fun e => hj (Finset.mem_range.2 (by have := hm i; omega))
      exact ⟨0, by simp [this]⟩
  have h1 : F ∈ 𝔭 := Ideal.IsPrime.mem_of_pow_mem ‹_› _ (hn (nul_pow_succ_of_forall_kil h hm hF))
  obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (p := 𝔭)).1 h1
  exact hp j hj

theorem nakayamaForOperators_holds : NormFunctor.C.NakayamaForOperators := by
  intro l _ E h N P _ σ dg d τ y fd hA hy hn
  have := LocalLiftingRing.noethO fd
  have hp : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  obtain ⟨j, hj⟩ := NormFunctor.NakayamaNullHomotopy.ex_supp hA (𝔭 := RingHom.ker y) hn
  refine ⟨j, fun f hf => ?_⟩
  refine DerivedPatching.GradedMatrixComplexes.killsCohomology_mem_prime_nakayama_induction (R := LocalLiftingRing.OE E) (𝔭 := RingHom.ker y) h (RingHom.id _) d τ Function.surjective_id
    (fun c => ⟨MvPowerSeries.X c, rfl, ?_⟩) hA hj f hf
  rw [RingHom.mem_ker, hy]
  simp [cc]

end NormFunctor.NakayamaNullHomotopy
end
section

theorem NormFunctor.C.nakayama_ring_of_operators (hN : NormFunctor.C.OperatorsModHomotopyFiniteArtinRees) : NormFunctor.C.NakayamaForOperators := NormFunctor.NakayamaNullHomotopy.nakayamaForOperators_holds

theorem NormFunctor.C.complete_noetherian_local_of_finite_domain : NormFunctor.C.FiniteDomainCompleteLocal := NormFunctor.CompleteLocalFiniteDomain.complete_noetherian_local_of_finite_domain_aux
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter MvPolynomial
open DerivedPatching (Cx cc)
open TameTaylorWilesSystems (firstS)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.MaM
def toZero (A B : Type) [CommRing A] [CommRing B] (h : ∀ x y : B, x = y) : A →+* B where
  toFun _ := 0
  map_one' := h _ _
  map_mul' _ _ := h _ _
  map_zero' := rfl
  map_add' _ _ := h _ _

theorem autAll : NormFunctor.C.AbstractAutomorphicPatching :=
  NormFunctor.C.automorphy_of_patching_nakayama (NormFunctor.C.patched_limit_complex NormFunctor.C.minimal_model_over_finite_local_quotient) NormFunctor.C.operatorsModHomotopyFiniteArtinRees_holds NormFunctor.C.integralTorsionOccurrence_holds (NormFunctor.C.depthM NormFunctor.C.operatorsModHomotopyFiniteArtinRees_holds) (NormFunctor.C.nakayama_ring_of_operators NormFunctor.C.operatorsModHomotopyFiniteArtinRees_holds)
end NormFunctor.MaM

theorem NormFunctor.C.midA_holds : NormFunctor.C.MidA := by
  intro l _ E m q D G N₁ _ I H₀ K₀ K₁ U κ _ _ g J hE hU hfin hone hkill
  have h2 := NormFunctor.MaM.autAll
  have h3 := NormFunctor.C.pts2_holds
  choose b₀ hb₀ using hone
  obtain ⟨B, hB, hBge⟩ : ∃ B : ℕ → ℕ, (∀ k, k ≤ B k) ∧ ∀ k (h : 0 < k), b₀ k h ≤ B k :=
    ⟨fun k => if h : 0 < k then max k (b₀ k h) else k,
      fun k => by dsimp only; split_ifs with h; exacts [le_max_left _ _, le_rfl],
      fun k h => by dsimp only; rw [dif_pos h]; exact le_max_right _ _⟩
  choose n₀ hn₀ using hb₀
  obtain ⟨N, hBN, hNge⟩ : ∃ N : ℕ → ℕ, (∀ k, B k ≤ N k) ∧ ∀ k (h : 0 < k), n₀ k h (B k) (hBge k h) ≤ N k :=
    ⟨fun k => if h : 0 < k then max (B k) (n₀ k h (B k) (hBge k h)) else B k,
      fun k => by dsimp only; split_ifs with h; exacts [le_max_left _ _, le_rfl],
      fun k h => by dsimp only; rw [dif_pos h]; exact le_max_right _ _⟩
  have key : ∀ n, ∃ (R : Type) (_ : CommRing R) (_ : MulSemiringAction (WQ q m) R)
      (α : PPa E q m (I n) →+* FixedPoints.subring R (WQ q m)) (ψ : TTa E q m (I n) →+* R) (t : Fin q × Fin m → Rˣ)
      (𝔷 : Ideal R) (γ : Fin G → R) (Dc : Cx (FixedPoints.subring R (WQ q m))),
      Submodule.span (FixedPoints.subring R (WQ q m)) (Set.range γ) = ⊤ ∧
      (∀ o, ψ (C o) = α (C (MvPowerSeries.C o))) ∧ (∀ i, ψ (X (Sum.inl i)) = α (X (Sum.inl i))) ∧
      (∀ s, ψ (X (Sum.inr (Sum.inl s))) - (1 + (α (C (etaVariable E s.1)) : R) * ((t s)⁻¹ : Rˣ)) ∈ 𝔷) ∧
      (∀ s : Fin q × Fin m, ψ (X (Sum.inr (Sum.inr s))) = ∏ i ∈ firstS m (s.2.val + 1), (t (s.1, i) : R)) ∧
      (∀ s : Fin q × Fin m, (α (X (Sum.inr s)) : R) = elementarySymmetricValue (fun i => (t (s.1, i) : R)) (s.2.val + 1)) ∧
      (0 < PatchedHeckeIdealProducts.greatestIndexLe N n → TermsFreeOverQuotient Dc (α.comp C) (maximalIdeal (PS E (q * 1)) ^ PatchedHeckeIdealProducts.greatestIndexLe N n) ∧
        (∀ j, Nonempty (Dc.H ((maximalIdeal (PS E (q * 1))).map (α.comp C)) j ≃ H₀ j)) ∧
        (∀ r ≤ PatchedHeckeIdealProducts.greatestIndexLe N n, ∀ j f, α f ∈ Dc.QuotientCohomologyAnnihilator ((augmentationSupMaximalPow E (q * 1) r).map (α.comp C)) j ↔ K₀ n r j f) ∧
        ∀ 𝔞 : Ideal (TTa E q m (I n)), (∀ f ∈ 𝔞, K₁ n (PatchedHeckeIdealProducts.bLev B N n) f) →
          ∀ x : FixedPoints.subring R (WQ q m), (x : R) ∈ 𝔞.map ψ ⊔ 𝔷 → ∀ j,
            (Fintype.card (WQ q m) : FixedPoints.subring R (WQ q m)) * x ^ (D + 1) ∈ Dc.QuotientCohomologyAnnihilator ⊥ j) := by
    intro n
    by_cases hk : 0 < PatchedHeckeIdealProducts.greatestIndexLe N n
    · have hb : PatchedHeckeIdealProducts.bLev B N n = B (PatchedHeckeIdealProducts.greatestIndexLe N n) := if_pos hk
      have hn : n₀ (PatchedHeckeIdealProducts.greatestIndexLe N n) hk (B (PatchedHeckeIdealProducts.greatestIndexLe N n)) (hBge _ hk) ≤ n :=
        (hNge _ hk).trans (PatchedHeckeIdealProducts.kapNSpec N n hk)
      obtain ⟨R, iR, aR, α, ψ, t, 𝔷, γ, Dc, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
        hn₀ (PatchedHeckeIdealProducts.greatestIndexLe N n) hk (B (PatchedHeckeIdealProducts.greatestIndexLe N n)) (hBge _ hk) n hn
      rw [hb]
      exact ⟨R, iR, aR, α, ψ, t, 𝔷, γ, Dc, c1, c2, c3, c4, c5, c6, fun _ => ⟨c7, c8, c9, c10⟩⟩
    · let act : MulSemiringAction (WQ q m) PUnit :=
        { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl, smul_zero := fun _ => rfl,
          smul_add := fun _ _ _ => rfl, smul_one := fun _ => rfl, smul_mul := fun _ _ _ => rfl }
      have hs : ∀ x y : FixedPoints.subring PUnit (WQ q m), x = y := fun x y => Subtype.ext (Subsingleton.elim _ _)
      refine ⟨PUnit, inferInstance, act, MaM.toZero _ _ hs, MaM.toZero _ _ fun x y => Subsingleton.elim x y,
        fun _ => 1, ⊤, fun _ => 0, { X := fun _ => PUnit, d := fun _ => 0, sq := fun _ _ => rfl },
        eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _,
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, fun _ => Submodule.mem_top,
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, fun h => absurd h hk⟩
  choose R iR aR α ψ t 𝔷 γ Dc e6 e1 e2 e3 e4 e5 hgood using key
  obtain ⟨𝔄, hfi, hin, hrad, c1, c2, c3, c4⟩ := ProductTowerCondition.exists_ideal_complexTower_mem_radical (K₀ := K₀) α Dc (PatchedHeckeIdealProducts.greatestIndexLe N) h2 hE hU (PatchedHeckeIdealProducts.kapNTend N)
    hfin (fun n h => (hgood n h).1) (fun n h => (hgood n h).2.1) (fun n h => (hgood n h).2.2.1)
  refine ⟨PatchedHeckeIdealProducts.bLev B N, (𝔄.comap (ProductTowerCondition.aProd α)).radical, PatchedHeckeIdealProducts.bLevTend B N hB, PatchedHeckeIdealProducts.bLevLe B N hBN, c1, c2, c3, c4,
    fun z hz0 hzk hzg => ?_⟩
  have hs : (ProductTowerCondition.aProd α).comp (constantPolyPiHom E q m I) = RingHom.pi fun n => (α n).comp C := RingHom.ext fun _ => rfl
  obtain ⟨i, E', zz, hEE, fd', hzz, hx⟩ := h3 l E (q * 1) U (WQ q m) R (fun n => (α n).comp C) 𝔄 κ
    (fun i n => (J i n (PatchedHeckeIdealProducts.bLev B N n)).map (ψ n) ⊔ 𝔷 n) G γ ((n : ℕ) → PPa E q m (I n)) (constantPolyPiHom E q m I)
    (ProductTowerCondition.aProd α) (fun n => upA E q m (I n) (g n (PatchedHeckeIdealProducts.bLev B N n))) z hE hs hfi hin e6
    (fun bs hbs => ProductTowerCondition.bCond α Dc (PatchedHeckeIdealProducts.greatestIndexLe N) ψ K₁ (PatchedHeckeIdealProducts.bLev B N) hU (PatchedHeckeIdealProducts.kapNTend N) (PatchedHeckeIdealProducts.bLevLe B N hBN) g J
      hkill 𝔷 e1 e2 (fun n h => (hgood n h).2.2.2) 𝔄 hrad bs hbs) hz0 (Ideal.le_radical.trans hzk) hzg
  exact ⟨i, PatchedTorsionPoint.torPt α ψ hE (PatchedHeckeIdealProducts.bLev B N) J t 𝔷 e1 e2 e3 e4 e5 z hz0 i E' zz hEE fd' hzz hx⟩
end
end
section

open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing IsDedekindDomain MvPolynomial
open TameTaylorWilesSystems (Fv Gv firstS)
open DerivedPatching (Cx cc)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.PatchingLevelMaps

def sphericalVariablesRingHom {l : ℕ} [Fact l.Prime] (E : Cf l) (q m : ℕ) (I : Type) {A : Type} [CommRing A] (σ : PS E (q * 1) →+* A) :
    PPa E q m I →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A) :=
  eval₂Hom ((C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp
    ((C : A →+* MvPolynomial I A).comp σ)) (Sum.elim (fun i => C (X i)) X)

def diamondHeckeVariablesRingHom {l : ℕ} [Fact l.Prime] (E : Cf l) (q m : ℕ) (I : Type) {A R : Type} [CommRing A] [CommRing R]
    (σ : PS E (q * 1) →+* A) (α : MvPolynomial (Fin q × Fin m) (MvPolynomial I A) →+* R) (δ t : Fin q × Fin m → Rˣ) :
    TTa E q m I →+* R :=
  eval₂Hom (α.comp ((C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp
    ((C : A →+* MvPolynomial I A).comp (σ.comp MvPowerSeries.C))))
    (Sum.elim (fun i => α (C (X i))) (Sum.elim (fun s => (δ s : R)) fun s => ∏ i ∈ firstS m (s.2.val + 1), (t (s.1, i) : R)))

set_option maxHeartbeats 1000000 in
theorem levA (h1 : NormFunctor.C.LevelDiamondHeckeModule) (l : ℕ) [Fact l.Prime] (E : Cf l) (m q D : ℕ) [IsLocalRing (PS E (q * 1))]
    (fd : FiniteDimensional ℚ_[l] E) (hm : 0 < m) (ϖ : OE E)
    (hϖ : ‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o)
    (e : ℕ) (he : 0 < e) (hle : Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e}) :
    ∃ G : ℕ, ∀ k > 0, ∃ b₀, ∀ b ≥ b₀, ∃ n₀, ∀ n ≥ n₀,
    ∀ (A : Type) [CommRing A] (σA : PS E (q * 1) →+* A), Function.Surjective σA →
      RingHom.ker σA = uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k →
    ∀ (F : Type) [Field F] [NumberField F] (w : Fin q → HeightOneSpectrum (𝓞 F)) (ϖw uw : ∀ i, (Fv (w i))ˣ)
      (I N : Type) [AddCommGroup N] [Module (MvPolynomial I A) N]
      (ρ : Representation (MvPolynomial I A) (GQ w m) N) (Γ : Type) [Group Γ]
      (ρΓ : Representation (MvPolynomial I A) Γ N) (H₀ : ℕ → Type)
      (K₀ : ℕ → ℕ → PPa E q m I → Prop) (K₁ : TTa E q m I → Prop),
      (∀ i, TaylorWilesLocalData₂ (l ^ n) (ϖw i) (uw i)) → Coind ρ (C : A →+* MvPolynomial I A) (MaximalCompactAtQ w m) →
      (∀ γ g x, ρΓ γ (ρ g x) = ρ g (ρΓ γ x)) →
      (∀ (M₀ : Type) [AddCommGroup M₀] [Module (MvPolynomial (Fin q × Fin m) (MvPolynomial I A)) M₀]
        (ρ₀ : Representation (MvPolynomial (Fin q × Fin m) (MvPolynomial I A)) Γ M₀)
        (e₀ : M₀ ≃+ fixedVectors₂ ρ (MaximalCompactAtQ w m)),
        (∀ (c : MvPolynomial I A) y,
          e₀ ((C c : MvPolynomial (Fin q × Fin m) (MvPolynomial I A)) • y) = c • e₀ y) →
        (∀ z y, (e₀ ((X z : MvPolynomial (Fin q × Fin m) (MvPolynomial I A)) • y) : N) =
          hkG ρ (MaximalCompactAtQ w m) (MaximalCompactAtQ w m) (piQ ϖw z.1 (firstS m (z.2.val + 1))) (e₀ y : N)) →
        (∀ g y, (e₀ (ρ₀ g y) : N) = ρΓ g (e₀ y : N)) →
        (∀ j, Nonempty ((inhomogeneousCochainComplex ρ₀).H (((augmentationSupMaximalPow E (q * 1) 1).map (σA)).map
          ((C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp C)) j ≃ H₀ j)) ∧
        ∀ r ≤ k, ∀ j f, sphericalVariablesRingHom E q m I (σA) f ∈
          (inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator (((augmentationSupMaximalPow E (q * 1) r).map (σA)).map
            ((C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp C)) j ↔
          K₀ r j f) →
      (∀ (R : Type) [CommRing R] (M₁ : Type) [AddCommGroup M₁] [Module R M₁] (ρ₁ : Representation R Γ M₁)
        (e₁ : M₁ ≃+ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m (l ^ n))) (α : MvPolynomial (Fin q × Fin m) (MvPolynomial I A) →+* R)
        (δ t : Fin q × Fin m → Rˣ),
        (∀ c x, e₁ (α (C c) • x) = c • e₁ x) → (∀ z x, (e₁ ((δ z : R) • x) : N) = ρ (diamondElementPi uw z) (e₁ x : N)) →
        (∀ (z : Fin q × Fin m) x, (e₁ ((∏ i ∈ firstS m (z.2.val + 1), (t (z.1, i) : R)) • x) : N) =
          hkG ρ (IwahoriPowerSubgroupPi w m (l ^ n)) (IwahoriPowerSubgroupPi w m (l ^ n)) (piQ ϖw z.1 (firstS m (z.2.val + 1))) (e₁ x : N)) →
        (∀ g x, (e₁ (ρ₁ g x) : N) = ρΓ g (e₁ x : N)) →
        (∃ c, Card (inhomogeneousCochainComplex ρ₁) (diamondAugmentationIdeal δ ⊔ ((augmentationSupMaximalPow E (q * 1) 1).map (σA)).map
          (α.comp ((C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp C))) c D) ∧
        ∀ f, K₁ f → ∀ j, diamondHeckeVariablesRingHom E q m I (σA) α δ t f ∈ (inhomogeneousCochainComplex ρ₁).QuotientCohomologyAnnihilator ⊥ j) →
      LevOut E m q D G k I H₀ K₀ K₁ := by
  obtain ⟨v, hv⟩ := NormFunctor.C.filtExM l E ϖ fd hϖ
  obtain ⟨G, hG⟩ := h1 q m
  refine ⟨G, fun k hk => ?_⟩
  obtain ⟨r, hr⟩ := hv (q * 1) k
  refine ⟨k + r * v + 1, fun b hb => ?_⟩
  obtain ⟨n₁, hn₁⟩ := NormFunctor.C.unip_holds l b k (Fact.out)
  refine ⟨max b n₁, fun n hn A _ σA hσs hσk F _ _ w ϖw uw I N _ _ ρ Γ _ ρΓ H₀ K₀ K₁ htw hcoind hcomm hA hB => ?_⟩
  have hb0 : 0 < b := by omega
  have heb : 0 < e * b := Nat.mul_pos he hb0
  have hbeb : b ≤ e * b := Nat.le_mul_of_pos_left b he
  obtain ⟨hfinA, hlocA, ⟨filt⟩, N', ν₀, hν₀⟩ := hr (e * b) heb hk
  have := hlocA
  have : Finite A := Finite.of_equiv _ (CohomologyAnnihilatorReduction.powerSeriesQuotEquiv _ σA hσs hσk).toEquiv
  have : Nontrivial A := (CohomologyAnnihilatorReduction.powerSeriesQuotEquiv _ σA hσs hσk).toEquiv.symm.nontrivial
  have : IsLocalRing A := IsLocalRing.of_surjective' (CohomologyAnnihilatorReduction.powerSeriesQuotEquiv _ σA hσs hσk).toRingHom (CohomologyAnnihilatorReduction.powerSeriesQuotEquiv _ σA hσs hσk).surjective
  have hϖmax : ϖ ∈ maximalIdeal (OE E) := mem_lam.2 hϖ.1
  have hle1 : uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k ≤ augmentationSupMaximalPow E (q * 1) 1 := UniformizerQuotient.levelIdeal_le_augmentationIdeal hϖmax (by omega) hk
  have hmaxA : maximalIdeal A = (augmentationSupMaximalPow E (q * 1) 1).map σA := CohomologyAnnihilatorReduction.maxX σA hσs hσk hle1
  have hlb : (l : A) ^ b = 0 := by
    rw [← map_natCast (CohomologyAnnihilatorReduction.powerSeriesQuotEquiv _ σA hσs hσk) l, ← map_pow, CohomologyAnnihilatorReduction.prime_pow_eq_zero_in_levelQuotient hle b k, map_zero]
  have hln : (l : A) ^ n = 0 := pow_eq_zero_of_le (by omega) hlb
  have hlmax : (l : A) ∈ maximalIdeal A := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.pow b
    rw [hlb] at this
    exact not_isUnit_zero this
  obtain ⟨R, iR, iW, α, δ, t, L, e₁, e₀, γ, hspan, htperm, hαX, he₁C, he₁δ, he₁t, he₁ρ, he₀C, he₀X, he₀ρ⟩ :=
    hG F w l n ϖw uw (MvPolynomial I A) N ρ Γ ρΓ A C (Fact.out) htw hm hln hcoind hcomm
  letI := weylProductAction q m
  obtain ⟨L', hC₁, hC₀⟩ := NormFunctor.C.levelCochainReduction_holds A R (MvPolynomial (Fin q × Fin m) (MvPolynomial I A)) (Fin q × Fin m) (WQ q m) Γ
    ((C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp C) α l n δ L (Fact.out) hlmax
  set fA : A →+* R := α.comp ((C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp C) with hfA
  set 𝔫 : Ideal A := (Ideal.span (Set.range (MvPowerSeries.X : Fin (q * 1) → PS E (q * 1)))).map σA with h𝔫
  set P : Fin q × Fin m → R := fun z => fA (σA (etaVariable E z.1)) * ((t z)⁻¹ : Rˣ) with hP
  have hP𝔫 : ∀ z, P z ∈ 𝔫.map fA := fun z =>
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem fA (Ideal.mem_map_of_mem σA (Ideal.subset_span ⟨_, rfl⟩)))
  have h𝔫k : (𝔫.map fA) ^ k = ⊥ := by
    rw [← Ideal.map_pow, h𝔫, ← Ideal.map_pow,
      (Ideal.map_eq_bot_iff_le_ker σA).2 (by rw [hσk]; exact le_sup_right), Ideal.map_bot]
  have hlR : (l : R) ^ b = 0 := by rw [← map_natCast fA, ← map_pow, hlb, map_zero]
  obtain ⟨hP1, hnorm⟩ := hn₁ n (le_of_max_le_right hn) R (Fin q × Fin m) (𝔫.map fA) δ P hlR h𝔫k hP𝔫
  have h𝔫max : 𝔫 ≤ maximalIdeal A := by rw [hmaxA]; exact Ideal.map_mono le_sup_left
  have hPmax : ∀ z, P z ∈ (maximalIdeal A).map fA := fun z => Ideal.map_mono h𝔫max (hP𝔫 z)
  obtain ⟨⟨c, hcard⟩, hK1⟩ := hB R L.M₁ L.ρ₁ e₁ α δ t he₁C he₁δ he₁t he₁ρ
  have hcard' : Card L'.C₁ (diamondAugmentationIdeal δ ⊔ (maximalIdeal A).map fA) c D := by rw [hC₁, hmaxA]; exact hcard
  obtain ⟨hfree, hkill⟩ := NormFunctor.C.twistM NormFunctor.C.ghost_lemma_big_complexes A R (Fin q × Fin m) fA l n δ P L'.C₁ c D (Fact.out) hlmax
    L'.free₁ hPmax hP1 hcard'
  have filtA : Filt 𝔫 (σA (MvPowerSeries.C ϖ)) v r (e * b) := by
    have := CohomologyAnnihilatorReduction.filtMap (CohomologyAnnihilatorReduction.powerSeriesQuotEquiv _ σA hσs hσk) filt
    rw [CohomologyAnnihilatorReduction.map_map_powerSeriesQuotEquiv, CohomologyAnnihilatorReduction.powerSeriesQuotEquiv_mk] at this
    exact this
  set α' : MvPolynomial (Fin q × Fin m) (MvPolynomial I A) →+* FixedPoints.subring R (WQ q m) :=
    α.codRestrict _ (fun f w => L.fix w f) with hα'
  set 𝔟 : Ideal A := (maximalIdeal (PS E (q * 1)) ^ k).map σA with h𝔟
  have hcrv : k + r * v ≤ e * b := by omega
  have hCϖ : MvPowerSeries.C ϖ ∈ maximalIdeal (PS E (q * 1)) := UniformizerQuotient.mem_maximalIdeal_powerSeries_iff.2 (by simpa [cc] using hϖmax)
  have hϖ𝔟 : σA (MvPowerSeries.C ϖ) ^ k ∈ 𝔟 := by
    rw [← map_pow]; exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hCϖ k)
  have h𝔫top : 𝔫 ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top h𝔫max
  have h𝔟max : 𝔟 ≤ maximalIdeal A := by
    rw [hmaxA, UniformizerQuotient.augmentationIdeal_one_eq_maximalIdeal]; exact Ideal.map_mono (Ideal.pow_le_self hk.ne')
  have h𝔟top : 𝔟 ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top h𝔟max
  have hPw : ∀ (w : WQ q m) i, w • P i = P (w • i) := fun w i => by
    show w • (α (C (C (σA (etaVariable E i.1)))) * ((t i)⁻¹ : Rˣ).val) =
      α (C (C (σA (etaVariable E i.1)))) * ((t (w • i))⁻¹ : Rˣ).val
    rw [smul_mul', L.fix, CohomologyAnnihilatorReduction.smul_inv_u t htperm]
  obtain ⟨Dc, hDfree, hDH, hDkill⟩ := NormFunctor.C.normCM A R (MvPolynomial (Fin q × Fin m) (MvPolynomial I A))
    (Fin q × Fin m) (WQ q m) ((C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp C) α
    (l ^ n) δ L' P 𝔫 𝔟 (σA (MvPowerSeries.C ϖ)) v r (e * b) k α' (fun _ => rfl) ⟨filtA⟩ hcrv hϖ𝔟 h𝔫top h𝔟top
    hP𝔫 hPw hnorm hfree
  have hkeb : k ≤ e * b := by omega
  have hlek : uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k ≤ maximalIdeal (PS E (q * 1)) ^ k := by
    refine sup_le ?_ (Ideal.pow_right_mono ?_ k)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.pow_le_pow_right hkeb (Ideal.pow_mem_pow hCϖ _)
    · rw [← UniformizerQuotient.augmentationIdeal_one_eq_maximalIdeal]; exact le_sup_left
  have hψs : Function.Surjective ((Ideal.Quotient.mk 𝔟).comp σA) := Ideal.Quotient.mk_surjective.comp hσs
  have hψk : RingHom.ker ((Ideal.Quotient.mk 𝔟).comp σA) = maximalIdeal (PS E (q * 1)) ^ k := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, h𝔟, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ hσs, ← RingHom.ker_eq_comap_bot, hσk, sup_eq_left.2 hlek]
  have hαC : (α'.comp (sphericalVariablesRingHom E q m I σA)).comp C =
      (α'.comp ((C : MvPolynomial I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial I A)).comp C)).comp σA :=
    RingHom.ext fun x => by simp [sphericalVariablesRingHom]
  refine ⟨R, iR, iW, α'.comp (sphericalVariablesRingHom E q m I σA), diamondHeckeVariablesRingHom E q m I σA α δ t, t, diamondEliminationIdeal δ P, γ, Dc, hspan,
    fun o => ?_, fun i => ?_, fun s => ?_, fun s => ?_, fun s => ?_, ?_, fun j => ?_, fun r' hr' j f => ?_, ?_⟩
  · simp [diamondHeckeVariablesRingHom, sphericalVariablesRingHom, hα']
    rfl
  · simp [diamondHeckeVariablesRingHom, sphericalVariablesRingHom, hα']
    rfl
  · have : diamondHeckeVariablesRingHom E q m I σA α δ t (X (Sum.inr (Sum.inl s))) -
        (1 + ((α'.comp (sphericalVariablesRingHom E q m I σA)) (C (etaVariable E s.1)) : R) * ((t s)⁻¹ : Rˣ)) = (δ s : R) - 1 - P s := by
      have hα'v : ∀ f, (α' f : R) = α f := fun _ => rfl
      simp [diamondHeckeVariablesRingHom, sphericalVariablesRingHom, hα'v, hP, hfA]; ring
    rw [this]; exact Ideal.subset_span ⟨s, rfl⟩
  · simp [diamondHeckeVariablesRingHom]
  · simp [sphericalVariablesRingHom, hα']; exact hαX s
  · rw [hαC]
    exact CohomologyAnnihilatorReduction.freeQuotient_comp_of_ringEquiv Dc _ 𝔟 σA _ (CohomologyAnnihilatorReduction.powerSeriesQuotEquiv _ _ hψs hψk).symm (fun x => CohomologyAnnihilatorReduction.powerSeriesQuotEquiv_symm_apply _ _ hψs hψk x) hDfree
  · obtain ⟨e1⟩ := (hDH (maximalIdeal A) (sup_le h𝔫max h𝔟max) j).1
    obtain ⟨e2⟩ := (hA L.M₀ L.ρ₀ e₀ he₀C he₀X he₀ρ).1 j
    rw [hC₀, hmaxA] at e1
    rw [hαC, ← Ideal.map_map, ← UniformizerQuotient.augmentationIdeal_one_eq_maximalIdeal]
    exact ⟨e1.trans e2⟩
  · have hsup : 𝔫 ⊔ 𝔟 ≤ (augmentationSupMaximalPow E (q * 1) r').map σA :=
      sup_le (Ideal.map_mono le_sup_left) (Ideal.map_mono (le_sup_of_le_right (Ideal.pow_le_pow_right hr')))
    have e1 := (hDH _ hsup j).2 (sphericalVariablesRingHom E q m I σA f)
    have e2 := (hA L.M₀ L.ρ₀ e₀ he₀C he₀X he₀ρ).2 r' hr' j f
    rw [hC₀] at e1
    rw [hαC, ← Ideal.map_map]
    exact e1.trans e2
  · intro 𝔞 h𝔞 x hx j
    have hy : ∀ j', 𝔞.map (diamondHeckeVariablesRingHom E q m I σA α δ t) ≤ CohomologyAnnihilatorReduction.cohomologyAnnIdeal L'.C₁ ⊥ j' := fun j' =>
      Ideal.map_le_iff_le_comap.2 fun f hf => by
        show diamondHeckeVariablesRingHom E q m I σA α δ t f ∈ L'.C₁.QuotientCohomologyAnnihilator ⊥ j'
        rw [hC₁]; exact hK1 f (h𝔞 f hf) j'
    obtain ⟨y, hy𝔞, z, hz, hxyz⟩ := Submodule.mem_sup.1 hx
    have h1 := hkill y (fun j' => hy j' hy𝔞) 𝔟 j
    have h2 : (x : R) ^ (D + 1) - y ^ (D + 1) ∈ diamondEliminationIdeal δ P := by
      obtain ⟨c', hc'⟩ := sub_dvd_pow_sub_pow (x : R) y (D + 1)
      rw [hc']
      refine Ideal.mul_mem_right _ _ ?_
      rw [← hxyz, add_sub_cancel_left]; exact hz
    refine hDkill _ j ?_
    have e3 : ((x ^ (D + 1) : FixedPoints.subring R (WQ q m)) : R) = y ^ (D + 1) + ((x : R) ^ (D + 1) - y ^ (D + 1)) := by
      push_cast; ring
    rw [e3]
    exact (CohomologyAnnihilatorReduction.cohomologyAnnIdeal L'.C₁ _ j).add_mem h1 (CohomologyAnnihilatorReduction.mem_annihilator_of_mem_ideal (Ideal.mem_sup_left h2) j)

end NormFunctor.PatchingLevelMaps

end
end
