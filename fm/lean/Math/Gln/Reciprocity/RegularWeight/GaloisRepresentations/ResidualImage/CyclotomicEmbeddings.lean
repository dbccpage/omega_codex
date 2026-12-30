import Gln.Reciprocity.RegularWeight.GaloisRepresentations.ResidualImage.SymmetricFormsCharTwo
import Gln.Functoriality.SmallRank.ClassFieldTheory.Chebotarev.DegreeOnePlaces
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Reciprocity.RegularWeight.Families.Monodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.TraceIdentityImpossible
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TwistedCountsIntegral
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
namespace CyclotomicEmbeddingExtension

lemma exists_act {M a : ℕ} (hM : 0 < M) (ha : a.Coprime M) :
    ∃ g : G, ∀ z : Qb, z ^ M = 1 → g z = z ^ a := by
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero ((M : ℕ) : Qb) := ⟨Nat.cast_ne_zero.2 hM.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb M
  have hζa : IsPrimitiveRoot (ζ ^ a) M := hζ.pow_of_coprime a ha
  have hmin : minpoly ℚ (ζ ^ a) = minpoly ℚ ζ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hM, ← Polynomial.cyclotomic_eq_minpoly_rat hζa hM]
  obtain ⟨g, hg⟩ := IsConjRoot.exists_algEquiv (K := ℚ) (L := Qb) (x := ζ ^ a) (y := ζ) hmin
  refine ⟨g, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hg, ← pow_mul, ← pow_mul, mul_comm]

lemma exists_ext {p : ℕ} [Fact p.Prime] (N : ℕ) (σ : cyc N →+* Ql p) :
    ∃ σ' : Qb →+* Ql p, σ'.comp (algebraMap (cyc N) Qb) = σ := by
  letI := σ.toAlgebra
  haveI : Algebra.IsAlgebraic (cyc N) Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) (cyc N)
  exact ⟨(IsAlgClosed.lift : Qb →ₐ[cyc N] Ql p).toRingHom,
    RingHom.ext fun x => (IsAlgClosed.lift : Qb →ₐ[cyc N] Ql p).commutes x⟩


lemma pow_congr {M : Type*} [Monoid M] {X : M} {e : ℕ} (hX : X ^ e = 1) {a b : ℕ}
    (h : (a : ZMod e) = (b : ZMod e)) : X ^ a = X ^ b := by
  rw [pow_eq_pow_mod a hX, pow_eq_pow_mod b hX, (ZMod.natCast_eq_natCast_iff' a b e).1 h]

lemma tOf_spec {p : ℕ} [Fact p.Prime] {N : ℕ} (N0 : 0 < N) (σ j : Qb →+* Ql p) :
    (∀ z : Qb, z ^ N = 1 → j z = σ z ^ (DworkFamily.Z.tOf N σ j).val) ∧ Nat.Coprime (DworkFamily.Z.tOf N σ j).val N := by
  have : NeZero N := ⟨N0.ne'⟩
  have : NeZero ((N : ℕ) : Qb) := ⟨Nat.cast_ne_zero.2 N0.ne'⟩
  obtain ⟨z0, hz0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have hs : IsPrimitiveRoot (σ z0) N := hz0.map_of_injective σ.injective
  have hj : IsPrimitiveRoot (j z0) N := hz0.map_of_injective j.injective
  obtain ⟨i, hi, e1⟩ := hs.eq_pow_of_pow_eq_one hj.pow_eq_one
  have hex : ∃ t : ZMod N, ∀ z : Qb, z ^ N = 1 → j z = σ z ^ t.val := by
    refine ⟨(i : ZMod N), fun z hz => ?_⟩
    obtain ⟨r, -, rfl⟩ := hz0.eq_pow_of_pow_eq_one hz
    rw [ZMod.val_cast_of_lt hi, map_pow, map_pow, ← e1, ← pow_mul, ← pow_mul, mul_comm]
  have ht : DworkFamily.Z.tOf N σ j = hex.choose := dif_pos hex
  have spec := hex.choose_spec
  rw [← ht] at spec
  refine ⟨spec, ?_⟩
  have h1 := spec z0 hz0.pow_eq_one
  rw [h1] at hj
  exact (hs.pow_iff_coprime N0 _).1 hj

lemma root_eval {p : ℕ} [Fact p.Prime] {N e : ℕ} (N0 : 0 < N) (eN : e ∣ N) (σ j : Qb →+* Ql p)
    {ζ : Qb} (hz : ζ ^ e = 1) :
    σ ζ = j ζ ^ ((((DworkFamily.Z.tOf N σ j).val : ℕ) : ZMod e)⁻¹).val := by
  obtain ⟨sp, cop⟩ := tOf_spec N0 σ j
  set t := (DworkFamily.Z.tOf N σ j).val
  clear_value t
  have hzN : ζ ^ N = 1 := by obtain ⟨k, rfl⟩ := eN; rw [pow_mul, hz, one_pow]
  have hse : σ ζ ^ e = 1 := by rw [← map_pow, hz, map_one]
  have cte : Nat.Coprime t e := Nat.Coprime.coprime_dvd_right eN cop
  have : NeZero e := ⟨fun h => by subst h; rw [zero_dvd_iff] at eN; omega⟩
  rw [sp ζ hzN, ← pow_mul]
  conv_lhs => rw [← pow_one (σ ζ)]
  refine pow_congr hse ?_
  rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id, ZMod.coe_mul_inv_eq_one t cte, Nat.cast_one]

lemma wt_eq {N s : ℕ} (N0 : 0 < N) (a : Fin s → ZMod N) (t : ZMod N) :
    DworkFamily.Z.wt N s a t = ((DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.wt N s a ((t.val : ℕ) : ZMod N) : ℕ) : ℤ) - 1 := by
  have : NeZero N := ⟨N0.ne'⟩
  unfold DworkFamily.Z.wt DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.wt
  rw [ZMod.natCast_zmod_val]
  push_cast
  rfl


section place
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [NumberField k]

lemma mem_iff {σ : k →+* Ql l} {v : HeightOneSpectrum (𝓞 k)} {τ : v.adicCompletion k →+* Ql l} (h : WeilDeligneTheory.R.ExtendsEmbeddingToCompletion σ τ)
    (a : 𝓞 k) : a ∈ v.asIdeal ↔ ‖σ a‖ < 1 := by
  refine ⟨h.lt, fun ha => by_contra fun hv => ?_⟩
  obtain ⟨b, c, hc, e⟩ := v.isMaximal.exists_inv hv
  have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (show ‖σ (b * a : 𝓞 k)‖ < 1 by
    simpa using mul_lt_one_of_nonneg_of_lt_one_right (WeilDeligneTheory.R.norm_int σ b) (norm_nonneg _) ha) (h.lt hc))
  rw [← map_add, ← map_add, e] at this
  simp at this

lemma embedding_component_unit_idele (σ : k →+* Ql l) (w : HeightOneSpectrum (𝓞 k)) (z : k) (u : (w.adicCompletion k)ˣ)
    (hu : (u : w.adicCompletion k) = algebraMap k _ z) :
    (WeilDeligneTheory.R.lAt σ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w u) : Ql l) = if (∀ a : 𝓞 k, a ∈ w.asIdeal ↔ ‖σ a‖ < 1) then σ z else 1 := by
  obtain ⟨v, τ, h⟩ := WeilDeligneTheory.R.exists_ellAdicCharacterLocal σ
  rw [h.lAt]
  by_cases hv : v = w
  · subst hv
    rw [ChebotarevDegreeOne.ideleComponent_localIdele_self, hu, if_pos (mem_iff h)]
    exact RingHom.congr_fun h.2 z
  · rw [ChebotarevDegreeOne.ideleComponent_localIdele_of_ne₂ hv, Units.val_one, map_one, if_neg]
    intro H
    exact hv (HeightOneSpectrum.ext (Ideal.ext fun a => by rw [mem_iff h, H]))

end place

end CyclotomicEmbeddingExtension
end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
namespace CyclotomicEmbeddingUniqueness

lemma at_iff {p : ℕ} [Fact p.Prime] {N : ℕ} [NumberField (cyc N)] (P : Ideal Zb) (hP : P.IsMaximal)
    (σ : cyc N →+* Ql p) (E : Qb →+* Ql p) (hE : E.comp (algebraMap (cyc N) Qb) = σ) :
    (∀ a : 𝓞 (cyc N), a ∈ (AutomorphicRepresentationsGL.ptk (cyc N) P hP).v.asIdeal ↔ ‖σ a‖ < 1) ↔
      (∀ y : Zb, (y : Qb) ∈ cyc N → (y ∈ P ↔ ‖E y‖ < 1)) := by
  have hv : (AutomorphicRepresentationsGL.ptk (cyc N) P hP).v.asIdeal = P.under (𝓞 (cyc N)) := (AutomorphicRepresentationsGL.ptk (cyc N) P hP).ov.symm
  have hs : ∀ a : 𝓞 (cyc N), σ a = E ((a : cyc N) : Qb) := fun a => by rw [← hE]; rfl
  constructor
  · intro H y hy
    have hi : IsIntegral ℤ (⟨y, hy⟩ : cyc N) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ (cyc N) Qb) (algebraMap (cyc N) Qb).injective).1 y.2
    let a : 𝓞 (cyc N) := ⟨⟨y, hy⟩, hi⟩
    have e1 : algebraMap (𝓞 (cyc N)) Zb a = y := Subtype.ext rfl
    have := H a
    rw [hv] at this
    change algebraMap (𝓞 (cyc N)) Zb a ∈ P ↔ _ at this
    rw [e1, hs] at this
    exact this
  · intro H a
    rw [hv, hs]
    change algebraMap (𝓞 (cyc N)) Zb a ∈ P ↔ _
    exact H (algebraMap (𝓞 (cyc N)) Zb a) (by
      show ((a : cyc N) : Qb) ∈ cyc N
      exact (a : cyc N).2)


lemma label_unique {p : ℕ} [Fact p.Prime] {N : ℕ} (N0 : 0 < N) (E j : Qb →+* Ql p) {z0 : Qb}
    (hz0 : IsPrimitiveRoot z0 N) {i : ℕ} (hi : i < N) (h : j z0 = E z0 ^ i) : (DworkFamily.Z.tOf N E j).val = i := by
  have : NeZero N := ⟨N0.ne'⟩
  have sp := (CyclotomicEmbeddingExtension.tOf_spec N0 E j).1 z0 hz0.pow_eq_one
  exact (hz0.map_of_injective E.injective).pow_inj (ZMod.val_lt _) hi (sp.symm.trans h)

lemma emb_eq {p : ℕ} [Fact p.Prime] {N : ℕ} (N0 : 0 < N) (E1 E2 j : Qb →+* Ql p)
    (h : (DworkFamily.Z.tOf N E1 j).val = (DworkFamily.Z.tOf N E2 j).val) :
    E1.comp (algebraMap (cyc N) Qb) = E2.comp (algebraMap (cyc N) Qb) := by
  have : NeZero N := ⟨N0.ne'⟩
  obtain ⟨s1, c1⟩ := CyclotomicEmbeddingExtension.tOf_spec N0 E1 j
  obtain ⟨s2, -⟩ := CyclotomicEmbeddingExtension.tOf_spec N0 E2 j
  rw [h] at s1 c1
  set t := (DworkFamily.Z.tOf N E2 j).val
  clear_value t
  have inv : ∀ E : Qb →+* Ql p, ∀ z : Qb, z ^ N = 1 → E z = (E z ^ t) ^ ((t : ZMod N)⁻¹).val := fun E z hz => by
    rw [← pow_mul]
    conv_lhs => rw [← pow_one (E z)]
    refine CyclotomicEmbeddingExtension.pow_congr (by rw [← map_pow, hz, map_one]) ?_
    rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id, ZMod.coe_mul_inv_eq_one t c1, Nat.cast_one]
  have hpt : ∀ z : Qb, z ^ N = 1 → E1 z = E2 z := fun z hz => by
    rw [inv E1 z hz, inv E2 z hz, ← s1 z hz, ← s2 z hz]
  have e := IntermediateField.algHom_ext_of_eq_adjoin (S := cyc N) (s := {z : Qb | z ^ N = 1}) (hS := rfl)
    (φ₁ := (E1.comp (algebraMap (cyc N) Qb)).toRatAlgHom) (φ₂ := (E2.comp (algebraMap (cyc N) Qb)).toRatAlgHom)
    (h := fun x hx => hpt x hx)
  exact RingHom.ext fun x => AlgHom.congr_fun e x

lemma prod_zpow' {F : Type*} [Field F] (X : F) (hX : X ≠ 0) (S : Finset ℕ) (g : ℕ → ℤ) :
    ∏ t ∈ S, X ^ g t = X ^ (∑ t ∈ S, g t) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hX]

end CyclotomicEmbeddingUniqueness
end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
namespace CyclotomicUnitEvaluation

theorem cyc_ev : CycEv := by
  intro p _ j N e c _ ι ζ hz P hP N0 pN eN he hpP hlab u hu s a s2 ha f hf
  have : NeZero N := ⟨N0.ne'⟩
  have : NeZero ((N : ℕ) : Qb) := ⟨Nat.cast_ne_zero.2 N0.ne'⟩
  have hE : ∀ τ : cyc N →+* ℂ, ∃ σ' : Qb →+* Ql p,
      σ'.comp (algebraMap (cyc N) Qb) = ι.symm.toRingHom.comp τ := fun τ => CyclotomicEmbeddingExtension.exists_ext N _
  choose E hE using hE
  have hzN : ζ ^ N = 1 := by obtain ⟨k, rfl⟩ := eN; rw [pow_mul, he, one_pow]
  have hj0 : j ζ ≠ 0 := fun h0 => by
    have := congrArg j hzN
    rw [map_pow, h0, zero_pow N0.ne', map_one] at this
    exact zero_ne_one this
  set hh : ℕ → ℤ := fun t => -(((DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.wt N s a (t : ZMod N) : ℤ) - 1) * (((t : ZMod e)⁻¹).val : ℤ))
    with hhdef
  have factor : ∀ τ : cyc N →+* ℂ, (WeilDeligneTheory.R.lAt (ι.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ _ u) : Ql p) ^ (-f τ) =
      if (DworkFamily.Z.tOf N (E τ) j).val ∈ DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums.Cos N p c then j ζ ^ hh (DworkFamily.Z.tOf N (E τ) j).val else 1 := by
    intro τ
    have hl : (WeilDeligneTheory.R.lAt (ι.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ _ u) : Ql p) =
        if (∀ a : 𝓞 (cyc N), a ∈ (AutomorphicRepresentationsGL.ptk (cyc N) P hP).v.asIdeal ↔ ‖(ι.symm.toRingHom.comp τ) a‖ < 1)
        then (ι.symm.toRingHom.comp τ) ⟨ζ, hz⟩ else 1 :=
      CyclotomicEmbeddingExtension.embedding_component_unit_idele _ _ _ u hu
    rw [hl]
    have hat := (CyclotomicEmbeddingUniqueness.at_iff P hP _ (E τ) (hE τ)).trans (hlab (E τ))
    have ef : f τ = DworkFamily.Z.wt N s a (DworkFamily.Z.tOf N (E τ) j) := by
      have h1 := hf (E τ)
      rw [hE τ] at h1
      rwa [show ι.toRingHom.comp (ι.symm.toRingHom.comp τ) = τ from RingHom.ext fun y => by simp] at h1
    by_cases hc : (DworkFamily.Z.tOf N (E τ) j).val ∈ DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums.Cos N p c
    · rw [if_pos (hat.2 hc), if_pos hc]
      have e1 : (ι.symm.toRingHom.comp τ) ⟨ζ, hz⟩ = E τ ζ := by rw [← hE τ]; rfl
      rw [e1, CyclotomicEmbeddingExtension.root_eval N0 eN (E τ) j he, ef, CyclotomicEmbeddingExtension.wt_eq N0, ← zpow_natCast, ← zpow_mul]
      congr 1
      simp only [hhdef]
      ring
    · rw [if_neg (fun h => hc (hat.1 h)), if_neg hc, one_zpow]
  rw [Finset.prod_congr rfl (fun τ _ => factor τ), ← Finset.prod_filter]
  rw [Finset.prod_nbij (fun τ => (DworkFamily.Z.tOf N (E τ) j).val) (g := fun t => j ζ ^ hh t) ?_ ?_ ?_ (fun τ _ => rfl)]
  · rw [CyclotomicEmbeddingUniqueness.prod_zpow' _ hj0, ← Finset.sum_neg_distrib]
  · intro τ hτ
    exact (Finset.mem_filter.1 hτ).2
  · intro τ1 _ τ2 _ heq
    have h12 := CyclotomicEmbeddingUniqueness.emb_eq N0 (E τ1) (E τ2) j heq
    rw [hE τ1, hE τ2] at h12
    exact RingHom.ext fun y => by
      have := congrArg ι (RingHom.congr_fun h12 y)
      simpa using this
  · intro t ht
    have ht' := Finset.mem_filter.1 ht
    have htN : t < N := Finset.mem_range.1 ht'.1
    have hcop : t.Coprime N := ht'.2.1
    have cs : (((t : ZMod N))⁻¹).val.Coprime N := by
      have e0 : ((t : ZMod N))⁻¹ = (((ZMod.unitOfCoprime t hcop)⁻¹ : (ZMod N)ˣ) : ZMod N) := by
        rw [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
      rw [e0]
      exact ZMod.val_coe_unit_coprime _
    obtain ⟨g, hg⟩ := CyclotomicEmbeddingExtension.exists_act N0 cs
    let E' : Qb →+* Ql p := j.comp g.toAlgHom.toRingHom
    let τ : cyc N →+* ℂ := ι.toRingHom.comp (E'.comp (algebraMap (cyc N) Qb))
    obtain ⟨z0, hz0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
    have z0K : z0 ∈ cyc N := IntermediateField.subset_adjoin ℚ _ hz0.pow_eq_one
    have e2 : E τ z0 = E' z0 := by
      have := RingHom.congr_fun (hE τ) ⟨z0, z0K⟩
      simpa [τ] using this
    have lab : (DworkFamily.Z.tOf N (E τ) j).val = t := by
      refine CyclotomicEmbeddingUniqueness.label_unique N0 (E τ) j hz0 htN ?_
      rw [e2]
      show j z0 = j (g z0) ^ t
      rw [hg z0 hz0.pow_eq_one, map_pow, ← pow_mul]
      conv_lhs => rw [← pow_one (j z0)]
      refine CyclotomicEmbeddingExtension.pow_congr (by rw [← map_pow, hz0.pow_eq_one, map_one]) ?_
      rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id, mul_comm, ZMod.coe_mul_inv_eq_one t hcop, Nat.cast_one]
    exact ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, lab ▸ ht⟩, lab⟩

end CyclotomicUnitEvaluation
end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
end
end
section

open scoped Matrix
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.AntisymmetricPartSchurLemma

theorem anti_comm {Γ K : Type*} [Group Γ] [CommRing K] {n : ℕ} (P : Γ → Prop)
    (R : Γ → Matrix (Fin n) (Fin n) K) (h : Γ) (J Ji : Matrix (Fin n) (Fin n) K)
    (hPc' : ∀ a, P a → P (h⁻¹ * a * h)) (hinv : ∀ a, P a → R a⁻¹ * R a = 1) (hJ : Ji * J = 1)
    (H1 : ∀ k, P k → R (h * k * h⁻¹) = J * (R k⁻¹)ᵀ * Ji)
    (H2 : ∀ k, P k → R (h * (h * k * h⁻¹) * h⁻¹) = R k) (hPc : ∀ a, P a → P (h * a * h⁻¹)) :
    ∀ m, P m → (J - Jᵀ) * Ji * R m = R m * ((J - Jᵀ) * Ji) := by
  have E1 : ∀ k, P k → R (h * k * h⁻¹) * J * (R k)ᵀ = J := by
    intro k hk
    rw [H1 k hk]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ji J, hJ, Matrix.one_mul, ← Matrix.transpose_mul,
      mul_eq_one_comm.1 (hinv k hk), Matrix.transpose_one, Matrix.mul_one]
  intro m hm
  set k := h⁻¹ * m * h with hkdef
  have hk : P k := hPc' m hm
  have hkm : h * k * h⁻¹ = m := by rw [hkdef]; group
  have E1' : R m * J * (R k)ᵀ = J := by rw [← hkm]; exact E1 k hk
  have E2 : R k * J * (R m)ᵀ = J := by
    have := E1 _ (hPc k hk)
    rwa [H2 k hk, hkm] at this
  have E2' : R m * Jᵀ * (R k)ᵀ = Jᵀ := by
    have := congrArg Matrix.transpose E2
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this
  have hab : R m * (J - Jᵀ) * (R k)ᵀ = J - Jᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, E1', E2']
  have hb : (R k)ᵀ * (R k⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv k hk, Matrix.transpose_one]
  have haB : R m * (J - Jᵀ) = (J - Jᵀ) * (R k⁻¹)ᵀ := by
    calc R m * (J - Jᵀ) = R m * (J - Jᵀ) * ((R k)ᵀ * (R k⁻¹)ᵀ) := by rw [hb, Matrix.mul_one]
      _ = (R m * (J - Jᵀ) * (R k)ᵀ) * (R k⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (J - Jᵀ) * (R k⁻¹)ᵀ := by rw [hab]
  have ha : R m = J * (R k⁻¹)ᵀ * Ji := by rw [← hkm]; exact H1 k hk
  calc (J - Jᵀ) * Ji * R m = (J - Jᵀ) * Ji * (J * (R k⁻¹)ᵀ * Ji) := by rw [← ha]
    _ = (J - Jᵀ) * (R k⁻¹)ᵀ * Ji := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ji J, hJ, Matrix.one_mul]
    _ = R m * ((J - Jᵀ) * Ji) := by rw [← haB, Matrix.mul_assoc]

theorem schur_set {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
    (Sx : Set (Matrix (Fin n) (Fin n) K))
    (irr : ∀ V : Submodule K (Fin n → K), (∀ X ∈ Sx, ∀ v ∈ V, X *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ X ∈ Sx, M * X = X * M) : ∃ a : K, M = a • 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨a, ?_⟩
  have hinv : ∀ X ∈ Sx, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' M) a,
      X *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' M) a := by
    intro X hX v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hM X hX, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases irr _ hinv with h | h
  · exact absurd h ha
  · ext i j
    have hv : Pi.single j (1 : K) ∈ Module.End.eigenspace (Matrix.toLin' M) a := by rw [h]; trivial
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
    have := congrFun hv i
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

end DeRhamReciprocity.MonodromyResidualImage.AntisymmetricPartSchurLemma
end
end
section

open scoped Matrix
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.SchurScalarLift

theorem lift {p n : ℕ} [Fact p.Prime] (Sx : Set (Matrix (Fin n) (Fin n) (Ol p)))
    (Z : Matrix (Fin n) (Fin n) (Ol p)) (hZ : ∀ X ∈ Sx, Z * X = X * Z)
    (hres : ∀ T : Matrix (Fin n) (Fin n) (kl p),
      (∀ X ∈ Sx, T * X.map (IsLocalRing.residue (Ol p)) = X.map (IsLocalRing.residue (Ol p)) * T) →
        ∃ b : kl p, T = b • 1) : ∃ a : Ol p, Z = a • 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Matrix.ext fun i => i.elim0⟩
  set o : Fin n := ⟨0, hn⟩
  set Z' := Z - Z o o • (1 : Matrix (Fin n) (Fin n) (Ol p)) with hZ'def
  by_cases h0 : Z' = 0
  · exact ⟨Z o o, sub_eq_zero.1 h0⟩
  exfalso
  have hZ' : ∀ X ∈ Sx, Z' * X = X * Z' := by
    intro X hX
    rw [hZ'def, Matrix.sub_mul, Matrix.mul_sub, hZ X hX, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  obtain ⟨ij, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ij : Fin n × Fin n => (Valued.v : Valuation (Ql p) NNReal) ((Z' ij.1 ij.2 : Ol p) : Ql p))
    ⟨(o, o), Finset.mem_univ _⟩
  set d := Z' ij.1 ij.2 with hd
  have hd0 : (d : Ql p) ≠ 0 := by
    intro e
    apply h0
    refine Matrix.ext fun i j => Subtype.ext ?_
    have := hmax (i, j) (Finset.mem_univ _)
    simp only [e, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at this
    rw [this]; rfl
  have hpos : 0 < (Valued.v : Valuation (Ql p) NNReal) (d : Ql p) :=
    (Valuation.pos_iff _).2 hd0
  have mem : ∀ i j, ((Z' i j : Ol p) : Ql p) / (d : Ql p) ∈ Ol p := by
    intro i j
    rw [Valuation.mem_valuationSubring_iff, map_div₀]
    exact (div_le_one₀ hpos).2 (hmax (i, j) (Finset.mem_univ _))
  let W : Matrix (Fin n) (Fin n) (Ol p) := Matrix.of fun i j => ⟨_, mem i j⟩
  have hZW : Z' = d • W := by
    refine Matrix.ext fun i j => Subtype.ext ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    show _ = (d : Ql p) * (((Z' i j : Ol p) : Ql p) / d)
    rw [mul_div_cancel₀ _ hd0]
  have hd0' : d ≠ 0 := fun e => hd0 (by rw [e]; rfl)
  have hW : ∀ X ∈ Sx, W * X = X * W := by
    intro X hX
    have e := hZ' X hX
    rw [hZW, Matrix.smul_mul, Matrix.mul_smul] at e
    refine Matrix.ext fun i j => ?_
    have e' := congrFun (congrFun e i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at e'
    exact mul_left_cancel₀ hd0' e'
  obtain ⟨b, hb⟩ := hres (W.map (IsLocalRing.residue (Ol p))) (fun X hX => by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hW X hX])
  have wo : W o o = 0 := by
    apply Subtype.ext
    simp only [W, Matrix.of_apply, hZ'def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, sub_self, ZeroMemClass.coe_zero, zero_div]
  have wd : W ij.1 ij.2 = 1 := by
    apply Subtype.ext
    simp only [W, Matrix.of_apply, OneMemClass.coe_one]
    exact div_self hd0
  have e1 := congrFun (congrFun hb o) o
  have e2 := congrFun (congrFun hb ij.1) ij.2
  simp only [Matrix.map_apply, wo, map_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at e1
  simp only [Matrix.map_apply, wd, map_one, Matrix.smul_apply, ← e1, zero_smul] at e2
  simp at e2

end DeRhamReciprocity.MonodromyResidualImage.SchurScalarLift
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.OddResidueCharSign

theorem eps_one (p : ℕ) [Fact p.Prime] : eps p 1 = 1 := by
  simp only [eps]
  rw [show AlgEquiv.toRingEquiv (1 : G) = (1 : Qb ≃+* Qb) from rfl, map_one]
  simp

theorem generic_val_eq_map_algebraMap {p n : ℕ} [Fact p.Prime] (X : GL (Fin n) (Ol p)) :
    (gn X).val = X.val.map (algebraMap (Ol p) (Ql p)) := rfl

theorem reduction_val_eq_map_residue {p n : ℕ} [Fact p.Prime] (X : GL (Fin n) (Ol p)) :
    (rd X).val = X.val.map (IsLocalRing.residue (Ol p)) := rfl

theorem alg_inj (p : ℕ) [Fact p.Prime] : Function.Injective (algebraMap (Ol p) (Ql p)) :=
  fun _ _ h => Subtype.ext h

theorem polarisation_eq_of_generic {p n : ℕ} [Fact p.Prime] (X J B : GL (Fin n) (Ol p))
    (e : (gn X).val = (gn J).val * ((gn B)⁻¹.val)ᵀ * (gn J)⁻¹.val) :
    X.val = J.val * (B⁻¹.val)ᵀ * J⁻¹.val := by
  rw [← map_inv, ← map_inv, generic_val_eq_map_algebraMap, generic_val_eq_map_algebraMap, generic_val_eq_map_algebraMap, generic_val_eq_map_algebraMap, ← Matrix.transpose_map, ← Matrix.map_mul,
    ← Matrix.map_mul] at e
  exact Matrix.map_injective (alg_inj p) e

theorem conj_invol {c : G} (h : GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := h
  refine AlgEquiv.ext fun x => φ.injective ?_
  change φ (c (c x)) = φ x
  rw [hφ, hφ, Complex.conj_conj]

theorem resid_comm {K : Type*} [CommRing K] {n : ℕ} (Ki Km W Wi X : Matrix (Fin n) (Fin n) K)
    (hK : Ki * Km = 1) (hW : Wi * W = 1) (e : Km * Xᵀ * Ki = W * Xᵀ * Wi) :
    (Ki * W)ᵀ * X = X * (Ki * W)ᵀ := by
  have h1 : Ki * W * Xᵀ = Xᵀ * (Ki * W) :=
    calc Ki * W * Xᵀ = Ki * (W * Xᵀ * Wi) * W := by simp only [Matrix.mul_assoc]; rw [hW, Matrix.mul_one]
      _ = Ki * (Km * Xᵀ * Ki) * W := by rw [e]
      _ = Xᵀ * (Ki * W) := by simp only [← Matrix.mul_assoc]; rw [hK, Matrix.one_mul]
  calc (Ki * W)ᵀ * X = (Xᵀ * (Ki * W))ᵀ := by rw [Matrix.transpose_mul (Xᵀ) (Ki * W), Matrix.transpose_transpose]
    _ = (Ki * W * Xᵀ)ᵀ := by rw [h1]
    _ = X * (Ki * W)ᵀ := by rw [Matrix.transpose_mul (Ki * W) (Xᵀ), Matrix.transpose_transpose]

theorem scal_zero {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n) (J Ji : Matrix (Fin n) (Fin n) K)
    (hJ : J * Ji = 1) (c : K) (h : c • J = 0) : c = 0 := by
  have e : c • (1 : Matrix (Fin n) (Fin n) K) = 0 := by rw [← hJ, ← Matrix.smul_mul, h, Matrix.zero_mul]
  have := congrFun (congrFun e ⟨0, hn⟩) ⟨0, hn⟩
  simpa using this

theorem two_ne_kl {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : kl p) ≠ 0 := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  intro h
  have h2 : ((2 : ℕ) : kl p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (kl p) p] at h2
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2)

theorem two_ne_zero_integers (p : ℕ) [Fact p.Prime] : (2 : Ol p) ≠ 0 := by
  intro h
  have : ((2 : Ol p) : Ql p) = 0 := by rw [h]; rfl
  have h2 : (2 : Ql p) ≠ 0 := two_ne_zero
  exact h2 (by exact_mod_cast this)

end DeRhamReciprocity.MonodromyResidualImage.OddResidueCharSign
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PolarisationMultiplierSign
namespace ConjugationEquationSolution

theorem conj_solve {K : Type*} [CommRing K] {n : ℕ} (Yv Yi A' Jh Jhi X : Matrix (Fin n) (Fin n) K)
    (hY : Yv * Yi = 1) (e : Yi * A' * Yv = Jh * (Yi * X * Yv)ᵀ * Jhi) :
    A' = (Yv * Jh * Yvᵀ) * Xᵀ * (Yiᵀ * Jhi * Yi) := by
  calc A' = Yv * (Yi * A' * Yv) * Yi := by
        simp only [← Matrix.mul_assoc]; rw [hY, Matrix.one_mul, Matrix.mul_assoc, hY, Matrix.mul_one]
    _ = Yv * (Jh * (Yi * X * Yv)ᵀ * Jhi) * Yi := by rw [e]
    _ = _ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]

theorem inv_conj_mul_conj_eq_one {K : Type*} [CommRing K] {n : ℕ} (Yv Yi Jh Jhi : Matrix (Fin n) (Fin n) K)
    (hY : Yv * Yi = 1) (hY' : Yi * Yv = 1) (hJ : Jhi * Jh = 1) :
    (Yiᵀ * Jhi * Yi) * (Yv * Jh * Yvᵀ) = 1 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Yi Yv, hY', Matrix.one_mul, ← Matrix.mul_assoc Jhi Jh, hJ, Matrix.one_mul,
    ← Matrix.transpose_mul, hY, Matrix.transpose_one]

end ConjugationEquationSolution
end DeRhamReciprocity.MonodromyResidualImage.PolarisationMultiplierSign
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PolarisationMultiplierSign
namespace PolarisationSignProof

theorem polarisationMatrixSymmetric_proof : PolarisationMatrixSymmetric := by
  intro N n u p _ j J F O L c S Θ Y A h J₀ hX hpN hPty hFd hK0 hc hc0 hIrG hρ hlam hconj hJh hhh hJ₀
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Matrix.ext fun i _ => i.elim0
  have hσh : S.σ h ∉ Gal L := hFd.1.cx _ hconj
  have h1L : (1 : G) ∈ Gal L := (Gal L).one_mem
  have in0 : ∀ k, S.σ k ∈ Gal L → ScalesParameterByRootOfUnity N n u (Θ.g k) := Θ.in0
  have rmul : ∀ a b, S.σ a ∈ Gal L → S.σ b ∈ Gal L →
      O.ro (Θ.g (a * b)) = O.ro (Θ.g a) * O.ro (Θ.g b) := by
    intro a b ha hb; rw [map_mul]; exact O.mul _ _ (in0 a ha) (in0 b hb)
  have sone : S.σ 1 ∈ Gal L := by rw [map_one]; exact h1L
  have rone : O.ro (Θ.g 1) = 1 := by
    have e := rmul 1 1 sone sone
    rw [mul_one] at e
    exact mul_eq_left.1 e.symm
  have sinv : ∀ k, S.σ k ∈ Gal L → S.σ k⁻¹ ∈ Gal L := fun k hk => by rw [map_inv]; exact inv_mem hk
  have rinv : ∀ k, S.σ k ∈ Gal L → O.ro (Θ.g k⁻¹) = (O.ro (Θ.g k))⁻¹ := by
    intro k hk
    apply eq_inv_of_mul_eq_one_left
    rw [← rmul _ _ (sinv k hk) hk, inv_mul_cancel, rone]
  have geoL : ∀ k, S.σ k = 1 → S.σ k ∈ Gal L := fun k hk => by rw [hk]; exact h1L
  let Rm : FunctionFieldGaloisGroup (kp L) → Matrix (Fin n) (Fin n) (Ol p) := fun k => (O.ro (Θ.g k)).val
  have H1 : ∀ k, S.σ k = 1 → Rm (h * k * h⁻¹) = J₀.val * (Rm k⁻¹)ᵀ * J₀⁻¹.val := by
    intro k hk
    have e := hJ₀ (Θ.g k) 1 (in0 k (geoL k hk)) (by have := Θ.ovr k; rwa [hk] at this)
    rw [OddResidueCharSign.eps_one, one_pow, one_smul,
      show Θ.g h * Θ.g k * (Θ.g h)⁻¹ = Θ.g (h * k * h⁻¹) by simp only [map_mul, map_inv]] at e
    have e2 := OddResidueCharSign.polarisation_eq_of_generic _ _ _ e
    show (O.ro (Θ.g (h * k * h⁻¹))).val = _
    rw [e2, ← rinv k (geoL k hk)]
  have hhL : S.σ (h * h) = 1 := by rw [map_mul]; exact OddResidueCharSign.conj_invol hconj
  have H2 : ∀ k, S.σ k = 1 → Rm (h * (h * k * h⁻¹) * h⁻¹) = Rm k := by
    intro k hk
    show (O.ro (Θ.g (h * (h * k * h⁻¹) * h⁻¹))).val = (O.ro (Θ.g k)).val
    have eg : h * (h * k * h⁻¹) * h⁻¹ = (h * h) * k * (h * h)⁻¹ := by group
    have hh' := geoL _ hhL
    rw [eg, rmul _ _ (by rw [map_mul]; exact mul_mem hh' (geoL k hk)) (sinv _ hh'),
      rmul _ _ hh' (geoL k hk), rinv _ hh', hhh, inv_one, one_mul, mul_one]
  have Pc : ∀ a, S.σ a = 1 → S.σ (h * a * h⁻¹) = 1 := fun a ha => by simp [map_mul, map_inv, ha]
  have Pc' : ∀ a, S.σ a = 1 → S.σ (h⁻¹ * a * h) = 1 := fun a ha => by simp [map_mul, map_inv, ha]
  have hinvR : ∀ a, S.σ a = 1 → Rm a⁻¹ * Rm a = 1 := by
    intro a ha
    show (O.ro (Θ.g a⁻¹)).val * (O.ro (Θ.g a)).val = 1
    rw [rinv a (geoL a ha)]; exact Units.inv_mul _
  have Zc := AntisymmetricPartSchurLemma.anti_comm (fun k => S.σ k = 1) Rm h J₀.val J₀⁻¹.val Pc' hinvR (Units.inv_mul J₀)
    H1 H2 Pc
  have hAC : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have sectionRestrict : ∀ T : Matrix (Fin n) (Fin n) (kl p), (∀ k, S.σ k = 1 →
      T * (Rm k).map (IsLocalRing.residue (Ol p)) = (Rm k).map (IsLocalRing.residue (Ol p)) * T) →
      ∃ b : kl p, T = b • 1 := by
    intro T hT
    refine AntisymmetricPartSchurLemma.schur_set hn {X | ∃ g, Geo g ∧ X = (F.rhob g).val} ?_ T ?_
    · intro V hV
      exact hIrG V (fun g hg v hv => hV _ ⟨g, hg, rfl⟩ v hv)
    · rintro X ⟨g, hg, rfl⟩
      obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
      rw [← O.red _ (in0 k (geoL k hk)), OddResidueCharSign.reduction_val_eq_map_residue]
      exact hT k hk
  obtain ⟨a, ha⟩ := SchurScalarLift.lift {X | ∃ k, S.σ k = 1 ∧ X = Rm k} ((J₀.val - J₀.valᵀ) * J₀⁻¹.val)
    (by rintro X ⟨k, hk, rfl⟩; exact Zc k hk) (fun T hT => sectionRestrict T (fun k hk => hT _ ⟨k, hk, rfl⟩))
  have hJJ : J₀⁻¹.val * J₀.val = 1 := Units.inv_mul J₀
  have hJJ' : J₀.val * J₀⁻¹.val = 1 := Units.mul_inv J₀
  have e1 : J₀.val - J₀.valᵀ = a • J₀.val := by
    calc J₀.val - J₀.valᵀ = (J₀.val - J₀.valᵀ) * J₀⁻¹.val * J₀.val := by
          rw [Matrix.mul_assoc, hJJ, Matrix.mul_one]
      _ = a • J₀.val := by rw [ha, Matrix.smul_mul, Matrix.one_mul]
  have e2 : J₀.valᵀ = (1 - a) • J₀.val := by rw [sub_smul, one_smul, ← e1]; abel
  have e3 : ((1 - a) * (1 - a) - 1) • J₀.val = 0 := by
    have := congrArg Matrix.transpose e2
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, e2, smul_smul] at this
    rw [sub_smul, one_smul, ← this, sub_self]
  have hs := OddResidueCharSign.scal_zero hn J₀.val J₀⁻¹.val hJJ' _ e3
  rcases mul_self_eq_one_iff.1 (sub_eq_zero.1 hs) with hs1 | hs1
  · rw [hs1, one_smul] at e2
    rw [OddResidueCharSign.generic_val_eq_map_algebraMap, ← Matrix.transpose_map, e2]
  exfalso
  rw [hs1, neg_one_smul] at e2
  rcases Nat.even_or_odd n with hev | hod
  · have hp2 : p ≠ 2 := fun e => (Nat.not_odd_iff_even.2 hev) (hPty.2.1 e)
    set f := IsLocalRing.residue (Ol p) with hf
    have rl : ∀ k, S.σ k = 1 → F.rhob (Θ.g k) = rd (O.ro (Θ.g k)) :=
      fun k hk => (O.red _ (in0 k (geoL k hk))).symm
    have ginv : ∀ x : GL (Fin n) (kl p), (Y⁻¹ * x * Y)⁻¹ = Y⁻¹ * x⁻¹ * Y := fun x => by group
    set Km := J₀.val.map f
    set Ki := J₀⁻¹.val.map f
    set W := Y.val * (A.J h).val * Y.valᵀ
    set Wi := Y⁻¹.valᵀ * (A.J h)⁻¹.val * Y⁻¹.val
    have hK : Ki * Km = 1 := by
      show (rd J₀⁻¹).val * (rd J₀).val = 1
      rw [show rd J₀⁻¹ = (rd J₀)⁻¹ from map_inv _ _]; exact Units.inv_mul _
    have hK' : Km * Ki = 1 := by
      show (rd J₀).val * (rd J₀⁻¹).val = 1
      rw [show rd J₀⁻¹ = (rd J₀)⁻¹ from map_inv _ _]; exact Units.mul_inv _
    have hW : Wi * W = 1 := ConjugationEquationSolution.inv_conj_mul_conj_eq_one _ _ _ _ (Units.mul_inv Y) (Units.inv_mul Y) (Units.inv_mul _)
    have E : ∀ k, S.σ k = 1 → Km * ((Rm k⁻¹).map f)ᵀ * Ki = W * ((Rm k⁻¹).map f)ᵀ * Wi := by
      intro k hk
      have a1 := congrArg (Matrix.map · f) (H1 k hk)
      simp only [Matrix.map_mul, Matrix.transpose_map] at a1
      have ep := A.pol h k hσh (geoL k hk)
      rw [hlam k hk, Units.val_one, one_smul, hρ, hρ, ginv, rl _ (Pc k hk), rl k hk, ← map_inv,
        ← rinv k (geoL k hk), Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul] at ep
      have a2 := ConjugationEquationSolution.conj_solve _ _ _ _ _ _ (Units.mul_inv Y) ep
      rw [← a1, ← Matrix.transpose_map]
      exact a2
    obtain ⟨ν, hν⟩ := sectionRestrict (Ki * W)ᵀ (fun m hm => by
      have := OddResidueCharSign.resid_comm Ki Km W Wi _ hK hW (E m⁻¹ (by rw [map_inv, hm, inv_one]))
      rwa [inv_inv] at this)
    have hT : Ki * W = ν • 1 := by
      have := congrArg Matrix.transpose hν
      rwa [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one] at this
    have hWK : W = ν • Km := by
      calc W = Km * (Ki * W) := by rw [← Matrix.mul_assoc, hK', Matrix.one_mul]
        _ = ν • Km := by rw [hT, Matrix.mul_smul, Matrix.mul_one]
    have hWt : Wᵀ = W := by
      simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, hJh, Matrix.mul_assoc]
    have hKt : Kmᵀ = -Km := by
      show (J₀.val.map f)ᵀ = -(J₀.val.map f)
      rw [← Matrix.transpose_map, e2]
      ext i j; simp
    have hWW : W = -W := by
      calc W = Wᵀ := hWt.symm
        _ = ν • Kmᵀ := by rw [hWK, Matrix.transpose_smul]
        _ = -W := by rw [hKt, smul_neg, ← hWK]
    have h2 : (2 : kl p) • W = 0 := by
      rw [two_smul]; nth_rewrite 1 [hWW]; exact neg_add_cancel W
    have hW0 : W = 0 := (smul_eq_zero.1 h2).resolve_left (OddResidueCharSign.two_ne_kl hp2)
    have h10 : (1 : Matrix (Fin n) (Fin n) (kl p)) = 0 := by rw [← hW, hW0, Matrix.mul_zero]
    have := congrFun (congrFun h10 ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
  · have hd := congrArg Matrix.det e2
    rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hod.neg_one_pow, neg_one_mul] at hd
    have hdet : J₀.val.det * J₀⁻¹.val.det = 1 := by rw [← Matrix.det_mul, hJJ', Matrix.det_one]
    have h2 : (2 : Ol p) * J₀.val.det = 0 := by
      rw [two_mul]; nth_rewrite 1 [hd]; exact neg_add_cancel _
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact OddResidueCharSign.two_ne_zero_integers p h2
    · rw [h2, zero_mul] at hdet; exact zero_ne_one hdet

end PolarisationSignProof
end DeRhamReciprocity.MonodromyResidualImage.PolarisationMultiplierSign
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.PolarisationMultiplierSign

theorem polarisationMatrixSymmetric_holds : PolarisationMatrixSymmetric := PolarisationSignProof.polarisationMatrixSymmetric_proof

end DeRhamReciprocity.MonodromyResidualImage.PolarisationMultiplierSign

end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsLocalRing

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter
namespace RankOneResidualCharacter

theorem c1_mul {A : Type} [CommRing A] {θ : G → Aˣ} {H : Subgroup G} (h : IsHom H (PolarisedDeformation.c1 θ)) :
    ∀ a ∈ H, ∀ b ∈ H, θ (a * b) = θ a * θ b := fun a ha b hb => by
  have h1 := congrArg (fun m : GL (Fin 1) A => m.val 0 0) (h a ha b hb)
  apply Units.ext
  have h2 : ∀ g, (PolarisedDeformation.c1 θ g).val 0 0 = (θ g : A) := fun g => by simp [PolarisedDeformation.c1, TensorProductLifting.dg]
  have h3 : (PolarisedDeformation.c1 θ a * PolarisedDeformation.c1 θ b).val 0 0 = (θ a : A) * (θ b : A) := by
    show ((PolarisedDeformation.c1 θ a).val * (PolarisedDeformation.c1 θ b).val) 0 0 = _
    rw [Matrix.mul_apply]
    simp [h2]
  simp only [h2, h3] at h1
  simpa using h1

theorem red_c1 {q : ℕ} [Fact q.Prime] {θ : G → (Ol q)ˣ} {g : G} (h : red (PolarisedDeformation.c1 θ) g = 1) :
    residue (Ol q) (θ g : Ol q) = 1 := by
  have := congrArg (fun X : GL (Fin 1) (kl q) => X.val 0 0) h
  simpa [red, PolarisedDeformation.c1, TensorProductLifting.dg] using this

theorem residue_coe {q : ℕ} [Fact q.Prime] (w : Ol q) : DworkFamily.M.rs q (w : Ql q) = residue (Ol q) w := by
  unfold DworkFamily.M.rs
  rw [dif_pos w.2]

theorem res_inv {q : ℕ} [Fact q.Prime] (u : (Ol q)ˣ) :
    residue (Ol q) ((u⁻¹ : (Ol q)ˣ) : Ol q) * residue (Ol q) (u : Ol q) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

theorem res_eq_of_inv {q : ℕ} [Fact q.Prime] {u v : (Ol q)ˣ}
    (h : residue (Ol q) ((u⁻¹ : (Ol q)ˣ) : Ol q) = residue (Ol q) ((v⁻¹ : (Ol q)ˣ) : Ol q)) :
    residue (Ol q) (u : Ol q) = residue (Ol q) (v : Ol q) := by
  have e1 := res_inv u
  have e2 := res_inv v
  rw [h] at e1
  have hz : residue (Ol q) ((v⁻¹ : (Ol q)ˣ) : Ol q) ≠ 0 := fun e => by
    rw [e, zero_mul] at e2; exact zero_ne_one e2
  exact mul_left_cancel₀ hz (e1.trans e2.symm)

theorem residue_eq_of_residue_eq {q s : ℕ} [Fact q.Prime] {u v : Ol q} {x y : Ql q}
    (hu : (u : Ql q) = (-1) ^ s * x) (hv : (v : Ql q) = (-1) ^ s * y) (h : DworkFamily.M.rs q x = DworkFamily.M.rs q y) :
    residue (Ol q) u = residue (Ol q) v := by
  have sq : ((-1 : Ql q) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; simp
  have hx : x = (((-1) ^ s * u : Ol q) : Ql q) := by
    push_cast; rw [hu, ← mul_assoc, sq, one_mul]
  have hy : y = (((-1) ^ s * v : Ol q) : Ql q) := by
    push_cast; rw [hv, ← mul_assoc, sq, one_mul]
  rw [hx, hy, residue_coe, residue_coe, map_mul, map_mul] at h
  have sq' : (residue (Ol q) ((-1) ^ s)) * residue (Ol q) ((-1) ^ s) = 1 := by
    rw [← map_mul, ← mul_pow]; simp
  have := congrArg (fun t => residue (Ol q) ((-1) ^ s) * t) h
  simpa only [← mul_assoc, sq', one_mul] using this

end RankOneResidualCharacter
end DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsLocalRing

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter
namespace DegreeOnePrime

theorem deg1 {p N : ℕ} (hp : p.Prime) (hN : 0 < N) (B : Finset ℕ) {M : Fld} (fdM : FiniteDimensional ℚ M)
    (hle : cyc N ≤ M) {g : G} (hg : g ∈ Gal (cyc N)) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ AutomorphyLiftingStatement.Off B P ∧ (GaloisComparison.qq (cyc N) P).Prime ∧ (p : Zb) ∉ P ∧ (N : Zb) ∉ P ∧
      ∃ φ : G, IsFrob (cyc N) P φ ∧ φ⁻¹ * g ∈ Gal M := by
  let B' : Finset ℕ := B ∪ p.primeFactors ∪ N.primeFactors
  obtain ⟨P, hmax, hoff, hdec, -, φ, hφ, hg'⟩ := TotallyRealModularity.chebotarevDegreeOne_holds (cyc N) M hle fdM g hg B'
  have hpr : P.IsPrime := hmax.isPrime
  have hpP : (p : Zb) ∉ P := DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank.notMem_of_off hp.ne_zero hpr fun q hq =>
    hoff q (by simp only [B', Finset.mem_union]; tauto)
  have hNP : (N : Zb) ∉ P := DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank.notMem_of_off hN.ne' hpr fun q hq =>
    hoff q (by simp only [B', Finset.mem_union]; tauto)
  have hoffB : AutomorphyLiftingStatement.Off B P := fun q hq => hoff q (by simp only [B', Finset.mem_union]; tauto)
  have := hmax
  obtain ⟨q, hq, hqP⟩ := exists_prime_under P
  have fdN : FiniteDimensional ℚ (cyc N) := fd_cyc hN
  have := nf (cyc N)
  have := nf (⊥ : Fld)
  have e1 : GaloisComparison.qq (cyc N) P = GaloisComparison.qq ⊥ P := PolarisedDeformation.mh1.residueCard_eq_of_split₂ bot_le hmax fun x hx => hdec hx.1
  have e2 : GaloisComparison.qq ⊥ P = q := card_bot hq hmax hqP
  exact ⟨P, hmax, hoffB, by rw [e1, e2]; exact hq, hpP, hNP, φ, hφ, hg'⟩

end DegreeOnePrime

open RankOneResidualCharacter DegreeOnePrime in
theorem twGal_holds : TwGal := by
  intro p _ j J N s a a' B hN hpN hs ha ha' hc g hg
  have r := J.rep N s a hN hpN hs ha.1 ha.2
  have r' := J.rep N s a' hN hpN hs ha'.1 ha'.2
  have fdN : FiniteDimensional ℚ (cyc N) := fd_cyc hN
  obtain ⟨N1, f1, e1⟩ := AutomorphyLiftingStatement.exists_ker' fdN r
  obtain ⟨N2, f2, e2⟩ := AutomorphyLiftingStatement.exists_ker' fdN r'
  have := f1
  have := f2
  have := fdN
  have fdM : FiniteDimensional ℚ ((N1 ⊔ N2 ⊔ cyc N : Fld)) := inferInstance
  obtain ⟨P, hmax, hoff, hqp, hpP, hNP, φ, hφ, hx⟩ :=
    deg1 (Fact.out : p.Prime) hN B fdM le_sup_right hg
  have hx1 : φ⁻¹ * g ∈ Gal N1 :=
    IntermediateField.fixingSubgroup_antitone (le_sup_left.trans le_sup_left : N1 ≤ N1 ⊔ N2 ⊔ cyc N) hx
  have hx2 : φ⁻¹ * g ∈ Gal N2 :=
    IntermediateField.fixingSubgroup_antitone (le_sup_right.trans le_sup_left : N2 ≤ N1 ⊔ N2 ⊔ cyc N) hx
  have k1 := (e1 _).1 hx1
  have k2 := (e2 _).1 hx2
  have hφN : φ ∈ Gal (cyc N) := hφ.1
  have fr := J.frob N s a P φ hN hpN hs ha.1 ha.2 hmax hpP hNP hφ
  have fr' := J.frob N s a' P φ hN hpN hs ha'.1 ha'.2 hmax hpP hNP hφ
  have h0 := residue_eq_of_residue_eq fr fr' (hc P hmax hoff hqp hpP hNP)
  have hm := c1_mul r.1
  have hm' := c1_mul r'.1
  have i1 : J.th N s a φ⁻¹ = (J.th N s a φ)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← hm _ (inv_mem hφN) _ hφN, inv_mul_cancel]
    have := hm 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have i2 : J.th N s a' φ⁻¹ = (J.th N s a' φ)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← hm' _ (inv_mem hφN) _ hφN, inv_mul_cancel]
    have := hm' 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  rw [i1, i2] at h0
  have h1 := res_eq_of_inv h0
  have eg : g = φ * (φ⁻¹ * g) := by group
  rw [eg, hm _ hφN _ k1.1, hm' _ hφN _ k1.1, Units.val_mul, Units.val_mul, map_mul, map_mul,
    red_c1 k1.2, red_c1 k2.2, h1]

end DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums
namespace RootOfUnityReduction

theorem rs_primitiveRoot_ne_one {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) {e : ℕ} (eP : e.Prime) (pe : p ≠ e) {ζ : Qb}
    (hζ : IsPrimitiveRoot ζ e) : DworkFamily.M.rs p (j ζ) ≠ 1 := by
  intro h1
  have hi : DworkFamily.M.TwistedCountIntegrality.In j ζ := DworkFamily.M.TwistedCountIntegrality.in_of_int (DworkFamily.M.FiniteSubfieldCharSum.int_of_pow eP.pos hζ.pow_eq_one)
  have g := hζ.geom_sum_eq_zero eP.one_lt
  have := congrArg (fun x => DworkFamily.M.rs p (j x)) g
  rw [DworkFamily.M.TwistedCountIntegrality.residueMap_embedding_sum _ _ (fun i _ => hi.pow i), DworkFamily.M.TwistedCountIntegrality.residueMap_embedding_zero] at this
  simp only [DworkFamily.M.TwistedCountIntegrality.residueMap_embedding_pow hi, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  have hd := (CharP.cast_eq_zero_iff (kl p) p e).1 this
  exact pe ((Nat.prime_dvd_prime_iff_eq Fact.out eP).1 hd)


theorem intCast_sum_sub_one_mul_inv {e : ℕ} [Fact e.Prime] (S : Finset ℕ) (w : ℕ → ℕ) :
    (((∑ t ∈ S, ((w t : ℤ) - 1) * ((((t : ZMod e)⁻¹).val : ℕ) : ℤ) : ℤ)) : ZMod e) =
      ∑ t ∈ S, (w t : ZMod e) * (t : ZMod e)⁻¹ - ∑ t ∈ S, (t : ZMod e)⁻¹ := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ZMod.natCast_val, ZMod.cast_id', id]
  ring

theorem root_red : RootRed := by
  intro U p _ j J N s e a a' N0 pN s2 ha ha' eP eN e2 hres c hc
  haveI := Fact.mk eP
  haveI : NeZero (e : Qb) := ⟨by exact_mod_cast eP.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb e
  have pe : p ≠ e := fun h => pN (h ▸ eN)
  obtain ⟨w, hw, hth⟩ := U p j J N e ζ N0 pN eN hζ.pow_eq_one c hc
  have r := hres w hw
  have hjz : (j ζ) ^ e = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have mem : j ζ ∈ Ol p := DworkFamily.M.MonodromyTraceIdentity.mem_integers_of_pow_eq_one₂ eP.pos hjz
  have memi : (j ζ) ^ (e - 1) ∈ Ol p := pow_mem mem _
  have m1 : j ζ * (j ζ) ^ (e - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel eP.pos, hjz]
  let u : (Ol p)ˣ := ⟨⟨j ζ, mem⟩, ⟨(j ζ) ^ (e - 1), memi⟩, Subtype.ext m1, Subtype.ext (by rw [mul_comm] at m1; exact m1)⟩
  have key : ∀ n : ℤ, ((((u ^ n : (Ol p)ˣ) : Ol p) : Ql p)) = (j ζ) ^ n := fun n => by
    let φ : (Ol p)ˣ →* (Ql p)ˣ := Units.map (Ol p).subtype.toMonoidHom
    have := congrArg Units.val (map_zpow φ u n)
    rw [Units.val_zpow_eq_zpow_val] at this
    exact this
  have thu : ∀ (b : Fin s → ZMod N), DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.Adm b → J.th N s b w =
      u ^ (-(∑ t ∈ Cos N p c, ((DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.wt N s b (t : ZMod N) : ℤ) - 1) * (((t : ZMod e)⁻¹).val : ℤ))) :=
    fun b hb => Units.ext (Subtype.ext ((hth s b s2 hb).trans (key _).symm))
  let Z : (kl p)ˣ := Units.map (residue (Ol p)).toMonoidHom u
  have Zv : (Z : kl p) = DworkFamily.M.rs p (j ζ) := (DworkFamily.M.TwistedCountIntegrality.residueMap_eq_residue_mk mem).symm
  have Z1 : Z ≠ 1 := fun h => rs_primitiveRoot_ne_one j eP pe hζ (by rw [← Zv, h, Units.val_one])
  have ue : u ^ e = 1 := by
    have := key e
    rw [zpow_natCast, zpow_natCast, hjz] at this
    exact Units.ext (Subtype.ext (this.trans (by simp)))
  have Ze : Z ^ e = 1 := by rw [← map_pow, ue, map_one]
  have oZ : orderOf Z = e := orderOf_eq_prime Ze Z1
  have rZ : ∀ (b : Fin s → ZMod N), DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.Adm b → residue (Ol p) (J.th N s b w : Ol p) =
      ((Z ^ (-(∑ t ∈ Cos N p c, ((DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.wt N s b (t : ZMod N) : ℤ) - 1) * (((t : ZMod e)⁻¹).val : ℤ))) :
        (kl p)ˣ) : kl p) := fun b hb => by
    rw [thu b hb, ← map_zpow]
    rfl
  rw [rZ a ha, rZ a' ha'] at r
  have r2 := zpow_eq_zpow_iff_modEq.1 (Units.ext r)
  rw [oZ] at r2
  have r3 := (ZMod.intCast_eq_intCast_iff _ _ e).2 r2
  push_cast only [Int.cast_neg] at r3
  have r4 := neg_inj.1 r3
  rw [intCast_sum_sub_one_mul_inv, intCast_sum_sub_one_mul_inv] at r4
  unfold CosSum
  exact sub_left_inj.1 r4

end RootOfUnityReduction
end DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums

theorem rootRed_holds : RootRed := RootOfUnityReduction.root_red

theorem cosPart_holds : CosPart := PowerCosetPartition.cos_part

theorem of_unitEval (U : UnitEval) : DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.HeckeCharacterCongruentPhi := twistingHecke_of_unitEval_rootRed_cosPart U rootRed_holds cosPart_holds

end DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums

namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents

theorem cycEv_holds : CycEv := CyclotomicUnitEvaluation.cyc_ev

end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents

end
section

namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
namespace UnitEvaluationFromCyclotomic

theorem unitEval_of_cosetIsPrimeExponentSet_cycEv (hL : CosetIsPrimeExponentSet) (hC : CycEv) : DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums.UnitEval :=
  unitEval_of hL CyclotomicReciprocityExistence.rec_ex CyclotomicLocalArtin.loc_a hC

theorem unitEval_of_cyc (hC : CycEv) : DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums.UnitEval :=
  unitEval_of CyclotomicPrimeCosets.cosetIsPrimeExponentSet_holds CyclotomicReciprocityExistence.rec_ex CyclotomicLocalArtin.loc_a hC

end UnitEvaluationFromCyclotomic
end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents

namespace DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums

theorem unitEval_holds : UnitEval := DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents.UnitEvaluationFromCyclotomic.unitEval_of_cyc DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents.cycEv_holds

end DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums

end
