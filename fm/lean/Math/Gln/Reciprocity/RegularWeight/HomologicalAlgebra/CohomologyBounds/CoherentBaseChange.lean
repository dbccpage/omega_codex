import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Statement
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CoherentCohomologyBaseChange
open TensorProduct

theorem baseChange_exists_sum_smul {Λ Λ' N N' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] [AddCommGroup N] [Module Λ N]
    [AddCommGroup N'] [Module Λ' N'] [Module Λ N'] [IsScalarTower Λ Λ' N'] {u : N →ₗ[Λ] N'}
    (h : IsBaseChange Λ' u) (y : N') : ∃ (m : ℕ) (c : Fin m → Λ') (x : Fin m → N), y = ∑ i, c i • u (x i) := by
  refine CompatibilityTheory.IsBaseChange.inductionOn h y _ ?_ ?_ ?_ ?_
  · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  · intro x
    exact ⟨1, fun _ => 1, fun _ => x, by simp⟩
  · rintro s n ⟨m, c, x, rfl⟩
    exact ⟨m, fun i => s * c i, x, by simp [Finset.smul_sum, mul_smul]⟩
  · rintro n₁ n₂ ⟨m, c, x, rfl⟩ ⟨m', c', x', rfl⟩
    exact ⟨m + m', Fin.append c c', Fin.append x x', by simp [Fin.sum_univ_add]⟩

theorem flat_baseChange_equational_criterion {Λ Λ' N N' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] [AddCommGroup N] [Module Λ N]
    [AddCommGroup N'] [Module Λ' N'] [Module Λ N'] [IsScalarTower Λ Λ' N'] [Module.Flat Λ Λ'] {u : N →ₗ[Λ] N'}
    (h : IsBaseChange Λ' u) {m : ℕ} (c : Fin m → Λ') (x : Fin m → N) (hs : ∑ i, c i • u (x i) = 0) :
    ∃ (m' : ℕ) (A : Fin m → Fin m' → Λ) (d : Fin m' → Λ'),
      (∀ i, c i = ∑ l, algebraMap Λ Λ' (A i l) * d l) ∧ ∀ l, ∑ i, A i l • x i = 0 := by
  have h1 : (∑ i, c i ⊗ₜ[Λ] x i : Λ' ⊗[Λ] N) = 0 := by
    apply h.equiv.injective
    simp [map_sum, IsBaseChange.equiv_tmul, hs]
  have h2 : (∑ i, x i ⊗ₜ[Λ] c i : N ⊗[Λ] Λ') = 0 := by
    have := congrArg (TensorProduct.comm Λ Λ' N) h1
    simpa [map_sum] using this
  obtain ⟨k, a, y, hy, ha⟩ := vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective
    (hm := Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)) (hmn := h2)
  exact ⟨k, a, y, fun i => by rw [hy i]; simp only [Algebra.smul_def], ha⟩

theorem coh_ker {Λ B : Type} [CommRing Λ] [AddCommGroup B] [Module Λ B] [Module.Free Λ B] [Module.Finite Λ B]
    (hC : Coh Λ) {n : ℕ} (φ : (Fin n → Λ) →ₗ[Λ] B) : (LinearMap.ker φ).FG := by
  let e : B ≃ₗ[Λ] (Fin (Fintype.card (Module.Free.ChooseBasisIndex Λ B)) → Λ) :=
    (Module.Free.chooseBasis Λ B).equivFun.trans (LinearEquiv.funCongrLeft Λ Λ (Fintype.equivFin _).symm)
  have : LinearMap.ker φ = LinearMap.ker (e.toLinearMap ∘ₗ φ) := (LinearEquiv.ker_comp _ _).symm
  rw [this, ← Matrix.toLin'_toMatrix' (e.toLinearMap ∘ₗ φ), Matrix.toLin'_apply']
  exact hC _ _ _

theorem ker_fp {Λ B D : Type} [CommRing Λ] [AddCommGroup B] [Module Λ B] [Module.Free Λ B] [Module.Finite Λ B]
    [AddCommGroup D] [Module Λ D] [Module.Free Λ D] [Module.Finite Λ D] (hC : Coh Λ) (g : B →ₗ[Λ] D) :
    Module.FinitePresentation Λ (LinearMap.ker g) := by
  have hfg : (LinearMap.ker g).FG := by
    obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ B
    have h2 : LinearMap.ker g = (LinearMap.ker (g ∘ₗ π)).map π := by
      rw [LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective hπ]
    rw [h2]
    exact (coh_ker hC (g ∘ₗ π)).map _
  have : Module.Finite Λ (LinearMap.ker g) := Module.Finite.iff_fg.mpr hfg
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ (LinearMap.ker g)
  refine Module.finitePresentation_of_surjective π hπ ?_
  have : LinearMap.ker π = LinearMap.ker ((LinearMap.ker g).subtype ∘ₗ π) := by
    rw [LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot]
  rw [this]
  exact coh_ker hC _

theorem mk_eq_zero_iff {Λ A B D : Type} [CommRing Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    [AddCommGroup D] [Module Λ D] (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] D) (x : B) (hx : g x = 0) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : HqL f g) = 0 ↔ ∃ a, f a = x := by
  rw [Submodule.Quotient.mk_eq_zero]
  simp [Submodule.mem_comap, LinearMap.mem_range]

theorem mk_sum {Λ A B D : Type} [CommRing Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    [AddCommGroup D] [Module Λ D] (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] D) {m : ℕ} (c : Fin m → Λ) (v : Fin m → B)
    (hv : ∀ i, g (v i) = 0) (hs : g (∑ i, c i • v i) = 0) :
    ∑ i, c i • (Submodule.Quotient.mk ⟨v i, hv i⟩ : HqL f g) = Submodule.Quotient.mk ⟨∑ i, c i • v i, hs⟩ := by
  rw [show (⟨∑ i, c i • v i, hs⟩ : LinearMap.ker g) = ∑ i, c i • (⟨v i, hv i⟩ : LinearMap.ker g) from
    Subtype.ext (by simp)]
  simp only [← Submodule.mkQ_apply, map_sum, map_smul]

end CoherentCohomologyBaseChange
open CoherentCohomologyBaseChange

theorem hqFin : KerImFinite := by
  intro Λ A B D _ _ _ _ _ _ _ f g hB
  exact Finite.of_surjective _ (Submodule.mkQ_surjective _)

theorem kerImFinitePresentation_holds : KerImFinitePresentation := by
  intro Λ A B D _ _ _ _ _ _ _ f g hC hgf _ _ _ _ _ _
  have := ker_fp hC g
  refine Module.finitePresentation_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _) ?_
  rw [Submodule.ker_mkQ]
  have hf : ∀ a, f a ∈ LinearMap.ker g := fun a => LinearMap.mem_ker.2 (by
    rw [← LinearMap.comp_apply, hgf, LinearMap.zero_apply])
  have : (LinearMap.range f).comap (LinearMap.ker g).subtype = LinearMap.range (f.codRestrict (LinearMap.ker g) hf) := by
    ext x
    simp [Subtype.ext_iff]
  rw [this, LinearMap.range_eq_map]
  exact (Module.Finite.fg_top).map _

theorem hqLoc : KerImLocalization := by
  intro Λ A B D A' B' D' _ _ _ _ _ _ _ _ _ _ _ _ _ f g f' g' uA uB uD p β hA hB hD hgf hf hg hβ
  constructor
  · intro x hx
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    have hb' : g' (uB b) = 0 := by rw [hg, LinearMap.mem_ker.1 hb, map_zero]
    rw [Submodule.mkQ_apply, hβ b hb hb', mk_eq_zero_iff] at hx
    obtain ⟨a', ha'⟩ := hx
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hk⟩ := IsLocalizedModule.surj (Submonoid.powers p) uA a'
    have e1 : uB ((p ^ k) • b) = uB (f a) := by
      rw [map_smul, ← ha', ← hf, ← hk, Submonoid.smul_def, map_smul]
    obtain ⟨⟨_, j, rfl⟩, hj⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers p) e1
    refine ⟨j + k, ?_⟩
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul]
    have hb2 : g (p ^ (j + k) • b) = 0 := by rw [map_smul, LinearMap.mem_ker.1 hb, smul_zero]
    rw [show (p ^ (j + k) • (⟨b, hb⟩ : LinearMap.ker g)) = ⟨p ^ (j + k) • b, hb2⟩ from rfl, mk_eq_zero_iff]
    refine ⟨p ^ j • a, ?_⟩
    simp only [Submonoid.smul_def] at hj
    rw [map_smul, ← hj, pow_add, mul_smul]
  · intro y
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hk⟩ := IsLocalizedModule.surj (Submonoid.powers p) uB z
    simp only [Submonoid.smul_def] at hk
    have e1 : uD (g b) = uD 0 := by
      rw [← hg, ← hk, map_smul, LinearMap.mem_ker.1 hz, smul_zero, map_zero]
    obtain ⟨⟨_, j, rfl⟩, hj⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers p) e1
    simp only [Submonoid.smul_def, smul_zero] at hj
    have hb : g (p ^ j • b) = 0 := by rw [map_smul, hj]
    have hb' : g' (uB (p ^ j • b)) = 0 := by rw [hg, hb, map_zero]
    refine ⟨j + k, Submodule.Quotient.mk ⟨p ^ j • b, hb⟩, ?_⟩
    rw [hβ _ hb hb', Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    simp only [SetLike.val_smul, map_smul]
    rw [← hk, pow_add, mul_smul]

theorem kerImFlatBaseChange_holds : KerImFlatBaseChange := by
  intro Λ Λ' A B D A' B' D' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g f' g' uA uB uD β hfl hA hB hD hgf hf hg hβ
  constructor
  · intro y
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨m, c, x, rfl⟩ := baseChange_exists_sum_smul hB z
    have h0 : ∑ i, c i • uD (g (x i)) = 0 := by
      rw [← LinearMap.mem_ker.1 hz]
      simp [map_sum, hg]
    obtain ⟨m', A0, d, hc, hA0⟩ := flat_baseChange_equational_criterion hD c (fun i => g (x i)) h0
    have hxl : ∀ l, g (∑ i, A0 i l • x i) = 0 := fun l => by simpa [map_sum] using hA0 l
    have hxl' : ∀ l, g' (uB (∑ i, A0 i l • x i)) = 0 := fun l => by rw [hg, hxl l, map_zero]
    refine ⟨m', d, fun l => Submodule.Quotient.mk ⟨∑ i, A0 i l • x i, hxl l⟩, ?_⟩
    simp only [hβ _ (hxl _) (hxl' _)]
    have hs : g' (∑ l, d l • uB (∑ i, A0 i l • x i)) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun l _ => by rw [map_smul, hxl', smul_zero]
    rw [mk_sum f' g' d _ hxl' hs, Submodule.mkQ_apply]
    congr 1
    apply Subtype.ext
    simp only [hc, Finset.sum_smul, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, mul_smul, algebraMap_smul]
  · intro m c x hsum
    have hl : ∀ i, ∃ b : LinearMap.ker g, Submodule.Quotient.mk b = x i :=
      fun i => Submodule.Quotient.mk_surjective _ (x i)
    choose b hbx using hl
    obtain rfl : x = fun i => Submodule.Quotient.mk (b i) := funext fun i => (hbx i).symm
    have hb : ∀ i, g (b i : B) = 0 := fun i => (b i).2
    have hb' : ∀ i, g' (uB (b i)) = 0 := fun i => by rw [hg, hb i, map_zero]
    have hβ' : ∀ i, β (Submodule.Quotient.mk (b i)) = Submodule.Quotient.mk ⟨uB (b i), hb' i⟩ :=
      fun i => hβ _ (hb i) (hb' i)
    have hs : g' (∑ i, c i • uB (b i)) = 0 := by simp [map_sum, hb']
    simp only [hβ'] at hsum
    rw [mk_sum f' g' c _ hb' hs, mk_eq_zero_iff] at hsum
    obtain ⟨a', ha'⟩ := hsum
    obtain ⟨K, e, a, rfl⟩ := baseChange_exists_sum_smul hA a'
    simp only [map_sum, map_smul, hf] at ha'
    have h0 : ∑ j, Fin.append c (fun k => -e k) j • uB (Fin.append (fun i => (b i : B)) (fun k => f (a k)) j) = 0 := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib, ha']
      abel
    obtain ⟨m', A0, d, hc, hA0⟩ := flat_baseChange_equational_criterion hB _ _ h0
    refine ⟨m', fun i l => A0 (Fin.castAdd K i) l, d, fun i => by simpa using hc (Fin.castAdd K i), fun l => ?_⟩
    have hl := hA0 l
    rw [Fin.sum_univ_add] at hl
    simp only [Fin.append_left, Fin.append_right] at hl
    have hsl : g (∑ i, A0 (Fin.castAdd K i) l • (b i : B)) = 0 := by simp [map_sum, hb]
    rw [mk_sum f g _ _ hb hsl, mk_eq_zero_iff]
    refine ⟨-∑ k, A0 (Fin.natAdd m k) l • a k, ?_⟩
    simp only [map_neg, map_sum, map_smul]
    rw [neg_eq_iff_add_eq_zero, add_comm, hl]

end IntegralDuality
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace IntegralDuality
namespace ChineseRemainderSelfAdjointElement

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]

theorem norm_toV_le {v : Pl F} {a b : F} (h : v.valuation F a ≤ v.valuation F b) :
    ‖AdelicSymplecticBasics.toV v a‖ ≤ ‖AdelicSymplecticBasics.toV v b‖ := by
  have e : ∀ x : F, ‖AdelicSymplecticBasics.toV v x‖ = HeightOneSpectrum.adicAbv F v x := fun x =>
    FinitePlace.norm_embedding (v := v) x
  rw [e, e, HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.adicAbv_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone h

theorem val_le_of_mem (v : Pl F) {a x : 𝓞 F} (hx : x ≠ 0)
    (h : a ∈ v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {x})) :
    v.valuation F (algebraMap (𝓞 F) F a) ≤ v.valuation F (algebraMap (𝓞 F) F x) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity hx]
  exact (v.intValuation_le_pow_iff_mem a _).2 h

theorem placesOver_finite₄ (p : ℕ) [hp : Fact p.Prime] : (UnitaryTraceFormula.ovP F p).Finite := by
  have h0 : Ideal.span {(p : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.out.ne_zero
  refine (Ideal.finite_factors h0).subset fun v hv => ?_
  exact (Ideal.dvd_span_singleton).2 hv

theorem conjugatePlace_mem_placesOver {p : ℕ} {v : Pl F} (h : v ∈ UnitaryTraceFormula.ovP F p) : cP v ∈ UnitaryTraceFormula.ovP F p := by
  change IsCMField.ringOfIntegersComplexConj F (p : 𝓞 F) ∈ v.asIdeal
  rwa [map_natCast]

theorem exists_y (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (w : Pl F) :
    ∃ y : 𝓞 F, ∀ v ∈ UnitaryTraceFormula.ovP F p, v.valuation F (algebraMap (𝓞 F) F (y - if v = w then 1 else 0)) ≤
      v.valuation F (algebraMap (𝓞 F) F ((p : 𝓞 F) ^ k)) := by
  classical
  have hx : ((p : 𝓞 F) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := (placesOver_finite₄ (F := F) p).toFinset)
    (fun v : Pl F => v.asIdeal) (fun v => multiplicity v.asIdeal (Ideal.span {(p : 𝓞 F) ^ k}))
    (fun v _ => Ideal.prime_of_isPrime v.ne_bot v.isPrime)
    (fun i _ j _ hij h => hij (HeightOneSpectrum.ext h)) (fun v => if v.1 = w then 1 else 0)
  refine ⟨y, fun v hv => val_le_of_mem v hx ?_⟩
  exact hy v ((placesOver_finite₄ p).mem_toFinset.2 hv)

theorem exists_selfAdjoint_chineseRemainder_elem (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (w : Pl F) (hw : w ∈ UnitaryTraceFormula.ovP F p) (hc : cP w ≠ w) :
    ∃ e : F, (∀ v : Pl F, v.valuation F e ≤ 1) ∧ star e = e ∧ ‖AdelicSymplecticBasics.toV w e - 1‖ ≤ ‖(p : Fv F w)‖ ^ k ∧
      ∀ v ∈ UnitaryTraceFormula.ovP F p, v ≠ w → v ≠ cP w → ‖AdelicSymplecticBasics.toV v e‖ ≤ ‖(p : Fv F v)‖ ^ k := by
  obtain ⟨y, hy⟩ := exists_y (F := F) p k w
  set σ := IsCMField.ringOfIntegersComplexConj F
  have hσ : ∀ z : 𝓞 F, algebraMap (𝓞 F) F (σ z) = IsCMField.complexConj F (algebraMap (𝓞 F) F z) :=
    fun z => rfl
  have hP : ∀ v : Pl F, ‖(p : Fv F v)‖ ^ k = ‖AdelicSymplecticBasics.toV v (algebraMap (𝓞 F) F ((p : 𝓞 F) ^ k))‖ := fun v => by
    rw [map_pow, map_pow, map_natCast, map_natCast, norm_pow]
  have hc' : ∀ (v : Pl F) (z : 𝓞 F), v.valuation F (algebraMap _ F (σ z)) =
      (cP v).valuation F (algebraMap _ F z) := fun v z => by
    rw [hσ]; exact AutomorphyLiftingStatement.val_cPl v _
  have hpk : ∀ v : Pl F, (cP v).valuation F (algebraMap (𝓞 F) F ((p : 𝓞 F) ^ k)) =
      v.valuation F (algebraMap (𝓞 F) F ((p : 𝓞 F) ^ k)) := by
    intro v; rw [← hc', map_pow σ, map_natCast]
  have y0 : ∀ v ∈ UnitaryTraceFormula.ovP F p, v ≠ w → v.valuation F (algebraMap _ F y) ≤
      v.valuation F (algebraMap (𝓞 F) F ((p : 𝓞 F) ^ k)) := fun v hv hvw => by
    simpa [hvw] using hy v hv
  have y1 : w.valuation F (algebraMap _ F (y - 1)) ≤ w.valuation F (algebraMap (𝓞 F) F ((p : 𝓞 F) ^ k)) := by
    simpa using hy w hw
  refine ⟨algebraMap _ F (y + σ y), fun v => ?_, ?_, ?_, fun v hv hvw hvc => ?_⟩
  · rw [HeightOneSpectrum.valuation_of_algebraMap]; exact v.intValuation_le_one _
  · change IsCMField.complexConj F _ = _
    rw [map_add, map_add, hσ, IsCMField.complexConj_apply_apply, add_comm]
  · rw [hP, ← map_one (AdelicSymplecticBasics.toV w), ← map_sub]
    apply norm_toV_le
    have e1 : algebraMap (𝓞 F) F (y + σ y) - 1 = algebraMap _ F (y - 1) + algebraMap _ F (σ y) := by
      rw [map_add, map_sub, map_one]; ring
    rw [e1]
    refine Valuation.map_add_le _ y1 ?_
    rw [hc', ← hpk w]
    exact y0 _ (conjugatePlace_mem_placesOver hw) hc
  · rw [hP]; apply norm_toV_le
    rw [map_add]
    refine Valuation.map_add_le _ (y0 v hv hvw) ?_
    rw [hc', ← hpk v]
    exact y0 _ (conjugatePlace_mem_placesOver hv) (fun h => hvc (by rw [← h]; exact (AutomorphyLiftingStatement.cPl_cPl (E := F) v).symm))

end ChineseRemainderSelfAdjointElement
end IntegralDuality
end
end
