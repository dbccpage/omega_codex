import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FrobeniusCongruences.InverseCyclotomicCharacter
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.DegreeOneFrobenius
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.GramSpanning
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.ProductInductionLaws
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.Approximation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.GeneralLemmas
section
open CharactersWithLocalConditions Filter Topology Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open scoped Matrix Classical Pointwise
noncomputable section
namespace NonPolarizableAndCovers.ChebotarevSeparatedEigenvalues
open NonPolarizableAndCovers.InverseCyclotomicCharacterUnit

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {L : Fld} [NumberField L]

theorem exists_prime_mem_asIdeal₂ (w : Pl L) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 L) ∈ w.asIdeal := by
  have hm : (w.asIdeal.comap (algebraMap ℤ (𝓞 L))).IsPrime := Ideal.comap_isPrime _ _
  have hne : w.asIdeal.comap (algebraMap ℤ (𝓞 L)) ≠ ⊥ := by
    intro h
    have hN : ((Ideal.absNorm w.asIdeal : ℕ) : ℤ) ∈ w.asIdeal.comap (algebraMap ℤ (𝓞 L)) := by
      rw [Ideal.mem_comap]; simpa using Ideal.absNorm_mem w.asIdeal
    rw [h, Ideal.mem_bot] at hN
    have h0 : Ideal.absNorm w.asIdeal = 0 := by exact_mod_cast hN
    have := NormFunctor.IrreducibleSpanTraces.one_lt_norm w
    omega
  obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm).resolve_left hne
  refine ⟨p, hp, ?_⟩
  have : (p : ℤ) ∈ w.asIdeal.comap (algebraMap ℤ (𝓞 L)) := e ▸ Ideal.mem_span_singleton_self _
  simpa [Ideal.mem_comap] using this

theorem frob_ex (S : Finset (Pl L)) (l : ℕ) (hl : l.Prime) :
    ∃ (P : Ideal Zb) (p : ℕ) (φ : G), P.IsMaximal ∧ p.Prime ∧ (p : Zb) ∈ P ∧ (l : Zb) ∉ P ∧ IsFrob ⊥ P φ ∧
      (∀ σ : G, σ * φ * σ⁻¹ ∈ Gal L) ∧ ∀ w ∈ S, ∀ σ : G, ¬ TameTaylorWilesSystems.Ov w (σ • P) := by
  have : FiniteDimensional ℚ L := inferInstance
  set N := IntermediateField.normalClosure ℚ L Qb
  have hN : IsGaloisOverRat₂ N := fun g h hh => FramedDeformation.NormalClosureDensity.conj_mem_gal_normalClosure₃ L g h hh
  have hNL : ∀ g ∈ Gal N, g ∈ Gal L := fun g hg => by
    unfold CharactersWithLocalConditions.Gal at hg ⊢
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    exact fun x hx => hg x (IntermediateField.le_normalClosure L hx)
  set B : Finset ℕ := insert l (S.image fun w => (exists_prime_mem_asIdeal₂ w).choose)
  have hB : ∀ p ∈ B, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hl
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
      exact (exists_prime_mem_asIdeal₂ w).choose_spec.1
  obtain ⟨P, hP, hPB, φ, hφ, hφN⟩ := ChangeOfWeight.ChebotarevDegreeOneFrobenius.cheb_one N inferInstance hN B hB
  obtain ⟨p, hp, hpP⟩ := DeRhamReciprocity.F.IwahoriDiamondInterpolation.IwahoriGaloisOrbit.exP hP
  refine ⟨P, p, φ, hP, hp, hpP, hPB l (Finset.mem_insert_self _ _), hφ, fun σ => hNL _ (hN σ φ hφN), ?_⟩
  intro w hw σ hov
  have h1 : (((exists_prime_mem_asIdeal₂ w).choose : ℕ) : 𝓞 L) ∈ (σ • P).under (𝓞 L) := by
    rw [hov.2]; exact (exists_prime_mem_asIdeal₂ w).choose_spec.2
  have h2 : (((exists_prime_mem_asIdeal₂ w).choose : ℕ) : Zb) ∈ σ • P := by
    have : algebraMap (𝓞 L) Zb (((exists_prime_mem_asIdeal₂ w).choose : ℕ) : 𝓞 L) ∈ σ • P := h1
    simpa using this
  exact hPB _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw))
    (DeRhamReciprocity.F.IwahoriDiamondInterpolation.IwahoriGaloisOrbit.nat_mem_smul.1 h2)

theorem root_HP {w : Pl L} {s : Multiset ℂ} {z : ℂ} (h : (UnitaryTraceFormula.NormalizedHeckePolynomial m w s).IsRoot z) :
    ∃ α ∈ s, z = (SymplecticTransfer.qv w : ℂ) ^ (((m : ℂ) - 1) / 2) * α := by
  have e : UnitaryTraceFormula.NormalizedHeckePolynomial m w s = ((s.map ((SymplecticTransfer.qv w : ℂ) ^ (((m : ℂ) - 1) / 2) * ·)).map fun a => X - C a).prod := by
    rw [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_map]; rfl
  have hne : UnitaryTraceFormula.NormalizedHeckePolynomial m w s ≠ 0 := by
    rw [e]; exact (Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).ne_zero
  have hr : z ∈ (UnitaryTraceFormula.NormalizedHeckePolynomial m w s).roots := (Polynomial.mem_roots hne).2 h
  rw [e, Polynomial.roots_multiset_prod_X_sub_C, Multiset.mem_map] at hr
  obtain ⟨α, hα, e2⟩ := hr
  exact ⟨α, hα, e2.symm⟩

theorem eig_norm (ι : Ql l ≃+* ℂ) {r : Rep m (Ol l)} {w : Pl L} {s : Multiset ℂ} {P : Ideal Zb} {φ : G}
    (hF : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P r (UnitaryTraceFormula.NormalizedHeckePolynomial m w s)) (hφ : IsFrob L P φ) {c : ℝ} (hs : ∀ z ∈ s, ‖z‖ = c) :
    ∀ x ∈ Classicality.eig (gen r φ⁻¹).val, ‖ι x‖ = ‖(SymplecticTransfer.qv w : ℂ) ^ (((m : ℂ) - 1) / 2)‖ * c := by
  intro x hx
  have h1 : (gen r φ⁻¹).val.charpoly.IsRoot x := Polynomial.isRoot_of_mem_roots hx
  have h2 : ((gen r φ⁻¹).val.charpoly.map ι.toRingHom).IsRoot (ι x) := Polynomial.IsRoot.map h1
  rw [hF.2 φ hφ] at h2
  obtain ⟨α, hα, e⟩ := root_HP h2
  rw [e, norm_mul, hs α hα]

theorem sepEig (ι : Ql l ≃+* ℂ) {r : Rep m (Ol l)} {w : Pl L} {s : Multiset ℂ} {P : Ideal Zb} {φ : G}
    (hF : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P r (UnitaryTraceFormula.NormalizedHeckePolynomial m w s)) (hφ : IsFrob L P φ) {c : ℝ} (hc : 0 < c) (hs : ∀ z ∈ s, ‖z‖ = c)
    {t : Ql l} (ht : ‖ι t‖ ≠ 1) :
    ∀ x ∈ Classicality.eig (gen r φ⁻¹).val, ∀ y ∈ Classicality.eig (gen r φ⁻¹).val, x ≠ t * y := by
  intro x hx y hy hxy
  have hq : ‖(SymplecticTransfer.qv w : ℂ) ^ (((m : ℂ) - 1) / 2)‖ ≠ 0 :=
    norm_ne_zero_iff.2 fun h0 => (show (SymplecticTransfer.qv w : ℂ) ≠ 0 by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne')
      ((Complex.cpow_eq_zero_iff _ _).1 h0).1
  have ex := eig_norm ι hF hφ hs x hx
  have ey := eig_norm ι hF hφ hs y hy
  rw [hxy, map_mul, norm_mul, ey] at ex
  have hd : ‖(SymplecticTransfer.qv w : ℂ) ^ (((m : ℂ) - 1) / 2)‖ * c ≠ 0 := mul_ne_zero hq hc.ne'
  exact ht (by
    have := congrArg (· / (‖(SymplecticTransfer.qv w : ℂ) ^ (((m : ℂ) - 1) / 2)‖ * c)) ex
    rw [mul_div_assoc, div_self hd, mul_one] at this
    exact this)

end NonPolarizableAndCovers.ChebotarevSeparatedEigenvalues
end
end
section
open CharactersWithLocalConditions Filter Topology NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open scoped Matrix Classical Pointwise
noncomputable section
namespace NonPolarizableAndCovers.SplitInverseFrobenius
open NonPolarizableAndCovers.InverseCyclotomicCharacterUnit NonPolarizableAndCovers.ChebotarevSeparatedEigenvalues

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {L : Fld} [NumberField L]

theorem g0_ex (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) (S : Finset (Pl L)) (sat : Pl L → Multiset ℂ)
    (hF : ∀ w ∉ S, ∀ v : UnitarySimilitudeShimura.Over L w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial m w (sat w)))
    (hpure : ∀ w ∉ S, ∃ c > 0, ∀ z ∈ sat w, ‖z‖ = c) :
    ∃ (g₀ : G) (p : ℕ), p.Prime ∧ ((invCyclotomicUnit l g₀ : Ol l) : Ql l) = p ∧ (∀ σ : G, σ * g₀ * σ⁻¹ ∈ Gal L) ∧
      ∀ σ : G, ∀ x ∈ Classicality.eig (gen r (σ * g₀ * σ⁻¹)).val, ∀ y ∈ Classicality.eig (gen r (σ * g₀ * σ⁻¹)).val,
        x ≠ (p : Ql l) * y := by
  obtain ⟨P, p, φ, hP, hp, hpP, hlP, hφ, hconj, hS⟩ := frob_ex S l (Fact.out)
  refine ⟨φ⁻¹, p, hp, ?_, fun σ => ?_, fun σ => ?_⟩
  · rw [invCyclotomicUnit_val, ChangeOfWeight.CyclotomicFrobeniusPurity.eps_inv_frob hp hpP hP hlP hφ, inv_inv]
  · rw [show σ * φ⁻¹ * σ⁻¹ = (σ * φ * σ⁻¹)⁻¹ by group]; exact (Gal L).inv_mem (hconj σ)
  · rw [show σ * φ⁻¹ * σ⁻¹ = (σ * φ * σ⁻¹)⁻¹ by group]
    obtain ⟨hF', -, hM, -⟩ := ChangeOfWeight.ChebotarevDegreeOneFrobenius.frob_conj L hp hpP hP hφ σ (hconj σ)
    obtain ⟨w, hw⟩ := FramedDeformation.PlaceInertiaFrobeniusLemmas.exists_place_liesUnder L _ hM
    have hwS : w ∉ S := fun h => hS w h σ hw
    obtain ⟨c, hc, hs⟩ := hpure w hwS
    refine sepEig ι (hF w hwS ⟨σ • P, hM, hw.2.symm⟩) hF' hc hs ?_
    rw [map_natCast, Complex.norm_natCast]
    exact_mod_cast hp.one_lt.ne'

theorem norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  have h1 : ((l : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [h1, norm_algebraMap']; exact Padic.norm_p_lt_one

theorem c_ex (x : Ql l) (hx : ∀ i : ℕ, 0 < i → x ^ i ≠ 1) (K : ℕ) :
    ∃ c : ℕ, ∀ e, 0 < e → e ≤ K → ‖(l : Ql l)‖ ^ (c + 1) < ‖x ^ (2 * e) - 1‖ := by
  have h : ∀ e ∈ Finset.range (K + 1), ∀ᶠ c : ℕ in atTop, 0 < e → ‖(l : Ql l)‖ ^ (c + 1) < ‖x ^ (2 * e) - 1‖ := by
    intro e _
    by_cases he : 0 < e
    · have hne : x ^ (2 * e) - 1 ≠ 0 := sub_ne_zero.2 (hx _ (by omega))
      have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (l : Ql l)) norm_l_lt
      exact ((t.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (norm_pos_iff.2 hne))).mono fun c hc _ => hc
    · exact Eventually.of_forall fun c h => absurd h he
  obtain ⟨c, hc⟩ := ((Finset.eventually_all _).2 h).exists
  exact ⟨c, fun e he heK => hc e (Finset.mem_range.2 (by omega)) he⟩

theorem pow_ne_one {p : ℕ} (hp : p.Prime) (i : ℕ) (hi : 0 < i) : ((p : Ql l)) ^ i ≠ 1 := by
  rw [← Nat.cast_pow]
  intro h
  have : p ^ i = 1 := by exact_mod_cast h
  exact (Nat.one_lt_pow hi.ne' hp.one_lt).ne' this

end NonPolarizableAndCovers.SplitInverseFrobenius
end
end
