import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.AverageBounds
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.CoefficientDescent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Periods.Reindexing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter PhiModuleTheory.T

namespace PhiModuleTheory.Y
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SectionOpenSubgroupLemmas

theorem xi_dvd_t (A : Type) [CommRing A] [Algebra ℤ_[p] A] : xiD p A ∣ jD p A (W.tD p) := by
  rw [← G.jD_xB_eq_xiD]
  exact map_dvd _ (W.tBdRPlus_associated_xi (p := p)).symm.dvd

theorem open_sub {s : Set (Γ p)} (hs : s ∈ 𝓝 (1 : Γ p)) :
    ∃ N : Subgroup (Γ p), IsOpen (N : Set (Γ p)) ∧ (N : Set (Γ p)) ⊆ s := by
  obtain ⟨K, hK, h⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) s).1 hs
  exact ⟨K.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen K, h⟩

theorem eq_of_dvd {B : Type} [CommRing B] {t : B} (hc : IsAdicComplete (Ideal.span {t}) B) {x : B}
    (h : ∀ κ, t ^ κ ∣ x) : x = 0 := by
  refine IsHausdorff.haus hc.toIsHausdorff x fun κ => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h κ

section
variable {B : Type} [CommRing B] [TopologicalSpace B] {Λ : Type} [NormedCommRing Λ]
  [NormedAlgebra ℂ_[p] Λ] {σ : Γ p → Λ →+* Λ} {τ : Γ p → B →+* B} {θ : B →+* Λ} {t : B}
  {j : Qp p →+* B} {ℓ : Λ → B}

theorem ell_val (D : IsAdicThickening B σ τ θ t j ℓ) (y : Λ) (hy : Fxd σ ⊤ y) (b : B)
    (hb : ∀ g, τ g b = b) (hθ : θ b = y) : ℓ y = b := by
  have h := D.sec ⊤ isOpen_univ y hy
  exact sub_eq_zero.1 (D.uq ⊤ isOpen_univ _ (fun g _ => by rw [map_sub, h.2 g trivial, hb])
    (by rw [map_sub, h.1, hθ, sub_self]))

theorem ell_zero (D : IsAdicThickening B σ τ θ t j ℓ) : ℓ 0 = 0 :=
  ell_val D 0 (fun _ _ => map_zero _) 0 (fun _ => map_zero _) (map_zero _)

theorem ell_one (D : IsAdicThickening B σ τ θ t j ℓ) : ℓ 1 = 1 :=
  ell_val D 1 (fun _ _ => map_one _) 1 (fun _ => map_one _) (map_one _)
end

end SectionOpenSubgroupLemmas
end
end PhiModuleTheory.Y
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter PhiModuleTheory.T

namespace PhiModuleTheory.Y
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SectionRationality

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)] {Λ : Type}
  [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {σ : Γ p → Λ →+* Λ} {θ : BdRPlusWithCoefficients p A →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}

theorem rationalElement_ell_of_fixed (dif : IsAdicThickening (BdRPlusWithCoefficients p A) σ (gD A) θ (jD p A (W.tD p)) ((jD p A).comp (G.fD p)) ℓ)
    (gfix : ∀ g a, gD A g (coeffAinfToBdRPlus p A (aR p A a)) = coeffAinfToBdRPlus p A (aR p A a))
    (top : ∀ y, Fxd σ ⊤ y → ∃ (k : ℕ) (a : A), (p : Λ) ^ k * y = θ (coeffAinfToBdRPlus p A (aR p A a)))
    {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {d : ℕ} {k : Fin d → Qp p}
    {π : Fin d → Λ → Λ} (hk : ∀ l, ∀ g ∈ U, g (k l) = k l)
    (hπ : ∀ x, Fxd σ U x → (∀ l, Fxd σ ⊤ (π l x)) ∧ x = ∑ l, ((k l : Qp p) : ℂ_[p]) • π l x)
    {K : PadicCoeffField p} (hK : ∀ l, k l ∈ K) {y : Λ} (hy : Fxd σ U y) : PeriodModule.IsRationalOverField K (ℓ y) := by
  obtain ⟨h1, h2⟩ := hπ y hy
  choose e a ha using fun l => top _ (h1 l)
  set c := ∑ l, e l with hc
  have hle : ∀ l, e l ≤ c := fun l =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  refine ⟨d, c, k, fun l => (p : A) ^ (c - e l) * a l, hK, ?_⟩
  have hθ : ∀ l, θ (coeffAinfToBdRPlus p A (aR p A ((p : A) ^ (c - e l) * a l))) = (p : Λ) ^ c * π l y := fun l => by
    rw [map_mul, map_mul, map_mul, ← ha l, map_pow, map_pow, map_pow, map_natCast, map_natCast,
      map_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle l)]
  have hj : ∀ l, ∀ g ∈ U, gD A g (jD p A (G.fD p (k l))) = jD p A (G.fD p (k l)) := fun l g hg => by
    have := dif.τj g (k l)
    simp only [RingHom.comp_apply] at this
    rw [this, hk l g hg]
  have hs := dif.sec U hU y hy
  apply sub_eq_zero.1
  refine dif.uq U hU _ (fun g hg => ?_) ?_
  · simp only [map_sub, map_mul, map_pow, map_natCast, map_sum, hs.2 g hg, gfix, hj _ g hg]
  · have hj0 : ∀ l, θ (jD p A (G.fD p (k l))) = algebraMap ℂ_[p] Λ (k l : ℂ_[p]) := fun l => by
      have := dif.θj (k l)
      simpa only [RingHom.comp_apply] using this
    have e1 : (p : Λ) ^ c * y = ∑ l, algebraMap ℂ_[p] Λ (k l : ℂ_[p]) * ((p : Λ) ^ c * π l y) := by
      conv_lhs => rw [h2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def]
      ring
    rw [map_sub, map_mul, map_pow, map_natCast, hs.1, map_sum, e1, sub_eq_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hj0, hθ]

end SectionRationality
end
end PhiModuleTheory.Y
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries PhiModuleTheory.T

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.Y
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SmallNeighbourhoodNorms
open FamilyPointFixedElements SectionOpenSubgroupLemmas SectionRationality

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ} {n : ℕ} {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}

theorem one_sum (F : Fam σ θ ℓ ρ U γ M V Y) (i k : Fin n) (κ : ℕ) :
    ∑ j ∈ Finset.range (κ + 1), ℓ (coeff j ((1 : Matrix (Fin n) (Fin n) Λ⟦X⟧) i k)) *
      jD p A (W.tD p) ^ j = (1 : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) i k := by
  rw [Finset.sum_range_succ']
  rcases eq_or_ne i k with rfl | hik
  · simp [PowerSeries.coeff_one, ell_zero F.dif, ell_one F.dif]
  · simp [Matrix.one_apply_ne hik, ell_zero F.dif]

theorem inf_one (F : Fam σ θ ℓ ρ U γ M V Y) {g : Γ p} (hg : g ∈ U) (hc : chi g = 1) : V g = 1 := by
  have hgi : g ∈ CyclotomicKernelSubgroup₃ U := Subgroup.mem_iInf.2 fun m => Subgroup.mem_inf.2 ⟨hg, by
    change ‖chi g - 1‖ ≤ _
    rw [hc, sub_self, norm_zero]
    positivity⟩
  have hY : Y g = 1 := F.psc.inf g hgi
  ext i k
  apply sub_eq_zero.1
  refine eq_of_dvd F.dif.cpl fun κ => ?_
  have h := F.ex g hg i k (κ + 1)
  rw [hY, one_sum F i k κ] at h
  exact (pow_dvd_pow _ (Nat.le_succ κ)).trans h

theorem rationalPolynomial_rep_entry (F : Fam σ θ ℓ ρ U γ M V Y)
    (gfix : ∀ g a, gD A g (coeffAinfToBdRPlus p A (aR p A a)) = coeffAinfToBdRPlus p A (aR p A a))
    (top : ∀ y, Fxd σ ⊤ y → ∃ (k : ℕ) (a : A), (p : Λ) ^ k * y = θ (coeffAinfToBdRPlus p A (aR p A a)))
    {d : ℕ} {kk : Fin d → Qp p} {π : Fin d → Λ → Λ} (hk : ∀ l, ∀ g ∈ U, g (kk l) = kk l)
    (hπ : ∀ x, Fxd σ U x → (∀ l, Fxd σ ⊤ (π l x)) ∧ x = ∑ l, ((kk l : Qp p) : ℂ_[p]) • π l x)
    {K : PadicCoeffField p} (hK : ∀ l, kk l ∈ K) {g : Γ p} (hg : g ∈ U) (i k : Fin n) : PeriodModule.IsRationalSeriesInT K (V g i k) :=
  fun N => ⟨fun j => ℓ (coeff j (Y g i k)),
    fun j => rationalElement_ell_of_fixed F.dif gfix top F.psc.op hk hπ hK (F.fx g hg j i k),
    (pow_dvd_pow_of_dvd (xi_dvd_t A) N).trans (F.ex g hg i k N)⟩

theorem norm_p_padicComplex₃ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have : ‖((p : Qp p) : ℂ_[p])‖ = ‖(p : Qp p)‖ := PadicComplex.norm_extends p _
  rw [← ClearingDenominatorsNorm.algClosure_norm_prime, ← this]
  simp

theorem small_rep_sub_one_of_norm_coeff_zero_le (F : Fam σ θ ℓ ρ U γ M V Y) (hb : ∀ y : Λ, ‖y‖ ≤ 1 ↔ ∃ r, y = θ (coeffAinfToBdRPlus p A r))
    {g : Γ p} (hg : g ∈ U) (i k : Fin n) (c : ℕ)
    (hn : ‖coeff 0 (Y g i k) - coeff 0 ((1 : Matrix (Fin n) (Fin n) Λ⟦X⟧) i k)‖ ≤ (p : ℝ) ^ (-c : ℤ)) :
    IsSmallInDeRham p A 1 c ((V g - 1) i k) := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (0 : ℝ) < (p : ℝ) ^ c := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [_root_.zpow_neg, zpow_natCast] at hn
  obtain ⟨r, hr⟩ := (hb (((p : ℂ_[p]) ^ c)⁻¹ •
    (coeff 0 (Y g i k) - coeff 0 ((1 : Matrix (Fin n) (Fin n) Λ⟦X⟧) i k)))).1 (by
      rw [norm_smul, norm_inv, norm_pow, norm_p_padicComplex₃, inv_pow, inv_inv]
      calc (p : ℝ) ^ c * _ ≤ (p : ℝ) ^ c * ((p : ℝ) ^ c)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hp1.ne')
  have hv : (p : Λ) ^ c * θ (coeffAinfToBdRPlus p A r) =
      coeff 0 (Y g i k) - coeff 0 ((1 : Matrix (Fin n) (Fin n) Λ⟦X⟧) i k) := by
    rw [← hr, ← map_natCast (algebraMap ℂ_[p] Λ), ← map_pow, ← Algebra.smul_def, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ hp0), one_smul]
  have h1 := F.ex g hg i k 1
  simp only [Finset.sum_range_one, pow_zero, mul_one, pow_one] at h1
  have h1k : θ ((1 : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) i k) =
      coeff 0 ((1 : Matrix (Fin n) (Fin n) Λ⟦X⟧) i k) := by
    rcases eq_or_ne i k with rfl | hik
    · simp
    · simp [Matrix.one_apply_ne hik]
  have h2 : jD p A (W.tD p) ∣ ℓ (coeff 0 (Y g i k)) - (1 : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) i k -
      (p : BdRPlusWithCoefficients p A) ^ c * coeffAinfToBdRPlus p A r := by
    rw [← F.dif.ker, map_sub, map_sub, map_mul, map_pow, map_natCast, hv, h1k,
      (F.dif.sec U F.psc.op _ (F.fx g hg 0 i k)).1, sub_self]
  have h3 : xiD p A ∣ V g i k - (1 : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) i k -
      (p : BdRPlusWithCoefficients p A) ^ c * coeffAinfToBdRPlus p A r := by
    have := dvd_add ((xi_dvd_t A).trans h1) ((xi_dvd_t A).trans h2)
    convert this using 1
    ring
  obtain ⟨d, hd⟩ := h3
  exact ⟨r, d, by rw [Matrix.sub_apply, pow_one, ← hd]; ring⟩
end

end SmallNeighbourhoodNorms
end
end PhiModuleTheory.Y
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries PhiModuleTheory.T Filter

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.Y
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace DecompletionNeighbourhood
open FamilyPointFixedElements SectionOpenSubgroupLemmas

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ} {n : ℕ} {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}

theorem nbhd (F : Fam σ θ ℓ ρ U γ M V Y) (c : ℕ) :
    ∃ N : Subgroup (Γ p), IsOpen (N : Set (Γ p)) ∧ ∀ g ∈ N, g ∈ U → ∀ i k,
      ‖coeff 0 (Y g i k) - coeff 0 ((1 : Matrix (Fin n) (Fin n) Λ⟦X⟧) i k)‖ ≤ (p : ℝ) ^ (-c : ℤ) := by
  have hY1 : Y 1 = 1 := F.psc.inf 1 (CyclotomicKernelSubgroup₃ U).one_mem
  have hε : (0 : ℝ) < (p : ℝ) ^ (-c : ℤ) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hev : ∀ᶠ g in 𝓝 (1 : Γ p), ∀ i k,
      ‖coeff 0 (Y g i k) - coeff 0 ((1 : Matrix (Fin n) (Fin n) Λ⟦X⟧) i k)‖ < (p : ℝ) ^ (-c : ℤ) := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    have hc : ContinuousAt (fun g => coeff 0 (Y g i k)) 1 :=
      (F.psc.cont 0 i k).continuousAt (F.psc.op.mem_nhds U.one_mem)
    filter_upwards [Metric.tendsto_nhds.1 hc _ hε] with g hg
    rw [dist_eq_norm] at hg
    simpa only [hY1] using hg
  obtain ⟨N, hN, hs⟩ := open_sub hev
  exact ⟨N, hN, fun g hg _ i k => (hs hg i k).le⟩
end

end DecompletionNeighbourhood
end
end PhiModuleTheory.Y
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries PhiModuleTheory.T

namespace PhiModuleTheory.Y
noncomputable section

open RepresentationReindexing SmallNeighbourhoodNorms DecompletionNeighbourhood in
theorem decA (p : ℕ) [Fact p.Prime] (h1 : NormalisedTracesExist p) (h2 : TateSenCoordinatewise p) (h3 : DecompletionOverAdicThickening p) (h4 : FamilySpecializationWithUnitBall p) :
    PeriodModule.RationalDecompletionOverCoefficients p := by
  intro A _ _ ι _ _ H V c hA hR
  obtain ⟨Λ, _, _, _, _, _, σ, I, cc, θ, ℓ, act, crd, dif, gfix, hb, -, top, cn, -⟩ := h4 A hA
  let e := Fintype.equivFin ι
  have nr : ∀ a, ‖θ (coeffAinfToBdRPlus p A (aR p A a))‖ ≤ 1 := fun a => (hb _).2 ⟨_, rfl⟩
  obtain ⟨U, γ, M, V', Y, F⟩ := SenFamilyExistence.fam_ex h1 h2 h3 hR.op (reindexedGLRep_isHom e hR) (rhoV_Cts_of_Rp e hR) act crd
    dif gfix nr cn
  obtain ⟨d, kk, π, hk, -, hπ⟩ := (h2 Λ σ I cc act crd).2 U F.psc.op
  obtain ⟨N, hN, hNs⟩ := nbhd F c
  let K : PadicCoeffField p := IntermediateField.adjoin ℚ_[p] (Set.range kk)
  have hK : ∀ l, kk l ∈ K := fun l => IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  have hle : K ≤ IntermediateField.fixedField U := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨l, rfl⟩
    exact (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => hk l g hg)
  refine ⟨K, U ⊓ H ⊓ N, reindexUnitSymm e M, fun g => unix e (V' g),
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    (F.psc.op.inter hR.op).inter hN, fun g hg => hg.1.2,
    fun g hg a ha => (IntermediateField.mem_fixedField_iff _ _).1 (hle ha) g hg.1.1,
    fun g hg => ?_, fun g hg i j => ?_, fun g hg hc => ?_, fun g hg i j => ?_⟩
  · have := F.eq g hg.1.1
    rw [reindexedGLRep_val e hR hg.1.2] at this
    exact eq_back e _ _ (V g) M (V' g) this
  · exact rationalPolynomial_rep_entry F gfix top hk hπ hK hg.1.1 (e i) (e j)
  · show unix e (V' g) = 1
    rw [inf_one F hg.1.1 hc, unix_one]
  · have e1 : unix e (V' g) - 1 = unix e (V' g - 1) := by rw [unix, unix, map_sub, map_one]
    show IsSmallInDeRham p A 1 c ((unix e (V' g) - 1) i j)
    rw [e1]
    exact small_rep_sub_one_of_norm_coeff_zero_le F hb hg.1.1 (e i) (e j) c (hNs g hg.2 hg.1.1 (e i) (e j))

end
end PhiModuleTheory.Y
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.Y
noncomputable section

namespace TateTwistCocycles
open PhiModuleTheory.T PhiModuleTheory.T.GaloisActionContinuity PhiModuleTheory.T.CyclotomicGenerator PhiModuleTheory.T.SenOperatorIntertwining PhiModuleTheory.T.SenRestriction PhiModuleTheory.T.CharacterPowerDensity

variable {p : ℕ} [Fact p.Prime]

def IsTateTwistCocycle (k : ℕ) (U : Subgroup (Γ p)) (w : Γ p → ℂ_[p]) : Prop :=
  ∀ g ∈ U, ∀ h ∈ U, w (g * h) = w g + chC g ^ k * σC g (w h)

def cobd (k : ℕ) (b : ℂ_[p]) : Γ p → ℂ_[p] := fun g => chC g ^ k * σC g b - b

theorem isTateTwistCocycle_coboundary (k : ℕ) (U : Subgroup (Γ p)) (b : ℂ_[p]) : IsTateTwistCocycle k U (cobd k b) := fun g _ h _ => by
  simp only [cobd, cyclotomicComplex_mul, map_sub, map_mul, map_pow, galois_cyclotomicComplex, σC_mul]
  ring

theorem isTateTwistCocycle_sub {k : ℕ} {U : Subgroup (Γ p)} {w w' : Γ p → ℂ_[p]} (hw : IsTateTwistCocycle k U w) (hw' : IsTateTwistCocycle k U w') :
    IsTateTwistCocycle k U (w - w') := fun g hg h hh => by
  simp only [Pi.sub_apply, hw g hg h hh, hw' g hg h hh, map_sub]
  ring

theorem cyclotomicCharacter_eq_one_of_mem_kernel₂ {U : Subgroup (Γ p)} {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ U) : chC h = 1 := by
  have e := norm_cyclotomicComplex_sub_one h
  rw [chi_eq_one hh, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at e
  exact e

theorem isTateTwistCocycle_apply_one {k : ℕ} {U : Subgroup (Γ p)} {w : Γ p → ℂ_[p]} (hw : IsTateTwistCocycle k U w) : w 1 = 0 := by
  have e := hw 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, cyclotomicCharacter_eq_one_of_mem_kernel₂ (one_mem (CyclotomicKernelSubgroup₃ U)), σC_one, one_pow, one_mul] at e
  linear_combination -e

theorem fix_van {k : ℕ} {U : Subgroup (Γ p)} {w : Γ p → ℂ_[p]} (hw : IsTateTwistCocycle k U w)
    (h0 : ∀ h ∈ CyclotomicKernelSubgroup₃ U, w h = 0) : ∀ g ∈ U, ∀ h ∈ CyclotomicKernelSubgroup₃ U, σC h (w g) = w g := by
  intro g hg h hh
  have hU : h ∈ U := Hmm_le U 0 (cyclotomicKernelSubgroup_le_level U 0 hh)
  have hc : g⁻¹ * h * g ∈ CyclotomicKernelSubgroup₃ U := CharacterPowerDensity.mem_cyclotomicKernelSubgroup_of_chi_eq_one (U.mul_mem (U.mul_mem (U.inv_mem hg) hU) hg)
    (by rw [chi_mul, chi_mul, chi_eq_one hh]; linear_combination chi_inv_mul g)
  have e1 := hw h hU g hg
  have e2 := hw g hg _ (Hmm_le U 0 (cyclotomicKernelSubgroup_le_level U 0 hc))
  rw [h0 h hh, cyclotomicCharacter_eq_one_of_mem_kernel₂ hh, one_pow, one_mul, zero_add] at e1
  rw [h0 _ hc, map_zero, mul_zero, add_zero, show g * (g⁻¹ * h * g) = h * g by group] at e2
  rw [← e1, e2]

theorem norm_pow_sub (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) (k : ℕ) : ‖x ^ k - 1‖ ≤ ‖x - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x ^ (k + 1) - 1 = x * (x ^ k - 1) + (x - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans ih

theorem pow_ne_one (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) (k : ℕ) (h1 : x ≠ 1) (hk : ‖x - 1‖ < ‖(k : ℂ_[p])‖) :
    x ^ k ≠ 1 := by
  intro e
  have hs : (∑ i ∈ Finset.range k, x ^ i) * (x - 1) = x ^ k - 1 := geom_sum_mul x k
  have hb : ‖∑ i ∈ Finset.range k, (x ^ i - 1)‖ ≤ ‖x - 1‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i _ => norm_pow_sub x hx i)
  have e2 : ∑ i ∈ Finset.range k, x ^ i = (k : ℂ_[p]) + ∑ i ∈ Finset.range k, (x ^ i - 1) := by
    simp [Finset.sum_sub_distrib]
  have hn : ‖∑ i ∈ Finset.range k, x ^ i‖ = ‖(k : ℂ_[p])‖ := by
    rw [e2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hb.trans_lt hk).ne',
      max_eq_left (hb.trans hk.le)]
  rw [e, sub_self] at hs
  rcases mul_eq_zero.1 hs with h | h
  · rw [h, norm_zero] at hn
    exact absurd hn ((norm_nonneg _).trans_lt hk).ne
  · exact h1 (sub_eq_zero.1 h)

section tw
variable {U : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C : ℝ} {R : ℂ_[p] → ℂ_[p]} {a : ℂ_[p]}

theorem one_fix (m : ℕ) : ∀ i j, Fxd σC (Hmm U m) ((1 : Matrix (Fin 1) (Fin 1) ℂ_[p]) i j) := by
  intro i j g _
  simp [Matrix.one_apply, Subsingleton.elim i j]

theorem small_one_sub_one (c : ℝ) (hc : 0 ≤ c) : EntriesNormLe₃ c ((1 : Matrix (Fin 1) (Fin 1) ℂ_[p]) - 1) := by
  intro i j; simpa using hc

def scal (a : ℂ_[p]) : Matrix (Fin 1) (Fin 1) ℂ_[p] := Matrix.of fun _ _ => a

theorem mat_eq (y : ℂ_[p]) (i j : Fin 1) :
    (scal a * (scal y).map (σC γ) * 1 - scal y : Matrix (Fin 1) (Fin 1) ℂ_[p]) i j = a * σC γ y - y := by
  simp [scal, Matrix.mul_apply]

theorem small_scal_sub_one (sa : ‖a - 1‖ ≤ (p : ℝ) ^ (-m : ℤ)) :
    EntriesNormLe₃ ((p : ℝ) ^ (-m : ℤ)) (scal a - 1) := by
  intro i j; rw [Subsingleton.elim i j]; simpa [scal] using sa

theorem twFix (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC U m γ C R) (hC : 1 ≤ C) (hcC : (p : ℝ) ^ (-m : ℤ) * C < 1)
    (fa : Fxd σC (Hmm U m) a) (sa : ‖a - 1‖ ≤ (p : ℝ) ^ (-m : ℤ)) (y : ℂ_[p]) (hy : Fxd σC (CyclotomicKernelSubgroup₃ U) y)
    (hz : Fxd σC (Hmm U m) (a * σC γ y - y)) : Fxd σC (Hmm U m) y := by
  have h := (twistPerturbation_holds p ℂ_[p] σC U m γ C ((p : ℝ) ^ (-m : ℤ)) R 1 1 (scal a) 1 (isSemilinearAction_padicComplex p) hT hC
    (by positivity) hcC (fun _ _ => fa) (one_fix m) (small_scal_sub_one sa) (small_one_sub_one _ (by positivity))).1
    (scal y) (fun _ _ => hy) (fun i j => by rw [mat_eq]; exact hz) 0 0
  exact h

theorem twSol (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC U m γ C R) (hC : 1 ≤ C) (hcC : (p : ℝ) ^ (-m : ℤ) * C < 1)
    (fa : Fxd σC (Hmm U m) a) (sa : ‖a - 1‖ ≤ (p : ℝ) ^ (-m : ℤ)) (X : ℂ_[p]) (hX : Fxd σC (CyclotomicKernelSubgroup₃ U) X)
    (hR : R X = 0) : ∃ Y, Fxd σC (CyclotomicKernelSubgroup₃ U) Y ∧ a * σC γ Y - Y = X := by
  obtain ⟨Y, hY, e, -⟩ := (twistPerturbation_holds p ℂ_[p] σC U m γ C ((p : ℝ) ^ (-m : ℤ)) R 1 1 (scal a) 1 (isSemilinearAction_padicComplex p) hT
    hC (by positivity) hcC (fun _ _ => fa) (one_fix m) (small_scal_sub_one sa) (small_one_sub_one _ (by positivity))).2
    (scal X) ‖X‖ (fun _ _ => ⟨hX, hR⟩) (fun _ _ => le_rfl)
  refine ⟨Y 0 0, (hY 0 0).1, ?_⟩
  have e1 := congrFun (congrFun e 0) 0
  change _ = X at e1
  have e2 : Y = scal (Y 0 0) := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  rw [e2, mat_eq] at e1
  exact e1

end tw

end TateTwistCocycles
end
end PhiModuleTheory.Y
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.Y
noncomputable section

namespace TateTwistVanishing
open PhiModuleTheory.T PhiModuleTheory.T.GaloisActionContinuity PhiModuleTheory.T.CyclotomicGenerator PhiModuleTheory.T.SenOperatorIntertwining PhiModuleTheory.T.SenRestriction PhiModuleTheory.T.CharacterPowerDensity TateTwistCocycles

variable {p : ℕ} [Fact p.Prime]

theorem small {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N, (p : ℝ) ^ (-m : ℤ) < ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨N, fun m hm => ?_⟩
  rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
  exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) hm).trans_lt hN

theorem cobd_add (k : ℕ) (b b' : ℂ_[p]) (g : Γ p) : cobd k (b + b') g = cobd k b g + cobd k b' g := by
  simp only [cobd, map_add]; ring

theorem cobd_inf {k : ℕ} {U : Subgroup (Γ p)} {b : ℂ_[p]} (hb : Fxd σC (CyclotomicKernelSubgroup₃ U) b) {h : Γ p}
    (hh : h ∈ CyclotomicKernelSubgroup₃ U) : cobd k b h = 0 := by
  simp only [cobd, cyclotomicCharacter_eq_one_of_mem_kernel₂ hh, one_pow, one_mul, hb h hh, sub_self]

theorem fixed_padicComplex_sub {K : Subgroup (Γ p)} {x y : ℂ_[p]} (hx : Fxd σC K x) (hy : Fxd σC K y) : Fxd σC K (x - y) :=
  fun g hg => by rw [map_sub, hx g hg, hy g hg]

theorem fixed_padicComplex_add {K : Subgroup (Γ p)} {x y : ℂ_[p]} (hx : Fxd σC K x) (hy : Fxd σC K y) : Fxd σC K (x + y) :=
  fun g hg => by rw [map_add, hx g hg, hy g hg]

theorem fixed_padicComplex_mul {K : Subgroup (Γ p)} {x y : ℂ_[p]} (hx : Fxd σC K x) (hy : Fxd σC K y) : Fxd σC K (x * y) :=
  fun g hg => by rw [map_mul, hx g hg, hy g hg]

theorem fixed_inv_of_fixed {K : Subgroup (Γ p)} {x : ℂ_[p]} (hx : Fxd σC K x) : Fxd σC K x⁻¹ :=
  fun g hg => by rw [map_inv₀, hx g hg]

theorem fixed_cyclotomicCharacter_pow (K : Subgroup (Γ p)) (γ : Γ p) (k : ℕ) : Fxd σC K (chC γ ^ k) :=
  fun g _ => by rw [map_pow, galois_cyclotomicComplex]

theorem van_main (k : ℕ) (hk : 1 ≤ k) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (w : Γ p → ℂ_[p])
    (hw : IsTateTwistCocycle k U w) (h0 : ∀ h ∈ CyclotomicKernelSubgroup₃ U, w h = 0) : ∃ b, ∀ g ∈ U, w g = cobd k b g := by
  obtain ⟨C, hC1, hTS⟩ := normalisedTracesExist_holds p
  obtain ⟨m₀, hm₀⟩ := hTS U hU
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  have hk0 : 0 < ‖(k : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (by omega))
  obtain ⟨N1, hN1⟩ := small (p := p) (inv_pos.2 hC0)
  obtain ⟨N2, hN2⟩ := small (p := p) hk0
  obtain ⟨γ, R, hT⟩ := hm₀ (max m₀ (max N1 N2)) (le_max_left _ _)
  set m := max m₀ (max N1 N2) with hm
  have hcC : (p : ℝ) ^ (-m : ℤ) * C < 1 := by
    have := hN1 m (le_trans (le_max_left _ _) (le_max_right _ _))
    calc _ < C⁻¹ * C := mul_lt_mul_of_pos_right this hC0
      _ = 1 := inv_mul_cancel₀ hC0.ne'
  have hgen : ‖chC γ - 1‖ = (p : ℝ) ^ (-m : ℤ) := (norm_cyclotomicComplex_sub_one γ).trans hT.gen
  have hmk : (p : ℝ) ^ (-m : ℤ) < ‖(k : ℂ_[p])‖ := hN2 m (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨a, ha⟩ : ∃ a, a = chC γ ^ k := ⟨_, rfl⟩
  have fa : Fxd σC (Hmm U m) a := ha ▸ fixed_cyclotomicCharacter_pow _ γ k
  have sa : ‖a - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := ha ▸ (norm_pow_sub _ (norm_cyclotomicComplex γ).le k).trans hgen.le
  have ha1 : a ≠ 1 := ha ▸ pow_ne_one (chC γ) (norm_cyclotomicComplex γ).le k
    (fun e => by rw [e, sub_self, norm_zero] at hgen; exact absurd hgen.symm (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _).ne') (hgen ▸ hmk)
  have hγU : γ ∈ U := Hmm_le U m hT.mem
  have hinf : ∀ {x : ℂ_[p]}, Fxd σC (Hmm U m) x → Fxd σC (CyclotomicKernelSubgroup₃ U) x := fun hx g hg => hx g (cyclotomicKernelSubgroup_le_level U m hg)
  have hx : Fxd σC (CyclotomicKernelSubgroup₃ U) (w γ) := fun h hh => fix_van hw h0 γ hγU h hh
  have hRx : Fxd σC (Hmm U m) (R (w γ)) := hT.fix _ hx
  have hX : Fxd σC (CyclotomicKernelSubgroup₃ U) (w γ - R (w γ)) := fixed_padicComplex_sub hx (hinf hRx)
  have hRX : R (w γ - R (w γ)) = 0 := by
    have hn : Fxd σC (Hmm U m) (-R (w γ)) := fun g hg => by rw [map_neg, hRx g hg]
    rw [sub_eq_add_neg, hT.add _ _ hx (hinf hn), hT.id _ hn, add_neg_cancel]
  obtain ⟨Y, hY, hYe⟩ := twSol hT hC1 hcC fa sa _ hX hRX
  have hinv : Fxd σC (Hmm U m) ((a - 1)⁻¹ * R (w γ)) :=
    fixed_padicComplex_mul (fixed_inv_of_fixed (fixed_padicComplex_sub fa (fun g _ => map_one _))) hRx
  have hb1 : Fxd σC (CyclotomicKernelSubgroup₃ U) (Y + (a - 1)⁻¹ * R (w γ)) := fixed_padicComplex_add hY (hinf hinv)
  have hcγ : cobd k (Y + (a - 1)⁻¹ * R (w γ)) γ = w γ := by
    simp only [cobd, ← ha, map_add, hinv γ hT.mem]
    have e : (a - 1) * (a - 1)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.2 ha1)
    linear_combination hYe + R (w γ) * e
  set b := Y + (a - 1)⁻¹ * R (w γ)
  have hw2 : IsTateTwistCocycle k U (w - cobd k b) := isTateTwistCocycle_sub hw (isTateTwistCocycle_coboundary k U b)
  have h02 : ∀ h ∈ CyclotomicKernelSubgroup₃ U, (w - cobd k b) h = 0 := fun h hh => by
    rw [Pi.sub_apply, h0 h hh, cobd_inf hb1 hh, sub_self]
  have hγ0 : (w - cobd k b) γ = 0 := by rw [Pi.sub_apply, hcγ, sub_self]
  refine ⟨b, fun g hg => ?_⟩
  have hfix := fix_van hw2 h02 g hg
  have hh' : γ⁻¹ * g⁻¹ * γ * g ∈ CyclotomicKernelSubgroup₃ U := CharacterPowerDensity.mem_cyclotomicKernelSubgroup_of_chi_eq_one
    (U.mul_mem (U.mul_mem (U.mul_mem (U.inv_mem hγU) (U.inv_mem hg)) hγU) hg) chi_comm
  have hh'U : γ⁻¹ * g⁻¹ * γ * g ∈ U := Hmm_le U 0 (cyclotomicKernelSubgroup_le_level U 0 hh')
  have e1 := hw2 γ hγU g hg
  have e2 := hw2 g hg _ (U.mul_mem hγU hh'U)
  have e3 := hw2 γ hγU _ hh'U
  rw [hγ0, zero_add, ← ha] at e1
  rw [hγ0, h02 _ hh', map_zero, mul_zero, add_zero] at e3
  rw [e3, map_zero, mul_zero, add_zero, show g * (γ * (γ⁻¹ * g⁻¹ * γ * g)) = γ * g by group, e1] at e2
  have hy := twFix hT hC1 hcC fa sa _ hfix (fun g' _ => by rw [e2, sub_self, map_zero])
  rw [hy γ hT.mem] at e2
  have e4 : (a - 1) * (w - cobd k b) g = 0 := by linear_combination e2
  rcases mul_eq_zero.1 e4 with h | h
  · exact absurd (sub_eq_zero.1 h) ha1
  · rw [Pi.sub_apply, sub_eq_zero] at h; exact h

theorem h1_tateTwist_eq_zero (k : ℕ) (hk : 1 ≤ k) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (w : Γ p → ℂ_[p])
    (hc : ContinuousOn w (CyclotomicKernelSubgroup₃ U)) (hw : IsTateTwistCocycle k U w) : ∃ b, ∀ g ∈ U, w g = cobd k b g := by
  have hsub : ∀ {h : Γ p}, h ∈ CyclotomicKernelSubgroup₃ U → h ∈ U := fun hh => Hmm_le U 0 (cyclotomicKernelSubgroup_le_level U 0 hh)
  obtain ⟨b0, hb0⟩ := additive_H1_of_almostEtaleDescent p (ts1 p) ℂ_[p] σC U w (isSemilinearAction_padicComplex p) hU hc (fun g hg h hh => by
    rw [hw g (hsub hg) h (hsub hh), cyclotomicCharacter_eq_one_of_mem_kernel₂ hg, one_pow, one_mul])
  have hw1 : IsTateTwistCocycle k U (w - cobd k b0) := isTateTwistCocycle_sub hw (isTateTwistCocycle_coboundary k U b0)
  obtain ⟨b1, hb1⟩ := van_main k hk U hU _ hw1 (fun h hh => by
    rw [Pi.sub_apply, hb0 h hh, cobd, cyclotomicCharacter_eq_one_of_mem_kernel₂ hh, one_pow, one_mul, sub_self])
  refine ⟨b0 + b1, fun g hg => ?_⟩
  have e := hb1 g hg
  rw [Pi.sub_apply] at e
  rw [cobd_add]; linear_combination e

end TateTwistVanishing
end
end PhiModuleTheory.Y
end
section

open scoped Topology
open PadicHodge PadicHodge.G Filter

namespace PhiModuleTheory.Y
noncomputable section

namespace DeRhamRingCocycles
open PhiModuleTheory.T PhiModuleTheory.T.GaloisActionContinuity PhiModuleTheory.T.SenRestriction TateTwistCocycles TateTwistVanishing

variable {p : ℕ} [Fact p.Prime]

def IsBdRPlusContinuous (U : Subgroup (Γ p)) (c : Γ p → BdRPlus p) : Prop :=
  ∀ κ m : ℕ, ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ ∀ h ∈ U, h ∈ V →
    ∃ r d, c h = (p : BdRPlus p) ^ m * aD p r + aD p (xi p) ^ κ * d

def IsBdRPlusCocycle (U : Subgroup (Γ p)) (c : Γ p → BdRPlus p) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, c (a * b) = c a + σDp a (c b)

def deRhamCoboundary (y : BdRPlus p) : Γ p → BdRPlus p := fun g => σDp g y - y

theorem xi_pow_dvd_of_deRham_xi_pow_dvd (h : ℕ) (r : Ainf p) (e : xiBdRPlus p ^ h ∣ aD p r) : xi p ^ h ∣ r := by
  induction h generalizing r with
  | zero => simp
  | succ h ih =>
    obtain ⟨r, rfl⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus ((dvd_pow_self _ h.succ_ne_zero).trans e)
    rw [map_mul, pow_succ'] at e
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih r ((mul_dvd_mul_iff_left xB_ne_zero).1 e))

theorem isDeRhamCocycle_cobB (U : Subgroup (Γ p)) (y : BdRPlus p) : IsBdRPlusCocycle U (deRhamCoboundary y) := fun a _ b _ => by
  simp only [deRhamCoboundary, σDp_mul, map_sub]; ring

theorem isDeRhamCocycle_sub {U : Subgroup (Γ p)} {c c' : Γ p → BdRPlus p} (hc : IsBdRPlusCocycle U c) (hc' : IsBdRPlusCocycle U c') :
    IsBdRPlusCocycle U (c - c') := fun a ha b hb => by
  simp only [Pi.sub_apply, hc a ha b hb, hc' a ha b hb, map_sub]; ring

theorem isDeRhamContinuous_sub {U : Subgroup (Γ p)} {c c' : Γ p → BdRPlus p} (hc : IsBdRPlusContinuous U c) (hc' : IsBdRPlusContinuous U c') :
    IsBdRPlusContinuous U (c - c') := fun κ m => by
  obtain ⟨V, hV, h1⟩ := hc κ m
  obtain ⟨V', hV', h2⟩ := hc' κ m
  refine ⟨V ⊓ V', hV.inter hV', fun h hU hh => ?_⟩
  obtain ⟨r, d, e⟩ := h1 h hU hh.1
  obtain ⟨r', d', e'⟩ := h2 h hU hh.2
  exact ⟨r - r', d - d', by rw [Pi.sub_apply, e, e', map_sub]; ring⟩

theorem exists_mul_prime_eq_one : ∃ q : BdRPlus p, q * p = 1 := by
  obtain ⟨u, hu⟩ := isUnit_p_bdRPlus (p := p)
  exact ⟨u⁻¹.val, by rw [← hu, Units.inv_mul]⟩

theorem isDeRhamContinuous_deRhamCoboundary (U : Subgroup (Γ p)) (y : BdRPlus p) : IsBdRPlusContinuous U (deRhamCoboundary y) := fun κ m => by
  obtain ⟨c, r, d, e⟩ := D_bdd y κ
  obtain ⟨V, hV, hc⟩ := ai.cont r (m + c + κ)
  obtain ⟨q, hq⟩ := exists_mul_prime_eq_one (p := p)
  refine ⟨V, hV, fun h _ hh => ?_⟩
  have hm := ai.pow (m + c) κ (hc h hh)
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hm
  obtain ⟨s, hs⟩ := σDp_xi (p := p) h
  have e1 : (p : BdRPlus p) ^ c * deRhamCoboundary y h = (p : BdRPlus p) ^ (m + c) * aD p a +
      xiBdRPlus p ^ κ * (aD p b + s ^ κ * σDp h d - d) := by
    have e2 := congrArg (σDp h) e
    simp only [map_mul, map_pow, map_natCast, map_add] at e2
    rw [hs, galois_ainfToBdRPlus] at e2
    have e3 : aD p (σA h r) = aD p r + aD p a * (p : BdRPlus p) ^ (m + c) + aD p b * xiBdRPlus p ^ κ := by
      have := congrArg (aD p) hab
      simp only [map_add, map_mul, map_pow, map_natCast, map_sub] at this
      linear_combination -this
    simp only [deRhamCoboundary, mul_sub, e2, e3, e]
    ring
  refine ⟨a, q ^ c * (aD p b + s ^ κ * σDp h d - d), ?_⟩
  have e4 : deRhamCoboundary y h = q ^ c * ((p : BdRPlus p) ^ c * deRhamCoboundary y h) := by
    rw [← mul_assoc, ← mul_pow, hq, one_pow, one_mul]
  rw [e4, e1, pow_add]
  have hq' : q ^ c * (p : BdRPlus p) ^ c = 1 := by rw [← mul_pow, hq, one_pow]
  linear_combination (p : BdRPlus p) ^ m * aD p a * hq'

theorem cont_of {k : ℕ} {U : Subgroup (Γ p)} {w : Γ p → ℂ_[p]} (hw : IsTateTwistCocycle k U w) {K : ℝ} (hK : 0 < K)
    (hb : ∀ m : ℕ, ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧
      ∀ h ∈ U, h ∈ V → ‖w h‖ ≤ (p : ℝ) ^ (-m : ℤ) * K) : ContinuousOn w U := by
  intro g hg
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := small (p := p) (div_pos hε hK)
  obtain ⟨V, hV, hVb⟩ := hb N
  have hS : IsOpen {x : Γ p | g⁻¹ * x ∈ V} := hV.preimage (continuous_const.mul continuous_id)
  have hgS : g ∈ {x : Γ p | g⁻¹ * x ∈ V} := by
    show g⁻¹ * g ∈ V
    rw [inv_mul_cancel]; exact V.one_mem
  filter_upwards [inter_mem_nhdsWithin (U : Set (Γ p)) (hS.mem_nhds hgS)] with x hx
  have hgx : g⁻¹ * x ∈ U := U.mul_mem (U.inv_mem hg) hx.1
  have e := hw g hg _ hgx
  rw [mul_inv_cancel_left] at e
  rw [dist_eq_norm, e, add_sub_cancel_left, norm_mul, norm_pow, norm_cyclotomicComplex, one_pow, one_mul, (isSemilinearAction_padicComplex p).iso]
  calc ‖w (g⁻¹ * x)‖ ≤ (p : ℝ) ^ (-N : ℤ) * K := hVb _ hgx hx.2
    _ < ε / K * K := mul_lt_mul_of_pos_right (hN N le_rfl) hK
    _ = ε := div_mul_cancel₀ ε hK.ne'

end DeRhamRingCocycles
end
end PhiModuleTheory.Y
end
