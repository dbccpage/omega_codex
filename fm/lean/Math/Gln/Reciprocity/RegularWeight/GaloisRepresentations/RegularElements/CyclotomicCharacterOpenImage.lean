import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
section

open PadicHodge
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.CyclotomicCharacterOpen
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_lt : ‖(p : ℤ_[p])‖ < 1 := by
  rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem norm_le_p_of_lt {y : ℤ_[p]} (h : ‖y‖ < 1) : ‖y‖ ≤ ‖(p : ℤ_[p])‖ := by
  obtain ⟨γ, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd y).1 h
  rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) γ.norm_le_one

theorem norm_unit_of {c : ℤ_[p]} (hc : ‖c - 1‖ < 1) : ‖c‖ = 1 := by
  have h := PadicInt.norm_add_eq_max_of_ne (show ‖c - 1‖ ≠ ‖(1 : ℤ_[p])‖ by rw [norm_one]; exact hc.ne)
  rw [sub_add_cancel, norm_one, max_eq_right hc.le] at h
  exact h

theorem norm_pow_sub_one_le (z : ℤ_[p]) (i : ℕ) : ‖z ^ i - 1‖ ≤ ‖z - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

theorem approx {c x : ℤ_[p]} (hc : ‖c - 1‖ < ‖(p : ℤ_[p])‖) (hx : ‖x - 1‖ ≤ ‖c - 1‖) :
    ∀ t : ℕ, ∃ k : ℕ, ‖c ^ k - x‖ ≤ ‖c - 1‖ * ‖(p : ℤ_[p])‖ ^ t := by
  have cu : ‖c‖ = 1 := norm_unit_of (hc.trans norm_p_lt)
  intro t
  induction t with
  | zero => exact ⟨0, by rw [pow_zero, pow_zero, mul_one, norm_sub_rev]; exact hx⟩
  | succ t ih =>
    obtain ⟨k, hk⟩ := ih
    set z := c ^ p ^ t with hzdef
    have hz : ‖z - 1‖ = ‖c - 1‖ * ‖(p : ℤ_[p])‖ ^ t := by rw [hzdef, norm_pow_p_pow hc t, mul_comm]
    set d := c ^ k - x
    have hck : ‖c ^ k‖ = 1 := by rw [norm_pow, cu, one_pow]
    by_cases hz0 : z - 1 = 0
    · refine ⟨k, ?_⟩
      have : ‖c - 1‖ * ‖(p : ℤ_[p])‖ ^ t = 0 := by rw [← hz, hz0, norm_zero]
      have h0 : ‖d‖ ≤ 0 := by rw [← this]; exact hk
      calc ‖d‖ ≤ 0 := h0
        _ ≤ _ := by positivity
    · have hzn : ‖z - 1‖ ≠ 0 := norm_ne_zero_iff.2 hz0
      let β0 : ℚ_[p] := -((d : ℚ_[p]) / ((c : ℚ_[p]) ^ k * ((z : ℚ_[p]) - 1)))
      have hβ : ‖β0‖ ≤ 1 := by
        simp only [β0, norm_neg, norm_div, norm_mul, norm_pow]
        rw [← PadicInt.norm_def, ← PadicInt.norm_def, show ((z : ℚ_[p]) - 1) = ((z - 1 : ℤ_[p]) : ℚ_[p]) by
          push_cast; ring, ← PadicInt.norm_def, cu, one_pow, one_mul, div_le_one (norm_pos_iff.2 hz0), hz]
        exact hk
      let β : ℤ_[p] := ⟨β0, hβ⟩
      have hd : d = -(c ^ k * (z - 1) * β) := by
        apply Subtype.ext
        have hc0 : (c : ℚ_[p]) ≠ 0 := fun h => by
          have : ‖c‖ = 0 := by rw [PadicInt.norm_def, h, norm_zero]
          rw [cu] at this; exact one_ne_zero this
        have hz1 : (z : ℚ_[p]) - 1 ≠ 0 := fun h => hz0 (Subtype.ext (by push_cast; rw [h]))
        change (d : ℚ_[p]) = -((c : ℚ_[p]) ^ k * ((z : ℚ_[p]) - 1) * β0)
        simp only [β0]
        field_simp
      obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range β
      have hn' : ‖β - n‖ ≤ ‖(p : ℤ_[p])‖ := norm_le_p_of_lt (by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hn
        exact lt_of_le_of_ne (PadicInt.norm_le_one _) hn)
      refine ⟨k + n * p ^ t, ?_⟩
      have e : c ^ (k + n * p ^ t) - x = c ^ k * (z - 1) * ((∑ i ∈ Finset.range n, (z ^ i - 1)) + ((n : ℤ_[p]) - β)) := by
        have g := mul_geom_sum z n
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [pow_add, pow_mul', ← hzdef]
        have : c ^ k * z ^ n - x = c ^ k * (z ^ n - 1) + d := by simp only [d]; ring
        rw [this, hd, ← g]; ring
      rw [e, norm_mul, norm_mul, hck, one_mul, pow_succ, ← mul_assoc, ← hz]
      refine mul_le_mul_of_nonneg_left ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) (norm_nonneg _)
      · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
        refine (norm_pow_sub_one_le z i).trans ?_
        rw [hz]
        exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) norm_p_lt.le)).trans hc.le
      · rw [norm_sub_rev]; exact hn'

theorem chi_cont : Continuous (chi : Γ p → ℤ_[p]) :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qp p))

theorem exists_near (U0 : Subgroup (Γ p)) (hU : IsOpen (U0 : Set (Γ p))) :
    ∃ u ∈ U0, chi u ≠ 1 ∧ ‖chi u - 1‖ < ‖(p : ℤ_[p])‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨V, hV, hVb⟩ := eps_near (p := p) 1 ((p : ℝ) ^ (-2 : ℤ)) (by positivity)
  have hlt : (p : ℝ) ^ (-2 : ℤ) < ‖(p : ℤ_[p])‖ := by
    rw [PadicInt.norm_p, ← zpow_neg_one]
    exact zpow_lt_zpow_right₀ hp1 (by norm_num)
  by_contra hc
  push Not at hc
  have h1 : ∀ g ∈ U0 ⊓ V, chi g = 1 := fun g hg => by
    by_contra ne
    refine (hc g hg.1 ne).not_gt (lt_of_le_of_lt ?_ hlt)
    have := hVb g hg.2
    rwa [zpow_one, cyclotomicCharacter_val_eq_algebraMap, ← map_one (algebraMap ℤ_[p] (Qp p)), ← map_sub, norm_algebraMap_padicInt₆] at this
  have := tate_open (U0 ⊓ V) (hU.inter hV) 1 one_ne_zero 1 fun g hg => by
    rw [map_one, h1 g hg, one_pow, map_one, mul_one]
    first | rfl | exact (UniformSpace.Completion.coe_one).symm | simp [PadicComplex.coe_eq] | norm_cast
  exact one_ne_zero this

theorem eps_open (U0 : Subgroup (Γ p)) (hU : IsOpen (U0 : Set (Γ p))) :
    ∃ M : ℕ, ∀ q : ℕ, (p ^ M : ℤ) ∣ (q : ℤ) - 1 → ∃ u ∈ U0, chi u = q := by
  obtain ⟨u0, hu0, c1, hc⟩ := exists_near U0 hU
  set c := chi u0
  have hS : IsClosed (chi '' (U0 : Set (Γ p))) :=
    ((Subgroup.isClosed_of_isOpen U0 hU).isCompact.image chi_cont).isClosed
  have cpos : 0 < ‖c - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 c1)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one cpos (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨M, fun q hq => ?_⟩
  have hx : ‖(q : ℤ_[p]) - 1‖ ≤ ‖c - 1‖ := by
    have := (PadicInt.norm_int_le_pow_iff_dvd (p := p) (k := (q : ℤ) - 1) (n := M)).2 hq
    push_cast at this
    refine this.trans (le_of_lt ?_)
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  choose k hk using approx hc hx
  have ht : Filter.Tendsto (fun t => c ^ k t) Filter.atTop (nhds (q : ℤ_[p])) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hk ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt (p := p))).const_mul ‖c - 1‖
  have := hS.mem_of_tendsto ht (Filter.Eventually.of_forall fun t => ⟨u0 ^ k t, U0.pow_mem hu0 _, chi_pow _ _⟩)
  obtain ⟨u, hu, e⟩ := this
  exact ⟨u, hu, e⟩

end
end EichlerShimuraIwahori.CyclotomicCharacterOpen
end
section
noncomputable section
namespace EichlerShimuraIwahori.LocalRingAssociatedPowers

theorem assoc_pow {R : Type} [CommRing R] [IsDomain R] {π : R} (h0 : π ≠ 0)
    (hπ : IsUnit π ∨ (Ideal.span {π}).IsPrime) (a : ℕ) (δ g : R) (h : δ * g = π ^ a) :
    ∃ b : ℕ, Associated δ (π ^ b) := by
  rcases hπ with hu | hpr
  · refine ⟨0, ?_⟩
    rw [pow_zero, associated_one_iff_isUnit]
    exact isUnit_of_dvd_unit ⟨g, h.symm⟩ (hu.pow a)
  · induction a generalizing δ g with
    | zero =>
      refine ⟨0, ?_⟩
      rw [pow_zero] at h ⊢
      exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one ⟨g, h.symm⟩)
    | succ a ih =>
      have hm : δ * g ∈ Ideal.span {π} := by
        rw [h, Ideal.mem_span_singleton]; exact dvd_pow_self π (Nat.succ_ne_zero a)
      rcases hpr.mem_or_mem hm with hd | hg
      · obtain ⟨δ', rfl⟩ := Ideal.mem_span_singleton.mp hd
        have e : δ' * g = π ^ a := by
          apply mul_left_cancel₀ h0
          rw [← mul_assoc, h, pow_succ']
        obtain ⟨b, hb⟩ := ih δ' g e
        exact ⟨b + 1, by rw [pow_succ']; exact (Associated.refl π).mul_mul hb⟩
      · obtain ⟨g', rfl⟩ := Ideal.mem_span_singleton.mp hg
        have e : δ * g' = π ^ a := by
          apply mul_left_cancel₀ h0
          calc π * (δ * g') = δ * (π * g') := by ring
            _ = π * π ^ a := by rw [h, pow_succ']
        exact ih δ g' e

theorem reg_S {D S : Type} [CommRing D] [IsDomain D] [CommRing S] [Algebra D S] [Algebra.Smooth D S]
    {ϖ : D} (h0 : ϖ ≠ 0) {s : S} (hs : algebraMap D S ϖ * s = 0) : s = 0 := by
  have hreg : IsSMulRegular S ϖ := Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero h0)
  exact hreg (show ϖ • s = ϖ • (0 : S) by rw [smul_zero, Algebra.smul_def, hs])

theorem dom_loc (D : Type) [CommRing D] [IsDomain D] [IsIntegrallyClosed D] {S : Type} [CommRing S] [Algebra D S]
    [Algebra.Smooth D S] (p : Ideal S) [p.IsPrime] (R : Type) [CommRing R] [Algebra S R]
    [IsLocalization.AtPrime R p] : IsDomain R :=
  (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime D S p R).1

theorem ne_R {D S : Type} [CommRing D] [IsDomain D] [CommRing S] [Algebra D S] [Algebra.Smooth D S]
    (p : Ideal S) [p.IsPrime] (R : Type) [CommRing R] [Algebra S R] [IsLocalization.AtPrime R p]
    {ϖ : D} (h0 : ϖ ≠ 0) : algebraMap S R (algebraMap D S ϖ) ≠ 0 := by
  intro h
  obtain ⟨⟨u, hu⟩, e⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl R _).mp h
  have : u = 0 := reg_S h0 (by rw [mul_comm]; exact e)
  exact hu (this ▸ p.zero_mem)

end EichlerShimuraIwahori.LocalRingAssociatedPowers
end
end
section
noncomputable section
namespace EichlerShimuraIwahori.UniformizerPrimeInStalk

theorem prime_R {D S : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [CommRing S] [Algebra D S]
    [Algebra.Smooth D S] (p : Ideal S) [p.IsPrime] (R : Type) [CommRing R] [Algebra S R]
    [IsLocalization.AtPrime R p] {ϖ : D} (hϖ : Irreducible ϖ) (hp : algebraMap D S ϖ ∈ p) :
    (Ideal.span {algebraMap S R (algebraMap D S ϖ)}).IsPrime := by
  classical
  set m := IsLocalRing.maximalIdeal D with hmdef
  set I : Ideal S := m.map (algebraMap D S) with hIdef
  have hm : m = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hI : I = Ideal.span {algebraMap D S ϖ} := by rw [hIdef, hm, Ideal.map_span, Set.image_singleton]
  have hIp : I ≤ p := by rw [hI, Ideal.span_le, Set.singleton_subset_iff]; exact hp
  let _ : Field (D ⧸ m) := Ideal.Quotient.field m
  have _ : IsIntegrallyClosed (D ⧸ m) := inferInstance
  have hsm : Algebra.Smooth (D ⧸ m) (S ⧸ I) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S m).symm
  let P : Ideal (S ⧸ I) := p.map (Ideal.Quotient.mk I)
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ p := by rw [Ideal.mk_ker]; exact hIp
  have hP : P.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hdom : IsDomain (Localization.AtPrime P) := EichlerShimuraIwahori.LocalRingAssociatedPowers.dom_loc (D ⧸ m) P _
  let ψ : S →+* Localization.AtPrime P := (algebraMap (S ⧸ I) _).comp (Ideal.Quotient.mk I)
  have hJ : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have kill : ∀ s ∈ RingHom.ker ψ, ∃ u ∉ p, u * s ∈ I := by
    intro s hs
    rw [RingHom.mem_ker] at hs
    obtain ⟨⟨m', hm'⟩, e⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) _).mp hs
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective m'
    refine ⟨u, fun hu => hm' (Ideal.mem_map_of_mem _ hu), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact e
  have hJp : RingHom.ker ψ ≤ p := by
    intro s hs
    obtain ⟨u, hu, hus⟩ := kill s hs
    exact ((inferInstance : p.IsPrime).mem_or_mem (hIp hus)).resolve_left hu
  have key : (RingHom.ker ψ).map (algebraMap S R) = Ideal.span {algebraMap S R (algebraMap D S ϖ)} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro s hs
      obtain ⟨u, hu, hus⟩ := kill s hs
      rw [hI, Ideal.mem_span_singleton'] at hus
      obtain ⟨r, hr⟩ := hus
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      have hU : IsUnit (algebraMap S R u) := IsLocalization.map_units R (⟨u, hu⟩ : p.primeCompl)
      rw [← hU.dvd_mul_left, ← map_mul, ← hr, map_mul]
      exact dvd_mul_left _ _
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker]
      show algebraMap (S ⧸ I) _ (Ideal.Quotient.mk I (algebraMap D S ϖ)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hI]; exact Ideal.mem_span_singleton_self _), map_zero]
  rw [← key]
  exact IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl R _ hJ
    (Set.disjoint_left.mpr fun x hx hxJ => hx (hJp hxJ))

end EichlerShimuraIwahori.UniformizerPrimeInStalk
end
end
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace EichlerShimuraIwahori.StructureMapSections

abbrev phiD {D : Type} [CommRing D] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of D)) (W : Z.Opens) :
    D →+* Γ(Z, W) :=
  (f.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom

theorem smooth_structureMap_of_le {D : Type} [CommRing D] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of D)) {V₀ U' : Z.Opens}
    (hV : Smooth (V₀.ι ≫ f)) (hU' : IsAffineOpen U') (hle : U' ≤ V₀) : (phiD f U').Smooth := by
  have hpre : IsAffineOpen (V₀.ι ⁻¹ᵁ U') := hU'.preimage_of_isOpenImmersion V₀.ι (by simpa using hle)
  have e : V₀.ι ⁻¹ᵁ U' ≤ (V₀.ι ≫ f) ⁻¹ᵁ ⊤ := le_top
  have h1 := HasRingHomProperty.appLE (P := @Smooth) (V₀.ι ≫ f) hV ⟨⊤, isAffineOpen_top _⟩ ⟨_, hpre⟩ e
  have h2 : f.appLE ⊤ U' le_top ≫ V₀.ι.appLE U' (V₀.ι ⁻¹ᵁ U') le_rfl = (V₀.ι ≫ f).appLE ⊤ (V₀.ι ⁻¹ᵁ U') e :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have hiso : IsIso (V₀.ι.appLE U' (V₀.ι ⁻¹ᵁ U') le_rfl) := by
    rw [Scheme.Hom.appLE_eq_app]
    exact V₀.ι.isIso_app U' (by simpa using hle)
  have h1' : RingHom.Smooth ((V₀.ι.appLE U' (V₀.ι ⁻¹ᵁ U') le_rfl).hom.comp (f.appLE ⊤ U' le_top).hom) := by
    rw [← CommRingCat.hom_comp, h2]; exact h1
  have h3 : RingHom.Smooth (f.appLE ⊤ U' le_top).hom :=
    (RingHom.Smooth.respectsIso.cancel_right_isIso _ _).mp h1'
  exact (RingHom.Smooth.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (CommRingCat.of D)).inv _).mpr h3

end EichlerShimuraIwahori.StructureMapSections
end
end
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace EichlerShimuraIwahori.GermAssociatedConstant
open EichlerShimuraIwahori.StructureMapSections

theorem cst_res {D : Type} [CommRing D] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of D)) {W W' : Z.Opens}
    (h : W' ≤ W) (c : D) : Z.presheaf.map (homOfLE h).op (phiD f W c) = phiD f W' c := by
  have e := Scheme.Hom.appLE_map f (U := ⊤) (V := W) (V' := W') le_top (homOfLE h).op
  exact congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of D)).inv c)) e

theorem germ_assoc {D : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] {ϖ : D} (hϖ : Irreducible ϖ)
    {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of D)) {V₀ U : Z.Opens} (hV : Smooth (V₀.ι ≫ f))
    (δ : Γ(Z, U)) (c : D) (hc : c ≠ 0) (hdv : δ ∣ phiD f U c) (x : Z) (hxU : x ∈ U) (hxV : x ∈ V₀) :
    ∃ b : ℕ, Associated (Z.presheaf.germ U x hxU δ) (Z.presheaf.germ U x hxU (phiD f U (ϖ ^ b))) := by
  obtain ⟨U', hU'a, hxU', hU'le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
    (show x ∈ U ⊓ V₀ from ⟨hxU, hxV⟩)
  have hU' : IsAffineOpen U' := hU'a
  let _ : Algebra D Γ(Z, U') := (phiD f U').toAlgebra
  have _ : Algebra.Smooth D Γ(Z, U') := smooth_structureMap_of_le f hV hU' (hU'le.trans inf_le_right)
  let _ : Algebra Γ(Z, U') (Z.presheaf.stalk x) := TopCat.Presheaf.algebra_section_stalk Z.presheaf ⟨x, hxU'⟩
  let p := (hU'.primeIdealOf ⟨x, hxU'⟩).asIdeal
  have _ : IsLocalization.AtPrime (Z.presheaf.stalk x) p := hU'.isLocalization_stalk ⟨x, hxU'⟩
  have _ : IsDomain (Z.presheaf.stalk x) := EichlerShimuraIwahori.LocalRingAssociatedPowers.dom_loc D p _
  have hcst : ∀ d : D, Z.presheaf.germ U x hxU (phiD f U d) =
      algebraMap Γ(Z, U') (Z.presheaf.stalk x) (algebraMap D Γ(Z, U') d) := by
    intro d
    rw [← TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE (hU'le.trans inf_le_left)) x hxU', cst_res]
    rfl
  set π := algebraMap Γ(Z, U') (Z.presheaf.stalk x) (algebraMap D Γ(Z, U') ϖ) with hπdef
  have h0 : π ≠ 0 := EichlerShimuraIwahori.LocalRingAssociatedPowers.ne_R p _ hϖ.ne_zero
  have hπ : IsUnit π ∨ (Ideal.span {π}).IsPrime := by
    by_cases hp : algebraMap D Γ(Z, U') ϖ ∈ p
    · exact Or.inr (EichlerShimuraIwahori.UniformizerPrimeInStalk.prime_R p _ hϖ hp)
    · exact Or.inl (IsLocalization.map_units _ (⟨_, hp⟩ : p.primeCompl))
  obtain ⟨a, u, hcu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  obtain ⟨g, hg⟩ := hdv
  set uR := algebraMap Γ(Z, U') (Z.presheaf.stalk x) (algebraMap D Γ(Z, U') (u : D))
  have hu : IsUnit uR := (u.isUnit.map _).map _
  have e1 : Z.presheaf.germ U x hxU δ * Z.presheaf.germ U x hxU g = uR * π ^ a := by
    rw [← map_mul, ← hg, hcst, hcu, map_mul, map_mul, map_pow, map_pow]
  have e2 : Z.presheaf.germ U x hxU δ * (Z.presheaf.germ U x hxU g * ↑hu.unit⁻¹) = π ^ a := by
    rw [← mul_assoc, e1, mul_right_comm, hu.mul_val_inv, one_mul]
  obtain ⟨b, hb⟩ := EichlerShimuraIwahori.LocalRingAssociatedPowers.assoc_pow h0 hπ a _ _ e2
  refine ⟨b, ?_⟩
  rw [hcst, map_pow, map_pow]
  exact hb

end EichlerShimuraIwahori.GermAssociatedConstant
end
end
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace EichlerShimuraIwahori.LocalContentOverDVR
open EichlerShimuraIwahori.StructureMapSections

theorem res_res {Z : Scheme.{0}} {A B C : Z.Opens} (i : Opposite.op A ⟶ Opposite.op B)
    (j : Opposite.op B ⟶ Opposite.op C) (s : Γ(Z, A)) :
    Z.presheaf.map j (Z.presheaf.map i s) = Z.presheaf.map (i ≫ j) s := by
  rw [Functor.map_comp, ConcreteCategory.comp_apply]

theorem open_assoc {Z : Scheme.{0}} {U : Z.Opens} (x : Z) (hx : x ∈ U) (δ e : Γ(Z, U))
    (h : Associated (Z.presheaf.germ U x hx δ) (Z.presheaf.germ U x hx e)) :
    ∃ W : Z.Opens, ∃ hW : W ≤ U, x ∈ W ∧
      Associated (Z.presheaf.map (homOfLE hW).op δ) (Z.presheaf.map (homOfLE hW).op e) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨W₁, hx1, s, hs⟩ := TopCat.Presheaf.exists_germ_eq Z.presheaf (w : Z.presheaf.stalk x)
  have hx2 : x ∈ U ⊓ W₁ := ⟨hx, hx1⟩
  have hg : Z.presheaf.germ (U ⊓ W₁) x hx2 (Z.presheaf.map (homOfLE inf_le_left).op δ *
      Z.presheaf.map (homOfLE inf_le_right).op s) =
      Z.presheaf.germ (U ⊓ W₁) x hx2 (Z.presheaf.map (homOfLE inf_le_left).op e) := by
    rw [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hs]
    exact hw
  obtain ⟨W₃, hx3, i1, i2, he⟩ := TopCat.Presheaf.germ_eq Z.presheaf x hx2 hx2 _ _ hg
  have hi : i2 = i1 := Subsingleton.elim _ _
  rw [hi] at he
  set s₃ := Z.presheaf.map i1.op (Z.presheaf.map (homOfLE inf_le_right).op s) with hs₃
  have hx4 : x ∈ Z.basicOpen s₃ := by
    rw [Scheme.mem_basicOpen _ _ x hx3, hs₃, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hs]
    exact w.isUnit
  have hW3 : Z.basicOpen s₃ ≤ W₃ := Z.basicOpen_le s₃
  have hWU : Z.basicOpen s₃ ≤ U := hW3.trans (i1.le.trans inf_le_left)
  refine ⟨Z.basicOpen s₃, hWU, hx4, ?_⟩
  have hu : IsUnit (Z.presheaf.map (homOfLE hW3).op s₃) :=
    RingedSpace.isUnit_res_basicOpen Z.toLocallyRingedSpace.toRingedSpace s₃
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  have he' := congrArg (Z.presheaf.map (homOfLE hW3).op) he
  simp only [map_mul, hs₃, res_res] at he' ⊢
  convert he' using 4
  all_goals congr 1

theorem local_content_dvr {D : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] {ϖ : D} (hϖ : Irreducible ϖ)
    {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of D)) {V₀ U : Z.Opens} (hV : Smooth (V₀.ι ≫ f))
    (δ : Γ(Z, U)) (c : D) (hc : c ≠ 0) (hdv : δ ∣ phiD f U c) (x : Z) (hxU : x ∈ U) (hxV : x ∈ V₀) :
    ∃ W : Z.Opens, ∃ h : W ≤ U ⊓ V₀, x ∈ W ∧ ∃ b : ℕ,
      Associated (Z.presheaf.map (homOfLE (h.trans inf_le_left)).op δ) (phiD f W (ϖ ^ b)) := by
  obtain ⟨b, hb⟩ := EichlerShimuraIwahori.GermAssociatedConstant.germ_assoc hϖ f hV δ c hc hdv x hxU hxV
  have hx1 : x ∈ U ⊓ V₀ := ⟨hxU, hxV⟩
  have hb' : Associated (Z.presheaf.germ (U ⊓ V₀) x hx1 (Z.presheaf.map (homOfLE inf_le_left).op δ))
      (Z.presheaf.germ (U ⊓ V₀) x hx1 (phiD f (U ⊓ V₀) (ϖ ^ b))) := by
    rw [← EichlerShimuraIwahori.GermAssociatedConstant.cst_res f (inf_le_left : U ⊓ V₀ ≤ U), TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply]
    exact hb
  obtain ⟨W, hW, hxW, hass⟩ := open_assoc x hx1 _ _ hb'
  refine ⟨W, hW, hxW, b, ?_⟩
  rw [res_res, EichlerShimuraIwahori.GermAssociatedConstant.cst_res] at hass
  exact hass

end EichlerShimuraIwahori.LocalContentOverDVR
end
end
section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
noncomputable section
namespace EichlerShimuraIwahori

theorem local_content_dvr₂ {D : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] {ϖ : D} (hϖ : Irreducible ϖ)
    {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of D)) {V₀ U : Z.Opens} (hV : Smooth (V₀.ι ≫ f))
    (δ : Γ(Z, U)) (c : D) (hc : c ≠ 0)
    (hdv : δ ∣ f.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of D)).inv c))
    (x : Z) (hxU : x ∈ U) (hxV : x ∈ V₀) :
    ∃ W : Z.Opens, ∃ h : W ≤ U ⊓ V₀, x ∈ W ∧ ∃ b : ℕ,
      Associated (Z.presheaf.map (homOfLE (h.trans inf_le_left)).op δ)
        (f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (CommRingCat.of D)).inv (ϖ ^ b))) :=
  EichlerShimuraIwahori.LocalContentOverDVR.local_content_dvr hϖ f hV δ c hc hdv x hxU hxV

theorem local_content_localization_integers {k : CharactersWithLocalConditions.Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {ϖ : UnitarySimilitudeShimura.LocalizedIntegers w} (hϖ : Irreducible ϖ)
    {Z : UnitarySimilitudeShimura.SmallScheme₃} (f : Z ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) {V₀ U : Z.Opens} (hV : Smooth (V₀.ι ≫ f))
    (δ : Γ(Z, U)) (c : UnitarySimilitudeShimura.LocalizedIntegers w) (hc : c ≠ 0)
    (hdv : δ ∣ f.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of (UnitarySimilitudeShimura.LocalizedIntegers w))).inv c))
    (x : Z) (hxU : x ∈ U) (hxV : x ∈ V₀) :
    ∃ W : Z.Opens, ∃ h : W ≤ U ⊓ V₀, x ∈ W ∧ ∃ b : ℕ,
      Associated (Z.presheaf.map (homOfLE (h.trans inf_le_left)).op δ)
        (f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (CommRingCat.of (UnitarySimilitudeShimura.LocalizedIntegers w))).inv (ϖ ^ b))) := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) w.ne_bot (UnitarySimilitudeShimura.LocalizedIntegers w)
  exact local_content_dvr₂ hϖ f hV δ c hc hdv x hxU hxV

end EichlerShimuraIwahori

end
end
