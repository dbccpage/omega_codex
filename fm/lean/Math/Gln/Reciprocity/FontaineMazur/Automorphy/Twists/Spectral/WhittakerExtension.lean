import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.FamilyDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.FamilyDefs

noncomputable section

open NumberField MeasureTheory Matrix Filter Topology UnitaryLift
open SymplecticTransfer (UniT supA eA rt schur lastZ normalizedHaar qv FSmooth IsCasselmanShalika δnh)
open AdelicSymplecticBasics (Fv)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists.Outer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r q₁ q : ℕ} {v : V E} {χ : Psi v} {x z : SemilocalCompletion v}

def Multiple (q : ℕ) (x : SemilocalCompletion v) : Prop := ∀ w, ‖evO w x‖ ≤ ‖(q : Fv E w.1)‖

namespace Multiple

theorem zero : Multiple q (0 : SemilocalCompletion v) := fun w => by simp

theorem add (hx : Multiple q x) (hz : Multiple q z) : Multiple q (x + z) := fun w => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx w) (hz w))

theorem sum {ι : Type} [Fintype ι] {x : ι → SemilocalCompletion v} (h : ∀ i, Multiple q (x i)) : Multiple q (∑ i, x i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => h i

theorem mul_right (hx : Multiple q x) (hz : ‖z‖ ≤ 1) : Multiple q (x * z) := fun w => by
  grw [map_mul, norm_mul, hx w, norm_semilocalEval_le, hz, mul_one]

theorem mul_left (hx : Multiple q x) (hz : ‖z‖ ≤ 1) : Multiple q (z * x) := mul_comm x z ▸ hx.mul_right hz

theorem conj (hx : Multiple q x) : Multiple q (star x) := fun w => by
  have := norm_semilocalEval_star w (q : SemilocalCompletion v)
  simp only [star_natCast, map_natCast] at this
  rw [norm_semilocalEval_star, this]; exact hx _

theorem of_dvd (hx : Multiple q x) (h : q₁ ∣ q) : Multiple q₁ x := fun w => by
  obtain ⟨d, rfl⟩ := h
  grw [hx w, Nat.cast_mul, norm_mul, IsUltrametricDist.norm_natCast_le_one _ d, mul_one]

theorem norm_mul_le (hx : Multiple q x) (hz : ‖q * z‖ ≤ 1) : ‖z * x‖ ≤ 1 := semilocalCompletion_norm_le_iff.2 fun w => by
  grw [← semilocalCompletion_norm_le_iff.1 hz w, map_mul, norm_mul, hx w]
  simp [mul_comm]

end Multiple

theorem inLevelAt_iff {k : LocalOddUnitary r v} : InLevelAt q₁ q k ↔ k ∈ OddUnitaryIntegralPoints r v ∧ (∀ j, Multiple q (mat k (.inr ()) (.inl j))) ∧
    (∀ i, Multiple q (mat k (.inl i) (.inr ()))) ∧ Multiple q₁ (mat k (.inr ()) (.inr ()) - 1) :=
  ⟨fun h => ⟨h.1, fun j w => h.2 w j, fun j w => h.3 w j, fun w => by simpa using h.4 w⟩,
    fun h => ⟨h.1, fun w j => h.2.1 j w, fun w j => h.2.2.1 j w, fun w => by simpa using h.2.2.2 w⟩⟩

theorem inLevelAt_of_mem_congruenceSubgroup (h : q₁ ∣ q) {k : LocalOddUnitary r v} (hk : k ∈ PrincipalCongruenceOddUnitary r v q) : InLevelAt q₁ q k := by
  obtain ⟨int, near : ∀ a b, Multiple q _⟩ := mem_oddUnitaryCongruenceSubgroup_iff.1 hk
  exact inLevelAt_iff.2 ⟨int, fun j => by simpa using near (.inr ()) (.inl j),
    fun j => by simpa using near (.inl j) (.inr ()), by simpa using (near (.inr ()) (.inr ())).of_dvd h⟩

theorem mat_inv_apply {A : Type} [CommRing A] [StarRing A] (a : GG r A) (i j) :
    mat a⁻¹ i j = star (mat a (j.map .swap id) (i.map .swap id)) := by
  have h (i j) : OddFormMatrix r A i j = if j = i.map .swap id then 1 else 0 := by
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [OddFormMatrix, EvenFormMatrix, one_apply, eq_comm]
  have left (g : Matrix (OddUnitaryIndex r) (OddUnitaryIndex r) A) (i j) : (OddFormMatrix r A * g) i j = g (i.map .swap id) j := by
    simp only [mul_apply, h, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
  rw [mat_inv oddFormMatrix_mul_self, Matrix.mul_assoc, left, ← left (mat a), ← conjTranspose_apply, conjTranspose_mul, oddFormMatrix_conjTranspose]

variable (r v) in
def level (h : q₁ ∣ q) : Subgroup (LocalOddUnitary r v) where
  carrier := {k | InLevelAt q₁ q k}
  one_mem' := inLevelAt_of_mem_congruenceSubgroup h (one_mem _)
  mul_mem' {a b} ha hb := by
    obtain ⟨a0, a1, a2, a3⟩ := inLevelAt_iff.1 ha
    obtain ⟨b0, b1, b2, b3⟩ := inLevelAt_iff.1 hb
    have ia := mem_oddUnitaryIntegralPoints_iff.1 a0; have ib := mem_oddUnitaryIntegralPoints_iff.1 b0
    have eq (i j) : mat (a * b) i j = ∑ l, mat a i (.inl l) * mat b (.inl l) j + mat a i (.inr ()) * mat b (.inr ()) j := by
      change (mat a * mat b) i j = _
      rw [mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    refine inLevelAt_iff.2 ⟨mul_mem a0 b0, fun j => ?_, fun i => ?_, ?_⟩ <;> rw [eq]
    · exact .add (.sum fun l => (a1 l).mul_right (ib ..)) ((b1 j).mul_left (ia ..))
    · exact .add (.sum fun l => (b2 l).mul_left (ia ..)) ((a2 i).mul_right (ib ..))
    · convert (((Multiple.sum fun l => (a1 l).mul_right (ib (.inl l) (.inr ()))).of_dvd h).add
        (a3.mul_right (ib (.inr ()) (.inr ())))).add b3 using 1
      ring
  inv_mem' {a} ha := by
    obtain ⟨a0, a1, a2, a3⟩ := inLevelAt_iff.1 ha
    have eq := mat_inv_apply a
    refine inLevelAt_iff.2 ⟨inv_mem a0, fun j => ?_, fun i => ?_, ?_⟩ <;> rw [eq]
    exacts [(a2 _).conj, (a1 _).conj, by simpa using a3.conj]

theorem isOpen_level (h : q₁ ∣ q) (hq : q ≠ 0) : IsOpen (level r v h : Set (LocalOddUnitary r v)) :=
  Subgroup.isOpen_mono (fun _ => inLevelAt_of_mem_congruenceSubgroup h) (isOpen_oddUnitaryCongruenceSubgroup hq)

theorem exists_of_mul_eq {u k : LocalOddUnitary r v} {y y' : LocalSiegelLevi r v} (hu : u ∈ OddUnitaryBorelRadical r (SemilocalCompletion v)) (hk : k ∈ OddUnitaryIntegralPoints r v)
    (e : u * mG y = mG y' * k) : ∃ ν : LocalSiegelLevi r v, UniT ν ∧ y'⁻¹ * (ν * y) ∈ SemilocalIntegralGL (Fin r) v ∧
      whittakerArgument u = supA ν.val - (eA r _ ᵥ* y.val) ⬝ᵥ star fun j => mat k (.inr ()) (.inl (.inr j)) := by
  obtain ⟨ν, ξ, b, h, hν, rfl⟩ := mem_oddUnitaryBorelRadical_iff_levi_mul.1 hu
  have eq : k = mG (y'⁻¹ * (ν * y)) * (mG y⁻¹ * uG ξ b h * (mG y⁻¹)⁻¹) := by
    rw [← inv_mul_eq_of_eq_mul e]; simp only [oddLevi_mul, oddLevi_inv]; group
  rw [oddLevi_conj_oddUnipotent] at eq
  refine ⟨ν, hν, ((mG_mul_mem_KG_iff_of_mem_UQ (oddUnipotent_mem_UQ _ _ _)).1 (eq ▸ hk)).1, ?_⟩
  have row (a : LocalSiegelLevi r v) (ξ b h) : (fun j => mat (mG a * uG ξ b h) (.inr ()) (.inl (.inr j))) = ξ := by
    ext j
    change (mat (mG a) * mat (uG ξ b h)) _ _ = _
    rw [mat_oddLevi, mat_oddUnipotent]; simp [fromBlocks_multiply]
  rw [eq, row, whittakerArg_unitriangular_mul_oddUnipotent hν, star_vecMul, conjTranspose_conjTranspose, dotProduct_mulVec, vecMul_vecMul,
    Units.mul_inv, vecMul_one]

structure Extends (χ : Psi v) (q₁ q : ℕ) (W : FnL r v) : Prop where
  odd : UnitaryLift.Odd χ
  dvd : q₁ ∣ q
  ne_zero : q ≠ 0
  whittaker : WhL χ W
  spherical : ∀ y, ∀ k ∈ SemilocalIntegralGL (Fin r) v, W (y * k) = W y
  lastRow : ∀ y, W y ≠ 0 → ∀ j, ‖q * (eA r _ ᵥ* y.val) j‖ ≤ 1

def extension (χ : Psi v) (q₁ q : ℕ) (W : FnL r v) (g : LocalOddUnitary r v) : ℂ :=
  if h : ∃ z : LocalOddUnitary r v × LocalSiegelLevi r v, z.1 ∈ OddUnitaryBorelRadical r (SemilocalCompletion v) ∧ ∃ k, InLevelAt q₁ q k ∧ g = z.1 * mG z.2 * k then
    semilocalAddChar₂ χ (whittakerArgument h.choose.1) * W h.choose.2 else 0

variable {W : FnL r v} {g u k : LocalOddUnitary r v}

theorem exists_of_extension_ne_zero (h : extension χ q₁ q W g ≠ 0) :
    ∃ u ∈ OddUnitaryBorelRadical r (SemilocalCompletion v), ∃ y k, InLevelAt q₁ q k ∧ W y ≠ 0 ∧ g = u * mG y * k := by
  obtain ⟨ex, ne⟩ := dite_ne_right_iff.1 h
  obtain ⟨hu, k, hk, e⟩ := ex.choose_spec
  exact ⟨_, hu, _, k, hk, right_ne_zero_of_mul ne, e⟩

theorem continuous_extension {W : ℝ → FnL r v} (h : ∀ y, Continuous (W · y)) (g : LocalOddUnitary r v) :
    Continuous fun τ => extension χ q₁ q (W τ) g := by
  unfold extension
  split_ifs
  exacts [continuous_const.mul (h _), continuous_const]

namespace Extends

variable (h : Extends χ q₁ q W)
include h

theorem eq_of_mul_eq {y y' : LocalSiegelLevi r v} (hu : u ∈ OddUnitaryBorelRadical r (SemilocalCompletion v)) (hk : InLevelAt q₁ q k) (e : u * mG y = mG y' * k) :
    W y' = semilocalAddChar₂ χ (whittakerArgument u) * W y := by
  obtain ⟨ν, hν, mem, eq⟩ := exists_of_mul_eq hu hk.1 e
  rw [← h.spherical y' _ mem, mul_inv_cancel_left, h.whittaker ν hν, eq, sub_eq_add_neg, semilocalAddChar_add₂]
  by_cases zero : W y = 0
  · simp [zero]
  rw [semilocalChar_eq_one_of_norm_le_one h.odd (x := -_), mul_one]
  rw [norm_neg]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ =>
    ((inLevelAt_iff.1 hk).2.1 _).conj.norm_mul_le (h.lastRow y zero j)

theorem apply (hu : u ∈ OddUnitaryBorelRadical r (SemilocalCompletion v)) (y : LocalSiegelLevi r v) (hk : InLevelAt q₁ q k) :
    extension χ q₁ q W (u * mG y * k) = semilocalAddChar₂ χ (whittakerArgument u) * W y := by
  have ex : ∃ z : LocalOddUnitary r v × LocalSiegelLevi r v, z.1 ∈ OddUnitaryBorelRadical r (SemilocalCompletion v) ∧ ∃ k', InLevelAt q₁ q k' ∧ u * mG y * k = z.1 * mG z.2 * k' :=
    ⟨(u, y), hu, k, hk, rfl⟩
  obtain ⟨hu', k', hk', e⟩ := ex.choose_spec
  rw [extension, dif_pos ex]
  generalize ex.choose = z at hu' e ⊢
  have mem := mul_mem (inv_mem hu') hu
  rw [h.eq_of_mul_eq (y := y) (y' := z.2) mem ((level r v h.dvd).mul_mem hk' ((level r v h.dvd).inv_mem hk))
    (by rw [mul_assoc, eq_mul_inv_of_mul_eq e]; group), ← mul_assoc, ← semilocalAddChar_add₂, ← whittakerArg_mul₂ hu' mem, mul_inv_cancel_left]

theorem apply_levi (y : LocalSiegelLevi r v) (hk : InLevelAt q₁ q k) : extension χ q₁ q W (mG y * k) = W y := by
  simpa only [one_mul, whittakerArg_one₂, semilocalAddChar_zero₂] using h.apply (one_mem _) y hk

theorem mul_mul (hu : u ∈ OddUnitaryBorelRadical r (SemilocalCompletion v)) (g : LocalOddUnitary r v) (hk : InLevelAt q₁ q k) :
    extension χ q₁ q W (u * g * k) = semilocalAddChar₂ χ (whittakerArgument u) * extension χ q₁ q W g := by
  have key {u k g} (hu : u ∈ OddUnitaryBorelRadical r (SemilocalCompletion v)) (hk : InLevelAt q₁ q k) (ne : extension χ q₁ q W g ≠ 0) :
      extension χ q₁ q W (u * g * k) = semilocalAddChar₂ χ (whittakerArgument u) * extension χ q₁ q W g := by
    obtain ⟨u', hu', y, k', hk', -, rfl⟩ := exists_of_extension_ne_zero ne
    rw [h.apply hu' y hk', ← mul_assoc (semilocalAddChar₂ ..), ← semilocalAddChar_add₂, ← whittakerArg_mul₂ hu hu',
      ← h.apply (mul_mem hu hu') y ((level r v h.dvd).mul_mem hk' hk)]
    simp only [mul_assoc]
  by_cases zero : extension χ q₁ q W g = 0
  · rw [zero, mul_zero]
    by_contra ne
    have := key (inv_mem hu) ((level r v h.dvd).inv_mem hk) ne
    rw [show u⁻¹ * (u * g * k) * k⁻¹ = g by group, zero] at this
    exact mul_ne_zero (semilocalAddChar_ne_zero _) ne this.symm
  · exact key hu hk zero

theorem mul_left (hu : u ∈ OddUnitaryBorelRadical r (SemilocalCompletion v)) (g : LocalOddUnitary r v) :
    extension χ q₁ q W (u * g) = semilocalAddChar₂ χ (whittakerArgument u) * extension χ q₁ q W g := by
  simpa only [mul_one] using h.mul_mul hu g (level r v h.dvd).one_mem

theorem mul_right (g : LocalOddUnitary r v) (hk : InLevelAt q₁ q k) : extension χ q₁ q W (g * k) = extension χ q₁ q W g := by
  simpa only [one_mul, whittakerArg_one₂, semilocalAddChar_zero₂] using h.mul_mul (one_mem _) g hk

end Extends

theorem isOpen_fixing {H ι : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {J : Subgroup H}
    (hJ : IsOpen (J : Set H)) {F : ι → H → ℂ} (h : ∀ i g, ∀ k ∈ J, F i (g * k) = F i g) :
    IsOpen {k | ∀ i, rt k (F i) = F i} :=
  isOpen_iff_forall_mem_open.2 fun k hk => ⟨(k⁻¹ * ·) ⁻¹' J, fun j hj i => funext fun g =>
    Eq.trans (by simpa [rt, mul_assoc] using h i (g * k) _ hj) (congrFun (hk i) g), hJ.preimage (by fun_prop), by simp⟩

theorem Extends.smooth (h : Extends χ q₁ q W) : FSmooth (extension χ q₁ q W) := by
  simpa [FSmooth] using isOpen_fixing (isOpen_level h.dvd h.ne_zero) (F := fun _ : Unit => extension χ q₁ q W)
    fun _ g _ => h.mul_right g

theorem exists_fixed_pairing_eq {J : Subgroup (LocalOddUnitary r v)} (hJ : IsOpen (J : Set (LocalOddUnitary r v))) (le : J ≤ OddUnitaryIntegralPoints r v)
    {𝒲 : Submodule ℂ (LocalOddUnitary r v → ℂ)} (h𝒲 : IsUnitaryWhittakerModel χ 𝒲) {W : LocalOddUnitary r v → ℂ} (hW : W ∈ 𝒲) :
    ∃ W' ∈ 𝒲, (∀ k ∈ J, rt k W' = W') ∧ ∀ F, FSmooth F → (∀ g, ∀ k ∈ J, F (g * k) = F g) → OddUnitaryWhittakerIntegral W F = OddUnitaryWhittakerIntegral W' F := by
  have cpt : IsCompact (J : Set (LocalOddUnitary r v)) := isCompact_oddIntegralSubgroup.of_isClosed_subset (J.isClosed_of_isOpen hJ) le
  have : CompactSpace J := isCompact_iff_compactSpace.1 cpt
  have : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set (LocalOddUnitary r v))
  obtain ⟨_, one⟩ := UnitaryConverseTheorem.SectionFamilyProducts.haarN_univ_isHaarMeasure_and_mass_one J cpt
  obtain ⟨_, one'⟩ := UnitaryConverseTheorem.SectionFamilyProducts.haarN_univ_isHaarMeasure_and_mass_one (OddUnitaryIntegralPoints r v) isCompact_oddIntegralSubgroup
  have := IsProbabilityMeasure.mk one; have := IsProbabilityMeasure.mk one'
  have : (normalizedHaar (OddUnitaryIntegralPoints r v) Set.univ).IsMulRightInvariant := ⟨fun k =>
    have := Measure.isProbabilityMeasure_map (μ := normalizedHaar (OddUnitaryIntegralPoints r v) Set.univ) (measurable_mul_const k).aemeasurable
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  refine ⟨subgroupAverage J W, UnitaryConverseTheorem.SectionFamilyProducts.compact_average_mem_of_rInv J cpt h𝒲.1.1 h𝒲.1.2.2.1 hW, fun k hk => funext fun g => ?_, fun F hF fix => ?_⟩
  · simpa only [rt, subgroupAverage, Subgroup.coe_mul, mul_assoc] using
      integral_mul_left_eq_self (μ := normalizedHaar J Set.univ) (fun j => W (g * j.1)) ⟨k, hk⟩
  refine tsum_congr fun d => congrArg _ ?_
  generalize d.out = t
  have := UnitaryConverseTheorem.SectionFamilyProducts.continuous_of_fSmooth hF; have := UnitaryConverseTheorem.SectionFamilyProducts.continuous_of_fSmooth (h𝒲.1.2.2.1 W hW)
  have eq (j : J) := integral_mul_right_eq_self (μ := normalizedHaar (OddUnitaryIntegralPoints r v) Set.univ) (fun k => W (t * k.1) * F (t * k.1))
    ⟨j, le j.2⟩
  simp only [Subgroup.coe_mul, ← mul_assoc, fix _ _ (Subtype.prop (p := (· ∈ J)) _)] at eq
  simp only [subgroupAverage, ← integral_mul_const]
  rw [integral_integral_swap (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
  simp only [eq, integral_const, probReal_univ, one_smul]

theorem quotientIntegral_eq_tsum (ok : IsUnramifiedAdditiveDatum χ) {f : LocalOddUnitary r v → ℂ} (left : ∀ u ∈ OddUnitaryBorelRadical r (SemilocalCompletion v), ∀ g, f (u * g) = f g)
    (right : ∀ g, ∀ k ∈ OddUnitaryIntegralPoints r v, f (g * k) = f g)
    (supp : ∀ g, f g ≠ 0 → ∃ μ, ∃ u ∈ OddUnitaryBorelRadical r (SemilocalCompletion v), ∃ k ∈ OddUnitaryIntegralPoints r v, g = u * mG (tA μ) * k) :
    doubleCosetNormIntegral (OddUnitaryBorelRadical r _) (OddUnitaryIntegralPoints r v) f = ∑' μ, ‖(δG μ ^ 2 : ℂ)⁻¹ * f (mG (tA μ))‖ₑ ∧
      doubleCosetIntegral (OddUnitaryBorelRadical r _) (OddUnitaryIntegralPoints r v) f = ∑' μ, (δG μ ^ 2 : ℂ)⁻¹ * f (mG (tA μ)) := by
  have := IsProbabilityMeasure.mk (UnitaryConverseTheorem.SectionFamilyProducts.haarN_univ_isHaarMeasure_and_mass_one (OddUnitaryIntegralPoints r v) isCompact_oddIntegralSubgroup).2
  let cell (μ : LocalCocharacter r v) := DoubleCoset.mk (OddUnitaryBorelRadical r (SemilocalCompletion v)) (OddUnitaryIntegralPoints r v) (mG (tA μ))
  have inj : Function.Injective cell := fun μ μ' e => by
    obtain ⟨u, hu, k, hk, e⟩ := (DoubleCoset.eq ..).1 e
    obtain ⟨ν, hν, mem, -⟩ := exists_of_mul_eq hu (inv_mem hk) (eq_mul_inv_of_mul_eq e.symm)
    exact iwasawa_levi_cocharacter_unique hν (u' := 1) (fun _ _ _ => rfl) (one_mem _) mem (by group)
  have range (d : DoubleCoset.Quotient (OddUnitaryBorelRadical r (SemilocalCompletion v) : Set (LocalOddUnitary r v)) (OddUnitaryIntegralPoints r v)) (h : f d.out ≠ 0) : d ∈ Set.range cell :=
    (supp _ h).imp fun μ e => ((DoubleCoset.eq ..).2 e).trans d.out_eq
  have val (μ) : doubleCosetVolume (OddUnitaryBorelRadical r _) (OddUnitaryIntegralPoints r v) (cell μ).out = .ofReal (δG μ ^ 2) ∧ f (cell μ).out = f (mG (tA μ)) := by
    obtain ⟨u, k, hu, hk, e⟩ := CompatibilityTheory.DoubleCoset.mk_out_eq_mul (OddUnitaryBorelRadical r (SemilocalCompletion v)) (OddUnitaryIntegralPoints r v) (mG (tA μ))
    rw [show (cell μ).out = _ from e, doubleCosetVolume_mul_mul (isClosed_unitaryUnipotentRadical _) isOpen_oddIntegralSubgroup isCompact_oddIntegralSubgroup inferInstance hu hk, right _ _ hk,
      left _ hu, ← conjugateVolume_oddBorelRadical_torus ok μ 1, anisotropicUnitary_one, mul_one]
    exact ⟨rfl, rfl⟩
  have const (g) (k : OddUnitaryIntegralPoints r v) := right g k k.2
  simp only [doubleCosetNormIntegral, doubleCosetIntegral, const, integral_const, probReal_univ, one_smul, lintegral_const, measure_univ, mul_one]
  constructor <;> rw [← inj.tsum_eq fun d hd => range d fun e => hd (by simp [e])] <;>
    refine tsum_congr fun μ => ?_ <;> rw [(val μ).1, (val μ).2]
  · rw [enorm_mul, ← ofReal_norm (_ : ℂ)⁻¹, ← ENNReal.ofReal_inv_of_pos (pow_pos (δG_pos' μ) 2)]; simp
  · rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.ofReal_pow]

end FontaineMazurTheory.Automorphy.Twists.Outer
