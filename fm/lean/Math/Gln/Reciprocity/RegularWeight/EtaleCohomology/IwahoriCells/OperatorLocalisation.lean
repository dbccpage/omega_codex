import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.ForMathlib.Compatibility.MemLp
section
open scoped IsMulCommutative
noncomputable section
namespace NearbyCycles
namespace OperatorRingLocalisation
open MvPolynomial

theorem evalHom {σ S : Type*} [CommRing S] (f : MvPolynomial σ ℤ →+* S) (p : MvPolynomial σ ℤ) :
    f p = aeval (fun g => f (X g)) p := by
  have h := DFunLike.congr_fun (MvPolynomial.aeval_unique f.toIntAlgHom) p
  exact h

theorem map_C_eq_intCast {σ S : Type*} [Ring S] (f : MvPolynomial σ ℤ →+* S) (c : ℤ) : f (C c) = c := by
  simp

theorem locEq {A : Type*} [CommRing A] (v : A) {x y : A} (s : Localization.Away v)
    (h : algebraMap A (Localization.Away v) x = algebraMap A _ y * s) :
    ∃ (k : ℕ) (s₀ : A), v ^ k * x = s₀ * y := by
  obtain ⟨⟨s₀, ⟨_, k, rfl⟩⟩, hs⟩ := IsLocalization.mk'_surjective (Submonoid.powers v) s
  subst hs
  have hk : algebraMap A (Localization.Away v) (v ^ k) *
      IsLocalization.mk' (Localization.Away v) s₀ (⟨v ^ k, k, rfl⟩ : Submonoid.powers v) = algebraMap A _ s₀ :=
    IsLocalization.mk'_spec' (M := Submonoid.powers v) (Localization.Away v) s₀ ⟨v ^ k, k, rfl⟩
  have h2 : algebraMap A (Localization.Away v) (v ^ k * x) = algebraMap A _ (s₀ * y) := by
    rw [map_mul, map_mul]
    linear_combination (algebraMap A (Localization.Away v) (v ^ k)) * h + (algebraMap A _ y) * hk
  obtain ⟨⟨_, j, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers v) h2
  refine ⟨j + k, v ^ j * s₀, ?_⟩
  have hc' : v ^ j * (v ^ k * x) = v ^ j * (s₀ * y) := hc
  rw [pow_add, mul_assoc, hc', mul_assoc]

theorem exists_pow_mul_smul_eq_zero_of_factor {Λ : Type} [CommRing Λ] {M : Type*} [AddCommGroup M] [Module Λ M] {A : Type*} [CommRing A]
    (ι : A →+* Module.End Λ M) (w w' x y r s : A) (k k₂ : ℕ) (hy : ∀ z, ∃ m : ℕ, ι (w ^ m * y) z = 0)
    (hx : w' ^ k * x = s * y) (hw : w' ^ k₂ = r * w) : ∀ z, ∃ m : ℕ, ι (w' ^ m * x) z = 0 := by
  intro z
  obtain ⟨m, hm⟩ := hy z
  refine ⟨k₂ * m + k, ?_⟩
  have e : w' ^ (k₂ * m + k) * x = (r ^ m * s) * (w ^ m * y) := by
    rw [pow_add, mul_assoc, hx, pow_mul, hw, mul_pow]; ring
  rw [e, map_mul, Module.End.mul_apply, hm, map_zero]

end OperatorRingLocalisation
open OperatorRingLocalisation MvPolynomial in
theorem stA7 (Λ : Type) [CommRing Λ] : SwapAlgebra Λ := by
  intro Gn _ _ i g₁ g₂ q e a c Q QP H hq M _ _ ρ ρP hP hT hrel N
  let s : Set (Module.End Λ M) := Set.range (fun o : Option Gn => o.elim (ρP (X none)) fun g => ρ (X g))
  have hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    have key : ∀ g, ρ (X g) * ρP (X none) = ρP (X none) * ρ (X g) := by
      intro g
      by_cases h : g = i
      · rw [h]; exact hT
      · rw [← hP ⟨g, h⟩, ← map_mul, ← map_mul, mul_comm]
    rintro _ ⟨o, rfl⟩ _ ⟨o', rfl⟩
    cases o <;> cases o'
    · rfl
    · exact (key _).symm
    · exact key _
    · exact ((Commute.all (X _) (X _)).map ρ).eq
  have hmc := CompatibilityTheory.Algebra.isMulCommutative_adjoin Λ hcomm
  let _ : CommRing (Algebra.adjoin Λ s) := inferInstance
  let Xa : Gn → Algebra.adjoin Λ s := fun g => ⟨ρ (X g), Algebra.subset_adjoin ⟨some g, rfl⟩⟩
  let Ta : Algebra.adjoin Λ s := ⟨ρP (X none), Algebra.subset_adjoin ⟨none, rfl⟩⟩
  let φ : MvPolynomial Gn ℤ →+* Algebra.adjoin Λ s := (aeval Xa).toRingHom
  let φP : MvPolynomial (Option {g // g ≠ i}) ℤ →+* Algebra.adjoin Λ s :=
    (aeval fun o : Option {g // g ≠ i} => o.elim Ta fun g => Xa g.1).toRingHom
  let ι : Algebra.adjoin Λ s →+* Module.End Λ M := (Algebra.adjoin Λ s).val.toRingHom
  have hinj : Function.Injective ι := Subtype.val_injective
  have hφ : ∀ p, ι (φ p) = ρ p := by
    intro p
    have e : ι.comp φ = ρ := MvPolynomial.ringHom_ext (fun r => by rw [map_C_eq_intCast, map_C_eq_intCast]) (fun g => by simp [φ, ι, Xa])
    exact RingHom.congr_fun e p
  have hφP : ∀ p, ι (φP p) = ρP p := by
    intro p
    have e : ι.comp φP = ρP := MvPolynomial.ringHom_ext (fun r => by rw [map_C_eq_intCast, map_C_eq_intCast]) (fun o => by
      cases o
      · simp [φP, ι, Ta]
      · simp [φP, ι, Xa, hP])
    exact RingHom.congr_fun e p
  have hPA : ∀ g : {g // g ≠ i}, φP (X (some g)) = φ (X g.1) := by intro g; simp [φP, φ, Xa]
  have hrelA : φ (X i) * φP (X none) = (a : Algebra.adjoin Λ s) * φ (X i) ^ 2 +
      ((q : ℕ) : Algebra.adjoin Λ s) ^ e * (φ (X g₁.1) * φ (X g₂.1)) := by
    have h1 : ι (φ (X i) * φP (X none)) = ι (φ (C a * X i ^ 2 + (q : MvPolynomial Gn ℤ) ^ e * (X g₁.1 * X g₂.1))) := by
      rw [map_mul, hφ, hφP, hφ]; exact hrel
    rw [hinj h1]
    simp only [map_add, map_mul, map_pow, map_natCast, map_C_eq_intCast]
  let v : Algebra.adjoin Λ s := φP (∏ g, X (some g))
  have hv : v = ∏ g : {g // g ≠ i}, φ (X g.1) := by simp only [v, map_prod, hPA]
  have hu : φ (∏ g, X g) = φ (X i) * v := by rw [map_prod, Fintype.prod_eq_mul_prod_subtype_ne _ i, hv]
  have hdv : ∀ g : {g // g ≠ i}, φ (X g.1) ∣ v := fun g => hv ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ g)
  have hqA : IsUnit ((q : ℕ) : Algebra.adjoin Λ s) := by simpa using hq.map (algebraMap Λ (Algebra.adjoin Λ s))
  have hv3 : v ^ 3 = (Classical.choose (hdv g₁) * Classical.choose (hdv g₂) * Classical.choose (hqA.pow e).exists_right_inv *
      (φP (X none) - a * φ (X i))) * φ (∏ g, X g) := by
    have hc1 := Classical.choose_spec (hdv g₁)
    have hc2 := Classical.choose_spec (hdv g₂)
    have hqi := Classical.choose_spec (hqA.pow e).exists_right_inv
    rw [hu]
    linear_combination (v * v) * hc1 + (φ (X g₁.1) * Classical.choose (hdv g₁) * v) * hc2 -
      (Classical.choose (hdv g₁) * Classical.choose (hdv g₂) * v * φ (X g₁.1) * φ (X g₂.1)) * hqi -
      (Classical.choose (hdv g₁) * Classical.choose (hdv g₂) * v * Classical.choose (hqA.pow e).exists_right_inv) * hrelA
  let ψ : MvPolynomial Gn ℤ →+* Localization.Away v := (algebraMap _ _).comp φ
  let ψP : MvPolynomial (Option {g // g ≠ i}) ℤ →+* Localization.Away v := (algebraMap _ _).comp φP
  have hvR : IsUnit (algebraMap _ (Localization.Away v) v) := IsLocalization.Away.algebraMap_isUnit v
  have hqR : IsUnit ((q : ℕ) : Localization.Away v) := by simpa using hqA.map (algebraMap _ (Localization.Away v))
  have hrR : ψ (X i) * ψP (X none) = (a : Localization.Away v) * ψ (X i) ^ 2 +
      ((q : ℕ) : Localization.Away v) ^ e * (ψ (X g₁.1) * ψ (X g₂.1)) := by
    have h1 := congrArg (algebraMap _ (Localization.Away v)) hrelA
    simp only [ψ, ψP, RingHom.comp_apply]
    simpa only [map_mul, map_add, map_pow, map_natCast, map_intCast] using h1
  have hne : ∀ g : {g // g ≠ i}, IsUnit (ψ (X g.1)) := fun g =>
    isUnit_of_dvd_unit (map_dvd (algebraMap _ (Localization.Away v)) (hdv g)) hvR
  have hunit : ∀ g, IsUnit (ψ (X g)) := by
    intro g
    by_cases h : g = i
    · rw [h]
      have h2 : ψ (X i) * (ψP (X none) - a * ψ (X i)) = ((q : ℕ) : Localization.Away v) ^ e * (ψ (X g₁.1) * ψ (X g₂.1)) := by
        linear_combination hrR
      exact isUnit_of_mul_isUnit_left (h2 ▸ (hqR.pow e).mul ((hne g₁).mul (hne g₂)))
    · exact hne ⟨g, h⟩
  obtain ⟨hA, hD⟩ := H (Localization.Away v) (fun g => (hunit g).unit) (ψP (X none)) hqR (by
    simp only [IsUnit.unit_spec]; exact hrR)
  simp only [IsUnit.unit_spec] at hA hD
  have eo : (fun o : Option {g // g ≠ i} => o.elim (ψP (X none)) fun g => ψ (X g.1)) = fun o => ψP (X o) := by
    funext o
    cases o
    · rfl
    · simp only [Option.elim, ψ, ψP, RingHom.comp_apply, hPA]
  rw [eo] at hA
  have hA' : Associated (ψP QP) (ψ Q) := by
    rw [evalHom ψP QP, evalHom ψ Q]; exact hA
  have hD' : ψP (X none ^ 2 - C c * (X (some g₁) * X (some g₂))) ∣ ψ Q := by
    have e1 : ψP (X none ^ 2 - C c * (X (some g₁) * X (some g₂))) =
        ψP (X none) ^ 2 - (c : Localization.Away v) * (ψ (X g₁.1) * ψ (X g₂.1)) := by
      simp only [map_sub, map_mul, map_pow, map_C_eq_intCast, ψ, ψP, RingHom.comp_apply, hPA, map_intCast]
    rw [e1, evalHom ψ Q]; exact hD
  refine ⟨fun hK => ?_, fun hK => ?_⟩
  · obtain ⟨w, hw⟩ := (hA'.pow_pow (n := N)).symm
    obtain ⟨k, s₀, hk⟩ := locEq v (x := φP (QP ^ N)) (y := φ (Q ^ N)) (w : Localization.Away v) (by
      rw [map_pow φP, map_pow φ, map_pow, map_pow]; exact hw.symm)
    have hy : ∀ z, ∃ m : ℕ, ι (φ (∏ g, X g) ^ m * φ (Q ^ N)) z = 0 := by
      intro z
      obtain ⟨m, hm⟩ := hK z
      exact ⟨m, by rw [← map_pow, ← map_mul, hφ]; exact hm⟩
    intro z
    obtain ⟨m, hm⟩ := exists_pow_mul_smul_eq_zero_of_factor ι _ v _ _ _ _ k 3 hy hk hv3 z
    exact ⟨m, by rw [← hφP, map_mul, map_pow]; exact hm⟩
  · obtain ⟨w, hw⟩ := hA'
    obtain ⟨r, hr⟩ := hD'
    have e2 : algebraMap _ (Localization.Away v) (φ (Q ^ (N + 2))) = algebraMap _ (Localization.Away v)
        (φP (QP ^ N * (X none ^ 2 - C c * (X (some g₁) * X (some g₂))) ^ 2)) * ((w : Localization.Away v) ^ N * r ^ 2) := by
      change ψ (Q ^ (N + 2)) = ψP (QP ^ N * (X none ^ 2 - C c * (X (some g₁) * X (some g₂))) ^ 2) * _
      rw [map_pow, pow_add, map_mul, map_pow, map_pow]
      nth_rw 1 [← hw]
      rw [hr]; ring
    obtain ⟨k, s₀, hk⟩ := locEq v _ e2
    have hy : ∀ z, ∃ m : ℕ, ι (v ^ m * φP (QP ^ N * (X none ^ 2 - C c * (X (some g₁) * X (some g₂))) ^ 2)) z = 0 := by
      intro z
      obtain ⟨m, hm⟩ := hK z
      exact ⟨m, by rw [← map_pow, ← map_mul, hφP]; exact hm⟩
    have hx : φ (∏ g, X g) ^ k * φ (Q ^ (N + 2)) = (φ (X i) ^ k * s₀) *
        φP (QP ^ N * (X none ^ 2 - C c * (X (some g₁) * X (some g₂))) ^ 2) := by
      rw [hu, mul_pow, mul_assoc, hk, mul_assoc]
    intro z
    obtain ⟨m, hm⟩ := exists_pow_mul_smul_eq_zero_of_factor ι v _ _ _ (φ (X i)) _ k 1 hy hx (by rw [pow_one, hu]) z
    exact ⟨m, by rw [← hφ, map_mul, map_pow]; exact hm⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CuttableFiniteFamilies
open IntegralModel₂ MiddleDegreeVanishing

section cutb
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type}
  (Δ : DegreeFunctions ν A J)

omit [Trait O K] in
theorem cuttable_finset_exists_and_forall {α : Type*} (s : Finset α) (P : α → A.Pt → Prop) (hP : ∀ a ∈ s, IsCuttable Δ {y | P a y}) :
    IsCuttable Δ {y | ∃ a ∈ s, P a y} ∧ IsCuttable Δ {y | ∀ a ∈ s, P a y} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · convert (IsCuttable.emp : IsCuttable Δ ∅) using 1; ext y; simp
    · convert (IsCuttable.all : IsCuttable Δ Set.univ) using 1; ext y; simp
  | insert a s ha ih =>
    have h1 := ih (fun x hx => hP x (Finset.mem_insert_of_mem hx))
    have h2 := hP a (Finset.mem_insert_self a s)
    constructor
    · convert IsCuttable.sup h2 h1.1 using 1; ext y; simp
    · convert IsCuttable.inf h2 h1.2 using 1; ext y; simp
end cutb

section sys
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
  (S : Sys (K := K) ν n q B r)

def lowerHalfUnion (𝒰 : Finset (S.J → ℕ)) : Set S.X.Pt := {y | ∃ d ∈ 𝒰, y ∈ S.low d (1 / 2)}

theorem memLow (d : S.J → ℕ) (y : S.X.Pt) : y ∈ S.low d (1 / 2) ↔ ∀ j, (d j : ℝ) - 1 / 2 < S.Δ.deg j y := by
  simp only [Sys.low, Set.mem_ofPred_eq]; norm_num

theorem mem_upper_half_iff (d : S.J → ℕ) (y : S.X.Pt) : y ∈ S.upp d (1 / 2) ↔ ∃ j, (d j : ℝ) + 1 / 2 < S.Δ.deg j y := by
  simp only [Sys.upp, Set.mem_ofPred_eq]; norm_num

theorem cuttable_lower (d : S.J → ℕ) (c : ℚ) : IsCuttable S.Δ (S.low d c) := by
  have := (cuttable_finset_exists_and_forall S.Δ Finset.univ (fun j y => (((d j : ℚ) - c : ℚ) : ℝ) < S.Δ.deg j y)
    (fun j _ => IsCuttable.up j _)).2
  convert this using 1; ext y; simp [Sys.low]

theorem cuttable_upper (d : S.J → ℕ) (c : ℚ) : IsCuttable S.Δ (S.upp d c) := by
  have := (cuttable_finset_exists_and_forall S.Δ Finset.univ (fun j y => (((d j : ℚ) + c : ℚ) : ℝ) < S.Δ.deg j y)
    (fun j _ => IsCuttable.up j _)).1
  convert this using 1; ext y; simp [Sys.upp]

theorem cuttable_lowerHalfUnion (𝒰 : Finset (S.J → ℕ)) : IsCuttable S.Δ (lowerHalfUnion S 𝒰) :=
  (cuttable_finset_exists_and_forall S.Δ 𝒰 (fun d y => y ∈ S.low d (1 / 2)) (fun d _ => by simpa using cuttable_lower S d (1 / 2))).1

def UpSt (T : Set S.X.Pt) : Prop := ∀ g y' y, (S.U g).Rel y' y → y ∈ T → y' ∈ T

theorem upLow (d : S.J → ℕ) (c : ℚ) : UpSt S (S.low d c) := fun g y' y h hy j =>
  lt_of_lt_of_le (hy j) (S.mono g j y' y h)

theorem upStable_upper (d : S.J → ℕ) (c : ℚ) : UpSt S (S.upp d c) := fun g y' y h ⟨j, hj⟩ =>
  ⟨j, lt_of_lt_of_le hj (S.mono g j y' y h)⟩

theorem upStable_lowerHalfUnion (𝒰 : Finset (S.J → ℕ)) : UpSt S (lowerHalfUnion S 𝒰) := fun g y' y h ⟨d, hd, hy⟩ =>
  ⟨d, hd, upLow S d _ g y' y h hy⟩

theorem stable_cut₂ (T T' : Set S.X.Pt) (hT : UpSt S T) (hT' : UpSt S T') : (AbstractPiece.cut T T').IsStablePiece S.U :=
  fun g y' y h => ⟨fun hy => absurd hy (Set.notMem_empty y), fun _ _ =>
    ⟨Set.notMem_empty y', hT g y' y h, hT' g y' y h⟩⟩

theorem exists_rounded_degree (y : S.X.Pt) (h : ∀ j, (-1 / 2 : ℝ) < S.Δ.deg j y) :
    ∃ e ∈ S.Cl, ∀ j, (e j : ℝ) - 1 / 2 < S.Δ.deg j y ∧ S.Δ.deg j y ≤ e j + 1 / 2 := by
  let e : S.J → ℕ := fun j => (⌈S.Δ.deg j y - 1 / 2⌉).toNat
  have he : ∀ j, (e j : ℝ) = ((⌈S.Δ.deg j y - 1 / 2⌉ : ℤ) : ℝ) := by
    intro j
    have h0 : 0 ≤ ⌈S.Δ.deg j y - 1 / 2⌉ := by
      have h1 := Int.le_ceil (S.Δ.deg j y - 1 / 2)
      have h2 : ((-1 : ℤ) : ℝ) < ((⌈S.Δ.deg j y - 1 / 2⌉ : ℤ) : ℝ) := by push_cast; linarith [h j]
      have h3 : (-1 : ℤ) < ⌈S.Δ.deg j y - 1 / 2⌉ := by exact_mod_cast h2
      omega
    simp only [e]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have hb : ∀ j, (e j : ℝ) - 1 / 2 < S.Δ.deg j y ∧ S.Δ.deg j y ≤ e j + 1 / 2 := by
    intro j
    rw [he]
    constructor
    · have := Int.ceil_lt_add_one (S.Δ.deg j y - 1 / 2); linarith
    · have := Int.le_ceil (S.Δ.deg j y - 1 / 2); linarith
  exact ⟨e, S.rounding₂ y e hb, hb⟩

def UpCl (𝒰 : Finset (S.J → ℕ)) : Prop := 𝒰 ⊆ S.Cl ∧ ∀ d ∈ 𝒰, ∀ e ∈ S.Cl, d ≤ e → e ∈ 𝒰

theorem upNext {𝒰 : Finset (S.J → ℕ)} (hU : UpCl S 𝒰) {d : S.J → ℕ} (hd : d ∈ 𝒰) {y : S.X.Pt}
    (hl : y ∈ S.low d (1 / 2)) (hu : y ∈ S.upp d (1 / 2)) : ∃ e ∈ 𝒰, e ≠ d ∧ y ∈ S.low e (1 / 2) := by
  rw [memLow] at hl
  rw [mem_upper_half_iff] at hu
  obtain ⟨e, he, hb⟩ := exists_rounded_degree S y (fun j => by have := hl j; have : (0 : ℝ) ≤ d j := Nat.cast_nonneg _; linarith)
  have hle : d ≤ e := by
    intro j
    have h1 : (d j : ℝ) < e j + 1 := by linarith [hl j, (hb j).2]
    have h2 : d j < e j + 1 := by exact_mod_cast h1
    show d j ≤ e j
    omega
  obtain ⟨j₀, hj₀⟩ := hu
  refine ⟨e, hU.2 d hd e he hle, fun h => ?_, (memLow S e y).2 fun j => (hb j).1⟩
  have := (hb j₀).2
  rw [h] at this
  linarith

theorem minEx {𝒰 : Finset (S.J → ℕ)} (hne : 𝒰.Nonempty) : ∃ d ∈ 𝒰, ∀ e ∈ 𝒰, e ≤ d → e = d := by
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image 𝒰 (fun d => ∑ j, d j) hne
  refine ⟨d, hd, fun e he hle => ?_⟩
  have h1 : ∑ j, e j ≤ ∑ j, d j := Finset.sum_le_sum fun j _ => hle j
  have h2 := hmin e he
  have h3 : ∑ j, e j = ∑ j, d j := le_antisymm h1 h2
  funext j
  exact (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 h3 j (Finset.mem_univ j)

section step
variable {𝒰 : Finset (S.J → ℕ)} (hU : UpCl S 𝒰) {d : S.J → ℕ} (hd : d ∈ 𝒰) (hmin : ∀ e ∈ 𝒰, e ≤ d → e = d)
include hU hd hmin

omit hd in
theorem upErase : UpCl S (𝒰.erase d) := by
  refine ⟨(Finset.erase_subset d 𝒰).trans hU.1, fun e he e' he' hle => ?_⟩
  rw [Finset.mem_erase] at he ⊢
  refine ⟨fun h => he.1 (hmin e he.2 (h ▸ hle)), hU.2 e he.2 e' he' hle⟩

omit hU hmin in
theorem subLow : S.low d (1 / 2) ⊆ lowerHalfUnion S 𝒰 := fun _ hy => ⟨d, hd, hy⟩

omit hmin in
theorem lower_inter_upper_subset : S.low d (1 / 2) ∩ S.upp d (1 / 2) ⊆ lowerHalfUnion S (𝒰.erase d) := fun y ⟨hl, hu⟩ => by
  obtain ⟨e, he, hne, hy⟩ := upNext S hU hd hl hu
  exact ⟨e, Finset.mem_erase.2 ⟨hne, he⟩, hy⟩

theorem diffEq : lowerHalfUnion S 𝒰 \ lowerHalfUnion S (𝒰.erase d) = S.low d (1 / 2) \ (S.low d (1 / 2) ∩ S.upp d (1 / 2)) := by
  ext y
  constructor
  · rintro ⟨⟨e, he, hy⟩, hn⟩
    have hed : e = d := by
      by_contra h
      exact hn ⟨e, Finset.mem_erase.2 ⟨h, he⟩, hy⟩
    subst hed
    exact ⟨hy, fun h => hn (lower_inter_upper_subset S hU hd h)⟩
  · rintro ⟨hy, hn⟩
    refine ⟨⟨d, hd, hy⟩, fun ⟨e, he, hye⟩ => ?_⟩
    rw [Finset.mem_erase] at he
    have hnu : y ∉ S.upp d (1 / 2) := fun h => hn ⟨hy, h⟩
    rw [mem_upper_half_iff] at hnu
    push Not at hnu
    rw [memLow] at hye
    have hle : e ≤ d := by
      intro j
      have h1 : (e j : ℝ) < d j + 1 := by linarith [hye j, hnu j]
      have h2 : e j < d j + 1 := by exact_mod_cast h1
      show e j ≤ d j
      omega
    exact he.1 (hmin e he.2 hle)
end step

theorem lowerHalfUnion_all (hnn : ∀ j y, 0 ≤ S.Δ.deg j y) : lowerHalfUnion S S.Cl = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨e, he, hb⟩ := exists_rounded_degree S y (fun j => by linarith [hnn j y])
  exact ⟨e, he, (memLow S e y).2 fun j => (hb j).1⟩

theorem lowerHalfUnion_empty : lowerHalfUnion S ∅ = ∅ := by
  ext y; simp [lowerHalfUnion]

end sys
end CuttableFiniteFamilies
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CutRepresentativeAnnihilation
open IntegralModel₂ MiddleDegreeVanishing CuttableFiniteFamilies
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
  (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r)
include hl hL

theorem repsCut (h1 : StA1 Λ l) (𝒮 : Finset (Set S.X.Pt)) (h𝒮 : ∀ T ∈ 𝒮, IsCuttable S.Δ T) :
    ∃ μ : ModelModification Λ S.X, ∀ T ∈ 𝒮, ∀ T' ∈ 𝒮, ∃ s, μ.Reps s (AbstractPiece.cut T T') := by
  obtain ⟨c1, c2, -, c4, -⟩ := h1 O K hl hL S.X
  obtain ⟨μ, -, -, hμ⟩ := c1 ν S.J S.Δ (ModelModification.refl Λ S.X) 𝒮 h𝒮
  exact ⟨μ, fun T hT T' hT' => c2 μ (AbstractPiece.cut T T') ⟨∅, (c4 μ).1⟩ ⟨∅, (c4 μ).1⟩ (hμ T hT) (hμ T' hT')⟩

theorem kills_piece_of_eq (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (a : AbstractPiece S.X.Pt) (ha : a.T = a.T') (f : MvPolynomial S.Gn ℤ) (b : ℤ) :
    KlA Λ S.U S.u f a b := by
  intro μ s ρ hs _ z
  obtain ⟨-, -, -, -, -, -, -, c8, -⟩ := h1 O K hl hL S.X
  have hT : TruncationPiece.IsPieceTriple s s s := c8 μ s s s a a a hs hs hs ⟨rfl, rfl, rfl, rfl, rfl, rfl, ha, subset_rfl, ha.symm.le⟩
  have hB : Bdd (μ.B.Ψ Λ) := ⟨0, ((h.md O K hl hL).1 μ.B).2.2.1⟩
  obtain ⟨c, hc⟩ := h.pc.tri hT hB
  rw [h.pc.id s hB] at hc
  have hz : Subsingleton (HS Λ μ.B s b) :=
    Tri.subsingleton_HH_obj3_of_bijective ⟨DerivedArrowOver.id _, DerivedArrowOver.id _, c, hc⟩ (fun m => by simp only [DerivedArrowOver.id_comp]; exact Function.bijective_id) b
  exact ⟨0, Subsingleton.elim _ _⟩

theorem mainA5 (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (f : MvPolynomial S.Gn ℤ) (b : ℤ)
    (hthk : ∀ d ∈ S.Cl, KlA Λ S.U S.u f (S.thickCell d) b) : KlA Λ S.U S.u (f ^ B) (AbstractPiece.cut Set.univ ∅) b := by
  have hfam : Fam Λ S.U := ⟨(h.md O K hl hL).2.1 S.X S.qp, S.comm⟩
  have hnn : ∀ j y, 0 ≤ S.Δ.deg j y := (h.mo O K hl hL ν S.X S.J S.Δ).2.2.2.2.2.1
  have hemp : UpSt S ∅ := fun _ _ _ _ h => h
  have key : ∀ (N : ℕ) (𝒰 : Finset (S.J → ℕ)), 𝒰.card = N → UpCl S 𝒰 →
      KlA Λ S.U S.u (f ^ N) (AbstractPiece.cut (lowerHalfUnion S 𝒰) ∅) b := by
    intro N
    induction N with
    | zero =>
      intro 𝒰 hc _
      rw [Finset.card_eq_zero] at hc
      subst hc
      exact kills_piece_of_eq hl hL S h h1 _ (lowerHalfUnion_empty S) _ b
    | succ N ih =>
      intro 𝒰 hc hU
      have hne : 𝒰.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨d, hd, hmin⟩ := minEx S hne
      have hU' := upErase S hU hmin
      have hc' : (𝒰.erase d).card = N := by rw [Finset.card_erase_of_mem hd]; omega
      have hIH := ih _ hc' hU'
      classical
      let 𝒮 : Finset (Set S.X.Pt) := {lowerHalfUnion S 𝒰, lowerHalfUnion S (𝒰.erase d), ∅, S.low d (1 / 2),
        S.low d (1 / 2) ∩ S.upp d (1 / 2)}
      have h𝒮 : ∀ T ∈ 𝒮, IsCuttable S.Δ T := by
        intro T hT
        simp only [𝒮, Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · exact cuttable_lowerHalfUnion S _
        · exact cuttable_lowerHalfUnion S _
        · exact IsCuttable.emp
        · exact cuttable_lower S d _
        · exact IsCuttable.inf (cuttable_lower S d _) (cuttable_upper S d _)
      obtain ⟨μ, hμ⟩ := repsCut hl hL S h1 𝒮 h𝒮
      have m1 : lowerHalfUnion S 𝒰 ∈ 𝒮 := Finset.mem_insert_self _ _
      have m2 : lowerHalfUnion S (𝒰.erase d) ∈ 𝒮 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have m3 : (∅ : Set S.X.Pt) ∈ 𝒮 :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have m4 : S.low d (1 / 2) ∈ 𝒮 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have m5 : S.low d (1 / 2) ∩ S.upp d (1 / 2) ∈ 𝒮 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      have stThk : (S.thickCell d).IsStablePiece S.U := stable_cut₂ S _ _ (upLow S d _)
        (fun g y' y hr hy => ⟨upLow S d _ g y' y hr hy.1, upStable_upper S d _ g y' y hr hy.2⟩)
      have hto : (AbstractPiece.cut (lowerHalfUnion S 𝒰) (lowerHalfUnion S (𝒰.erase d))).HasPieceMap (S.thickCell d) := by
        intro y' y hyy
        subst hyy
        exact ⟨fun hy => absurd hy (Set.notMem_empty _), fun _ _ =>
          ⟨Set.notMem_empty _, fun hy => subLow S hd hy, fun hy => lower_inter_upper_subset S hU hd hy⟩⟩
      have hLeq : (S.thickCell d).L = (AbstractPiece.cut (lowerHalfUnion S 𝒰) (lowerHalfUnion S (𝒰.erase d))).L := by
        show (∅ : Set S.X.Pt)ᶜ ∩ (S.low d (1 / 2) \ (S.low d (1 / 2) ∩ S.upp d (1 / 2))) =
          (∅ : Set S.X.Pt)ᶜ ∩ (lowerHalfUnion S 𝒰 \ lowerHalfUnion S (𝒰.erase d))
        rw [diffEq S hU hd hmin]
      have hA : KlA Λ S.U S.u f (AbstractPiece.cut (lowerHalfUnion S 𝒰) (lowerHalfUnion S (𝒰.erase d))) b := by
        have hc2 := ((h2 O K hl hL S.X S.Gn S.U hfam S.u f 1 b).2.1 _ _ hto (Or.inl ⟨rfl, rfl, hLeq⟩)).2
          (stable_cut₂ S _ _ (upStable_lowerHalfUnion S _) (upStable_lowerHalfUnion S _)) stThk
          ⟨μ, _, _, (hμ _ m1 _ m2).choose_spec, (hμ _ m4 _ m5).choose_spec⟩
        exact hc2.2 (hthk d (hU.1 hd))
      have htri := ((h2 O K hl hL S.X S.Gn S.U hfam S.u f (f ^ N) b).1
        (AbstractPiece.cut (lowerHalfUnion S 𝒰) (lowerHalfUnion S (𝒰.erase d))) (AbstractPiece.cut (lowerHalfUnion S 𝒰) ∅) (AbstractPiece.cut (lowerHalfUnion S (𝒰.erase d)) ∅)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Set.empty_subset _,
          fun y ⟨e, he, hy⟩ => ⟨e, Finset.mem_of_mem_erase he, hy⟩⟩
        (stable_cut₂ S _ _ (upStable_lowerHalfUnion S _) (upStable_lowerHalfUnion S _)) (stable_cut₂ S _ _ (upStable_lowerHalfUnion S _) hemp) (stable_cut₂ S _ _ (upStable_lowerHalfUnion S _) hemp)
        ⟨μ, _, _, _, (hμ _ m1 _ m2).choose_spec, (hμ _ m1 _ m3).choose_spec, (hμ _ m2 _ m3).choose_spec⟩).1
      rw [pow_succ']
      exact htri hA hIH
  have hfin := key _ S.Cl rfl ⟨subset_rfl, fun _ _ e he _ => he⟩
  rw [lowerHalfUnion_all S hnn] at hfin
  have hlast := (h2 O K hl hL S.X S.Gn S.U hfam S.u (f ^ S.Cl.card) (f ^ (B - S.Cl.card)) b).2.2 _ hfin
  rwa [← pow_add, Nat.add_sub_cancel' S.card] at hlast

end CutRepresentativeAnnihilation
open CutRepresentativeAnnihilation in
theorem stA5 {Λ : Type} [CommRing Λ] {l : ℕ} (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) : AnnihilationFiltration Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S _ _ f b hthk
  exact mainA5 hl hL S h h1 h2 f b hthk
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CornerPieceDefinitions
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
  (S : Sys (K := K) ν n q B r) (d : S.J → ℕ) (i : S.J)

def lw (c : ℚ) : Set S.X.Pt := {y | ∀ j ∈ Finset.univ.erase i, (((d j : ℚ) : ℝ)) - (c : ℝ) < S.Δ.deg j y}
def DegreeAboveLocus (e : ℚ) : Set S.X.Pt := {y | ((d i : ℕ) : ℝ) + (e : ℝ) < S.Δ.deg i y}
def DegreeBelowLocus (t : ℚ) : Set S.X.Pt := {y | S.Δ.deg i y < (t : ℝ)}
def OtherDegreeAboveLocus : Set S.X.Pt := (S.starShriekPiece d i).F
def OtherDegreeNeLocus : Set S.X.Pt := (S.starShriekPiece d i).N

theorem Fp_le : OtherDegreeAboveLocus S d i ⊆ OtherDegreeNeLocus S d i := (S.starShriekPiece d i).le

def P0 (T T' : Set S.X.Pt) : AbstractPiece S.X.Pt := ⟨OtherDegreeAboveLocus S d i, OtherDegreeNeLocus S d i, T, T', Fp_le S d i⟩
def CollarCutPiece (c : ℚ) (T T' : Set S.X.Pt) : AbstractPiece S.X.Pt := ⟨OtherDegreeAboveLocus S d i, OtherDegreeAboveLocus S d i, lw S d i c ∩ T, lw S d i c ∩ T', subset_rfl⟩
def V0 (t : ℚ) (T T' : Set S.X.Pt) : AbstractPiece S.X.Pt :=
  ⟨OtherDegreeAboveLocus S d i, OtherDegreeNeLocus S d i ∪ DegreeBelowLocus S i t, T, T', (Fp_le S d i).trans Set.subset_union_left⟩
def DegreeRestrictedPiece (c t : ℚ) (T T' : Set S.X.Pt) : AbstractPiece S.X.Pt :=
  ⟨OtherDegreeAboveLocus S d i, OtherDegreeAboveLocus S d i ∪ DegreeBelowLocus S i t, lw S d i c ∩ T, lw S d i c ∩ T', Set.subset_union_left⟩

variable {S d i}

theorem mem_Fp (y : S.X.Pt) : y ∈ OtherDegreeAboveLocus S d i ↔ ∃ j, j ≠ i ∧ (d j : ℝ) < S.Δ.deg j y := Iff.rfl
theorem mem_otherDegreeNeLocus (y : S.X.Pt) : y ∈ OtherDegreeNeLocus S d i ↔ ∃ j, j ≠ i ∧ S.Δ.deg j y ≠ d j := Iff.rfl
theorem mem_otherDegreesAbove_iff (c : ℚ) (y : S.X.Pt) : y ∈ lw S d i c ↔ ∀ j, j ≠ i → (d j : ℝ) - c < S.Δ.deg j y := by
  simp [lw]
theorem mem_degreeAboveLocus (e : ℚ) (y : S.X.Pt) : y ∈ DegreeAboveLocus S d i e ↔ (d i : ℝ) + e < S.Δ.deg i y := Iff.rfl
theorem mem_Lr (t : ℚ) (y : S.X.Pt) : y ∈ DegreeBelowLocus S i t ↔ S.Δ.deg i y < t := Iff.rfl

def Up (X : Set S.X.Pt) : Prop := ∀ y' y, (∀ j, S.Δ.deg j y ≤ S.Δ.deg j y') → y ∈ X → y' ∈ X

theorem up_univ : Up (S := S) Set.univ := fun _ _ _ _ => trivial
theorem up_empty : Up (S := S) ∅ := fun _ _ _ h => h
theorem up_inter {X Y : Set S.X.Pt} (hX : Up X) (hY : Up Y) : Up (X ∩ Y) :=
  fun y' y h m => ⟨hX y' y h m.1, hY y' y h m.2⟩
theorem up_union {X Y : Set S.X.Pt} (hX : Up X) (hY : Up Y) : Up (X ∪ Y) :=
  fun y' y h m => m.elim (fun m => Or.inl (hX y' y h m)) fun m => Or.inr (hY y' y h m)
theorem up_Fp : Up (OtherDegreeAboveLocus S d i) := fun _ _ h ⟨j, hj, hl⟩ => ⟨j, hj, hl.trans_le (h j)⟩
theorem upwardClosed_degreeAboveLocus (e : ℚ) : Up (DegreeAboveLocus S d i e) := fun _ _ h m => lt_of_lt_of_le m (h i)
theorem upwardClosed_collar (c : ℚ) : Up (lw S d i c) := by
  intro y' y h m
  rw [mem_otherDegreesAbove_iff] at m ⊢
  exact fun j hj => (m j hj).trans_le (h j)

theorem piece_stable_of_upwardClosed {a : AbstractPiece S.X.Pt} (hF : Up a.F) (hT : Up a.T) (hT' : Up a.T')
    (hN : ∀ y' y, (∀ j, S.Δ.deg j y ≤ S.Δ.deg j y') → y ∉ a.N → y' ∉ a.F → y' ∉ a.N) : a.IsStablePiece S.U :=
  fun g y' y h => have h' := fun j => S.mono g j y' y h
    ⟨hF y' y h', fun h1 h2 => ⟨hN y' y h' h1 h2, hT y' y h', hT' y' y h'⟩⟩

theorem nFp {y : S.X.Pt} (h : y ∉ OtherDegreeAboveLocus S d i) (j : S.J) (hj : j ≠ i) : S.Δ.deg j y ≤ d j := by
  by_contra h'
  exact h ⟨j, hj, lt_of_not_ge h'⟩
theorem nNp {y : S.X.Pt} (h : y ∉ OtherDegreeNeLocus S d i) (j : S.J) (hj : j ≠ i) : S.Δ.deg j y = d j := by
  by_contra h'
  exact h ⟨j, hj, h'⟩

theorem not_mem_Np_of_deg_le (y' y : S.X.Pt) (h : ∀ j, S.Δ.deg j y ≤ S.Δ.deg j y') (h1 : y ∉ OtherDegreeNeLocus S d i) (h2 : y' ∉ OtherDegreeAboveLocus S d i) :
    y' ∉ OtherDegreeNeLocus S d i := by
  rintro ⟨j, hj, hne⟩
  exact hne (le_antisymm (nFp h2 j hj) ((nNp h1 j hj).symm.le.trans (h j)))

theorem stable_P0 {T T' : Set S.X.Pt} (hT : Up T) (hT' : Up T') : (P0 S d i T T').IsStablePiece S.U :=
  piece_stable_of_upwardClosed up_Fp hT hT' not_mem_Np_of_deg_le
theorem Pc_stable (c : ℚ) {T T' : Set S.X.Pt} (hT : Up T) (hT' : Up T') : (CollarCutPiece S d i c T T').IsStablePiece S.U :=
  piece_stable_of_upwardClosed up_Fp (up_inter (upwardClosed_collar c) hT) (up_inter (upwardClosed_collar c) hT') fun _ _ _ _ h => h
theorem stable_V0 (t : ℚ) {T T' : Set S.X.Pt} (hT : Up T) (hT' : Up T') : (V0 S d i t T T').IsStablePiece S.U := by
  refine piece_stable_of_upwardClosed up_Fp hT hT' ?_
  intro y' y h h1 h2 h3
  simp only [V0, Set.mem_union, not_or] at h1 h3
  rcases h3 with h3 | h3
  · exact not_mem_Np_of_deg_le y' y h h1.1 h2 h3
  · exact h1.2 (lt_of_le_of_lt (h i) h3)
theorem degreeRestrictedPiece_stable (c t : ℚ) {T T' : Set S.X.Pt} (hT : Up T) (hT' : Up T') : (DegreeRestrictedPiece S d i c t T T').IsStablePiece S.U := by
  refine piece_stable_of_upwardClosed up_Fp (up_inter (upwardClosed_collar c) hT) (up_inter (upwardClosed_collar c) hT') ?_
  intro y' y h h1 h2 h3
  simp only [DegreeRestrictedPiece, Set.mem_union, not_or] at h1 h3
  rcases h3 with h3 | h3
  · exact h2 h3
  · exact h1.2 (lt_of_le_of_lt (h i) h3)

theorem to_of {a a' : AbstractPiece S.X.Pt} (h1 : a'.F ⊆ a.F)
    (h2 : ∀ y, y ∉ a'.N → y ∉ a.F → y ∉ a.N ∧ (y ∈ a'.T → y ∈ a.T) ∧ (y ∈ a'.T' → y ∈ a.T')) : a.HasPieceMap a' := by
  rintro y' y rfl
  exact ⟨fun h => h1 h, h2 _⟩

end CornerPieceDefinitions
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PullbackConnectingCompatibility
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem g_mono (B : IntegralModel₂ O K) : Mono B.g := by
  have := (inferInstance : Trait O K).op
  have : IsOpenImmersion B.g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) B.sq.flip inferInstance
  infer_instance

variable {A : IntegralModel₂ O K}

theorem over_ext {μ' μ : ModelModification Λ A} (o o' : μ'.Over μ) (h : o.r = o'.r) : o = o' := by
  obtain ⟨r, w, p, dd, wd⟩ := o
  obtain ⟨r', w', p', dd', wd'⟩ := o'
  simp only at h
  subst h
  have := g_mono μ.B
  have hd : dd = dd' := (cancel_mono μ.B.g).1 (by rw [wd, wd'])
  subst hd
  rfl

variable {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J)

variable (Λ A) in
def M2 : Prop := ∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ), IsProper o.r ∧ IsIso o.d ∧ (∀ j r, μ.Cut Δ j r → μ'.Cut Δ j r) ∧
    (∀ T S, μ.Rep T S → μ'.Rep (o.r ⁻¹' T) S) ∧ (∀ (μ'' : ModelModification Λ A) (o' : μ''.Over μ'), ∃ o'' : μ''.Over μ, o''.r = o'.r ≫ o.r ∧
      ∀ s s' s'', s'.TruncationPieceLeOver o.r s → s''.TruncationPieceLeOver o'.r s' → ∀ b, o''.pul s s'' b = o'.pul s' s'' b ∘ₗ o.pul s s' b) ∧
    (∀ s b, Function.Bijective (o.pul s (s.pre o.r) b)) ∧
    ∃ γ : WeightedCorrespondence μ.B μ'.B, (∀ y y', γ.Rel y y' ↔ y.map μ.a μ.ov = y'.map μ'.a μ'.ov) ∧
      (∀ y y', y.map μ.a μ.ov = y'.map μ'.a μ'.ov → γ.hk (Finsupp.single y' 1) = Finsupp.single y 1) ∧
      ∀ s s', (γ.Adm s s' ↔ s'.TruncationPieceLeOver o.r s) ∧ (s'.TruncationPieceLeOver o.r s → ∀ b, γ.op Λ s s' b = o.pul s s' b)

variable (Λ A) in
def IdentityModificationExists : Prop := ∀ (μ : ModelModification Λ A), ∃ o : μ.Over μ, o.r = 𝟙 _ ∧ ∀ s s' b, o.pul s s' b = dgo Λ μ.B s s' b

variable {Δ}

theorem over_pullback_comp_apply (hM : M2 Λ A Δ) {μ₁ μ₂ μ₃ : ModelModification Λ A} (o₁ : μ₂.Over μ₁) (o₂ : μ₃.Over μ₂) (o₃ : μ₃.Over μ₁)
    (h : o₃.r = o₂.r ≫ o₁.r) {s₁ s₂ s₃} (h₁ : s₂.TruncationPieceLeOver o₁.r s₁) (h₂ : s₃.TruncationPieceLeOver o₂.r s₂) (b : ℤ) (z : HS Λ μ₁.B s₁ b) :
    o₃.pul s₁ s₃ b z = o₂.pul s₂ s₃ b (o₁.pul s₁ s₂ b z) := by
  obtain ⟨o'', hr, hp⟩ := (hM μ₂ μ₁ o₁).2.2.2.2.1 μ₃ o₂
  rw [over_ext o₃ o'' (h.trans hr.symm), hp s₁ s₂ s₃ h₁ h₂ b]
  rfl

theorem dgo_eq (hI : IdentityModificationExists Λ A) {μ : ModelModification Λ A} (o : μ.Over μ) (h : o.r = 𝟙 _) (s s' : TruncationPiece μ.B.M) (b : ℤ) :
    dgo Λ μ.B s s' b = o.pul s s' b := by
  obtain ⟨o', hr, hp⟩ := hI μ
  rw [over_ext o o' (h.trans hr.symm), hp]

def idOver (hI : IdentityModificationExists Λ A) (μ : ModelModification Λ A) : μ.Over μ := (hI μ).choose
theorem idOver_r (hI : IdentityModificationExists Λ A) (μ : ModelModification Λ A) : (idOver hI μ).r = 𝟙 _ := (hI μ).choose_spec.1
theorem pieceMap_eq_idOver_pullback (hI : IdentityModificationExists Λ A) (μ : ModelModification Λ A) (s s' : TruncationPiece μ.B.M) (b : ℤ) :
    dgo Λ μ.B s s' b = (idOver hI μ).pul s s' b := ((hI μ).choose_spec.2 s s' b).symm

theorem pullback_dgo (hM : M2 Λ A Δ) (hI : IdentityModificationExists Λ A) {μ₁ μ₂ : ModelModification Λ A} (o : μ₂.Over μ₁) {s₁ s₁' s₂}
    (h₁ : s₁'.TruncationPieceLeOver (𝟙 _) s₁) (h₂ : s₂.TruncationPieceLeOver o.r s₁') (b : ℤ) (z : HS Λ μ₁.B s₁ b) :
    o.pul s₁ s₂ b z = o.pul s₁' s₂ b (dgo Λ μ₁.B s₁ s₁' b z) := by
  rw [pieceMap_eq_idOver_pullback hI]
  exact over_pullback_comp_apply hM (idOver hI μ₁) o o (by rw [idOver_r, Category.comp_id]) (by rw [idOver_r]; exact h₁) h₂ b z

theorem pullback_eq_pieceMap_pullback (hM : M2 Λ A Δ) (hI : IdentityModificationExists Λ A) {μ₁ μ₂ : ModelModification Λ A} (o : μ₂.Over μ₁) {s₁ s₂ s₂'}
    (h₁ : s₂.TruncationPieceLeOver o.r s₁) (h₂ : s₂'.TruncationPieceLeOver (𝟙 _) s₂) (b : ℤ) (z : HS Λ μ₁.B s₁ b) :
    o.pul s₁ s₂' b z = dgo Λ μ₂.B s₂ s₂' b (o.pul s₁ s₂ b z) := by
  rw [pieceMap_eq_idOver_pullback hI]
  exact over_pullback_comp_apply hM o (idOver hI μ₂) o (by rw [idOver_r, Category.id_comp]) h₁ (by rw [idOver_r]; exact h₂) b z

theorem dgo_dgo (hM : M2 Λ A Δ) (hI : IdentityModificationExists Λ A) {μ : ModelModification Λ A} {s₁ s₂ s₃ : TruncationPiece μ.B.M}
    (h₁ : s₂.TruncationPieceLeOver (𝟙 _) s₁) (h₂ : s₃.TruncationPieceLeOver (𝟙 _) s₂) (b : ℤ) (z : HS Λ μ.B s₁ b) :
    dgo Λ μ.B s₁ s₃ b z = dgo Λ μ.B s₂ s₃ b (dgo Λ μ.B s₁ s₂ b z) := by
  rw [pieceMap_eq_idOver_pullback hI, pieceMap_eq_idOver_pullback hI, pieceMap_eq_idOver_pullback hI]
  exact over_pullback_comp_apply hM (idOver hI μ) (idOver hI μ) (idOver hI μ) (by rw [idOver_r, Category.comp_id])
    (by rw [idOver_r]; exact h₁) (by rw [idOver_r]; exact h₂) b z

theorem connecting_pullback_comm (hM : M2 Λ A Δ)
    (del : ∀ (A : IntegralModel₂ O K) (s₃ s₁ : TruncationPiece A.M) (b : ℤ), HS Λ A s₃ b →ₗ[Λ] HS Λ A s₁ (b + 1))
    (hdel : ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), A'.HasProperBaseChange Λ → ∀ s₁' s₂' s₃' s₁ s₂ s₃, TruncationPiece.IsPieceTriple s₁' s₂' s₃' → TruncationPiece.IsPieceTriple s₁ s₂ s₃ →
      γ.Adm s₁' s₁ → γ.Adm s₂' s₂ → γ.Adm s₃' s₃ → ∀ b,
      del A s₃ s₁ b ∘ₗ γ.op Λ s₃' s₃ b = γ.op Λ s₁' s₁ (b + 1) ∘ₗ del A' s₃' s₁' b)
    {μ μ' : ModelModification Λ A} (hPB : μ.B.HasProperBaseChange Λ) (o : μ'.Over μ) {s₁ s₂ s₃ : TruncationPiece μ.B.M} {s₁' s₂' s₃' : TruncationPiece μ'.B.M}
    (t : TruncationPiece.IsPieceTriple s₁ s₂ s₃) (t' : TruncationPiece.IsPieceTriple s₁' s₂' s₃') (h₁ : s₁'.TruncationPieceLeOver o.r s₁) (h₂ : s₂'.TruncationPieceLeOver o.r s₂) (h₃ : s₃'.TruncationPieceLeOver o.r s₃)
    (b : ℤ) (x : HS Λ μ.B s₃ b) :
    del μ'.B s₃' s₁' b (o.pul s₃ s₃' b x) = o.pul s₁ s₁' (b + 1) (del μ.B s₃ s₁ b x) := by
  obtain ⟨γ, -, -, hγ⟩ := (hM μ' μ o).2.2.2.2.2.2
  have e := congrArg (fun F => F x) (hdel μ.B μ'.B γ hPB s₁ s₂ s₃ s₁' s₂' s₃' t t' ((hγ _ _).1.2 h₁)
    ((hγ _ _).1.2 h₂) ((hγ _ _).1.2 h₃) b)
  simp only [LinearMap.comp_apply] at e
  rw [(hγ _ _).2 h₃, (hγ _ _).2 h₁] at e
  exact e

end PullbackConnectingCompatibility
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CornerRestrictionConditions
open IntegralModel₂ MiddleDegreeVanishing CornerPieceDefinitions
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {n q B r : ℕ} {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}

theorem rep_eq (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {μ : ModelModification Λ S.X} {T T' : Set μ.B.M}
    {X : Set S.X.Pt} (h : μ.Rep T X) (h' : μ.Rep T' X) : T = T' :=
  Set.Subset.antisymm (((h1 O K hl hL S.X).2.2.1 μ T T' X X h h').1.2 subset_rfl)
    (((h1 O K hl hL S.X).2.2.1 μ T' T X X h' h).1.2 subset_rfl)

theorem rep_congr {μ : ModelModification Λ S.X} {T : Set μ.B.M} {X X' : Set S.X.Pt} (h : μ.Rep T X) (e : X = X') : μ.Rep T X' :=
  e ▸ h

theorem pair_eq_closed_of_empty {X : SmallScheme₂} (p : ClosedPair X) (T : Set X) (hT : IsClosed T) (h1 : p.T = T) (h2 : p.T' = ∅) : p = ClosedPair.cl T hT := by
  obtain ⟨T₁, T₂, c₁, c₂⟩ := p
  simp only at h1 h2
  subst h1 h2
  rfl

theorem piece_restriction_conditions (h1 : StA1 Λ l) (hK : ModificationLimitVanishing Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
    {M₀ M : Set S.X.Pt} (hM : OtherDegreeAboveLocus S d i ⊆ M) (hM₀ : OtherDegreeAboveLocus S d i ⊆ M₀) (hMM : M ⊆ M₀)
    (hc1 : ∀ y, y ∉ M → ∀ j, j ≠ i → S.Δ.deg j y ≤ d j)
    (hc2 : ∀ y, y ∉ M → (y ∉ M₀ ↔ ∀ j, j ≠ i → S.Δ.deg j y = d j))
    {μ : ModelModification Λ S.X} (hcut : ∀ j ∈ Finset.univ.erase i, μ.Cut S.Δ j (d j : ℚ)) {s₀ s : TruncationPiece μ.B.M} {T T' : Set S.X.Pt}
    (h₀ : μ.Reps s₀ ⟨OtherDegreeAboveLocus S d i, M₀, Set.univ, ∅, hM₀⟩) (h : μ.Reps s ⟨OtherDegreeAboveLocus S d i, M, T, T', hM⟩) (b : ℤ) :
    (∀ z : HS Λ μ.B s₀ b, ∃ c₀ : ℚ, 0 < c₀ ∧ ∀ (μ' : ModelModification Λ S.X) (o : μ'.Over μ) (c : ℚ) (T : Set μ'.B.M)
      (hT : μ'.Rep T (lw S d i c)), 0 < c → c ≤ c₀ →
      o.pul s₀ (s₀.pre o.r) b z ∈ Set.range (dgo Λ μ'.B ((s.pre o.r).wt (ClosedPair.cl T hT.1)) (s₀.pre o.r) b)) ∧
    ∀ (c₁ : ℚ), 0 < c₁ → s.t.T' = ∅ → μ.Rep s.t.T (lw S d i c₁) →
    ∀ x : HS Λ μ.B s b, dgo Λ μ.B s s₀ b x = 0 → ∃ c₀ : ℚ, 0 < c₀ ∧ ∀ (μ' : ModelModification Λ S.X) (o : μ'.Over μ) (c : ℚ)
    (T : Set μ'.B.M) (hT : μ'.Rep T (lw S d i c)), 0 < c → c ≤ c₀ →
    o.pul s ((s.pre o.r).wt (ClosedPair.cl T hT.1)) b x = 0 := by
  have H3 := (h1 O K hl hL S.X).2.2.1 μ
  have H4 := (h1 O K hl hL S.X).2.2.2.1 μ
  refine hK O K hl hL ν S.X S.J S.Δ (Finset.univ.erase i) (fun j => (d j : ℚ)) μ s s₀ hcut ?_ ?_ ?_ ?_ ?_ b
  · intro x hx
    by_contra h'
    exact hx (h₀.2.1.2.1 h')
  · exact rep_eq h1 hl hL h₀.1 h.1
  · have := (H3 _ _ _ _ h.2.1 h₀.2.1).1.2 hMM
    intro x hx
    by_contra h'
    exact (this h') hx
  · exact pair_eq_closed_of_empty _ _ _ (rep_eq h1 hl hL h₀.2.2.1 H4.2) (rep_eq h1 hl hL h₀.2.2.2 H4.1)
  · intro y hy
    have hy' : y.map μ.a μ.ov ∉ M := fun m => ((h.2.1.2.2 y).2 m) hy
    simp only [Finset.mem_univ, Finset.mem_erase, and_true, Rat.cast_natCast]
    refine ⟨fun j hj => hc1 _ hy' j hj, ?_⟩
    rw [← hc2 _ hy']
    constructor
    · intro h2 m
      exact ((h₀.2.1.2.2 y).2 m) h2
    · intro h2
      by_contra h3
      exact h2 ((h₀.2.1.2.2 y).1 h3)

end CornerRestrictionConditions
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CornerPieceInclusions
open IntegralModel₂ MiddleDegreeVanishing CornerPieceDefinitions
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}

theorem mem_collar_of_notMem {c : ℚ} (hc : 0 < c) {y : S.X.Pt} (h : y ∉ OtherDegreeNeLocus S d i) : y ∈ lw S d i c := by
  rw [mem_otherDegreesAbove_iff]
  intro j hj
  rw [nNp h j hj]
  have : (0 : ℝ) < c := by exact_mod_cast hc
  linarith

theorem to_P0 {T₁ T₂ T₁' T₂' : Set S.X.Pt} (h : T₂ ⊆ T₁) (h' : T₂' ⊆ T₁') :
    (P0 S d i T₁ T₁').HasPieceMap (P0 S d i T₂ T₂') :=
  to_of subset_rfl fun _ h1 _ => ⟨h1, fun m => h m, fun m => h' m⟩

theorem collarPiece_to_collarPiece_of_le {c₁ c₂ : ℚ} (hc : c₂ ≤ c₁) {T₁ T₂ T₁' T₂' : Set S.X.Pt} (h : T₂ ⊆ T₁) (h' : T₂' ⊆ T₁') :
    (CollarCutPiece S d i c₁ T₁ T₁').HasPieceMap (CollarCutPiece S d i c₂ T₂ T₂') := by
  have hl : lw S d i c₂ ⊆ lw S d i c₁ := by
    intro y m
    rw [mem_otherDegreesAbove_iff] at m ⊢
    intro j hj
    have : (c₂ : ℝ) ≤ c₁ := by exact_mod_cast hc
    linarith [m j hj]
  exact to_of subset_rfl fun _ _ h2 => ⟨h2, fun m => ⟨hl m.1, h m.2⟩, fun m => ⟨hl m.1, h' m.2⟩⟩

theorem to_V0 {t : ℚ} {T₁ T₂ T₁' T₂' : Set S.X.Pt} (h : T₂ ⊆ T₁) (h' : T₂' ⊆ T₁') :
    (V0 S d i t T₁ T₁').HasPieceMap (V0 S d i t T₂ T₂') :=
  to_of subset_rfl fun _ h1 _ => ⟨h1, fun m => h m, fun m => h' m⟩

theorem to_Vc {c t : ℚ} {T₁ T₂ T₁' T₂' : Set S.X.Pt} (h : T₂ ⊆ T₁) (h' : T₂' ⊆ T₁') :
    (DegreeRestrictedPiece S d i c t T₁ T₁').HasPieceMap (DegreeRestrictedPiece S d i c t T₂ T₂') :=
  to_of subset_rfl fun _ h1 _ => ⟨h1, fun m => ⟨m.1, h m.2⟩, fun m => ⟨m.1, h' m.2⟩⟩

theorem to_cutPieceBasePiece {c : ℚ} (hc : 0 < c) {T T' : Set S.X.Pt} : (CollarCutPiece S d i c T T').HasPieceMap (P0 S d i T T') :=
  to_of subset_rfl fun _ h1 h2 => ⟨h2, fun m => ⟨mem_collar_of_notMem hc h1, m⟩, fun m => ⟨mem_collar_of_notMem hc h1, m⟩⟩

theorem to_basePieceBaseOpen {t : ℚ} {T T' T₂ T₂' : Set S.X.Pt} (hT : ∀ y, y ∉ DegreeBelowLocus S i t → y ∈ T₂ → y ∈ T)
    (hT' : ∀ y, y ∉ DegreeBelowLocus S i t → y ∈ T₂' → y ∈ T') : (P0 S d i T T').HasPieceMap (V0 S d i t T₂ T₂') := by
  refine to_of subset_rfl fun y h1 _ => ?_
  simp only [V0, Set.mem_union, not_or] at h1
  exact ⟨h1.1, hT y h1.2, hT' y h1.2⟩

theorem collarPiece_to_degreeRestrictedPiece {c t : ℚ} {T T' T₂ T₂' : Set S.X.Pt} (hT : T₂ ⊆ T) (hT' : T₂' ⊆ T') :
    (CollarCutPiece S d i c T T').HasPieceMap (DegreeRestrictedPiece S d i c t T₂ T₂') :=
  to_of subset_rfl fun _ _ h2 => ⟨h2, fun m => ⟨m.1, hT m.2⟩, fun m => ⟨m.1, hT' m.2⟩⟩

theorem to_VcV0 {c t : ℚ} (hc : 0 < c) {T T' : Set S.X.Pt} : (DegreeRestrictedPiece S d i c t T T').HasPieceMap (V0 S d i t T T') := by
  refine to_of subset_rfl fun y h1 h2 => ?_
  simp only [V0, Set.mem_union, not_or] at h1
  exact ⟨fun m => m.elim h2 h1.2, fun m => ⟨mem_collar_of_notMem hc h1.1, m⟩, fun m => ⟨mem_collar_of_notMem hc h1.1, m⟩⟩

theorem trp_P0_of_subset {T T₁ T₂ : Set S.X.Pt} (h₂ : T₂ ⊆ T₁) (h₁ : T₁ ⊆ T) :
    AbstractPiece.IsAbstractPieceTriple (P0 S d i T T₁) (P0 S d i T T₂) (P0 S d i T₁ T₂) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h₂, h₁⟩

theorem trp_Pc_of_subset {c : ℚ} {T T₁ T₂ : Set S.X.Pt} (h₂ : T₂ ⊆ T₁) (h₁ : T₁ ⊆ T) :
    AbstractPiece.IsAbstractPieceTriple (CollarCutPiece S d i c T T₁) (CollarCutPiece S d i c T T₂) (CollarCutPiece S d i c T₁ T₂) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Set.inter_subset_inter_right _ h₂, Set.inter_subset_inter_right _ h₁⟩

theorem not_mem_Lr_of_mem_Fe {e t : ℚ} (h : t ≤ (d i : ℚ) + e) {y : S.X.Pt} (m : y ∈ DegreeAboveLocus S d i e) : y ∉ DegreeBelowLocus S i t := by
  rw [mem_degreeAboveLocus] at m
  rw [mem_Lr]
  have : (t : ℝ) ≤ (d i : ℝ) + e := by exact_mod_cast h
  intro h'
  linarith

theorem iso_basePieceBaseOpen {e t : ℚ} (h : t ≤ (d i : ℚ) + e) : (V0 S d i t (DegreeAboveLocus S d i e) ∅).F = (P0 S d i (DegreeAboveLocus S d i e) ∅).F ∧
    (P0 S d i (DegreeAboveLocus S d i e) ∅).N ⊆ (V0 S d i t (DegreeAboveLocus S d i e) ∅).N ∧
    (P0 S d i (DegreeAboveLocus S d i e) ∅).Nᶜ ∩ (P0 S d i (DegreeAboveLocus S d i e) ∅).T ⊆ (V0 S d i t (DegreeAboveLocus S d i e) ∅).Nᶜ ∧
    (V0 S d i t (DegreeAboveLocus S d i e) ∅).L = (P0 S d i (DegreeAboveLocus S d i e) ∅).L := by
  refine ⟨rfl, Set.subset_union_left, ?_, ?_⟩
  · rintro y ⟨h1, h2⟩ (m | m)
    · exact h1 m
    · exact not_mem_Lr_of_mem_Fe h h2 m
  · ext y
    simp only [AbstractPiece.L, V0, P0, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_sdiff,
      Set.mem_empty_iff_false, not_false_eq_true, and_true]
    exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, not_mem_Lr_of_mem_Fe h c⟩, c⟩⟩

theorem excision_collarPiece_degreeRestrictedPiece {c e t : ℚ} (h : t ≤ (d i : ℚ) + e) : (DegreeRestrictedPiece S d i c t (DegreeAboveLocus S d i e) ∅).F = (CollarCutPiece S d i c (DegreeAboveLocus S d i e) ∅).F ∧
    (CollarCutPiece S d i c (DegreeAboveLocus S d i e) ∅).N ⊆ (DegreeRestrictedPiece S d i c t (DegreeAboveLocus S d i e) ∅).N ∧
    (CollarCutPiece S d i c (DegreeAboveLocus S d i e) ∅).Nᶜ ∩ (CollarCutPiece S d i c (DegreeAboveLocus S d i e) ∅).T ⊆ (DegreeRestrictedPiece S d i c t (DegreeAboveLocus S d i e) ∅).Nᶜ ∧
    (DegreeRestrictedPiece S d i c t (DegreeAboveLocus S d i e) ∅).L = (CollarCutPiece S d i c (DegreeAboveLocus S d i e) ∅).L := by
  refine ⟨rfl, Set.subset_union_left, ?_, ?_⟩
  · rintro y ⟨h1, h2⟩ (m | m)
    · exact h1 m
    · exact not_mem_Lr_of_mem_Fe h h2.2 m
  · ext y
    simp only [AbstractPiece.L, DegreeRestrictedPiece, CollarCutPiece, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_sdiff,
      Set.mem_empty_iff_false, not_false_eq_true, and_true, and_false]
    exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, not_mem_Lr_of_mem_Fe h c.2⟩, c⟩⟩

theorem isCuttable_lw (c : ℚ) : IsCuttable S.Δ (lw S d i c) := by
  have : ∀ F : Finset S.J, IsCuttable S.Δ {y | ∀ j ∈ F, (((d j : ℚ) : ℝ)) - (c : ℝ) < S.Δ.deg j y} := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa using (IsCuttable.all : IsCuttable S.Δ Set.univ)
    | insert a F ha ih =>
      have e : {y | ∀ j ∈ insert a F, (((d j : ℚ) : ℝ)) - (c : ℝ) < S.Δ.deg j y} =
          {y | (((d a : ℚ) - c : ℚ) : ℝ) < S.Δ.deg a y} ∩ {y | ∀ j ∈ F, (((d j : ℚ) : ℝ)) - (c : ℝ) < S.Δ.deg j y} := by
        ext y
        simp
      rw [e]
      exact IsCuttable.inf (IsCuttable.up a _) ih
  exact this _

theorem to_Vcc {c₁ c₂ t : ℚ} (hc : c₂ ≤ c₁) {T₁ T₂ T₁' T₂' : Set S.X.Pt} (h : T₂ ⊆ T₁) (h' : T₂' ⊆ T₁') :
    (DegreeRestrictedPiece S d i c₁ t T₁ T₁').HasPieceMap (DegreeRestrictedPiece S d i c₂ t T₂ T₂') := by
  have hl : lw S d i c₂ ⊆ lw S d i c₁ := by
    intro y m
    rw [mem_otherDegreesAbove_iff] at m ⊢
    intro j hj
    have : (c₂ : ℝ) ≤ c₁ := by exact_mod_cast hc
    linarith [m j hj]
  exact to_of subset_rfl fun _ h1 _ => ⟨h1, fun m => ⟨hl m.1, h m.2⟩, fun m => ⟨hl m.1, h' m.2⟩⟩

theorem mem_degreeAboveLocus_of_notMem {e t : ℚ} (h : (d i : ℚ) + e < t) {y : S.X.Pt} (m : y ∉ DegreeBelowLocus S i t) : y ∈ DegreeAboveLocus S d i e := by
  rw [mem_Lr, not_lt] at m
  rw [mem_degreeAboveLocus]
  have : (d i : ℝ) + e < t := by exact_mod_cast h
  linarith

theorem Fe_subset_of_le {e e' : ℚ} (h : e ≤ e') : DegreeAboveLocus S d i e' ⊆ DegreeAboveLocus S d i e := by
  intro y m
  rw [mem_degreeAboveLocus] at m ⊢
  have : (e : ℝ) ≤ e' := by exact_mod_cast h
  linarith

end CornerPieceInclusions
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CornerLiftAnnihilation
open IntegralModel₂ MiddleDegreeVanishing CornerPieceDefinitions CornerRestrictionConditions CornerPieceInclusions
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {n q B r : ℕ} {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}

def IsRepresentableSet (μ : ModelModification Λ S.X) (X : Set S.X.Pt) : Prop := ∃ T, μ.Rep T X

variable (d i) in
def Gd (μ : ModelModification Λ S.X) : Prop := (∀ j ∈ Finset.univ.erase i, μ.Cut S.Δ j (d j : ℚ)) ∧ IsRepresentableSet μ (OtherDegreeAboveLocus S d i) ∧
  IsRepresentableSet μ (OtherDegreeNeLocus S d i) ∧ IsRepresentableSet μ (DegreeAboveLocus S d i 0) ∧ IsRepresentableSet μ (DegreeAboveLocus S d i (1 / 2)) ∧ IsRepresentableSet μ (DegreeAboveLocus S d i (3 / 4)) ∧
  IsRepresentableSet μ (DegreeBelowLocus S i ((d i : ℚ) + 1 / 4)) ∧ IsRepresentableSet μ (DegreeBelowLocus S i ((d i : ℚ) + 5 / 8))

section
variable (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
include h1 hl hL

theorem isRepresentableSet_union {μ : ModelModification Λ S.X} {X Y : Set S.X.Pt} (hX : IsRepresentableSet μ X) (hY : IsRepresentableSet μ Y) : IsRepresentableSet μ (X ∪ Y) := by
  obtain ⟨T, hT⟩ := hX
  obtain ⟨T', hT'⟩ := hY
  exact ⟨_, ((h1 O K hl hL S.X).2.2.1 μ T T' X Y hT hT').2.1⟩
theorem isRepresentableSet_inter {μ : ModelModification Λ S.X} {X Y : Set S.X.Pt} (hX : IsRepresentableSet μ X) (hY : IsRepresentableSet μ Y) : IsRepresentableSet μ (X ∩ Y) := by
  obtain ⟨T, hT⟩ := hX
  obtain ⟨T', hT'⟩ := hY
  exact ⟨_, ((h1 O K hl hL S.X).2.2.1 μ T T' X Y hT hT').2.2⟩
theorem isRepresentableSet_univ (μ : ModelModification Λ S.X) : IsRepresentableSet μ Set.univ := ⟨_, ((h1 O K hl hL S.X).2.2.2.1 μ).2⟩
theorem empty_case (μ : ModelModification Λ S.X) : IsRepresentableSet μ ∅ := ⟨_, ((h1 O K hl hL S.X).2.2.2.1 μ).1⟩

theorem ex_reps {μ : ModelModification Λ S.X} {a : AbstractPiece S.X.Pt} (hF : IsRepresentableSet μ a.F) (hN : IsRepresentableSet μ a.N) (hT : IsRepresentableSet μ a.T) (hT' : IsRepresentableSet μ a.T') :
    ∃ s, μ.Reps s a := (h1 O K hl hL S.X).2.1 μ a hF hN hT hT'

theorem exists_refinement_isRepresentableSet_collar {μ : ModelModification Λ S.X} (c : ℚ) :
    ∃ (μ' : ModelModification Λ S.X) (_ : μ'.Over μ), IsRepresentableSet μ' (lw S d i c) := by
  obtain ⟨μ', o, -, h⟩ := (h1 O K hl hL S.X).1 ν S.J S.Δ μ {lw S d i c} (by simpa using isCuttable_lw c)
  exact ⟨μ', o, h _ (Finset.mem_singleton_self _)⟩

end

theorem isGoodModification_of_over (hM : PullbackConnectingCompatibility.M2 Λ S.X S.Δ) {μ' μ : ModelModification Λ S.X} (o : μ'.Over μ) (h : Gd d i μ) : Gd d i μ' := by
  have H := hM μ' μ o
  have R : ∀ {X}, IsRepresentableSet μ X → IsRepresentableSet μ' X := fun ⟨T, hT⟩ => ⟨_, H.2.2.2.1 _ _ hT⟩
  exact ⟨fun j hj => H.2.2.1 j _ (h.1 j hj), R h.2.1, R h.2.2.1, R h.2.2.2.1, R h.2.2.2.2.1, R h.2.2.2.2.2.1,
    R h.2.2.2.2.2.2.1, R h.2.2.2.2.2.2.2⟩

theorem c1_Fp (y : S.X.Pt) (h : y ∉ OtherDegreeAboveLocus S d i) (j : S.J) (hj : j ≠ i) : S.Δ.deg j y ≤ d j := nFp h j hj
theorem c2_Fp (y : S.X.Pt) (h : y ∉ OtherDegreeAboveLocus S d i) : y ∉ OtherDegreeNeLocus S d i ↔ ∀ j, j ≠ i → S.Δ.deg j y = d j := by
  constructor
  · exact fun h' j hj => nNp h' j hj
  · rintro h' ⟨j, hj, hne⟩
    exact hne (h' j hj)
theorem c1_V (t : ℚ) (y : S.X.Pt) (h : y ∉ OtherDegreeAboveLocus S d i ∪ DegreeBelowLocus S i t) (j : S.J) (hj : j ≠ i) : S.Δ.deg j y ≤ d j :=
  nFp (fun m => h (Or.inl m)) j hj
theorem c2_V (t : ℚ) (y : S.X.Pt) (h : y ∉ OtherDegreeAboveLocus S d i ∪ DegreeBelowLocus S i t) :
    y ∉ OtherDegreeNeLocus S d i ∪ DegreeBelowLocus S i t ↔ ∀ j, j ≠ i → S.Δ.deg j y = d j := by
  rw [← c2_Fp y (fun m => h (Or.inl m))]
  constructor
  · exact fun h' m => h' (Or.inl m)
  · rintro h' (m | m)
    · exact h' m
    · exact h (Or.inr m)

section
variable (h1 : StA1 Λ l) (hK : ModificationLimitVanishing Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (hM : PullbackConnectingCompatibility.M2 Λ S.X S.Δ)
include h1 hK hl hL hM

theorem exists_pullback_mem_range_collar {M₀ M : Set S.X.Pt} (hM' : OtherDegreeAboveLocus S d i ⊆ M) (hM₀ : OtherDegreeAboveLocus S d i ⊆ M₀) (hMM : M ⊆ M₀)
    (hc1 : ∀ y, y ∉ M → ∀ j, j ≠ i → S.Δ.deg j y ≤ d j)
    (hc2 : ∀ y, y ∉ M → (y ∉ M₀ ↔ ∀ j, j ≠ i → S.Δ.deg j y = d j))
    {μ : ModelModification Λ S.X} (hg : Gd d i μ) {s₀ s : TruncationPiece μ.B.M}
    (h₀ : μ.Reps s₀ ⟨OtherDegreeAboveLocus S d i, M₀, Set.univ, ∅, hM₀⟩) (h : μ.Reps s ⟨OtherDegreeAboveLocus S d i, M, Set.univ, ∅, hM'⟩) (b : ℤ)
    (z : HS Λ μ.B s₀ b) (c₁ : ℚ) (hc₁ : 0 < c₁) :
    ∃ (μ' : ModelModification Λ S.X) (o : μ'.Over μ) (c : ℚ) (p : TruncationPiece μ'.B.M), 0 < c ∧ c ≤ c₁ ∧ Gd d i μ' ∧ IsRepresentableSet μ' (lw S d i c) ∧
      μ'.Reps p ⟨OtherDegreeAboveLocus S d i, M, lw S d i c ∩ Set.univ, lw S d i c ∩ ∅, hM'⟩ ∧
      o.pul s₀ (s₀.pre o.r) b z ∈ Set.range (dgo Λ μ'.B p (s₀.pre o.r) b) := by
  obtain ⟨c₀, hc₀, H⟩ := (piece_restriction_conditions h1 hK hl hL hM' hM₀ hMM hc1 hc2 hg.1 h₀ h b).1 z
  set c := min c₀ c₁
  have hc : 0 < c := lt_min hc₀ hc₁
  obtain ⟨μ', o, T, hT⟩ := exists_refinement_isRepresentableSet_collar h1 hl hL (μ := μ) (d := d) (i := i) c
  refine ⟨μ', o, c, (s.pre o.r).wt (ClosedPair.cl T hT.1), hc, min_le_right _ _, isGoodModification_of_over hM o hg, ⟨T, hT⟩, ?_,
    H μ' o c T hT hc (min_le_left _ _)⟩
  have hp := (h1 O K hl hL S.X).2.2.2.2.2.1 μ' μ o s _ h
  have H4 := (h1 O K hl hL S.X).2.2.2.1 μ'
  exact ⟨hp.1, hp.2.1, rep_congr hT (Set.inter_univ _).symm, rep_congr H4.1 (Set.inter_empty _).symm⟩

theorem exists_thinner_collar_pullback_eq_zero {M₀ M : Set S.X.Pt} (hM' : OtherDegreeAboveLocus S d i ⊆ M) (hM₀ : OtherDegreeAboveLocus S d i ⊆ M₀) (hMM : M ⊆ M₀)
    (hc1 : ∀ y, y ∉ M → ∀ j, j ≠ i → S.Δ.deg j y ≤ d j)
    (hc2 : ∀ y, y ∉ M → (y ∉ M₀ ↔ ∀ j, j ≠ i → S.Δ.deg j y = d j))
    {μ : ModelModification Λ S.X} (hg : Gd d i μ) {s₀ s : TruncationPiece μ.B.M} {c₁ : ℚ} (hc₁ : 0 < c₁)
    (h₀ : μ.Reps s₀ ⟨OtherDegreeAboveLocus S d i, M₀, Set.univ, ∅, hM₀⟩)
    (h : μ.Reps s ⟨OtherDegreeAboveLocus S d i, M, lw S d i c₁ ∩ Set.univ, lw S d i c₁ ∩ ∅, hM'⟩) (b : ℤ)
    (x : HS Λ μ.B s b) (hx : dgo Λ μ.B s s₀ b x = 0) :
    ∃ (μ' : ModelModification Λ S.X) (o : μ'.Over μ) (c : ℚ) (p : TruncationPiece μ'.B.M), 0 < c ∧ c ≤ c₁ ∧ Gd d i μ' ∧ IsRepresentableSet μ' (lw S d i c) ∧
      μ'.Reps p ⟨OtherDegreeAboveLocus S d i, M, lw S d i c ∩ Set.univ, lw S d i c ∩ ∅, hM'⟩ ∧ o.pul s p b x = 0 := by
  have H4 := (h1 O K hl hL S.X).2.2.2.1 μ
  have ht' : s.t.T' = ∅ := rep_eq h1 hl hL h.2.2.2 (rep_congr H4.1 (Set.inter_empty _).symm)
  have ht : μ.Rep s.t.T (lw S d i c₁) := rep_congr h.2.2.1 (Set.inter_univ _)
  obtain ⟨c₀, hc₀, H⟩ := (piece_restriction_conditions h1 hK hl hL hM' hM₀ hMM hc1 hc2 hg.1 h₀ h b).2 c₁ hc₁ ht' ht x hx
  set c := min c₀ c₁
  have hc : 0 < c := lt_min hc₀ hc₁
  obtain ⟨μ', o, T, hT⟩ := exists_refinement_isRepresentableSet_collar h1 hl hL (μ := μ) (d := d) (i := i) c
  refine ⟨μ', o, c, (s.pre o.r).wt (ClosedPair.cl T hT.1), hc, min_le_right _ _, isGoodModification_of_over hM o hg, ⟨T, hT⟩, ?_,
    H μ' o c T hT hc (min_le_left _ _)⟩
  have hp := (h1 O K hl hL S.X).2.2.2.2.2.1 μ' μ o s _ h
  have H4' := (h1 O K hl hL S.X).2.2.2.1 μ'
  exact ⟨hp.1, hp.2.1, rep_congr hT (Set.inter_univ _).symm, rep_congr H4'.1 (Set.inter_empty _).symm⟩

end

end CornerLiftAnnihilation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CornerBijectionStep
open IntegralModel₂ MiddleDegreeVanishing CornerPieceDefinitions PullbackConnectingCompatibility CornerRestrictionConditions CornerPieceInclusions CornerLiftAnnihilation
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {n q B r : ℕ} {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}

theorem le1 (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (hI : IdentityModificationExists Λ S.X) {μ : ModelModification Λ S.X}
    {s s' : TruncationPiece μ.B.M} {a a' : AbstractPiece S.X.Pt} (h : μ.Reps s a) (h' : μ.Reps s' a') (t : a.HasPieceMap a') : s'.TruncationPieceLeOver (𝟙 _) s := by
  have := (h1 O K hl hL S.X).2.2.2.2.2.2.1 μ μ (idOver hI μ) s s' a a' h h' t
  rwa [idOver_r] at this

theorem truncationPiece_le_of_over (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {μ μ' : ModelModification Λ S.X} (o : μ'.Over μ)
    {s : TruncationPiece μ.B.M} {s' : TruncationPiece μ'.B.M} {a a' : AbstractPiece S.X.Pt} (h : μ.Reps s a) (h' : μ'.Reps s' a') (t : a.HasPieceMap a') :
    s'.TruncationPieceLeOver o.r s := (h1 O K hl hL S.X).2.2.2.2.2.2.1 μ' μ o s s' a a' h h' t

theorem pce_trp_of_reps (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {μ : ModelModification Λ S.X} {s₁ s₂ s₃ : TruncationPiece μ.B.M}
    {a₁ a₂ a₃ : AbstractPiece S.X.Pt} (h₁ : μ.Reps s₁ a₁) (h₂ : μ.Reps s₂ a₂) (h₃ : μ.Reps s₃ a₃) (t : AbstractPiece.IsAbstractPieceTriple a₁ a₂ a₃) :
    TruncationPiece.IsPieceTriple s₁ s₂ s₃ := (h1 O K hl hL S.X).2.2.2.2.2.2.2.1 μ s₁ s₂ s₃ a₁ a₂ a₃ h₁ h₂ h₃ t

theorem bij (h2 : AnnihilationTransfer Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (hfam : Fam Λ S.U) {μ : ModelModification Λ S.X}
    {s s' : TruncationPiece μ.B.M} {a a' : AbstractPiece S.X.Pt} (h : μ.Reps s a) (h' : μ.Reps s' a') (t : a.HasPieceMap a')
    (opt : a'.F = a.F ∧ a.N ⊆ a'.N ∧ a.Nᶜ ∩ a.T ⊆ a'.Nᶜ ∧ a'.L = a.L) (b : ℤ) :
    Function.Bijective (dgo Λ μ.B s s' b) :=
  ((h2 O K hl hL S.X S.Gn S.U hfam 1 1 1 b).2.1 a a' t (Or.inr (Or.inr opt))).1 μ s s' h h'

theorem stepA (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (hK : ModificationLimitVanishing Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
    (hM : M2 Λ S.X S.Δ) (hI : IdentityModificationExists Λ S.X) (hfam : Fam Λ S.U)
    (del : ∀ (A : IntegralModel₂ O K) (s₃ s₁ : TruncationPiece A.M) (b : ℤ), HS Λ A s₃ b →ₗ[Λ] HS Λ A s₁ (b + 1))
    (hex : ∀ (A : IntegralModel₂ O K) s₁ s₂ s₃, TruncationPiece.IsPieceTriple s₁ s₂ s₃ → ∀ b, Function.Exact (dgo Λ A s₁ s₂ b) (dgo Λ A s₂ s₃ b) ∧
      Function.Exact (dgo Λ A s₂ s₃ b) (del A s₃ s₁ b) ∧ Function.Exact (del A s₃ s₁ b) (dgo Λ A s₁ s₂ (b + 1)))
    {μ₀ : ModelModification Λ S.X} (hg : Gd d i μ₀) {s0 : TruncationPiece μ₀.B.M} (hs0 : μ₀.Reps s0 (P0 S d i Set.univ (DegreeAboveLocus S d i 0)))
    (b : ℤ) (x : HS Λ μ₀.B s0 (b + 1)) :
    ∃ (μ₂ : ModelModification Λ S.X) (o : μ₂.Over μ₀) (c : ℚ) (a2 ac2 r2 : TruncationPiece μ₂.B.M), 0 < c ∧ c ≤ 1 / 2 ∧ Gd d i μ₂ ∧
      IsRepresentableSet μ₂ (lw S d i c) ∧ μ₂.Reps a2 (P0 S d i Set.univ (DegreeAboveLocus S d i (1 / 2))) ∧
      μ₂.Reps ac2 (CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i (1 / 2))) ∧ μ₂.Reps r2 (P0 S d i (DegreeAboveLocus S d i (1 / 2)) ∅) ∧
      ∃ v ε, o.pul s0 a2 (b + 1) x = dgo Λ μ₂.B ac2 a2 (b + 1) v + del μ₂.B r2 a2 b ε := by
  have RU := isRepresentableSet_univ (S := S) h1 hl hL
  have RE := empty_case (S := S) h1 hl hL
  have PRE := (h1 O K hl hL S.X).2.2.2.2.2.1
  have t_refl0 : (P0 S d i Set.univ ∅).HasPieceMap (P0 S d i Set.univ ∅) := to_P0 subset_rfl subset_rfl
  have t_s0a0 : (P0 S d i Set.univ (DegreeAboveLocus S d i 0)).HasPieceMap (P0 S d i Set.univ ∅) := to_P0 subset_rfl (Set.empty_subset _)
  have t_a0v1 : (P0 S d i Set.univ ∅).HasPieceMap (V0 S d i ((d i : ℚ) + 1 / 4) Set.univ ∅) :=
    to_basePieceBaseOpen (fun _ _ m => m) (fun _ _ m => m)
  obtain ⟨a0, ha0⟩ := ex_reps h1 hl hL (a := P0 S d i Set.univ ∅) hg.2.1 hg.2.2.1 (RU _) (RE _)
  obtain ⟨r0, hr0⟩ := ex_reps h1 hl hL (a := P0 S d i (DegreeAboveLocus S d i 0) ∅) hg.2.1 hg.2.2.1 hg.2.2.2.1 (RE _)
  obtain ⟨q0, hq0⟩ := ex_reps h1 hl hL (a := ⟨OtherDegreeAboveLocus S d i, OtherDegreeAboveLocus S d i, Set.univ, ∅, subset_rfl⟩) hg.2.1 hg.2.1 (RU _) (RE _)
  obtain ⟨v1, hv1⟩ := ex_reps h1 hl hL (a := V0 S d i ((d i : ℚ) + 1 / 4) Set.univ ∅) hg.2.1
    (isRepresentableSet_union h1 hl hL hg.2.2.1 hg.2.2.2.2.2.2.1) (RU _) (RE _)
  have F1 : dgo Λ μ₀.B a0 v1 (b + 1) (dgo Λ μ₀.B s0 a0 (b + 1) x) = 0 := by
    have T1 := pce_trp_of_reps h1 hl hL hs0 ha0 hr0 (trp_P0_of_subset (Set.empty_subset _) (Set.subset_univ _))
    rw [dgo_dgo hM hI (le1 h1 hl hL hI ha0 hr0 (to_P0 (Set.subset_univ _) subset_rfl))
      (le1 h1 hl hL hI hr0 hv1 (to_basePieceBaseOpen (fun y m _ => mem_degreeAboveLocus_of_notMem (by linarith) m) (fun _ _ m => m))),
      ((hex _ _ _ _ T1 (b + 1)).1 _).2 ⟨x, rfl⟩, map_zero]
  obtain ⟨μ₁, o₁, c, w0, hc, hc2, hg1, hrl1, hw0, w, hw⟩ := exists_pullback_mem_range_collar h1 hK hl hL hM (M₀ := OtherDegreeNeLocus S d i) (M := OtherDegreeAboveLocus S d i)
    subset_rfl (Fp_le S d i) (Fp_le S d i) c1_Fp c2_Fp hg ha0 hq0 (b + 1) (dgo Λ μ₀.B s0 a0 (b + 1) x) (1 / 2)
    (by norm_num)
  have ha1 : μ₁.Reps (a0.pre o₁.r) (P0 S d i Set.univ ∅) := PRE μ₁ μ₀ o₁ a0 _ ha0
  have hv1' : μ₁.Reps (v1.pre o₁.r) (V0 S d i ((d i : ℚ) + 1 / 4) Set.univ ∅) := PRE μ₁ μ₀ o₁ v1 _ hv1
  obtain ⟨vc1, hvc1⟩ := ex_reps h1 hl hL (a := DegreeRestrictedPiece S d i c ((d i : ℚ) + 1 / 4) Set.univ ∅) hg1.2.1
    (isRepresentableSet_union h1 hl hL hg1.2.1 hg1.2.2.2.2.2.2.1) (isRepresentableSet_inter h1 hl hL hrl1 (RU _)) (isRepresentableSet_inter h1 hl hL hrl1 (RE _))
  have F2 : dgo Λ μ₁.B vc1 (v1.pre o₁.r) (b + 1) (dgo Λ μ₁.B w0 vc1 (b + 1) w) = 0 := by
    calc dgo Λ μ₁.B vc1 (v1.pre o₁.r) (b + 1) (dgo Λ μ₁.B w0 vc1 (b + 1) w)
        = dgo Λ μ₁.B w0 (v1.pre o₁.r) (b + 1) w :=
          (dgo_dgo hM hI (le1 h1 hl hL hI hw0 hvc1 (collarPiece_to_degreeRestrictedPiece subset_rfl subset_rfl))
            (le1 h1 hl hL hI hvc1 hv1' (to_VcV0 hc)) _ _).symm
      _ = dgo Λ μ₁.B (a0.pre o₁.r) (v1.pre o₁.r) (b + 1) (dgo Λ μ₁.B w0 (a0.pre o₁.r) (b + 1) w) :=
          dgo_dgo hM hI (le1 h1 hl hL hI hw0 ha1 (to_cutPieceBasePiece hc)) (le1 h1 hl hL hI ha1 hv1' t_a0v1) _ _
      _ = dgo Λ μ₁.B (a0.pre o₁.r) (v1.pre o₁.r) (b + 1)
          (o₁.pul a0 (a0.pre o₁.r) (b + 1) (dgo Λ μ₀.B s0 a0 (b + 1) x)) := by rw [hw]
      _ = o₁.pul a0 (v1.pre o₁.r) (b + 1) (dgo Λ μ₀.B s0 a0 (b + 1) x) :=
          (pullback_eq_pieceMap_pullback hM hI o₁ (truncationPiece_le_of_over h1 hl hL o₁ ha0 ha1 t_refl0) (le1 h1 hl hL hI ha1 hv1' t_a0v1) _ _).symm
      _ = o₁.pul v1 (v1.pre o₁.r) (b + 1) (dgo Λ μ₀.B a0 v1 (b + 1) (dgo Λ μ₀.B s0 a0 (b + 1) x)) :=
          pullback_dgo hM hI o₁ (le1 h1 hl hL hI ha0 hv1 t_a0v1) (truncationPiece_le_of_over h1 hl hL o₁ hv1 hv1' (to_V0 subset_rfl subset_rfl)) _ _
      _ = 0 := by rw [F1, map_zero]
  obtain ⟨μ₂, o₂, c', vq, hc', hc'c, hg2, hrl2, hvq, hvq0⟩ := exists_thinner_collar_pullback_eq_zero h1 hK hl hL hM
    (M₀ := OtherDegreeNeLocus S d i ∪ DegreeBelowLocus S i ((d i : ℚ) + 1 / 4)) (M := OtherDegreeAboveLocus S d i ∪ DegreeBelowLocus S i ((d i : ℚ) + 1 / 4))
    Set.subset_union_left ((Fp_le S d i).trans Set.subset_union_left) (Set.union_subset_union_left _ (Fp_le S d i))
    (c1_V _) (c2_V _) hg1 hc hv1' hvc1 (b + 1) _ F2
  have RL : ∀ {Y : Set S.X.Pt}, IsRepresentableSet μ₂ Y → IsRepresentableSet μ₂ (lw S d i c' ∩ Y) := fun h => isRepresentableSet_inter h1 hl hL hrl2 h
  obtain ⟨wc, hwc⟩ := ex_reps h1 hl hL (a := CollarCutPiece S d i c' Set.univ ∅) hg2.2.1 hg2.2.1 (RL (RU _)) (RL (RE _))
  obtain ⟨rc2, hrc2⟩ := ex_reps h1 hl hL (a := CollarCutPiece S d i c' (DegreeAboveLocus S d i (1 / 2)) ∅) hg2.2.1 hg2.2.1
    (RL hg2.2.2.2.2.1) (RL (RE _))
  obtain ⟨vrc2, hvrc2⟩ := ex_reps h1 hl hL (a := DegreeRestrictedPiece S d i c' ((d i : ℚ) + 1 / 4) (DegreeAboveLocus S d i (1 / 2)) ∅) hg2.2.1
    (isRepresentableSet_union h1 hl hL hg2.2.1 hg2.2.2.2.2.2.2.1) (RL hg2.2.2.2.2.1) (RL (RE _))
  obtain ⟨ac2, hac2⟩ := ex_reps h1 hl hL (a := CollarCutPiece S d i c' Set.univ (DegreeAboveLocus S d i (1 / 2))) hg2.2.1 hg2.2.1
    (RL (RU _)) (RL hg2.2.2.2.2.1)
  obtain ⟨a2, ha2⟩ := ex_reps h1 hl hL (a := P0 S d i Set.univ (DegreeAboveLocus S d i (1 / 2))) hg2.2.1 hg2.2.2.1 (RU _)
    hg2.2.2.2.2.1
  obtain ⟨al2, hal2⟩ := ex_reps h1 hl hL (a := P0 S d i Set.univ ∅) hg2.2.1 hg2.2.2.1 (RU _) (RE _)
  obtain ⟨r2, hr2⟩ := ex_reps h1 hl hL (a := P0 S d i (DegreeAboveLocus S d i (1 / 2)) ∅) hg2.2.1 hg2.2.2.1 hg2.2.2.2.2.1 (RE _)
  have F3 : dgo Λ μ₂.B wc rc2 (b + 1) (o₂.pul w0 wc (b + 1) w) = 0 := by
    have hb := bij h2 hl hL hfam hrc2 hvrc2 (collarPiece_to_degreeRestrictedPiece subset_rfl subset_rfl) (excision_collarPiece_degreeRestrictedPiece (by linarith)) (b + 1)
    apply hb.1
    rw [map_zero]
    calc dgo Λ μ₂.B rc2 vrc2 (b + 1) (dgo Λ μ₂.B wc rc2 (b + 1) (o₂.pul w0 wc (b + 1) w))
        = dgo Λ μ₂.B wc vrc2 (b + 1) (o₂.pul w0 wc (b + 1) w) :=
          (dgo_dgo hM hI (le1 h1 hl hL hI hwc hrc2 (collarPiece_to_collarPiece_of_le le_rfl (Set.subset_univ _) subset_rfl))
            (le1 h1 hl hL hI hrc2 hvrc2 (collarPiece_to_degreeRestrictedPiece subset_rfl subset_rfl)) _ _).symm
      _ = dgo Λ μ₂.B vq vrc2 (b + 1) (dgo Λ μ₂.B wc vq (b + 1) (o₂.pul w0 wc (b + 1) w)) :=
          dgo_dgo hM hI (le1 h1 hl hL hI hwc hvq (collarPiece_to_degreeRestrictedPiece subset_rfl subset_rfl))
            (le1 h1 hl hL hI hvq hvrc2 (to_Vc (Set.subset_univ _) subset_rfl)) _ _
      _ = dgo Λ μ₂.B vq vrc2 (b + 1) (o₂.pul w0 vq (b + 1) w) :=
          congrArg (dgo Λ μ₂.B vq vrc2 (b + 1)) (pullback_eq_pieceMap_pullback hM hI o₂
            (truncationPiece_le_of_over h1 hl hL o₂ hw0 hwc (collarPiece_to_collarPiece_of_le hc'c subset_rfl subset_rfl))
            (le1 h1 hl hL hI hwc hvq (collarPiece_to_degreeRestrictedPiece subset_rfl subset_rfl)) _ _).symm
      _ = dgo Λ μ₂.B vq vrc2 (b + 1) (o₂.pul vc1 vq (b + 1) (dgo Λ μ₁.B w0 vc1 (b + 1) w)) :=
          congrArg (dgo Λ μ₂.B vq vrc2 (b + 1)) (pullback_dgo hM hI o₂
            (le1 h1 hl hL hI hw0 hvc1 (collarPiece_to_degreeRestrictedPiece subset_rfl subset_rfl))
            (truncationPiece_le_of_over h1 hl hL o₂ hvc1 hvq (to_Vcc hc'c subset_rfl subset_rfl)) _ _)
      _ = 0 := by rw [hvq0, map_zero]
  have T2c := pce_trp_of_reps h1 hl hL hac2 hwc hrc2 (trp_Pc_of_subset (Set.empty_subset _) (Set.subset_univ _))
  obtain ⟨v, hv⟩ := ((hex _ _ _ _ T2c (b + 1)).1 _).1 F3
  obtain ⟨o₂₀, hr₂₀, -⟩ := (hM μ₁ μ₀ o₁).2.2.2.2.1 μ₂ o₂
  have F4 : dgo Λ μ₂.B a2 al2 (b + 1) (o₂₀.pul s0 a2 (b + 1) x - dgo Λ μ₂.B ac2 a2 (b + 1) v) = 0 := by
    rw [map_sub, sub_eq_zero]
    calc dgo Λ μ₂.B a2 al2 (b + 1) (o₂₀.pul s0 a2 (b + 1) x) = o₂₀.pul s0 al2 (b + 1) x :=
          (pullback_eq_pieceMap_pullback hM hI o₂₀ (truncationPiece_le_of_over h1 hl hL o₂₀ hs0 ha2 (to_P0 subset_rfl (Fe_subset_of_le (by norm_num))))
            (le1 h1 hl hL hI ha2 hal2 (to_P0 subset_rfl (Set.empty_subset _))) _ _).symm
      _ = o₂₀.pul a0 al2 (b + 1) (dgo Λ μ₀.B s0 a0 (b + 1) x) :=
          pullback_dgo hM hI o₂₀ (le1 h1 hl hL hI hs0 ha0 t_s0a0) (truncationPiece_le_of_over h1 hl hL o₂₀ ha0 hal2 t_refl0) _ _
      _ = o₂.pul (a0.pre o₁.r) al2 (b + 1) (o₁.pul a0 (a0.pre o₁.r) (b + 1) (dgo Λ μ₀.B s0 a0 (b + 1) x)) :=
          over_pullback_comp_apply hM o₁ o₂ o₂₀ hr₂₀ (truncationPiece_le_of_over h1 hl hL o₁ ha0 ha1 t_refl0) (truncationPiece_le_of_over h1 hl hL o₂ ha1 hal2 t_refl0) _ _
      _ = o₂.pul (a0.pre o₁.r) al2 (b + 1) (dgo Λ μ₁.B w0 (a0.pre o₁.r) (b + 1) w) := by rw [hw]
      _ = o₂.pul w0 al2 (b + 1) w :=
          (pullback_dgo hM hI o₂ (le1 h1 hl hL hI hw0 ha1 (to_cutPieceBasePiece hc)) (truncationPiece_le_of_over h1 hl hL o₂ ha1 hal2 t_refl0) _ _).symm
      _ = dgo Λ μ₂.B wc al2 (b + 1) (o₂.pul w0 wc (b + 1) w) :=
          pullback_eq_pieceMap_pullback hM hI o₂ (truncationPiece_le_of_over h1 hl hL o₂ hw0 hwc (collarPiece_to_collarPiece_of_le hc'c subset_rfl subset_rfl))
            (le1 h1 hl hL hI hwc hal2 (to_cutPieceBasePiece hc')) _ _
      _ = dgo Λ μ₂.B wc al2 (b + 1) (dgo Λ μ₂.B ac2 wc (b + 1) v) := by rw [hv]
      _ = dgo Λ μ₂.B ac2 al2 (b + 1) v :=
          (dgo_dgo hM hI (le1 h1 hl hL hI hac2 hwc (collarPiece_to_collarPiece_of_le le_rfl subset_rfl (Set.empty_subset _)))
            (le1 h1 hl hL hI hwc hal2 (to_cutPieceBasePiece hc')) _ _).symm
      _ = dgo Λ μ₂.B a2 al2 (b + 1) (dgo Λ μ₂.B ac2 a2 (b + 1) v) :=
          dgo_dgo hM hI (le1 h1 hl hL hI hac2 ha2 (to_cutPieceBasePiece hc'))
            (le1 h1 hl hL hI ha2 hal2 (to_P0 subset_rfl (Set.empty_subset _))) _ _
  have T2 := pce_trp_of_reps h1 hl hL ha2 hal2 hr2 (trp_P0_of_subset (Set.empty_subset _) (Set.subset_univ _))
  obtain ⟨ε, hε⟩ := ((hex _ _ _ _ T2 b).2.2 _).1 F4
  exact ⟨μ₂, o₂₀, c', a2, ac2, r2, hc', hc'c.trans hc2, hg2, hrl2, ha2, hac2, hr2, v, ε, by
    rw [hε, add_sub_cancel]⟩

end CornerBijectionStep
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CornerInductionStep
open IntegralModel₂ MiddleDegreeVanishing CornerPieceDefinitions PullbackConnectingCompatibility CornerRestrictionConditions CornerPieceInclusions CornerLiftAnnihilation CornerBijectionStep
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {n q B r : ℕ} {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}

theorem stepB (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (hK : ModificationLimitVanishing Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
    (hM : M2 Λ S.X S.Δ) (hI : IdentityModificationExists Λ S.X) (hfam : Fam Λ S.U) (hPB : ∀ μ : ModelModification Λ S.X, μ.B.HasProperBaseChange Λ)
    (del : ∀ (A : IntegralModel₂ O K) (s₃ s₁ : TruncationPiece A.M) (b : ℤ), HS Λ A s₃ b →ₗ[Λ] HS Λ A s₁ (b + 1))
    (hdel : ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), A'.HasProperBaseChange Λ → ∀ s₁' s₂' s₃' s₁ s₂ s₃, TruncationPiece.IsPieceTriple s₁' s₂' s₃' → TruncationPiece.IsPieceTriple s₁ s₂ s₃ →
      γ.Adm s₁' s₁ → γ.Adm s₂' s₂ → γ.Adm s₃' s₃ → ∀ b,
      del A s₃ s₁ b ∘ₗ γ.op Λ s₃' s₃ b = γ.op Λ s₁' s₁ (b + 1) ∘ₗ del A' s₃' s₁' b)
    {μ₂ : ModelModification Λ S.X} (hg2 : Gd d i μ₂) {c' : ℚ} (hc' : 0 < c') {a2 ac2 r2 : TruncationPiece μ₂.B.M}
    (ha2 : μ₂.Reps a2 (P0 S d i Set.univ (DegreeAboveLocus S d i (1 / 2))))
    (hac2 : μ₂.Reps ac2 (CollarCutPiece S d i c' Set.univ (DegreeAboveLocus S d i (1 / 2)))) (hr2 : μ₂.Reps r2 (P0 S d i (DegreeAboveLocus S d i (1 / 2)) ∅))
    (b : ℤ) (v : HS Λ μ₂.B ac2 (b + 1)) (ε : HS Λ μ₂.B r2 b) :
    ∃ (μ₃ : ModelModification Λ S.X) (o : μ₃.Over μ₂) (c : ℚ) (a3 ac3 : TruncationPiece μ₃.B.M), 0 < c ∧ c ≤ c' ∧
      μ₃.Reps a3 (P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4))) ∧ μ₃.Reps ac3 (CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i (3 / 4))) ∧
      o.pul a2 a3 (b + 1) (dgo Λ μ₂.B ac2 a2 (b + 1) v + del μ₂.B r2 a2 b ε) ∈
        Set.range (dgo Λ μ₃.B ac3 a3 (b + 1)) := by
  have RU := isRepresentableSet_univ (S := S) h1 hl hL
  have RE := empty_case (S := S) h1 hl hL
  have PRE := (h1 O K hl hL S.X).2.2.2.2.2.1
  have t_r2v2 : (P0 S d i (DegreeAboveLocus S d i (1 / 2)) ∅).HasPieceMap (V0 S d i ((d i : ℚ) + 5 / 8) Set.univ ∅) :=
    to_basePieceBaseOpen (fun y m _ => mem_degreeAboveLocus_of_notMem (by linarith) m) (fun _ _ m => m)
  have hFe : DegreeAboveLocus S d i (3 / 4) ⊆ DegreeAboveLocus S d i (1 / 2) := Fe_subset_of_le (by norm_num)
  obtain ⟨v2, hv2⟩ := ex_reps h1 hl hL (a := V0 S d i ((d i : ℚ) + 5 / 8) Set.univ ∅) hg2.2.1
    (isRepresentableSet_union h1 hl hL hg2.2.2.1 hg2.2.2.2.2.2.2.2) (RU _) (RE _)
  obtain ⟨vq2, hvq2⟩ := ex_reps h1 hl hL
    (a := ⟨OtherDegreeAboveLocus S d i, OtherDegreeAboveLocus S d i ∪ DegreeBelowLocus S i ((d i : ℚ) + 5 / 8), Set.univ, ∅, Set.subset_union_left⟩) hg2.2.1
    (isRepresentableSet_union h1 hl hL hg2.2.1 hg2.2.2.2.2.2.2.2) (RU _) (RE _)
  obtain ⟨al2, hal2⟩ := ex_reps h1 hl hL (a := P0 S d i Set.univ ∅) hg2.2.1 hg2.2.2.1 (RU _) (RE _)
  obtain ⟨μ₃, o₃, c, vc3, hc, hcc, hg3, hrl3, hvc3, η, hη⟩ := exists_pullback_mem_range_collar h1 hK hl hL hM
    (M₀ := OtherDegreeNeLocus S d i ∪ DegreeBelowLocus S i ((d i : ℚ) + 5 / 8)) (M := OtherDegreeAboveLocus S d i ∪ DegreeBelowLocus S i ((d i : ℚ) + 5 / 8))
    Set.subset_union_left ((Fp_le S d i).trans Set.subset_union_left) (Set.union_subset_union_left _ (Fp_le S d i))
    (c1_V _) (c2_V _) hg2 hv2 hvq2 b (dgo Λ μ₂.B r2 v2 b ε) c' hc'
  have hv2' : μ₃.Reps (v2.pre o₃.r) (V0 S d i ((d i : ℚ) + 5 / 8) Set.univ ∅) := PRE μ₃ μ₂ o₃ v2 _ hv2
  have RL : ∀ {Y : Set S.X.Pt}, IsRepresentableSet μ₃ Y → IsRepresentableSet μ₃ (lw S d i c ∩ Y) := fun h => isRepresentableSet_inter h1 hl hL hrl3 h
  have RLr := isRepresentableSet_union h1 hl hL hg3.2.1 hg3.2.2.2.2.2.2.2
  have RNr := isRepresentableSet_union h1 hl hL hg3.2.2.1 hg3.2.2.2.2.2.2.2
  obtain ⟨vrc3, hvrc3⟩ := ex_reps h1 hl hL (a := DegreeRestrictedPiece S d i c ((d i : ℚ) + 5 / 8) (DegreeAboveLocus S d i (3 / 4)) ∅) hg3.2.1
    RLr (RL hg3.2.2.2.2.2.1) (RL (RE _))
  obtain ⟨rc3, hrc3⟩ := ex_reps h1 hl hL (a := CollarCutPiece S d i c (DegreeAboveLocus S d i (3 / 4)) ∅) hg3.2.1 hg3.2.1
    (RL hg3.2.2.2.2.2.1) (RL (RE _))
  obtain ⟨vr3, hvr3⟩ := ex_reps h1 hl hL (a := V0 S d i ((d i : ℚ) + 5 / 8) (DegreeAboveLocus S d i (3 / 4)) ∅) hg3.2.1
    RNr hg3.2.2.2.2.2.1 (RE _)
  obtain ⟨r3, hr3⟩ := ex_reps h1 hl hL (a := P0 S d i (DegreeAboveLocus S d i (3 / 4)) ∅) hg3.2.1 hg3.2.2.1 hg3.2.2.2.2.2.1 (RE _)
  obtain ⟨a3, ha3⟩ := ex_reps h1 hl hL (a := P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4))) hg3.2.1 hg3.2.2.1 (RU _)
    hg3.2.2.2.2.2.1
  obtain ⟨al3, hal3⟩ := ex_reps h1 hl hL (a := P0 S d i Set.univ ∅) hg3.2.1 hg3.2.2.1 (RU _) (RE _)
  obtain ⟨ac3, hac3⟩ := ex_reps h1 hl hL (a := CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i (3 / 4))) hg3.2.1 hg3.2.1
    (RL (RU _)) (RL hg3.2.2.2.2.2.1)
  obtain ⟨wc3, hwc3⟩ := ex_reps h1 hl hL (a := CollarCutPiece S d i c Set.univ ∅) hg3.2.1 hg3.2.1 (RL (RU _)) (RL (RE _))
  obtain ⟨η', hη'⟩ := (bij h2 hl hL hfam hrc3 hvrc3 (collarPiece_to_degreeRestrictedPiece subset_rfl subset_rfl) (excision_collarPiece_degreeRestrictedPiece (by linarith)) b).2
    (dgo Λ μ₃.B vc3 vrc3 b η)
  have hcellTo : (P0 S d i (DegreeAboveLocus S d i (3 / 4)) ∅).HasPieceMap (V0 S d i ((d i : ℚ) + 5 / 8) (DegreeAboveLocus S d i (3 / 4)) ∅) :=
    to_basePieceBaseOpen (fun _ _ m => m) (fun _ _ m => m)
  have F6 : dgo Λ μ₃.B rc3 r3 b η' = o₃.pul r2 r3 b ε := by
    apply (bij h2 hl hL hfam hr3 hvr3 hcellTo (iso_basePieceBaseOpen (by linarith)) b).1
    calc dgo Λ μ₃.B r3 vr3 b (dgo Λ μ₃.B rc3 r3 b η') = dgo Λ μ₃.B rc3 vr3 b η' :=
          (dgo_dgo hM hI (le1 h1 hl hL hI hrc3 hr3 (to_cutPieceBasePiece hc)) (le1 h1 hl hL hI hr3 hvr3 hcellTo) _ _).symm
      _ = dgo Λ μ₃.B vrc3 vr3 b (dgo Λ μ₃.B rc3 vrc3 b η') :=
          dgo_dgo hM hI (le1 h1 hl hL hI hrc3 hvrc3 (collarPiece_to_degreeRestrictedPiece subset_rfl subset_rfl))
            (le1 h1 hl hL hI hvrc3 hvr3 (to_VcV0 hc)) _ _
      _ = dgo Λ μ₃.B vrc3 vr3 b (dgo Λ μ₃.B vc3 vrc3 b η) := by rw [hη']
      _ = dgo Λ μ₃.B vc3 vr3 b η :=
          (dgo_dgo hM hI (le1 h1 hl hL hI hvc3 hvrc3 (to_Vc (Set.subset_univ _) subset_rfl))
            (le1 h1 hl hL hI hvrc3 hvr3 (to_VcV0 hc)) _ _).symm
      _ = dgo Λ μ₃.B (v2.pre o₃.r) vr3 b (dgo Λ μ₃.B vc3 (v2.pre o₃.r) b η) :=
          dgo_dgo hM hI (le1 h1 hl hL hI hvc3 hv2' (to_VcV0 hc))
            (le1 h1 hl hL hI hv2' hvr3 (to_V0 (Set.subset_univ _) subset_rfl)) _ _
      _ = dgo Λ μ₃.B (v2.pre o₃.r) vr3 b (o₃.pul v2 (v2.pre o₃.r) b (dgo Λ μ₂.B r2 v2 b ε)) := by rw [hη]
      _ = o₃.pul v2 vr3 b (dgo Λ μ₂.B r2 v2 b ε) :=
          (pullback_eq_pieceMap_pullback hM hI o₃ (truncationPiece_le_of_over h1 hl hL o₃ hv2 hv2' (to_V0 subset_rfl subset_rfl))
            (le1 h1 hl hL hI hv2' hvr3 (to_V0 (Set.subset_univ _) subset_rfl)) _ _).symm
      _ = o₃.pul r2 vr3 b ε :=
          (pullback_dgo hM hI o₃ (le1 h1 hl hL hI hr2 hv2 t_r2v2)
            (truncationPiece_le_of_over h1 hl hL o₃ hv2 hvr3 (to_V0 (Set.subset_univ _) subset_rfl)) _ _).symm
      _ = dgo Λ μ₃.B r3 vr3 b (o₃.pul r2 r3 b ε) :=
          pullback_eq_pieceMap_pullback hM hI o₃ (truncationPiece_le_of_over h1 hl hL o₃ hr2 hr3 (to_P0 hFe subset_rfl)) (le1 h1 hl hL hI hr3 hvr3 hcellTo) _ _
  have Tc3 := pce_trp_of_reps h1 hl hL hac3 hwc3 hrc3 (trp_Pc_of_subset (Set.empty_subset _) (Set.subset_univ _))
  have T3 := pce_trp_of_reps h1 hl hL ha3 hal3 hr3 (trp_P0_of_subset (Set.empty_subset _) (Set.subset_univ _))
  have T2 := pce_trp_of_reps h1 hl hL ha2 hal2 hr2 (trp_P0_of_subset (Set.empty_subset _) (Set.subset_univ _))
  have F5 : dgo Λ μ₃.B ac3 a3 (b + 1) (del μ₃.B rc3 ac3 b η') = del μ₃.B r3 a3 b (dgo Λ μ₃.B rc3 r3 b η') := by
    have := connecting_pullback_comm hM del hdel (hPB μ₃) (idOver hI μ₃) Tc3 T3
      (truncationPiece_le_of_over h1 hl hL (idOver hI μ₃) hac3 ha3 (to_cutPieceBasePiece hc)) (truncationPiece_le_of_over h1 hl hL (idOver hI μ₃) hwc3 hal3 (to_cutPieceBasePiece hc))
      (truncationPiece_le_of_over h1 hl hL (idOver hI μ₃) hrc3 hr3 (to_cutPieceBasePiece hc)) b η'
    rw [← pieceMap_eq_idOver_pullback hI, ← pieceMap_eq_idOver_pullback hI] at this
    exact this.symm
  have F7 : o₃.pul a2 a3 (b + 1) (del μ₂.B r2 a2 b ε) = del μ₃.B r3 a3 b (o₃.pul r2 r3 b ε) :=
    (connecting_pullback_comm hM del hdel (hPB μ₂) o₃ T2 T3 (truncationPiece_le_of_over h1 hl hL o₃ ha2 ha3 (to_P0 subset_rfl hFe))
      (truncationPiece_le_of_over h1 hl hL o₃ hal2 hal3 (to_P0 subset_rfl subset_rfl)) (truncationPiece_le_of_over h1 hl hL o₃ hr2 hr3 (to_P0 hFe subset_rfl)) b ε).symm
  have F8 : o₃.pul a2 a3 (b + 1) (dgo Λ μ₂.B ac2 a2 (b + 1) v) =
      dgo Λ μ₃.B ac3 a3 (b + 1) (o₃.pul ac2 ac3 (b + 1) v) := by
    rw [← pullback_dgo hM hI o₃ (le1 h1 hl hL hI hac2 ha2 (to_cutPieceBasePiece hc'))
      (truncationPiece_le_of_over h1 hl hL o₃ ha2 ha3 (to_P0 subset_rfl hFe))]
    exact pullback_eq_pieceMap_pullback hM hI o₃ (truncationPiece_le_of_over h1 hl hL o₃ hac2 hac3 (collarPiece_to_collarPiece_of_le hcc subset_rfl hFe))
      (le1 h1 hl hL hI hac3 ha3 (to_cutPieceBasePiece hc)) _ _
  refine ⟨μ₃, o₃, c, a3, ac3, hc, hcc, ha3, hac3, o₃.pul ac2 ac3 (b + 1) v + del μ₃.B rc3 ac3 b η', ?_⟩
  rw [map_add, map_add, F8, F7, F5, F6]

end CornerInductionStep
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CornerNilpotentKernel
open IntegralModel₂ MiddleDegreeVanishing CornerPieceDefinitions PullbackConnectingCompatibility CornerRestrictionConditions CornerPieceInclusions CornerLiftAnnihilation CornerBijectionStep
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {n q B r : ℕ} {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}

theorem isCuttable_union (F : Finset S.J) (X : S.J → Set S.X.Pt) (h : ∀ j, IsCuttable S.Δ (X j)) :
    IsCuttable S.Δ {y | ∃ j ∈ F, y ∈ X j} := by
  induction F using Finset.induction_on with
  | empty => simpa using (IsCuttable.emp : IsCuttable S.Δ ∅)
  | insert a F _ ih =>
    have e : {y | ∃ j ∈ insert a F, y ∈ X j} = X a ∪ {y | ∃ j ∈ F, y ∈ X j} := by
      ext y
      simp
    rw [e]
    exact IsCuttable.sup (h a) ih

theorem isCuttable_Fp : IsCuttable S.Δ (OtherDegreeAboveLocus S d i) := by
  have e : OtherDegreeAboveLocus S d i = {y | ∃ j ∈ Finset.univ.erase i, y ∈ {y : S.X.Pt | (((d j : ℚ)) : ℝ) < S.Δ.deg j y}} := by
    ext y
    simp [mem_Fp]
  rw [e]
  exact isCuttable_union _ _ fun j => IsCuttable.up j _

theorem isCuttable_Np : IsCuttable S.Δ (OtherDegreeNeLocus S d i) := by
  have e : OtherDegreeNeLocus S d i = {y | ∃ j ∈ Finset.univ.erase i, y ∈ {y : S.X.Pt | S.Δ.deg j y < ((d j : ℚ) : ℝ)} ∪
      {y : S.X.Pt | (((d j : ℚ)) : ℝ) < S.Δ.deg j y}} := by
    ext y
    simp only [mem_otherDegreeNeLocus, ne_eq, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_setOf_eq, Set.mem_union,
      Rat.cast_natCast]
    exact exists_congr fun j => and_congr_right fun _ => ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
  rw [e]
  exact isCuttable_union _ _ fun j => IsCuttable.sup (IsCuttable.dn j _) (IsCuttable.up j _)

theorem isCuttable_Fe (e : ℚ) : IsCuttable S.Δ (DegreeAboveLocus S d i e) := by
  have h : DegreeAboveLocus S d i e = {y | ((((d i : ℚ) + e : ℚ)) : ℝ) < S.Δ.deg i y} := by
    ext y
    simp [mem_degreeAboveLocus]
  rw [h]
  exact IsCuttable.up i _

theorem upper_zero_eq_union_degreeAboveLocus : S.upp d 0 = OtherDegreeAboveLocus S d i ∪ DegreeAboveLocus S d i 0 := by
  ext y
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst h
      exact Or.inr hj
    · exact Or.inl ⟨j, h, by simpa using hj⟩
  · rintro (⟨j, _, h⟩ | h)
    · exact ⟨j, by simpa using h⟩
    · exact ⟨i, h⟩

theorem low_eq (hlo : ∀ (y : S.X.Pt) (c : ℝ), 0 < c → (∀ j, j ≠ i → (d j : ℝ) - c < S.Δ.deg j y) →
    (d i : ℝ) - c < S.Δ.deg i y) {c : ℚ} (hc : 0 < c) : S.low d c = lw S d i c := by
  ext y
  rw [mem_otherDegreesAbove_iff]
  constructor
  · exact fun h j _ => h j
  · intro h j
    by_cases hj : j = i
    · subst hj
      exact hlo y c (by exact_mod_cast hc) h
    · exact h j hj

theorem klE (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (h3 : CollarNilpotence Λ l) (h4 : LimitCellToThickCell Λ l) (hl : IsUnit (l : O))
    (hL : LiftP O K) (hsm : SmoothOfRelativeDimension n S.X.fG) (hq : ¬ l ∣ q) (hfam : Fam Λ S.U)
    (hlo : ∀ (y : S.X.Pt) (c : ℝ), 0 < c → (∀ j, j ≠ i → (d j : ℝ) - c < S.Δ.deg j y) → (d i : ℝ) - c < S.Δ.deg i y)
    (f : MvPolynomial S.Gn ℤ) (b : ℤ) (hcel : KlA Λ S.U S.u f (S.cell₃ d) b) {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1)
    {μ : ModelModification Λ S.X} (hg : Gd d i μ) (hrl : IsRepresentableSet μ (lw S d i c)) :
    KlA Λ S.U S.u f (CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i (3 / 4))) b := by
  have e1 := low_eq hlo hc0
  have e2 : S.upp d 0 = OtherDegreeAboveLocus S d i ∪ DegreeAboveLocus S d i 0 := upper_zero_eq_union_degreeAboveLocus
  have RU := isRepresentableSet_univ (S := S) h1 hl hL μ
  have RE := empty_case (S := S) h1 hl hL μ
  have Rupp : IsRepresentableSet μ (S.upp d 0) := by rw [e2]; exact isRepresentableSet_union h1 hl hL hg.2.1 hg.2.2.2.1
  have Rlow : IsRepresentableSet μ (S.low d c) := by rw [e1]; exact hrl
  have Uupp : Up (S := S) (S.upp d 0) := by rw [e2]; exact up_union up_Fp (upwardClosed_degreeAboveLocus 0)
  have Ulow : Up (S := S) (S.low d c) := by rw [e1]; exact upwardClosed_collar c
  have H2 := fun (g : MvPolynomial S.Gn ℤ) => h2 O K hl hL S.X S.Gn S.U hfam S.u f g b
  have K0 : KlA Λ S.U S.u f (S.col d c) b := (h4 O K hl hL ν n q B r S hsm hq d f b).1 c hc0 hc1 hcel
  let cut1 : AbstractPiece S.X.Pt := ⟨∅, ∅, S.low d c, ∅ ∪ S.upp d 0, subset_rfl⟩
  have t1 : (S.col d c).HasPieceMap cut1 := to_of (Set.empty_subset _) fun y _ h2 =>
    ⟨h2, fun m => m, fun m => m.elim (fun h => h.elim) fun h => (h2 h).elim⟩
  have st0 : (S.col d c).IsStablePiece S.U := piece_stable_of_upwardClosed Uupp Ulow up_empty fun _ _ _ _ h => h
  have st1 : cut1.IsStablePiece S.U := piece_stable_of_upwardClosed up_empty Ulow (up_union up_empty Uupp) fun _ _ _ h _ => h
  obtain ⟨s0, hs0⟩ := ex_reps h1 hl hL (a := S.col d c) Rupp Rupp Rlow RE
  obtain ⟨s1, hs1⟩ := ex_reps h1 hl hL (a := cut1) RE RE Rlow (isRepresentableSet_union h1 hl hL RE Rupp)
  have K1 : KlA Λ S.U S.u f cut1 b :=
    (((H2 1).2.1 _ _ t1 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))).2 st0 st1 ⟨μ, s0, s1, hs0, hs1⟩).1 K0
  let cut2 : AbstractPiece S.X.Pt := ⟨∅, ∅, lw S d i c ∩ Set.univ, (lw S d i c ∩ DegreeAboveLocus S d i 0) ∪ OtherDegreeAboveLocus S d i, subset_rfl⟩
  have t2 : cut1.HasPieceMap cut2 := by
    refine to_of subset_rfl fun y _ _ => ⟨fun h => h, fun m => ?_, fun m => ?_⟩
    · show y ∈ S.low d c
      rw [e1]
      exact m.1
    · show y ∈ ∅ ∪ S.upp d 0
      rw [e2]
      rcases m with m | m
      · exact Or.inr (Or.inr m.2)
      · exact Or.inr (Or.inl m)
  have L2 : cut2.L = cut1.L := by
    show (∅ : Set S.X.Pt)ᶜ ∩ ((lw S d i c ∩ Set.univ) \ ((lw S d i c ∩ DegreeAboveLocus S d i 0) ∪ OtherDegreeAboveLocus S d i)) =
      (∅ : Set S.X.Pt)ᶜ ∩ (S.low d c \ (∅ ∪ S.upp d 0))
    rw [e1, e2]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, not_false_eq_true, true_and,
      Set.mem_sdiff, Set.mem_univ, and_true, Set.mem_union, false_or, not_or]
    tauto
  have st2 : cut2.IsStablePiece S.U := piece_stable_of_upwardClosed up_empty (up_inter (upwardClosed_collar c) up_univ)
    (up_union (up_inter (upwardClosed_collar c) (upwardClosed_degreeAboveLocus 0)) up_Fp) fun _ _ _ h _ => h
  obtain ⟨s2, hs2⟩ := ex_reps h1 hl hL (a := cut2) RE RE (isRepresentableSet_inter h1 hl hL hrl RU)
    (isRepresentableSet_union h1 hl hL (isRepresentableSet_inter h1 hl hL hrl hg.2.2.2.1) hg.2.1)
  have K2 : KlA Λ S.U S.u f cut2 b :=
    (((H2 1).2.1 _ _ t2 (Or.inl ⟨rfl, rfl, L2⟩)).2 st1 st2 ⟨μ, s1, s2, hs1, hs2⟩).1 K1
  have t3 : (CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i 0)).HasPieceMap cut2 := to_of (Set.empty_subset _) fun y _ h2 =>
    ⟨h2, fun m => m, fun m => m.elim (fun h => h) fun h => (h2 h).elim⟩
  have st3 : (CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i 0)).IsStablePiece S.U := Pc_stable c up_univ (upwardClosed_degreeAboveLocus 0)
  obtain ⟨s3, hs3⟩ := ex_reps h1 hl hL (a := CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i 0)) hg.2.1 hg.2.1
    (isRepresentableSet_inter h1 hl hL hrl RU) (isRepresentableSet_inter h1 hl hL hrl hg.2.2.2.1)
  have K3 : KlA Λ S.U S.u f (CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i 0)) b :=
    (((H2 1).2.1 _ _ t3 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))).2 st3 st2 ⟨μ, s3, s2, hs3, hs2⟩).2 K2
  have hFe : DegreeAboveLocus S d i (3 / 4) ⊆ DegreeAboveLocus S d i 0 := Fe_subset_of_le (by norm_num)
  have K4 : KlA Λ S.U S.u 1 (CollarCutPiece S d i c (DegreeAboveLocus S d i 0) (DegreeAboveLocus S d i (3 / 4))) b := by
    refine h3 O K hl hL ν n q B r S hsm hq (CollarCutPiece S d i c (DegreeAboveLocus S d i 0) (DegreeAboveLocus S d i (3 / 4))) i (d i) (3 / 4) (by norm_num)
      ⟨isCuttable_Fp, isCuttable_Fp, IsCuttable.inf (isCuttable_lw c) (isCuttable_Fe 0), IsCuttable.inf (isCuttable_lw c) (isCuttable_Fe _)⟩
      (Pc_stable c (upwardClosed_degreeAboveLocus 0) (upwardClosed_degreeAboveLocus _)) ?_ ?_ b
    · intro y m
      have := (mem_degreeAboveLocus (S := S) (d := d) (i := i) 0 y).1 m.2
      simp only [Rat.cast_zero, add_zero] at this
      exact this
    · exact fun y m => ⟨m.1.1, m.2⟩
  obtain ⟨s4, hs4⟩ := ex_reps h1 hl hL (a := CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i (3 / 4))) hg.2.1 hg.2.1
    (isRepresentableSet_inter h1 hl hL hrl RU) (isRepresentableSet_inter h1 hl hL hrl hg.2.2.2.2.2.1)
  obtain ⟨s5, hs5⟩ := ex_reps h1 hl hL (a := CollarCutPiece S d i c (DegreeAboveLocus S d i 0) (DegreeAboveLocus S d i (3 / 4))) hg.2.1 hg.2.1
    (isRepresentableSet_inter h1 hl hL hrl hg.2.2.2.1) (isRepresentableSet_inter h1 hl hL hrl hg.2.2.2.2.2.1)
  have := ((H2 1).1 (CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i 0)) (CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i (3 / 4)))
    (CollarCutPiece S d i c (DegreeAboveLocus S d i 0) (DegreeAboveLocus S d i (3 / 4))) (trp_Pc_of_subset hFe (Set.subset_univ _)) st3 (Pc_stable c up_univ (upwardClosed_degreeAboveLocus _))
    (Pc_stable c (upwardClosed_degreeAboveLocus 0) (upwardClosed_degreeAboveLocus _)) ⟨μ, s3, s4, s5, hs3, hs4, hs5⟩).1 K3 K4
  rwa [mul_one] at this

theorem corner_map_ker_killed_by_pow (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (h3 : CollarNilpotence Λ l) (hl : IsUnit (l : O))
    (hL : LiftP O K) (hsm : SmoothOfRelativeDimension n S.X.fG) (hq : ¬ l ∣ q) (hfam : Fam Λ S.U)
    {μ : ModelModification Λ S.X} (hg : Gd d i μ) {s₁ s₂ : TruncationPiece μ.B.M} (h₁ : μ.Reps s₁ (P0 S d i Set.univ (DegreeAboveLocus S d i 0)))
    (h₂ : μ.Reps s₂ (P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4)))) (b : ℤ) {ρ} (hρ : IsAct S.U μ s₁ (b + 1) ρ)
    (z : HS Λ μ.B s₁ (b + 1)) (hz : dgo Λ μ.B s₁ s₂ (b + 1) z = 0) : ∃ m : ℕ, ρ (S.u ^ m) z = 0 := by
  have hFe : DegreeAboveLocus S d i (3 / 4) ⊆ DegreeAboveLocus S d i 0 := Fe_subset_of_le (by norm_num)
  have K4 : KlA Λ S.U S.u 1 (P0 S d i (DegreeAboveLocus S d i 0) (DegreeAboveLocus S d i (3 / 4))) (b + 1 - 1) := by
    refine h3 O K hl hL ν n q B r S hsm hq (P0 S d i (DegreeAboveLocus S d i 0) (DegreeAboveLocus S d i (3 / 4))) i (d i) (3 / 4) (by norm_num)
      ⟨isCuttable_Fp, isCuttable_Np, isCuttable_Fe 0, isCuttable_Fe _⟩ (stable_P0 (upwardClosed_degreeAboveLocus 0) (upwardClosed_degreeAboveLocus _)) ?_ ?_ _
    · intro y m
      have := (mem_degreeAboveLocus (S := S) (d := d) (i := i) 0 y).1 m
      simp only [Rat.cast_zero, add_zero] at this
      exact this
    · exact fun y m => m.2
  obtain ⟨s5, hs5⟩ := ex_reps h1 hl hL (a := P0 S d i (DegreeAboveLocus S d i 0) (DegreeAboveLocus S d i (3 / 4))) hg.2.1 hg.2.2.1
    hg.2.2.2.1 hg.2.2.2.2.2.1
  obtain ⟨m, hm⟩ := ((h2 O K hl hL S.X S.Gn S.U hfam S.u 1 1 (b + 1)).1 (P0 S d i Set.univ (DegreeAboveLocus S d i 0))
    (P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4))) (P0 S d i (DegreeAboveLocus S d i 0) (DegreeAboveLocus S d i (3 / 4))) (trp_P0_of_subset hFe (Set.subset_univ _))
    (stable_P0 up_univ (upwardClosed_degreeAboveLocus 0)) (stable_P0 up_univ (upwardClosed_degreeAboveLocus _)) (stable_P0 (upwardClosed_degreeAboveLocus 0) (upwardClosed_degreeAboveLocus _))
    ⟨μ, s₁, s₂, s5, h₁, h₂, hs5⟩).2 K4 μ s₁ s₂ ρ h₁ h₂ hρ z hz
  exact ⟨m, by rwa [mul_one] at hm⟩

end CornerNilpotentKernel
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CornerDiagramChase
open IntegralModel₂ MiddleDegreeVanishing CornerPieceDefinitions PullbackConnectingCompatibility CornerRestrictionConditions CornerPieceInclusions CornerLiftAnnihilation CornerBijectionStep CornerInductionStep CornerNilpotentKernel
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {n q B r : ℕ} {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}

theorem corner_eq_piece_degreeAboveLocus : S.starShriekPiece d i = P0 S d i Set.univ (DegreeAboveLocus S d i 0) := by
  have e : DegreeAboveLocus S d i 0 = {y | (d i : ℝ) < S.Δ.deg i y} := by
    ext y
    simp [mem_degreeAboveLocus]
  rw [e]
  rfl

theorem chase (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (hK : ModificationLimitVanishing Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
    (hM : M2 Λ S.X S.Δ) (hI : IdentityModificationExists Λ S.X) (hfam : Fam Λ S.U) (hPB : ∀ μ : ModelModification Λ S.X, μ.B.HasProperBaseChange Λ)
    (del : ∀ (A : IntegralModel₂ O K) (s₃ s₁ : TruncationPiece A.M) (b : ℤ), HS Λ A s₃ b →ₗ[Λ] HS Λ A s₁ (b + 1))
    (hex : ∀ (A : IntegralModel₂ O K) s₁ s₂ s₃, TruncationPiece.IsPieceTriple s₁ s₂ s₃ → ∀ b, Function.Exact (dgo Λ A s₁ s₂ b) (dgo Λ A s₂ s₃ b) ∧
      Function.Exact (dgo Λ A s₂ s₃ b) (del A s₃ s₁ b) ∧ Function.Exact (del A s₃ s₁ b) (dgo Λ A s₁ s₂ (b + 1)))
    (hdel : ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), A'.HasProperBaseChange Λ → ∀ s₁' s₂' s₃' s₁ s₂ s₃, TruncationPiece.IsPieceTriple s₁' s₂' s₃' → TruncationPiece.IsPieceTriple s₁ s₂ s₃ →
      γ.Adm s₁' s₁ → γ.Adm s₂' s₂ → γ.Adm s₃' s₃ → ∀ b,
      del A s₃ s₁ b ∘ₗ γ.op Λ s₃' s₃ b = γ.op Λ s₁' s₁ (b + 1) ∘ₗ del A' s₃' s₁' b)
    {μ₀ : ModelModification Λ S.X} (hg : Gd d i μ₀) {s0 s3 : TruncationPiece μ₀.B.M} (hs0 : μ₀.Reps s0 (P0 S d i Set.univ (DegreeAboveLocus S d i 0)))
    (hs3 : μ₀.Reps s3 (P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4)))) (b : ℤ) (x : HS Λ μ₀.B s0 (b + 1)) :
    ∃ (μ₃ : ModelModification Λ S.X) (o : μ₃.Over μ₀) (c : ℚ) (ac3 : TruncationPiece μ₃.B.M), 0 < c ∧ c ≤ 1 / 2 ∧ Gd d i μ₃ ∧
      IsRepresentableSet μ₃ (lw S d i c) ∧ μ₃.Reps ac3 (CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i (3 / 4))) ∧
      o.pul s3 (s3.pre o.r) (b + 1) (dgo Λ μ₀.B s0 s3 (b + 1) x) ∈
        Set.range (dgo Λ μ₃.B ac3 (s3.pre o.r) (b + 1)) := by
  obtain ⟨μ₂, o₂₀, c', a2, ac2, r2, hc', hc'2, hg2, -, ha2, hac2, hr2, v, ε, he⟩ :=
    stepA h1 h2 hK hl hL hM hI hfam del hex hg hs0 b x
  obtain ⟨μ₃, o₃, c, a3, ac3, hc, hcc, ha3, hac3, hmem⟩ :=
    stepB h1 h2 hK hl hL hM hI hfam hPB del hdel hg2 hc' ha2 hac2 hr2 b v ε
  obtain ⟨o, hr, -⟩ := (hM μ₂ μ₀ o₂₀).2.2.2.2.1 μ₃ o₃
  have hs3' := (h1 O K hl hL S.X).2.2.2.2.2.1 μ₃ μ₀ o s3 _ hs3
  obtain rfl := (h1 O K hl hL S.X).2.2.2.2.1 μ₃ a3 (s3.pre o.r) _ ha3 hs3'
  have hg3 := isGoodModification_of_over hM o hg
  have hrl : IsRepresentableSet μ₃ (lw S d i c) := ⟨_, rep_congr hac3.2.2.1 (Set.inter_univ _)⟩
  refine ⟨μ₃, o, c, ac3, hc, hcc.trans hc'2, hg3, hrl, hac3, ?_⟩
  have t03 : (P0 S d i Set.univ (DegreeAboveLocus S d i 0)).HasPieceMap (P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4))) :=
    to_P0 subset_rfl (Fe_subset_of_le (by norm_num))
  have t02 : (P0 S d i Set.univ (DegreeAboveLocus S d i 0)).HasPieceMap (P0 S d i Set.univ (DegreeAboveLocus S d i (1 / 2))) :=
    to_P0 subset_rfl (Fe_subset_of_le (by norm_num))
  have t23 : (P0 S d i Set.univ (DegreeAboveLocus S d i (1 / 2))).HasPieceMap (P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4))) :=
    to_P0 subset_rfl (Fe_subset_of_le (by norm_num))
  have t33 : (P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4))).HasPieceMap (P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4))) :=
    to_P0 subset_rfl subset_rfl
  rw [← pullback_dgo hM hI o (le1 h1 hl hL hI hs0 hs3 t03) (truncationPiece_le_of_over h1 hl hL o hs3 hs3' t33),
    over_pullback_comp_apply hM o₂₀ o₃ o hr (truncationPiece_le_of_over h1 hl hL o₂₀ hs0 ha2 t02) (truncationPiece_le_of_over h1 hl hL o₃ ha2 hs3' t23), he]
  exact hmem

end CornerDiagramChase
end NearbyCycles
end
end
