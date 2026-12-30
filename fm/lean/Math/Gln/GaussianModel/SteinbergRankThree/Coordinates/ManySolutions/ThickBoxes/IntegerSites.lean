import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.JetDigits
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.MultipoleMoments
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.SmallIntegers
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Liouville.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.PartialFractions.Main

namespace SteinbergRankThree.Coordinates.Many.Thick
open Filter GaussianFoundations GaussianFoundations.Ideles Maass Half NumberField Real Module
open Fintype (card)

open MvPowerSeries in
theorem Grid.exists_frac {R S : Type} [CommRing R] (𝒢 : Grid R S) (s j u) : ∃ φ, φ = C u * (1 - 𝒢.slide s j * φ) := by
  obtain ⟨φ, e⟩ := ((isUnit_iff_constantCoeff (φ := 1 + C u * 𝒢.slide s j)).2 (by simp [slide])).dvd (a := C u)
  exact ⟨φ, by linear_combination -e⟩

variable [Datum] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝒱 : Ultrafilter ℕ} {K : Lin} [Tensor K] [Complete K] [AdicAction (τ.outer 𝒱) K]
  {F : Type} [Field F] [NumberField F]

theorem exists_plain (𝔇 : Deep W 𝒱 K) (f : F →+* Cl) (H : ℕ) {v : ℝ} (hv : 0 < v) : ∃ ε > 0, ∀ c > (0 : ℝ), ∀ T > 0, ∃ n : ℕ, ∀ᶠ h : ℕ in atTop,
    ∀ {B : ℕ}, h ≤ B ^ finrank ℚ F → c ≤ 1 → ∀ {𝕜 : Coef}, (∀ x, f x ∈ 𝕜) → ∀ {S : Type} {pos : S → Fin 3 → 𝓞 F} {vel : S → Fin 3 → Fin 3 → 𝓞 F}
      {Y : S → L.Sub Unit}, pos.Injective → (∀ s j, house (pos s j : F) ≤ B) → (∀ s k j, house (vel s k j : F) ≤ B) → (∀ s, Neutral (Y s)) →
      (∀ p : Place F, B ^ finrank ℚ F ≤ n * pnorm p → ∀ a, ∃ X, rk X = c ∧ ∀ s, Ideal.Quotient.mk p.asIdeal ∘ pos s = a → exc X (Y s) ≤ ε * c) →
      Finite S ∧ ∃ ρ ≠ 0, c / 2 ≤ passing 𝕜 (fun s => 𝔇.hat (udiag 𝒱 L (Y s))) fun s (i : τ.outer 𝒱) =>
        (Grid.plain ⟨pos, vel, ρ⟩ (B ^ finrank ℚ F * ⌈v * τ.N i.2⌉₊) (H * τ.N i.2) (T * τ.N i.2) s).map (f.comp (algebraMap (𝓞 F) F)) := by
  classical
  obtain ⟨C₁, p₁, small⟩ := exists_small F
  obtain ⟨C, pC, poles⟩ := exists_poles F
  let q := (C₁ * H / v) ^ 3
  have pq : 0 ≤ q := by positivity
  refine ⟨1 / (4 * (1 + q)), by positivity, fun c pc T pT => ?_⟩
  let Z := 3 * (v + 1 + H + T) * (7 + C)
  obtain ⟨n, hn⟩ := exists_primes F (384 * (1 + q) * finrank ℚ F * Z / (c ^ 2 * v))
  use n
  filter_upwards [eventually_forall_ge_atTop.2 (hn.and (eventually_gt_atTop 0))] with _ primes B l one 𝕜 mem S pos vel Y inj hpos hvel hY tilts
  obtain ⟨⟨Q, hQ, sum⟩, ph⟩ := primes _ l
  have pB : 0 < B := pos_of_ne_zero (ne_zero_pow finrank_pos.ne' ph.ne')
  have lB : (B : ℝ) ≤ (B ^ finrank ℚ F : ℕ) := mod_cast Nat.le_self_pow finrank_pos.ne' B
  obtain ⟨t, ct, mt⟩ := small B pB
  obtain ⟨P, ρ, cP, nρ, mρ, div⟩ := poles B pB
  rw [← Nat.cast_pow] at ct div
  generalize B ^ finrank ℚ F = h at *
  have emb : Function.Injective fun s j => (⟨pos s j, mt _ (hpos s j)⟩ : t) := .of_comp (f := (Subtype.val ∘ ·)) inj
  have := Fintype.ofInjective _ emb
  have cS : card S ≤ (C₁ * h) ^ 3 := by grw [← ct]; norm_cast; simpa using Fintype.card_le_of_injective _ emb
  have : Nonempty P := (Finset.card_pos.1 (cP ▸ ph)).to_subtype
  let 𝒢 : Grid _ S := ⟨pos, vel, ρ⟩
  choose u eu hu using fun s j (p : P) => div _ (hpos s j) p p.2
  choose φ eφ using fun s j p => 𝒢.exists_frac s j (u s j p)
  have frac : 𝒢.IsFrac Subtype.val φ := fun s j p => by
    have e : MvPowerSeries.C ((𝒢.pos s j - p) * u s j p) = (.C 𝒢.ρ : Series _) := congrArg _ (eu s j p)
    rw [map_mul, map_sub] at e; unfold Grid.coord
    linear_combination (MvPowerSeries.C (𝒢.pos s j) - MvPowerSeries.C p.1) * eφ s j p + (1 - 𝒢.slide s j * φ s j p) * e
  have fi : Function.Injective (f.comp (algebraMap (𝓞 F) F)) := f.injective.comp RingOfIntegers.coe_injective
  have le := fractions_le_plain 𝒢 _ (fun _ => mem _) ((map_ne_zero_iff _ fi).2 nρ) (fi.comp Subtype.val_injective) frac (fun s => 𝔇.hat (udiag 𝒱 L (Y s))) hv H pT
  rw [Fintype.card_coe, cP] at le
  have ceil (i) : ⌈v * τ.N i⌉₊ ≤ (v + 1) * τ.N i := by
    linarith [Nat.ceil_lt_add_one (a := v * τ.N i) (by positivity), Nat.one_le_cast (α := ℝ).2 (τ.N_pos i)]
  refine ⟨inferInstance, ρ, nρ, le_trans (le_trans ?_ (le_passing 𝔇 f mem (fun s i => fractions φ ⌈v * τ.N i⌉₊ (H * τ.N i) (T * τ.N i) s) hY ?_ (fun i => ?_)
    (q := q) (Z := Z * h) (c := c) (η := 1 / (4 * (1 + q)) * c) (θ := c / 8) (by positivity) (by positivity) ⟨by positivity, by linarith⟩ (fun i => ?_)
    (.of_forall fun i s r k => ?_) Q (fun p => c * h * v / (48 * pnorm p)) (fun p _ => ?_) (fun p m => ?_) ?_)) le⟩
  · have : q * (1 / (4 * (1 + q)) * c) ≤ c / 4 := by field_simp; linarith
    linarith
  · have : τ.Poly fun i => ⌈v * τ.N i⌉₊ := ((Scale.Poly.const ⌈v⌉₊).mul .N).mono (.of_forall fun i => Nat.ceil_le.2 (by push_cast; gcongr; exact Nat.le_ceil v))
    simpa using (((Scale.Poly.const P.card).mul this).pow 3).mul (((Scale.Poly.const T).mul .N).pow 3)
  · have := τ.N_pos i
    exact ⟨fun _ => (Classical.arbitrary _, ⟨0, by positivity⟩), fun _ => ⟨0, by positivity⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, cP]; push_cast
    grw [cS, ← Nat.le_ceil (v * τ.N i)]; apply le_of_eq; unfold q; field_simp
  · refine (house_fractions_le 𝒢 (one_le_exp (by positivity)) (fun s j p => ⟨_, hu s j p, eφ s j p⟩) hvel ..).trans ?_
    have : 2 * exp (C * h) * (1 + 3 * B) ≤ exp (7 * h + C * h) := by
      rw [exp_add, mul_right_comm]; gcongr; linarith [add_one_le_exp (7 * h), Nat.one_le_cast (α := ℝ).2 ph]
    grw [this, ← exp_nat_mul]; push_cast; grw [ceil]; apply le_of_eq; unfold Z; ring_nf
  · have := pnorm_pos p; positivity
  · have pp : (0 : ℝ) < pnorm p := mod_cast pnorm_pos p
    choose X rX eX using tilts p (hQ p m).2
    have : Finite (𝓞 F ⧸ p.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ p.ne_bot
    refine ⟨_, inferInstance, _, X, rX, fun s => eX _ s rfl, ?_⟩
    filter_upwards [(τ.tendsto_cast.const_mul_atTop (r := c * h * v / (48 * pnorm p)) (by positivity)).eventually_ge_atTop 2⁻¹] with i l
    refine (frac.splits (mρ p (hQ p m).1) ..).mono ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, cP, show Nat.card (𝓞 F ⧸ p.asIdeal) = pnorm p from rfl]; push_cast
    have : 3 * ⌈c * h * v / (48 * pnorm p) * τ.N i⌉₊ * pnorm p ≤ c / 8 * (h * ⌈v * τ.N i⌉₊) := by
      grw [Nat.ceil_le_two_mul l, ← Nat.le_ceil (v * τ.N i)]; apply le_of_eq; field
    rw [← mul_assoc]; grw [this]; apply le_of_eq; ring
  · rw [Finset.sum_congr rfl (g := fun p => c * h * v / 48 * (log (pnorm p) / pnorm p)) fun _ _ => by ring, ← Finset.mul_sum]
    grw [← sum]; apply le_of_eq; field

end SteinbergRankThree.Coordinates.Many.Thick
