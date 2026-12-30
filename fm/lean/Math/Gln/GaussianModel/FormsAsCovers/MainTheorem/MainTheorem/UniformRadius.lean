import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FactorBands

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests NumberField Filter Topology Exact
open Real (exp exp_pos)
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Pair IsGauss IsFinite band)
open FormsAsCovers.Infinity.True (IsFamily AreBandCutoffProfiles)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Near (IsStrip IsBell AreClasses)
open GaussianFoundations.Ideles (Place)

variable {n N o k d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero N] {P Q : Type} [Divisors P] [Divisors Q] {pr : P → Pair n}
  {S : Finset (Place (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}

theorem eventually_band_classes_uniform_radius {bad α} (form : Grand.Cusp.IsForm bad α φ) (fam : IsFamily pr) (rank : 3 ≤ frank n) (all : IsFamily (Exact.moved k pr)) (tame : Cusp.IsTame N φ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {A : TubeFamily N (Exact.moved k pr) ε} {J : Type} {V F o κ a b η ψ ρ} (X : Suite (J := J) A V F o κ) {S} (R : NestedBandPair (n := Graph.base n) (fun p => (pr p).det) S),
      A.IsBand o ψ V → F a = Cusp.weight N φ (ρ ·) → F b = Cusp.weight N (Complex.I • φ) (ρ ·) → AreBandCutoffProfiles η R.ψ ρ → η ≤ 1 / 30 → (∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal) →
      (∀ s, R.V s ≤ V ∘ Exact.place k (-s) ⊔ 0) → ∃ K : FactorBandData N pr S φ κ, K.toNestedBandPair = R ∧ K.ρ = ρ ∧ (∀ s, K.B s = V ∘ Exact.place k (-s)) ∧ ∀ z s, ∃ x y : ℝ,
        max |x| |y| ≤ exp ((frank n - 1) / 2 * -s) ∧ K.ζ z s = x • (X.ζ a).pull (Exact.place k (-s)) + y • (X.ζ b).pull (Exact.place k (-s)) := by
  obtain ⟨c, c', norm, h⟩ := Near.eventually_far form fam (by omega) all tame
  filter_upwards [h] with ε h A J V F o κ a b η ψ ρ X S R band ea eb prof small good le
  let x (z : ℂ) (s) := if z = 1 then (c s).re else -(c' s).im
  let y (z : ℂ) (s) := if z = 1 then (c s).im else (c' s).re
  refine ⟨⟨R, fun s => V ∘ Exact.place k (-s), ρ, fun z s => x z s • (X.ζ a).pull (Exact.place k (-s)) + y z s • (X.ζ b).pull (Exact.place k (-s)),
    ⟨⟨rank, tame, fam, ⟨(prof.cutoff.of_le (m := 1) (by simp)).locallyLipschitz, fun {t} ne => by rw [sub_zero]; linarith [prof.wide t ne]⟩,
      fun s => (pulls_place _).div (neg_mem_iff.1 (Space.mem_div (Y := whole _) band.concave)), nofun, nofun⟩, good, le, fun ne => prof.one _ (prof.narrow _ ne)⟩,
    fun s _ _ e => Near.band_eq_of_det_eq band e _, fun s => ?_, fun z s Q _ σ d _ pulls le => ?_⟩, rfl, rfl, fun _ => rfl, fun z s => ⟨_, _, ?_, rfl⟩⟩
  · convert h X band ea eb s using 2 with z
    by_cases e : z = 1 <;> simp only [x, y, e, ↓reduceIte]
    exact class_turn ..
  · have each (a) := hasSomeNorm (X.exact a) le X.convex (X.dominates _ (.inl rfl)).convex (σ := Prod.map (Exact.place k (-s)) id ∘ σ)
      ((pulls_place _).map.comp pulls)
    simpa only [Class.pull_add, Class.pull_smul, Class.pull_pull] using! ((each a).smul (x z s)).add ((each b).smul (y z s))
  by_cases e : z = 1
  · simp [x, y, e, ← (norm s).1, -mul_neg, Complex.abs_re_le_norm, Complex.abs_im_le_norm]
  · simp [x, y, e, ← (norm s).1, ← (norm s).2, -mul_neg, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

end FormsAsCovers.Summit.Fibres
