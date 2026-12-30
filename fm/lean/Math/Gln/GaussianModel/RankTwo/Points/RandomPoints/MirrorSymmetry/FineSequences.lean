import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.SequencesInLargeSets

namespace RankTwoForms.Points
open GaussianFoundations Maass Filter Topology MeasureTheory

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}

theorem Far.IsFine.of_mostFar {F : Far W} (h : F.IsFine) {P : Far W → Prop} (k : ∀ᶠ F in mostFar W, P F) : P F :=
  (le_countableGenerate_iff_of_countableInterFilter (f := 𝓟 {F})).2 (Set.image_subset_iff.2 fun _ m => Set.singleton_subset_iff.2 (h m)) k rfl

variable (W)

theorem exists_fine : ∃ (I : Type) (𝒰 : Ultrafilter I) (t : I → ℝ), Tendsto t 𝒰 atTop ∧
    ∀ c, ∀ᶠ ω in typical 𝒰 fun i => primeLaw W (t i + c), Tendsto ω 𝒰 (most W.primes) := by
  have (s) (m : s ∈ most W.primes) (n : ℕ) : ∃ a ≥ 0, ∀ t ≥ a, primeLaw W t sᶜ ≤ (n : ENNReal)⁻¹ := 
    (atTop_basis' 0).eventually_iff.1 ((tendsto_primeLaw m).eventually_le_const (u := (n : ENNReal)⁻¹) (by simp))
  choose! a pos small using this
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le ((most W.primes).smallSets ⊓ 𝓟 (most W.primes).sets |> (· ×ˢ (atTop : Filter ℕ)))
    (h := (frequently_iff_neBot.1 (frequently_smallSets_mem _)).prod inferInstance)
  obtain ⟨x, y⟩ := tendsto_inf.1 (tendsto_fst.mono_left l)
  have n := tendsto_snd.mono_left l
  have r := (tendsto_natCast_atTop_atTop (R := ℝ)).comp n
  rw [tendsto_principal] at y
  refine ⟨_, 𝒰, fun i => a i.1 i.2 + i.2, tendsto_atTop_mono' _ (y.mono fun i m => le_add_of_nonneg_left (pos _ m _)) r, fun c => ?_⟩
  refine (typical_of_tendsto (p := fun (i : Set _ × ℕ) z => z ∈ i.1) (tendsto_nhds_bot_mono (ENNReal.tendsto_inv_nat_nhds_zero.comp n) ?_)).mono fun ω h s m =>
    h.mp ((x.eventually (eventually_smallSets_subset.2 m)).mono fun _ k => @k _)
  filter_upwards [y, r.eventually_ge_atTop (-c)] with i m k using small _ m _ _ (by dsimp at k; linarith)

theorem frequently_fine_principal [HasCopies L] : ∃ᶠ F in typicalFar W, F.IsFine ∧ F.Principal := fun n => by
  obtain ⟨I, 𝒰, t, l, h⟩ := exists_fine W
  have := Unbounded.of_tendsto l
  replace l := tendsto_atTop_add_const_right _ 0 l
  obtain ⟨ω, p, ⟨n, h⟩, _, a, b, -⟩ := ((frequently_typical_principal W l).and_eventually (((typical_of_typicalFar n l).and (h 0)).and (typical_exists_far W l))).exists
  exact n a b ⟨h, ⟨p⟩⟩

theorem frequently_isFine [HasCopies L] : ∃ᶠ F in typicalFar W, F.IsFine := (frequently_fine_principal W).mono fun _ => And.left

end RankTwoForms.Points
