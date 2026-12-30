import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.ShtukaField
import Gln.GaussianModel.AllRanks.Values.Rank.Main

namespace FormsAsCovers.Summit.Total
open GaussianFoundations Filter Grand FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem exists_setting (rank : 2 ≤ frank n) (m) {S : Finset (FarHeightComposite L n)} (uses : ∀ s ∈ S, s.UsesOnly m) :
    ∃ 𝓖 : Grand.Setting L n, S ⊆ 𝓖.sights ∧ 𝓖.SeesLegs ∧ ∀ s ∈ 𝓖.sights, s.UsesOnly m := by
  classical
  obtain ⟨H, small⟩ := Growth.exists_isSmall L n
  obtain ⟨𝓖, k, sub, -⟩ := Setting.exists_usesOnly rank m (S := insert (.second H) (insert (.first m H) S))
    (by simp only [Finset.forall_mem_insert]; exact ⟨.second H, .first H, uses⟩) Set.countable_empty
  simp only [Finset.insert_subset_iff] at sub
  exact ⟨𝓖, sub.2.2, ⟨H, m, small, sub.1, sub.2.1⟩, k⟩

variable (n) in
theorem exists_surface {Z : GaussianFoundations.Flow} (N : Integers.Cover (thetaCode L) Z) (lie : Z.Lie) :
    ∃ S : Surface L n, N.field ≤ S.F.field ∧ ∀ χ, S.factor.isUnits.Agrees (0, χ) 1 := by
  obtain ⟨_, M, -, le, ⟨𝓜⟩, ⟨𝓣, two⟩, -⟩ := Over.exists_data n N lie
  have small {h} (m : h ∈ (𝓜.sqFactor 𝓣).H) {I : Type} (l : Filter I) : h.matrixSizes.Agree l 1 1 := fun ε e => .of_forall fun _ => by
    simpa using (((𝓜.sqFactor 𝓣).isUnits.agrees_one h m).trans ((𝓜.sqFactor 𝓣).isUnits.agrees_one h m).symm ε e).exists
  have U : Volume.IsUnits (CoverField.of M).sqScaling (CoverField.of M).sqSizes Variety.late (1 : (ℕ →₀ ℝ) → _) :=
    ⟨fun m _ => ⟨0, fun ε e => by simpa using small m (hyperfilter ℕ).toFilter ε e⟩, fun m _ _ => by simpa using! small m (hyperfilter ℕ).toFilter,
      fun m _ _ _ => by simpa using! small m (hyperfilter ℕ).toFilter⟩
  have one (χ) : ((𝓜.sqFactor 𝓣).adjoin U fun _ m _ => small m _).isUnits.Agrees (0, χ) 1 := fun h m => by simpa using! 𝓣.isUnits_sq.agrees_one h m
  exact ⟨⟨_, 𝓜, 𝓣, two, 1, U, fun _ m _ => small m _, fun i => ⟨0, le_rfl, fun t _ h m => by
    simpa [Grand.Sizes.Agree, Grand.Sizes.Within] using! (one (.single i t) h m).symm⟩⟩, le, one⟩

theorem exists_core [Subsingleton (InfinitePlace (Fld n))] (rank : 2 ≤ frank n) {𝓖 : Grand.Setting L n} {m} (uses : ∀ s ∈ 𝓖.sights, s.UsesOnly m) (𝓗 S) (G : Ground L n) :
    ∃ T : Core 𝓖 𝓗 S, T.ground = G := ⟨⟨rank, ⟨m, uses⟩, G, Classical.ofNonempty⟩, rfl⟩

end FormsAsCovers.Summit.Total
