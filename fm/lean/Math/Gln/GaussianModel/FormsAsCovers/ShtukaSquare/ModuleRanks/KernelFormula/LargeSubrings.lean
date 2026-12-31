import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Defs

namespace FormsAsCovers.Blur.ModuleRanks.Graded
open Filter
variable {𝔻 R : Type} [AddCommGroup 𝔻] [Ring R] {𝓐 : Graded 𝔻 R}

def large (𝓐 : Graded 𝔻 R) : Filter (Graded 𝔻 R) := countableGenerate ((fun p => {𝓡 | p ∈ 𝓡.all}) '' 𝓐.all)

instance : CountableInterFilter 𝓐.large := inferInstanceAs (CountableInterFilter (countableGenerate _))

theorem eventually_mem {a s} (m : s ∈ 𝓐.sec a) : ∀ᶠ 𝓡 in 𝓐.large, s ∈ 𝓡.sec a := CountableGenerateSets.basic ⟨(a, s), m, rfl⟩

theorem eventually_subset {F} (sub : F ⊆ 𝓐.all) (count : F.Countable) : ∀ᶠ 𝓡 in 𝓐.large, F ⊆ 𝓡.all :=
  (eventually_countable_ball count).2 fun _ m => eventually_mem (sub m)

theorem eventually_large {P : Graded 𝔻 R → Prop} : (∀ᶠ 𝓡 in 𝓐.large, P 𝓡) ↔ ∃ F ⊆ 𝓐.all, F.Countable ∧ ∀ 𝓡, F ⊆ 𝓡.all → P 𝓡 := by
  refine ⟨fun h => ?_, fun ⟨_, sub, count, h⟩ => (eventually_subset sub count).mono h⟩
  obtain ⟨S, sub, count, h⟩ := mem_countableGenerate_iff.1 h
  have := count.to_subtype
  choose p m e using fun s : S => sub s.2
  exact ⟨_, Set.range_subset_iff.2 m, Set.countable_range p, fun 𝓡 l => h fun s k => (e ⟨s, k⟩).subset (l ⟨_, rfl⟩)⟩

end FormsAsCovers.Blur.ModuleRanks.Graded
