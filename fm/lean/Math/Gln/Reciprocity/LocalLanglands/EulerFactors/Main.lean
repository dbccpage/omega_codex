import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.EulerFactors.TrivialMultiplicity
import Gln.Reciprocity.LocalLanglands.EulerFactors.ArtinFactor

set_option backward.isDefEq.respectTransparency false

namespace LocalLanglandsTheory
open WeilDeligneTheory LocalLanglandsCorrespondence InertiaInvariants₂

theorem InertiaInvariants₂.counts (G : GaloisWeilCharacterProperties) (x : Pt) : Counts x (m1 x) := ⟨fun θ => ∃ n, IC x n θ, m1_one G, m1_sum G⟩

theorem s_fac : St_fac := fun sg _ ch K x φ b h0 hb h s =>
  fac sg (counts K.galA x) φ b h0 hb (fun s => by rw [← ((ch K).2.2.2 x).2]; exact h s) s

theorem s_factor : St_factor := fun _ ci sg br ch K D W k _ n ρ v b hρ hb => by
  have h := factor ci sg W ((br k).1 v).2.2 (fun p x hP => ((br k).2 D).2 p x hP v) hρ hb
  refine ⟨h.1, fun p x hP M hv hM s => ?_⟩
  rw [((ch K).2.2.2 _).2]
  exact h.2 p x hP M hv hM _ (counts K.galA _) s

end LocalLanglandsTheory
