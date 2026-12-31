import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames
import Gln.GaussianModel.SteinbergForms.Variety.BaseChange

namespace SteinbergForms.Functions.Framed
open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {G : DimGroup} {Φ Φ' P : Type} [Group Φ] [TopologicalSpace Φ] [Group Φ'] [TopologicalSpace Φ'] {E E' Fn Ω : Lin} [Tensor E] [Complete E] [Tensor E']
  [Complete E'] [Tensor Fn] [Complete Fn] [Tensor Ω] [Complete Ω] {𝓕 : Functions G Φ E Fn} {𝓕' : Functions G Φ' E' Ω} {𝓜 : 𝓕.Framed} {𝓜' : 𝓕'.Framed}

theorem ComesFrom.dense [IsRich Ω] [MulAction G P] {S : Variety Ω G P} {v : S.Var} {j} (c : 𝓜.ComesFrom v j) (h : ∃ᶠ x in S.generic, ∃ g : G, g • v.pt = x) :
    ∃ᶠ x in 𝓜.S.generic, ∃ g : G, g • 𝓜.v.pt = x :=
  (frequently_comap.2 (h.mono fun _ ⟨g, e⟩ => ⟨g • 𝓜.v.pt, by rw [map_smul, c.pt_generic, e], g, rfl⟩)).filter_mono c.comap_generic

theorem Extends.dense {L} (e : 𝓜.Extends 𝓜' L) (h : ∃ᶠ x in 𝓜.S.generic, ∃ g : G, g • 𝓜.v.pt = x) : ∃ᶠ x in 𝓜'.S.generic, ∃ g : G, g • 𝓜'.v.pt = x :=
  e.tendsto_generic.frequently (h.mono fun _ => .imp fun g q => by rw [← q, map_smul, e.pt_generic])

end SteinbergForms.Functions.Framed
