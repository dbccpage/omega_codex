import Gln.Reciprocity.FontaineMazur.Extension.Scalars.ExtendedDepths

namespace FontaineMazurTheory

theorem Ground.exists_extension_splitPlaces {Λ : DepthSpace} (G : Ground Λ) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ') (e : G.Extension G' φ),
      G'.SplitPlaces ∧ Function.Surjective e.sub :=
  ⟨_, _, _, Scalars.extension G, Scalars.splitPlaces G, Function.surjective_id⟩

end FontaineMazurTheory
