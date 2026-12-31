import Gln.Motives.AbelianVarieties.Model.Layers.Basic
import Gln.Motives.AbelianVarieties.Model.Layers.Limit
import Gln.Motives.AbelianVarieties.Model.Layers.Product

namespace ShtukaTheory.Layer
open GaussianFoundations (Lin Sheaves Places PrimeDivisors)
open ModelOverPrimes

instance layers {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (S : Sites D) : Layers S where
  tendsto ω _ p h := ω.tendsto_share_zero p h
  measurable p := Site.share_measurable p fun ω => ω.tendsto_share_zero p le_rfl
  antitone ω := ω.share_antitone
  neutral ω Δ _ _ := ω.share_neutral Δ
  liouville X Y Δ _ := Site.share_liouville X Y Δ
  emb ω Δ p h := ω.share_emb Δ p h
  indep ω Δ X q h := ω.share_indep Δ X q h
  exact_zero ω _ p q h n := ω.share_exact_zero p q h n
  exact_limit 𝒰 ω Δ _ _ p q h := Site.share_exact_limit 𝒰 ω Δ p q h

end ShtukaTheory.Layer
