import Gln.GaussianModel.Ramanujan.Laminations.Germs
import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Defs
import Gln.GaussianModel.Ramanujan.Variety.Cohomology

namespace RamanujanBound.Variety.Covering

open TensorProduct

variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] (C : X.Covering Γ)

structure Factorisation {Λ : Type} [Ring Λ] [Algebra k Λ] (ρ : Γ → Λ) (c : X.Form) where
  n : ℕ
  deg : X.G
  (frame coord : Fin n → C.Germs (X.A ⊗[k] Λ))
  frame_mem (i) : frame i ∈ C.formal (X.const Λ) deg
  coord_mem (i) : coord i ∈ C.formal (X.const Λ) (c.deg - deg)
  frame_shift (γ : Γ) (i) : C.shift γ (frame i) = C.toGerms (1 ⊗ₜ ρ γ) * frame i
  coord_shift (γ : Γ) (i) : C.shift γ (coord i) = coord i * C.toGerms (1 ⊗ₜ ρ γ⁻¹)
  frame_coord : ∑ i, frame i * coord i = C.toGerms (c.val ⊗ₜ 1)

class Lefschetz : Prop where
  out {R Λ : Type} [Ring R] [Formal.IsRankRing R] [Ring Λ] [Algebra k Λ] (f : R →+* Λ) (ρ : Γ →* R) : (ringChar k : R) = 0 →
    ∀ x ∈ C.Z, ∃ c : X.Form, c.val ∉ x.ideal ∧ Nonempty (C.Factorisation (fun γ => f (ρ γ)) c)

class IsCarrier : Prop where
  projective : X.Projective
  integral : X.Integral
  smooth : X.SmoothAlong C.I
  weakLef : X.WeakLefschetz₃ C.I
  small : C.Small
  lefschetz : C.Lefschetz

end RamanujanBound.Variety.Covering
