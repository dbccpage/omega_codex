import Gln.GaussianModel.RankTwo.GenericSurface.MemberGroup
import Gln.GaussianModel.MaassForms.Variety.Defs
import Gln.GaussianModel.MaassForms.RichFields.LimitsOfTypes

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Filter

variable (Ω : Lin) [Tensor Ω]

structure Members where
  const : SubField Ω
  packings : const.HasPackings
  swaps : const.Swaps ⊤
  separable : ∃ (I : Type) (_ : Countable I) (s : I → Type) (_ : ∀ i, Finite (s i)) (A : ∀ i, Ω.Sub (s i)), const = .gen A
  act : Action Member Ω
  const_act {ι : Type} [Finite ι] (m) {X : Ω.Sub ι} : const X → const (act m X)
  act_translate {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : const X → act (.translate g) X = X
  mirror : SitedFieldEmbedding Ω Ω
  mirror_mirror {ι : Type} [Finite ι] (X : Ω.Sub ι) : mirror (mirror X) = X
  mirror_act {ι : Type} [Finite ι] (m) (X : Ω.Sub ι) : mirror (act m X) = act m.mirror (mirror X)
  const_mirror {ι : Type} [Finite ι] {X : Ω.Sub ι} : const X → const (mirror X)
  coord : Ω.Sub Unit
  fixed (g : G) (e : Cls := 0) : Ω.Sub Unit
  sites : Set Site
  countable : sites.Countable
  on_coord : On sites coord
  on_fixed (g) (e : Cls := 0) : On sites (fixed g e)
  rk_coord : rk coord = 1 / 2
  rk_fixed (g) (e : Cls := 0) : rk (fixed g e) = 1 / 2
  const_fixed (g) (e : Cls := 0) : const (fixed g e)
  mirror_coord : mirror coord = coord
  mirror_fixedOn (g e) : mirror (fixed g e) = fixed (g * fricke) (-e)

variable {Ω}

namespace Members
variable (S : Members Ω)

def member (m : Member) : Ω.Sub Unit := S.act m S.coord

theorem mirror_fixed (g) : S.mirror (S.fixed g) = S.fixed (g * fricke) := S.mirror_fixedOn g 0

def value (g : G) (m : Member) (e : Cls := 0) : Ω.Sub Unit := S.act m (S.fixed (m.g * g * dil (m.leg 0 / m.leg 1)) (e + (m.leg 0 / m.leg 1).cls))

def sys (m : Member) : Sys Ω := Maass.sys ⊤ (S.member m)

def prod (s : Multiset Member) : Sys Ω := (s.map S.sys).prod

def Formula : Class Ω := S.const.toClass.adjoin (allCopies S.member)

end Members

variable (Ω) in
structure Presurface extends Members Ω where
  generate : const.adjoin toMembers.member = ⊤
  holder : ∃ C, ∀ m, dist (toMembers.member m) coord ^ 2 ≤ C * m.move
  generic : ℕ → G
  tendsto : TendsToType atTop (fun _ => .refl const) (fun n => toMembers.value (generic n)) toMembers.member
  line : Height const ⊤
  bdl {ι : Type} [Finite ι] {X : Ω.Sub ι} : toMembers.Formula X → Bdl (line.emb X)
  ht_coord : ht (line.emb coord) = 1 / 2
  ht_act {ι : Type} [Finite ι] (m) {X : Ω.Sub ι} : toMembers.Formula X → ht (line.emb (act m X)) = m.scale 0 * ht (line.emb X)
  le_tilt {ι : Type} [Finite ι] {X : Ω.Sub ι} : toMembers.Formula X → ∀ ε > 0, ∃ Λ > 0, ∀ m : Member,
    m.scale 0 * (ht (line.emb X) - ε) ≤ tiltHt (Λ * m.scale 0) (line.emb (act m X))
  entropy : ∃ C : ℕ, ∀ (s : Multiset Member) (D : Fin 2 → ℝ) (K : ℝ), 2 ≤ K → s.card ≤ K → (∀ i, 1 ≤ D i ∧ Real.log (D i) ≤ K) →
    (∀ m ∈ s, size m.g ≤ K ∧ ∀ i, m.scale i ∈ Set.Icc 1 (D i)) → ∀ Λ ≥ 0, (toMembers.prod s).hull const Λ ≤ Λ / K + D 0 * D 1 * K ^ C

namespace Presurface
variable (S : Presurface Ω)

def side : Fin 2 → SitedFieldEmbedding Ω Ω := ![.id Ω, S.mirror]

def height (i : Fin 2) : Height S.const ⊤ where
  L := S.line.L
  emb := S.line.emb.comp ((S.side i).toPartialFieldEmb ⊤) fun _ _ _ _ => trivial
  le := le_top
  neutral c := S.line.neutral (by fin_cases i; exacts [c, S.const_mirror c])

end Presurface

variable (Ω) in
structure GenericSurface extends Presurface Ω where
  hull : Sys Ω → (Fin 2 → ℝ) → ℝ → ℝ
  hull_one {a Λ} : (∀ i, 0 < a i) → 0 ≤ Λ → hull 1 a Λ = min (∏ i, a i) Λ
  exists_pad {a ε} (s : Finset (Sys Ω × ℝ)) : (∀ i, 0 < a i) → 0 < ε → ∃ V κ, Height.IsBox toPresurface.height V a ε ε ∧ 0 < κ ∧
    ∀ p ∈ s, p.1.Over const ⊤ → 0 ≤ p.2 → |((∏ i, V i) * p.1).hull const (p.2 * κ) / κ - hull p.1 a p.2| ≤ ε
  absorbs {X a Λ ε} : X.Over const ⊤ → (∀ i, 0 < a i) → 0 ≤ Λ → 0 < ε → ∃ V t, (∀ i, 0 < t i) ∧ Height.IsBox toPresurface.height V t ε ε ∧
    hull (X * ∏ i, V i) a (Λ * ∏ i, t i) ≤ (1 + ε) * ∏ i, t i

@[simps const field height hull] def GenericSurface.variety (S : GenericSurface Ω) : Variety Ω (Fin 2) := { S with field := ⊤, le := le_top, height := S.height }

end RankTwoForms
