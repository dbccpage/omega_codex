import Gln.GaussianModel.Ramanujan.FormalSchemes.Defs
import Gln.GaussianModel.Ramanujan.Variety.Cohomology

namespace RamanujanBound.Formal.Space
open TopologicalSpace
variable {k : Type} [Field k] {p : ℕ} (𝔛 : Space k p)

structure Premodel where
  X : Variety k
  [projective : X.Projective]
  weight : X.G →+ ℤ
  weight_injective : Function.Injective weight
  polarises {g : X.G} : 0 < weight g → X.Polarises g
  exists_pos : ∃ g, 0 < weight g
  ring : X.A →ₐ[k] 𝔛.O ⊤
  ring_injective : Function.Injective ring
  ring_mem {g : X.G} {a : X.A} : a ∈ X.deg g → ring a ∈ 𝔛.deg ⊤ (weight g)
  pt : 𝔛.Z → X.Point
  mem_pt (s : X.Form) (x : 𝔛.Z) : s.val ∈ (pt x).ideal ↔ 𝔛.ev (Opens.mem_top x) (ring s.val) = 0

attribute [instance] Premodel.projective

structure Model extends 𝔛.Premodel where
  I : Ideal X.A
  [homog : X.Homog I]
  isEmbedding : Topology.IsEmbedding pt
  range_pt : Set.range pt = {x ∈ X.zeros I | IsMax x}
  map_ideal {U : Opens 𝔛.Z} : 𝔛.IsChart U → I.map ((𝔛.res le_top).comp ring) = 𝔛.ideal U
  fraction {U : Opens 𝔛.Z} {s : X.Form} {g : X.G} {f : 𝔛.O U} (n : ℕ) :
    𝔛.IsChart U → 0 < weight s.deg → 𝔛.IsBasic (ring s.val) U → f ∈ 𝔛.deg U (weight g) →
      ∃ m : ℕ, ∃ a ∈ X.deg (g + m • s.deg), 𝔛.res le_top (ring s.val) ^ m * f - 𝔛.res le_top (ring a) ∈ 𝔛.ideal U ^ n
  kernel {U : Opens 𝔛.Z} {s a : X.Form} (n : ℕ) : 𝔛.IsChart U → 0 < weight s.deg → 𝔛.IsBasic (ring s.val) U →
    𝔛.res le_top (ring a.val) ∈ 𝔛.ideal U ^ n → ∃ m : ℕ, s.val ^ m * a.val ∈ I ^ n

attribute [instance] Model.homog

structure GoodModel extends 𝔛.Model where
  [domain : IsDomain X.A]
  [integral : X.Integral]
  smooth : X.SmoothAlong I
  dim_eq : X.dim = 𝔛.d
  weakLef : X.WeakLefschetz₃ I

attribute [instance] GoodModel.domain GoodModel.integral

end RamanujanBound.Formal.Space
