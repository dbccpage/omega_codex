import Gln.GaussianModel.RankTwo.Lift.TwistedBlockConstruction
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Defs
import Gln.GaussianModel.RankTwo.Heights.Exponents.Defs
import Gln.GaussianModel.RankTwo.Heights.Sections.Defs

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Filter Topology Lin.Sub ValuedField Heights MeasureTheory Set

structure IsDown {K : Lin} [Tensor K] [ValuedField K] (Z : K.Sub Unit) (T R : Set Site) (d : K.Mod Unit → K.Mod Unit) : Prop where
  disjoint : Disjoint T R
  on_sites : On T Z
  pos : 0 < 1 - rk Z
  mono : Monotone d
  one : d (ball 0) = ball 0
  lies {U X} : Lies U X → Lies (U ∪ (T ∪ R)) (d X)
  mul (Y X) (y : Lies (T ∪ R)ᶜ Y := by sites) (a : Apart Y X := by sites) : d (Y * X) = Y * d X
  sup (X Y) (x : Lies Rᶜ X := by sites) (y : Lies Rᶜ Y := by sites) : d (X ⊔ Y) = d X ⊔ d Y
  inf (X Y) (x : Lies Rᶜ X := by sites) (y : Lies Rᶜ Y := by sites) : d (X ⊓ (Y ⊔ sub Z)) = d X ⊓ d Y
  len_eq (X Y) (w : X ≲ Y ⊔ sub Z := by within) (x : Lies Rᶜ X := by sites) (y : Lies Rᶜ Y := by sites) :
    len (d X) (d Y) = len X (Y ⊔ sub Z) / (1 - rk Z)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

abbrev neutralLat (N : E.Sub Unit) : 𝓛.K.Mod Unit := lat (𝓛.emb 0 N)

structure Form where
  sites : Set Site
  N : E.Sub Unit
  A : (Fun E).Sub Unit
  L : 𝓛.K.Mod Unit
  B : MainLog → 𝓛.Q.P → 𝓛.K.Sub Unit
  sys : Sys (Fun E)
  rank : ℝ
  deg : Bool → ℝ
  (gen count : ℕ)

structure Cheap where
  (N Z : E.Sub Unit)
  (T R : Set Site)
  d : MainLog → 𝓛.K.Mod Unit → 𝓛.K.Mod Unit

variable {𝓛}

namespace Form
variable (F : Form 𝓛)

@[simps] instance instMul : Mul (Form 𝓛) := ⟨fun F G => ⟨F.sites ∪ G.sites, F.N ⊓ G.N, F.A ⊔ G.A, F.L * G.L, fun u z => F.B u z ⊔ G.B u z, F.sys * G.sys,
  F.rank * G.rank, fun i => F.deg i + G.deg i, max F.gen G.gen, F.count + G.count⟩⟩

@[simps] def amb (u : MainLog) : Amb 𝓛.K 𝓛.Q.P := ⟨F.sites, F.L, F.B u, F.rank, F.deg, F.gen, F.count⟩

structure Valid : Prop where
  amb (u) : (F.amb u).Valid
  neutral : 𝓛.neutral F.N
  field : (surface S j).field F.A
  source_on : On F.sites F.N
  kernel_on : On F.sites F.A
  lat : F.L = neutralLat 𝓛 F.N
  values (u) : 𝓛.Values u F.A (F.B u)
  sys : ∃ Γ, 𝓛.neutral Γ ∧ Maass.sys (Fun.const E F.N) F.A = F.sys * Maass.sys (Fun.const E Γ) ⊥

end Form

def Cheap.at (c : Cheap 𝓛) (u : MainLog) : 𝓛.K.Mod Unit := c.d u (neutralLat 𝓛 c.N)

structure Cheap.Fits (c : Cheap 𝓛) (F : Form 𝓛) (P : Set Site) (s : ℝ) : Prop where
  countable : P.Countable
  disjoint : Disjoint F.sites P
  neutral : 𝓛.neutral c.N
  le : c.N ≤ F.N
  on_sites : On (F.sites ∪ P \ c.R) c.N
  subset : c.T ∪ c.R ⊆ P
  scalar : 𝓛.Scalar c.T s c.Z
  down (u) : IsDown (𝓛.emb u c.Z) c.T c.R (c.d u)

end RankTwoForms.Lift
