import Gln.GaussianModel.Foundations.Graphs.Main
import Gln.GaussianModel.Foundations.MovingDivisors.Main
import Gln.GaussianModel.Foundations.Fibres.Main
import Gln.GaussianModel.Foundations.Flag.Main
import Gln.GaussianModel.Foundations.Zeros.Defs
import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Defs

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Sheaf

section
variable {Ω Ω' : Lin} {ι κ : Type} [Finite ι] [Finite κ]

structure Rough (Ω : Lin) (ι : Type) where
  zero : Ω.Sub ι
  unit : ℝ
  (A x m : ℝ → Ω.Sub ι)

def total [Ranked Ω] [Complete Ω] (y : ℝ → Ω.Sub ι) (z : ℝ → Ω.Sub κ) (t : ℝ) : Ω.Sub (ι × κ) :=
  Flag.lub fun a : Icc 0 t => (y a).tens (z (t - a))

namespace Rough
variable (V : Rough Ω ι)

def map (f : Ω.Sub ι → Ω'.Sub ι) : Rough Ω' ι := ⟨f V.zero, V.unit, fun t => f (V.A t), fun a => f (V.x a), fun c => f (V.m c)⟩

def rescale (q : ℝ) : Rough Ω ι := ⟨V.zero, V.unit / q, fun t => V.A (t / q), fun a => V.x (a / q), fun c => V.m (c / q)⟩

def In (P : Class Ω) : Prop := P V.zero ∧ ∀ t, P (V.A t) ∧ P (V.x t) ∧ P (V.m t)

structure Valid : Prop where
  unit_pos : 0 < V.unit
  mono : Monotone V.A
  anti_x : Antitone V.x
  anti_m : Antitone V.m
  zero_le (t) : V.zero ≤ V.A t ⊓ V.x t ⊓ V.m t
  le (t) : V.A t ≤ V.x 0 ⊓ V.m 0

variable [Tensor Ω]

structure Near (ε : ℝ) (V : Rough Ω ι) : Prop extends V.Valid where
  rk_near : ∀ t ∈ Icc 0 ε⁻¹, ∀ a ∈ Icc 0 ε⁻¹, ∀ c ∈ Icc 0 ε⁻¹, |exc (V.A t ⊓ V.x a ⊓ V.m c) V.zero / V.unit - max (t - a - c) 0| ≤ ε

variable [Complete Ω]

def IsGraph (ε : ℝ) (V : Rough Ω ι) (V' : Rough Ω κ) (G : ℝ → Ω.Sub (ι × κ)) : Prop :=
  let excess (Y Z : Ω.Sub (ι × κ)) := exc Y (Z ⊔ (V.zero.left κ ⊔ V'.zero.right ι)) / (V.unit * V'.unit)
  Antitone G ∧ ∀ t ∈ Icc 0 ε⁻¹, ∀ c ∈ Icc 0 ε⁻¹, max (t - c) 0 ^ 2 / 2 - ε ≤ excess (G c ⊓ total V.A V'.A t) ⊥ ∧
    excess (G c) (total V.x V'.x t) ≤ max (t - c) 0 ^ 2 / 2 + ε ∧ excess (G c) (total V.m V'.m t) ≤ max (t - c) 0 ^ 2 / 2 + ε

structure Close (ε : ℝ) (V : Rough Ω ι) (V' : Rough Ω κ) : Prop where
  left : Near ε V
  right : Near ε V'
  graph : ∃ (g : Equiv.Perm Site) (S : Set Site) (G : ℝ → Ω.Sub (ι × κ)),
    V.In (On S) ∧ (V'.map (perm g ·)).In (On Sᶜ) ∧ IsGraph ε V (V'.map (perm g ·)) G

end Rough
end

variable {L : Lin} [World L] [Sheaves L] [Places L] {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω']

def fieldOfConstants (C : Constants L) : SubField L := ⟨C.toClass, C.ample.closed, fun g _ => C.ample.perm g⟩

structure SmoothCurve (L : Lin) [World L] [Sheaves L] [Places L] extends Curve L .line where
  swaps : (fieldOfConstants C).Swaps (fieldOfConstants C)
  smooth {a b : ℝ} : 0 ≤ a → 0 ≤ b → GraphBoxes.ℓ toCurve (a + b) a b = 0

namespace SmoothCurve
variable (c : SmoothCurve L) {ι : Type} [Finite ι]

def consts : SubField L := fieldOfConstants c.C
def field : SubField L := ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩
abbrev flow (ξ : ℝ) : PartialRankEmbedding c.Alg L := c.tr (Flow.line.real ξ)

def shift (ξ : ℝ) (x : c.Valued Ω) : c.Valued Ω :=
  x.comp (.ofPEmb (c.flow ξ) x.le fun g _ _ => c.tr_perm _ g _) (fun _ _ _ h => by simpa [c.tr_const h] using h) fun _ _ _ => c.alg_tr _

def extend (j : SitedFieldEmbedding Ω Ω') (x : c.Valued Ω) : c.Valued Ω' :=
  (PPoint.ofPEmb (j.toPartialRankEmbedding ⊤) le_rfl fun g _ _ => j.map_perm g _).comp x (fun _ _ _ _ => trivial) fun _ _ _ _ => trivial

def embed (σ : PartialFieldEmb c.field Ω) : c.Valued Ω := .ofPEmb σ.toPartialRankEmbedding (fun _ _ _ => c.alg_of_const) σ.map_perm

def SamePoint (x : c.Valued Ω) (y : c.Valued Ω') : Prop :=
  ∃ (F : SubField Ω) (j : PartialFieldEmb F Ω'), ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, c.field X → F (x X) ∧ j (x X) = y X

def Keeps (x : c.Valued Ω) {k : ℕ} (C : L.Sub (Fin k × ι)) : Prop :=
  ∀ φ, IsProfile φ → rk (x C ⊓ (x (c.K k φ)).left ι) = rk (C ⊓ (c.K k φ).left ι)

def Transverse {k : ℕ} (C : L.Sub (Fin k × ι)) : Prop := c.C C ∧ ∀ v, c.Keeps (c.place v) C

def IsRegular (x : c.Valued Ω) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃k : ℕ⦄ ⦃C : L.Sub (Fin k × ι)⦄, c.Transverse C → c.Keeps x C

def Free (ℓ : ℝ) (x : c.Valued Ω) : Prop := ∀ ξ ∈ Ioc 0 ℓ, Flow.line.real ξ ∉ c.periods x

def HasChar (p : ℕ) : Prop := p.Prime ∧ ∃ (v : L.Place) (n : ℕ), Flow.line.HasLength (c.stab v) (Real.log (p ^ n))

def OneOrbit (ℓ : ℝ) : Prop := ∃ v : c.Periodic, Flow.line.pos v.period = ℓ ∧ ∀ v' : c.Periodic, Flow.line.pos v'.period = ℓ → v' ≈ v

def AlmostAllPrimes : Prop :=
  (fun x : ℝ => ({p : ℕ | p.Prime ∧ p ≤ x ∧ ¬c.OneOrbit (Real.log p)}.ncard : ℝ)) =O[atTop] fun x => √x / Real.log x

def kernel (k : ℕ) (φ : ℝ → ℝ) : L.Sub (Fin k) := c.K k fun z => φ (Flow.line.pos z)

structure Tame (χ : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ χ
  continuous : Continuous χ
  compact : HasCompactSupport χ
  bdl (k) : Bdl (c.kernel k χ)

def second : Equiv.Perm Site := Classical.epsilon fun g => Disjoint (g '' c.σ.sites) c.σ.sites

end SmoothCurve

structure Stage where
  χ : ℝ → ℝ
  (w δ : ℝ)
  n : ℕ
  h : ℝ
  k : ℕ

namespace SmoothCurve
variable (c : SmoothCurve L) (s : Stage)

def germ (a : ℝ) : L.Sub (Fin s.k) := c.kernel s.k (max a 0 • (Icc 0 s.h).indicator fun ξ => Real.exp (-ξ))

def order (w : ℝ) : L.Sub (Fin s.k × Fin s.k) := total (c.germ s) (fun a => perm c.second (c.germ s a)) w

def diagonal (a : ℝ) : L.Sub (Fin s.k × Fin s.k) := c.σ.Γ s.k (sheaf (perm c.second (c.kernel s.k (max a 0 • s.χ))))

def tripod (x : c.Valued Ω) : Rough Ω (Fin s.n × Fin s.k × Fin s.k) :=
  let induce (Y : ℝ → L.Sub (Fin s.k × Fin s.k)) := Lin.Sub.pi fun i : Fin s.n =>
    (x (Y (s.w + i * s.δ)) ⊔ x (c.order s (s.w + i * s.δ + s.δ))) ⊓ x (c.order s (s.w + i * s.δ))
  { zero := induce fun _ => ⊥
    unit := s.n * s.δ * (1 - Real.exp (-s.h)) ^ 2
    A := fun t => induce fun w => (perm c.second (c.germ s (w - t))).right _
    x := fun a => induce fun _ => (c.germ s a).left _
    m := fun a => induce fun _ => c.diagonal s a }

def stages : Filter Stage :=
  (⨅ r > 0, 𝓟 {χ | c.Tame χ ∧ χ 0 = 1 ∧ Function.support χ ⊆ Icc (-r) r}).bind fun χ =>
  (⨅ j : ℕ, 𝓟 {(w, δ, n) : ℝ × ℝ × ℕ | j ≤ w ∧ 0 < δ ∧ j * δ ≤ 1 ∧ 1 ≤ n * δ}).bind fun I =>
  (𝓝[>] 0).bind fun h => atTop.map fun k => ⟨χ, I.1, I.2.1, I.2.2, h, k⟩

structure Covers (c c' : SmoothCurve L) : Prop where
  consts : c'.consts = c.consts
  le : c'.field ≤ c.field
  flow {ι : Type} [Finite ι] (ξ) {X : L.Sub ι} : c'.field X → c'.flow ξ X = c.flow ξ X
  finite : Integers.FiniteOver c'.field c.field

end SmoothCurve
end GaussianFoundations.Moduli
