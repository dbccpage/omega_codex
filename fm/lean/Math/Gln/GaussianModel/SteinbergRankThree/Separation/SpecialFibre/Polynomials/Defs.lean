import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Defs
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory

variable [Datum] {K K' : Lin} [Tensor K] [Tensor K']

def about (V : Set Addr) (u : Addr) : Set Addr := {x | x - u ∈ V}

@[simp] theorem mem_about {V u x} : x ∈ about V u ↔ x - u ∈ V := Iff.rfl

variable (K) in
structure Jets where
  sites : Set Site
  countable : sites.Countable
  sub : Set Addr → ℝ → K.Sub Unit
  null : ℝ → K.Sub Unit
  unit : ℝ
  unit_pos : 0 < unit
  on_sub (c t) : On sites (sub c t)
  on_null (w) : On sites (null w)
  sub_union (c c' t) : sub (c ∪ c') t = sub c t ⊔ sub c' t
  sub_inf (c c' t t') : sub c t ⊓ sub c' t' = sub (c ∩ c') (min t t')
  sub_empty (t) : sub ∅ t = ⊥
  sub_zero (c) : sub c 0 = ⊥
  null_anti : Antitone null
  rk_null {w} : 0 < w → 1 - rk (null w) ≤ unit * w ^ 3
  matrices : Set (K.Map Unit Unit)
  perm_mem {g : Equiv.Perm Site} {M} : (∀ s ∈ sites, g s = s) → M ∈ matrices → (perm g).onMap M ∈ matrices
  commute : ∀ M ∈ matrices, ∀ N ∈ matrices, ∀ᶠ g in freshPerms sites, Commute M ((perm g).onMap N)

namespace Jets
variable (𝒥 : Jets K)

def ring : Subring (K.Map Unit Unit) := .closure (𝒥.matrices ∪ {M | (On 𝒥.sitesᶜ).HasMap M})

structure IsPoly (w : ℝ) (M : K.Map Unit Unit) : Prop where
  mem : M ∈ 𝒥.ring
  sub {c t x} : x ∈ 𝒥.sub c t → M x ∈ 𝒥.sub c t
  null {w' x} : 0 < w' → x ∈ 𝒥.null (w' + w) → M x ∈ 𝒥.null w'

def Takes (M : K.Map Unit Unit) (c : Set Addr) (s : ℝ) (X Y : K.Sub Unit) : Prop :=
  ∀ c' ⊆ c, ∀ t, ∀ x ∈ X, x ∈ 𝒥.sub c' t → M x ∈ Y ⊓ 𝒥.sub c' t ⊔ 𝒥.sub c' (t - s)

structure IsSection (w s : ℝ) (V : Set Addr) (A : Addr → K.Sub Unit) (M : K.Map Unit Unit) : Prop where
  poly : 𝒥.IsPoly w M
  takes (u) : 𝒥.Takes M (about V u) s ⊤ (A u)

def Reaches (w s : ℝ) (V : Set Addr) (A : Addr → K.Sub Unit) (u : Addr) (B : K.Sub Unit) : Prop :=
  On 𝒥.sitesᶜ B ∧ ∃ M, 𝒥.IsSection w s V A M ∧ 𝒥.Takes (M - 1) (about V u) s B ⊥

def IsFunction (w s : ℝ) (V : Set Addr) (η : ℝ) (A : Addr → K.Sub Unit) : Prop :=
  ∀ u, ∃ B ≤ A u, rk (A u) ≤ rk B + η ∧ 𝒥.Reaches w s V A u B

def HasCutoffs : Prop := ∀ w > 0, ∃ s > 0, ∀ c, ∃ f : K.Map Unit Unit,
  (On 𝒥.sites).HasMap f ∧ 𝒥.IsPoly w f ∧ 𝒥.Takes (f - 1) c s ⊤ ⊥ ∧ 𝒥.Takes f cᶜ s ⊤ ⊥

end Jets

structure IsFibre (C : ℝ) (l : Filter (Jets K)) : Prop where
  one_le : 1 ≤ C
  neBot : l.NeBot
  fresh {S : Set Site} : S.Countable → ∀ᶠ 𝒥 in l, Disjoint S 𝒥.sites
  cutoffs : ∀ᶠ 𝒥 in l, 𝒥.HasCutoffs
  volume {c t} : IsOpen c → 0 < t → ∀ᶠ 𝒥 in l, 𝒥.unit * volume.real c * t ^ 3 / C ≤ rk (𝒥.sub c t)
  inject : ∀ᶠ 𝒥 in l, ∀ u, ∀ t > 0, 𝒥.sub (about unitCell u) t ⊓ 𝒥.null (C * t) = ⊥
  onto {c w} : IsOpen c → c.Nonempty → 0 < w → ∀ᶠ 𝒥 in l, ∃ t, exc (𝒥.sub c t) (𝒥.null w) = 𝒥.unit * w ^ 3

namespace Coords
variable (𝒞 : Coords K)

@[simps] abbrev map (j : SitedFieldEmbedding K K') : Coords K' where
  A := 𝒞.A
  val a y s u := j (𝒞.val a y s u)
  «on» a := let ⟨S, c, o⟩ := 𝒞.on a; ⟨S, c, fun y s u => j.on (o y s u)⟩
  continuous a _ e := by simpa using 𝒞.continuous a e
  periodic a := by simpa using 𝒞.periodic a
  affine a d v := by simpa using 𝒞.affine a d v
  ruler := 𝒞.ruler
  ruler_add := by simpa using 𝒞.ruler_add

def IsPolynomial : Prop := ∃ (C : ℝ) (l : CMPoint → Filter (Jets K)), (∀ y, IsFibre C (l y)) ∧ ∀ a, ∀ η > 0, ∃ k > 0, ∃ V ∈ 𝓝 0,
  ∀ y (h : Gt) s v, ∀ᶠ 𝒥 in l y, 𝒥.IsFunction (k * (Real.exp s / modulus h)) (Real.exp s / k) {x | x * h.1.1 ∈ V} η
    fun u => 𝒞.val a (h⁻¹ • y) s (u * h.1.1 + v)

end Coords
end SteinbergRankThree.Separation
