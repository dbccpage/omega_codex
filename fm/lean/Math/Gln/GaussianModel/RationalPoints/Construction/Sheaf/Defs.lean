import Gln.GaussianModel.RationalPoints.ProfileCalculus.Main

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z}

instance : DecidableEq (Axis c) := Classical.decEq _

variable (c) in
structure Vars where
  axes : Finset (Axis c)
  w : Axis c → ℝ
  disjoint {F G} : F ∈ axes → G ∈ axes → F ≠ G → Disjoint F.sites G.sites
  pos {F} : F ∈ axes → 0 < w F
  lt {F} : F ∈ axes → w F < F.width
  junk {F} : F ∉ axes → w F = 0

namespace Vars
variable (V : Vars c)

@[ext] theorem ext {V V' : Vars c} (a : V.axes = V'.axes) (w : ∀ F ∈ V.axes, V.w F = V'.w F) : V = V' := by
  have : V.w = V'.w := funext fun F => by
    by_cases m : F ∈ V.axes
    exacts [w F m, by rw [V.junk m, V'.junk (a ▸ m)]]
  cases V; cases V'; congr

def sites : Set Site := ⋃ F ∈ V.axes, F.sites

def amb : L.Sub Unit := V.axes.inf fun F => F.T (V.w F)

def Coef : Class L := c.C.toClass ⊓ On V.sitesᶜ

def Rat : Class L := c.Alg ⊓ On V.sitesᶜ

def SubsheafClass : Class L := sInf {P | P.Closed ∧ V.Coef ≤ P ∧
  ∀ F ∈ V.axes, ∀ (ι : Type) [Finite ι] (B : L.Sub ι), V.Rat B → P (F.Γ B ⊓ (F.T (V.w F)).pow ι)}

def Mov : Class L := sInf {P | P.Closed ∧ V.Rat ≤ P ∧ V.SubsheafClass ≤ P ∧ ∀ F ∈ V.axes, ∀ ψ, Profile ψ → P (F.K ψ ⊓ F.T (V.w F))}

structure Fits (x : Axis c → Z → ℝ) : Prop where
  smooth {F} : F ∈ V.axes → Smooth (x F)
  lt {F} : F ∈ V.axes → V.w F + mass (x F) < F.width

variable {V} in
def Fits.wide {x} (h : V.Fits x) : Vars c where
  axes := V.axes
  w F := if F ∈ V.axes then V.w F + mass (x F) else 0
  disjoint := V.disjoint
  pos m := by simpa [m] using add_pos_of_pos_of_nonneg (V.pos m) (h.smooth m).profile.mass_nonneg
  lt m := by simpa [m] using h.lt m
  junk m := by simp [m]

structure New (F : Axis c) (w : ℝ) : Prop where
  disjoint : Disjoint V.sites F.sites
  notMem : F ∉ V.axes
  pos : 0 < w
  lt : w < F.width

theorem sites_subset {F} (m : F ∈ V.axes) : F.sites ⊆ V.sites := Set.subset_biUnion_of_mem (u := Axis.sites) m

variable {V} in
def New.vars {F w} (h : V.New F w) : Vars c where
  axes := insert F V.axes
  w := Function.update V.w F w
  disjoint {G H} m n e := by
    rw [Finset.mem_insert] at m n
    rcases m with rfl | m <;> rcases n with rfl | n
    exacts [(e rfl).elim, (h.disjoint.mono_left (V.sites_subset n)).symm, h.disjoint.mono_left (V.sites_subset m), V.disjoint m n e]
  pos {G} m := by by_cases e : G = F <;> simp_all [h.pos, V.pos]
  lt {G} m := by by_cases e : G = F <;> simp_all [h.lt, V.lt]
  junk m := by simp_all [V.junk]

instance : EmptyCollection (Vars c) := ⟨∅, 0, by simp, by simp, by simp, by simp⟩

def union (V' : Vars c) (h : Disjoint V.sites V'.sites) : Vars c where
  axes := V.axes ∪ V'.axes
  w F := if F ∈ V.axes then V.w F else V'.w F
  disjoint m n e := by
    rcases Finset.mem_union.1 m with m | m <;> rcases Finset.mem_union.1 n with n | n
    exacts [V.disjoint m n e, h.mono (V.sites_subset m) (V'.sites_subset n), (h.mono (V.sites_subset n) (V'.sites_subset m)).symm, V'.disjoint m n e]
  pos m := by split <;> simp_all [V.pos, V'.pos]
  lt m := by split <;> simp_all [V.lt, V'.lt]
  junk m := by simp_all [V'.junk]

instance : Preorder (Vars c) where
  le V V' := ∀ ⦃F⦄, F ∈ V.axes → F ∈ V'.axes ∧ V'.w F = V.w F
  le_refl _ _ m := ⟨m, rfl⟩
  le_trans _ _ _ h k _ m := ⟨(k (h m).1).1, (k (h m).1).2.trans (h m).2⟩

structure Substitutes (U : Axis c → (Z → ℝ) → L.Sub Unit) (φ : PartialRankEmbedding V.Mov L) : Prop where
  rat {ι : Type} [Finite ι] {B : L.Sub ι} : V.Rat B → φ B = B
  Γ {F} {ι : Type} [Finite ι] {B : L.Sub ι} : F ∈ V.axes → V.Rat B → φ (F.Γ B ⊓ (F.T (V.w F)).pow ι) = F.Γ B ⊓ (U F 0).pow ι
  K {F ψ} : F ∈ V.axes → Profile ψ → φ (F.K ψ ⊓ F.T (V.w F)) = U F ψ

open Classical in
@[irreducible] def subst (U : Axis c → (Z → ℝ) → L.Sub Unit) : PartialRankEmbedding V.Mov L := if h : ∃ φ, V.Substitutes U φ then h.choose else .id _

def ev (x : Axis c → Z → ℝ) : PartialRankEmbedding V.Mov L := V.subst fun F ψ => F.K (x F + ψ) ⊓ F.T (V.w F + mass (x F))

def tr (y : c.Point) (x : Axis c → Z → ℝ) : PartialRankEmbedding V.Mov L := V.subst fun F ψ => F.value y (x F) ⊓ F.K ψ ⊓ F.T (V.w F + mass (x F))

def ν (x : Axis c → Z → ℝ) : ℝ := ∑ F ∈ V.axes, comass (x F)

variable [c.Spectral] (x : Axis c → c.spectrum.N)

structure Lifts (D : Axis c → Z → ℝ) : Prop where
  divisor {F} : F ∈ V.axes → c.spectrum.Divisor (D F)
  classOf {F} : F ∈ V.axes → c.spectrum.classOf (D F) = x F
  lt {F} : F ∈ V.axes → V.w F + mass (D F) < F.width

variable {V x} in
theorem Lifts.fits {D} (h : V.Lifts x D) : V.Fits D := ⟨fun m => (h.divisor m).smooth, h.lt⟩

def lift : Axis c → Z → ℝ := Classical.epsilon (V.Lifts x)

def Fin : Class L := V.SubsheafClass ⊓ (V.ev (V.lift x)).preimage Bdl

def deg (Y : L.Sub ι) : ℝ := V.ν (V.lift x) * rk Y - ht (V.ev (V.lift x) Y)

def h0 (Y' Y : L.Sub ι) (a : ℝ) : ℝ := GaussianFoundations.h0 (V.ev (V.lift x) Y') (V.ev (V.lift x) Y) (a + V.ν (V.lift x))

def h1 (Y' Y : L.Sub ι) (a : ℝ) : ℝ := GaussianFoundations.h1 (V.ev (V.lift x) Y') (V.ev (V.lift x) Y) (a + V.ν (V.lift x))

def slopes (Y' Y : L.Sub ι) : Measure ℝ := (GaussianFoundations.slopes (V.ev (V.lift x) Y') (V.ev (V.lift x) Y)).map (· + V.ν (V.lift x))

structure IsFiniteDegreeSubquotient (Y' Y : L.Sub ι) : Prop where
  left : V.Fin x Y'
  right : V.Fin x Y
  le : Y' ≤ Y
  le_ambient_pow : Y ≤ V.amb.pow ι

end Vars

variable (c) in
structure Grid where
  y : c.Point
  α : Z → ℝ

namespace Grid
variable (g : Grid c) (k : ℕ)

variable (Z) in
def offset : Z := Z.real (3 * k)

def ε : ℝ := mass g.α

def point : Z → ℝ := Z.shift (offset Z k) g.α

def J (F : Axis c) : L.Sub Unit := F.value g.y (g.point k)

def val (B : L.Sub ι) : L.Sub ι := g.y (c.tr (offset Z k) B)

def list (x : Axis c → Z → ℝ) (F : Axis c) : Z → ℝ := Z.shift (offset Z k) (x F)

structure Good : Prop where
  general : g.y.General
  smooth : Smooth g.α
  pos : 0 < g.ε
  small {z} : g.α z ≠ 0 → |Z.pos z| ≤ 1

variable (c) in
def thin [c.Spectral] : Filter (Grid c) := comap y c.generic ⊓ comap α c.diagonals

end Grid
end GaussianFoundations.Points.Construction
