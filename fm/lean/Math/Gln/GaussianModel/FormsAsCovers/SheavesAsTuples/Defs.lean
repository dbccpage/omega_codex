import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.RankComparison

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)

section Operators
variable {L : Lin}

def img (a : Op L) (X : L.Sub Unit) : L.Sub Unit := (a.graph ⊓ X.comap .fst).map .snd

def pre (a : Op L) (X : L.Sub Unit) : L.Sub Unit := (a.graph ⊓ X.comap .snd).map .fst

def Keeps (a : Op L) (X : L.Sub Unit) : Prop := img a X ≤ X

variable [Ranked L]

inductive Definable (A : Set (Op L)) : L.Sub Unit → Prop
  | bot : Definable A ⊥
  | top : Definable A ⊤
  | img {a X} : a ∈ A → Definable A X → Definable A (img a X)
  | pre {a X} : a ∈ A → Definable A X → Definable A (pre a X)
  | sup {X Y} : Definable A X → Definable A Y → Definable A (X ⊔ Y)
  | inf {X Y} : Definable A X → Definable A Y → Definable A (X ⊓ Y)
  | lim {X : ℕ → L.Sub Unit} {Y} : (∀ n, Definable A (X n)) → Tendsto X atTop (𝓝 Y) → Definable A Y

def defect (u : Op L) : ℝ := ‖u‖ - ‖u * u‖

def NearIso {ι : Type} [Fintype ι] (η : ℝ) (p p' : Op L) (x x' : ι → Op L) : Prop :=
  ∃ θ, p' * θ * p = θ ∧ (‖p‖ - ‖θ‖) + (‖p'‖ - ‖θ‖) + ∑ i, ‖θ * x i - x' i * θ‖ ≤ η

end Operators

structure Grading {L : Lin} (A : Set (Op L)) (P : L.Sub Unit) where
  n : ℕ
  e : ℕ → Op L
  orth : OrthogonalIdempotents e
  zero {i} : n ≤ i → e i = 0
  range_eq : (∑ i ∈ .range n, e i).range = P
  keeps (l) : ∀ a ∈ A, Keeps a (∑ i ∈ .range l, e i).range

namespace Grading
variable {L : Lin} {A : Set (Op L)} {P : L.Sub Unit} (G : Grading A P)

def step (l : ℕ) : L.Sub Unit := (∑ i ∈ .range l, G.e i).range

def total : Op L := ∑ i ∈ .range G.n, G.e i

def gr (a : Op L) : Op L := ∑ i ∈ .range G.n, G.e i * a * G.e i

end Grading

structure Mod (k : Lin) [Sited k] where
  sites : Set Site
  countable : sites.Countable
  ring : Subring (Op k)
  mem_of_lies {a} : Lies sitesᶜ a → a ∈ ring

structure Dominates {k L : Lin} [Sited k] [Sited L] (j : SitedFieldEmbedding k L) (W : Set Site) (X : L.Sub Unit) (Y : k.Sub Unit) : Prop where
  rk_eq : rk Y = rk X
  le {C} : On Wᶜ C → rk (X ⊓ j C) ≤ rk (Y ⊓ C)

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L]

abbrev up (j : SitedFieldEmbedding k L) : Op k →ₒ Op L := OpHom.ofFEmb j

def Alike (j : SitedFieldEmbedding k L) (A : Set (Op k)) (P P' : L.Sub Unit) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ u ∈ A, defect u ≤ δ → |rk (img (up j u) P) - rk (img (up j u) P')| ≤ ε

namespace Mod
variable (M : Mod k) (j : SitedFieldEmbedding k L)

structure IsSub (P : L.Sub Unit) : Prop where
  lies : On M.sites P
  keeps {a} : a ∈ M.ring → Keeps (up j a) P

@[simps] def pad {T : Set Site} (c : T.Countable) : Mod k where
  sites := M.sites ∪ T
  countable := M.countable.union c
  ring := M.ring ⊓ lying (Op k) (M.sites ∪ Tᶜ)
  mem_of_lies h := ⟨M.mem_of_lies (h.mono fun _ n m => n (.inl m)), h.mono fun _ n => .inr fun m => n (.inr m)⟩

@[simps sites] def copy (g : Laurent.Sym) : Mod k where
  sites := g '' M.sites
  countable := M.countable.image g
  ring := M.ring.comap (MulSemiringAction.toRingHom _ _ g⁻¹)
  mem_of_lies h := M.mem_of_lies <| (h.image g⁻¹).mono <| by rintro _ ⟨s, n, rfl⟩ m; exact n ⟨_, m, by simp⟩

@[simps] def prod {ι : Type} [Countable ι] (M : ι → Mod k) : Mod k where
  sites := ⋃ i, (M i).sites
  countable := Set.countable_iUnion fun i => (M i).countable
  ring := ⨅ i, (M i).ring
  mem_of_lies h := Subring.mem_iInf.2 fun i => (M i).mem_of_lies (h.mono fun _ n m => n (Set.mem_iUnion.2 ⟨i, m⟩))

abbrev pow (g : ℕ → Laurent.Sym) (n : ℕ) : Mod k := prod fun i : Fin n => M.copy (g i)

def rank (P : L.Sub Unit) (f : Op k) : ℝ := ⨅ G : Grading (up j '' M.ring) P, ‖G.gr (up j f)‖

def naturalOrOffSiteOperators : Set (Op L) := up j '' M.ring ∪ {a | Lies M.sitesᶜ a}

def SameFactors {ι : Type} [Fintype ι] (a : ι → Op k) (η : ℝ) (P P' : L.Sub Unit) : Prop :=
  ∃ (T : Set Site) (c : T.Countable) (G : Grading (up j '' (M.pad c).ring) P) (G' : Grading (up j '' (M.pad c).ring) P'),
    (∀ i, Lies (M.sites ∪ T) (G.e i) ∧ Lies (M.sites ∪ T) (G'.e i)) ∧
    (∀ l, ∃ D, Definable (M.naturalOrOffSiteOperators j) D ∧ G.step l = P ⊓ D) ∧ (∀ l, ∃ D, Definable (M.naturalOrOffSiteOperators j) D ∧ G'.step l = P' ⊓ D) ∧
    NearIso η G.total G'.total (fun i => G.gr (up j (a i))) fun i => G'.gr (up j (a i))

end Mod

def product {L : Lin} [Sited L] (g : ℕ → Laurent.Sym) (P : ℕ → L.Sub Unit) (n : ℕ) : L.Sub Unit := (Finset.range n).inf fun i => perm (g i) (P i)

end FormsAsCovers.Tuples
