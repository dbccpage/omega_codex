import Gln.GaussianModel.Foundations.Slopes.SubquotientSlopes
import Gln.GaussianModel.Foundations.Galois.ConstantFieldAxioms
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal
import Gln.GaussianModel.MaassForms.Variety.Systems

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
noncomputable section

section World
variable {L : Lin} [World L] {κ : Type} [Finite κ]

def tiltHt (Λ : ℝ) (A : L.Sub κ) : ℝ := ⨅ B : {B : L.Sub κ // Bdl B}, ht B.1 + Λ * dist B.1 A

def IsEven (N A : L.Sub κ) (D t η : ℝ) : Prop :=
  ∃ B, Bdl B ∧ B ≤ N ∧ dist B (N ⊓ A) ≤ η * exc N A ∧ SlopesGe 0 ⊥ B (-t) ∧ h0 B N (-D) + h1 B N (-D) ≤ t * exc N A

end World

section Term
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {ι : Type}

structure Height (k F : SubField Ω) where
  L : Lin
  [world : World L]
  emb : PartialFieldEmb F L
  le : k ≤ F
  neutral {κ : Type} [Finite κ] {X : Ω.Sub κ} : k X → Neutral (emb X)

attribute [instance] Height.world

def Height.tilt (h : Height k F) (X : Sys Ω) (Λ : ℝ) : ℝ := tiltHt Λ (h.emb (X.source ⊓ X.kernel)) / X.rank

def Height.Even (h : Height k F) (X : Sys Ω) (D t η : ℝ) : Prop := IsEven (h.emb X.source) (h.emb X.kernel) D t η

structure Height.IsBox (h : ι → Height k F) (V : ι → Sys Ω) (a : ι → ℝ) (t η : ℝ) : Prop where
  «over» (i) : (V i).Over k F
  same (i) : (h i).Even (V i) (a i) t η
  other {i j} : j ≠ i → (h j).Even (V i) 0 t η

variable (Ω ι) [Fintype ι]

structure Variety where
  const : SubField Ω
  field : SubField Ω
  le : const ≤ field
  packings : const.HasPackings
  swaps : const.Swaps field
  height : ι → Height const field
  hull : Sys Ω → (ι → ℝ) → ℝ → ℝ
  hull_one {a Λ} : (∀ i, 0 < a i) → 0 ≤ Λ → hull 1 a Λ = min (∏ i, a i) Λ
  exists_pad {a ε} (s : Finset (Sys Ω × ℝ)) : (∀ i, 0 < a i) → 0 < ε → ∃ V κ, Height.IsBox height V a ε ε ∧ 0 < κ ∧
    ∀ p ∈ s, p.1.Over const field → 0 ≤ p.2 → |((∏ i, V i) * p.1).hull const (p.2 * κ) / κ - hull p.1 a p.2| ≤ ε
  absorbs {X a Λ ε} : X.Over const field → (∀ i, 0 < a i) → 0 ≤ Λ → 0 < ε → ∃ V t, (∀ i, 0 < t i) ∧ Height.IsBox height V t ε ε ∧
    hull (X * ∏ i, V i) a (Λ * ∏ i, t i) ≤ (1 + ε) * ∏ i, t i

end Term

section Slow
variable {I : Type*} (l : Filter I) [u : Unbounded l]

def slow : Filter (I → ℕ) where
  sets := {s | ∃ f : I → ℕ, Tendsto f l atTop ∧ ∀ k, (∀ n, 0 < k n) → Tendsto k l atTop → (∀ᶠ n in l, k n ≤ f n) → k ∈ s}
  univ_sets := u.out.imp fun _ h => ⟨h, by simp⟩
  sets_of_superset h s := h.imp fun _ h => ⟨h.1, fun k a b c => s (h.2 k a b c)⟩
  inter_sets := fun ⟨f, t, h⟩ ⟨f', t', h'⟩ => ⟨fun n => min (f n) (f' n),
    tendsto_atTop.2 fun b => by filter_upwards [t.eventually_ge_atTop b, t'.eventually_ge_atTop b] with _ using le_min,
    fun k a b c => ⟨h k a b (c.mono fun _ h => (le_min_iff.1 h).1), h' k a b (c.mono fun _ h => (le_min_iff.1 h).2)⟩⟩

end Slow

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι]

variable (Ω ι) in
structure Varieties where
  𝒰 : Ultrafilter I
  [unbounded : Unbounded (𝒰 : Filter I)]
  term (n) : Variety (Ω n) ι
  unit : I → ℝ
  unit_pos (n) : 0 < unit n

attribute [instance] Varieties.unbounded

@[simps] def Variety.family {Ω : Lin} [Tensor Ω] (V : Variety Ω ι) : Varieties (fun _ : ℕ => Ω) ι :=
  { 𝒰 := hyperfilter ℕ, term _ := V, unit _ := 1, unit_pos _ := one_pos }

namespace Varieties
variable (𝓕 : Varieties Ω ι) (X Y T : ∀ n, Sys (Ω n))

@[simps] def scale (k : I → ℕ) : Varieties Ω ι :=
  { 𝓕 with unit n := 𝓕.unit n * max (k n : ℝ) 1, unit_pos n := mul_pos (𝓕.unit_pos n) (by positivity) }

abbrev const (n) : SubField (Ω n) := (𝓕.term n).const
abbrev field (n) : SubField (Ω n) := (𝓕.term n).field
abbrev slow : Filter (I → ℕ) := Maass.slow (𝓕.𝒰 : Filter I)

def lim (f : I → ℝ) : ℝ := limUnder (𝓕.𝒰 : Filter I) f

def Over : Prop := ∀ᶠ n in 𝓕.𝒰, (X n).Over (𝓕.const n) (𝓕.field n)

def tilt (i : ι) (Λ : ℝ) : ℝ := 𝓕.lim fun n => ((𝓕.term n).height i).tilt (X n) (Λ * 𝓕.unit n) / 𝓕.unit n

def deg (i : ι) : ℝ := ⨆ Λ : ℕ, 𝓕.tilt X i Λ

structure Rational : Prop where
  «over» : 𝓕.Over X
  bdd (i) : BddAbove (Set.range fun Λ : ℕ => 𝓕.tilt X i Λ)

structure Even (a : ι → ℝ) : Prop where
  «over» : 𝓕.Over X
  even (i) : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).Even (X n) (a i * 𝓕.unit n) (ε * 𝓕.unit n) ε

def Box (a : ι → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ V, Height.IsBox (𝓕.term n).height V (fun i => a i * 𝓕.unit n) (ε * 𝓕.unit n) ε ∧ ∏ i, V i = X n

def hullIn (κ : I → ℝ) (Λ : ℝ) : ℝ := 𝓕.lim fun n => (X n).hull (𝓕.const n) (Λ * κ n) / κ n

def hullAt (a : ι → ℝ) (Λ : ℝ) : ℝ :=
  𝓕.lim fun n => (𝓕.term n).hull (X n) (fun i => a i * 𝓕.unit n) (Λ * 𝓕.unit n ^ Fintype.card ι) / 𝓕.unit n ^ Fintype.card ι

def hull (Λ : ℝ) : ℝ := ⨅ a : {a : ι → ℝ // ∀ i, 0 < a i}, 𝓕.hullAt X a Λ

def dim : ℝ := ⨆ Λ : ℕ, 𝓕.hull X Λ

def Absorbed (κ : I → ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ (V : _) (t : ι → ℝ), (∀ i, 0 < t i) ∧
  Height.IsBox (𝓕.term n).height V (fun i => t i * 𝓕.unit n) (ε * 𝓕.unit n) ε ∧
    (X n * ∏ i, V i).hull (𝓕.const n) (2 * (κ n * ∏ i, t i)) ≤ (X n * ∏ i, V i).hull (𝓕.const n) (κ n * ∏ i, t i) + ε * (κ n * ∏ i, t i)

structure IsPad (κ : I → ℝ) (a : ι → ℝ) : Prop where
  pos (i) : 0 < a i
  unit_pos (n) : 0 < κ n
  box : 𝓕.Box T a
  full : 𝓕.hullIn T κ (∏ i, a i) = ∏ i, a i
  absorbed : 𝓕.Absorbed T κ

def Covers : Prop := ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) ε (X n) (Y n)

def Incl : Prop := ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) ε (X n) (Y n)

end Varieties
end
end Maass
