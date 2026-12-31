import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorCalculus
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

@[ext] structure Wall (n : ℕ) where
  side : Fin 2
  form : Fin n → ℚ_[ℓ]
  ne_zero : form ≠ 0

@[simps] def Wall.coord (k : Fin 2) (i : Fin n) : Wall n := ⟨k, Pi.single i 1, by simp⟩

abbrev Divisor (n : ℕ) := Wall n →₀ ℝ

namespace Divisor

def deg : Divisor n →ₗ[ℝ] Fin 2 → ℝ := Finsupp.linearCombination ℝ fun l => Pi.single l.side 1

def Ample (D : Divisor n) : Prop := ∀ k, 0 < deg D k

def volume (D : Divisor n) : ℝ := (∏ k, max (deg D k) 0) ^ (n - 1)

def mono (l : Fin 2 → Fin n → Wall n) (e : Fin 2 → Fin n → ℝ≥0) : Divisor n := ∑ k, ∑ i, .single (l k i) (e k i)

end Divisor
open Divisor (Ample)

def lenIn (s t : ℝ) (a : Bop K) : ℝ := len (a.lattice ⊓ ball s) (ball t)

def _root_.RankTwoForms.Weight.full {P : Type} (w : Weight P) : Filter P :=
  .comk (w.prob · ≤ 0) (by simp) (fun _ h _ l => (w.prob_mono l).trans h) fun s h t k => (w.prob_union_le s t).trans (add_nonpos h k)

variable (n K) in
structure Forms where
  Pt : Type
  large : Filter Pt
  [countableInter : CountableInterFilter large]
  ord : Pt → Wall n → ℝ
  ord_coord : ∀ᶠ y in large, ∀ k, IsLeast (Set.range fun i => ord y (.coord k i)) 0
  forms : Divisor n → AddSubgroup (Pt → Bop K)
  forms_mono : Monotone forms
  const_mem (c : Bop K) : (fun _ => c) ∈ forms 0
  mul_mem {D E a b} : a ∈ forms D → b ∈ forms E → a * b ∈ forms (D + E)
  perm_mem {D a} (g : Equiv.Perm Site) : a ∈ forms D → g • a ∈ forms D
  exists_on {D a} : a ∈ forms D → ∃ S : Set Site, S.Countable ∧ ∀ y, (a y).On S
  bounded {D a} : a ∈ forms D → ∃ C : ℝ, ∀ᶠ y in large, ‖a y‖ ≤ (ℓ : ℝ) ^ (C + Finsupp.linearCombination ℝ (ord y) D)

attribute [instance] Forms.countableInter

namespace Forms
variable (Y : Forms n K)

def weight (y : Y.Pt) : Divisor n →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (Y.ord y)

structure Integral (D : Divisor n) (a : Y.Pt → Bop K) : Prop where
  mem : a ∈ Y.forms D
  le : ∀ᶠ y in Y.large, ‖a y‖ ≤ (ℓ : ℝ) ^ Y.weight y D

end Forms

def Off {P : Type} (S : Set Site) (a : P → Bop K) : Prop := ∀ y, (a y).On Sᶜ

variable (n K) in
structure Frames extends Forms n K where
  sites : Set Site
  countable : sites.Countable
  dim : Divisor n → ℕ
  act (D E : Divisor n) : (Pt → Bop K) → K.Map (Fin (dim D)) (Fin (dim E))
  act_add {D E a b} : a ∈ forms (E - D) → b ∈ forms (E - D) → Off sites a → Off sites b → act D E (a + b) = act D E a + act D E b
  act_mul {D E F a b} : a ∈ forms (F - E) → b ∈ forms (E - D) → Off sites a → Off sites b → act D F (a * b) = (act E F a).comp (act D E b)
  act_const (D) {c : Bop K} : c.On sitesᶜ → act D D (fun _ => c) = (diag _ (Bop.val c)).comp (act D D 1)
  act_perm {D E a} {g : Equiv.Perm Site} : a ∈ forms (E - D) → Off sites a → (∀ s ∈ sites, g s = s) → act D E (g • a) = (perm g).onMap (act D E a)
  act_le {D E a} : toForms.Integral (E - D) a → Off sites a → (act D E a).act (ball 0) ≤ ball 0
  unit : ℝ
  unit_pos : 0 < unit
  rk_frame (D) : rk (act D D 1).range = unit * Divisor.volume D

namespace Frames
variable (Y : Frames n K)

abbrev frame (D : Divisor n) : K.Sub (Fin (Y.dim D)) := (Y.act D D 1).range

def part (D E : Divisor n) : K.Sub (Fin (Y.dim D)) := (Y.act (D - E) D 1).range

structure List where
  metric : Fin 2 → Y.Pt → ℝ
  mean : Weight Y.Pt
  [isMean : mean.IsMean]
  full_le : mean.full ≤ Y.large
  height : Divisor n →ₗ[ℝ] ℝ
  height_eq (D) : ∀ᶠ y in mean.full, Y.weight y D + ∑ k, Divisor.deg D k * metric k y = height D
  value : (Y.Pt → Bop K) → Bop K
  jet (D E : Divisor n) : K.Map (Fin (Y.dim D)) (Fin (Y.dim E))

namespace List
variable {Y} (v : Y.List)
attribute [instance] isMean

def weight (y : Y.Pt) (D : Divisor n) : ℝ := Y.weight y D + ∑ k, Divisor.deg D k * v.metric k y

def lattice (D : Divisor n) : K.Mod (Fin (Y.dim D)) := sub (Y.frame D) ⊓ (v.jet D D).submodulePreimage (ball (-v.height D))

def length (s t : ℝ) (a : Y.Pt → Bop K) : ℝ := v.mean fun y => lenIn s t (a y)

structure Integral (D : Divisor n) (a : Y.Pt → Bop K) : Prop where
  mem : a ∈ Y.forms D
  le : ∀ᶠ y in Y.large, ‖a y‖ ≤ (ℓ : ℝ) ^ v.weight y D

def depth (D : Divisor n) (θ : ℝ) (a : Y.Pt → Bop K) : ℝ := v.length (-v.height D) (θ - v.height D) a

def Sections : Prop :=
  ∀ {J A ι : Type} [Fintype J] [Finite A] [Finite ι] {D : J → Divisor n} {F E : A → Divisor n} {X : ∀ j, K.Map ι (Fin (Y.dim (D j)))}
    {c : A → J → Y.Pt → Bop K} {θ : A → ℝ} {ε : ℝ} {S : Set Site}, 0 < ε → (∀ a, 0 < θ a) → S.Countable →
    (∀ j, (X j).act (ball 0) ≤ v.lattice (D j)) → (∀ a j, v.Integral (F a - D j) (c a j) ∧ Off Y.sites (c a j)) →
    ∃ s : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (s j) ∧ Off Y.sites (s j)) ∧ ∀ a,
      let B := (∑ j, (Y.act (D j) (F a) (c a j)).comp (X j)).act (ball 0)
      len B (twist (θ a) (v.lattice (F a))) ≤ rk (Y.frame (F a)) * v.depth (F a) (θ a) (∑ j, c a j * s j) + ε ∧
        ∀ M ≤ v.lattice (F a + E a), (∀ r, v.Integral (E a) r → Off (Y.sites ∪ S) r → (Y.act (F a) (F a + E a) r).act B ≤ M) →
          rk (Y.frame (E a)) * v.depth (F a) (θ a) (∑ j, c a j * s j) ≤ len M (twist (θ a) (v.lattice (F a + E a))) + ε

def Saturated : Prop :=
  ∀ {J : Type} [Fintype J] {D : J → Divisor n} {E : Divisor n} {ε : ℕ → ℝ} {p : ℕ → Y.Pt → Bop K} {q : ℕ → J → Y.Pt → Bop K}
    {c : ℕ → J → Y.Pt → Bop K} {f : ℕ → Y.Pt → Bop K} {S : Set Site} (𝒰 : Ultrafilter ℕ), Tendsto ε 𝒰 (𝓝 0) → S.Countable →
    (∀ k, v.Integral (ε k • E) (p k) ∧ Off S (p k)) → (∀ k j, v.Integral (D j + ε k • E) (q k j) ∧ Off S (q k j)) →
    Tendsto (fun k => v.length 0 1 (p k)) 𝒰 (𝓝 1) → (∀ i, ∃ F, f i ∈ Y.forms F ∧ ∀ j, c i j ∈ Y.forms F) →
    ∃ a : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (a j) ∧ Off S (a j)) ∧ ∀ i s t,
      Tendsto (fun k => v.length s t (∑ j, c i j * q k j - f i * p k)) 𝒰 (𝓝 (v.length s t (∑ j, c i j * a j - f i)))

end List

structure Vertex extends Y.List where
  value_add {D a b} : a ∈ Y.forms D → b ∈ Y.forms D → Off Y.sites a → Off Y.sites b → value (a + b) = value a + value b
  value_mul {D E a b} : a ∈ Y.forms D → b ∈ Y.forms E → Off Y.sites a → Off Y.sites b → value (a * b) = value a * value b
  value_const {c : Bop K} : c.On Y.sitesᶜ → value (fun _ => c) = c
  value_perm {D a} {g : Equiv.Perm Site} : a ∈ Y.forms D → Off Y.sites a → (∀ s ∈ Y.sites, g s = s) → value (g • a) = g • value a
  lenIn_value {D a} (s t) : a ∈ Y.forms D → Off Y.sites a → lenIn s t (value a) = toList.length s t a
  rank_value {D a} : a ∈ Y.forms D → Off Y.sites a → (value a).rank = mean fun y => (a y).rank
  len_jets {D a} (E s t) : a ∈ Y.forms D → Off Y.sites a →
    len ((diag _ (Bop.val (value a))).act (lat (jet E E).range) ⊓ ball s) (ball t) = rk (Y.frame E) * toList.length s t a
  on_jet (D E) : On Y.sites (jet D E).graph
  jet_act {D E a} (F) : a ∈ Y.forms (E - D) → Off Y.sites a → (jet E F).comp (Y.act D E a) = (diag _ (Bop.val (value a))).comp (jet D F)
  bounded (D) : toList.lattice D ≲ ball 0
  onto {D E} : Divisor.deg E ≤ Divisor.deg D → (jet D E).act (toList.lattice D) = twist (-height D) (lat (jet E E).range)
  into {D E} : Divisor.deg D ≤ Divisor.deg E → sub (Y.frame D) ⊓ (jet D E).submodulePreimage (ball (-height D)) = toList.lattice D
  range_le (D E) : (jet D E).range ≤ (jet E E).range
  maximum {D a} {t : ℝ} : a ∈ Y.forms D → (∀ s, toList.length s (t - height D) a ≤ 0) →
    ∀ᶠ y in Y.large, ‖a y‖ ≤ (ℓ : ℝ) ^ (toList.weight y D - t)

structure Vertex.Graded {Y : Frames n K} (v : Y.Vertex) (l : Fin 2 → Fin n → Wall n) : Prop where
  distrib (D) (s : Finset (Fin 2 → Fin n → ℝ≥0)) (e) :
    (s.sup fun f => Y.part D (.mono l f)) ⊓ Y.part D (.mono l e) = s.sup fun f => Y.part D (.mono l (f ⊔ e))
  saturated (D) (s : Finset (Fin 2 → Fin n → ℝ≥0)) :
    v.lattice D ⊓ sub (s.sup fun f => Y.part D (.mono l f)) = s.sup fun f => v.lattice D ⊓ sub (Y.part D (.mono l f))

end Frames

variable (n K) in
structure Fibre extends Frames n K where
  gauss : toFrames.Vertex
  gauss_metric : gauss.metric = 0
  gauss_height (k i) : gauss.height (.single (.coord k i) 1) = 0
  gauss_lattice (D) : gauss.lattice D = lat (toFrames.frame D)
  graded : gauss.Graded Wall.coord
  sections : gauss.Sections
  limit : gauss.Saturated

end SteinbergForms.Filling
