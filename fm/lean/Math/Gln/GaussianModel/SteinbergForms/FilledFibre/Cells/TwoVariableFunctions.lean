import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.JetInvariance

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open scoped Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K n Γ G} {T T' : Set Site} {s t t' : ℝ} {Y Y' V V' : Set (Pt n)} {Z Z' W W' : Set G} {φ : L.Fun}

def Fixed (Y : Set (Pt n)) : Prop := ∀ᶠ s : Leaf.Stage in atTop, s.Fixes (· ∈ Y)

structure IsBoundedFunctional (T : Set Site) (Z : Set G) (Y : Set (Pt n)) (q : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K) : Prop where
  «on» {φ : L.Fun} : φ.On T → (q φ).On T
  deep {φ : L.Fun} {t : ℝ} : Low φ Z Y t → Deep t (q φ)

structure TestOn (k : Leaf.Stage) (Y : Set (Pt n)) {ι : σ → Type} (q : ∀ i, (Pt n → SteinbergRankThree.Half.Cl) → ι i → SteinbergRankThree.Half.Cl) : Prop extends IsTest k q where
  le : ∀ᶠ i in σ.𝒰, ∀ f, (∀ z ∈ Y, ‖f z‖₊ ≤ 1) → ∀ u, ‖q i f u‖₊ ≤ 1

theorem low_of_test {k : Leaf.Stage} (l : L.level ≤ k.2) (m : MeasurableSet Z) (h : ∀ q, TestOn k Y q → Deep t ((L.cut k.2 Z • L.read k q) φ)) : Low φ Z Y t := by
  obtain ⟨_, q, a, b⟩ := Fun.exists_denominatorInv (s := k) (fun _ : Unit => φ) (Y := Y) (w := fun _ => 1) m ⟨1, by simp⟩ l
  simpa using b φ (Submodule.subset_span ⟨(), rfl⟩) _ (negPower_pos t) fun j => deep_iff_power.1 (h _ ⟨(a j).1, by simpa using (a j).2⟩)

theorem isTest_cut_smul_read {k : Leaf.Stage} {q} (h : IsTest k q) (f : k.Fixes (· ∈ Y)) (l : L.level ≤ k.2) (m : MeasurableSet Z) (o : L.sites ⊆ T)
    (b : ∀ᶠ i in σ.𝒰, ∀ f, (∀ z ∈ Y, ‖f z‖₊ ≤ 1) → ∀ u, ‖q i f u‖₊ ≤ 1) : IsBoundedFunctional T Z Y (L.cut k.2 Z • L.read k q) :=
  ⟨fun a => (on_cut.mono (subset_union_left.trans o)).mul ((a.read ..).mono (union_subset .rfl o)), fun a => deep_iff_power.2 <|
    Fun.IsBoundedByPow.read (w := fun _ => 1) (Y := Y) (by simpa) m f (fixes_indicator f _) ⟨1, by simp⟩ l h (b.mono fun _ b f _ m => b f (by simpa using m))⟩

theorem Fixed.low (h : Fixed Y) (m : MeasurableSet Z) (o : L.sites ⊆ T) (k : ∀ q, IsBoundedFunctional T Z Y q → Deep t (q φ)) : Low φ Z Y t := by
  obtain ⟨s, f, l⟩ := (h.and L.eventually_level).exists
  exact low_of_test l m fun _ a => k _ (isTest_cut_smul_read a.1 f l m o a.le)

theorem IsBoundedFunctional.mono {q : L.Fun →ₗ[_] Bop K} (h : IsBoundedFunctional T Z Y q) (a : Z ∩ L.window ⊆ W) (b : Y ⊆ V) : IsBoundedFunctional T W V q :=
  ⟨h.on, fun k => h.deep (k.mono a b fun _ _ => le_rfl)⟩

variable (L L' T T') in
structure Pair where
  κ : Type
  [fintype : Fintype κ]
  fst : κ → L.Fun
  snd : κ → L'.Fun
  coef : κ → Bop K
  on_fst (k) : (fst k).On T
  on_snd (k) : (snd k).On T'
  disjoint : Disjoint T T'
  left : L.sites ⊆ T ∧ T.Countable
  right : L'.sites ⊆ T' ∧ T'.Countable

namespace Pair
attribute [instance] fintype
variable (Φ : Pair L L' T T') (q : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (q' : L'.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K)

abbrev swap : Pair L' L T' T := ⟨Φ.κ, Φ.snd, Φ.fst, Φ.coef, Φ.on_snd, Φ.on_fst, Φ.disjoint.symm, Φ.right, Φ.left⟩

def slice : L.Fun := ∑ k, op (q' (Φ.snd k) * Φ.coef k) • Φ.fst k

def HasValuationOnProduct (Z : Set G) (Y : Set (Pt n)) (Z' : Set G) (Y' : Set (Pt n)) (t : ℝ) : Prop :=
  ∀ ⦃q q'⦄, IsBoundedFunctional T Z Y q → IsBoundedFunctional T' Z' Y' q' → Deep t (q (Φ.slice q'))

theorem map_slice : q (Φ.slice q') = ∑ k, q (Φ.fst k) * (q' (Φ.snd k) * Φ.coef k) := by simp [slice, -op_mul]

variable {q q'}

theorem slice_swap (a : ∀ k, (q (Φ.fst k)).On T) (b : ∀ k, (q' (Φ.snd k)).On T') : q' (Φ.swap.slice q) = q (Φ.slice q') := by
  simp only [map_slice]; exact Fintype.sum_congr _ _ fun k => (((a k).commute (b k) Φ.disjoint).left_comm _).symm

theorem vanishes_of_low_slice (h : ∀ q', IsBoundedFunctional T' Z' Y' q' → Low (Φ.slice q') Z Y t) : Φ.HasValuationOnProduct Z Y Z' Y' t := fun _ _ a b => a.deep (h _ b)

structure Obeys (Y Y' : Set (Pt n)) (t t' : ℝ) : Prop where
  fst (k) : Low (Φ.fst k) univ Y t
  snd (k) : Low (Φ.snd k) univ Y' t'
  coef (k) : Deep 0 (Φ.coef k)

variable {Φ}

namespace HasValuationOnProduct
variable (h : Φ.HasValuationOnProduct Z Y Z' Y' s)
include h

theorem mono (a : W ⊆ Z) (b : V ⊆ Y) (a' : W' ⊆ Z') (b' : V' ⊆ Y') (l : t ≤ s := by linarith) : Φ.HasValuationOnProduct W V W' V' t :=
  fun _ _ x y => (h (x.mono (inter_subset_left.trans a) b) (y.mono (inter_subset_left.trans a') b')).mono l

protected theorem swap : Φ.swap.HasValuationOnProduct Z' Y' Z Y s := fun _ _ a b => (h b a).of_eq (Φ.slice_swap (b.on <| Φ.on_fst ·) (a.on <| Φ.on_snd ·)).symm

theorem low (f : Fixed Y) (m : MeasurableSet Z) (k : IsBoundedFunctional T' Z' Y' q') : Low (Φ.slice q') Z Y s := f.low m Φ.left.1 fun _ a => h a k

theorem low_of_rule (f : Fixed Y) (m : MeasurableSet Z) (f' : Fixed Y') (m' : MeasurableSet Z') (r : ∀ k, (q' (Φ.snd k)).On T')
    (o : ∀ k, Low (Φ.fst k) Z Y t) (d : ∀ k, Deep 0 (Φ.coef k)) (e : ∀ k, (Φ.snd k).Near V fun _ => pw (s - t))
    (H : ∀ φ : L'.Fun, φ.Near V (fun _ => pw s) → Low φ Z' Y' s → Deep t' (q' φ)) : Low (Φ.slice q') Z Y t' := f.low m Φ.left.1 fun q p => by
  rw [← Φ.slice_swap (p.on <| Φ.on_fst ·) r]
  refine H _ (.sum fun k _ => ((e k).smul _).mono .rfl fun _ _ => ?_) (h.swap.low f' m' p)
  grw [deep_iff_power.1 ((p.deep (o k)).mul (θ := t) (d k)), ← pw_add, add_sub_cancel]

end HasValuationOnProduct

end Pair
end SteinbergForms.Filling.Cells
