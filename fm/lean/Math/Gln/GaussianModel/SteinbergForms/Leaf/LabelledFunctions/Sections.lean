import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Bounds

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms Filter MeasureTheory MulOpposite Labelled
open SteinbergRankThree (Bop AdicField ordOp scalarOp)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {φ ψ : L.Fun} {Z Z' : Set G} {Y V : Set (Pt n)} {v w : Pt n → ℝ≥0} {s t : Stage}
  {c x : Bop K} {θ θ' : ℝ} {α : Type*}

namespace Fun

def Invariant (φ : L.Fun) (Y : Set (Pt n)) (w : Pt n → ℝ≥0) : Prop := ∀ γ, (L.act γ φ - φ).IsBoundedByPow (L.toG γ • L.window) (Y ∩ L.toSL γ • Y) w

def Near (φ : L.Fun) (Y : Set (Pt n)) (w : Pt n → ℝ≥0) : Prop := ∃ χ : L.Fun, χ.Analytic Y ∧ (φ - χ).IsBoundedByPow .univ Y w

structure IsSection [NeZero n] (φ : L.Fun) (Y : Set (Pt n)) (θ : ℝ) : Prop where
  near : ∀ Ω ⊆ Y, Affinoid Ω → φ.Near Ω fun _ => pw θ
  invariant : φ.Invariant Y fun _ => pw θ

theorem Analytic.near (h : φ.Analytic Y) : φ.Near Y w := ⟨φ, h, sub_self φ ▸ .zero⟩
theorem IsBoundedByPow.near (h : φ.IsBoundedByPow .univ Y w) : φ.Near Y w := ⟨0, .zero, by simpa⟩

namespace Near
theorem zero : (0 : L.Fun).Near Y w := IsBoundedByPow.zero.near
theorem mono (h : φ.Near Y v) (a : V ⊆ Y) (b : ∀ z ∈ V, v z ≤ w z) : φ.Near V w := h.imp fun _ h => ⟨h.1.subset a, h.2.mono (by simp) a b⟩
theorem add (h : φ.Near Y w) (k : ψ.Near Y w) : (φ + ψ).Near Y w := let ⟨⟨a, h⟩, b, k⟩ := And.intro h k; ⟨_, h.1.add k.1, sub_add_sub_comm φ a ψ b ▸ h.2.add k.2⟩
theorem sub (h : φ.Near Y w) (k : ψ.Near Y w) : (φ - ψ).Near Y w := let ⟨⟨a, h⟩, b, k⟩ := And.intro h k; ⟨_, h.1.sub k.1, sub_sub_sub_comm φ a ψ b ▸ h.2.sub k.2⟩
theorem sum {t : Finset α} {φ : α → L.Fun} (h : ∀ j ∈ t, (φ j).Near Y w) : (∑ j ∈ t, φ j).Near Y w := t.sum_induction φ (·.Near Y w) (fun _ _ => add) zero h
theorem smul (h : φ.Near Y w) (x : Bop K) : (op x • φ).Near Y (‖x‖₊ * w ·) := h.elim fun _ h => ⟨_, h.1.smul x, by simpa only [smul_sub] using h.2.smul x⟩
theorem left (h : φ.Near Y w) (o : c.On L.sitesᶜ) : (L.left c φ).Near Y (‖c‖₊ * w ·) := h.elim fun _ h => ⟨_, h.1.left o, by simpa using h.2.left o⟩
theorem only (h : φ.Near Y w) (m : MeasurableSet Z) : (L.only Z φ).Near Y w := h.elim fun _ h => ⟨_, h.1.only m, by simpa using h.2.only m⟩
theorem act (h : φ.Near Y w) (γ) : (L.act γ φ).Near (L.toSL γ • Y) fun z => w ((L.toSL γ)⁻¹ • z) := h.elim fun _ h => ⟨_, h.1.act γ, by simpa using h.2.act γ⟩
end Near

namespace Invariant
theorem zero : (0 : L.Fun).Invariant Y w := fun _ => by simpa using IsBoundedByPow.zero
theorem mono (h : φ.Invariant Y v) (a : V ⊆ Y) (b : ∀ z ∈ V, v z ≤ w z) : φ.Invariant V w := fun γ => (h γ).mono (by simp) (by gcongr) fun z m => b z m.1
theorem add (h : φ.Invariant Y w) (k : ψ.Invariant Y w) : (φ + ψ).Invariant Y w := fun γ => by rw [map_add, ← sub_add_sub_comm]; exact (h γ).add (k γ)
theorem sub (h : φ.Invariant Y w) (k : ψ.Invariant Y w) : (φ - ψ).Invariant Y w := fun γ => by rw [map_sub, sub_sub_sub_comm]; exact (h γ).sub (k γ)
theorem smul (h : φ.Invariant Y w) (x : Bop K) : (op x • φ).Invariant Y (‖x‖₊ * w ·) := fun γ => by simpa [smul_sub] using (h γ).smul x
theorem left (h : φ.Invariant Y w) (o : c.On L.sitesᶜ) : (L.left c φ).Invariant Y (‖c‖₊ * w ·) := fun γ => by
  rw [← Module.End.mul_apply, ← (commute_left_act o γ).eq]; simpa using (h γ).left o
end Invariant

namespace IsSection
variable [NeZero n]
theorem zero : (0 : L.Fun).IsSection Y θ := ⟨fun _ _ _ => .zero, .zero⟩
theorem mono (h : φ.IsSection Y θ) (a : V ⊆ Y) (b : θ' ≤ θ) : φ.IsSection V θ' :=
  ⟨fun Ω l k => (h.1 Ω (l.trans a) k).mono subset_rfl (by simp [b]), h.2.mono a (by simp [b])⟩
theorem add (h : φ.IsSection Y θ) (k : ψ.IsSection Y θ) : (φ + ψ).IsSection Y θ := ⟨fun Ω l a => (h.1 Ω l a).add (k.1 Ω l a), h.2.add k.2⟩
theorem sub (h : φ.IsSection Y θ) (k : ψ.IsSection Y θ) : (φ - ψ).IsSection Y θ := ⟨fun Ω l a => (h.1 Ω l a).sub (k.1 Ω l a), h.2.sub k.2⟩
theorem sum {t : Finset α} {φ : α → L.Fun} (h : ∀ j ∈ t, (φ j).IsSection Y θ) : (∑ j ∈ t, φ j).IsSection Y θ := t.sum_induction φ (·.IsSection Y θ) (fun _ _ => add) zero h

private theorem mul_pw_le {r : ℝ≥0} (k : r ≤ pw (θ' - θ)) : r * pw θ ≤ pw θ' := by grw [k, ← pw_add, sub_add_cancel]

theorem smul (h : φ.IsSection Y θ) (k : ‖x‖₊ ≤ pw (θ' - θ)) : (op x • φ).IsSection Y θ' :=
  ⟨fun Ω l a => ((h.1 Ω l a).smul x).mono subset_rfl fun _ _ => mul_pw_le k, (h.2.smul x).mono subset_rfl fun _ _ => mul_pw_le k⟩
theorem left (h : φ.IsSection Y θ) (o : c.On L.sitesᶜ) (k : ‖c‖₊ ≤ pw (θ' - θ)) : (L.left c φ).IsSection Y θ' :=
  ⟨fun Ω l a => ((h.1 Ω l a).left o).mono subset_rfl fun _ _ => mul_pw_le k, (h.2.left o).mono subset_rfl fun _ _ => mul_pw_le k⟩
end IsSection

end Fun
end SteinbergForms.Leaf.Setting
