import Gln.GaussianModel.SteinbergForms.ConstantLabels.Defs

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois RankTwoForms SteinbergRankThree MeasureTheory
open scoped Pointwise ProbabilityTheory

variable {R Γ H : Type} [Ring R] [Group Γ] [MulAction Γ H] [MeasureSpace H] {Z₀ : Set H} {L L' K : Lin} [Ranked L] [Ranked L']

variable (Γ Z₀) in
structure RingLabel (rank : R → ℝ) where
  cut : Set H → R
  isCut : IsCut rank volume[|Z₀] cut
  move : Γ → R
  move_one : move 1 = 1
  move_cut (γ : Γ) {Z} : MeasurableSet Z → move γ * cut Z = cut (γ • Z) * move γ
  move_mul (γ δ : Γ) : move γ * move δ = move (γ * δ) * cut (δ⁻¹ • Z₀)

variable (L Γ Z₀) in
abbrev MapLabel := RingLabel Γ Z₀ fun a : L.Map Unit Unit => rk a.range

namespace RingLabel

def op {rank : R → ℝ} (𝓛 : RingLabel Γ Z₀ rank) : Set H ⊕ Γ → R := Sum.elim 𝓛.cut 𝓛.move

@[simps] def map {R' : Type} [Ring R'] {rank : R → ℝ} {rank' : R' → ℝ} (𝓛 : RingLabel Γ Z₀ rank) (f : R →+* R') (h : ∀ a, rank' (f a) = rank a) : RingLabel Γ Z₀ rank' where
  cut Z := f (𝓛.cut Z)
  isCut := ⟨by simp [𝓛.isCut.univ], fun a b => by simp [𝓛.isCut.inter a b], fun a b d => by simp [𝓛.isCut.union a b d], fun a => (h _).trans (𝓛.isCut.rank_eq a)⟩
  move γ := f (𝓛.move γ)
  move_one := by simp [move_one]
  move_cut γ _ m := by simp only [← map_mul, 𝓛.move_cut γ m]
  move_mul γ δ := by simp only [← map_mul, move_mul]

@[simps] def pmap (𝓛 : MapLabel Γ Z₀ L) {C : Class L} (φ : PartialRankEmbedding C L') (h : ∀ i, C.HasMap (𝓛.op i)) : MapLabel Γ Z₀ L' :=
  have c (Z) : C.HasMap (𝓛.cut Z) := h (.inl Z)
  have m (γ) : C.HasMap (𝓛.move γ) := h (.inr γ)
  have mul {a b : L.Map Unit Unit} (h : C.HasMap a) (k : C.HasMap b) : φ.onMap a * φ.onMap b = φ.onMap (a * b) := (φ.onMap_comp h k).symm
  { cut Z := φ.onMap (𝓛.cut Z)
    isCut := ⟨by simp [𝓛.isCut.univ], fun a b => by rw [mul (c _) (c _), 𝓛.isCut.inter a b], fun a b d => by simp [𝓛.isCut.union a b d, c],
      fun a => by rw [← 𝓛.isCut.rank_eq a, ← φ.rk_eq ((c _).image C.top), φ.map_image (c _) C.top, φ.map_top]⟩
    move γ := φ.onMap (𝓛.move γ)
    move_one := by simp [move_one]
    move_cut γ _ z := by simp only [mul, c, m, 𝓛.move_cut γ z]
    move_mul γ δ := by simp only [mul, c, m, move_mul] }

theorem graph_pmap (𝓛 : MapLabel Γ Z₀ L) {C : Class L} (φ : PartialRankEmbedding C L') (h i) : ((𝓛.pmap φ h).op i).graph = φ (𝓛.op i).graph := by
  rw [← φ.graph_onMap (h i)]; cases i <;> rfl

end RingLabel

variable [SteinbergRankThree.Datum] [Tensor K] [ValuedField K]

theorem divisible_zero_iff {a : Bop K} : Divisible 0 (Bop.val a) ↔ ‖a‖ ≤ 1 := Bop.norm_le_one_iff.symm

def RingLabel.toConst (𝓛 : MapLabel Γ Z₀ K) {S : Set Site} (c : S.Countable) (o : ∀ i, On S (𝓛.op i).graph) (d : ∀ i, Divisible 0 (𝓛.op i)) : ConstLabel K Γ Z₀ where
  sites := S
  countable := c
  cut Z := .mk (𝓛.cut Z) ⟨0, d (.inl Z)⟩
  isCut := ⟨Bop.ext 𝓛.isCut.univ, fun a b => Bop.ext (𝓛.isCut.inter a b), fun a b d => Bop.ext (𝓛.isCut.union a b d), 𝓛.isCut.rank_eq⟩
  on_cut Z := o (.inl Z)
  norm_cut Z := divisible_zero_iff.1 (d (.inl Z))
  move γ := .mk (𝓛.move γ) ⟨0, d (.inr γ)⟩
  on_move γ := o (.inr γ)
  norm_move γ := divisible_zero_iff.1 (d (.inr γ))
  move_one := Bop.ext 𝓛.move_one
  move_cut γ _ m := Bop.ext (𝓛.move_cut γ m)
  move_mul γ δ := Bop.ext (𝓛.move_mul γ δ)

namespace ConstLabel

variable (𝓛 : ConstLabel K Γ Z₀)

@[simps] def toRing : RingLabel Γ Z₀ (Bop.rank (K := K)) := { 𝓛 with }

@[simps sites] protected def perm (g : Equiv.Perm Site) : ConstLabel K Γ Z₀ where
  __ := 𝓛.toRing.map (MulSemiringAction.toRingHom _ _ g) (Bop.rank_perm g)
  sites := g '' 𝓛.sites
  countable := 𝓛.countable.image g
  on_cut Z := (𝓛.on_cut Z).perm g
  norm_cut Z := (Bop.norm_perm g _).trans_le (𝓛.norm_cut Z)
  on_move γ := (𝓛.on_move γ).perm g
  norm_move γ := (Bop.norm_perm g _).trans_le (𝓛.norm_move γ)

@[simp] theorem perm_cut (g Z) : (𝓛.perm g).cut Z = g • 𝓛.cut Z := rfl
@[simp] theorem perm_move (g γ) : (𝓛.perm g).move γ = g • 𝓛.move γ := rfl

variable {𝓛} in
theorem LiesOverSubfield.perm {k : SubField K} (h : 𝓛.LiesOverSubfield k) (g) : (𝓛.perm g).LiesOverSubfield k :=
  have {a : Bop K} (h : k (Bop.val a).graph) : k (Bop.val (g • a)).graph := by rw [Bop.val_perm, ← Hom.map_graph]; exact k.perm_mem g h
  ⟨fun Z => this (h.1 Z), fun γ => this (h.2 γ)⟩

end ConstLabel
end SteinbergForms
