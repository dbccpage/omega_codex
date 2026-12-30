import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Defs
import Mathlib.Analysis.Convex.Cone.Extension

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Lam Set Filter MeasureTheory

variable [Datum] {P Λ H P' Λ' H' : Type} [Leaf P] [Group Λ] [MulAction Λ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Λ H]
  [Leaf P'] [Group Λ'] [MulAction Λ' P'] [TopologicalSpace H'] [MeasureSpace H'] [MulAction Λ' H'] {A : Set (H × P)}
  {B : (H → P → ℝ) → Line P Λ H → Line P Λ H → ℝ} {δ ε a b c a' b' c' : H → P → ℝ} {μ ν : Line P Λ H} {α : Type*} {p : Polarisation P Λ}

omit [Datum] [Leaf P] [TopologicalSpace H] [MeasureSpace H] in
theorem NormLe.add {L L' C C'} (h : NormLe A L C) (k : NormLe A L' C') : NormLe A (L + L') (C + C') := fun φ M p l =>
  (abs_add_le ..).trans ((add_le_add (h φ M p l) (k φ M p l)).trans_eq (add_mul ..).symm)

omit [Datum] [Leaf P] [TopologicalSpace H] [MeasureSpace H] in
theorem NormLe.neg {L C} (h : NormLe A L C) : NormLe A (-L) C := by simpa [NormLe] using h

variable (P Λ H) in
def verticalGroup : AddSubgroup (H → P → ℝ) := ⟨⟨⟨{δ | IsVertical Λ δ}, IsVertical.add⟩, IsVertical.zero⟩, IsVertical.neg⟩

theorem exists_nefFor_sub [IsLamination P Λ H] [Finite α] {μ : α → Line P Λ H} (t : ∀ c, (μ c).Tame p) :
    ∃ ξ : Line P Λ H, ξ.NefFor p ∧ ∀ c, (ξ - μ c).NefFor p :=
  let ⟨ξ, a, b⟩ := exists_nef_add fun c => (t c).neg
  ⟨ξ, ⟨a.1, tame_of_mem_powers a⟩, fun c => ⟨sub_eq_add_neg ξ _ ▸ b c, (tame_of_mem_powers a).sub (t c)⟩⟩

namespace IsTopForm
variable (h : IsTopForm p A B)
include h

def hom (m : μ.Tame p) (n : ν.Tame p) : verticalGroup P Λ H →+ ℝ := .mk' (B · μ ν) fun a b => h.add a.2 b.2 m n

theorem sub (d : IsVertical Λ δ) (e : IsVertical Λ ε) (m : μ.Tame p) (n : ν.Tame p) : B (δ - ε) μ ν = B δ μ ν - B ε μ ν :=
  (h.hom m n).map_sub ⟨δ, d⟩ ⟨ε, e⟩

theorem sub_line {μ'} (d : IsVertical Λ δ) (m : μ.Tame p) (m' : Line.Tame μ' p) (n : ν.Tame p) : B δ (μ - μ') ν = B δ μ ν - B δ μ' ν := by
  rw [eq_sub_iff_add_eq, ← h.add_line d (m.sub m') m' n, sub_add_cancel]

theorem congr (d : IsVertical Λ δ) (e : IsVertical Λ ε) (k : ∀ p ∈ A, δ p.1 p.2 = ε p.1 p.2) (m : μ.Tame p) (n : ν.Tame p) :
    B δ μ ν = B ε μ ν := by
  have a := h.support (δ := δ - δ ⊓ ε) (d.sub (d.inf e)) (by simp) (fun p q => by simp [k p q]) m n
  have b := h.support (δ := ε - δ ⊓ ε) (e.sub (d.inf e)) (by simp) (fun p q => by simp [k p q]) m n
  rw [h.sub (ε := δ ⊓ ε) ‹_› (d.inf e) m n] at a b; linarith

theorem mono (d : IsVertical Λ δ) (e : IsVertical Λ ε) (k : ∀ p ∈ A, δ p.1 p.2 ≤ ε p.1 p.2) (m : μ.NefFor p) (n : ν.NefFor p) : B δ μ ν ≤ B ε μ ν := by
  rw [h.congr (ε := δ ⊓ ε) d (d.inf e) (fun p q => by simp [k p q]) m.tame n.tame, ← sub_nonneg, ← h.sub (ε := δ ⊓ ε) e (d.inf e) m.tame n.tame]
  exact h.nonneg (e.sub (d.inf e)) (by simp) m n

theorem sum_le (m : μ.NefFor p) (n : ν.NefFor p) (s : Finset α) (c : α → ℝ) (δ : α → verticalGroup P Λ H) {M}
    (k : ∀ p ∈ A, ∑ j ∈ s, c j * (δ j).1 p.1 p.2 ≤ M) [IsLamination P Λ H] : ∑ j ∈ s, c j * B (δ j) μ ν ≤ B 1 μ ν * M := by
  choose b l using fun j => IsVertical.exists_le (δ j).2
  have r (N : ℕ) (x : α → ℝ) : |∑ j ∈ s, ⌊N * c j⌋ * x j - N * ∑ j ∈ s, c j * x j| ≤ ∑ j ∈ s, |x j| := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_assoc, ← sub_mul, abs_mul, abs_sub_comm, Int.self_sub_floor, Int.abs_fract]
    exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
  by_contra! w
  obtain ⟨N, q⟩ := exists_lt_nsmul (sub_pos.2 w) (∑ j ∈ s, |B (δ j) μ ν| + (∑ j ∈ s, (b j : ℝ) + 1) * B 1 μ ν)
  let o : verticalGroup P Λ H := ⟨1, .one⟩
  have v : h.hom m.tame n.tame (∑ j ∈ s, ⌊N * c j⌋ • δ j) ≤ h.hom m.tame n.tame (⌈N * M + ∑ j ∈ s, (b j : ℝ)⌉ • o) := by
    refine h.mono (Subtype.prop _) (Subtype.prop _) (fun p i => ?_) m n
    have := (le_of_abs_le (r N fun j => (δ j).1 p.1 p.2)).trans (Finset.sum_le_sum fun j _ => l j _ _)
    simpa [o] using (sub_le_iff_le_add'.1 this).trans (le_trans (by grw [k p i]) (Int.le_ceil (N * M + ∑ j ∈ s, (b j : ℝ))))
  simp only [map_sum, map_zsmul, zsmul_eq_mul] at v
  replace v := v.trans (mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le (h.nonneg (δ := 1) .one zero_le_one m n))
  simp only [hom, AddMonoidHom.mk'_apply, nsmul_eq_mul, o] at v q
  linarith [neg_le_of_abs_le (r N fun j => B (δ j) μ ν)]

variable [IsLamination P Λ H]

theorem exists_linear_of_nef (m : μ.NefFor p) (n : ν.NefFor p) : ∃ L, NormLe A L (B 1 μ ν) ∧ ∀ δ, IsVertical Λ δ → L δ = B δ μ ν := by
  let E : Submodule ℝ (H → P → ℝ) :=
    { carrier := {φ | ∃ M, ∀ p ∈ A, |φ p.1 p.2| ≤ M}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨M, a⟩ ⟨N, b⟩ => ⟨M + N, fun p i => (abs_add_le ..).trans (add_le_add (a p i) (b p i))⟩
      smul_mem' c _ := fun ⟨M, a⟩ => ⟨|c| * M, fun p i => (abs_mul ..).trans_le (by grw [a p i])⟩ }
  let T := Finsupp.linearCombination ℝ fun δ : verticalGroup P Λ H => (⟨δ, let ⟨M, l⟩ := IsVertical.exists_le δ.2; ⟨M, fun _ _ => l ..⟩⟩ : E)
  let F := Finsupp.linearCombination ℝ fun δ : verticalGroup P Λ H => B δ μ ν
  have pos (x) (k : ∀ p ∈ A, 0 ≤ (T x).1 p.1 p.2) : 0 ≤ F x := by
    simpa [F, Finsupp.linearCombination_apply, Finsupp.sum] using h.sum_le m n x.support (-x ·) id (M := 0) fun p i => by
      simpa [T, Finsupp.linearCombination_apply, Finsupp.sum] using k p i
  have := Module.Free.of_divisionRing ℝ T.range
  obtain ⟨S, e⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have e (y) : T (S y) = y := congrArg Subtype.val (LinearMap.congr_fun e y)
  let o := Finsupp.single (⟨1, .one⟩ : verticalGroup P Λ H) (1 : ℝ)
  let C : PointedCone ℝ E := ⟨⟨⟨{φ | ∀ p ∈ A, 0 ≤ φ.1 p.1 p.2}, fun a b p i => add_nonneg (a p i) (b p i)⟩, fun _ _ => le_rfl⟩,
    fun c _ a p i => mul_nonneg c.2 (a p i)⟩
  obtain ⟨L, x, y⟩ := riesz_extension C ⟨T.range, F ∘ₗ S⟩ (fun x k => pos _ (by rwa [e])) fun ⟨φ, M, l⟩ =>
    ⟨⟨_, M • o, rfl⟩, fun p i => by simpa [T, o, neg_le_iff_add_nonneg'] using neg_le_of_abs_le (l p i)⟩
  obtain ⟨L', rfl⟩ := L.exists_extend
  have k (δ) (d : IsVertical Λ δ) : L' δ = B δ μ ν := by
    suffices ∀ u, L' (T u) = F u by simpa [T, F] using this (.single ⟨δ, d⟩ 1)
    refine fun u => (x ⟨_, u, rfl⟩).trans (le_antisymm ?_ ?_) <;> refine sub_nonneg.1 ((pos _ ?_).trans_eq (map_sub F ..)) <;> simp [e]
  refine ⟨L', fun φ M _ l => ?_, k⟩
  have b (φ) (l : ∀ p ∈ A, |φ p.1 p.2| ≤ M) : L' φ ≤ B 1 μ ν * M := by
    simpa [T, o, k 1 .one, mul_comm] using y (M • T o - ⟨φ, M, l⟩) fun p i => by simpa [T, o] using le_of_abs_le (l p i)
  exact abs_le'.2 ⟨b φ l, by simpa using b (-φ) (by simpa using l)⟩

theorem exists_linear_of_sub {ξ : Line P Λ H} (x : ξ.NefFor p) (m : (ξ - μ).NefFor p) (n : (ξ - ν).NefFor p) :
    ∃ L, NormLe A L (B 1 (ξ + (ξ - μ)) (ξ + (ξ - ν))) ∧ ∀ δ, IsVertical Λ δ → L δ = B δ μ ν := by
  obtain ⟨μ, rfl⟩ : ∃ μ', μ = ξ - μ' := ⟨ξ - μ, by simp⟩
  obtain ⟨ν, rfl⟩ : ∃ ν', ν = ξ - ν' := ⟨ξ - ν, by simp⟩
  simp only [sub_sub_cancel] at *
  choose L l k using fun μ ν => h.exists_linear_of_nef (μ := μ) (ν := ν)
  have X := x.tame; have M := m.tame; have N := n.tame
  refine ⟨L _ _ x x + -L _ _ n x + (-L _ _ x m + L _ _ n m), ?_, fun δ d => ?_⟩
  · have d : IsVertical Λ (1 : H → P → ℝ) := .one
    rw [h.add_line d X M (X.add N), h.comm d X (X.add N), h.comm d M (X.add N), h.add_line d X N X, h.add_line d X N M]
    exact ((l _ _ x x).add (l _ _ n x).neg).add ((l _ _ x m).neg.add (l _ _ n m))
  · rw [h.sub_line d X M (X.sub N), h.comm d X (X.sub N), h.comm d M (X.sub N), h.sub_line d X N X, h.sub_line d X N M]
    simp only [LinearMap.add_apply, LinearMap.neg_apply, k _ _ _ _ δ d]; ring

theorem exists_linear (m : μ.Tame p) (n : ν.Tame p) : ∃ L C, NormLe A L C ∧ ∀ δ, IsVertical Λ δ → L δ = B δ μ ν :=
  let ⟨_, x, k⟩ := exists_nefFor_sub (p := p) (μ := ![μ, ν]) (Fin.forall_fin_two.2 ⟨m, n⟩)
  (h.exists_linear_of_sub x (k 0) (k 1)).imp fun _ k => ⟨_, k⟩

theorem eq_zero (d : IsVertical Λ δ) (e : IsVertical Λ ε) (x : 0 ≤ δ) (y : 0 ≤ ε) (k : ∀ p ∈ A, 0 < δ p.1 p.2 → ε p.1 p.2 = 0) (n : ν.Tame p) :
    B δ (vert Λ ε) ν = 0 := by
  have z (p) (i : p ∈ A) : δ p.1 p.2 ⊓ ε p.1 p.2 = 0 := by
    have : 0 ≤ δ p.1 p.2 ∧ 0 ≤ ε p.1 p.2 := ⟨x .., y ..⟩
    grind
  have d' : IsVertical Λ (δ - δ ⊓ ε) := d.sub (d.inf e)
  have e' : IsVertical Λ (ε - δ ⊓ ε) := e.sub (d.inf e)
  rw [h.congr d d' (fun p i => by simp [z p i]) (tame_vert ..) n, h.swap d' e n, h.congr e e' (fun p i => by simp [z p i]) (tame_vert ..) n]
  exact h.trivial e' (by simp) (d'.trivialOn p fun q l => by simp only [mem_ofPred_eq, Pi.sub_apply, Pi.inf_apply] at l ⊢; grind) n

theorem congr_right (d : IsVertical Λ δ) (x : 0 ≤ δ) (u : IsVertical Λ a) (v : IsVertical Λ b)
    (k : ∀ p ∈ A, 0 < δ p.1 p.2 → a p.1 p.2 = b p.1 p.2) (n : ν.Tame p) : B δ (vert Λ a) ν = B δ (vert Λ b) ν := by
  have w : IsVertical Λ (a ⊓ b) := u.inf v
  have s := h.eq_zero (ε := a - a ⊓ b) d (u.sub w) x (by simp) (fun p i l => by simp [k p i l]) n
  have t := h.eq_zero (ε := b - a ⊓ b) d (v.sub w) x (by simp) (fun p i l => by simp [k p i l]) n
  erw [vert_sub ‹_› w, h.sub_line d (tame_vert ..) (tame_vert ..) n] at s t; linarith

theorem congr₂ (d : IsVertical Λ δ) (x : 0 ≤ δ) (u : IsVertical Λ a) (u' : IsVertical Λ a') (v : IsVertical Λ b) (v' : IsVertical Λ b')
    (k : ∀ p ∈ A, 0 < δ p.1 p.2 → a p.1 p.2 = a' p.1 p.2 ∧ b p.1 p.2 = b' p.1 p.2) :
    B δ (vert Λ a) (vert Λ b) = B δ (vert Λ a') (vert Λ b') := by
  rw [h.congr_right d x u u' (fun p i l => (k p i l).1) (tame_vert ..), h.comm d (tame_vert ..) (tame_vert ..),
    h.congr_right d x v v' (fun p i l => (k p i l).2) (tame_vert ..), h.comm d (tame_vert ..) (tame_vert ..)]

theorem eq_cornerForm {a X : Fin 3 → H → P → ℝ} (u : ∀ k, IsVertical Λ (a k)) (v : ∀ k, IsVertical Λ (X k)) (x : ∀ k, 0 ≤ a k)
    (k : ∀ p ∈ A, (∀ k, 0 < a k p.1 p.2) → ∀ k, a k p.1 p.2 = X k p.1 p.2) :
    B (a 0) (vert Λ (a 1)) (vert Λ (a 2)) = cornerForm B (X 0) (X 1) (X 2) (a 0 ⊓ a 1 ⊓ a 2) := by
  set δ := a 0 ⊓ a 1 ⊓ a 2
  have d : IsVertical Λ δ := ((u 0).inf (u 1)).inf (u 2)
  have y : 0 ≤ δ := by simp [δ, x]
  have l (k) : 0 ≤ a k - δ := sub_nonneg.2 fun g z => by fin_cases k <;> simp [δ]
  have w (k) : IsVertical Λ (a k - δ) := (u k).sub d
  have w' (k) : IsVertical Λ (X k - X 0 ⊓ X 1 ⊓ X 2) := (v k).sub (((v 0).inf (v 1)).inf (v 2))
  replace k (p) (i : p ∈ A) (l : 0 < δ p.1 p.2) := k p i (by simpa [δ, Fin.forall_fin_succ, and_assoc] using l)
  have z := h.trivial₂ (w 0) (w 1) (l 0) (l 1) ((w 2).trivialOn p fun q (l : _ ∧ _) => by simp only [δ, Pi.sub_apply, Pi.inf_apply] at *; grind)
  have r {ε ν} (e : IsVertical Λ ε) (n : Line.Tame ν p) (k) : B ε (vert Λ (a k - δ)) ν = B ε (vert Λ (a k)) ν - B δ (vert Λ ε) ν := by
    rw [h.swap e (w k) n, h.sub (u k) d (tame_vert ..) n, h.swap e (u k) n]
  rw [h.comm (w 0) (tame_vert ..) (tame_vert ..), r (w 0) (tame_vert ..), h.comm (w 0) (tame_vert ..) (tame_vert ..), r (w 0) (tame_vert ..),
    h.sub (u 0) d (tame_vert ..) (tame_vert ..)] at z
  rw [cornerForm, ← h.congr₂ d y (u 1) (v 1) (u 2) (v 2), ← h.congr₂ d y (w 0) (w' 0) (u 2) (v 2), ← h.congr₂ d y (w 0) (w' 0) (w 1) (w' 1)]
  · linarith
  all_goals exact fun p i l => by simp [δ, k p i l]

theorem map [IsLamination P' Λ' H'] [LeafAction P' Λ'] (f : Map P Λ H P' Λ' H') {p' : Polarisation P' Λ'} (t : (f.line (p'.line H')).Tame p) :
    IsTopForm p' univ fun δ μ ν => B (fun g z => δ (f.base g) (f.leaf z)) (f.line μ) (f.line ν) where
  swap d e n := by rw [f.line_vert d, f.line_vert e, h.swap (f.isVertical d) (f.isVertical e) (f.tame t n)]
  comm d m n := h.comm (f.isVertical d) (f.tame t m) (f.tame t n)
  add d e m n := h.add (f.isVertical d) (f.isVertical e) (f.tame t m) (f.tame t n)
  add_line d m m' n := by rw [map_add, h.add_line (f.isVertical d) (f.tame t m) (f.tame t m') (f.tame t n)]
  nonneg d x m n := h.nonneg (f.isVertical d) (fun _ _ => x ..) ⟨f.nef m.1, f.tame t m.2⟩ ⟨f.nef n.1, f.tame t n.2⟩
  support d x k m n := h.support (f.isVertical d) (fun _ _ => x ..) (fun p _ => k (f.pt p) ⟨⟩) (f.tame t m) (f.tame t n)
  trivial d x k n := h.trivial (f.isVertical d) (fun _ _ => x ..) (f.trivialOn t k) (f.tame t n)
  trivial₂ d e x y k := by
    rw [f.line_vert e]; exact h.trivial₂ (f.isVertical d) (f.isVertical e) (fun _ _ => x ..) (fun _ _ => y ..) (f.trivialOn t k)

end IsTopForm

end SteinbergRankThree.Bundles
