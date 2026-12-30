import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.RegularObjects

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Shear

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D]

namespace Twists
variable {σ : Stability D} {J : Type} {β ρ ρ' : ℝ} {size : ℝ → ℕ} (W : Twists σ J β size) {M Y Q : D}
  (y : Y ⟶ (W.T W.first).obj M) (q : (W.T W.last).obj M ⟶ Q)

theorem exists_built_round (h : ∀ s ∈ W.sec W.first W.last, (σ.rankFn 0).r (y ≫ s.app M ≫ q) ≤ ρ) (l : ρ < ρ') : ∃ B : W.Good M,
    (∃ x ∈ W.sec W.first W.last, ∃ (K : D) (k : K ⟶ Y), IsTri k (y ≫ x.app M ≫ q) ∧
      ∃ θ < π / 2, ∀ C : W.Good M, B ≤ C ↔ σ.loι θ K ≫ k ≫ y ≫ (W.T W.first).map C.p = 0) ∧
    (σ.rankFn 0).r (y ≫ (W.T W.first).map B.p) ≤ ρ' ∧ (σ.rankFn 0).r ((W.T W.last).map B.ι ≫ q) ≤ ρ' := by
  have pos := sub_pos.2 l
  obtain ⟨w, hw, small⟩ : ∃ w ∈ Ioc (0 : ℝ) 1, w * (σ.mass Y + σ.mass Q) ≤ ρ' - ρ := by
    obtain ⟨w, p, l⟩ := exists_pos_mul_lt pos (σ.mass Y + σ.mass Q)
    exact ⟨min w 1, ⟨by positivity, inf_le_right⟩, by nlinarith [min_le_left w 1, σ.mass_nonneg Y, σ.mass_nonneg Q]⟩
  obtain ⟨s, mem, gen⟩ := W.gen W.last hw.1
  obtain ⟨ε, p, tiny⟩ := exists_pos_mul_lt pos (size w : ℝ)
  let φ (s : W.sec W.first W.last) := (σ.rankFn 0).r (y ≫ s.1.app M ≫ q)
  obtain ⟨⟨x, m⟩, best⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ s, φ s) p)
  obtain ⟨K, k, t⟩ := IsTri.cocone (y ≫ x.app M ≫ q)
  obtain ⟨Z, c, t'⟩ := IsTri.cone (y ≫ x.app M ≫ q)
  have near i : (σ.rankFn 0).r (k ≫ (y ≫ (s i).app M ≫ q) ≫ c) ≤ ε := by
    have := r_pencil (σ.rankFn 0) W.divisible (s := y ≫ (s i).app M ≫ q) (R := ⨆ s, φ s) t t'.zero fun n =>
      le_ciSup_of_le (f := φ) ⟨ρ, forall_mem_range.2 fun s => h _ s.2⟩ ⟨s i + n • x, add_mem (mem i) (zsmul_mem m n)⟩ (by simp [φ])
    simp only [φ] at best this; linarith
  let i := σ.loι (π / 2 - w) K
  let e : (W.T W.first).obj (σ.lo (π / 2 - w) K) ≅ σ.lo (π / 2 - w) K := W.unit.app _
  obtain ⟨f, hf⟩ := (W.T W.first).map_surjective (e.hom ≫ i ≫ k ≫ y)
  obtain ⟨_, _, o⟩ := IsTri.cone f
  obtain ⟨B, -, least, -, -, -, last⟩ := W.exists_closure o (σ.below_lo (π / 2 - w) K |>.mono (by linarith [hw.1]))
  have le (C : W.Good M) : B ≤ C ↔ i ≫ k ≫ y ≫ (W.T W.first).map C.p = 0 := by
    rw [least, ← (W.T W.first).map_eq_zero_iff]; simp [hf]
  refine ⟨B, ⟨x, m, K, k, t, _, sub_lt_self _ hw.1, le⟩, ?_, ?_⟩
  · have := hw.1
    grw [r_le_left _ t, h x m, r_le_left _ (σ.isTri (π / 2 - w) K), (le B).1 le_rfl, (σ.rankFn 0).zero, (σ.rankFn 0).le_tgt,
      dim_le_of_above (σ.above_hi ..) hw, σ.mass_hi_le, σ.isNorm.le₁ t.isExt]
    linarith
  · grw [last, r_le_right _ t', h x m, r_le_sum_left (fun q => gen q (σ.below_lo ..)), Finset.sum_le_sum (g := fun _ => ε)]
    · simp; linarith
    intro j _
    refine le_trans (le_trans (le_of_eq ?_) ((σ.rankFn 0).right (e.hom ≫ i) _)) (near j)
    simp only [Category.assoc, ← NatTrans.naturality_assoc, hf]

theorem exists_round (h : ∀ s ∈ W.sec W.first W.last, (σ.rankFn 0).r (y ≫ s.app M ≫ q) ≤ ρ) (l : ρ < ρ') (C : W.Good M) : ∃ B ≤ C,
    (σ.rankFn 0).r (y ≫ (W.T W.first).map B.p) ≤ (σ.rankFn 0).r (y ≫ (W.T W.first).map C.p) + ρ' ∧
      (σ.rankFn 0).r ((W.T W.last).map B.ι ≫ q) ≤ ρ' := by
  obtain ⟨K, k, t⟩ := IsTri.cocone (y ≫ (W.T W.first).map C.p)
  obtain ⟨B, ⟨_, -, _, _, -, _, -, le⟩, a, b⟩ :=
    W.exists_built_round (k ≫ y) q (fun s m => by grw [Category.assoc, (σ.rankFn 0).right, h s m]) l
  exact ⟨B, (le C).2 (by simp [t.zero]), by rw [Category.assoc] at a; linarith [r_le_left (σ.rankFn 0) t (y ≫ (W.T W.first).map B.p)], b⟩

theorem exists_round' {ε : ℝ} (pos : 0 < ε) (C : W.Good M) : ∃ x ∈ W.sec W.first W.last, ∃ B ≤ C,
    (σ.rankFn 0).r (y ≫ (W.T W.first).map B.p) ≤ (σ.rankFn 0).r (y ≫ (W.T W.first).map C.p) + ((σ.rankFn 0).r (y ≫ x.app M ≫ q) + ε) ∧
      (σ.rankFn 0).r ((W.T W.last).map B.ι ≫ q) ≤ (σ.rankFn 0).r (y ≫ x.app M ≫ q) + ε := by
  let φ (s : W.sec W.first W.last) := (σ.rankFn 0).r (y ≫ s.1.app M ≫ q)
  obtain ⟨x, best⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ s, φ s) pos)
  exact ⟨x, x.2, W.exists_round y q (fun s m => le_ciSup (f := φ) ⟨_, forall_mem_range.2 fun _ => (σ.rankFn 0).le_src _⟩ ⟨s, m⟩) (lt_add_of_sub_right_lt best) C⟩

end Twists
end FormsAsCovers.Labels
