import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Filter Topology
open NullSerreQuotient (Q)
universe v u

class CauchyComplete (C : Type*) [Category C] [Abelian C] [SemiLength C] : Prop where
  cocone {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1)) : (Summable fun n => isoError (f n)) →
    ∃ (E : C) (g : ∀ n, X n ⟶ E), (∀ n, f n ≫ g (n + 1) = g n) ∧ Tendsto (fun n => isoError (g n)) atTop (𝓝 0)
  cone {X : ℕ → C} (f : ∀ n, X (n + 1) ⟶ X n) : (Summable fun n => isoError (f n)) →
    ∃ (E : C) (g : ∀ n, E ⟶ X n), (∀ n, g (n + 1) ≫ f n = g n) ∧ Tendsto (fun n => isoError (g n)) atTop (𝓝 0)

namespace CauchyComplete
section
variable {C : Type*} [Category C] [Abelian C] [SemiLength C]

@[simp] theorem _root_.RamanujanBound.isoError_iso_comp {X Y Z : C} (f : X ⟶ Y) [IsIso f] (g : Y ⟶ Z) : isoError (f ≫ g) = isoError g := by
  simp [isoError_eq, len_congr (asIso f)]

@[simp] theorem _root_.RamanujanBound.isoError_comp_iso {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] : isoError (f ≫ g) = isoError f := by
  simp [isoError_eq, len_congr (asIso g)]

@[simp] theorem _root_.RamanujanBound.NullSerreQuotient.isoError_map {X Y : C} (f : X ⟶ Y) : isoError ((Q C).map f) = isoError f := by simp [isoError_eq]

theorem finite_cocone {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1)) (j : ℕ) :
    ∃ g : ∀ n, X n ⟶ X j, g j = 𝟙 _ ∧ (∀ n < j, f n ≫ g (n + 1) = g n) ∧ ∀ n ≤ j, isoError (g n) ≤ ∑ k ∈ .Ico n j, isoError (f k) := by
  induction j with
  | zero => exact ⟨Function.update 0 0 (𝟙 _), by simp⟩
  | succ j ih =>
    obtain ⟨g, a, b, c⟩ := ih
    refine ⟨Function.update (fun n => g n ≫ f j) (j + 1) (𝟙 _), by simp, fun n h => ?_, fun n h => ?_⟩
    · rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
      · simp [a]
      · simp [h.ne, l.ne, reassoc_of% b n l]
    · rcases h.eq_or_lt with rfl | l
      · simp
      · rw [Function.update_of_ne l.ne, Finset.sum_Ico_succ_top (by omega)]
        linarith [isoError_comp_le (g n) (f j), c n (by omega)]

theorem finite_cone {X : ℕ → C} (f : ∀ n, X (n + 1) ⟶ X n) (j : ℕ) :
    ∃ g : ∀ n, X j ⟶ X n, g j = 𝟙 _ ∧ (∀ n < j, g (n + 1) ≫ f n = g n) ∧ ∀ n ≤ j, isoError (g n) ≤ ∑ k ∈ .Ico n j, isoError (f k) := by
  induction j with
  | zero => exact ⟨Function.update 0 0 (𝟙 _), by simp⟩
  | succ j ih =>
    obtain ⟨g, a, b, c⟩ := ih
    refine ⟨Function.update (fun n => f j ≫ g n) (j + 1) (𝟙 _), by simp, fun n h => ?_, fun n h => ?_⟩
    · rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
      · simp [a]
      · simp [h.ne, l.ne, b n l]
    · rcases h.eq_or_lt with rfl | l
      · simp
      · rw [Function.update_of_ne l.ne, Finset.sum_Ico_succ_top (by omega)]
        linarith [isoError_comp_le (f j) (g n), c n (by omega)]

theorem lift_sequence {X : ℕ → NullSerreQuotient C} (f : ∀ n, X n ⟶ X (n + 1)) :
    ∃ (Y : ℕ → C) (e : ∀ n, X n ≅ (Q C).obj (Y n)) (g : ∀ n, Y n ⟶ Y (n + 1)), ∀ n, (Q C).map (g n) = (e n).inv ≫ f n ≫ (e (n + 1)).hom := by
  have step (n) (p : Σ Y, X n ≅ (Q C).obj Y) : ∃ (q : Σ Y, X (n + 1) ≅ (Q C).obj Y) (g : p.1 ⟶ q.1), (Q C).map g = p.2.inv ≫ f n ≫ q.2.hom := by
    obtain ⟨Z, g, s, _, h⟩ := NullSerreQuotient.exists_leftFraction (p.2.inv ≫ f n ≫ ((Q C).objObjPreimageIso _).inv)
    exact ⟨⟨Z, ((Q C).objObjPreimageIso _).symm ≪≫ asIso ((Q C).map s)⟩, g, by simp [← h]⟩
  choose q g h using step
  let p (n) : Σ Y, X n ≅ (Q C).obj Y := Nat.rec ⟨_, ((Q C).objObjPreimageIso _).symm⟩ q n
  exact ⟨fun n => (p n).1, fun n => (p n).2, fun n => g n (p n), fun n => h n (p n)⟩

theorem lift_tower {X : ℕ → NullSerreQuotient C} (f : ∀ n, X (n + 1) ⟶ X n) :
    ∃ (Y : ℕ → C) (e : ∀ n, X n ≅ (Q C).obj (Y n)) (g : ∀ n, Y (n + 1) ⟶ Y n), ∀ n, (Q C).map (g n) = (e (n + 1)).inv ≫ f n ≫ (e n).hom := by
  have step (n) (p : Σ Y, X n ≅ (Q C).obj Y) : ∃ (q : Σ Y, X (n + 1) ≅ (Q C).obj Y) (g : q.1 ⟶ p.1), (Q C).map g = q.2.inv ≫ f n ≫ p.2.hom := by
    obtain ⟨Z, g, s, _, h⟩ := NullSerreQuotient.exists_rightFraction (((Q C).objObjPreimageIso _).hom ≫ f n ≫ p.2.hom)
    exact ⟨⟨Z, (asIso ((Q C).map s) ≪≫ (Q C).objObjPreimageIso _).symm⟩, g, by simp [← h]⟩
  choose q g h using step
  let p (n) : Σ Y, X n ≅ (Q C).obj Y := Nat.rec ⟨_, ((Q C).objObjPreimageIso _).symm⟩ q n
  exact ⟨fun n => (p n).1, fun n => (p n).2, fun n => g n (p n), fun n => h n (p n)⟩
end

variable {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {C : ℕ → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)]
include h𝒰

theorem exists_slow {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} (s : Summable b) (p : ∀ n, 0 ≤ b n) (t : ∀ n, Tendsto (a n) 𝒰 (𝓝 (b n))) :
    ∃ (j : ℕ → ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ (∀ n, ∀ᶠ i in 𝒰, n < j i) ∧ ∀ n i, ∑ k ∈ .Ico n (j i), a k i ≤ ε n := by
  classical
  let δ (n : ℕ) := b n + (1 / 2) ^ n
  have s : Summable δ := s.add summable_geometric_two
  refine ⟨fun i => Nat.findGreatest (fun j => ∀ k < j, a k i ≤ δ k) i, fun n => ∑' k, δ (k + n), tendsto_sum_nat_add δ, fun n => ?_, fun n i => ?_⟩
  · filter_upwards [h𝒰 (eventually_gt_atTop n), (eventually_all_finite (Set.finite_Iio (n + 1))).2 fun k _ =>
      (t k).eventually_le_const (show b k < δ k from lt_add_of_pos_right _ (by positivity))] with i hi h
    exact Nat.le_findGreatest hi h
  · refine (Finset.sum_le_sum fun k hk =>
      Nat.findGreatest_spec (P := fun j => ∀ k < j, a k i ≤ δ k) i.zero_le (by simp) k (Finset.mem_Ico.1 hk).2).trans ?_
    simp only [Finset.sum_Ico_eq_sum_range, add_comm n]
    exact ((summable_nat_add_iff n).2 s).sum_le_tsum _ fun k _ => add_nonneg (p _) (by positivity)

theorem ultra : CauchyComplete (Ultra 𝒰 C) where
  cocone {X} φ s := by
    obtain ⟨Y, e, f, hf⟩ := lift_sequence φ
    obtain ⟨j, ε, hε, hj, l⟩ := exists_slow h𝒰 (by simpa [hf] using s) (fun _ => isoError_nonneg _) fun n => Ultra.tendsto_isoError (f n)
    choose g _ w b using fun i => finite_cocone (X := fun n => (Y n).obj i) (fun n => (f n).hom i) (j i)
    obtain ⟨c, hc⟩ := (Y 0).2
    let E : BddFamily 𝒰 C := ⟨fun i => (Y (j i)).obj i, c + ε 0, hc.mono fun i h => by
      linarith [(abs_le.1 (abs_len_sub_le (g i 0))).1, b i 0 (by simp), l 0 i]⟩
    let G (n) : Y n ⟶ E := BddFamily.homMk fun i => g i n
    refine ⟨_, fun n => (e n).hom ≫ (Q _).map (G n), fun n => ?_, squeeze_zero (fun _ => isoError_nonneg _) (fun n => ?_) hε⟩
    · have : (Q _).map (f n ≫ G (n + 1)) = (Q _).map (G n) := Ultra.map_eq_iff.2 (tendsto_const_nhds.congr' ((hj n).mono fun i h =>
        ((congrArg rank (sub_eq_zero.2 (w i n h))).trans rank_zero).symm))
      simp [← this, hf]
    · rw [isoError_iso_comp]
      exact le_of_tendsto (Ultra.tendsto_isoError _) ((hj n).mono fun i h => (b i n h.le).trans (l n i))
  cone {X} φ s := by
    obtain ⟨Y, e, f, hf⟩ := lift_tower φ
    obtain ⟨j, ε, hε, hj, l⟩ := exists_slow h𝒰 (by simpa [hf] using s) (fun _ => isoError_nonneg _) fun n => Ultra.tendsto_isoError (f n)
    choose g _ w b using fun i => finite_cone (X := fun n => (Y n).obj i) (fun n => (f n).hom i) (j i)
    obtain ⟨c, hc⟩ := (Y 0).2
    let E : BddFamily 𝒰 C := ⟨fun i => (Y (j i)).obj i, c + ε 0, hc.mono fun i h => by
      linarith [(abs_le.1 (abs_len_sub_le (g i 0))).2, b i 0 (by simp), l 0 i]⟩
    let G (n) : E ⟶ Y n := BddFamily.homMk fun i => g i n
    refine ⟨_, fun n => (Q _).map (G n) ≫ (e n).inv, fun n => ?_, squeeze_zero (fun _ => isoError_nonneg _) (fun n => ?_) hε⟩
    · have : (Q _).map (G (n + 1) ≫ f n) = (Q _).map (G n) := Ultra.map_eq_iff.2 (tendsto_const_nhds.congr' ((hj n).mono fun i h =>
        ((congrArg rank (sub_eq_zero.2 (w i n h))).trans rank_zero).symm))
      simp [← this, hf]
    · rw [isoError_comp_iso]
      exact le_of_tendsto (Ultra.tendsto_isoError _) ((hj n).mono fun i h => (b i n h.le).trans (l n i))

end CauchyComplete

instance {C : ℕ → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)] : CauchyComplete (Ultra (hyperfilter ℕ) C) :=
  .ultra Nat.hyperfilter_le_atTop

end RamanujanBound
