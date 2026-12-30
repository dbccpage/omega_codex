import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.DeepLevels
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.TranslateMeans

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Filter
open Gens (all mul_subset)
open scoped ENNReal NNReal

variable {R 𝔾 ℒ J : Type} [OpField R] [Group 𝔾] [Preorder ℒ] [Fintype J] {𝒮 : ℝ × ℝ → AddSubgroup R} {D D₁ Dc E : ℝ × ℝ}

namespace Space₂
variable (N : Space₂ 𝒮) {𝔞 𝔟 𝔫 : Gens R} {X Z Z₁ Z₂ Z₃ : ℝ × ℝ → Submodule N.Λ N.Amb} {q : N.Amb →ₗ[N.Λ] N.Amb}

structure IsMap (q : N.Amb →ₗ[N.Λ] N.Amb) (E : ℝ × ℝ) : Prop where
  smul (s : R) (ξ : N.Amb) : q (s • ξ) = s • q ξ
  le (D : ℝ × ℝ) : (N.Γ (D - E)).map q ≤ N.Γ D

theorem ideal_sup : N.ideal (X ⊔ Z) 𝔞 D = N.ideal X 𝔞 D ⊔ N.ideal Z 𝔞 D := by simp only [ideal, Pi.sup_apply, Submodule.map_sup, iSup_sup_eq]

variable {N} in
theorem IsMap.ideal (h : N.IsMap q E) (X 𝔞 D) : N.ideal (fun D => (X (D - E)).map q) 𝔞 D = (N.ideal X 𝔞 (D - E)).map q := by
  simp only [Space₂.ideal, Submodule.map_iSup, ← Submodule.map_comp, sub_right_comm D E]
  refine iSup_congr fun p => iSup_congr fun _ => ?_; congr 1; ext; simp [h.smul]

def defect (Z X : ℝ × ℝ → Submodule N.Λ N.Amb) (𝔞 𝔟 : Gens R) (D : ℝ × ℝ) : ℝ≥0∞ := N.G (N.ideal X 𝔞 D) (N.ideal N.Γ 𝔟 D ⊔ N.ideal Z 𝔞 D)

def RelationsFollowFrom (Z Z₂ Z₃ X : ℝ × ℝ → Submodule N.Λ N.Amb) (E : ℝ × ℝ) : Prop :=
  ∃ q, N.IsMap q E ∧ (∀ D, Z₂ D ≤ Z D ⊔ (N.Γ (D - E)).map q) ∧ ∀ D, (Z₃ (D - E)).map q ≤ Z D ⊔ X D

variable {N} in
theorem RelationsFollowFrom.image_le (h : N.RelationsFollowFrom Z Z₂ Z₃ X E) (l : Z₁ ≤ Z) (𝔞 𝔟 D) :
    N.image Z 𝔞 𝔟 𝔞 D ≤ N.image Z₂ 𝔞 𝔟 𝔞 D + (N.image Z₃ 𝔞 𝔟 𝔞 (D - E) + N.defect Z₁ X 𝔞 𝔟 D) := by
  obtain ⟨q, m, a, b⟩ := h
  replace a := (N.ideal_mono_left (𝔞 := 𝔞) (D := D) a).trans_eq (N.ideal_sup.trans (congrArg _ (m.ideal ..)))
  replace b := ((m.ideal Z₃ 𝔞 D).ge.trans (N.ideal_mono_left b)).trans_eq N.ideal_sup
  refine (N.G.triangle ..).trans (add_le_add le_rfl ?_)
  grw [a, ← sup_assoc, N.G.self_sup]
  refine (N.G.triangle ..).trans (add_le_add (N.G.map_le ..) ?_)
  grw [Submodule.map_sup, b, ← m.ideal, N.ideal_mono_left m.le, ← sup_assoc, N.G.self_sup]
  exact N.G.anti_right (sup_le_sup_left (N.ideal_mono_left l) _)

theorem ideal_one (h : 𝔞 ⊆ all 𝒮) (m : (0, 1) ∈ 𝔞) : N.ideal N.Γ 𝔞 D = N.Γ D :=
  (N.isSub_Γ.ideal_le h).antisymm fun ξ k => by simpa using N.smul_mem_ideal (X := N.Γ) (D := D) (ξ := ξ) m (by simpa)

variable [LinearOrder J] {𝔪 : J → Gens R}

def _root_.FormsAsCovers.Blur.Image.Gens.after (𝔪 : J → Gens R) (j : J) : Gens R := ⋃ i > j, 𝔪 i

theorem sum_layers (𝔪 : J → Gens R) (W D) : ∑ j, N.G (N.ideal N.Γ (𝔪 j) D) (N.ideal N.Γ (.after 𝔪 j) D ⊔ W) = N.G (N.ideal N.Γ (⋃ j, 𝔪 j) D) W := by
  suffices ∀ s : Finset J, ∑ j ∈ s, N.G (N.ideal N.Γ (𝔪 j) D) (N.ideal N.Γ (⋃ i ∈ s, ⋃ _ : j < i, 𝔪 i) D ⊔ W) = N.G (N.ideal N.Γ (⋃ j ∈ s, 𝔪 j) D) W by
    simpa [Gens.after] using this .univ
  intro s
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s l i =>
    rw [Finset.sum_insert fun m => (l a m).false, Finset.set_biUnion_insert a s 𝔪, Set.union_comm, N.ideal_union, N.G.sup_left, ← i, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j m => by simp [(l j m).not_gt]
    · congr 3; ext; simp; grind

theorem sum_excess (𝔪 : J → Gens R) (𝔫 D) : ∑ j, N.excess (𝔪 j) (.after 𝔪 j ∪ 𝔫) D = N.excess (⋃ j, 𝔪 j) 𝔫 D := by
  simpa only [excess, ideal_union] using N.sum_layers 𝔪 _ D

theorem le_sum_image (z : N.IsSub Z) (h : ∀ j, 𝔪 j ⊆ all 𝒮) (one : (0, 1) ∈ ⋃ j, 𝔪 j) :
    N.G (N.Γ D) (N.ideal N.Γ 𝔫 D ⊔ Z D) ≤ ∑ j, N.image Z (𝔪 j) (.after 𝔪 j ∪ 𝔫) (𝔪 j) D := by
  rw [← N.ideal_one (Set.iUnion_subset h) one, ← sum_layers]
  exact Finset.sum_le_sum fun j _ => N.G.anti_right (by grw [N.ideal_union, sup_assoc, z.ideal_le (h j)])

end Space₂

def Bounds (f : 𝔾 → ℒ → ℝ≥0∞) (s : ℝ≥0∞) : Prop := ∃ φ, Usually φ s ∧ ∀ g, ∀ᶠ l in atTop, f g l ≤ φ g

namespace Bounds
variable {f f' : 𝔾 → ℒ → ℝ≥0∞} {s t : ℝ≥0∞}

theorem add : Bounds f s → Bounds f' t → Bounds (fun g l => f g l + f' g l) (s + t) := fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
  ⟨_, a.add c, fun g => ((b g).and (d g)).mono fun _ h => add_le_add h.1 h.2⟩

theorem sum {f : J → 𝔾 → ℒ → ℝ≥0∞} {s : J → ℝ≥0∞} (h : ∀ j, Bounds (f j) (s j)) : Bounds (fun g l => ∑ j, f j g l) (∑ j, s j) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction with
  | empty => exact ⟨_, .const 0, by simp⟩
  | insert j _ n i => simpa only [Finset.sum_insert n] using (h j).add i

end Bounds

namespace Levels
variable {B : Space₂ 𝒮} (𝓛 : Levels 𝔾 ℒ B) (N : Space₂ 𝒮)

abbrev move (g : 𝔾) : Space₂ 𝒮 := N.twist _ (𝓛.respects (g, g)).mem

def General (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (D₁ Dc D : ℝ × ℝ) (s : ℝ≥0∞) : Prop := ∀ ⦃J : Type⦄ [Fintype J] ⦃Gen Rel : J → Gens R⦄, (∀ j, Gen j ⊆ all 𝒮) →
  (∀ j, ∀ p ∈ Gen j, p.1 ∈ Set.Icc 0 D₁) → (∀ j, Rel j ⊆ all 𝒮) → ∀ ε > 0,
    InMean (fun g => ∑ j, N.image Z ((Gen j).map (𝓛.act (g, g))) ((Rel j).map (𝓛.act (g, g))) ((Gen j).map (𝓛.act (g, g))) D)
      (s * ∑ j, B.excess (Gen j) (Rel j) Dc + ε)

variable {𝓛 N} in
theorem General.usually {Z s} {Gen Rel : J → Gens R} (h : 𝓛.General N Z D₁ Dc D s) (gen : ∀ j, Gen j ⊆ all 𝒮) (deg : ∀ j, ∀ p ∈ Gen j, p.1 ∈ Set.Icc 0 D₁)
    (rel : ∀ j, Rel j ⊆ all 𝒮) (n : ℕ) :
    Usually (fun g => n * ∑ j, (𝓛.move N g).image Z (Gen j) (Rel j) (Gen j) D) (s * (n * ∑ j, B.excess (Gen j) (Rel j) Dc)) := fun I _ γ ε p => by
  refine ((h (Gen := fun x : I × J => (Gen x.2).map (𝓛.act (γ x.1, γ x.1))) (Rel := fun x => (Rel x.2).map (𝓛.act (γ x.1, γ x.1))) (fun _ => (𝓛.respects _).subset (gen _))
    (fun x => Set.forall_mem_image.2 (deg _)) (fun _ => (𝓛.respects _).subset (rel _)) (ε / n) (ENNReal.div_pos p.ne' (by simp))).mul n).mono (fun g => le_of_eq ?_) ?_
  · simp only [Fintype.sum_prod_type, Gens.map_map, ← map_mul, Prod.mk_mul_mk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg _ (N.image_twist ..)
  · grw [mul_add, ENNReal.mul_div_le]
    simp only [fun g j => (𝓛.respects g).excess (gen j) (rel j), Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)

def Like (X : ℝ × ℝ → Submodule N.Λ N.Amb) (𝒦 : ℒ → Gens R) (ν : ℕ) (m : ℝ≥0) : Prop := ∀ g, ∀ᶠ l in atTop, ∀ 𝔞 ⊆ all 𝒮, ∀ 𝔟 ⊆ all 𝒮, ∀ D,
  ∃ b : Gens R, (b ⊆ 𝒦 l ∧ b.encard ≤ ν) ∧ (𝓛.move N g).G ((𝓛.move N g).ideal X 𝔞 D) ((𝓛.move N g).ideal N.Γ 𝔟 D) ≤ m * B.excess (Gens.mul 𝔞 b) 𝔟 D

variable {𝓛 N} [IsDirectedOrder ℒ] [Nonempty ℒ] {𝔫 : ℒ → Gens R} {Gen Rel 𝒦 : J → ℒ → Gens R} {Z : ℝ × ℝ → Submodule N.Λ N.Amb} {m δ : ℝ≥0} {y : Bool} {s : ℝ≥0∞} {n ν : ℕ}

section
variable (ring : 𝓛.IsRing 𝔫 D) (gen : ∀ j, 𝓛.IsLocal (Gen j)) (rel : ∀ j, 𝓛.IsLocal (Rel j)) (sub : ∀ j l, 𝔫 l ⊆ Rel j l) (free : 𝓛.IsFree y N Z m)
  (general : 𝓛.General N Z D₁ Dc D s)
include ring gen rel sub free general

theorem bounds_defect (K : ∀ j, 𝓛.IsLocal (𝒦 j)) (deg : ∀ j l, ∀ p ∈ (Gen j l).mul (𝒦 j l), p.1 ∈ Set.Icc 0 D₁) (pos : 0 < δ)
    (total : ∀ l, 𝓛.index l * ∑ j, B.excess (Gen j l) (Rel j l) D ≤ (n + 1) * δ) {X : J → ℝ × ℝ → Submodule N.Λ N.Amb} (like : ∀ j, 𝓛.Like N (X j) (𝒦 j) ν m) :
    ∀ᶠ l in atTop, ∃ F : J → Gens R, (∀ j, F j ⊆ 𝒦 j l ∧ (F j).encard ≤ (n * ν : ℕ)) ∧ Bounds (fun g l => 𝓛.index l * ∑ j, (𝓛.move N g).defect Z (X j) (Gen j l) (Rel j l) D)
      (s * (𝓛.index l * ∑ j, B.excess ((Gen j l).mul (F j)) (Rel j l) Dc) + m * (δ + δ)) := by
  refine (exists_multipliers ring gen rel sub K ν pos total).mono fun l ⟨F, f, h⟩ => ⟨F, f, _, .add
    (φ := fun g => 𝓛.index l * ∑ j, (𝓛.move N g).image Z ((Gen j l).mul (F j)) (Rel j l) ((Gen j l).mul (F j)) D)
    (general.usually (fun j => mul_subset 𝓛.mul_mem ((gen j).subset l) ((f j).1.trans ((K j).subset l)))
      (fun j p k => deg j l p (Gens.mul_mono subset_rfl (f j).1 k)) (fun j => (rel j).subset l) _) (.const _), fun g => ?_⟩
  filter_upwards [eventually_ge_atTop l, eventually_all.2 (like · g)] with l' deep like
  obtain ⟨F', secs, h⟩ := h (free.twist g) l' deep
  choose b mem like using fun j => like j _ ((gen j).subset l') _ (Set.union_subset ((rel j).subset l') (mul_subset 𝓛.mul_mem ((gen j).subset l') (secs j))) D
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun j _ => ((𝓛.move N g).G.triangle ..).trans (add_le_add (like j) ?_)) _) (h b mem)
  erw [(𝓛.move N g).ideal_union]
  exact (Gauge.sup_le_add ..).trans ((add_le_add_left (Gauge.eq_zero _ le_sup_left).le _).trans (zero_add _).le)

theorem bounds_image (deg : ∀ j l, ∀ p ∈ Gen j l, p.1 ∈ Set.Icc 0 D₁) {ε} (pos : 0 < ε) : ∀ᶠ l in atTop,
    Bounds (fun g l => 𝓛.index l * ∑ j, (𝓛.move N g).image Z (Gen j l) (Rel j l) (Gen j l) D) (s * (𝓛.index l * ∑ j, B.excess (Gen j l) (Rel j l) Dc) + ε) := by
  obtain ⟨δ, p, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2 * m) (by finiteness) pos.ne'
  obtain ⟨L, fin⟩ := ring.finite
  obtain ⟨n, big⟩ := ENNReal.exists_nat_mul_gt (ENNReal.coe_pos.2 p).ne' (b := ∑ _ : J, (L : ℝ≥0∞)) (by simp [ENNReal.mul_eq_top])
  have one (𝔞 : Gens R) : 𝔞.mul {(0, 1)} = 𝔞 := by simp [Gens.mul]
  refine (bounds_defect ring gen rel sub free general (𝒦 := fun _ _ => {(0, 1)}) (n := n) (X := fun _ => N.Γ) (ν := 1)
    (fun _ => ⟨fun _ => Set.singleton_subset_iff.2 𝓛.one_mem, monotone_const, by simp [Gens.map]⟩) (by simpa only [one]) p (fun l => ?_)
    fun j g => .of_forall fun _ 𝔞 a 𝔟 b D => ⟨_, ⟨subset_rfl, by simp⟩, ?_⟩).mono fun l ⟨F, f, φ, a, b⟩ => ⟨φ, a.mono (add_le_add ?_ (small.le.trans' (le_of_eq (by ring)))), b⟩
  · refine le_trans ?_ (big.le.trans (by gcongr; simp))
    exact (Finset.mul_sum ..).trans_le (Finset.sum_le_sum fun j _ =>
      (mul_le_mul_right (B.G.mono (B.isSub_Γ.ideal_le ((gen j).subset l)) (B.ideal_mono (sub j l))) _).trans (fin l))
  · rw [one]; exact (free.below g).excess a b D
  · gcongr with j; exact B.G.mono_left (B.ideal_mono ((Gens.mul_mono subset_rfl (f j).1).trans (one _).le))

end

structure IsChain (𝓛 : Levels 𝔾 ℒ B) (𝔪 : J → Gens R) (D₀ : ℝ × ℝ) : Prop where
  isLocal (j : J) : 𝓛.IsLocal fun _ => 𝔪 j
  one : (0, 1) ∈ ⋃ j, 𝔪 j
  deg (j : J) : ∀ p ∈ 𝔪 j, p.1 ∈ Set.Icc 0 D₀

theorem eventually_le [LinearOrder J] {𝔪 : J → Gens R} {D₀ E' C₁ C₂ C₃ : ℝ × ℝ} {Z₁} {Z₂ Z₃ X : J → _} {s₁ s₂ s₃ r₁ r₂ r₃ ε : ℝ≥0∞}
    (ring : ∀ D, 𝓛.IsRing 𝔫 D) (chain : 𝓛.IsChain 𝔪 D₀) (z : N.IsSub Z) (le : Z₁ ≤ Z) (trade : ∀ j, N.RelationsFollowFrom Z (Z₂ j) (Z₃ j) (X j) E)
    (free₁ : 𝓛.IsFree true N Z₁ m) (free₂ : ∀ j, 𝓛.IsFree false N (Z₂ j) m) (free₃ : ∀ j, 𝓛.IsFree true N (Z₃ j) m)
    (gen₁ : 𝓛.General N Z₁ (D₀ + E') C₁ D s₁) (gen₂ : ∀ j, 𝓛.General N (Z₂ j) D₀ C₂ D s₂) (gen₃ : ∀ j, 𝓛.General N (Z₃ j) D₀ C₃ (D - E) s₃)
    (K : ∀ j, 𝓛.IsLocal (𝒦 j)) (deg : ∀ j l, ∀ p ∈ 𝒦 j l, p.1 ∈ Set.Icc 0 E') (like : ∀ j, 𝓛.Like N (X j) (𝒦 j) ν m) (pos : 0 < δ)
    (total : ∀ l, 𝓛.index l * B.G (B.Γ D) (B.ideal B.Γ (𝔫 l) D) ≤ (n + 1) * δ)
    (small : ∀ᶠ l in atTop, ∀ F : J → Gens R, (∀ j, F j ⊆ 𝒦 j l ∧ (F j).encard ≤ (n * ν : ℕ)) → 𝓛.index l * ∑ j, B.excess ((𝔪 j).mul (F j)) (.after 𝔪 j ∪ 𝔫 l) C₁ ≤ r₁)
    (len₂ : ∀ l, 𝓛.index l * B.G (B.Γ C₂) (B.ideal B.Γ (𝔫 l) C₂) ≤ r₂) (len₃ : ∀ l, 𝓛.index l * B.G (B.Γ C₃) (B.ideal B.Γ (𝔫 l) C₃) ≤ r₃) (pε : 0 < ε) :
    ∀ᶠ l in atTop, 𝓛.index l * N.G (N.Γ D) (N.ideal N.Γ (𝔫 l) D ⊔ Z D) ≤ s₂ * r₂ + s₃ * r₃ + s₁ * r₁ + m * (δ + δ) + ε := by
  obtain ⟨η, pη, tiny⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2 * Fintype.card J + 1) (by finiteness) pε.ne'
  replace pη := ENNReal.coe_pos.2 pη
  have secs (j) := (chain.isLocal j).subset (Classical.arbitrary _)
  have rel (j) : 𝓛.IsLocal fun l => .after 𝔪 j ∪ 𝔫 l := .union ⟨fun _ => Set.iUnion₂_subset fun i _ => secs i, monotone_const, fun y _ _ k =>
    (Set.image_iUnion₂ ..).trans_subset (Set.iUnion₂_mono fun i _ => (chain.isLocal i).stable y k)⟩ (ring D).1
  have sum (l D) : ∑ j, B.excess (𝔪 j) (.after 𝔪 j ∪ 𝔫 l) D = B.G (B.Γ D) (B.ideal B.Γ (𝔫 l) D) := by
    rw [B.sum_excess, Space₂.excess, B.ideal_one (Set.iUnion_subset secs) chain.one]
  have layers {Z : J → _} {y C D s} (free : ∀ j, 𝓛.IsFree y N (Z j) m) (gen : ∀ j, 𝓛.General N (Z j) D₀ C D s) : ∃ l, Bounds
      (fun g l => 𝓛.index l * ∑ j, (𝓛.move N g).image (Z j) (𝔪 j) (.after 𝔪 j ∪ 𝔫 l) (𝔪 j) D) (s * (𝓛.index l * B.G (B.Γ C) (B.ideal B.Γ (𝔫 l) C)) + Fintype.card J * η) := by
    refine (eventually_all.2 fun j => bounds_image (J := Unit) (ring D) (fun _ => chain.isLocal j) (fun _ => rel j) (fun _ _ => Set.subset_union_right)
      (free j) (gen j) (fun _ _ => chain.deg j) pη).exists.imp fun l h => ?_
    have := Bounds.sum h
    simp only [Fintype.sum_unique, Finset.sum_add_distrib, ← Finset.mul_sum, sum] at this
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  obtain ⟨l₂, h₂⟩ := layers free₂ gen₂
  obtain ⟨l₃, h₃⟩ := layers free₃ gen₃
  obtain ⟨l₁, small, F, f, h₁⟩ := (small.and <| bounds_defect (ring D) chain.isLocal rel (fun _ _ => Set.subset_union_right) free₁ gen₁ K (n := n)
    (fun j l => Set.forall_mem_image2.2 fun p a q b => ⟨add_nonneg (chain.deg j p a).1 (deg j l q b).1, add_le_add (chain.deg j p a).2 (deg j l q b).2⟩) pos
    (by simpa only [sum]) like).exists
  obtain ⟨φ, usual, h⟩ := h₂.add (h₃.add h₁)
  obtain ⟨g, good⟩ := usual.exists_le pη
  obtain ⟨l₀, h⟩ := eventually_atTop.1 (h g)
  refine ((ring D).conj g l₀).mono fun l ⟨l', deep, index, eq⟩ => le_trans ?_ ((h l' deep).trans (good.trans ?_))
  · simp only [← mul_add, ← Finset.sum_add_distrib, index]
    have := (𝓛.move N g).le_sum_image (Z := Z) (D := D) (𝔫 := 𝔫 l') ⟨z.le, fun {D _ s _} k => z.smul_mem ((𝓛.respects (g, g)).mem ⟨(D, s), k, rfl⟩)⟩ secs chain.one
    erw [N.ideal_twist, eq] at this
    refine mul_le_mul_right (this.trans (Finset.sum_le_sum fun j _ => Space₂.RelationsFollowFrom.image_le (N := 𝓛.move N g) ?_ le ..)) _
    exact (trade j).imp fun _ h => ⟨⟨fun _ => h.1.smul _, h.1.le⟩, h.2⟩
  · grw [small F f, len₂, len₃, ← tiny]; exact le_of_eq (by ring)

end Levels
end FormsAsCovers.Blur.Image
