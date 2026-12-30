import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Product
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.Main

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Limit (Common Level Levels Outline)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G}
  {A : Leaf.Annulus} {b : Stage.Back L} {B : ℝ}
open Make

set_option maxHeartbeats 400000 in
variable (A b) in
theorem exists_onDiscs (two : 2 ≤ m) (pB : 0 ≤ B) : ∃ 𝒮 ⊆ (fractions A b (low · (B • border m) - B)).sets, 𝒮.Countable ∧ ∀ W [Fence W], ∀ D ∈ poles W, D.Ample →
    ∃ E ∈ poles W, D ≤ E ∧ (∀ w, E w ≤ D w + 1) ∧ ∀ n, ∃ s ∈ 𝒮, ∀ f ∈ s, OnDiscs L A W E (E + B • border m) n (b.home ×ˢ region A W n) (B + 4) f := by
  classical
  let P := {l : Fin 2 × (Fin (m + 1) → ℚ_[ℓ]) // ‖l.2‖ = 1}
  let wall (l : P) : Wall (m + 1) := ⟨l.1.1, l.1.2, fun e => by simpa [e] using l.2⟩
  let V {k} (l : Fin k → P) : Walls m := coords m ∪ .image (l · |>.1) .univ
  let F {k} (l : Fin k → P) (N : Fin k → ℤ) : Divisor (m + 1) := ∑ i, .single (wall (l i)) (N i)
  have mem {k} (l : Fin k → P) (i) : (l i).1 ∈ V l := by simp [V]
  have fence {k} (l : Fin k → P) : Fence (V l) := ⟨Finset.subset_union_left, Finset.forall_mem_union.2 ⟨Fence.norm_eq, Finset.forall_mem_image.2 fun i _ => (l i).2⟩⟩
  have pole {k} (l : Fin k → P) (N) : F l N ∈ poles (V l) := sum_mem fun i _ => Finsupp.single_mem_supported _ _ (mem l i)
  have main {k} (N n) (l : Fin k → P) : ∃ s ∈ fractions A b (low · (B • border m) - B), ∀ᶠ l' in 𝓝 l, (F l' N).Ample →
      ∀ f ∈ s, OnDiscs L A (V l') (F l' N) (F l' N + B • border m) n (b.home ×ˢ region A (V l') n) (B + 4) f := by
    have t (i) := (continuous_subtype_val.comp (continuous_apply (A := fun _ => P) i)).tendsto l
    have dg : ∀ᶠ l' in 𝓝 l, (F l' N).deg = (F l N).deg := (eventually_all.2 fun i => (t i).fst_nhds (mem_nhds_discrete.2 (mem_singleton _))).mono
      fun l' (e : ∀ i, (l' i).1.1 = (l i).1.1) => by simp only [F, map_sum]; simp [Divisor.deg, wall, e]
    by_cases a : (F l N).Ample; swap; · exact ⟨_, univ_mem, dg.mono fun _ e k => (a fun j => (k j).trans_eq (congrFun e j)).elim⟩
    obtain ⟨n', big, H⟩ := eventually_onDiscs A two b (pole l N) a pB n
    refine ⟨_, H, ?_⟩
    filter_upwards [dg, eventually_all.2 fun i => (t i).eventually (eventually_wall A (c := 1 / (n' + 1)) (by positivity) (l i).1)] with l' dg same _ f H
    dsimp only [Function.comp] at same
    replace same (i) {j z} (le : j ≤ n') {W : Walls m} (k : z ∈ region A W j) (w : (l i).1 ∈ W ∨ (l' i).1 ∈ W) :
        z.wall (l' i).1.1 (l' i).1.2 = z.wall (l i).1.1 (l i).1.2 :=
      same i z (set_anti A (by positivity) k.1.1) (w.imp ((region_mono le k).1.2 (l i).1) ((region_mono le k).1.2 (l' i).1))
    have reg {j} (le : j ≤ n') : region A (V l') j = region A (V l) j := Set.ext fun z => by
      constructor <;> refine fun k => ⟨⟨k.1.1, Finset.forall_mem_union.2 ⟨(Finset.forall_mem_union.1 k.1.2).1, Finset.forall_mem_image.2 fun i _ => ?_⟩⟩, k.2⟩
      exacts [(k.1.2 _ (mem l' i)).trans_eq (same i le k (.inr (mem l' i))), (k.1.2 _ (mem l i)).trans_eq (same i le k (.inl (mem l i))).symm]
    rw [reg big]
    exact H _ _ (pole l' N) dg fun z k => ⟨(reg le_rfl).ge k, by simp only [F, map_sum]; simp [low, wall, fun i => same i le_rfl k (.inl (mem l i))]⟩
  choose s good near using @main
  have : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology {l : Fin 2 × (Fin (m + 1) → ℚ_[ℓ]) | ‖l.2‖ = 1}
  choose T count cover using fun k N n => TopologicalSpace.countable_cover_nhds (near (k := k) N n)
  refine ⟨⋃ (k) (N) (n), s N n '' T k N n, by simp only [iUnion_subset_iff]; exact fun k N n => forall_mem_image.2 fun l _ => good N n l,
    by simpa using fun k N n => (count k N n).image _, fun W f D d a => ?_⟩
  let l (i) : P := ⟨_, f.norm_eq _ (W.equivFin.symm i).2⟩
  have all {w} (i : w ∈ W) : ∃ i, (l i).1 = w := ⟨W.equivFin ⟨w, i⟩, by simp [l]⟩
  have e : V l = W := (Finset.union_subset f.subset (Finset.forall_mem_image.2 fun i _ => (W.equivFin.symm i).2)).antisymm fun w i => (all i).elim fun i e => e ▸ mem l i
  have eq (w) : F l (⌈D <| wall <| l ·⌉) w = ⌈D w⌉ := by
    simp only [F, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases z : D w = 0; · exact (Finset.sum_eq_zero (by simp +contextual [z])).trans (by simp [z])
    obtain ⟨i, rfl⟩ : ∃ i, wall (l i) = w := (all (d (Finsupp.mem_support_iff.2 z))).imp fun i e => by simp [wall, e]
    exact (Fintype.sum_eq_single i fun j n => ite_eq_right fun e => n (W.equivFin.symm.injective (Subtype.ext (Prod.ext (congrArg Wall.side e) (congrArg Wall.form e))))).trans (by simp)
  have le : D ≤ F l (⌈D <| wall <| l ·⌉) := fun w => (Int.le_ceil _).trans (eq w).ge
  refine ⟨F l (⌈D <| wall <| l ·⌉), poles_mono e.le (pole l _), le, fun w => (eq w).trans_le (Int.ceil_lt_add_one _).le, fun n => ?_⟩
  obtain ⟨l₀, i, h⟩ := mem_iUnion₂.1 (cover _ (⌈D <| wall <| l ·⌉) n ▸ mem_univ l)
  exact ⟨_, mem_iUnion₂.2 ⟨_, _, mem_iUnion.2 ⟨n, l₀, i, rfl⟩⟩, by
    simpa only [e] using h fun k => (a k).trans_le (by simpa using deg_nonneg (sub_nonneg.2 le) k)⟩

def AnnulusStageData.Rule (Z : AnnulusStageData L A) (B : ℝ) (p : (G × Pt (m + 1) → Bop K) × Set G × ℝ → Prop) : Prop :=
  ∀ᶠ k in atTop, ∀ a ∈ Z.Frac B k, ∃ f, p f ∧ ∃ g : Equiv.Perm Site, (∀ s ∈ L.sites, g s = s) ∧ g • f.1 = a ∧ Z.modulus a B k ≤ f.2

structure AnnulusStageData.Ruled (Z : AnnulusStageData L A) (b : Stage.Back L) : Prop where
  home : Z.O = b.home
  deep (B : ℝ) : Z.Rule B fun f => ∀ x, Deep (low x.2 (|B| • border m) - |B| - 1) (f.1 x)
  near (B : ℝ) (n : ℕ) : Z.Rule B fun f => ∀ (x y : G × Pt (m + 1)) γ, x.2 ∈ region A (coords m) n → y.2 ∈ region A (coords m) n →
    (L.toG γ * x.1)⁻¹ * y.1 ∈ f.2.1 → Cells.apart y.2 (L.toSL γ • x.2) ≤ f.2.2 → Bop.Small n (1 / (n + 1)) (f.1 y - f.1 x)
  discs (B : ℝ) (W) [Fence W] : ∀ D ∈ poles W, D.Ample → ∃ E ∈ poles W, D ≤ E ∧ (∀ w, E w ≤ D w + 1) ∧
    ∀ n, Z.Rule B (OnDiscs L A W E (E + |B| • border m) n (b.home ×ˢ region A W n) (|B| + 4))
  complete : Z.Complete b

variable (A b) in
theorem exists_ruled (two : 2 ≤ m) (𝒮 : ℝ → Set _) (count : ∀ B, (𝒮 B).Countable) (large : ∀ B, 𝒮 B ⊆ (fractions A b (low · (|B| • border m) - |B|)).sets) :
    ∃ Z : AnnulusStageData L A, Z.Ruled b ∧ (∀ B k, ∀ᶠ f in fractions A b (low · (|B| • border m) - |B|), f.1 ∈ Z.Frac B k) ∧ ∀ B, ∀ s ∈ 𝒮 B, Z.Rule B (· ∈ s) := by
  choose 𝒯 sub c h using fun B : ℝ => exists_onDiscs A b two (abs_nonneg B)
  have mild (B : ℝ) (A) : Mild A (coords m) _ := mild_low (border_smul_mem |B|) |B|
  let s (B : ℝ) : Option ℕ → (fractions A b (low · (|B| • border m) - |B|)).sets :=
    Option.rec ⟨_, eventually_deep (mild B) one_pos⟩ fun n => ⟨_, eventually_near (mild B) (.nth n)⟩
  obtain ⟨Z, complete, o, all, H⟩ := exists_complete A b two (fun B => 𝒮 B ∪ (𝒯 B ∪ range (s B · |>.1))) (fun B => (count B).union ((c B).union (countable_range _)))
    fun B => union_subset (large B) (union_subset (sub B) (range_subset_iff.2 (s B · |>.2)))
  exact ⟨Z, ⟨o, fun B => H B _ (.inr (.inr ⟨none, rfl⟩)), fun B n => H B _ (.inr (.inr ⟨some n, rfl⟩)), fun B W _ D d a => (h B W D d a).imp fun E ⟨x, y, z, k⟩ =>
    ⟨x, y, z, fun n => let ⟨_, i, k⟩ := k n; (H B _ (.inr (.inl i))).mono fun _ h a i => (h a i).imp fun f => .imp_left (k f)⟩, complete⟩, all, fun B _ i => H B _ (.inl i)⟩

end SteinbergForms.Filling.Stokes
