import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.SmallHeights.Defs
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Limit.Swaps
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.AlgebraicallyClosed

noncomputable section
namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Asymptotics Lin.Sub
open GaussianFoundations.Roots (neutralSubfield)

variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, World (L i)] {v w : I → ℝ} {P Q : (I → ℝ) → Prop}
  {X : ∀ i, (L i).Sub ι} {A : (FieldUltraproduct 𝒰 L).Sub ι}

theorem heightField_ultralimit [HasLim X] (b : ∀ i, Bdl (X i)) (h : P fun i => ht (X i)) : heightField 𝒰 L P (ulim 𝒰 X) :=
  SubField.sInf_apply.2 fun _ m => m ι X b h

theorem heightField_le {F : SubField (FieldUltraproduct 𝒰 L)}
    (h : ∀ (ι : Type) [Finite ι] (X : ∀ i, (L i).Sub ι) [HasLim X], (∀ i, Bdl (X i)) → P (fun i => ht (X i)) → F (ulim 𝒰 X)) :
    heightField 𝒰 L P ≤ F := sInf_le h

theorem heightField_mono (l : ∀ h, P h → Q h) : heightField 𝒰 L P ≤ heightField 𝒰 L Q :=
  heightField_le fun _ _ _ _ b h => heightField_ultralimit b (l _ h)

theorem smallHeights_mono (l : v =O[𝒰] w) : smallHeights 𝒰 L v ≤ smallHeights 𝒰 L w := heightField_mono fun _ h => h.trans_isBigO l
theorem boundedHeights_mono (l : v =O[𝒰] w) : boundedHeights 𝒰 L v ≤ boundedHeights 𝒰 L w := heightField_mono fun _ h => h.trans l
theorem small_le_bounded : smallHeights 𝒰 L w ≤ boundedHeights 𝒰 L w := heightField_mono fun _ h => h.isBigO
theorem bounded_le_small (l : v =o[𝒰] w) : boundedHeights 𝒰 L v ≤ smallHeights 𝒰 L w := heightField_mono fun _ h => h.trans_isLittleO l

theorem boundedHeights_ulim_of_isBigO [HasLim X] (b : ∀ i, Bdl (X i)) (h : (fun i => ht (X i)) =O[𝒰] w) : boundedHeights 𝒰 L w (ulim 𝒰 X) :=
  heightField_ultralimit b h

theorem smallHeights_of_littleO [HasLim X] (b : ∀ i, Bdl (X i)) (h : (fun i => ht (X i)) =o[𝒰] w) : smallHeights 𝒰 L w (ulim 𝒰 X) :=
  heightField_ultralimit b h

theorem smallHeights_of_neutral [HasLim X] (n : ∀ i, Neutral (X i)) : smallHeights 𝒰 L w (ulim 𝒰 X) :=
  smallHeights_of_littleO (fun i => (n i).1) (by simp only [fun i => (n i).2]; exact isLittleO_zero _ _)

theorem Heights.rich_of_uprod_le {K : I → Lin} [∀ i, Tensor (K i)] {c : ∀ i, SubField (K i)} (p : ∀ i, (c i).HasPackings)
    (s : ∀ i, (c i).Swaps ⊤) {k : SubField (FieldUltraproduct 𝒰 K)} (l : .uprod 𝒰 c ≤ k) : k.Rich :=
  ⟨(SubField.HasPackings.uprod p).mono l, (SubField.Swaps.uprod s).mono l (by simp)⟩

theorem rich_of_smallHeights_le (s : ∀ i, (Neutral : Class (L i)).HasSwaps) {k : SubField (FieldUltraproduct 𝒰 L)} (l : smallHeights 𝒰 L w ≤ k) : k.Rich :=
  Heights.rich_of_uprod_le (c := fun i => neutralSubfield (L i)) (fun i => (Roots.rich_neutrals_of_hasSwaps (s i)).1) (fun i => .of_hasSwaps (s i)) <| by
    rintro _ _ _ ⟨X, _, n, rfl⟩; exact l (smallHeights_of_neutral n)

namespace Heights

variable (𝒰 L w) in
structure Scale where
  K : Lin
  [world : World K]
  Λ : EquivariantLimit 𝒰 L w K
  [diagonal : Λ.Diagonal]
  σ : SitedFieldEmbedding K (FieldUltraproduct 𝒰 L)
  eq {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} [HasLim X] {Y} : Λ.To X Y → σ Y = ulim 𝒰 X

attribute [instance] Scale.world Scale.diagonal

variable (𝒰 L) in
theorem nonempty_scale [Unbounded (𝒰 : Filter I)] (pos : ∀ i, 0 < w i) : Nonempty (Scale 𝒰 L w) := by
  obtain ⟨K, _, ⟨Λ⟩⟩ := EquivariantLimit.exists_equivariantLimit 𝒰 L pos
  have : Λ.Diagonal := ⟨inferInstance⟩
  have ex {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ X, HasLim X ∧ Λ.To X Y :=
    let ⟨X, _, t, c, o⟩ := Λ.exists_to_on Y; ⟨X, .of_on c o, t⟩
  let f {ι : Type} [Finite ι] (Y : K.Sub ι) := ulim 𝒰 (ex Y).choose
  have eq {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} [HasLim X] {Y} (t : Λ.To X Y) : f Y = ulim 𝒰 X :=
    have := (ex Y).choose_spec.1; ultralimit_eq_iff.2 ((ex Y).choose_spec.2.dist_zero t)
  refine ⟨⟨K, Λ, ⟨⟨.mk' f (fun Y Y' => ?_) (fun m Y => ?_) fun m Y => ?_, fun Y => ?_⟩, fun g Y => ?_⟩, eq⟩⟩ <;> obtain ⟨X, _, t⟩ := ex Y
  · obtain ⟨X', _, t'⟩ := ex Y'
    rw [eq t, eq t', eq (t.inf t'), ultralimit_inf]
  · rw [eq t, eq (t.map m), ultralimit_map₂]
  · rw [eq t, eq (t.comap m), ultralimit_comap]
  · change rk (f Y) = _
    rw [eq t, rk_ultralimit_eq t.tendsto_rk]
  · change f (perm g Y) = perm g (f Y)
    rw [eq t, eq (Λ.to_perm g t), ultralimit_perm]

namespace Scale
variable (S : Scale 𝒰 L w)

theorem exists_best {Y : S.K.Sub ι} (b : Bdl Y) : ∃ X, HasLim X ∧ S.Λ.Best X Y := by
  obtain ⟨T, c, o⟩ := exists_on Y
  obtain ⟨F, f, i, d⟩ := Limit.exists_infinite c
  obtain ⟨X, t, o⟩ := S.Λ.exists_best_on (F := T ∪ F) b o Set.subset_union_left (i.mono fun x m => ⟨.inr m, Set.disjoint_left.1 d m⟩)
  exact ⟨X, .of_on (c.union f) o, t⟩

theorem exists_to [HasLim X] (b : ∀ i, Bdl (X i)) (h : (fun i => ht (X i)) =O[𝒰] w) : ∃ Y, S.Λ.To X Y := by
  obtain ⟨T, c, o⟩ := HasLim.exists_on X
  obtain ⟨C, h⟩ := h.bound
  refine S.Λ.exists_lim_of_on c o (.of_ht_le (C := C) (h.mono fun i l => ⟨b i, (div_le_iff₀ (S.Λ.pos i)).2 ?_⟩))
  rw [Real.norm_of_nonneg (S.Λ.pos i).le] at l
  exact (le_abs_self _).trans l

theorem exists_small {Y : S.K.Sub ι} (n : Neutral Y) :
    ∃ X, HasLim X ∧ (∀ i, Bdl (X i)) ∧ (fun i => ht (X i)) =o[𝒰] w ∧ ulim 𝒰 X = S.σ Y :=
  let ⟨X, x, t⟩ := S.exists_best n.1
  ⟨X, x, t.bdl, (isLittleO_iff_tendsto fun i h => absurd h (S.Λ.pos i).ne').2 (by simpa only [n.2] using t.tendsto_ht), (S.eq t.lim).symm⟩

theorem mem_closure (Y : S.K.Sub ι) :
    S.σ Y ∈ closure {A | ∃ X, HasLim X ∧ (∀ i, Bdl (X i)) ∧ (fun i => ht (X i)) =O[𝒰] w ∧ ulim 𝒰 X = A} :=
  map_mem_closure S.σ.isometry.continuous (Degrees.dense Y) fun _ b =>
    let ⟨X, x, t⟩ := S.exists_best b
    ⟨X, x, t.bdl, isBigO_of_div_tendsto_nhds (.of_forall fun i h => absurd h (S.Λ.pos i).ne') _ t.tendsto_ht, (S.eq t.lim).symm⟩

theorem small_eq : smallHeights 𝒰 L w = (neutralSubfield S.K).image S.σ := by
  refine le_antisymm (heightField_le fun ι _ X _ b h => ?_) fun ι _ A m => ?_
  · obtain ⟨Y, t⟩ := S.exists_to b h.isBigO
    exact ⟨Y, neutral_iff_le.2 (t.ht_le_of_tendsto (.of_forall fun i => ⟨b i, le_rfl⟩) h.tendsto_div_nhds_zero), S.eq t⟩
  · obtain ⟨Y, n, rfl⟩ := SubField.image_apply.1 m
    obtain ⟨X, _, b, h, e⟩ := S.exists_small n
    rw [← e]; exact heightField_ultralimit b h

theorem bounded_eq : boundedHeights 𝒰 L w = S.σ.range := by
  refine le_antisymm (heightField_le fun ι _ X _ b h => ?_) (S.σ.range_le.2 fun ι _ Y => ?_)
  · exact S.σ.range_apply.2 ((S.exists_to b h).imp fun _ => S.eq)
  · refine closure_minimal ?_ ((boundedHeights 𝒰 L w).closed ι) (S.mem_closure Y)
    rintro _ ⟨X, _, b, h, rfl⟩; exact boundedHeights_ulim_of_isBigO b h

end Scale
end Heights

variable [Unbounded (𝒰 : Filter I)] (pos : ∀ i, 0 < w i)
include pos

theorem smallHeights_iff : smallHeights 𝒰 L w A ↔ ∃ X, HasLim X ∧ (∀ i, Bdl (X i)) ∧ (fun i => ht (X i)) =o[𝒰] w ∧ ulim 𝒰 X = A := by
  obtain ⟨S⟩ := Heights.nonempty_scale 𝒰 L pos
  refine ⟨fun m => ?_, by rintro ⟨X, _, b, h, rfl⟩; exact heightField_ultralimit b h⟩
  obtain ⟨Y, n, rfl⟩ := S.small_eq.le m
  exact S.exists_small n

theorem boundedHeights_iff :
    boundedHeights 𝒰 L w A ↔ A ∈ closure {A | ∃ X, HasLim X ∧ (∀ i, Bdl (X i)) ∧ (fun i => ht (X i)) =O[𝒰] w ∧ ulim 𝒰 X = A} := by
  obtain ⟨S⟩ := Heights.nonempty_scale 𝒰 L pos
  refine ⟨fun m => ?_, fun m => closure_minimal ?_ ((boundedHeights 𝒰 L w).closed ι) m⟩
  · obtain ⟨Y, -, rfl⟩ := S.bounded_eq.le m
    exact S.mem_closure Y
  · rintro _ ⟨X, _, b, h, rfl⟩; exact boundedHeights_ulim_of_isBigO b h

theorem boundedHeights_ulim_iff_tame [HasLim X] : boundedHeights 𝒰 L w (ulim 𝒰 X) ↔ Tame 𝒰 w X := by
  obtain ⟨S⟩ := Heights.nonempty_scale 𝒰 L pos
  obtain ⟨T, c, o⟩ := HasLim.exists_on X
  rw [S.bounded_eq, SitedFieldEmbedding.range_apply]
  refine ⟨fun ⟨Y, e⟩ => ?_, fun h => (S.Λ.exists_lim_of_on c o h).imp fun _ => S.eq⟩
  obtain ⟨Z, _, t, c, o⟩ := S.Λ.exists_to_on Y
  have := HasLim.of_on c o
  exact (t.congr_dist (ultralimit_eq_iff.1 (e.symm.trans (S.eq t)))).tame

end FormsAsCovers.Tuples
