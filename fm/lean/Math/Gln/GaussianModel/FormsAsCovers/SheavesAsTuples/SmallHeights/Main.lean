import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.SmallHeights.AlgebraicElements
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.SmallHeights.ScaleFields

noncomputable section
namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Asymptotics Lin.Sub
open GaussianFoundations.Roots (neutralSubfield)

variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]

theorem algClosedIn_neutrals {K : Lin} [World K] (s : (Neutral : Class K).HasSwaps) : AlgClosedIn (neutralSubfield K) ⊤ :=
  .of_lie (Roots.rich_neutrals_of_hasSwaps s) fun _ _ _ j _ _ _ _ _ _ E _ _ _ _ m =>
    ((neutralSubfield K).preimage_image j).le (E.fixed_iff.2 ⟨m, Roots.fixed_of_mem E s m⟩)

section
variable {L : I → Lin} [∀ i, World (L i)] {w : I → ℝ}

namespace Heights

theorem closedIn_bounded (s : ∀ i, (Neutral : Class (L i)).HasSwaps) (pos : ∀ i, 0 < w i) :
    AlgClosedIn (smallHeights 𝒰 L w) (boundedHeights 𝒰 L w) := by
  obtain ⟨S⟩ := nonempty_scale 𝒰 L pos
  rw [S.small_eq, S.bounded_eq]
  exact (algClosedIn_neutrals (S.Λ.hasSwaps_neutral s)).image S.σ

theorem exists_least {K : Lin} [World K] (X : K.Sub ι) {ε c : ℝ} (p : 0 < ε) (q : 0 < c) :
    ∃ Y, Bdl Y ∧ dist X Y < ε ∧ ∀ Z, Bdl Z → dist X Z < ε → ht Y ≤ ht Z + c := by
  obtain ⟨Y, y⟩ := Degrees.dense.exists_dist_lt X p
  obtain ⟨_, ⟨Y, y, rfl⟩, l⟩ := Real.lt_sInf_add_pos (s := (ht ·) '' {Y | Bdl Y ∧ dist X Y < ε}) ⟨_, Y, y, rfl⟩ q
  refine ⟨Y, y.1, y.2, fun Z b d => l.le.trans (add_le_add (csInf_le ⟨0, ?_⟩ ⟨Z, ⟨b, d⟩, rfl⟩) le_rfl)⟩
  rintro _ ⟨Z, z, rfl⟩; exact ht_nonneg z.1

theorem exists_scale (pos : ∀ i, 0 < w i) (A : (FieldUltraproduct 𝒰 L).Sub ι) {ε : ℝ} (p : 0 < ε) :
    ∃ (v : I → ℝ) (B : _), (∀ i, 0 < v i) ∧ w =O[𝒰] v ∧ boundedHeights 𝒰 L v B ∧ dist A B ≤ ε ∧ (smallHeights 𝒰 L v A → v =O[𝒰] w) := by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq A
  obtain ⟨T, c, o⟩ := HasLim.exists_on X
  choose Y b d least using fun i => exists_least (X i) p (pos i)
  obtain ⟨g, F, fix, f, -, on⟩ := Limit.exists_gather c fun i => on_univ (Y i)
  have := HasLim.of_on f on
  have h0 i := ht_nonneg (b i)
  have v0 i : 0 < ht (Y i) + w i := add_pos_of_nonneg_of_pos (h0 i) (pos i)
  refine ⟨fun i => ht (Y i) + w i, ulim 𝒰 fun i => perm (g i) (Y i), v0, .of_norm_le fun i => ?_,
    heightField_ultralimit (fun i => Invariant.bdl_perm _ (b i)) (IsBigO.of_norm_le fun i => ?_), dist_ultralimit_le (.of_forall fun i => ?_), fun m => ?_⟩
  · rw [Real.norm_of_nonneg (pos i).le]; linarith [h0 i]
  · rw [Invariant.ht_perm _ (b i), Real.norm_of_nonneg (h0 i)]; linarith [pos i]
  · rw [← On.fixed (o i) (fix i), Emb.dist_eq]; exact (d i).le
  obtain ⟨Z, _, z, small, e⟩ := (smallHeights_iff v0).1 m
  refine .of_bound 4 ?_
  filter_upwards [small.bound one_half_pos, (ultralimit_eq_iff.1 e.symm).eventually_lt_const p] with i l near
  rw [Real.norm_of_nonneg (v0 i).le] at l ⊢
  rw [Real.norm_of_nonneg (pos i).le]
  linarith [least i _ (z i) near, Real.le_norm_self (ht (Z i))]

omit [Unbounded (𝒰 : Filter I)] in
theorem isBigO_or_isLittleO (v w : I → ℝ) : v =O[𝒰] w ∨ w =o[𝒰] v :=
  or_iff_not_imp_left.2 fun n => .of_bound fun c p => (𝒰.em _).resolve_right fun h =>
    n (.of_bound c⁻¹ (h.mono fun _ l => (le_inv_mul_iff₀ p).2 (not_le.1 l).le))

end Heights
open Heights

theorem algClosedIn_smallHeights (s : ∀ i, (Neutral : Class (L i)).HasSwaps) (pos : ∀ i, 0 < w i) :
    AlgClosedIn (smallHeights 𝒰 L w) ⊤ := by
  have r v : (smallHeights 𝒰 L v).Rich := rich_of_smallHeights_le s le_rfl
  refine .of_lie (r w) fun Ω _ _ j N G _ _ _ _ E lie ι _ A m => ?_
  have a : AlgOver (smallHeights 𝒰 L w) A := ⟨Ω, inferInstance, inferInstance, j, N, E.isGaloisExt, m⟩
  have mono {u v : I → ℝ} (l : u =O[𝒰] v) := (SubField.image_le_image j).2 (smallHeights_mono (L := L) l)
  obtain ⟨ε, p, gap⟩ := exists_gap E ((r w).image j) lie (fun v : {v : I → ℝ // w =O[𝒰] v} => (smallHeights 𝒰 L v.1).image j)
    (fun v => mono v.2) (fun u v => (isBigO_or_isLittleO u.1 v.1).imp mono fun l => mono l.isBigO) m
  obtain ⟨v, B, v0, l, b, d, least⟩ := Heights.exists_scale pos A (ε := ε / 5) (by positivity)
  obtain ⟨C, c, near⟩ := (closedIn_bounded s v0).exists_near (r v) small_le_bounded (a.mono (r w) (smallHeights_mono l)) b
  have small : smallHeights 𝒰 L v A :=
    (SubField.preimage_image j).le (gap ⟨v, l⟩ (j C) ⟨C, c, rfl⟩ (by linarith [j.dist_eq A C]))
  exact smallHeights_mono (least small) small

theorem boundedHeights_eq_iInf (pos : ∀ i, 0 < w i) :
    boundedHeights 𝒰 L w = ⨅ v : {v : I → ℝ // (∀ i, 0 < v i) ∧ w =o[𝒰] v}, smallHeights 𝒰 L v.1 := by
  refine le_antisymm (le_iInf fun v => bounded_le_small v.2.2) fun ι _ A m =>
    ((boundedHeights 𝒰 L w).closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨v, B, v0, -, b, d, least⟩ := Heights.exists_scale pos A (half_pos p)
  exact ⟨B, boundedHeights_mono ((isBigO_or_isLittleO v w).elim id fun l => least (SubField.iInf_apply.1 m ⟨v, v0, l⟩)) b, by linarith⟩

theorem algClosedIn_boundedHeights (s : ∀ i, (Neutral : Class (L i)).HasSwaps) (pos : ∀ i, 0 < w i) :
    AlgClosedIn (boundedHeights 𝒰 L w) ⊤ := by
  have r : (boundedHeights 𝒰 L w).Rich := rich_of_smallHeights_le s small_le_bounded
  rw [boundedHeights_eq_iInf pos] at r ⊢
  exact .iInf (fun v => algClosedIn_smallHeights s v.2.1) r

end

structure HeightData (A : Type) (K : I → Lin) [∀ i, Tensor (K i)] where
  L : A → I → Lin
  [world : ∀ a i, World (L a i)]
  swaps (a i) : (Neutral : Class (L a i)).HasSwaps
  emb (a i) : SitedFieldEmbedding (K i) (L a i)
  const (i) : SubField (K i)
  const_packings (i) : (const i).HasPackings
  const_swaps (i) : (const i).Swaps ⊤
  const_neutral (a i) {ι : Type} [Finite ι] {X : (K i).Sub ι} : const i X → Neutral (emb a i X)

attribute [instance] HeightData.world

namespace HeightData
variable {A : Type} {K : I → Lin} [∀ i, Tensor (K i)] (H : HeightData A K) {w : A → I → ℝ}

variable (𝒰 w) in
def small : SubField (FieldUltraproduct 𝒰 K) := ⨅ a, (smallHeights 𝒰 (H.L a) (w a)).preimage (.uprod 𝒰 (H.emb a))

variable (𝒰 w) in
def bounded : SubField (FieldUltraproduct 𝒰 K) := ⨅ a, (boundedHeights 𝒰 (H.L a) (w a)).preimage (.uprod 𝒰 (H.emb a))

omit [Unbounded (𝒰 : Filter I)] in
theorem rich_of_small_le₂ {k : SubField (FieldUltraproduct 𝒰 K)} (l : H.small 𝒰 w ≤ k) : k.Rich :=
  Heights.rich_of_uprod_le H.const_packings H.const_swaps <| le_trans (le_iInf fun a => by
    rintro _ _ _ ⟨X, _, c, rfl⟩
    rw [SubField.preimage_apply, SitedFieldEmbedding.uprod_ultralimit]
    exact smallHeights_of_neutral fun i => H.const_neutral a i (c i)) l

omit [Unbounded (𝒰 : Filter I)] in
theorem bounded_heights_rich : (H.bounded 𝒰 w).Rich := H.rich_of_small_le₂ (w := w) (iInf_mono fun _ _ _ _ m => small_le_bounded m)

theorem algClosedIn_small (pos : ∀ a i, 0 < w a i) : AlgClosedIn (H.small 𝒰 w) ⊤ := fun _ _ _ _ x =>
  SubField.iInf_apply.2 fun a => algClosedIn_smallHeights (H.swaps a) (pos a) trivial (x.map (H.rich_of_small_le₂ le_rfl) _ (iInf_le _ a))

theorem algClosedIn_bounded (pos : ∀ a i, 0 < w a i) : AlgClosedIn (H.bounded 𝒰 w) ⊤ := fun _ _ _ _ x =>
  SubField.iInf_apply.2 fun a => algClosedIn_boundedHeights (H.swaps a) (pos a) trivial (x.map H.bounded_heights_rich _ (iInf_le _ a))

end HeightData
end FormsAsCovers.Tuples
