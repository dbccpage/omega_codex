import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.SmallHeights
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.UniqueBaseChange
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.SmallHeights.Main

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass FormsAsCovers.Powers FormsAsCovers.Tuples Filter Topology
open Grand (Arith)
open Grand.Volume (Exact)

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {ι I : Type} [Finite ι] [Countable I] (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, Complete (Ω i)]
  {k : ∀ i, SubField (Ω i)} {w : I → ℝ}

section

variable [IsCover F] {σ : ∀ i, SitedFieldEmbedding F.Sq (Ω i)} (h : ∀ i, IsGeneric (k i) (σ i))

def heights : HeightData Bool fun i => (k i ⊔ (σ i).range).lin where
  L b i := ((h i).surface.height b).L
  swaps b i :=
    let C := (h i).surface.curve b
    Roots.hasSwaps_of_swaps (K := C.k) (C.isLeg.rich.swaps_iff_le_exchangeable.2 fun _ _ X _ => RankTwoForms.Slopes.Plenty.old X) fun _ _ _ x => C.height.neutral x
  emb b i := ((h i).surface.height b).emb.total
  const i := (h i).surface.k
  const_packings i := (h i).surface.generic.rich.packings
  const_swaps i := let S := (h i).surface; S.generic.rich.swaps_iff_le_exchangeable.2 <| S.gen.ge.trans <| sup_le le_baseConstantPart <|
    range_le_of_legs fun b _ _ A => (S.generic.isLeg b).sup_range_le (SubField.sup_right ((S.σ.comp _).range_self A))
  const_neutral b i _ _ _ := ((h i).surface.height b).neutral

variable (w) in
def bounded : SubField (FieldUltraproduct 𝒰 Ω) := ((heights h).bounded 𝒰 fun _ => w).image (.uprod 𝒰 fun i => (k i ⊔ (σ i).range).incl)

theorem bounded_ultralimit_iff_eventually_small (pos : ∀ i, 0 < w i) {X : ∀ i, (Ω i).Sub ι} :
    bounded 𝒰 w h (ulim 𝒰 X) ↔ ∀ ε > 0, ∃ C > 0, ∀ᶠ i in 𝒰, (h i).Small (C * w i) ε (X i) := by
  let u := SitedFieldEmbedding.uprod 𝒰 fun i => (k i ⊔ (σ i).range).incl
  have mem (Y : ∀ i, (k i ⊔ (σ i).range).lin.Sub ι) : (heights h).bounded 𝒰 (fun _ => w) (ulim 𝒰 Y) ↔ ∀ b, Tame 𝒰 w fun i => (heights h).emb b i (Y i) := by
    simp [HeightData.bounded, boundedHeights_ulim_iff_tame pos]
  have near {Y : ∀ i, (k i ⊔ (σ i).range).lin.Sub ι} (e : u (ulim 𝒰 Y) = ulim 𝒰 X) {ε} (p : 0 < ε) : ∀ᶠ i in 𝒰, dist (SubField.incl _ (Y i)) (X i) ≤ ε :=
    (ultralimit_eq_iff.1 (by simpa [u] using e)).eventually_le_const p
  constructor
  · rintro ⟨Y, m, e⟩ ε p
    obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
    choose C le using fun b => (mem Y).1 m b _ (half_pos p)
    obtain ⟨D, D0, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun b => (tendsto_id.const_mul_atTop (half_pos p)).eventually_ge_atTop (C b))).exists
    refine ⟨D, D0, ((near e p).and (eventually_all.2 le)).mono fun i ⟨d, le⟩ => ⟨_, d, fun b => ?_⟩⟩
    obtain ⟨Z, z, d, l⟩ := le b
    have := pos i
    exact (tiltHt_le (by positivity) z ((heights h).emb b i (Y i))).trans (by linear_combination (div_le_iff₀ this).1 (l.trans (big b) : _ ≤ _ * D) + D * w i * d)
  · intro H
    obtain ⟨Y, -, e⟩ : u.range (ulim 𝒰 X) := (u.range.closed ι).closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
      obtain ⟨C, -, s⟩ := H _ (half_pos p)
      obtain ⟨Y, s⟩ := skolem.1 s
      refine ⟨_, u.range_self (ulim 𝒰 Y), lt_of_le_of_lt ?_ (half_lt_self p)⟩
      rw [dist_comm]
      simpa [u] using le_of_tendsto (tendsto_dist_ultralimit 𝒰 _ X) (s.mono fun _ => And.left)
    obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
    refine ⟨_, (mem Y).2 fun b ε p => ?_, e⟩
    obtain ⟨C, C0, s⟩ := H (ε / 3) (by positivity)
    refine ⟨ε / 3 * C, (s.and (near e (ε := ε / 3) (by positivity))).mono fun i ⟨⟨Z, d, low⟩, d'⟩ => ?_⟩
    have T0 := mul_pos C0 (pos i)
    obtain ⟨B, bdl, -, -, eq⟩ := exists_tiltHt T0.le (Class.top Neutral) (le_top (a := (heights h).emb b i Z))
    replace low := eq.trans_le (low b)
    have : dist B ((heights h).emb b i Z) ≤ ε / 3 := le_of_mul_le_mul_left (by linarith [ht_nonneg bdl]) T0
    have apart := dist_triangle_right (SubField.incl _ Z) (SubField.incl _ (Y i)) (X i)
    rw [Emb.dist_eq] at apart
    exact ⟨B, bdl, by grw [dist_triangle B ((heights h).emb b i Z), Emb.dist_eq]; linarith,
      (div_le_iff₀ (pos i)).2 (by linear_combination low + C * w i * dist_nonneg (x := B) (y := (heights h).emb b i Z))⟩

end

theorem uprod_mono {M : ∀ i, SubField (Ω i)} (l : ∀ i, k i ≤ M i) : .uprod 𝒰 k ≤ SubField.uprod 𝒰 M := fun _ _ _ ⟨X, h, x, e⟩ => ⟨X, h, fun i => l i (x i), e⟩

theorem closed_uprod (r : ∀ i, (k i).Rich) (closed : ∀ i, IsClosure (k i) (k i)) : IsClosure (.uprod 𝒰 k) (.uprod 𝒰 k) := by
  have := fun i => (r i).isRich_lin
  simpa only [SitedFieldEmbedding.range_uprod, SubField.range_incl] using Nullstellensatz.Imaginaries.isClosure_range IsRich.out
    (Nullstellensatz.theorem89Closed 𝒰 (k · |>.lin) (fun _ => IsRich.out) _ (FieldUltraproduct.ultra 𝒰 _) fun i => Remote.separablyClosed (Remote.isClosure_lin (closed i) (r i)))
    (.uprod 𝒰 fun i => (k i).incl)

theorem exists_dense {M : ∀ i, SubField (Ω i)} {J N : SubField (FieldUltraproduct 𝒰 Ω)} (rich : J.Rich) (le : J ≤ .uprod 𝒰 k) (alg : AlgClosedIn J (.uprod 𝒰 k))
    (r : ∀ i, (k i).Rich) (E : ∀ i, GalExt (k i) (M i) G) (cl : IsClosure J N) (sub : N ≤ .uprod 𝒰 M) :
      ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : IsTopologicalGroup Γ) (_ : CompactSpace Γ) (_ : T2Space Γ) (D : GalExt J N Γ)
        (a : (I → G) → Γ), DenseRange a ∧ ∀ {ι : Type} [Finite ι] g (X : ∀ i, (Ω i).Sub ι), (∀ i, M i (X i)) → N (ulim 𝒰 X) →
          D (a g) (ulim 𝒰 X) = ulim 𝒰 fun i => E i (g i) (X i) := by
  let u := SitedFieldEmbedding.uprod 𝒰 fun i => (M i).incl
  have eq : u.range = .uprod 𝒰 M := by simp only [u, SitedFieldEmbedding.range_uprod, SubField.range_incl]
  obtain ⟨Γ, _, _, _, _, _, ⟨D⟩⟩ := cl.1
  have facts := (Theory.out _).facts D rich
  have ex (g : I → G) : ∃ a, ∀ ⦃ι : Type⦄ [Finite ι] (X : ∀ i, (Ω i).Sub ι), (∀ i, M i (X i)) → N (ulim 𝒰 X) →
      D a (ulim 𝒰 X) = ulim 𝒰 fun i => E i (g i) (X i) := by
    let τ := u.transfer (.uprod 𝒰 fun i => (E i (g i)).toSitedFieldEmbedding)
    have t {ι : Type} [Finite ι] (X : ∀ i, (Ω i).Sub ι) (m : ∀ i, M i (X i)) : τ (ulim 𝒰 X) = ulim 𝒰 fun i => E i (g i) (X i) := by
      rw [show ulim 𝒰 X = u (ulim 𝒰 fun i => (M i).toLin (X i)) by simp [u, m], SitedFieldEmbedding.transfer_apply]; simp [m]
    obtain ⟨a, e⟩ := facts.conjugate (.refl _) (τ.restrict (sub.trans eq.ge)) (SitedFieldEmbedding.id _).toPoint (SitedFieldEmbedding.id _).toPoint fun _ _ _ j => by
      obtain ⟨X, _, x, rfl⟩ := le j
      exact (t X fun i => (E i).le (x i)).trans (congrArg _ (funext fun i => ((E i).fixed_iff.1 (x i)).2 _))
    exact ⟨a, fun _ _ X m n => (e n).symm.trans (t X m)⟩
  choose a act using ex
  let A := MonoidHom.mk' a fun g g' => D.faithful_action.eq fun _ _ X => N.incl.eq_iff.1 <| by
    have n := N.incl_mem X
    rw [D.incl_action, D.incl_action]
    obtain ⟨X, _, m, e⟩ := sub n
    rw [← e] at n ⊢
    rw [D.mul_apply _ _ n, act _ X m n, act _ X m n, act _ _ (fun i => (E i).mem _ (m i)) (act g X m n ▸ D.mem _ n)]
    exact congrArg _ (funext fun i => (E i).mul_apply _ _ (m i))
  refine ⟨Γ, _, _, ‹_›, ‹_›, ‹_›, D, a,
    fun g => facts.subgroup A.range.isClosed_topologicalClosure fun ι _ X n fix => (D.fixed_iff.1 (alg ?_ (.of_mem cl.1 n))).2 g, fun g X => act g X⟩
  obtain ⟨X, _, m, rfl⟩ := sub n
  choose g _ max using fun i => isCompact_univ.exists_isMaxOn Set.univ_nonempty ((continuous_const (y := X i)).dist ((E i).continuous (m i))).continuousOn
  choose Y y d using fun i => ((Theory.out _).facts (E i) (r i)).near_fixed (m i) fun g => max i (Set.mem_univ g)
  have zero := ultralimit_eq_iff.1 ((fix _ (A.range.le_topologicalClosure ⟨g, rfl⟩)).symm.trans (act g X m n))
  exact ⟨Y, inferInstance, y, (ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) d (by simpa using zero.const_mul 2))).symm⟩

variable [∀ i, Products (Ω i)] [∀ i, Exact (k i)]

theorem isBounded [IsCover F] {σ : ∀ i, SitedFieldEmbedding F.Sq (Ω i)} (h : ∀ i, IsGeneric (k i) (σ i)) (pos : ∀ i, 0 < w i) : IsBounded 𝒰 k σ w (bounded 𝒰 w h) := by
  let u := SitedFieldEmbedding.uprod 𝒰 fun i => (k i ⊔ (σ i).range).incl
  have eq : u.range = .uprod 𝒰 fun i => k i ⊔ (σ i).range := by simp only [u, SitedFieldEmbedding.range_uprod, SubField.range_incl]
  have fraction {x : ∀ i, Op (Ω i)} (m : bounded 𝒰 w h (ulim 𝒰 fun i => (x i).graph)) ε (p : 0 < ε) :
      ∃ C, ∀ᶠ i in 𝒰, IsFraction (k i) (σ i) (C * w i) ε (x i) := by
    obtain ⟨δ, δ0, H⟩ := ratio_of_small F p
    obtain ⟨C, C0, s⟩ := (bounded_ultralimit_iff_eventually_small 𝒰 h pos).1 m δ δ0
    exact ⟨8 * C, s.mono fun i s => mul_assoc 8 C (w i) ▸ H (h i) (mul_pos C0 (pos i)) s⟩
  refine ⟨?_, ((SubField.gc u).monotone_l le_top).trans eq.le, (heights h).bounded_heights_rich.image u,
    eq ▸ ((heights h).algClosedIn_bounded fun _ => pos).image u, fun H => (bounded_ultralimit_iff_eventually_small 𝒰 h pos).2 fun ε p => ?_, 
    fun m ε p => (fraction m ε p).imp fun _ h => h.mono fun _ => IsFraction.isRatio, fraction, fun m ε p => ?_⟩
  · rintro _ _ _ ⟨X, _, x, rfl⟩
    refine (bounded_ultralimit_iff_eventually_small 𝒰 h pos).2 fun ε p => ⟨1, one_pos, .of_forall fun i => ?_⟩
    obtain ⟨Y, e⟩ := (k i ⊔ (σ i).range).exists_incl (SubField.sup_left (x i))
    have := pos i
    exact ⟨Y, by simp [e, p.le], fun b => (tiltHt_neutral (by positivity)
      (((h i).surface.height b).neutral (show k i (SubField.incl _ Y) from e ▸ x i))).trans_le (by positivity)⟩
  · obtain ⟨γ, g, (g1 : γ ≤ _), l⟩ := RankTwoForms.Slopes.exists_small ((RankTwoForms.Slopes.small (ε := 1 / 2) id).and (RankTwoForms.Slopes.small (ε := ε) (28 * ·)))
    obtain ⟨C, C0, c⟩ := H (γ ^ 2) (by positivity)
    exact ⟨C, C0, c.mono fun i c => ((h i).small_graph_of_sq_approximation (mul_pos C0 (pos i)) g (by linarith) c).mono (mul_pos C0 (pos i)).le l⟩
  · obtain ⟨δ, δ0, H⟩ := range_of_small F p
    obtain ⟨C, C0, s⟩ := (bounded_ultralimit_iff_eventually_small 𝒰 h pos).1 m δ δ0
    exact ⟨8 * C, s.mono fun i s => mul_assoc 8 C (w i) ▸ H (h i) (mul_pos C0 (pos i)) s⟩

theorem exists_isBounded [IsCover F] {σ : ∀ i, SitedFieldEmbedding F.Sq (Ω i)} (h : ∀ i, IsGeneric (k i) (σ i)) (pos : ∀ i, 0 < w i) : ∃ J, IsBounded 𝒰 k σ w J :=
  ⟨_, isBounded 𝒰 h pos⟩

theorem IsBounded.exists_closure {σ : ∀ i, SitedFieldEmbedding (CoverField.closure L).Sq (Ω i)} {J} (b : IsBounded 𝒰 k (fun i => (σ i).comp (toClosure F)) w J)
    (h : ∀ i, IsGeneric (k i) (σ i)) (closed : ∀ i, IsClosure (k i) (k i)) (E : ∀ i, GalExt (square F (k i) (σ i)) (k i ⊔ (σ i).range) G) :
    ∃ N ≤ .uprod 𝒰 fun i => k i ⊔ (σ i).range, IsClosure J N ∧ Nullstellensatz.SeparablyClosed N.lin ∧
      ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : IsTopologicalGroup Γ) (_ : CompactSpace Γ) (_ : T2Space Γ) (D : GalExt J N Γ)
        (a : (I → G) → Γ), DenseRange a ∧ ∀ {ι : Type} [Finite ι] g (X : ∀ i, (Ω i).Sub ι), (∀ i, (k i ⊔ (σ i).range) (X i)) → N (ulim 𝒰 X) →
          D (a g) (ulim 𝒰 X) = ulim 𝒰 fun i => E i (g i) (X i) :=
  let ⟨N, sub, cl⟩ := (closed_uprod 𝒰 (h · |>.sup_property_of_left) fun i => (h i).closed (closed i)).exists_closure_le b.rich (b.le.trans (uprod_mono 𝒰 (E · |>.le)))
  ⟨N, sub, cl, Remote.separablyClosed (Remote.isClosure_lin cl b.rich), exists_dense 𝒰 b.rich b.le b.closed (fun i => ((h i).restrict F).sup_property_of_left) E cl sub⟩

end FormsAsCovers.Summit.Closed
