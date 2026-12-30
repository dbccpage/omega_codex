import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.SmallHeightOperators
import Gln.GaussianModel.FormsAsCovers.RankModules.Ultraproducts.Operators

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass FormsAsCovers.Powers Filter Topology
open Grand (Arith)
open Grand.Volume (Exact)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] {F : CoverField L} [IsCover F] {k E : SubField Ω} {σ : SitedFieldEmbedding F.Sq Ω}
  {T γ δ ε : ℝ} {X : Ω.Sub ι}

def IsGeneric.Small (h : IsGeneric k σ) (T ε : ℝ) (X : Ω.Sub ι) : Prop :=
  ∃ Y, dist ((k ⊔ σ.range).incl Y) X ≤ ε ∧ ∀ b, tiltHt T ((h.surface.height b).emb Y) ≤ ε * T

theorem IsGeneric.Small.mono {h : IsGeneric k σ} (s : h.Small T δ X) (z : 0 ≤ T) (l : δ ≤ ε) : h.Small T ε X :=
  s.imp fun _ s => ⟨s.1.trans l, fun b => (s.2 b).trans (by gcongr)⟩

variable [Products Ω] [Exact k]

theorem exact_preimage (l : k ≤ E) : Exact (k.preimage E.incl) := by
  have := (Exact.hasProducts k l).lin
  refine ⟨(RankTwoForms.Slopes.plenty l Exact.packings ((Tuples.Sum.swaps_of_exact k).mono le_rfl le_top)).rich.packings, fun t _ c g R r fix => ?_⟩
  obtain ⟨θ, m, u, o, h⟩ := Exact.exchanges (k := k) _ (Set.subset_univ _) (c.image fun a => ⟨E.incl a.X⟩) g R r fix
  obtain ⟨x, rfl⟩ := (range_graph_iff E.incl).1 (E.range_incl.ge (l m))
  rw [graph_ofFEmb] at m h
  exact ⟨x, m, isUnit_iff_rank.2 (by simpa using isUnit_iff_rank.1 u), (OpHom.lies_iff _).1 o,
    fun a i => E.incl.eq_iff.1 (by rw [map_turn, SitedFieldEmbedding.map_perm]; exact h _ ⟨a, i, rfl⟩)⟩

instance instProductsLinMaxSubFieldRange : Products (k ⊔ σ.range).lin := (Exact.hasProducts k le_sup_left).lin

namespace IsGeneric

variable (h : IsGeneric k σ)

instance : Exact h.surface.k := exact_preimage le_sup_left

local notation "incl" => OpHom.ofFEmb (SubField.incl (k ⊔ SitedFieldEmbedding.range σ))

omit [IsCover F] in
theorem mem_span_iff {S : Set (Op F.Sq)} {x : Op Ω} : x ∈ Submodule.span (Op k.lin)ᵐᵒᵖ (OpHom.ofFEmb σ '' S) ↔
    ∃ y ∈ Submodule.span (Op h.surface.k.lin)ᵐᵒᵖ (OpHom.ofFEmb h.surface.σ '' S), incl y = x := by
  have e s : incl (OpHom.ofFEmb h.surface.σ s) = OpHom.ofFEmb σ s := Op.graph_inj.1 (by simp)
  constructor
  · intro m
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨s, m, rfl⟩ := m; exact ⟨_, Submodule.subset_span ⟨s, m, rfl⟩, e s⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add _ _ _ _ u v => obtain ⟨⟨a, p, rfl⟩, b, q, rfl⟩ := And.intro u v; exact ⟨a + b, add_mem p q, by rw [map_add]⟩
    | smul c _ _ a =>
      obtain ⟨a, p, rfl⟩ := a
      have m := (Grand.Volume.const_iff k).2 ⟨c.unop, rfl⟩
      obtain ⟨d, q⟩ := (range_graph_iff (k ⊔ σ.range).incl).1 ((SubField.range_incl _).ge (SubField.sup_left m))
      rw [← q, graph_ofFEmb] at m
      obtain ⟨d, rfl⟩ := (Grand.Volume.const_iff h.surface.k).1 m
      exact ⟨MulOpposite.op d • a, Submodule.smul_mem _ _ p, by rw [Grand.Variety.smul_eq, Grand.Variety.smul_eq, map_mul, MulOpposite.unop_op, q]⟩
  · rintro ⟨y, m, rfl⟩
    obtain ⟨f, c⟩ := exists_constHom (k₀ := h.surface.k) (k := k) (σ := (k ⊔ σ.range).incl) id
    simpa [Set.image_image, e] using Grand.Variety.map_mem_span f (incl).toRingHom.toAddMonoidHom (by simp [c]) m

omit [IsCover F] in
theorem spanned {α : Type} {a : α → Op (k ⊔ σ.range).lin} {b : α → Op Ω} (s : Spanned h.surface.k h.surface.σ T a) (e : ∀ i, ∃ j, incl (a j) = b i) :
    Spanned k σ T b :=
  let ⟨X, S, stock, size, r, one, m⟩ := s; ⟨X, S, stock, size, r, one, fun i => (e i).elim fun j e => h.mem_span_iff.2 ⟨_, m j, e⟩⟩

theorem small_graph_of_sq_approximation (T0 : 0 < T) (g : 0 < γ) (g1 : γ < 1) {x} (c : IsNearSmallCombination k σ T (γ ^ 2) x) : h.Small T (28 * γ) x.graph := by
  obtain ⟨X, S, size, r, one, _, mem, near⟩ := c
  obtain ⟨a, m, rfl⟩ := h.mem_span_iff.1 mem
  exact ⟨a.graph, by rw [← graph_ofFEmb, dist_comm, Op.dist_graph]; nlinarith, fun b => h.surface.tilt_span_le b T0 g g1 size r one m⟩

end IsGeneric

variable (F)

theorem ratio_of_small (p : 0 < ε) : ∃ δ > 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ)
    {T} {x : Op Ω}, 0 < T → h.Small T δ x.graph → IsFraction k σ (8 * T) ε x := by
  obtain ⟨δ, δ0, H⟩ := eventually_isRatio F (half_pos p)
  obtain ⟨η, η0, (a : η ≤ _), (b : η ≤ _)⟩ := RankTwoForms.Slopes.exists_small ((RankTwoForms.Slopes.small (ε := δ / 4) id).and (RankTwoForms.Slopes.small (ε := ε / 4) id))
  refine ⟨η, η0, fun {Ω} _ _ _ k _ σ h T x T0 ⟨Y, near, low⟩ R count => ?_⟩
  let i := (k ⊔ σ.range).incl
  obtain ⟨y, le⟩ := Labels.exists_near_graph Y
  have d : dist y.graph Y ≤ 3 * η := by
    have r := (abs_le.1 ((abs_rk_sub_le _ _).trans near)).1
    have z := (abs_le.1 ((abs_rk_sub_le _ _).trans (dist_inf_inf (i Y) (Lin.Sub.ker .fst) x.graph (Lin.Sub.ker .fst)))).2
    rw [show x.graph ⊓ Lin.Sub.ker .fst = ⊥ by ext v; simp [Lin.Sub.mem_iff_rel, funext_iff, Unique.forall_iff]; grind, rk_bot, dist_self] at z
    rw [← i.rk_eq, Hom.map_inf, show i (Lin.Sub.ker .fst) = Lin.Sub.ker .fst by simp] at le
    rw [dist_comm, dist_eq_two_mul_excess]
    simp at r ⊢
    linarith
  obtain ⟨a, b, s, off, big, eq⟩ := H h.surface y T0 (fun c => by
    grw [tiltHt_le_add T0.le _ ((h.surface.height c).emb Y), low c, (h.surface.height c).emb.dist_eq trivial trivial, d]; nlinarith) R count
  have far := dist_triangle (i y.graph) (i Y) x.graph
  rw [Emb.dist_eq, ← graph_ofFEmb, dist_comm, Op.dist_graph] at far
  refine ⟨OpHom.ofFEmb i a, OpHom.ofFEmb i b, h.spanned s (Fin.forall_fin_two.2 ⟨⟨0, rfl⟩, 1, rfl⟩), (OpHom.lies_iff _).2 off, by simp; linarith, ?_⟩
  rw [show x * OpHom.ofFEmb i b - OpHom.ofFEmb i a = (x - OpHom.ofFEmb i y) * OpHom.ofFEmb i b + OpHom.ofFEmb i (y * b - a) by simp [sub_mul]]
  grw [norm_add_le, rank_mul_le_left, OpHom.rank_map, eq]; linarith

theorem range_of_small (p : 0 < ε) : ∃ δ > 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ)
    {T X}, 0 < T → h.Small T δ X → ∃ a, Spanned k σ (8 * T) ![a] ∧ dist a.range X ≤ ε := by
  obtain ⟨δ, δ0, H⟩ := eventually_isRatio F (ε := ε / 5) (by positivity)
  refine ⟨min δ (ε / 5), by positivity, fun {Ω} _ _ _ k _ σ h T X T0 ⟨Y, near, low⟩ => ?_⟩
  let i := (k ⊔ σ.range).incl
  have : RankTwoForms.Slopes.Plenty h.surface.k := ⟨Exact.rich _, mem_of_exact₂ _⟩
  obtain ⟨C, const, -, compl, -⟩ := RankTwoForms.Slopes.exists_compl h.surface.k (X := Y) (Z := (⊤ : Lin.Sub _ Unit)) (by simp)
  obtain ⟨x, idem, rfl, rfl⟩ := Op.exists_proj compl
  have graph : x.graph = x.range.comap .snd ⊓ x.ker.comap (.fst - .snd) := by
    have idem v : x (x v) = x v := congr($idem v)
    ext v; rw [Lin.Sub.mem_iff_rel]; simp [sub_eq_zero]; grind
  obtain ⟨a, b, s, big, eq⟩ := IsFraction.isRatio <| H h.surface x T0 fun c => by
    let t := Grand.Lower.tiltedCostHeight (h.surface.height c) T rfl
    have : t x.graph ≤ t x.range := by grw [graph, t.inf_le, t.comap_le, t.comap_le, t.const const, add_zero]
    simp only [t, Grand.Lower.tiltedCostHeight_toFun, abs_of_pos T0] at this
    grw [this, low c, min_le_left]
  obtain ⟨Z, S, stock, size, r, one, m⟩ := s
  refine ⟨OpHom.ofFEmb i a, ⟨Z, S, stock, size, r, one, Fin.forall_fin_one.2 (h.mem_span_iff.2 ⟨_, m 0, rfl⟩)⟩, ?_⟩
  have out : exc a.range x.range ≤ ε / 5 := by
    rw [show x.range = (1 - x).ker by rw [← Op.range_one_sub (IsIdempotentElem.one_sub idem), sub_sub_cancel], Grand.Volume.exc_range_ker_eq_norm_mul,
      show (1 - x) * a = (x - 1) * (x * b - a) by simp [mul_sub, sub_mul, ← mul_assoc, idem]]
    exact (rank_mul_le_right ..).trans eq
  grw [dist_triangle _ (i x.range), near, min_le_right, show (OpHom.ofFEmb i a).range = i a.range by simp [Op.range], Emb.dist_eq, dist_eq_two_mul_excess,
    Op.rk_range, Op.rk_range]
  linarith [norm_sub_norm_le (x * b) a, rank_sylvester x b]

end FormsAsCovers.Summit.Closed
