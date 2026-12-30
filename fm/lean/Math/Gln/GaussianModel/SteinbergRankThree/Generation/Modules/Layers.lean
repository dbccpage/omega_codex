import Gln.GaussianModel.SteinbergRankThree.Surface.Frames
import Gln.GaussianModel.SteinbergRankThree.Generation.Defs
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.CloseValues
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.EmbeddingPair
noncomputable section
namespace SteinbergRankThree.CoordinateGeneration.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology
open scoped Pointwise

variable {Ω N : Lin} [Tensor Ω] [Complete Ω] [Sited N] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {𝔽 : SubField Ω} {H : Set G} {ι : Type} [Finite ι] {A B ψ : Profile G} {T T' : Frame Ω G P}

theorem frequently_thin : ∃ᶠ α : Profile G in thin G, 0 < α 1 := fun h => by
  obtain ⟨V, n, δ, d, h⟩ := Maass.eventually_thin.1 h
  obtain ⟨ψ, a, b, r⟩ := exists_profile_nhds n
  have p : 0 < (δ • ψ) 1 := by simpa [a.self_of_nhds]
  exact h _ (DFunLike.ne_iff.2 ⟨1, p.ne'⟩) (fun u m => b fun e => m (by simp [e])) (by simpa [d, d.le]) p

theorem thin_inside (p : 0 < ψ 1) : ∀ᶠ α : Profile G in thin G, α.Inside ψ := Maass.eventually_thin.2
  ⟨_, (ψ.continuous.tendsto 1).eventually (lt_mem_nhds (half_lt_self p)), ψ 1 / 4, by positivity, fun α _ s l =>
    inside_iff.2 ⟨ψ 1 / 4, by positivity, fun g q => by linarith [l g, show ψ 1 / 2 < ψ g from s q.ne']⟩⟩

variable (v) in
def wide : Filter (Frame Ω G P) where
  sets := {s | ∃ (w : ℝ) (R : Set Site), R.Countable ∧ ∀ T ∈ v.frames, w ≤ T.width → Disjoint T.sites R → T ∈ s}
  univ_sets := ⟨0, ∅, by simp⟩
  sets_of_superset := fun ⟨w, R, c, h⟩ l => ⟨w, R, c, fun T m a b => l (h T m a b)⟩
  inter_sets := fun ⟨w, R, c, h⟩ ⟨w', R', c', h'⟩ => ⟨max w w', R ∪ R', c.union c', by simp_all⟩

theorem eventually_wide (w : ℝ) {R : Set Site} (c : R.Countable) : ∀ᶠ T in wide v, T ∈ v.frames ∧ w ≤ T.width ∧ Disjoint T.sites R :=
  ⟨w, R, c, fun _ m a b => ⟨m, a, b⟩⟩

instance : (wide v).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨w, _, c, h⟩ =>
  let ⟨T, m, e, d⟩ := v.exists_frame_off c (lt_max_of_lt_right (b := w) one_pos); ⟨T, h T m (by simp [e]) d⟩

variable (v) in
def fine : Filter (Profile G × Frame Ω G P) := (thin G).curry (wide v)

theorem wide_le_D_sup (f : S.Fits T' ψ) (C : Profile G) (m : Margin ψ (C - A) B) :
    ∀ᶠ T in wide v, T.K v.pt A ⊓ T'.K v.pt B ≤ T.D T' ψ ⊔ T.K v.pt C := by
  obtain ⟨s, -, c⟩ := IsCompact.elim_nhds_subcover C.hasCompactSupport (· • S.nhd) fun g _ => smul_mem_nhds_self.2 S.nhd_mem
  filter_upwards [eventually_wide (S.bound * ψ.peak) T'.countable, eventually_wide (S.bound * (s.card * C.peak)) T'.countable] with T a b
  exact (S.le_D_sup_of_cover ⟨v.subset a.1, f.small, a.2.1⟩ f a.2.2 s (c.trans (Set.iUnion_smul_set (s : Set G) S.nhd).le) b.2.1 _ m).trans
    (sup_le_sup_left inf_le_left _)

namespace Twin
variable (t : Twin N 𝔽 v.field)

theorem on_K (m : T ∈ v.frames) (ψ) : On T.sites (t.b (T.K v.pt ψ)) := t.b.on (v.field_K m ψ) (T.on_K ..)

theorem D_le (l : v.const ≤ 𝔽) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (c : v.const (T.D T' ψ)) (i : InGraphs ψ A B) :
    t.a (T.D T' ψ) ≤ t.b (T.K v.pt A) ⊔ t.b (T'.K v.pt B) := by
  rw [← t.agree (l c), ← t.b.map_sup (v.field_K m A) (v.field_K m' B)]
  exact t.b.mono (v.const_le c) (Class.sup _ (v.field_K m A) (v.field_K m' B)) ((T.D_le_box T' v.pt i).trans (sup_le_sup inf_le_left inf_le_right))

def layer (p : Profile G × Frame Ω G P) (A : Profile G) : N.Sub Unit := t.a (p.2.K v.pt A) ⊔ t.b (p.2.K v.pt p.1)

theorem layer_anti (p) (l : A ≤ B) : t.layer p B ≤ t.layer p A := sup_le_sup_right (t.a.mono (p.2.K_anti _ l)) _

theorem on_layer {R : Set Site} (c : R.Countable) : ∀ᶠ p in fine v, ∀ A, On Rᶜ (t.layer p A) := eventually_curry_iff.2 <| .of_forall fun _ =>
  (eventually_wide 0 c).mono fun T h _ => On.compl (Class.sup _ (t.a.on (T.on_K ..)) (t.on_K h.1 _)) h.2.2.symm

theorem fresh (h : G) : Fresh ((thin G).curry (.curry ⊤ (fine v))) (fun i => t.layer i.2.2 i.2.1) fun i => t.layer i.2.2 (i.2.1 ⊔ i.1.about h) :=
  fun _ c => eventually_curry_iff.2 <| .of_forall fun _ => eventually_curry_iff.2 <| .of_forall fun _ =>
    (t.on_layer c).mono fun p o => ⟨t.layer_anti p le_sup_left, o _, o _⟩

theorem near_K (l : v.const ≤ 𝔽) (m : T ∈ v.frames) (f : S.Fits T ψ) (h : G) {ε : ℝ} (e : 0 < ε) : ∀ᶠ γ : Profile G in thin G, ∀ A, ∀ᶠ p in fine v,
    excessOnPiece (t.layer p A) (t.layer p (A ⊔ γ.about h)) (t.a (T.K (h • v.pt) ψ)) (t.b (T.K v.pt ψ)) ≤
      ε * exc (t.layer p A) (t.layer p (A ⊔ γ.about h)) := by
  obtain ⟨δ, p, near⟩ := (T.eventually_K_lower ψ e).exists_gt
  obtain ⟨η, q, i⟩ := (ψ.inside_lower p).exists_between
  filter_upwards [(ψ.inside_lower q).margin_right] with γ k A
  refine eventually_curry_iff.2 (i.inGraphs.mono fun β i => ?_)
  filter_upwards [eventually_wide (S.bound * ψ.peak) T.countable, wide_le_D_sup (A := A) (f.lower η) (A ⊔ γ.about h)
    (margin_mono (margin_about k h) le_rfl (le_def.2 fun u => by simp) le_rfl)] with T₀ ⟨m₀, w, d⟩ mul
  have box := t.D_le l m₀ m (v.const_D m₀ m d (.lower ⟨v.subset m₀, f.small, w⟩ η) (f.lower η)) i
  have z : excessOnPiece (t.layer (β, T₀) A) (t.layer (β, T₀) (A ⊔ γ.about h)) (t.a (T.K (h • v.pt) ψ)) (t.b (T.K v.pt (ψ.lower δ))) = 0 := by
    refine excess_eq_zero₂.2 ((t.free_a.inf_sup (t.mem_a _) (On.indep (t.a.on (T.on_K ..)) (t.a.on (T₀.on_K ..)) d.symm)
      (On.indep (t.a.on (T.on_K ..)) (t.on_K m₀ β) d.symm)).trans ?_)
    simp only [Lin.Sub.pow_unit, layer]
    grw [T.K_smul, inf_comm, ← t.a.map_inf, t.a.mono mul, t.a.map_sup, box]
    order
  have o A : On T₀.sites (t.layer (β, T₀) A) := Class.sup _ (t.a.on (T₀.on_K ..)) (t.on_K m₀ _)
  grw [excessOnPiece_triangle (t.layer_anti _ le_sup_left) _ (t.b (T.K v.pt (ψ.lower δ))), z, zero_add, excessOnPiece,
    t.free_b.excess_mul_left_of_indep (t.mem_b (v.field_K m _)) (t.mem_b (v.field_K m _))
      (On.indep (Class.prod _ (t.on_K m _) (t.on_K m _)) (Class.prod _ (o _) (o _)) d.symm), t.b.exc_apply_apply (v.field_K m _) (v.field_K m _)]
  exact mul_le_mul_of_nonneg_right ((excess_le_dist₂ ..).trans (near _).le) (exc_nonneg ..)

variable [IsRich Ω]

theorem near (l : v.const ≤ 𝔽) {X : Ω.Sub ι} (x : v.field X) (h : G) : Near ((thin G).curry (.curry ⊤ (fine v))) (t.a (v.act h X)) (t.b X)
    (fun i => t.layer i.2.2 i.2.1) fun i => t.layer i.2.2 (i.2.1 ⊔ i.1.about h) := by
  let σ := t.a.compPartialFieldEmb (v.act h)
  have k := v.field_le_of_fits (N := core _ ((t.fresh h).closed σ t.b t.free_a t.free_b (fun _ _ _ _ => t.mem_a _) fun _ _ _ => t.mem_b))
    (fun _ _ X c => core_apply.2 fun g => ?_) univ_mem fun T m ψ f _ => core_apply.2 fun g => ⟨v.field_K (v.move_mem m g) ψ, fun ε e => ?_⟩
  · simpa [σ] using (core_apply.1 (k x) 1).2
  · replace c := v.const.perm_mem g c
    exact ⟨v.const_le c, by simpa only [σ, SitedFieldEmbedding.compPartialFieldEmb_apply, v.act_const h c, t.agree (l c)] using near_self⟩
  · have k := t.near_K l (v.move_mem m g) (f.move g) h e
    rw [← v.act_K h (v.move_mem m g)] at k
    exact k

theorem exists_layer_le (c : IsCoordinates v 𝔽 H) {K : Set G} (k : IsCompact K) (s : K ⊆ H \ {1}) :
    ∃ C : Profile G, (∀ u ∈ K, 0 < C u) ∧ ∀ A, ∀ᶠ p in fine v, t.layer p A ≤ t.layer p (A ⊔ C) := by
  refine k.induction_on (p := fun K => ∃ C : Profile G, (∀ u ∈ K, 0 < C u) ∧ ∀ A, ∀ᶠ p in fine v, t.layer p A ≤ t.layer p (A ⊔ C))
    ⟨0, by simp⟩ (fun _ _ l ⟨C, p, h⟩ => ⟨C, fun u m => p u (l m), h⟩)
    (fun _ _ ⟨C, p, h⟩ ⟨C', p', h'⟩ => ⟨C ⊔ C', fun u m => lt_sup_iff.2 (m.imp (p u) (p' u)), fun A => ?_⟩) fun h m => ?_
  · filter_upwards [h A, h' (A ⊔ C)] with p a b using sup_assoc A C C' ▸ a.trans b
  obtain ⟨B, b, n⟩ := c.moves (s m).1 (s m).2
  have z := (t.fresh h).le_of_near t.free_a (t.mem_a _) (t.mem_a B)
    (fun l => n (eq_of_le_of_rk_le (t.a.le_iff.1 l) ((v.act h).rk_eq (c.le_field b)).ge)) (t.agree b ▸ t.near c.const_le (c.le_field b) h)
  obtain ⟨γ, p, z⟩ := (frequently_thin.and_eventually (eventually_curry_iff.1 z)).exists
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (((γ.about h).continuous.tendsto h).eventually (lt_mem_nhds (a := 0) (by simpa))), γ.about h, fun _ => id, z⟩

end Twin
end SteinbergRankThree.CoordinateGeneration.Modules
