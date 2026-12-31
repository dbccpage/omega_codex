import Gln.GaussianModel.SteinbergForms.FactorTheorem.FactorTheorem.ModuleSplitting
import Gln.GaussianModel.SteinbergForms.Variety.FunctionField
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.CloseValues
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.EmbeddingPair

noncomputable section

namespace SteinbergForms.Twin

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergRankThree.CoordinateGeneration.Modules
open scoped Pointwise

variable {Ω N : Lin} [Tensor Ω] [Complete Ω] [Sited N] {G : DimGroup} {P ι : Type} [MulAction G P] [Finite ι] {S : Variety Ω G P} {v : S.Var}
  {𝔽 : SubField Ω} {A B C ψ : Cell G} {T T' : Frame Ω G P} {X : Ω.Sub ι} {V : Set G} {ε : ℝ}

section

variable {𝒜 ℬ : Class N} (h : IsFree 𝒜) {A B : N.Sub ι} {Y Y' : N.Sub Unit}

include h

theorem quotRank_pow_sup_eq_mul (a : 𝒜 A) (d : Indep A Y) (d' : Indep A Y') : exc (Y.pow ι) (A ⊔ Y'.pow ι) = exc ⊤ A * exc Y Y' := by
  simpa using h.excess_mul_left_of_indep (Y := Y) (Y' := Y') 𝒜.top a (by sites)

theorem excess_inf_pow_of_indep (a : 𝒜 A) (d : Indep A Y) (d' : Indep A Y') : exc (A ⊓ Y.pow ι) (Y'.pow ι) = rk A * exc Y Y' := by
  simpa using h.excess_mul_left_of_indep (Y := Y) (Y' := Y') a 𝒜.bot (by sites)

theorem sup_inf_le (a : 𝒜 A) (d : Indep A Y) (d' : Indep A Y') : Y.pow ι ⊓ (A ⊔ Y'.pow ι) ≤ A ⊔ (Y ⊓ Y').pow ι := by
  refine (eq_of_le_of_rk_le (inf_le_inf_left (Y.pow ι) (sup_le_sup_left (Lin.Sub.pow_mono (inf_le_right (a := Y))) A)) ?_).ge.trans inf_le_right
  have e := quotRank_pow_sup_eq_mul h a d (d.inf_right d')
  rw [show exc Y (Y ⊓ Y') = exc Y Y' by simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂], ← quotRank_pow_sup_eq_mul h a d d', GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at e
  linarith

theorem excessOnPiece_comm (k : IsFree ℬ) (a : 𝒜 A) (b : ℬ B) (r : rk A = rk B) (l : Y' ≤ Y) (d : Indep A Y ∧ Indep A Y') (d' : Indep B Y ∧ Indep B Y') :
    excessOnPiece Y Y' A B = excessOnPiece Y Y' B A := by
  have e (A B : N.Sub ι) : excessOnPiece Y Y' A B = exc (A ⊓ Y.pow ι ⊔ B ⊓ Y.pow ι) (Y'.pow ι) - exc (B ⊓ Y.pow ι) (Y'.pow ι) := by
    have : excessOnPiece Y Y' A B = exc (A ⊓ Y.pow ι) (B ⊓ Y.pow ι ⊔ Y'.pow ι) := by
      rw [excessOnPiece, sup_comm, sup_comm (B ⊓ _), ← sup_inf_assoc_of_le _ (Lin.Sub.pow_mono l), GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]; congr 2; order
    rw [this]; simp [exc, sup_assoc]
  rw [e, e, excess_inf_pow_of_indep h a d.1 d.2, excess_inf_pow_of_indep k b d'.1 d'.2, r, sup_comm]

end

theorem frequently_thin : ∃ᶠ α : Profile G in thin G, 0 < α 1 := fun h => by
  obtain ⟨V, n, δ, d, h⟩ := Maass.eventually_thin.1 h
  obtain ⟨ψ, a, b, r⟩ := exists_profile_nhds n
  have p : 0 < (δ • ψ) 1 := by simpa [a.self_of_nhds]
  exact h _ (DFunLike.ne_iff.2 ⟨1, p.ne'⟩) (fun u m => b fun e => m (by simp [e])) (by simpa [d, d.le]) p

theorem frequently_base : ∃ᶠ γ : Cell G in G.thin, ∀ g, g ∈ base (γ.about g) :=
  Cell.tendsto_cube_thin.frequently (frequently_thin.mono fun f p g => ⟨fun _ => f 1 / 2, by simpa⟩)

variable (v) in
def wide : Filter (Frame Ω G P) where
  sets := {s | ∃ (w : Width) (R : Set Site), R.Countable ∧ ∀ T ∈ v.frames, w ≤ T.width → Disjoint T.sites R → T ∈ s}
  univ_sets := ⟨0, ∅, by simp⟩
  sets_of_superset := fun ⟨w, R, c, h⟩ l => ⟨w, R, c, fun T m a b => l (h T m a b)⟩
  inter_sets := fun ⟨w, R, c, h⟩ ⟨w', R', c', h'⟩ => ⟨w ⊔ w', R ∪ R', c.union c', by simp_all⟩

theorem eventually_wide (w : Width) {R : Set Site} (c : R.Countable) : ∀ᶠ T in wide v, T ∈ v.frames ∧ w ≤ T.width ∧ Disjoint T.sites R :=
  ⟨w, R, c, fun _ m a b => ⟨m, a, b⟩⟩

theorem wide_mem : ∀ᶠ T in wide v, T ∈ v.frames := (eventually_wide 0 Set.countable_empty).mono fun _ => And.left

variable (v) in
def fine : Filter (Cell G × Frame Ω G P) := G.thin.curry (wide v)

theorem wide_le_D_sup (f : S.Fits T' ψ) (m : ψ.Margin (C - A) B) : ∀ᶠ T in wide v, T.K v.pt A ⊓ T'.K v.pt B ≤ T.D T' ψ ⊔ T.K v.pt C := by
  obtain ⟨s, -, c⟩ := C.isCompact_supp.elim_nhds_subcover (· • S.nhd) fun g _ => smul_mem_nhds_self.2 S.nhd_mem
  filter_upwards [eventually_wide (S.bound • ψ.peak) T'.countable, eventually_wide ((S.bound * s.card) • C.peak) T'.countable] with T a b
  exact (S.le_D_sup_of_cover ⟨v.subset a.1, f.small, a.2.1⟩ f a.2.2 s (c.trans (Set.iUnion_smul_set (s : Set G) S.nhd).le) b.2.1 _ m).trans
    (sup_le_sup_left inf_le_left _)

structure IsPiece (R : Set Site) (L L' : N.Sub Unit) (p : N.Sub Unit × N.Sub Unit) : Prop where
  le : p.2 ≤ p.1
  on_top : On R p.1
  on_bot : On R p.2
  top : p.1 ≤ L
  bot : p.1 ⊓ L' ≤ p.2

variable (t : Twin N 𝔽 v.field)

theorem on_K (m : T ∈ v.frames) (ψ) : On T.sites (t.b (T.K v.pt ψ)) := t.b.on (v.field_K m ψ) (T.on_K ..)

def layer (p : Cell G × Frame Ω G P) (A : Cell G) : N.Sub Unit := t.a (p.2.K v.pt A) ⊔ t.b (p.2.K v.pt p.1)

theorem layer_anti (p) : Antitone (layer t p) := fun _ _ l => sup_le_sup_right (t.a.mono (p.2.K_anti _ l)) _

theorem on_layer (m : T ∈ v.frames) (β A) : On T.sites (layer t (β, T) A) := Class.sup _ (t.a.on (T.on_K ..)) (on_K t m _)

def pieces (g : G) : Filter (N.Sub Unit × N.Sub Unit) where
  sets := {s | ∀ᶠ γ : Cell G in G.thin, ∀ᶠ β in G.thin, ∀ A C, C - A ≤ γ.about g → ∀ᶠ T : Frame Ω G P in wide v, ∀ p,
    IsPiece T.sites (layer t (β, T) A) (layer t (β, T) C) p → p ∈ s}
  univ_sets := by simp
  sets_of_superset h l := h.out.mono fun _ h => h.mono fun _ h A C k => (h A C k).mono fun _ h p i => l (h p i)
  inter_sets a b := (a.out.and b.out).mono fun _ h => (h.1.and h.2).mono fun _ h A C k => ((h.1 A C k).and (h.2 A C k)).mono fun _ h p i => ⟨h.1 p i, h.2 p i⟩

theorem exists_of_pieces {g s} (h : s ∈ pieces t g) : ∃ γ : Cell G, (∀ g, g ∈ base (γ.about g)) ∧ ∀ A, ∀ᶠ i in fine v, ∀ p,
    IsPiece i.2.sites (layer t i A) (layer t i (A ⊔ γ.about g)) p → p ∈ s :=
  (frequently_base.and_eventually h).exists.imp fun γ h => ⟨h.1, fun A => eventually_curry_iff.2 <| h.2.mono fun _ h =>
    h _ _ (by simpa using Cell.sup_sub_sup_le A (γ.about g) 0)⟩

theorem fresh (g : G) : Fresh (pieces t g) Prod.fst Prod.snd := fun _ c => Eventually.of_forall (f := G.thin) fun _ => .of_forall fun _ _ _ _ =>
  (eventually_wide 0 c).mono fun _ h _ i => ⟨i.le, On.compl i.on_top h.2.2.symm, On.compl i.on_bot h.2.2.symm⟩

variable (l : v.const ≤ 𝔽)

include l

theorem D_le (m : T ∈ v.frames) (m' : T' ∈ v.frames) (c : v.const (T.D T' ψ)) (i : InGraphs ψ A B) :
    t.a (T.D T' ψ) ≤ t.b (T.K v.pt A) ⊔ t.b (T'.K v.pt B) := by
  rw [← t.agree (l c), ← t.b.map_sup (v.field_K m A) (v.field_K m' B)]
  exact t.b.mono (v.const_le c) (Class.sup _ (v.field_K m A) (v.field_K m' B)) ((T.D_le_box T' v.pt i).trans (sup_le_sup inf_le_left inf_le_right))

theorem near_K (m : T ∈ v.frames) (f : S.Fits T ψ) (g : G) :
    Near (pieces t g) (t.a (T.K (g • v.pt) ψ)) (t.b (T.K v.pt ψ)) Prod.fst Prod.snd := fun ε e => by
  obtain ⟨δ, p, near⟩ := (T.eventually_K_lower ψ e).exists_gt
  obtain ⟨η, q, i⟩ := (ψ.inside_lower p).exists_between
  refine (ψ.inside_lower q).margin_right.mono fun γ k => i.inGraphs.mono fun β i A C s => ?_
  filter_upwards [eventually_wide (S.bound • ψ.peak) T.countable, wide_le_D_sup (f.lower η) ((k.about g).mono le_rfl s le_rfl)]
    with T₀ ⟨m₀, w, d⟩ mul ⟨Y, Y'⟩ h
  have box := D_le t l m₀ m (v.const_D m₀ m d (.lower ⟨v.subset m₀, f.small, w⟩ η) (f.lower η)) i
  have all : t.a (T.K (g • v.pt) ψ) ⊓ (layer t (β, T₀) A).pow _ ≤ t.b (T.K v.pt (ψ.lower δ)) ⊔ (layer t (β, T₀) C).pow _ := by
    refine (t.free_a.inf_sup (t.mem_a _) (On.indep (t.a.on (T.on_K ..)) (t.a.on (T₀.on_K ..)) d.symm)
      (On.indep (t.a.on (T.on_K ..)) (on_K t m₀ β) d.symm)).trans ?_
    simp only [Lin.Sub.pow_unit, layer]
    grw [T.K_smul, inf_comm, ← t.a.map_inf, t.a.mono mul, t.a.map_sup, box]
    order
  have z : excessOnPiece Y Y' (t.a (T.K (g • v.pt) ψ)) (t.b (T.K v.pt (ψ.lower δ))) = 0 := excess_eq_zero₂.2 <|
    (le_inf inf_le_right ((inf_le_inf_left _ (Lin.Sub.pow_mono h.top)).trans all)).trans <|
      (sup_inf_le t.free_b (t.mem_b (v.field_K m _)) (On.indep (on_K t m _) h.on_top d.symm) (On.indep (on_K t m _) (on_layer t m₀ ..) d.symm)).trans
        (sup_le_sup_left (Lin.Sub.pow_mono h.bot) _)
  change excessOnPiece Y Y' _ _ ≤ ε * exc Y Y'
  grw [excessOnPiece_triangle (Y := Y) (Y' := Y') h.le _ (t.b (T.K v.pt (ψ.lower δ))), z, zero_add, excessOnPiece,
    t.free_b.excess_mul_left_of_indep (Y := Y) (Y' := Y') (t.mem_b (v.field_K m _)) (t.mem_b (v.field_K m _))
      (On.indep (Class.prod _ (on_K t m _) (on_K t m _)) (Class.prod _ h.on_top h.on_bot) d.symm), t.b.exc_apply_apply (v.field_K m _) (v.field_K m _)]
  exact mul_le_mul_of_nonneg_right ((excess_le_dist₂ ..).trans (near _).le) (exc_nonneg ..)

variable [IsRich Ω]

theorem near (x : v.field X) (g : G) : Near (pieces t g) (t.a (v.act g X)) (t.b X) Prod.fst Prod.snd := by
  let σ := t.a.compPartialFieldEmb (v.act g)
  have k := v.field_le_of_fits (N := core _ ((fresh t g).closed σ t.b t.free_a t.free_b (fun _ _ _ _ => t.mem_a _) fun _ _ _ => t.mem_b))
    (fun _ _ X c => core_apply.2 fun s => ?_) univ_mem fun T m ψ f _ => core_apply.2 fun s => ⟨v.field_K (v.move_mem m s) ψ, ?_⟩
  · simpa [σ] using (core_apply.1 (k x) 1).2
  · replace c := v.const.perm_mem s c
    exact ⟨v.const_le c, by simpa only [σ, SitedFieldEmbedding.compPartialFieldEmb_apply, v.act_const g c, t.agree (l c)] using near_self⟩
  · have k := near_K t l (v.move_mem m s) (f.move s) g
    rw [← v.act_K g (v.move_mem m s)] at k
    exact k

theorem pieces_eq_zero {g} (x : v.field X) (m : 𝔽 X) (n : v.act g X ≠ X) : ∀ᶠ p in pieces t g, p.1 ≤ p.2 :=
  (fresh t g).le_of_near t.free_a (t.mem_a _) (t.mem_a X) (fun l => n (eq_of_le_of_rk_le (t.a.le_iff.1 l) ((v.act g).rk_eq x).ge))
    (t.agree m ▸ near t l x g)

theorem apart {g g'} (x : v.field X) (n : v.act g X ≠ v.act g' X) : ∃ P Q, g ∈ base P ∧ g' ∈ base Q ∧ Apart P Q (fine v) (layer t) := by
  have f : Fresh (pieces t g ⊓ pieces t g') Prod.fst Prod.snd := fun R c => (fresh t g R c).filter_mono inf_le_left
  obtain ⟨s, a, s', b, h⟩ := eventually_inf.1 <| f.le_of_near t.free_a (t.mem_a (v.act g X)) (t.mem_a (v.act g' X))
    (fun l => n (eq_of_le_of_rk_le (t.a.le_iff.1 l) (by rw [(v.act g).rk_eq x, (v.act g').rk_eq x]))) fun ε p => by
      filter_upwards [(near t l x g _ (half_pos p)).filter_mono inf_le_left, (near t l x g' _ (half_pos p)).filter_mono inf_le_right,
        f.indep (t.a (v.act g' X)), f.indep (t.b X)] with p a b i j
      rw [excessOnPiece_comm t.free_a t.free_b (t.mem_a _) (t.mem_b x) (by rw [t.a.rk_eq, t.b.rk_eq x, (v.act g').rk_eq x]) i.1 i.2 j.2] at b
      linarith [excessOnPiece_triangle i.1 (t.a (v.act g X)) (t.b X) (t.a (v.act g' X))]
  obtain ⟨γ, p, a⟩ := exists_of_pieces t a; obtain ⟨γ', q, b⟩ := exists_of_pieces t b
  refine ⟨_, _, p g, q g', fun A B => ?_⟩
  filter_upwards [a A, b B, eventually_curry_iff (p := fun i : Cell G × Frame Ω G P => i.2 ∈ v.frames).2 (.of_forall fun _ => wide_mem)] with ⟨β, T⟩ a b m
  have o A B := Class.inf _ (on_layer t m β A) (on_layer t m β B)
  have u := layer_anti t (β, T) (le_sup_left (a := A) (b := γ.about g)); have u' := layer_anti t (β, T) (le_sup_left (a := B) (b := γ'.about g'))
  have le := sup_le (inf_le_inf_right _ u) (inf_le_inf_left _ u')
  exact h (_, _) ⟨a _ ⟨le, o .., Class.sup _ (o ..) (o ..), inf_le_left, le_sup_of_le_left (by dsimp only; order)⟩,
    b _ ⟨le, o .., Class.sup _ (o ..) (o ..), inf_le_right, le_sup_of_le_right (by dsimp only; order)⟩⟩

theorem exists_near (k : IsCompact V) (s : 𝔽 ≤ v.field) (x : v.field X) (f : ∀ g, (∀ B : Ω.Sub Unit, 𝔽 B → v.act g B = B) → v.act g X = X)
    (p : 0 < ε) : ∃ P, V ⊆ base P ∧ Good P (fine v) (layer t) (excessOnPiece · · (t.a X) (t.b X)) ε := by
  let π (g : G) (B : {B : Ω.Sub Unit // v.field B}) := v.act g B.1
  have c : Continuous (stoneCechUnit ∘ π) := continuous_stoneCechUnit.comp (continuous_pi fun B => v.act.continuous B.2)
  obtain ⟨R, r, o⟩ := exists_on X
  have off : ∀ᶠ i in fine v, i.2 ∈ v.frames ∧ 0 ≤ i.2.width ∧ Disjoint i.2.sites R := eventually_curry_iff.2 (.of_forall fun _ => eventually_wide 0 r)
  refine exists_good (layer_anti t) (off.mono fun ⟨β, T⟩ h A B B' C le => ?_) c k (fun g g' n => ?_) (half_pos p).le (fun g => ?_) ε (half_lt_self p)
  · have i A := On.indep (t.a.on o) (on_layer t h.1 β A) h.2.2.symm
    refine le_trans (excess_mono₃ ?_ le_rfl) (excess_sup_le₂ ..)
    refine (inf_le_inf_left _ (Lin.Sub.pow_mono le)).trans ((le_inf (t.free_a.inf_sup (t.mem_a X) (i B) (i B')) inf_le_left).trans ?_)
    rw [sup_inf_assoc_of_le _ inf_le_left, inf_comm (Lin.Sub.pow ..)]
  · obtain ⟨B, n⟩ := Function.ne_iff.1 (ne_of_apply_ne stoneCechUnit n)
    exact apart t l B.2 n
  have : ∀ᶠ p in pieces t g, excessOnPiece p.1 p.2 (t.a X) (t.b X) ≤ ε / 2 * exc p.1 p.2 := by
    by_cases! h : ∀ B : Ω.Sub Unit, 𝔽 B → v.act g B = B
    · simpa only [f g h] using near t l x g _ (half_pos p)
    obtain ⟨B, b, n⟩ := h
    exact (pieces_eq_zero t l (s b) b n).mono fun _ h =>
      (excess_eq_zero₂.2 (inf_le_right.trans (le_sup_of_le_right (Lin.Sub.pow_mono h)))).trans_le (mul_nonneg (half_pos p).le (exc_nonneg ..))
  obtain ⟨γ, b, h⟩ := exists_of_pieces t this
  obtain ⟨Q, q, le⟩ := exists_cell (p := fun Q => ∀ T ∈ v.frames, T.K v.pt (γ.about g) ≤ T.K v.pt Q)
    (k.inter_right ((isClosed_singleton (x := stoneCechUnit (π g))).preimage c)) (by simp [Frame.K_zero])
    (fun _ _ a b T m => T.K_sup .. ▸ le_inf (a T m) (b T m)) fun g' e => ⟨_, b g', fun T m => by
      simpa only [π, v.act_K _ m, T.K_smul] using (congrFun (injective_stoneCechUnit_of_t35Space e.2) ⟨_, v.field_K m γ⟩).ge⟩
  refine ⟨Q, q, fun A C a c => ?_⟩
  filter_upwards [h A, off] with ⟨β, T⟩ h m
  rw [← excess_of_ge₂ (layer_anti t _ a)]
  refine h (_, _) ⟨layer_anti t _ a, on_layer t m.1 .., on_layer t m.1 .., le_rfl, inf_le_right.trans (le_trans ?_ (layer_anti t _ c))⟩
  exact sup_le_sup_right (t.a.mono (by simpa only [Frame.K_sup] using inf_le_inf_left _ (le T m.1))) _

omit l [IsRich Ω] in
theorem layer_zero_le (k : IsCompact V) (h : ∀ g ∈ V, ∀ᶠ p in pieces t g, p.1 ≤ p.2) :
    ∀ᶠ β in G.thin, ∀ ψ : Cell G, ψ.supp ⊆ V → ∀ᶠ T in wide v, layer t (β, T) 0 ≤ layer t (β, T) ψ := by
  obtain ⟨f, pos, h⟩ := k.induction_on (p := fun K => ∃ f : Profile G, (∀ u ∈ K, 0 < f u) ∧ ∀ᶠ β in G.thin, ∀ A, ∀ᶠ T in wide v,
      layer t (β, T) (.simplex A) ≤ layer t (β, T) (.simplex (A + f)))
    ⟨0, by simp⟩ (fun _ _ l ⟨f, p, h⟩ => ⟨f, fun u m => p u (l m), h⟩)
    (fun _ _ ⟨f, p, h⟩ ⟨f', p', h'⟩ => ⟨f + f', fun u m => m.elim (fun m => add_pos_of_pos_of_nonneg (p u m) (f'.nonneg u))
      fun m => add_pos_of_nonneg_of_pos (f.nonneg u) (p' u m), (h.and h').mono fun _ h A => ((h.1 A).and (h.2 (A + f))).mono fun _ h =>
        add_assoc A f f' ▸ h.1.trans h.2⟩) fun g m => by
      obtain ⟨f, p, h⟩ := (frequently_thin.and_eventually (Cell.tendsto_simplex_thin.eventually (h g m))).exists
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (((f.about g).continuous.tendsto g).eventually (lt_mem_nhds (a := 0) (by simpa))), f.about g, fun _ => id,
        h.mono fun β h A => ?_⟩
      have le : Cell.simplex A ≤ .simplex (A + f.about g) := fun _ m => ⟨m.1, lt_add_of_lt_of_nonneg m.2 ((f.about g).nonneg _)⟩
      have thin : Cell.simplex (A + f.about g) - .simplex A ≤ (Cell.simplex f).about g := Cell.le_def.2 fun u b ⟨p, a, q, n, m⟩ => by
        have : a 0 + b 0 + (a 1 + b 1) < A u + f (u * g⁻¹) := by simpa using m.2
        exact Cell.mem_about.2 ⟨p, by linarith [not_lt.1 fun l : a 0 + a 1 < A u => n ⟨q, l⟩]⟩
      filter_upwards [h _ _ thin, wide_mem] with T h m
      exact h (_, _) ⟨layer_anti t _ le, on_layer t m .., on_layer t m .., le_rfl, inf_le_right⟩
  refine h.mono fun β h ψ s => ?_
  have mul (n : ℕ) : ∃ A : Profile G, (∀ u, A u = n * f u) ∧ ∀ᶠ T in wide v, layer t (β, T) 0 ≤ layer t (β, T) (.simplex A) := by
    induction n with
    | zero => exact ⟨0, by simp, .of_forall fun _ => layer_anti t _ fun _ m => (add_pos (m.1 0) (m.1 1)).not_gt m.2⟩
    | succ n a => obtain ⟨A, e, a⟩ := a; exact ⟨A + f, by simp [e, add_mul], (a.and (h A)).mono fun _ h => h.1.trans h.2⟩
  obtain ⟨δ, p, low⟩ := k.exists_forall_le' f.continuous.continuousOn pos
  obtain ⟨n, big⟩ := exists_nat_gt ((ψ.peak 0 + ψ.peak 1) / δ)
  obtain ⟨A, e, h⟩ := mul n
  refine h.mono fun _ h => h.trans (layer_anti t _ (Cell.le_def.2 fun u a m => Cell.mem_simplex.2 ⟨Cell.pos m, ?_⟩))
  grw [e, ← low u (s (Cell.mem_supp m)), Cell.le_peak m 0, Cell.le_peak m 1]
  exact (div_lt_iff₀ p).1 big

end SteinbergForms.Twin
