import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {F Ω : Lin} [Tensor F] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] (x : Galois.Point F Ω)

theorem excess_relImage_point_le_rk_sub (R : F.Sub (ι ⊕ κ)) (X : F.Sub ι) :
    exc ((x R).relImage (x X)) (x (R.relImage X)) ≤ rk ((x X).comap .fst ⊓ x R) - rk (X.comap .fst ⊓ R) := by
  have l : x (X.comap .fst ⊓ R) ≤ (x X).comap .fst ⊓ x R := le_inf (x.le_comap inf_le_left) (x.mono inf_le_right)
  have m : (x (X.comap .fst ⊓ R)).map .snd ≤ x (R.relImage X) := map_le_iff.2 (x.le_comap (map_le_iff.1 le_rfl))
  grw [← m, relImage, excess_map_le₃, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 l, x.rk_eq]

variable [Complete F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var)

def KeepsConst : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : F.Sub ι⦄, v.const X → v.const Y → rk (X ⊔ Y) ≤ rk (x X ⊔ x Y)

variable {x v}

abbrev KeepsConst.emb (h : KeepsConst x v) : PartialFieldEmb v.const Ω := (x.toPPoint _).toPartialFieldEmb h

theorem KeepsConst.emb_apply (h : KeepsConst x v) (X : F.Sub ι) : x X = h.emb X := rfl

theorem KeepsConst.of_over {L : Lin} [Tensor L] [Complete L] {c : SitedFieldEmbedding L F} {e : SitedFieldEmbedding L Ω} (h : v.const = c.range) (o : x.Over c e) :
    KeepsConst x v := fun ι _ X Y a b => by
  obtain ⟨X, rfl⟩ : ∃ Y, c Y = X := by simpa using h.le a
  obtain ⟨Y, rfl⟩ : ∃ X, c X = Y := by simpa using h.le b
  rw [o.eq, o.eq, ← e.map_sup, ← c.map_sup, e.rk_eq, c.rk_eq]

variable (x v) in
structure LiesOver (y : P) : Prop where
  const : KeepsConst x v
  rational : v.Rational y
  eq {T ψ} : T ∈ v.frames → S.Fits T ψ → x (T.K v.pt ψ) = x (T.K y ψ)

theorem LiesOver.block {y} (h : LiesOver x v y) {T : ι → Frame F G P} {ψ} (f : ∀ i, T i ∈ v.frames ∧ S.Fits (T i) (ψ i)) :
    x (Frame.block T ψ v.pt) = x (Frame.block T ψ y) := by simp [Frame.block, h.eq (f _).1 (f _).2]

theorem exists_const_values {A : F.Sub ι} (a : v.field A) {R} (o : On R A) :
    ∃ Y, v.Values A Y ∧ (∀ y, v.Rational y → v.const (Y y)) ∧ ∀ y, On R (Y y) :=
  (v.exists_values a o).imp fun _ h => ⟨h.1, fun y r => r.adjoin_eq.le (h.2 y).1, fun y => (h.2 y).2⟩

theorem eventually_near {A : F.Sub ι} {Y} (a : v.Values A Y) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ y in S.generic, ∀ (Ω : Lin) [Tensor Ω] (x : Galois.Point F Ω), LiesOver x v y → dist (x A) (x (Y y)) ≤ ε := by
  obtain ⟨n, T, ψ, R, f, r, d, near⟩ := v.exists_expr_values a (ε := ε / 5) (by positivity)
  have b := v.values_block (fun i => (f i).1) ψ
  filter_upwards [near, Metric.tendsto_nhds.1 (v.tendsto_rk (v.values_relImage r b)) (ε / 5) (by positivity),
    Metric.tendsto_nhds.1 (v.tendsto_rk ((b.comap .fst).inf (v.values_const r))) (ε / 5) (by positivity)] with y near s t Ω _ x h
  have c : v.const (Frame.block T ψ y) := Class.pi _ fun i => h.rational _ (f i).1 _
  have p : (x R).relImage (x (Frame.block T ψ y)) = x (R.relImage (Frame.block T ψ y)) := (h.const.emb.map_relImage r c).symm
  have q : rk ((x (Frame.block T ψ y)).comap .fst ⊓ x R) = rk ((Frame.block T ψ y).comap .fst ⊓ R) := by
    simp only [h.const.emb_apply]
    rw [← h.const.emb.map_comap _ c, ← h.const.emb.map_inf (Class.comap _ c) r]; exact x.rk_eq _
  have u := excess_relImage_point_le_rk_sub x R (Frame.block T ψ v.pt)
  rw [h.block f, p, q] at u
  rw [Real.dist_eq, abs_lt] at s t
  grw [dist_triangle _ (x (R.relImage (Frame.block T ψ v.pt))), x.dist_le A, dist_triangle_left (x _) _ (x (R.relImage (Frame.block T ψ y))),
    x.dist_le _ (Y y), dist_eq_two_mul_excess (x _), x.rk_eq, x.rk_eq, dist_comm _ (Y y)]
  linarith [s.1, t.2]

theorem tendsto_generic [p : v.Pointed] (frames : v.frames = S.frames) (field : v.field = ⊤) {α : Type*} {l : Filter α} {x : α → Galois.Point F Ω}
    {y : α → P} (o : ∀ a, LiesOver (x a) v (y a))
    (h : ∀ (ι : Type) [Finite ι] (X Y : F.Sub ι), ∀ ε > 0, ∀ᶠ a in l, exc X Y ≤ exc (x a X) (x a Y) + ε) : Tendsto y l S.generic := by
  simp only [Surface.generic, tendsto_iInf, tendsto_principal]
  intro n T ψ f X ε e
  have e : 0 < ε / 4 := by positivity
  have m i : T i ∈ v.frames := frames ▸ (f i).mem
  obtain ⟨q, r, big⟩ := (p.out.and_eventually (q := fun q => ∀ z, exc (Frame.block T ψ z) X ≤ exc (Frame.block T ψ q) X + ε / 4) <|
    mem_iInf_of_mem n <| mem_iInf_of_mem T <| mem_iInf_of_mem ψ <| mem_iInf_of_mem f <| mem_iInf_of_mem X <| mem_iInf_of_mem _ <|
      mem_iInf_of_mem e (mem_principal_self _)).exists
  obtain ⟨R, B, -, d, b, k⟩ := v.exists_imitation (.refl _) v.generic (A := X) (field.ge trivial) (Set.countable_iUnion fun i => (T i).countable) e
  have c {q} (r : v.Rational q) : v.const (Frame.block T ψ q) := Class.pi _ fun i => r _ (m i) _
  have k {q} (r : v.Rational q) := abs_le.1 <| k _ (c r) <| Class.pi _ fun i =>
    On.mono ((T i).on_K ..) (d.mono_right (Set.subset_iUnion (fun i => (T i).sites) i)).subset_compl_left
  filter_upwards [h _ (Frame.block T ψ v.pt) B _ e] with a h z
  grw [(o a).block fun i => ⟨m i, f i⟩, (x a).excess_spec_le, ← v.generic.excess_block_le m f b q] at h
  have : rk (Frame.block T ψ q) = rk (Frame.block T ψ (y a)) := by simp [Frame.block, S.rk_K (f _)]
  linarith [big z, (k r).2, (k r).1, (k (o a).rational).1, (k (o a).rational).2, excess_swap₂ B (Frame.block T ψ q), excess_swap₂ X (Frame.block T ψ q),
    excess_swap₂ B (Frame.block T ψ (y a)), excess_swap₂ X (Frame.block T ψ (y a))]

theorem KeepsConst.rk_map_le (h : KeepsConst x v) (b : ∀ (n : ℕ) (T : Fin n → Frame F G P) ψ X, (∀ i, T i ∈ v.frames ∧ S.Fits (T i) (ψ i)) →
    v.const X → rk (x (Frame.block T ψ v.pt) ⊓ x X) ≤ rk (Frame.block T ψ v.pt ⊓ X)) {A : F.Sub ι} (a : v.field A) (g : Mat ι κ) :
    rk (A.map g) ≤ rk ((x A).map g) := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨n, T, ψ, R, f, r, d⟩ := v.exists_expr_fits a univ_mem (half_pos e)
  have b {X} (c : v.const X) : rk (x (Frame.block T ψ v.pt) ⊓ h.emb X) = rk (Frame.block T ψ v.pt ⊓ X) :=
    (b n T ψ X (fun i => ⟨(f i).1, (f i).2.1⟩) c).antisymm (x.le_rk_inf ..)
  generalize Frame.block T ψ v.pt = B at b d
  have l : (x R).relImage (x B) ≤ x (R.relImage B) := by
    refine excess_eq_zero₂.1 (le_antisymm ((excess_relImage_point_le_rk_sub ..).trans ?_) (exc_nonneg ..))
    rw [PSpec.rk_comap_fst_inf, PSpec.rk_comap_fst_inf, h.emb_apply R, ← h.emb.map_map _ r, ← h.emb.map_comap _ r, b (Class.map _ r),
      h.emb.rk_eq (Class.comap _ r), sub_self]
  have s : v.const ((relOfMat g).relComp R) := Class.relComp _ (Class.relOfMat ..) r
  have k : rk ((h.emb ((relOfMat g).relComp R)).relImage (x B)) = rk (((relOfMat g).relComp R).relImage B) := by
    rw [rk_relImage, rk_relImage, ← h.emb.map_map _ s, ← h.emb.map_comap _ s, ← h.emb.map_comap _ s, b (Class.map _ s), b (Class.comap _ s),
      h.emb.rk_eq (Class.comap _ s)]
  rw [h.emb.map_relComp (Class.relOfMat ..) r] at k
  have k : rk ((R.relImage B).map g) ≤ rk ((x (R.relImage B)).map g) := by grw [← l, h.emb_apply R]; simpa using k.ge
  have p := (abs_le.1 ((abs_rk_sub_le ..).trans ((dist_map_le g ..).trans d.le))).2
  have q := (abs_le.1 ((abs_rk_sub_le ..).trans ((dist_map_le g ..).trans ((x.dist_le ..).trans d.le)))).1
  linarith

end SteinbergRankThree.Gauss
