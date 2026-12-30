import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.LeafMerging
import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.CubeRanks
import Gln.GaussianModel.SteinbergForms.Cycles.ExternalProduct
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.ScalarSectionAxioms
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.SplittingOperator

noncomputable section
namespace SteinbergForms.Cycle.Flat
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Minors.Modules
open SteinbergForms.Cycle.Split (cut Regular Leaves Pick IsForest)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P V E I J ι κ : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {R U : Set Site}
  [Fintype V] [Fintype E] [Fintype I] [Fintype ι] [Fintype κ] [DecidableEq V] [DecidableEq I] [DecidableEq κ] {Q : Ω.Sub Unit} {s t : Finset I} {ε : ℝ}
set_option linter.unusedSectionVars false

theorem delta_mul (f : Finset I → ℝ) (a : ℝ) (h : I → ℝ) (l : t ⊆ s) : delta (fun s => (a + s.sum h) * f s) s t =
    (a + s.sum h) * delta f s t + ∑ c ∈ t, h c * delta f (s.erase c) (t.erase c) := by
  induction t using Finset.induction generalizing s with
  | empty => simp
  | insert i t n j =>
    have : ∑ c ∈ t, h c * delta f (s.erase c) ((insert i t).erase c) =
        ∑ c ∈ t, h c * delta f (s.erase c) (t.erase c) - ∑ c ∈ t, h c * delta f ((s.erase i).erase c) (t.erase c) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun c m => by rw [erase_insert_of_ne (by grind), delta_insert _ (by grind), erase_right_comm, mul_sub]
    rw [delta_insert _ n, delta_insert _ n, j (by grind), j (by grind), sum_insert n, erase_insert n, this, ← add_sum_erase s h (l (mem_insert_self ..))]; ring

theorem delta_prod (u : Finset J) (r : ℝ) (a : J → ℝ) (h : J → I → ℝ) (l : t ⊆ s) (k : #u < #t) : delta (fun s => r * ∏ j ∈ u, (a j + s.sum (h j))) s t = 0 := by
  induction u using cons_induction generalizing s t with
  | empty => obtain ⟨i, m⟩ := card_pos.1 k; rw [← insert_erase m, delta_insert _ (by simp)]; simp [delta]
  | cons j u _ i =>
    rw [card_cons] at k; simp only [prod_cons, mul_left_comm r]
    rw [delta_mul _ _ _ l, i l (by omega), sum_eq_zero (s := t) fun c m => by rw [i (erase_subset_erase c l) (by grind), mul_zero]]; simp

theorem rk_finsetInf_of_on {U : J → Set Site} {X : J → Ω.Sub Unit} (o : ∀ i, On (U i) (X i)) (d : Pairwise fun i j => Disjoint (U i) (U j)) (s : Finset J) :
    rk (s.inf X) = ∏ i ∈ s, rk (X i) := by
  induction s using cons_induction with
  | empty => simp
  | cons i s n h => rw [inf_cons, prod_cons, ← h, (On.indep_compl (o i) (Class.finsetInf _ fun j m => On.mono (o j) (d (ne_of_mem_of_not_mem m n)).subset_compl_right)).rk_inf]

theorem regular_inf {T B : Finset I → Ω.Sub Unit} (h : Regular T B ε) (q : On R Q) (a : ∀ s, On Rᶜ (T s)) (b : ∀ s, On Rᶜ (B s)) : Regular (T · ⊓ Q) B ε :=
  fun s t c l n => ((excess_inf_right_le _ _ Q).trans (h s t c l n)).trans' <| excess_mono₃
    (by rw [inf_right_comm]; gcongr; exact sup_le_sup_left (sup_mono_fun fun _ _ => inf_le_left) _) <| by
      rw [cut, Indep.sup_inf (On.indep_compl q (b _)).symm (On.indep_compl q (Class.finsetSup _ fun _ _ => a _)).symm,
        finsetSup_inf fun _ => (On.indep_compl q (a _)).symm]; exact sup_le_sup_right inf_le_left _

def marked (Y : Sheaf Ω G P ι) (g : ι → G) (T : ι → Frame Ω G P) : Ω.Sub Unit := Y.space ⊓ Y.rel ⊔ univ.sup fun i => (T i).D (Y.frame i) ((Y.cell i).about (g i))

theorem on_marked {Y : Sheaf Ω G P ι} {g T} (y : Y.LiesOn U) (t : ∀ i, (T i).sites ⊆ U) : On U (marked Y g T) :=
  Class.sup _ (Class.inf _ y.space y.rel) (Class.finsetSup _ fun i _ => on_D (t i) (y.frame i))

variable (S) in
structure SplitsAt (Y : Sheaf Ω G P ι) (w : ℝ) : Prop where
  fits (i) : S.Fits (Y.frame i) (Y.cell i) ∧ S.bound • (Y.cell i).peak ≤ fun _ => w
  split : ∀ {U M N}, Y.LiesOn U → Fresh S U M (fun _ _ => w) → Fresh S U N (fun _ _ => w + w) → Disjoint M.sites N.sites →
    ∃ v, ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting S.ground v ε cells, s.M = M ∧ s.M' = N

set_option maxHeartbeats 400000 in
theorem SplitsAt.exists_lift {Y : Sheaf Ω G P ι} {w M N} (h : SplitsAt S Y w) (y : Y.LiesOn U) (u : U.Countable) (c : R.Countable) (r : Disjoint R U)
    (m : Fresh S (R ∪ U) M fun _ _ => w) (n : Fresh S (R ∪ U) N fun _ _ => w + w) (d : Disjoint M.sites N.sites) (g : ι → G) {T : ι → Frame Ω G P}
    (t : ∀ i, (T i).sites ⊆ R) : ∃ C : NNReal, ∀ᶠ α in Filter.pi fun _ : ι => G.thin, ∀ ε > 0, ∃ q : Ω.Map Unit Unit, On Rᶜ q.graph ∧
      (1 - q).image (N.space ⊓ Y.space) ≤ N.space ⊓ Y.space ⊓ marked Y g N.frame ∧ ∀ X ≤ Y.space, On (R ∪ U) X → ∀ Z, On R Z →
        exc (q.image (N.space ⊓ X)) (Z ⊔ univ.sup fun i => (T i).D (N.frame i) (α i)) ≤
          C * exc (M.space ⊓ X) (marked Y g M.frame ⊔ (Z ⊔ univ.sup fun i => (T i).D (M.frame i) (α i))) + ε := by
  obtain ⟨a, a'⟩ := Set.disjoint_union_left.1 m.off; obtain ⟨b, b'⟩ := Set.disjoint_union_left.1 n.off
  let sh (M : Tuple Ω G P ι) : Tuple Ω G P ι := ⟨fun i => (M.frame i).translate (g i)⁻¹, M.disjoint⟩
  obtain ⟨v, split⟩ := h.split (M := sh M) (N := sh N) y ⟨a', fun i => S.translate_mem (m.mem i) _, m.width⟩ ⟨b', fun i => S.translate_mem (n.mem i) _, n.width⟩ d
  refine ⟨(v * (sh N).unit / (sh M).unit).toNNReal, (eventually_pi fun i => (tendsto_conj (g i)⁻¹).eventually ((S.thin_fits (S.translate_mem (m.mem i) (g i)⁻¹)).and
    (S.thin_fits (S.translate_mem (n.mem i) (g i)⁻¹)))).mono fun α fit ε e => ?_⟩
  obtain ⟨q, o, l, k⟩ := exists_lift' (T := fun i => (T i).translate (g i)⁻¹) split y u c (a'.union_right b') (r.union_right (a.union_right b)) t fit e
  have e (M) : rels Y (sh M) = marked Y g M.frame := by simp [rels, hang, marked, sh, Frame.D_translate_left]
  refine ⟨q, o, l.trans (le_inf ((Y.null_le ..).trans (inf_comm ..).le) (e N ▸ null_le_rels)), ?_⟩
  have tie (M : Frame Ω G P) (i) : ((T i).translate (g i)⁻¹).D (M.translate (g i)⁻¹) (((g i)⁻¹⁻¹ • α i).about (g i)⁻¹) = (T i).D M (α i) := by
    rw [Frame.D_translate_left, Frame.D_translate_right]; congr 1; ext; simp [mul_assoc]
  simp only [e] at k; simp only [hangs, sh, tie] at k
  exact fun X a b Z c => (k X a b Z c).trans (add_le_add (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (exc_nonneg ..)) le_rfl)

variable (G I κ) in
def stems : Filter (I → κ → Cell G) := (nest G (univ : Finset (I × κ)).toList).map curry
instance : (stems G I κ).NeBot := map_neBot
theorem tendsto_stems (c k) : Tendsto (· c k) (stems G I κ) G.thin := tendsto_map' (tendsto_nest (i := (c, k)) (by simp))

variable (L : Leaves Ω G P I κ) (A : Tuple Ω G P V) (M : κ → V)

def widths (s : Finset I) (v : V) : Width := (A.frame v).width + ∑ c ∈ s, ∑ k ∈ L.marks c with M k = v, (L.frame c k).width

variable {L} in
theorem off_of (r : L.range = L.space) (m : ∀ i k, L.frame i k ∈ S.frames) (o : ∀ i k, Disjoint U (L.frame i k).sites)
    (a : Pairwise fun p q : I × κ => Disjoint (L.frame p.1 p.2).sites (L.frame q.1 q.2).sites) (n : ∀ i, (L.marks i).Nonempty) : L.Off S.ground U :=
  ⟨m, o, a, n, fun i => by
  rw [r]; exact ⟨Class.finsetInf _ fun k _ => S.ground.const_space (m i k), Class.finsetInf _ fun k m => On.mono (L.frame i k).on_space fun _ x => Set.mem_iUnion₂.2 ⟨k, m, x⟩,
    le_rfl, ne_of_apply_ne rk <| by
      rw [Leaves.space, rk_finsetInf_of_on (L.frame i · |>.on_space) fun x y n => a (i := (i, x)) (j := (i, y)) (by simpa), rk_bot]
      exact (prod_pos fun _ _ => Frame.rk_pos _).ne'⟩⟩

variable {L A M} (o : L.Off S.ground (R ∪ A.sites)) (a : ∀ v, A.frame v ∈ S.frames) (c : R.Countable) (d : Disjoint R A.sites)
include o a c d

theorem tendsto_leaves {N} (u : Fresh S R N (widths L A M s)) {X : J → _} (t : Finset J)
    (h : ∀ i, Expr S R (Sum.elim A.frame (uncurry L.frame) · |>.width) (Sum.elim id (M ·.2)) {v | ∀ j, v = .inr j → j.1 ∈ s ∧ j.2 ∈ L.marks j.1} (X i)) (q : On R Q) :
    Tendsto (fun α => exc (Q ⊓ s.inf L.space ⊓ A.space) (t.inf (X · (Sum.elim A.frame (uncurry L.frame)) ⊔ s.sup (L.thinLeafRelation (A.frame ∘ M) α))) /
      (A.unit * s.prod (L.jets α))) (stems G I κ) (𝓝 (exc (Q ⊓ N.space) (t.inf (X · (N.frame ∘ Sum.elim id (M ·.2)))) / N.unit)) := by
  let z := (s.sigma L.marks).map (Equiv.sigmaEquivProd I κ).toEmbedding
  refine tendsto_map' ((tendsto_merge (L := ⟨uncurry L.frame, o.apart⟩) (s := z) (U := N) (M ·.2) a (fun _ => o.mem ..)
    (Set.disjoint_iUnion_right.2 fun _ => (o.off _ _).mono_left Set.subset_union_right) (by simp) c d (fun _ _ => (o.off _ _).mono_left Set.subset_union_left)
    ⟨u.off, u.mem, by simp [u.width, widths, sum_filter, z, sum_sigma]⟩ t (X := X) (by simpa [z] using h) q).congr fun α => ?_)
  simp only [z, inf_map, sup_map, Finset.prod_map, inf_sigma, sup_sigma, prod_sigma, div_div]; rfl

omit a c d in
theorem thin_sections {W : Forest G V E} (w : W.Wide S.toFrames A.frame) (spare : ∀ k a, S.bound * W.load (M k) a < (A.frame (M k)).width a) (r : L.range = L.space)
    (e : 0 < ε) : ∀ᶠ α in Filter.pi fun _ : I => Filter.pi fun _ : κ => G.thin, ∀ U : Set Site, U.Countable → ∃ x : Choice L.sites L.range (L.jets α),
      (∀ i, Disjoint U (x.spare i)) ∧ ∀ B : Finset E,
        Regular (A.space ⊓ L.corner x.sub ·) (B.sup (fun e => W.diag A.frame e (W.cell e)) ⊔ ·.sup (L.thinLeafRelation (A.frame ∘ M) α)) (ε * L.weight α) := by
  have forest (B : Finset E) : IsForest S S.ground (A.frame ∘ M) A.space (B.sup fun e => W.diag A.frame e (W.cell e)) (R ∪ A.sites) (Fintype.card V)
      ‖(A.frame · |>.width)‖ := by
    let X : Forest G V B := ⟨(W.src ·), (W.tip ·), (W.cell ·), W.injective.comp Subtype.val_injective, W.depth.imp fun _ h e => h e⟩
    have l (v) : S.bound • X.load v ≤ S.bound • W.load v := smul_le_smul_of_nonneg_left (by
      simp only [Forest.load, sum_filter]
      refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := B) fun _ => by split; exacts [Cell.peak_nonneg _, le_rfl])
      rw [← sum_coe_sort B]) S.bound_pos.le
    exact ⟨V, B, inferInstance, inferInstance, X, A.frame, ⟨w.toIsFamily, (w.small ·), fun v => (l v).trans (w.wide v)⟩, le_rfl,
      fun v => ⟨w.mem v, (A.subset_sites v).trans Set.subset_union_right, fun a => (Width.le_norm _ a).trans (norm_le_pi_norm (A.frame · |>.width) v)⟩,
      fun k => ⟨M k, rfl, fun a => (l _ a).trans_lt (spare k a)⟩, rfl, (sup_attach ..).symm⟩
  have small (i) : ∀ᶠ α in Filter.pi fun _ : I => Filter.pi fun _ : κ => G.thin, 2 * L.jets α i ≤ rk (L.range i) :=
    ((tendsto_finsetProd (L.marks i) fun k _ => (Cell.tendsto_area_thin.comp ((tendsto_eval_pi (fun _ => G.thin) k).comp
      (tendsto_eval_pi (fun _ => Filter.pi fun _ : κ => G.thin) i))).const_mul (L.frame i k).unit).const_mul 2).eventually_le_const
      (by simpa [(o.nonempty i).ne_empty] using (rk_nonneg _).lt_of_ne' (by simpa using (o.range i).2.2.2))
  have h := eventually_all.2 fun B => (forest B).regular o r e
  simp only [Leaves.picks, eventually_bind, eventually_map, eventually_inf_principal] at h
  filter_upwards [h, eventually_all.2 small] with α h small U u
  obtain ⟨p, a, q, b, h⟩ := eventually_prod_iff.1 h
  have pos (i) : 0 ≤ L.jets α i := prod_nonneg fun _ _ => mul_nonneg (Frame.unit_pos _).le (Cell.area_nonneg _)
  obtain ⟨x, y, i, j, k⟩ := Split.exists_flags S.ground.rich (U := L.sites) (fun _ => (Finset.countable_toSet _).biUnion fun _ _ => Frame.countable _)
    (fun i j n => Set.disjoint_iUnion₂_left.2 fun a _ => Set.disjoint_iUnion₂_right.2 fun b _ => o.apart (i := (i, a)) (j := (j, b)) (by simp [n]))
    (fun i => (o.range i).imp_right (·.1)) (fun i => ⟨pos i, by linarith [pos i], small i⟩)
    (a.and (mem_inf_of_left (mem_inf_of_right (mem_iInf_of_mem ⟨U, u⟩ (mem_principal_self _))))) b
  exact ⟨x, i.2, h i.1 j k⟩

end SteinbergForms.Cycle.Flat
