import Gln.GaussianModel.SteinbergForms.Cycles.Basic
import Gln.GaussianModel.SteinbergForms.Variety.Generic
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Embeddings

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' ι : Type} [MulAction G P] [MulAction G P']
  [Fintype ι] {S : Variety Ω G P} {S' : Variety Ω' G P'} {F : S.Ground} {F' : S'.Ground} {τ : Scaling G} {U : Set Site} {δ ε : ℝ}
  {T T' : Frame Ω G P} {f : Ω.Map Unit Unit} {Z Z' : Ω.Sub Unit} {ψ φ : Cell G}
set_option linter.unusedSectionVars false

theorem Cycle.on_emb {k : SubField Ω} (σ : PartialFieldEmb k Ω') {X : Ω.Sub ι} (c : k X) : On U X → On U (σ X) :=
  fun ⟨V, l, n, h⟩ => ⟨V, l, n, fun g e => by rw [← σ.map_perm g c, h g e]⟩

theorem Cycle.excess_image_eq_rank_sub {m n : Type} [Finite m] [Finite n] (f : Ω.Map m n) (A B) : exc (f.image A) B = rk A - rk (A ⊓ f.preimage B) := by
  have h := f.rk_exact (A ⊓ f.preimage B)
  rw [inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le), f.image_inf_preimage] at h
  linarith [f.rk_exact A, excess_eq_rank_sub_rank_inf₂ (f.image A) B]

theorem Variety.Ground.Hom.le_rk_block (h : F.Hom F' τ) (b : S'.bound ≤ S.bound) {T : ι → Frame Ω G P} {ψ : ι → Cell G} (m : ∀ i, T i ∈ F.frames)
    (w : ∀ i, S.Wide (T i) (ψ i)) {X} (c : F.const X) (l : ∀ x, δ ≤ rk (Frame.block T ψ x ⊓ X)) (y) :
    δ ≤ rk (Frame.block (h.frame ∘ T) (τ.app ∘ ψ) y ⊓ h.emb X) := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨C, k⟩ := S.rk_diagonals_inf w
  obtain ⟨_, k'⟩ := S'.rk_diagonals_inf (T := h.frame ∘ T) (ψ := τ.app ∘ ψ) fun i => h.wide b (m i) (w i)
  obtain ⟨U, u, o⟩ := exists_on X
  obtain ⟨R, r, q, d⟩ := F.exists_frame_off (u.union (Set.countable_iUnion fun i => (T i).countable)) 
    (w := fun _ => max (C / ε) (∑ i, ‖S.bound • (ψ i).peak‖ + 1)) fun _ => by positivity
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  have o := On.mono o d.1.subset_compl_left
  have v (i) : S.Wide R (ψ i) := ⟨F.subset r, fun a => by
    rw [q]; exact le_max_of_le_right (by linarith [Width.le_norm (S.bound • (ψ i).peak) a, single_le_sum (fun i _ => norm_nonneg (S.bound • (ψ i).peak)) (mem_univ i)])⟩
  have t (i) := h.map_D_wide r (m i) (d.2 i) (v i) (w i)
  have n : F.const (R.diagonals T ψ) := Class.pi _ fun i => (t i).1
  have z : (h.frame R).diagonals (h.frame ∘ T) (τ.app ∘ ψ) = h.emb (R.diagonals T ψ) := by simp [Frame.diagonals, h.emb.map_pi fun i => (t i).1, (t _).2]
  have a := (k' _ (F'.subset (h.mem r)) (fun i => (h.disjoint r (m i)).2 (d.2 i)) _ (h.sites_eq r ▸ Cycle.on_emb h.emb c o)).1
  rw [z, ← h.emb.map_inf n c, h.emb.rk_eq (F.const.inf n c), ← h.map_space r, h.emb.rk_eq (F.const_space r)] at a
  have := S.nonempty
  have s : C / R.width.least ≤ ε := by rw [div_le_comm₀ R.width_pos.least e]; simp [q]
  linarith [(k R (F.subset r) d.2 X o).2, le_ciInf l, ciInf_le (f := fun y => rk (Frame.block (h.frame ∘ T) (τ.app ∘ ψ) y ⊓ h.emb X)) ⟨0, by simp [lowerBounds]⟩ y]

def Frame.Leaks (T T' : Frame Ω G P) (f : Ω.Map Unit Unit) (Z : Ω.Sub Unit) (ψ : Cell G) (δ : ℝ) : Prop :=
  ∀ x, exc (f.image (Z ⊓ T.K x ψ)) (T'.K x ψ) ≤ δ

namespace Frame.Leaks

theorem mono (h : T.Leaks T' f Z ψ δ) (l : δ ≤ ε) : T.Leaks T' f Z ψ ε := fun x => (h x).trans l
theorem zero (l : f.image Z ≤ T'.space) : T.Leaks T' f Z 0 0 := fun x => by
  rw [T'.K_zero]; exact (excess_eq_zero₂.2 ((f.image_mono inf_le_left).trans l)).le
theorem about (h : T.Leaks T' f Z ψ δ) (g) : T.Leaks T' f Z (ψ.about g) δ := fun x => by simpa only [K_smul] using h (g • x)

theorem sup (h : T.Leaks T' f Z ψ δ) (k : T.Leaks T' f Z φ ε) : T.Leaks T' f Z (ψ ⊔ φ) (δ + ε) := fun x => by
  rw [T'.K_sup]
  exact (excess_inf_le₂ ..).trans (add_le_add (le_trans (by gcongr; exact le_sup_left) (h x)) (le_trans (by gcongr; exact le_sup_right) (k x)))

theorem finsetSup {I : Type} {s : Finset I} {ψ : I → Cell G} (l : f.image Z ≤ T'.space) (h : ∀ i, T.Leaks T' f Z (ψ i) δ) :
    T.Leaks T' f Z (s.sup ψ) (#s * δ) := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero l
  | cons a s n k => rw [sup_cons, card_cons]; exact ((h a).sup k).mono (by push_cast; linarith)

theorem move (h : T.Leaks T' f Z ψ δ) (g) : (T.move g).Leaks (T'.move g) ((perm g : Emb Ω Ω).onMap f) (perm g Z) ψ δ := fun x => by
  have := h x; rw [← (perm g : Emb Ω Ω).excess_hom_eq] at this; simpa [-Emb.excess_hom_eq] using this

theorem map (l : T.Leaks T' f (Z ⊓ T.space) ψ δ) (h : F.Hom F' τ) (b : S'.bound ≤ S.bound) (m : T ∈ F.frames) (m' : T' ∈ F.frames) (c : F.const f.graph)
    (z : F.const Z) (o : On T.sitesᶜ Z) (w : S.Fits T ψ) (w' : S.Wide T' ψ) (s : (τ.app ψ).supp ⊆ S'.nhd) :
    (h.frame T).Leaks (h.frame T') (h.emb.onMap f) (h.emb (Z ⊓ T.space)) (τ.app ψ) δ := fun y => by
  let X {N : Lin} [Tensor N] (f : N.Sub (Unit ⊕ Unit)) (Z : N.Sub Unit) : N.Sub (Fin 2 × Unit) :=
    (f ⊓ Z.comap .fst).comap (.pull (Sum.elim (0, ·) (1, ·)))
  have key {N : Lin} [Tensor N] [Complete N] {Q : Type} [MulAction G Q] (T : Fin 2 → Frame N G Q) (f : N.Map Unit Unit) (Z x ψ) (o : On (T 0).sitesᶜ Z) :
      exc (f.image (Z ⊓ (T 0).space ⊓ (T 0).K x ψ)) ((T 1).K x ψ) = rk Z * rk ((T 0).K x ψ) - rk (block T (fun _ => ψ) x ⊓ X f.graph Z) := by
    rw [inf_assoc, inf_eq_right.2 (K_le ..), Cycle.excess_image_eq_rank_sub, (On.indep_compl ((T 0).on_K x ψ) o).symm.rk_inf,
      ← rk_map_eq (f := .pull (0, ·)) (X := _ ⊓ X _ _)]
    · congr 2; ext v; simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, block, X, Lin.Sub.mem_comap, Lin.Sub.mem_pi, Fin.forall_fin_two, Lin.Map.mem_graph, Mat.pull_app]
      refine ⟨fun a => ⟨fun p => ![v, f v] p.1 p.2, by simp_all⟩, ?_⟩
      rintro ⟨v, a, rfl⟩; simp_all
    · intro v a e
      simp only [Lin.Sub.mem_inf, X, Lin.Sub.mem_comap, Lin.Map.mem_graph, Mat.pull_app, Sum.elim_inl, Sum.elim_inr] at a e
      ext ⟨i, u⟩; fin_cases i
      exacts [congrFun e u, (congrFun a.2.1 u).symm.trans (by simp [e])]
  have x : F.const (X f.graph Z) := by simp only [X]; in_class
  have k := h.le_rk_block b (T := ![T, T']) (ψ := fun _ => ψ) (δ := rk Z * (T.unit * (G.vol T.width - ψ.area)) - δ) (by simp [*])
    (Fin.forall_fin_two.2 ⟨w.toWide, w'⟩) x (fun x => by have := key ![T, T'] f Z x ψ o; simp [S.rk_K w] at this; linarith [l x]) y
  have e : h.emb (X f.graph Z) = X (h.emb.onMap f).graph (h.emb Z) := by
    simp (disch := in_class) only [X, PHom.map_comap, PHom.map_inf, h.emb.graph_onMap c]
  rw [h.emb.map_inf z (F.const_space m), h.map_space m]
  refine (key (h.frame ∘ ![T, T']) _ _ y _ (by simpa [h.sites_eq m] using Cycle.on_emb h.emb z o)).trans_le ?_
  have r : rk ((h.frame T).K y (τ.app ψ)) = T.unit * (G.vol T.width - ψ.area) := by
    rw [S'.rk_K ⟨F'.subset (h.mem m), s, (h.wide b m w.toWide).wide⟩, h.width_eq m, G.vol_mul, τ.area_app, ← h.unit_eq m]; ring
  rw [e] at k; rw [h.emb.rk_eq z]; erw [r]; exact sub_le_comm.1 k

end Frame.Leaks
end SteinbergForms
