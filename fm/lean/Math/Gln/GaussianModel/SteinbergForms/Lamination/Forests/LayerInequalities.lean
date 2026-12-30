import Gln.GaussianModel.SteinbergForms.Lamination.Forests.DiagonalsAndKernels
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.TriangleEdges
import Gln.GaussianModel.SteinbergForms.Variety.Frames.Kernels
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset Cell

namespace Move
variable {G : DimGroup} {A B C E ψ : Cell G} (f g : G)

theorem sub : f • (C - A) = f • C - f • A := by ext; simp [Cell.mem_sub]
theorem peak : ((g • ψ).about f⁻¹).peak = ψ.peak := by simp
theorem supp {u} (h : u ∈ ((g • ψ).about f⁻¹).supp) : g⁻¹ * u * f ∈ ψ.supp := by simpa [supp_about_eq, supp_translate_eq, mul_assoc] using h

theorem margin (l : ψ.Margin A B) : ((g • ψ).about f⁻¹).Margin (f • A) (g • B) := fun u v p q a b => by
  simpa [mul_assoc] using l (g⁻¹ * (u * f)) (f⁻¹ * v) p q (by simpa using a) (by simpa using b)

theorem layer (h : ∀ u v c b, (u, c) ∈ C → (u, c) ∉ A → (v, b) ∈ B → (v, c + b) ∈ E) (u v) :
    ∀ c b, (u, c) ∈ f • C → (u, c) ∉ f • A → (v, b) ∈ g • B → (v, c + b) ∈ g • E := by simpa using h (f⁻¹ * u) (g⁻¹ * v)

end Move

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A B C E ψ : Cell 𝔾}

section
variable {V : Type} [Fintype V] [DecidableEq V] {L : Cuts K (V → Hs₂) (V → LeafGroup)} {x : V ⊕ LeafGroup × Hs₂} {u v : V} {s : L.Fun}

omit [DecidableEq V] in
theorem mem_jointKer_two {e f : Edge V} (h : ∀ δ ε a b, ∀ᶠ Z in L.fine, (e.addr δ Z.pt, a) ∈ A → (f.addr ε Z.pt, b) ∈ B →
    L.only Z.set s ∈ L.boxIdeal (e.dist δ) a ⊔ L.boxIdeal (f.dist ε) b) : s ∈ jointKer L ![e, f] (![A, B] ·) := by
  simp only [jointKer, Submodule.mem_iInf, Submodule.mem_comap]
  exact fun δ t Z a k => only_mem_of_fine a ((h (δ 0) (δ 1) (t 0) (t 1)).mono fun Y h l =>
    sup_le (le_iSup (fun k => L.boxIdeal ((![e, f] k).dist (δ k)) (t k)) 0) (le_iSup (fun k => L.boxIdeal ((![e, f] k).dist (δ k)) (t k)) 1)
      (h (k _ (l Y.mem) 0) (k _ (l Y.mem) 1)))

theorem ker_inf_ker_le (f : IsForest ![⟨x, u⟩, ⟨x, v⟩]) (h : ψ.Margin (C - A) B) {η} (o : 0 < η) :
    Edge.ker ⟨x, u⟩ L A ⊓ Edge.ker ⟨x, v⟩ L B ≤ jointKer L ![⟨x, u⟩, ⟨.inl u, v⟩] (![C.lower η, ψ] ·) := fun s k => mem_jointKer_two fun δ ε c d => by
  obtain ⟨E, grid⟩ := f.exists_grid L δ (ε * δ) (half_pos o) (A.peak ⊔ B.peak)
  filter_upwards [E.eventually_all.2 fun β _ => (Edge.fine_ker k.1 δ β.1).and (Edge.fine_ker k.2 (ε * δ) β.2)] with Z k hc hd
  refine grid _ _ (only_univ_cut Z.measurable s) fun β mem a a₀ b b₀ p q near nA nB _ => ?_
  suffices ∃ j, c j ≤ a j ∨ c j + d j < a j + b j from this.imp fun j l => (vanish_mul_le_sup (Edge.isIdeal ..) (Edge.isIdeal ..)
    (Edge.dist_mul_le x u v δ ε j) (a₀ j) (b₀ j) l).trans (sup_le_sup (vanishTo_le_boxIdeal ..) (vanishTo_le_boxIdeal ..))
  by_contra! l
  have := h _ (Edge.addr ⟨x, u⟩ δ Z.pt) _ ((c · + η) - β.1) hd ⟨fun j => by dsimp; linarith [l j, near j], β.1, p, fun h => nA (le_sup_of_le_left (le_peak h)) ((k β mem).1 h),
    by simpa [o.le] using hc.2⟩
  rw [← Edge.addr_mul] at this
  replace := mem_of_le this q fun j => by dsimp; linarith [l j, near j]
  exact nB (le_sup_of_le_right (le_peak this)) ((k β mem).2 this)

theorem ker_layer_le (f : IsForest ![⟨x, u⟩, ⟨.inl u, v⟩]) (h : InGraphs ψ (C - A) B)
    (big : ∀ u v c b, (u, c) ∈ C → (u, c) ∉ A → (v, b) ∈ B → (v, c + b) ∈ E) {η} (o : 0 < η) :
    (Edge.ker ⟨.inl u, v⟩ L ψ ⊔ Edge.ker ⟨x, v⟩ L E) ⊓ Edge.ker ⟨x, u⟩ L A ≤ jointKer L ![⟨x, u⟩, ⟨x, v⟩] (![C.lower η, B] ·) := fun s k =>
  mem_jointKer_two fun δ ε c d => by
  obtain ⟨ε, rfl⟩ := mul_right_surjective δ ε
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 k.1
  obtain ⟨G, grid⟩ := f.exists_grid L δ ε (by linarith : 0 < η / 3) (A.peak ⊔ C.peak ⊔ ψ.peak)
  filter_upwards [G.eventually_all.2 fun β _ => (Edge.fine_ker k.2 δ β.1).and (Edge.fine_ker hy ε β.2), Edge.fine_ker hz (ε * δ) ((c · + η) + d)]
    with Z k kE hc hd
  refine grid _ _ (only_univ_cut Z.measurable s) fun β mem a a₀ b b₀ p q near nA _ both => ?_
  suffices ∃ j, c j ≤ a j ∨ c j + d j < a j + b j from this.imp fun j l => (vanish_mul_le_sup (Edge.isIdeal ..) (Edge.isIdeal ..)
    (Edge.dist_le_mul x u v δ ε j) (a₀ j) (b₀ j) l).trans (sup_le_sup (vanishTo_le_boxIdeal ..) (vanishTo_le_boxIdeal ..))
  by_contra! l
  replace hc : (Edge.addr ⟨x, u⟩ δ Z.pt, (c · + η)) ∈ C := by simpa [o.le] using hc.2
  replace nA : (Edge.addr ⟨x, u⟩ δ Z.pt, β.1) ∉ A := fun h => nA (le_sup_of_le_left (le_sup_of_le_left (le_peak h))) ((k β mem).1 h)
  have le : β.1 ≤ (c · + η) := fun j => by dsimp; linarith [l j, near j]
  have := h (Edge.addr ⟨x, u⟩ δ Z.pt) _ ((c · + η) - β.1) _ ⟨fun j => by dsimp; linarith [l j, near j], β.1, p, nA, by simpa using hc⟩ hd
  rw [Edge.addr_mul x u, mul_inv_cancel_right] at this
  replace := mem_of_le this q fun j => by dsimp; linarith [l j, near j]
  replace big := big _ _ _ _ hc (fun h => nA (mem_of_le h p le)) hd
  refine both (le_sup_of_le_left (le_sup_of_le_right (le.trans (le_peak hc)))) (le_sup_of_le_right (le_peak this)) ?_
  rw [← e, map_add]
  exact add_mem (Submodule.mem_sup_right ((k β mem).2 this)) ((iSup_le fun j => (vanishTo_le_sup (Edge.isIdeal ..) (Edge.isIdeal ..)
    (Edge.dist_mul_le x u v δ ε j) (pos big j).le (by dsimp; linarith [l j, near j])).trans
      (sup_le_sup (vanishTo_le_boxIdeal _ β.1 j) (vanishTo_le_boxIdeal _ β.2 j)) : L.boxIdeal _ _ ≤ _) (kE big))

end

namespace DisjointFramings

def two (T T' : Framing K) (d : Disjoint T.source.sites T'.source.sites) : DisjointFramings K (Fin 2) :=
  ⟨![T, T'], by simpa [Pairwise, Fin.forall_fin_two] using ⟨d, d.symm⟩⟩

variable (T : DisjointFramings K (Fin 2)) (x : LeafGroup × Hs₂)

theorem isForest_path : IsForest ![(⟨.inr x, 0⟩ : Edge (Fin 2)), ⟨.inl 0, 1⟩] := ⟨by simp [Injective, Fin.forall_fin_two], Fin.val, by simp [Fin.forall_fin_two]⟩

theorem space_two : T.source.space = (T 0).frame.space ⊓ (T 1).frame.space :=
  T.space_eq.trans (eq_of_forall_le_iff fun _ => by simp [Fin.forall_fin_two])

theorem sub_cell_zero (ψ : Cell 𝔾) : T.source.sub (Edge.ker ⟨.inr x, 0⟩ T.label.toCuts ψ) = (T 0).frame.K (place x.1 x.2) ψ ⊓ (T 1).frame.space := by
  rw [T.sub_ker_cell, space_two, inf_right_comm, inf_eq_right.2 (Frame.K_le ..)]

theorem sub_cell_one (ψ : Cell 𝔾) : T.source.sub (Edge.ker ⟨.inr x, 1⟩ T.label.toCuts ψ) = (T 0).frame.space ⊓ (T 1).frame.K (place x.1 x.2) ψ := by
  rw [T.sub_ker_cell, space_two, inf_assoc, inf_eq_right.2 (Frame.K_le ..)]

theorem sub_graph_two (ψ : Cell 𝔾) : T.source.sub (Edge.ker ⟨.inl 0, 1⟩ T.label.toCuts ψ) = (T 0).frame.D (T 1).frame ψ := by
  rw [T.sub_ker_graph (by simp), space_two, inf_eq_right.2 (Frame.D_le ..)]

theorem le_layer (l : A ≤ C) (h : InGraphs ψ (C - A) B) (big : ∀ u v c b, (u, c) ∈ C → (u, c) ∉ A → (v, b) ∈ B → (v, c + b) ∈ E) (x) :
    ((T 0).frame.D (T 1).frame ψ ⊔ (T 0).frame.space ⊓ (T 1).frame.K x E) ⊓ (T 0).frame.K x A ≤
      (T 0).frame.K x C ⊓ (T 1).frame.space ⊔ (T 0).frame.K x A ⊓ (T 1).frame.K x B := by
  obtain ⟨g, z, rfl⟩ := exists_place x
  suffices ((T 0).frame.D (T 1).frame ψ ⊔ (T 0).frame.space ⊓ (T 1).frame.K (place g z) E) ⊓ ((T 0).frame.K (place g z) A ⊓ (T 1).frame.space) ≤
      (T 1).frame.K (place g z) B ⊔ (T 0).frame.K (place g z) C by
    rw [inf_comm ((T 0).frame.K _ A), ← sup_inf_assoc_of_le _ (inf_le_of_left_le (Frame.K_anti _ _ l)), sup_comm (_ ⊓ _), ← sup_inf_assoc_of_le _ (Frame.K_le ..)]
    have a := inf_le_of_left_le (b := (T 0).frame.K (place g z) A) (sup_le ((T 0).frame.D_le_right (T 1).frame ψ)
      (inf_le_of_right_le (a := (T 0).frame.space) ((T 1).frame.K_le (place g z) E)))
    exact le_inf (le_inf ((le_inf inf_le_left (le_inf inf_le_right a)).trans this) a) inf_le_right
  refine ge_of_tendsto (x := 𝓝[>] 0) ((tendsto_const_nhds.sup_nhds (Frame.tendsto_K_lower ..)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun η o => ?_)
  have := T.source.sub_mono ((inf_le_inf_right _ (sup_le_sup_right (inf_le_right (a := T.label.sections T.cocycle)) _)).trans
    (ker_layer_le (isForest_path (g, z)) h big o))
  rw [T.source.sub_inf, T.source.sub_sup inf_le_left, T.source.sub_sections_inf, sub_cell_zero, sub_cell_one, sub_graph_two,
    show ![(⟨.inr (g, z), 0⟩ : Edge (Fin 2)), ⟨.inr (g, z), 1⟩] = fun k => ⟨.inr (g, z), k⟩ by simp [funext_iff, Fin.forall_fin_two]] at this
  exact this.trans ((T.sub_jointKer_cells injective_id (fun _ => (g, z)) ![C.lower η, B]).trans_le
    (inf_le_of_right_le (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_right, le_sup_left⟩))))

theorem le_D_sup {k} (b : Edge.Bears (V := Fin 2) ⟨.inr x, 0⟩ C.supp k) (s : Sparse graphSpread ψ.supp)
    (v : ∀ j, unitThicknessEdgeWidthCost * (k * C.peak j + ψ.peak j) < (T 0).w j) (w : ∀ j, unitThicknessEdgeWidthCost * ψ.peak j < (T 1).w j) (h : ψ.Margin (C - A) B) :
    (T 0).frame.K (place x.1 x.2) A ⊓ (T 1).frame.K (place x.1 x.2) B ≤ (T 0).frame.D (T 1).frame ψ ⊔ (T 0).frame.K (place x.1 x.2) C ⊓ (T 1).frame.space := by
  refine ge_of_tendsto (x := 𝓝[>] 0) ((tendsto_const_nhds.sup_nhds ((Frame.tendsto_K_lower ..).inf_nhds tendsto_const_nhds)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun η o => ?_)
  have f : T.Fits ![⟨.inr x, 0⟩, ⟨.inl 0, 1⟩] ![C, ψ] := ⟨isForest_path x, ![k, 1], Fin.forall_fin_two.2 ⟨b, Edge.bears_of_sparse _ ψ.isCompact_supp s⟩,
    Fin.forall_fin_two.2 ⟨fun j => by simpa [Edge.deg] using v j, fun j => by simpa [Edge.deg] using w j⟩⟩
  have := (T.source.sub_mono (ker_inf_ker_le (x := .inr x) (u := 0) (v := 1) ⟨by simp [Injective, Fin.forall_fin_two], 0, by simp [Fin.forall_fin_two]⟩ h o)).trans
    (f.sub_jointKer_of_le (Fin.forall_fin_two.2 ⟨C.lower_le_self η, le_rfl⟩))
  rw [T.source.sub_inf, sub_cell_zero, sub_cell_one] at this
  exact (le_inf (inf_le_inf_left _ (Frame.K_le ..)) (inf_le_inf_right _ (Frame.K_le ..))).trans (this.trans
    (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_of_le_right (T.sub_cell_zero ..).le, le_sup_of_le_left (T.sub_graph_two _).le⟩)))

end DisjointFramings

theorem le_layer {T T' : Frame K 𝔾 Point} (a : T ∈ frames K) (b : T' ∈ frames K) (d : Disjoint T.sites T'.sites) (x) (l : A ≤ C) (h : InGraphs ψ (C - A) B)
    (big : ∀ u v c b, (u, c) ∈ C → (u, c) ∉ A → (v, b) ∈ B → (v, c + b) ∈ E) :
    (T.D T' ψ ⊔ T.space ⊓ T'.K x E) ⊓ T.K x A ≤ T.K x C ⊓ T'.space ⊔ T.K x A ⊓ T'.K x B := by
  obtain ⟨⟨T, f, rfl⟩, T', g, rfl⟩ := And.intro a b
  rw [Frame.D_translate]
  exact (DisjointFramings.two T T' d).le_layer (translate_mono l f) (Move.sub f ▸ (inGraphs_translate f g).2 h) (Move.layer f g big) x

variable (K) in
theorem eventually_le_D_sup : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ {T T' ψ} {A B C : Cell 𝔾},
    (Frames.mk (frames K) b V).Fits T ψ → (Frames.mk (frames K) b V).Fits T' ψ → Disjoint T.sites T'.sites → ∀ s : Finset 𝔾,
      C.supp ⊆ (s : Set 𝔾) * V → (b * #s) • C.peak ≤ T.width → ∀ x, ψ.Margin (C - A) B → T.K x A ⊓ T'.K x B ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space := by
  filter_upwards [eventually_sparse graphSpread] with V sp
  filter_upwards [eventually_bound K] with b wide T T' ψ A B C ⟨mem, small, v⟩ ⟨mem', _, w⟩ d s cover c x l
  obtain rfl | ne := s.eq_empty_or_nonempty
  · rw [show C = 0 from le_zero.1 fun p h => by simpa using cover (mem_supp h), T.K_zero]; exact le_sup_of_le_right (inf_le_inf (T.K_le ..) (T'.K_le ..))
  obtain ⟨⟨T, f, rfl⟩, T', g, rfl⟩ := And.intro mem mem'
  obtain ⟨y, z, rfl⟩ := exists_place x
  rw [Frame.D_translate]
  refine (DisjointFramings.two T T' d).le_D_sup (A := f • A) (B := g • B) (C := f • C) (y, z) (k := #s) ⟨ne.card_pos, isCompact_supp _,
    ⟨s.toList.map fun a => {u | a⁻¹ * f⁻¹ * u * 1 ∈ V}, by simp, List.forall_mem_map.2 fun a _ => sp.translate _ _, fun u h => ?_⟩, .inr ⟨_, rfl⟩⟩
    ((sp.translate g⁻¹ f).mono le_rfl fun u h => small (Move.supp f g h)) (fun j => ?_) (fun j => ?_)
    (Move.sub f ▸ Move.margin f g l)
  · obtain ⟨a, o, y, k, e⟩ := cover ((supp_translate_eq f C).le h)
    exact ⟨_, List.mem_map_of_mem (mem_toList.2 o), by simpa [mul_assoc, ← show a * y = f⁻¹ * u from e] using k⟩
  · rw [Move.peak, peak_translate]; simpa [mul_add, DisjointFramings.two] using add_lt_add (wide T ((mul_assoc ..).ge.trans (c j))) (wide T (v j))
  · rw [Move.peak]; exact (wide T' (w j)).trans (half_lt_self (T'.pos j))

end SteinbergForms.Lam
