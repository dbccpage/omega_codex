import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Boxes
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.CellProducts
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Frame
import Gln.GaussianModel.SteinbergRankThree.Surface.Frames.Kernels

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half MeasureTheory Function Filter Topology

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} {ε : ℝ}

namespace DisjointFramings

variable (T : DisjointFramings K ι) (n : a ≠ b) (ψ : Profile 𝔾)

theorem sub_boxKer_single (a x) : T.source.sub (T.label.boxKer [a] (fun _ => x) fun _ => ψ) = T.source.space ⊓ (T a).frame.K x ψ := by
  simp [T.sub_boxKer (List.nodup_singleton a)]

include n

theorem sub_pairKer (A B x) : T.source.sub (T.label.pairKer a b A B x) = T.source.space ⊓ (T a).frame.box (T b).frame x A B := by
  have e : (T a).frame.box (T b).frame x A B = (T a).source.space ⊓ (T b).source.space ⊓ ((T a).frame.K x A ⊔ (T b).frame.K x B) := by
    have k {A B S S' : K.Sub Unit} (p : A ≤ S) (q : B ≤ S') : A ⊓ S' ⊔ S ⊓ B = S ⊓ S' ⊓ (A ⊔ B) := by
      rw [inf_right_comm, inf_comm S (A ⊔ B), sup_inf_assoc_of_le _ p, sup_comm A, sup_inf_assoc_of_le _ (inf_le_left.trans q), sup_comm, inf_comm]
    exact k ((T a).source.sub_le _) ((T b).source.sub_le _)
  rw [e, ← inf_assoc, inf_eq_left.2 (le_inf (T.space_le a) (T.space_le b)), Cuts.pairKer, T.sub_boxKer (by simpa)]
  simp [iSup_or, iSup_sup_eq, n.symm]

theorem layer_le_box (x) {A B C E : Profile 𝔾} (h : ∀ u v, A u < C u → 0 < B v → C u - A u + B v ≤ ψ (v * u⁻¹) ∧ C u + B v ≤ E v) :
    (T.source.sub (T.label.graphKer a b ψ) ⊔ T.source.space ⊓ (T b).frame.K x E) ⊓ (T a).frame.K x A ≤ (T a).frame.box (T b).frame x C B := by
  suffices k : ∀ ε > 0, _ ≤ (T a).frame.box (T b).frame x (C.lower ε) (B.lower ε) from Frame.le_box_of_lower fun ε p => by
    rw [Frame.box_comm]; refine Frame.le_box_of_lower fun δ q => ?_
    rw [Frame.box_comm]; exact (k _ (lt_min p q)).trans (by gcongr <;> simp)
  intro ε p
  rw [← inf_eq_left.2 (sup_le (T.source.sub_le _) inf_le_left), inf_assoc, ← sub_boxKer_single, ← sub_boxKer_single, ← T.source.sub_sections_inf,
    ← T.source.sub_sup inf_le_left, ← T.source.sub_inf]
  refine le_trans (T.source.sub_mono ?_) ((T.sub_pairKer n ..).trans_le inf_le_right)
  rintro s ⟨q, k⟩
  obtain ⟨s, m, s', m', rfl⟩ := Submodule.mem_sup.1 q
  exact Cuts.add_mem_pairKer n p h m.2 m' k

theorem sub_graphKer_le_D : T.source.sub (T.label.graphKer a b ψ) ≤ T.source.space ⊓ (T a).frame.D (T b).frame ψ := by
  have l (c) := (T.source.sub_le (T.label.graphKer a b ψ)).trans (T.space_le c)
  refine le_inf (T.source.sub_le _) (Frame.le_D.2 ⟨le_inf (l a) (l b), fun x A B i => ?_⟩)
  obtain ⟨E, e⟩ := Divisor.exists_le_on B.hasCompactSupport A.peak
  refine le_trans (le_inf le_sup_left ((l a).trans ((T a).frame.K_zero x).ge)) (T.layer_le_box n ψ x (E := E + B) fun u v p q => ?_)
  exact ⟨by simpa using i u v p q, by simpa using (A.le_peak u).trans (e v (subset_closure q.ne'))⟩

theorem D_le_sub_graphKer (p : 0 < ε) : T.source.space ⊓ (T a).frame.D (T b).frame ψ ≤ T.source.sub (T.label.graphKer a b (ψ.lower ε)) := by
  refine le_trans ?_ (T.source.sub_mono (A := ⨅ c : Point × {c : _ × _ // InGraphs ψ c.1 c.2}, T.label.pairKer a b c.2.1.1 c.2.1.2 c.1) fun s m =>
    Cuts.mem_graphKer_lower n p fun x A B i => (Submodule.mem_iInf _).1 m (x, ⟨(A, B), i⟩))
  rw [T.source.sub_iInf fun _ => by exact Cuts.full_boxKer _ _ _]
  exact le_inf inf_le_left (le_iInf fun c => (inf_le_inf_left _ (Frame.D_le_box _ _ _ c.2.2)).trans (T.sub_pairKer n ..).ge)

theorem tendsto_sub_graphKer {α : Type*} {l : Filter α} {φ : α → Gt → ℝ} (h : ∀ᶠ k in l, ∃ ε > 0, φ k ≤ ψ.lower ε)
    (k : ∀ ε > 0, ∀ᶠ k in l, ψ.lower ε ≤ φ k) :
    Tendsto (fun k => T.source.sub (T.label.graphKer a b (φ k))) l (𝓝 (T.source.space ⊓ (T a).frame.D (T b).frame ψ)) := by
  refine Metric.tendsto_nhds.2 fun η p => ?_
  obtain ⟨ε, d, p⟩ := (((Metric.tendsto_nhds.1 ((tendsto_const_nhds (x := T.source.space)).inf_nhds
    ((T a).frame.tendsto_D_lower (T b).frame ψ)) η p).filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  filter_upwards [h, k ε p] with i ⟨δ, q, h⟩ k
  have h := (T.D_le_sub_graphKer n ψ q).trans (T.source.sub_mono (Cuts.graphKer_anti h))
  have k := (T.source.sub_mono (Cuts.graphKer_anti k)).trans (T.sub_graphKer_le_D n _)
  rw [dist_comm, dist_of_le (h.trans k)] at d
  rw [dist_comm, dist_of_le h]; linarith [rk_mono k]

theorem tendsto_inside (s : Sparse graphSpread (support ψ)) (l : ∀ u, graphCostWidth * ψ u ≤ (T a).w ⊓ (T b).w) :
    Tendsto (fun ε => T.source.sub (T.ideal (graphWeight a b (inside ε ψ)))) (𝓝[>] 0) (𝓝 (T.source.space ⊓ (T a).frame.D (T b).frame ψ)) := by
  refine (T.tendsto_sub_graphKer n ψ (φ := (inside · ψ)) (eventually_nhdsWithin_of_forall fun ε p => ⟨ε, p, inside_le_lower p ψ⟩) fun δ q => ?_).congr'
    (eventually_nhdsWithin_of_forall fun ε p => (T.sub_ideal_graphWeight n (isEdge_inside p s) fun u => by grw [inside_le p, l]).symm)
  filter_upwards [Ioo_mem_nhdsGT (half_pos q)] with ε ⟨p, l⟩ u
  exact (Divisor.lower_le_lower le_rfl (by linarith) u).trans (lower_le_inside p ψ u)

theorem D_layer_le_box (e : ∀ c, c = a ∨ c = b) (x) {A B C E : Profile 𝔾}
    (h : ∀ u v, A u < C u → 0 < B v → C u - A u + B v ≤ ψ (v * u⁻¹) ∧ C u + B v ≤ E v) :
    ((T a).frame.D (T b).frame ψ ⊔ (T a).frame.space ⊓ (T b).frame.K x E) ⊓ (T a).frame.K x A ≤ (T a).frame.box (T b).frame x C B := by
  have e : (T a).frame.space ⊓ (T b).frame.space ≤ T.source.space := T.space_eq.ge.trans' (le_iInf fun c => by obtain rfl | rfl := e c <;> simp)
  refine Frame.le_box_of_lower fun ε p => le_trans (inf_le_inf_right _ (sup_le_sup ?_ ?_)) (T.layer_le_box n (ψ.lower ε) x (A := A) (E := E) fun u v => ?_)
  · exact (le_inf ((Frame.D_le ..).trans e) le_rfl).trans (T.D_le_sub_graphKer n ψ p)
  · exact le_inf ((inf_le_inf_left _ ((T b).source.sub_le _)).trans e) inf_le_right
  · have := h u v; simp only [Divisor.lower_apply]
    generalize A u = A, B v = B, C u = C, E v = E, ψ (v * u⁻¹) = r at this ⊢; clear * - this p; grind

end DisjointFramings

omit [Datum] [ValuedField K] in
theorem layer_translate [Complete K] {H : HaarGroup} {P : Type} [MulAction H P] {T T' : Frame K H P} (x)
    (k : ∀ ψ A B C E : Profile H, (∀ u v, A u < C u → 0 < B v → C u - A u + B v ≤ ψ (v * u⁻¹) ∧ C u + B v ≤ E v) →
      (T.D T' ψ ⊔ T.space ⊓ T'.K x E) ⊓ T.K x A ≤ T.box T' x C B) (g g' : H) {ψ A B C E : Profile H}
    (h : ∀ u v, A u < C u → 0 < B v → C u - A u + B v ≤ ψ (v * u⁻¹) ∧ C u + B v ≤ E v) :
    ((T.translate g).D (T'.translate g') ψ ⊔ (T.translate g).space ⊓ (T'.translate g').K x E) ⊓ (T.translate g).K x A ≤
      (T.translate g).box (T'.translate g') x C B := by
  rw [Frame.D_translate]
  exact k _ (g • A) (g' • B) (g • C) (g' • E) fun u v => by simpa [mul_assoc] using h (g⁻¹ * u) (g'⁻¹ * v)

theorem le_layer {T T' : Frame K 𝔾 Point} (m : T ∈ frames K) (m' : T' ∈ frames K) (d : Disjoint T.sites T'.sites) (x) {ψ A B C E : Profile 𝔾}
    (l : A ≤ C) (h : ∀ u v, A u < C u → 0 < B v → C u - A u + B v ≤ ψ (v * u⁻¹) ∧ C u + B v ≤ E v) :
    (T.D T' ψ ⊔ T.space ⊓ T'.K x E) ⊓ T.K x A ≤ T.K x C ⊓ T'.space ⊔ T.K x A ⊓ T'.K x B := by
  have k : (T.D T' ψ ⊔ T.space ⊓ T'.K x E) ⊓ T.K x A ≤ T.box T' x C B := by
    obtain ⟨⟨F, g, rfl⟩, F', g', rfl⟩ := And.intro m m'
    obtain ⟨T, rfl, rfl⟩ : ∃ T : DisjointFramings K Bool, T true = F ∧ T false = F' :=
      ⟨⟨(cond · F F'), by rintro (_ | _) (_ | _) n; exacts [(n rfl).elim, d.symm, d, (n rfl).elim]⟩, rfl, rfl⟩
    exact layer_translate x (fun ψ _ _ _ _ => T.D_layer_le_box (by simp) ψ (by simp) x) g g' h
  refine (le_inf k inf_le_right).trans ?_
  rw [Frame.box, sup_inf_assoc_of_le _ (inf_le_left.trans (T.K_anti x l))]
  exact sup_le_sup_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)) _

end SteinbergRankThree.Lam
