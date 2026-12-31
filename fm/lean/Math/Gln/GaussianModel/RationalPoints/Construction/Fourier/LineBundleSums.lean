import Gln.GaussianModel.RationalPoints.Construction.Fourier.Splitting
import Gln.GaussianModel.RationalPoints.Construction.Poincare.BellInequalityBundles

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle Module Submodule Herm
variable {k : Type} [Field k] [Ground k] {ι κ σ X : Type} [Finite ι] [Finite κ] [Fintype σ] [Variety k X] {N : Herm σ} {r m : ℕ}
  {E : (σ → M k) → Submodule k (ι → k)}

theorem of_frames {ξ η : LineBundle X} {u : X → ι → k} {v : X → κ → k} (h : ∀ i, (u · i) ∈ ξ.sec) (h' : ∀ i, (v · i) ∈ η.sec) (n : ∀ p, u p ≠ 0)
    (n' : ∀ p, v p ≠ 0) (e : ξ.cls = η.cls) : Vect.of (fun p => k ∙ u p) = .of fun p => k ∙ v p := by
  obtain ⟨c, a, z⟩ := cls_eq_iff.1 e
  have b := (isFrame (ξ := ξ) (u := fun p => Sum.elim (u p) (c p • v p)) (Sum.rec h fun i => mem_cast (mul_mem a (h' i)) (div_mul_cancel ..))
    fun p z => n p (congrArg (· ∘ Sum.inl) z)).bundle
  have q := (Vect.of_span_act b (Mat.fst.toK k) (by simpa)).trans (Vect.of_span_act b (Mat.snd.toK k) fun p => by simpa [funext_iff, z] using n' p).symm
  simpa [← fun p => span_singleton_smul_eq (z p).isUnit (v p), Pi.smul_def] using q

theorem exists_frame_L (h : Effective N) : ∃ (ξ : LineBundle (σ → M k)) (κ : Type) (_ : Finite κ) (v : _ → κ → k), ξ.cls = Pic.L k N ∧
    (∀ i, (v · i) ∈ ξ.sec) ∧ (∀ p, v p ≠ 0) ∧ Vect.of (fun p => k ∙ v p) = Vect.L k (-N) := by
  obtain ⟨n, a, rfl⟩ := h.exists_sum
  refine ⟨_, _, inferInstance, fun p c => chart c (M.rows a p), by simp [Pic.L_square]; rfl, chart_mem fun l => .row (a l), fun p z => ?_, ?_⟩
  · obtain ⟨c, e⟩ := exists_chart (M.rows a p); exact one_ne_zero (e.symm.trans (congrFun z c))
  · rw [← Finset.sum_neg_distrib, Vect.L_sum]
    exact (Vect.of_chart (φ := M.rows a) fun l => .row (a l)).2.trans (Finset.prod_congr rfl fun l _ => Vect.of_pencil (a l))

theorem Splits.exists_frame (h : Splits E r (Pic.L k N)) (e : Effective N) : ∃ (κ : Type) (_ : Finite κ) (v : _ → κ → k) (s : Fin r → ι → κ), IsFrame v ∧
    Vect.of (fun p => k ∙ v p) = Vect.L k (-N) ∧ (∀ p, E p = span k (.range fun a i => v p (s a i))) ∧ ∀ p, LinearIndependent k fun a i => v p (s a i) := by
  obtain ⟨ξ, κ, _, v, c, m, n, q⟩ := exists_frame_L (k := k) e
  obtain ⟨u, a, s⟩ := h.exists_columns c
  let w (p : σ → M k) : κ ⊕ Fin r × ι → k := Sum.elim (v p) fun i => u i.1 p i.2
  have b : ∀ i, (w · i) ∈ ξ.sec := Sum.rec m fun _ => a _ _
  have z (p) : w p ≠ 0 := fun z => n p (congrArg (· ∘ Sum.inl) z)
  exact ⟨_, inferInstance, w, fun a i => .inr (a, i), isFrame b z, (of_frames b m z n rfl).trans q, s⟩

theorem Splits.of_eq (h : Splits E r (Pic.L k N)) (e : Effective N) : Vect.of E = (r : Vect (σ → M k)) * Vect.L k (-N) := by
  obtain ⟨κ, _, v, s, f, q, e, -⟩ := h.exists_frame e
  have t : Subbundle fun _ : σ → M k => (⊤ : Submodule k (Fin r → k)) := .const _
  have b := t.tensor f.bundle
  suffices Vect.of (fun p => tensor (⊤ : Submodule k (Fin r → k)) (k ∙ v p)) = Vect.of E by simp [← this, Vect.of_tensor t f.bundle, q]
  rw [Vect.of_eq b, Vect.of_eq h.subbundle]
  refine QuotientVectorBundle.cls_eq_of_onto (scalarMatrixOf k fun x i => ∑ a, x (a, s a i)) (fun p => (sup_bot_eq _).trans ?_) (by simp)
    (by rw [QuotientVectorBundle.rank_sub _ 0, QuotientVectorBundle.rank_sub _ 0]; simp [h.rank, finrank_span_singleton (f.ne _)])
  refine le_antisymm (map_le_iff_le_comap.2 (tensor_le.2 fun c _ w m => ?_)) fun x m => ?_
  · obtain ⟨t, rfl⟩ := mem_span_singleton.1 m
    exact (e p).ge ((mem_span_range_iff_exists_fun k).2 ⟨(c · * t), by simp [funext_iff, mul_assoc]⟩)
  · obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun k).1 ((e p).le m)
    exact ⟨_, mul_mem_tensor (v := c) mem_top (mem_span_singleton_self _), by simp [funext_iff]⟩

theorem Splits.quot_eq (h : Splits (fun p => perp (E p)) r (Pic.L k N)) (e : Effective N) (b : Subbundle E) :
    (QuotientVectorBundle.quot b).cls = (r : Vect (σ → M k)) * Vect.L k N := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨κ, _, v, s, f, q, e, i⟩ := h.exists_frame e
  suffices Vect.L k (-N) * (QuotientVectorBundle.quot b).cls = Vect.of (ι := Fin r) fun _ => ⊤ by
    simpa [← mul_assoc, ← Vect.L_add, mul_comm (r : Vect (σ → M k))] using congrArg (Vect.L k N * ·) this
  rw [← q, Vect.of_eq f.bundle, Vect.of_eq (.const _), Vect.cls_mul]
  refine QuotientVectorBundle.cls_eq_of_onto (scalarMatrixOf k fun x a => ∑ i, x (s a i, i)) (fun p => top_unique fun y _ => mem_sup_left ?_) (fun p => ?_) ?_
  · obtain ⟨w, rfl⟩ : y ∈ LinearMap.range (Matrix.of fun a i => v p (s a i)).mulVecLin :=
      (eq_top_of_finrank_eq ((LinearIndependent.rank_matrix (M := .of fun a i => v p (s a i)) (i p)).trans (by simp))).ge mem_top
    exact ⟨_, mul_mem_tensor (w := w) (mem_span_singleton_self _) mem_top, by simp; rfl⟩
  · simp only [QuotientVectorBundle.bot_tensor, bot_sup_eq, map_le_iff_le_comap, tensor_le, mem_span_singleton]
    rintro _ ⟨t, rfl⟩ w m
    have this (a) := mem_iff_perp.1 m _ ((e p).ge (subset_span ⟨a, rfl⟩))
    simpa [funext_iff, mul_assoc, ← Finset.mul_sum, dotProduct] using fun a => Or.inr (this a)
  · have a := (QuotientVectorBundle.quot b).finrank_eq 0; have c := finrank_add_perp (E 0)
    rw [QuotientVectorBundle.rank_mul, QuotientVectorBundle.rank_sub _ 0, QuotientVectorBundle.rank_sub _ 0]; rw [h.rank] at c
    simp [finrank_span_singleton (f.ne _)] at a c ⊢; omega

theorem low_of_eq {x : Vect (σ → M k)} (h : x = r * Vect.L k (-N)) (e : Effective (m • 1 - N)) : x.Low m := by
  obtain ⟨ι, _, E, b, q⟩ := Vect.exists_quot k e
  refine ⟨Nat.card ι * r, Vect.of E * ((r : Vect (σ → M k)) * Vect.L k (-(m • 1))), ?_⟩
  convert (QuotientVectorBundle.quot b).exact.mul ((r : Vect (σ → M k)) * Vect.L k (-(m • 1))) using 1
  · simp [mul_assoc]
  · rw [h, q, mul_left_comm, ← Vect.L_add]; abel_nf

theorem high_of_eq {x : Vect (σ → M k)} (h : x = r * Vect.L k N) (e : Effective (m • 1 - N)) : x.High m := by
  obtain ⟨ι, _, E, b, q⟩ := Vect.exists_sub k e
  refine ⟨Nat.card ι * r, (QuotientVectorBundle.quot b).cls * ((r : Vect (σ → M k)) * Vect.L k (m • 1)), ?_⟩
  convert (QuotientVectorBundle.quot b).exact.mul ((r : Vect (σ → M k)) * Vect.L k (m • 1)) using 1
  · rw [h, q, mul_left_comm, ← Vect.L_add]; abel_nf
  · simp [mul_assoc]

end GaussianFoundations.Points.Construction.Fourier
