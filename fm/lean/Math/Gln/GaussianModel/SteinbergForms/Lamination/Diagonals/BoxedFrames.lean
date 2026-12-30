import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.ThickGraphKernels
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.InjectiveLists

noncomputable section

namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal
open Diag
open scoped Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

variable (K) in
theorem listed_frames : Diag.Listed (frames K) := by
  intro w ψ C z
  obtain ⟨S, h⟩ := Diag.exists_list K Bool z (rate⁻¹ • w) ψ.peak
  refine ⟨_, fun j => place 1 (S.equivFin.symm j), ?_⟩
  rintro t p _ ⟨A, g, rfl⟩ _ ⟨B, g', rfl⟩ d (l : rate • A.w + rate • B.w = _)
  obtain ⟨T, rfl, rfl⟩ : ∃ T : DisjointFramings K Bool, T true = A ∧ T false = B :=
    ⟨⟨(cond · A B), by rintro (_ | _) (_ | _) n; exacts [(n rfl).elim, d.symm, d, (n rfl).elim]⟩, rfl, rfl⟩
  have e : (T true).source.space ⊓ (T false).source.space ≤ T.source.space := by rw [T.space_eq, iInf_bool_eq]
  have n : true ≠ false := by simp
  rw [Frame.D_translate]
  refine (h t p T _ _ n ?_ _ g (by rw [Cell.peak_about, Cell.peak_translate, Cell.peak_scale p]) _ (inf_le_left.trans e)
    fun y k => inf_le_right.trans (iInf_le_of_le (S.equivFin ⟨y, k⟩) ?_)).trans
    ((T.sub_ker_graph n ((g' • t • ψ).about g⁻¹)).trans_le inf_le_right)
  · rw [Fintype.sum_bool, mul_smul_comm, ← l, ← smul_add, inv_smul_smul₀ rate_pos.ne']
  simp only [Equiv.symm_apply_apply]
  refine sup_le (le_trans ?_ (T.source.sub_mono (graph_le_overCell n))) (le_trans ?_ (T.source.sub_mono (cell_le_overCell n)))
  · rw [T.sub_ker_graph n]; exact le_inf ((Frame.D_le ..).trans e) le_rfl
  · rw [T.sub_ker_cell]; exact le_inf ((inf_le_inf_right _ ((T true).source.sub_le _)).trans e) inf_le_left

theorem boxed (S : Frames K 𝔾 Point) (e : S.frames = frames K) (one_le_bound : 1 ≤ S.bound) (nhd_mem : S.nhd ∈ 𝓝 1)
    (le_layer : ∀ {T T' ψ}, S.Fits T ψ → S.Fits T' ψ → Disjoint T.sites T'.sites → ∀ (x) {A B C E : Cell 𝔾}, A ≤ C →
      InGraphs ψ (C - A) B → (∀ u v c b, (u, c) ∈ C → (u, c) ∉ A → (v, b) ∈ B → (v, c + b) ∈ E) →
        (T.D T' ψ ⊔ T.space ⊓ T'.K x E) ⊓ T.K x A ≤ T.K x C ⊓ T'.space ⊔ T.K x A ⊓ T'.K x B)
    (le_D_sup_of_cover : ∀ {T T' ψ} {A B C : Cell 𝔾}, S.Fits T ψ → S.Fits T' ψ → Disjoint T.sites T'.sites → ∀ s : Finset 𝔾,
      C.supp ⊆ (s : Set 𝔾) * S.nhd → (S.bound * s.card) • C.peak ≤ T.width → ∀ x, ψ.Margin (C - A) B →
        T.K x A ⊓ T'.K x B ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space) (w w' : Width) (ψ : Cell 𝔾) :
    ∀ ε > 0, ∃ (n : ℕ) (A B : Fin n → Cell 𝔾), (∀ j, InGraphs ψ (A j) (B j)) ∧ ∀ t : Width, t.Pos →
      ∀ T T', S.Fits T (t • ψ) → S.Fits T' (t • ψ) → Disjoint T.sites T'.sites → T.width = t * w → T'.width = t * w' → ∃ x : Fin n → Point,
        exc (T.space ⊓ T'.space ⊓ Finset.univ.inf fun j => T.box T' (x j) (t • A j) (t • B j)) (T.D T' (t • ψ)) ≤ ε * (rk T.space * rk T'.space) := by
  refine Layered.boxed ⟨one_pos.trans_le one_le_bound, nhd_mem, fun {T T' ψ A B C} f f' d x l i => ?_,
    fun f f' d c x k => le_D_sup_of_cover f f' d {1} (by simpa using c.small) (by simpa using c.wide) x k⟩ (e ▸ listed_frames K) w w' ψ
  obtain ⟨E, h⟩ := Cell.exists_le_on B.isCompact_supp (C.peak + B.peak)
  exact (inf_le_inf_right _ le_sup_left).trans (le_layer f f' d x (E := E) l i fun _ _ _ _ p _ q =>
    h _ (Cell.mem_supp q) _ ((Cell.pos p).add (Cell.pos q).le) (add_le_add (Cell.le_peak p) (Cell.le_peak q)))

end SteinbergForms.Lam
