import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.JetsOnNets
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.ProductsOfCells

noncomputable section

namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal
open Diag

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Type} [Fintype V] [DecidableEq V]

variable (K V) in
theorem Diag.exists_list {A : Cell 𝔾} (z : A ≠ 0) (w w' : Width) : ∃ S : Finset Hs₂, ∀ t : Width, t.Pos → ∀ (T : DisjointFramings K V) a b, a ≠ b →
    ∑ a, (T a).w ≤ t * w → ∀ (ψ : Cell 𝔾) (k : 𝔾), ψ.peak ≤ t * w' → ∀ X ≤ T.source.space,
      (∀ y ∈ S, X ≤ T.source.sub (overCell T.label.toCuts a b (1, y) ψ (k • t • A))) → X ≤ T.source.sub (Edge.ker ⟨.inl a, b⟩ T.label.toCuts (SetLike.coe ψ)) := by
  obtain ⟨u, c, z⟩ := Cell.ne_zero.1 z
  obtain ⟨W, large⟩ := (eventually_all.2 fun j => (tendsto_natCast_atTop_atTop.atTop_mul_const (Cell.pos z j)).eventually_ge_atTop (w j ⊔ w' j)).exists
  have o : IsOpen {u : Gd | (u, c) ∈ A} := A.isOpen.preimage (continuous_id.prodMk continuous_const)
  refine (exists_net V K o ⟨u, z⟩ (A.isCompact_supp.closure_of_subset fun _ => Cell.mem_supp) (6 * (6 * ((m + 1) * W)))).imp
    fun S net t p T a b n wide ψ k thick X x h => ?_
  have le (j) : t j * (w j ⊔ w' j) ≤ W * (t * c) j := (mul_le_mul_of_nonneg_left (large j) (p j).le).trans_eq (mul_left_comm ..)
  simp only [mul_max_of_nonneg _ _ (p _).le, sup_le_iff] at le
  have q := p.mul (Cell.pos z)
  refine le_trans ?_ (T.source.sub_mono (A := T.label.sections T.cocycle ⊓ ⨅ y : S, overCell T.label.toCuts a b (1, y) ψ (k • t • A))
    fun s ⟨sec, h⟩ => Edge.mem_ker.2 fun δ r Z z l => ((isBox_graph n δ).only_mem_iff z).2 ?_)
  · rw [T.source.sub_sections_inf, T.source.sub_iInf fun _ => full_overCell]
    exact le_inf x (le_iInf fun y => h y y.2)
  obtain rfl | ⟨g, mem⟩ := Z.eq_empty_or_nonempty
  · simp
  refine net (t * c) q _ _ a k⁻¹ (((grows T sec fun j => by simpa only [Finset.sum_apply] using (wide j).trans (le j).1).graphJets n δ q fun j => ?_).only z)
    fun γ y s => Edge.mem_ker.1 (mem_overCell.1 ((Submodule.mem_iInf _).1 h ⟨y, s⟩) δ r Z z l) γ _ _
      (o.preimage (f := fun g : V → LeafGroup => k⁻¹ * shift 1 (g a) γ) (by fun_prop)).measurableSet fun g h => Cell.mem_translate.2 ((Cell.mul_mem_scale p).2 h)
  exact ((Cell.le_peak (l g mem) j).trans ((thick j).trans (le j).2)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ m.succ_pos)) (q j).le)

namespace DisjointFramings
variable (T : DisjointFramings K V)

theorem sub_ker_graph {u v} (h : u ≠ v) (ψ : Cell 𝔾) :
    T.source.sub (Edge.ker ⟨.inl u, v⟩ T.label.toCuts (SetLike.coe ψ)) = T.source.space ⊓ (T u).frame.D (T v).frame ψ := by
  refine le_antisymm (le_inf (T.source.sub_le _) (Frame.le_D.2 ⟨(T.source.sub_le _).trans (le_inf (T.space_le u) (T.space_le v)), fun x A B i => ?_⟩)) ?_
  · obtain ⟨g, z, rfl⟩ := exists_place x
    exact Frame.le_box_of_lower fun ε p => (T.source.sub_mono (ker_le_pairKer (x := (g, z)) i p)).trans ((T.sub_pairKer h _ _ _).trans_le inf_le_right)
  refine le_trans ?_ (T.source.sub_mono (A := ⨅ ε : Set.Ioi (0 : ℝ), Edge.ker ⟨.inl u, v⟩ T.label.toCuts (SetLike.coe (ψ.lower ε))) fun s k =>
    mem_ker_of_lower (by simpa) fun ε p => (Submodule.mem_iInf _).1 k ⟨ε, p⟩)
  rw [T.source.sub_iInf fun _ => Edge.full_ker (e := ⟨.inl u, v⟩) (by simpa) _ _]
  refine le_inf inf_le_left (le_iInf fun ⟨ε, p⟩ => ?_)
  obtain ⟨δ, q, i⟩ := (ψ.inside_lower p).exists_between
  obtain ⟨η, r, i⟩ := i.exists_between
  obtain ⟨A, z, margin, i⟩ := (Cell.thin_ne_zero.and (i.margin_right.and (ψ.thin_inGraphs q))).exists
  obtain ⟨S, k⟩ := Diag.exists_list K V z (∑ a, (T a).w) (ψ.lower ε).peak
  refine k 1 Width.pos_one T u v h (one_mul _).ge _ 1 (one_mul _).ge _ inf_le_left fun y _ => ?_
  rw [Cell.one_scale, one_smul]
  exact (inf_le_inf_left _ (Frame.D_le_box _ _ _ i)).trans ((T.sub_pairKer h (1, y) _ _).ge.trans (T.source.sub_mono (pairKer_le_overCell h margin r)))

theorem tendsto_sub_ker_lower {e : Edge V} (h : e.start ≠ .inl e.tip) (ψ : Cell 𝔾) :
    Tendsto (fun ε => T.source.sub (e.ker T.label.toCuts (SetLike.coe (ψ.lower ε)))) (𝓝 0) (𝓝 (T.source.sub (e.ker T.label.toCuts (SetLike.coe ψ)))) := by
  obtain ⟨u | x, v⟩ := e
  · simp only [T.sub_ker_graph (u := u) (v := v) (by simpa using h)]; exact tendsto_const_nhds.inf_nhds (Frame.tendsto_D_lower _ _ ψ)
  · simp only [T.sub_ker_cell]; exact tendsto_const_nhds.inf_nhds (Frame.tendsto_K_lower _ _ ψ)

end DisjointFramings
end SteinbergForms.Lam
