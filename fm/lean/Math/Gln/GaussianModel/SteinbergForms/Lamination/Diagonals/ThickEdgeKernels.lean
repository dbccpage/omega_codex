import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.TaylorTwoVariables
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.TriangleEdges
import Gln.GaussianModel.SteinbergForms.Variety.Cell.Basic

noncomputable section

namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V ι : Type} [Fintype V] {L : Cuts K (V → Hs₂) (V → LeafGroup)} {s : L.Fun}
  {e : Edge V} {a b : V} {x : LeafGroup × Hs₂} {ψ A B : Cell 𝔾} {ε : ℝ}

namespace Diag

theorem boxIdeal_le_sup {θ} {e' : Edge V} {δ δ'} (h : ∀ j z, θ j z ≤ e.dist δ j z ⊔ e'.dist δ' j z) {t u w : Width} (p : w.Pos)
    (l : ∀ j, t j + u j < w j) : L.boxIdeal θ w ≤ L.boxIdeal (e.dist δ) t ⊔ L.boxIdeal (e'.dist δ') u := iSup_le fun j =>
  (vanishTo_le_sup (Edge.isIdeal ..) (Edge.isIdeal ..) (h j) (p j).le (l j)).trans (sup_le_sup (vanishTo_le_boxIdeal ..) (vanishTo_le_boxIdeal ..))

theorem only_mem_ker {Y ψ} (y : MeasurableSet Y) (h : s ∈ e.ker L ψ) : L.only Y s ∈ e.ker L ψ := Edge.mem_ker.2 fun δ t Z z l => by
  rw [only_only z y]; exact Edge.mem_ker.1 h δ t _ (z.inter y) fun g k => l g k.1

variable (L a b x A B) in
def pairKer : L.Sub := jointKer L (fun k => ⟨.inr x, cond k a b⟩) fun k => SetLike.coe (cond k A B)

theorem ker_le_pairKer (i : InGraphs ψ A B) (p : 0 < ε) : Edge.ker ⟨.inl a, b⟩ L (SetLike.coe ψ) ≤ pairKer L a b x A (B.lower ε) := by
  refine le_iInf₂ fun δ t => le_iInf₂ fun Z z => le_iInf fun l s h => ?_
  obtain rfl | ⟨g, o⟩ := Z.eq_empty_or_nonempty
  · simp
  have k (g) (o : g ∈ Z) : (Edge.addr ⟨.inl a, b⟩ (δ false * (δ true)⁻¹) g, t true + fun j => t false j + max ε 0) ∈ ψ := by
    have : (shift x.1 (g b) (δ false) * (shift x.1 (g a) (δ true))⁻¹, _) ∈ ψ := i _ _ _ _ (l g o true) (l g o false).2
    simpa [Edge.addr, shift, mul_assoc] using this
  refine (boxIdeal_le_sup (e := ⟨.inr x, a⟩) (e' := ⟨.inr x, b⟩) (δ := δ true) (δ' := δ false) (t := t true) (u := t false) (fun j y => ?_)
    (Cell.pos (k g o)) (by simpa)).trans (sup_le (le_iSup_of_le true le_rfl) (le_iSup_of_le false le_rfl)) (Edge.mem_ker.1 h _ _ Z z k)
  refine (gap_triangle _ ((unitMat (δ false) • x.2) j) _).trans (sup_le_sup_right ?_ _)
  rw [gap_comm, ← gap_smul (unitMat (δ true * (δ false)⁻¹) j)]; simp [Edge.dist, Edge.base, mul_smul]

variable [DecidableEq V]

theorem isBox (h : e.start ≠ .inl e.tip) (δ) : IsBox e.slot (fun j z => e.base δ z j) (e.dist δ) :=
  ⟨e.isAxis h δ, fun n => e.dist_slot e h (fun _ => n) δ⟩

theorem isBox_graph (h : a ≠ b) (δ) : letI e : Edge V := ⟨.inl a, b⟩; IsBox e.slot (fun j z => e.base δ z j) (e.dist δ) := isBox (by simpa) δ

abbrev atPoint (a : V) (y : Hs₂) : Width → Fin 2 → σ → ((V → Hs₂) → Cl) → (V → Hs₂) → Cl :=
  both (fun j => (Slot.pi a).comp (.pi j)) fun j _ => y j

theorem isBox_point (a : V) (y : Hs₂) : IsBox (fun j => (Slot.pi a).comp (.pi j)) (fun j _ => y j) fun j (z : V → Hs₂) => gap (y j) (z a j) :=
  ⟨fun j => Slot.isAxis_gap _ (isFn_point (Coef.eventually_has (y j)).exists.choose_spec) fun _ _ => rfl, by simp +contextual⟩

theorem mem_ker_of_lower (h : e.start ≠ .inl e.tip) (k : ∀ ε > 0, s ∈ e.ker L (SetLike.coe (ψ.lower ε))) :
    s ∈ e.ker L (SetLike.coe ψ) := Edge.mem_ker.2 fun δ t Z z l => by
  have o (ε) : MeasurableSet {g | (e.addr δ g, t) ∈ ψ.lower ε} :=
    ((ψ.lower ε).isOpen.preimage ((e.continuous_addr δ).prodMk continuous_const)).measurableSet
  refine ((isBox h δ).only_mem_iff z).2 (only_eq_zero z o (fun g y => ?_) fun ε p =>
    ((isBox h δ).only_mem_iff (z.inter (o ε))).1 (Edge.mem_ker.1 (k ε p) δ t _ (z.inter (o ε)) fun _ h => h.2))
  exact ((Continuous.tendsto' (f := fun ε : ℝ => (e.addr δ g, fun j => t j + max ε 0)) (by fun_prop) 0 (e.addr δ g, t) (by simp)).eventually_mem
    (ψ.isOpen.mem_nhds (l g y))).mono fun _ h => ⟨Cell.pos (l g y), h⟩

end Diag

open Diag

variable [DecidableEq V]

theorem Edge.full_ker (h : e.start ≠ .inl e.tip) (L : Cuts K (V → Hs₂) (V → LeafGroup)) (ψ) : SteinbergRankThree.Lam.Full (e.ker L ψ) := by
  iterate 5 refine .iInf fun _ => ?_
  rw [(isBox h _).comap_eq ‹_›]; exact .ker _

theorem IsForest.full_jointKer {e : ι → Edge V} (h : IsForest e) (L : Cuts K (V → Hs₂) (V → LeafGroup)) (ψ) : SteinbergRankThree.Lam.Full (jointKer L e ψ) := by
  refine .iInf fun δ => .iInf fun t => .iInf fun Z => .iInf fun z => .iInf fun _ => ?_
  have := Fintype.ofInjective _ h.injective
  obtain ⟨A, -, k⟩ := (h.isAxes (f := fun _ => ()) δ .univ fun _ _ _ => rfl).exists_ker L (uncurry t)
  simp only [Finset.mem_univ, iSup_pos, iSup_prod] at k
  convert SteinbergRankThree.Lam.Full.ker (L.app A * L.only Z)
  exact Submodule.ext fun s => (k _).trans (and_iff_right (only_univ_cut z s))

namespace Diag

variable (L a b) in
abbrev graphJets (δ : D'ˣ) (t : Width) : L.End := L.app (both (Edge.slot ⟨.inl a, b⟩) (fun j z => Edge.base ⟨.inl a, b⟩ δ z j) t 0)

variable (L a b x A ψ) in
def overCell : L.Sub := ⨅ (δ) (t) (Z) (_ : MeasurableSet Z) (_ : ∀ g ∈ Z, (Edge.addr ⟨.inl a, b⟩ δ g, t) ∈ ψ),
  (Edge.ker ⟨.inr x, a⟩ L (SetLike.coe A)).comap (L.only Z * graphJets L a b δ t)

theorem mem_overCell : s ∈ overCell L a b x ψ A ↔ ∀ δ t Z, MeasurableSet Z → (∀ g ∈ Z, (Edge.addr ⟨.inl a, b⟩ δ g, t) ∈ ψ) →
    L.only Z (graphJets L a b δ t s) ∈ Edge.ker ⟨.inr x, a⟩ L (SetLike.coe A) := by
  simp only [overCell, Submodule.mem_iInf]; rfl

theorem full_overCell : SteinbergRankThree.Lam.Full (overCell L a b x ψ A) := by
  iterate 5 refine .iInf fun _ => ?_
  exact (Edge.full_ker (by simp) ..).comap _

variable (h : a ≠ b)
include h

theorem graphJets_mem {γ u} (δ t) (k : s ∈ L.boxIdeal (Edge.dist ⟨.inr x, a⟩ γ) u) : graphJets L a b δ t s ∈ L.boxIdeal (Edge.dist ⟨.inr x, a⟩ γ) u :=
  (isBox_graph h δ).app_mem k (by simp) (fun _ _ => Edge.dist_slot _ _ (by simp) (fun e => (h e).elim) _) t 0

theorem graph_le_overCell : Edge.ker ⟨.inl a, b⟩ L (SetLike.coe ψ) ≤ overCell L a b x ψ A := fun s k => mem_overCell.2 fun δ t Z z l => by
  rw [((isBox_graph h δ).only_mem_iff z).1 (Edge.mem_ker.1 k δ t Z z l)]; exact zero_mem _

theorem cell_le_overCell : Edge.ker ⟨.inr x, a⟩ L (SetLike.coe A) ≤ overCell L a b x ψ A := fun s k => mem_overCell.2 fun δ t _ z _ =>
  only_mem_ker z <| Edge.mem_ker.2 fun γ u Y y l => by
    rw [only_app _ ((isBox_graph h δ).isOper ..)]; exact graphJets_mem h δ t (Edge.mem_ker.1 k γ u Y y l)

theorem pairKer_le_overCell (i : ψ.Margin A (B.lower ε)) (p : 0 < ε) : pairKer L a b x A B ≤ overCell L a b x ψ A := by
  refine fun s k => mem_overCell.2 fun δ t Z z l => Edge.mem_ker.2 fun γ u Y y r => ?_
  rw [only_only y z]
  obtain o | ⟨g, o⟩ := (Y ∩ Z).eq_empty_or_nonempty
  · simp [o]
  rw [only_app _ ((isBox_graph h δ).isOper t 0)]
  refine ((isBox_graph h δ).mem_sup_iff (t := t) (j := 0) (fun _ => graphJets_mem h δ t) (only_univ_cut (y.inter z) s)).1 ?_
  let w : Width := fun j => t j + u j + max ε 0
  have q (g) (o : g ∈ Y ∩ Z) : (Edge.addr ⟨.inr x, b⟩ (δ * γ) g, w) ∈ B := by
    rw [Edge.addr_mul _ a]; exact (i _ _ _ _ (l g o.2) (r g o.1)).2
  simp only [pairKer, jointKer, Submodule.mem_iInf, iSup_bool_eq, Submodule.mem_comap, Bool.cond_true, Bool.cond_false, Bool.forall_bool] at k
  replace k := k (cond · γ (δ * γ)) (cond · u w) _ (y.inter z)
  simp only [Bool.cond_true, Bool.cond_false] at k
  rw [sup_comm]
  exact sup_le le_sup_left (boxIdeal_le_sup (L := L) (t := u) (u := t) (Edge.dist_mul_le (.inr x) a b γ δ) (Cell.pos (q g o))
    fun j => by simp only [w]; linarith [le_max_left ε 0]) (k fun g o => ⟨q g o, r g o.1⟩)

end Diag
end SteinbergForms.Lam
