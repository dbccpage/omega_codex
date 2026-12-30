import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.SkewFibreDensity
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.MatrixRanks

noncomputable section

namespace SteinbergForms.Cover.Flags
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (deg)
open scoped MatrixGroups

variable {n : ℕ} {K : Lin} [Tensor K] {α κ ι : Type} [Fintype α] [Fintype κ] [Finite ι]

def emb (a : α) : K.Map ι (Σ _ : α, ι) := .ofMat (.extend fun u => ⟨a, u⟩)

omit [Tensor K] in
theorem emb_apply [DecidableEq α] (a : α) (x z) : (emb a : K.Map ι _) x z = if z.1 = a then x z.2 else 0 := by
  obtain ⟨b, u⟩ := z
  simp only [emb, Lin.Map.ofMat_apply, Mat.extend_app]
  split
  · subst b; exact (sigma_mk_injective (β := fun _ : α => ι) (i := a)).extend_apply x 0 u
  · exact Function.extend_apply' _ _ _ (by grind)

omit [Tensor K] in
theorem range_sum {μ : κ → Type} [∀ j, Finite (μ j)] (f : ∀ j, K.Map (μ j) ι) :
    (∑ j, (f j).comp (.ofMat (.pull (Sigma.mk j)))).range = Finset.univ.sup fun j => (f j).range := by
  classical
  refine le_antisymm (fun z m => ?_) (Finset.sup_le fun j _ z m => ?_) <;> obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m
  · rw [Lin.Map.sum_apply]
    exact sum_mem fun j m => Finset.le_sup (f := fun j => (f j).range) m (by simp)
  · refine Lin.Map.mem_image.2 ⟨fun z => (Pi.single j x : ∀ j, μ j → K.M) z.1 z.2, by simp, ?_⟩
    rw [Lin.Map.sum_apply, Fintype.sum_eq_single j] <;> simp +contextual [← Pi.zero_def]

omit [Tensor K] in
theorem inf_eq_bot_iff [Nonempty α] {X : K.Sub ι} {I : α → K.Sub ι} (l : ∀ a, I a ≤ X) :
    Finset.univ.inf I = ⊥ ↔ (Finset.univ.sup fun a => (emb a).image (I a)) ⊓ (∑ a, emb a).image X = ⊥ := by
  classical
  have e (x z) : (∑ a : α, emb a : K.Map ι _) x z = x z.2 := by simp [Lin.Map.sum_apply, emb_apply]
  have s : (Finset.univ.sup fun a => (emb a).image (I a)) ≤ .sigma I := Finset.sup_le fun a _ => Lin.Map.image_le_iff.2 fun x m => by
    simp only [Lin.Map.mem_preimage, Lin.Sub.mem_sigma, emb_apply]
    intro b; by_cases b = a <;> simp [*, ← Pi.zero_def]
  refine ⟨fun h => le_bot_iff.1 fun z m => ?_, fun h => le_bot_iff.1 fun x m => ?_⟩
  · obtain ⟨p, q⟩ := Lin.Sub.mem_inf.1 m
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 q
    have := h.le (Lin.Sub.mem_finsetInf.2 fun a _ => show x ∈ I a by simpa only [e] using Lin.Sub.mem_sigma.1 (s p) a)
    rw [Lin.Sub.mem_bot] at this ⊢
    rw [this, map_zero]
  · replace m := fun a => Lin.Sub.mem_finsetInf.1 m a (Finset.mem_univ a)
    obtain ⟨a⟩ := ‹Nonempty α›
    have := h.le (Lin.Sub.mem_inf.2 ⟨by
      rw [Lin.Map.sum_apply]
      exact sum_mem fun a u => Finset.le_sup (f := fun a => (emb a).image (I a)) u (Lin.Map.mem_image.2 ⟨x, m a, rfl⟩), Lin.Map.mem_image.2 ⟨x, l a (m a), rfl⟩⟩)
    rw [Lin.Sub.mem_bot] at this ⊢
    exact funext fun u => (e x ⟨a, u⟩).symm.trans (congrFun this _)

variable [SteinbergRankThree.Datum] [ValuedField K] {D E : Divisor n} {b : SL(n, ℚ_[ℓ])}

theorem primitive_add (p : D.Primitive) (q : E.Primitive) : (D + E).Primitive := by
  classical exact fun l m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (p l) (q l)

theorem primitive_sub (p : D.Primitive) (q : E.Primitive) : (D - E).Primitive := by
  classical exact fun l m => (Finset.mem_union.1 (Finsupp.support_sub m)).elim (p l) (q l)

theorem norm_smul_le (h : b ∈ near n 0) (l : Wall n) : ‖(b • l).form‖ ≤ ‖l.form‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
  rw [Wall.form_smul, Matrix.mulVec, dotProduct]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => (norm_mul_le_of_le (norm_entry h _ i j) (norm_le_pi_norm _ j)).trans (one_mul _).le

theorem primitive_single (h : b ∈ near n 0) (k i s) : Divisor.Primitive (n := n) (.single (b • Wall.coord (n := n) k i) s) := fun l m => by
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset m), (norm_smul_le h _).antisymm (by simpa only [inv_smul_smul] using norm_smul_le (inv_mem_near h) (b • .coord k i))]
  simp [Wall.coord, Pi.norm_single]

def spanOf (Y : Frames n K) (D : Divisor n) (F : κ → Divisor n) (p : κ → Finset α) := Finset.univ.sup fun j => (∑ a ∈ p j, emb a).image (Y.part D (F j))

variable {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {A : Annulus Y}

theorem rk_spanOf (h : A.Stokes) {F : κ → Divisor n} (d : D.Primitive) (f : ∀ j, 0 ≤ F j ∧ (F j).Primitive) (p : κ → Finset α) :
    ∃ x, ∀ i, rk (spanOf (Y i).toFrames D F p) = x * (Y i).unit := by
  classical
  let M : A.Matrix := ⟨α, κ, fun j => D - F j, fun _ => D, .of fun a j => if a ∈ p j then 1 else 0, fun j => primitive_sub d (f j).2, fun _ => d, fun a j => by
    rw [Matrix.of_apply]; split
    exacts [A.sec_mono (by simp [f]) A.one_mem, zero_mem _]⟩
  have e (i) : (A.map M i).range = spanOf (Y i).toFrames D F p := by
    have e (a j) : (Y i).act (D - F j) D (A.res i (if a ∈ p j then 1 else 0)) = if a ∈ p j then (Y i).act (D - F j) D 1 else 0 := by
      have : (Y i).Acts (D - F j) D (A.res i (if a ∈ p j then 1 else 0)) := ⟨(A.res_mem i (by simp [M, f]) (M.mem a j)).mem, A.off_res _ _⟩
      split_ifs at this ⊢
      · exact (Y i).gauss.act_congr this (.one (sub_le_self _ (f j).1)) (A.res_one i)
      · exact ((Y i).gauss.act_congr this .zero ((A.res_add i 0 0).mono (by simp))).trans (by simp)
    refine .trans (congrArg _ ?_) ((range_sum fun j => (∑ a ∈ p j, emb a).comp ((Y i).act (D - F j) D 1)).trans
      (Finset.sup_congr rfl fun j _ => by ext; simp [Frames.part]))
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
    change ∑ a, (emb a).comp (((Y i).act (D - F j) D (A.res i (if a ∈ p j then 1 else 0))).comp (.ofMat (.pull (Sigma.mk (β := fun j => Fin ((Y i).dim (D - F j))) j)))) = _
    ext1 x
    simp only [e, Lin.Map.sum_apply, Lin.Map.comp_apply]
    exact (Finset.sum_congr rfl fun a _ => by split <;> simp).trans (Fintype.sum_ite_mem (p j) _)
  refine ⟨rk (A.map M 0).range / (Y 0).unit, fun i => ?_⟩
  rw [← e, ← div_eq_iff (Y i).unit_pos.ne']
  fin_cases i
  exacts [rfl, (h.rk_eq M).symm]

variable [n.AtLeastTwo]

theorem _root_.SteinbergForms.Filling.Annulus.Stokes.clear (h : A.Stokes) {S : Finset SL(n, ℚ_[ℓ])} {w δ} (z : S.Nonempty) (s : ∀ b ∈ S, b ∈ near n 0) (p : 0 ≤ δ) (i j) :
    (Y i).Clear S w δ ↔ (Y j).Clear S w δ := by
  have := z.to_subtype
  have d : (Divisor.poles n w).Primitive := by
    simpa [Divisor.poles_apply] using primitive_add (primitive_single (one_mem _) 0 (pole n 0) (w 0)) (primitive_single (one_mem _) 1 (pole n 1) (w 1))
  let F (x : S × Σ k, ({pole n k}ᶜ : Finset _)) : Divisor n := .single (x.1.1 • .coord x.2.1 x.2.2) (δ x.2.1)
  have f (x) : 0 ≤ F x ∧ (F x).Primitive := ⟨Finsupp.single_nonneg.2 (p _), primitive_single (s _ x.1.2) _ _ _⟩
  have g (_ : Unit) : (0 : Divisor n) ≤ 0 ∧ (0 : Divisor n).Primitive := by simp [Divisor.Primitive]
  obtain ⟨x, hx⟩ := rk_spanOf h d f fun x => {x.1}
  obtain ⟨y, hy⟩ := rk_spanOf (α := S) h d g fun _ => .univ
  obtain ⟨u, hu⟩ := rk_spanOf (F := Sum.elim F fun _ => 0) h d (Sum.rec f g) (Sum.elim (fun x => {x.1}) fun _ => .univ)
  suffices ∀ i, (Y i).Clear S w δ ↔ x + y - u = 0 by rw [this, this]
  intro i
  have e := rk_sup_add_inf (spanOf (Y i).toFrames (.poles n w) F fun x => {x.1}) (spanOf (Y i).toFrames (.poles n w) (fun _ : Unit => 0) fun _ => .univ)
  rw [hx, hy, show rk (_ ⊔ _) = _ from .trans (by simp [spanOf, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]) (hu i), ← eq_sub_iff_add_eq', ← add_mul, ← sub_mul] at e
  rw [← mul_eq_zero_iff_right (Y i).unit_pos.ne', ← e, rk_eq_zero, Frames.Clear, ← S.inf_attach, ← Finset.univ_eq_attach,
    inf_eq_bot_iff (I := fun b : S => (Y i).atFlag (.poles n w) δ b) (X := (Y i).frame _) fun _ => Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => (Y i).part_le _ (Finsupp.single_nonneg.2 (p _))]
  refine Eq.congr_left (congrArg₂ _ (eq_of_forall_ge_iff fun Z => ?_) ?_)
  · simp [spanOf, Frames.atFlag, Lin.Map.image_le_iff, F, Sigma.forall, -Fin.forall_fin_two]
  · simp only [spanOf, Finset.sup_const Finset.univ_nonempty, Frames.part]
    exact congrArg _ (congrArg (fun E => ((Y i).act E (.poles n w) 1).range) (sub_zero _).symm)

theorem _root_.SteinbergForms.Filling.Annulus.Stokes.denseFlags (h : A.Stokes) {G : Type} [Group G] {j δ} (T : (Y j).Toric G) (l : T.size 0 < δ * T.size 1) (i) :
    (Y i).DenseFlags δ := by
  obtain ⟨S, z, s, c⟩ := exists_clear T l
  have := pos_of_mul_pos_left ((T.size_pos 0).trans l) (T.size_pos 1).le
  exact ⟨S, s, fun B => (h.clear z (fun b m => (s b m).1) (fun _ => mul_nonneg B.cast_nonneg this.le) i j).2 (c B B.cast_nonneg)⟩

end SteinbergForms.Cover.Flags
