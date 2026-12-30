import Gln.GaussianModel.SteinbergForms.Cycles.RelationLimits.ApproximateRelation
import Gln.GaussianModel.SteinbergForms.Cycles.HilbertPolynomials
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.UltraproductRanks
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.RanksOnThinStars

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset MeasureTheory
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ E : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Fintype E] {S : Variety Ω G P}
  {F : S.Ground} {U : Set Site} {Y : Term Ω G P ι Unit} {M : Tuple Ω G P ι} {N N' : Tuple Ω G P κ} {v : ℝ}
set_option linter.unusedSectionVars false

theorem inf_sup_factor {Q : Ω.Sub Unit} {X : E → Ω.Sub Unit} (h : ∀ e, X e ≤ Q ∨ Indep (X e) Q) : univ.sup X ⊓ Q ≤ univ.sup (X · ⊓ Q) := by
  classical
  have k (e) : Indep (if X e ≤ Q then ⊥ else X e) Q := by split; exacts [.bot_left, (h e).resolve_left ‹_›]
  refine (inf_le_inf_right Q (show _ ≤ univ.sup (X · ⊓ Q) ⊔ univ.sup fun e => if X e ≤ Q then ⊥ else X e from ?_)).trans ?_
  · rw [← sup_sup]; exact sup_mono_fun fun e _ => by by_cases l : X e ≤ Q <;> simp [l]
  · rw [sup_inf_assoc_of_le _ (Finset.sup_le fun _ _ => inf_le_right), finsetSup_inf k]
    exact sup_le le_rfl (sup_mono_fun fun e _ => by split <;> simp)

theorem inf_sup_diagonals (T : Tuple Ω G P ι) {C R N : Ω.Sub Unit} (a b : E → ι) (ψ : E → Cell G) (c : On T.sitesᶜ C) (l : R ≤ C)
    (r : ∀ i, R ≤ (T.frame i).space ∨ On (T.frame i).sitesᶜ R) (h : R ⊓ T.space ≤ N) (k : ∀ e, (T.frame (a e)).D (T.frame (b e)) (ψ e) ⊓ C ⊓ T.space ≤ N) :
    (R ⊔ univ.sup fun e => (T.frame (a e)).D (T.frame (b e)) (ψ e)) ⊓ C ⊓ T.space ≤ N := by
  let X := Option.elim' R fun e => (T.frame (a e)).D (T.frame (b e)) (ψ e)
  have key (s : Finset ι) : univ.sup X ⊓ C ⊓ s.inf (T.frame · |>.space) ≤ univ.sup (X · ⊓ C ⊓ s.inf (T.frame · |>.space)) := by
    induction s using Finset.cons_induction with
    | empty => simpa only [inf_empty, inf_top_eq] using inf_sup_factor (X := X) (Option.forall.2
        ⟨.inl l, fun e => .inr (On.indep_compl (On.mono (Frame.on_D ..) (Set.union_subset (T.subset_sites _) (T.subset_sites _))) c)⟩)
    | cons i s n j =>
      simp only [inf_cons, inf_comm (T.frame i).space, ← inf_assoc]
      refine (inf_le_inf_right _ j).trans (inf_sup_factor fun e => Or.imp (inf_le_of_left_le ∘ inf_le_of_left_le) (fun o : On (T.frame i).sitesᶜ (X e) =>
        (On.indep_compl (T.frame i).on_space (Class.inf _ (Class.inf _ o (On.mono c (Set.compl_subset_compl.2 (T.subset_sites i))))
          (Class.finsetInf _ fun k m => On.mono (T.frame k).on_space (T.disjoint (ne_of_mem_of_not_mem m n)).subset_compl_right))).symm) ?_)
      obtain _ | e := e; exact r i
      by_cases! x : a e = i ∨ b e = i
      · obtain rfl | rfl := x <;> simp [X]
      · exact .inr (On.mono (Frame.on_D ..) ((T.disjoint x.1).union_left (T.disjoint x.2)).subset_compl_right)
  refine le_trans ?_ ((key univ).trans (Finset.sup_le fun | none, _ => (inf_le_inf_right _ inf_le_left).trans h | some e, _ => k e))
  exact inf_le_inf_right _ (inf_le_inf_right _ (sup_le (le_sup (f := X) (mem_univ none)) (Finset.sup_le fun e _ => le_sup (f := X) (mem_univ (some e)))))

def Stop.bare (T : Stop Ω G P ι) (N : Tuple Ω G P κ) (π : ι → κ) (g : ι → G) : Ω.Sub Unit := univ.sup fun i => (N.frame (π i)).D (T.frame i) ((T.cell i).about (g i))

theorem Stop.relations_le_bareRelations (T : Stop Ω G P ι) (N : Tuple Ω G P κ) (π g) : T.edgeDiagonal N π g ≤ T.bare N π g := sup_mono_fun fun _ _ => by simp [Frame.D_translate_left]

theorem Stop.mem_relations_of_mem_diagonal {T : Stop Ω G P ι} {π g i x} (a : x ∈ T.space) (b : x ∈ N.space) (c : x ∈ (N.frame (π i)).D (T.frame i) ((T.cell i).about (g i))) :
    x ∈ T.edgeDiagonal N π g := le_sup (α := Ω.Sub Unit) (mem_univ i) ⟨⟨a, b⟩, by rwa [Frame.D_translate_left, inv_inv]⟩

namespace Term

theorem null_le_bare (π g) : Y.null N π g ≤ Y.rel ⊔ Y.bare N π g := sup_le_sup inf_le_left (inf_le_of_right_le (by simpa using Y.relations_le_bareRelations N π g))

theorem Valid.number_eq (y : Y.Valid F U) (d : Disjoint U N.sites) (π g) : Y.number N π g = exc (Y.top ⊓ N.space) (Y.rel ⊔ Y.bare N π g) / N.unit := by
  have r := y.rel_le; rw [top, pow_unit] at r
  have := inf_sup_diagonals (Y.sum N (d.mono_left y.sites)) (N := Y.null N π g) (.inr <| π ·) .inl (fun i => (Y.cell i).about (g i))
    (by rw [Tuple.sum_sites]; sites [y.on_source]) (r.trans inf_le_left) (Sum.forall.2 ⟨fun i => .inl (r.trans (inf_le_of_right_le (Y.space_le i))),
      fun k => .inr (On.mono y.on_rel (d.mono_right (N.subset_sites k)).subset_compl_right)⟩)
  simp only [Tuple.sum_space] at this
  specialize this (le_sup_of_le_left (by simp [inf_le_of_right_le])) fun i => le_sup_of_le_right <| by
    rw [top, pow_unit, pow_unit]; exact fun x m => ⟨⟨m.1.2, m.2.1⟩, Stop.mem_relations_of_mem_diagonal m.2.1 m.2.2 m.1.1⟩
  rw [number, top, pow_unit, pow_unit, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 3
  exact le_antisymm (inf_le_inf_left _ (null_le_bare ..)) fun x m => ⟨m.1, this ⟨⟨m.2, m.1.1.1⟩, m.1.1.2, m.1.2⟩⟩

theorem Valid.number_hang (y : Y.Valid F U) {T : Stop Ω G P ι} (t : Disjoint U T.sites) (d : Disjoint (U ∪ T.sites) N.sites) (π g) :
    (Y.hang T).number N π g = exc (Y.top ⊓ (N.space ⊓ T.space)) (Y.rel ⊔ Y.bare T.toTuple id 1 ⊔ T.bare N π g) / N.unit := by
  have r := y.rel_le; rw [top, pow_unit] at r
  have := inf_sup_diagonals ((Y.sum T.toTuple (t.mono_left y.sites)).sum N (by rw [Tuple.sum_sites]; sites [y.sites])) (N := (Y.hang T).null N π g)
    (Sum.elim (.inl <| .inr ·) (.inr <| π ·)) .inl (Sum.elim (fun i => (Y.cell i).about 1) fun i => (T.cell i).about (g i))
    (by simp only [Tuple.sum_sites]; sites [y.on_source]) (r.trans inf_le_left) (by
      rintro ((i | i) | k); exact .inl (r.trans (inf_le_of_right_le (Y.space_le i)))
      exacts [.inr (On.mono y.on_rel (t.mono_right (T.subset_sites i)).subset_compl_right),
        .inr (On.mono (On.inl y.on_rel) (d.mono_right (N.subset_sites k)).subset_compl_right)])
  simp only [Tuple.sum_space] at this
  specialize this (by simp only [null, hang_rel, pow_unit]; exact le_sup_of_le_left fun x m => ⟨le_sup_left (a := Y.rel ⊓ _) ⟨m.1, m.2.1.2⟩, m.2.2⟩) <| by
    simp only [null, hang_rel, top, hang_source, hang_toStop, pow_unit]; rintro (i | i)
    · exact le_sup_of_le_left fun x m => ⟨le_sup_right (a := Y.rel ⊓ _) ⟨⟨m.1.2, m.2.1.1⟩, Stop.mem_relations_of_mem_diagonal (i := i) m.2.1.1 m.2.1.2 m.1.1⟩, m.2.2⟩
    · exact le_sup_of_le_right fun x m => ⟨⟨⟨m.1.2, m.2.1.1⟩, m.2.1.2⟩, Stop.mem_relations_of_mem_diagonal m.2.1.2 m.2.2 m.1.1⟩
  rw [← univ_disjSum_univ, sup_disjSum, ← sup_assoc] at this
  rw [number, hang_top, top]; simp only [pow_unit]; rw [inf_comm N.space, ← inf_assoc, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 3
  exact le_antisymm (inf_le_inf_left _ ((null_le_bare ..).trans (sup_le_sup_right (null_le_bare ..) _)))
    fun x m => ⟨m.1, this ⟨⟨m.2, m.1.1.1.1⟩, ⟨m.1.1.1.2, m.1.1.2⟩, m.1.2⟩⟩

theorem number_le_quotRank_relations_div (Y : Term Ω G P ι Unit) (π g) : Y.number N π g ≤ exc (Y.space ⊓ N.space) (Y.edgeDiagonal N π g) / N.unit := by
  refine div_le_div_of_nonneg_right ((excess_mono₃ le_rfl le_sup_right).trans ((excess_inf_le₂ ..).trans ?_)) N.unit_pos.le
  rw [excess_eq_zero₂.2 inf_le_left, zero_add, top]; simp only [pow_unit]; gcongr; exact inf_le_right

variable [IsRich Ω] [S.Smooth]

open Minors.Modules in
theorem Valid.tendsto_hang (y : Y.Valid F U) (u : U.Countable) (f : ∀ i, S.Fits (M.frame i) (Y.cell i)) (t : Disjoint U M.sites) {w}
    (n : N.IsFresh F (U ∪ M.sites) w) (σ : κ ⊕ κ ≃ ι) (n' : N'.IsFresh F U fun k => w k + ((M.frame (σ (.inl k))).width + (M.frame (σ (.inr k))).width)) (g)
    {Λ : Type} {l : Filter Λ} {β : Λ → ι → Cell G} (thin : ∀ i, Tendsto (β · i) l G.thin) :
    Tendsto (fun x => (Y.hang ⟨M, β x⟩).number N (roots σ) g / (M.unit * ∏ i, (β x i).area)) l (𝓝 (Y.number N' (roots σ) g)) := by
  let j (b : Bool) (k : κ) := σ (cond b (.inl k) (.inr k))
  have inj {b c k l} : j b k = j c l ↔ b = c ∧ k = l := by cases b <;> cases c <;> simp [j]
  have root (b k) : roots σ (j b k) = k := by cases b <;> simp [j, roots]
  have all {p : ι → Prop} : (∀ i, p i) ↔ ∀ b k, p (j b k) := by rw [← σ.forall_congr_right]; simp [j, and_comm]
  have sup (X : ι → Ω.Sub Unit) : univ.sup X = univ.sup fun b => univ.sup fun k => X (j b k) :=
    eq_of_forall_ge_iff fun _ => by simp only [Finset.sup_le_iff, mem_univ, true_imp_iff, all]
  let L (b) : Tuple Ω G P κ := ⟨fun k => (M.frame (j b k)).translate (g (j b k)), fun _ _ n => M.disjoint (by simpa [inj])⟩
  have sub (b) : (L b).sites ⊆ M.sites := Set.iUnion_subset fun _ => M.subset_sites _
  have d (b) := n.off.mono_left ((sub b).trans Set.subset_union_right)
  let B : StarFamily κ Bool S := ⟨Option.elim' N L, Option.forall.2 ⟨fun k => F.subset (n.mem k), fun _ _ => S.translate_mem (f _).mem _⟩, by
    rintro (_ | b) (_ | c) e; exacts [(e rfl).elim, (d c).symm, d b,
      Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => M.disjoint fun h => e (congrArg _ (inj.1 h).1)]⟩
  let p : Probe κ Bool U S := ⟨fun b => ⟨fun k => Y.frame (j b k), fun _ _ n => Y.disjoint (by simpa [inj])⟩, fun b k => (Y.cell (j b k)).about (g (j b k)),
    fun b k => ⟨(g (j b k))⁻¹, by simpa [Cell.about_about] using y.fits _⟩, fun _ => Set.iUnion_subset fun _ => (Y.subset_sites _).trans y.sites⟩
  have := B.tendsto_excess₂ univ (l := l) (α := fun x b k => (g (j b k))⁻¹ • (β x (j b k)).about (g (j b k))) (p := p) (v := some) (U := N')
    (fun b k => by
      convert (Cell.tendsto_comap_thin (e := (Homeomorph.mulLeft (g (j b k))).trans (.mulRight (g (j b k))⁻¹)) (by simp) 1 Width.pos_one).comp (thin (j b k))
      ext; simp) u (Option.forall.2 ⟨n.off.mono_left Set.subset_union_left, fun b => t.mono_right (sub b)⟩)
    ⟨n'.off, fun k => F.subset (n'.mem k), fun k => by
      rw [n'.width, StarFamily.width, sum_coe_sort univ fun b => ((B.T (some b)).frame k).width, ← n.width]; simp [B, L, j, StarFamily.root]⟩
    (fun b => ⟨fun k => by simpa [p, B, L] using (f (j b k)).wide, by simp⟩) y.on_top y.on_rel
  convert this using 2 with x
  · rw [y.number_hang t n.off, div_div]; congr 1
    · have top : B.top univ = N.space ⊓ M.space := eq_of_forall_le_iff fun _ => by
        simp only [StarFamily.top, _root_.le_inf_iff, Finset.le_inf_iff, mem_univ, true_imp_iff, Tuple.le_space, all]; rfl
      simp only [top, Stop.bare, sup, root, Probe.rel, StarFamily.starDiagonals, Minors.Modules.hang, B, L, p, Option.elim'_some, Option.elim'_none, Frame.D_translate_left,
        Frame.D_translate_right, Cell.about_about, mul_inv_cancel, smul_inv_smul, id, Pi.one_apply]
    · simp only [StarFamily.unit, StarFamily.unitAt, Stars.jets, prod_mul_distrib (f := fun k => (B.root k).unit)]; congr 1
      rw [Tuple.unit, ← prod_mul_distrib, ← σ.prod_comp, Fintype.prod_sum_type, ← prod_mul_distrib]; refine prod_congr rfl fun k _ => ?_
      simp only [Cell.area_translate, Cell.area_about]
      rw [prod_coe_sort univ fun b => ((B.T (some b)).frame k).unit * (β x (j b k)).area, Fintype.prod_bool]; rfl
  · simp only [y.number_eq n'.off, Stop.bare, sup, root]; rfl

end Term
end SteinbergForms.Cycle
