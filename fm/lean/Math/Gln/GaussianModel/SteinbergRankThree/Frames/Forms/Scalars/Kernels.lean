import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.Operators
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.GenericPoint

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter MeasureTheory Cuts Label.Source

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Y : Set G} {W : Set ℝ} {α β : Profile 𝔾} (c : Cutoff σ Y)

theorem Terms.Leads.anti {P H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] {Q : Terms σ P H} {Y Z x} (h : Q.Leads Y x) (l : Z ⊆ Y) :
    Q.Leads Z x := let ⟨a, k, b, e, δ, p, h⟩ := h; ⟨a, l.trans k, b, e, δ, p, fun b n m => h b n (m.mono (Set.inter_subset_inter_right _ l))⟩

namespace Cutoff

def thick (β : Profile 𝔾) (t : ℝ) : Set G := c.Z ∩ {g | t ≤ β (onLeaf 1 g)}

theorem measurable_thick (β t) : MeasurableSet (c.thick β t) :=
  c.measurable.inter (measurableSet_le measurable_const (β.continuous.comp (continuous_onLeaf 1)).measurable)

theorem K_eq (F : Framing K) (l : Y ⊆ F.label.window) (h : tsupport β ⊆ c.V) :
    F.frame.K (point c.pt) β = ⨅ t, F.source.sub (LinearMap.ker (F.label.jetsOn (c.thick β t) c.pt t)) := by
  refine le_antisymm (le_iInf fun t => F.source.sub_mono fun s m => mem_cellKer.1 m 1 _ (one_smul ..) t _ (c.measurable_thick β t) fun _ => And.right) ?_
  refine le_trans (le_inf (iInf_le_of_le (0 : ℝ) (F.source.sub_le _)) le_rfl) ?_
  rw [← F.source.sub_iInf fun _ => .ker _, ← sub_sections_inf]
  refine F.source.sub_mono fun s m => mem_cellKer.2 fun u z e t Z n k => ?_
  obtain p | p := le_or_gt t 0
  · simp [jetsOn_of_nonpos p]
  refine mem_cellKer.1 ((F.label.mem_cellKer_indicator m.1 (one_smul ..) (c.measurable_thick β t) fun _ m => l (c.subset m.1)).2
    ((Submodule.mem_iInf _).1 m.2 t)) u z e t Z n fun g m => (Set.indicator_of_mem ?_ fun _ => t).ge
  obtain ⟨g', a, e⟩ := c.covered (h (subset_tsupport _ (p.trans_le (k g m)).ne'))
  exact ⟨g', ⟨a, (k g m).trans_eq (congrArg β e.symm)⟩, e⟩

open Pointwise in
theorem onBoxes_moved {Q : Terms σ Hs G} {t w} (p : 0 < t) (h : Q.HasWidth w) : (c.moved p h).OnBoxes := fun ⟨γ, _, a⟩ => by
  lamination_instances Hs Γ G
  refine ⟨fun b => γ b • ![c.Z ∩ Q.Z a, c.Z] b, Fin.forall_fin_two.2 ⟨(c.measurable.inter (Q.measurable a)).const_smul _, c.measurable.const_smul _⟩, ?_⟩
  change γ • (Set.univ.pi (fun _ => c.Z) ∩ Function.eval 0 ⁻¹' Q.Z a) = _
  ext; simp [Set.mem_smul_set_iff_inv_smul_mem, and_right_comm]

end Cutoff

namespace Ladder

variable (T : Ladder K Y W) {Q : Terms σ Hs G} {Λ : Terms σ (Fin 2 → Hs) (Fin 2 → G)} {v w v' w' : W}

theorem map_K (h : Q.HasWidth (w - v)) (x β) : (Bop.val (T.map Q v w)).image ((T.frame 0 v).K x β) ≤ (T.frame 0 w).K x β := by
  refine (T.gives_map h).image_le (A := (T.label 0).cellKer x β) (B := (T.label 0).cellKer x β) fun s _ => Absorbs.op ?_ Q
  iterate 7 refine .iInf fun _ => ?_
  exact (isReduction_taylorPoly ..).absorbs ‹_›

theorem form_K (h : Λ.Takes v v' w w') (x β α) :
    (Bop.val (T.form Λ v v' w w')).image ((T.frame 0 v).K x β ⊓ (T.frame 1 v').K x α) ≤ (T.frame 0 w).K x β ⊓ (T.frame 1 w').K x α := by
  have k (a) (β : Profile 𝔾) : (Bop.val (T.form Λ v v' w w')).image ((T.pair v v').space ⊓ (T.frame a (![v, v'] a)).K x β) ≤ (T.frame a (![w, w'] a)).K x β := by
    refine (Lin.Map.image_mono _ ((T.framings v v').sub_boxKer_single β a x).ge).trans
      (((T.gives_form h).image_le fun s _ => Absorbs.op ?_ Λ).trans (((T.framings w w').sub_boxKer_single β a x).trans_le inf_le_right))
    refine .iInf fun Z => .iInf fun y => .iInf fun t => .iInf fun o => ?_
    obtain ⟨𝕜, k⟩ := (Coef.eventually_has (y a)).exists
    exact ((isGraph_const k a).isReduction (t a)).absorbs (measurable_pi_apply a (o a (by simp)).measurable)
  have l := (inf_le_inf ((T.frame 0 v).K_le x β) ((T.frame 1 v').K_le x α)).trans T.pair_space.ge
  exact le_inf ((Lin.Map.image_mono _ (le_inf l inf_le_left)).trans (k 0 β)) ((Lin.Map.image_mono _ (le_inf l inf_le_right)).trans (k 1 α))

theorem map_cancel (h : Q.HasWidth (w - v)) (l : Q.Leads c.Z c.pt) (b : tsupport β ⊆ c.V) :
    (T.frame 0 v).space ⊓ (Bop.val (T.map Q v w)).preimage ((T.frame 0 w).K (point c.pt) β) ≤ (T.frame 0 v).K (point c.pt) β := by
  rw [c.K_eq (T.framing 0 v) (T.window 0) b, c.K_eq (T.framing 0 w) (T.window 0) b]
  refine le_iInf fun t => ?_
  grw [iInf_le _ t]
  exact ((T.gives_map h).preimage _).trans_le ((T.source 0 v).sub_mono fun s =>
    (l.anti Set.inter_subset_left).cancel (L := (T.label 0).toCuts) (c.measurable_thick β t) (isFat_taylorPoly c.pt_mem t))

theorem box_eq (b : tsupport β ⊆ c.V) (a : tsupport α ⊆ c.V) (v w) : (T.frame 0 v).box (T.frame 1 w) (point c.pt) β α = ⨅ t : Fin 2 → ℝ,
    (T.pair v w).sub (LinearMap.ker (T.square.pointJets 0 (c.thick β (t 0)) c.pt (t 0) * T.square.pointJets 1 (c.thick α (t 1)) c.pt (t 1))) := by
  have e := iInf_biSup_of_on (I := fun _ => ℝ) (T.framings v w).disjoint
    (fun a t => (T.source a (![v, w] a)).on_sub_ker_app (c.measurable_thick (![β, α] a) t) (isOper_taylorPoly (.expo t) c.pt)) {0, 1}
  simp only [Finset.iSup_insert, Finset.iSup_singleton] at e
  rw [Frame.box_eq_inf_sup, ← pair_space, c.K_eq (T.framing 0 v) (T.window 0) b, c.K_eq (T.framing 1 w) (T.window 1) a]
  refine (congrArg (_ ⊓ ·) e.symm).trans (inf_iInf.trans (iInf_congr fun t => .symm ?_))
  exact sub_ker_pair (fun a => T.source a (![v, w] a)) (T.framings v w).disjoint zero_ne_one (c.measurable_thick ..) (c.measurable_thick ..)
    (isOper_taylorPoly (.expo _) _) (isOper_taylorPoly (.expo _) _)

theorem form_cancel (h : Λ.Takes v v' w w') (l : Λ.Leads (.pi .univ fun _ => c.Z) fun _ => c.pt) (b : tsupport β ⊆ c.V) (a : tsupport α ⊆ c.V) :
    (T.frame 0 v).space ⊓ (T.frame 1 v').space ⊓ (Bop.val (T.form Λ v v' w w')).preimage ((T.frame 0 w).box (T.frame 1 w') (point c.pt) β α) ≤
      (T.frame 0 v).box (T.frame 1 v') (point c.pt) β α := by
  rw [T.box_eq c b a, T.box_eq c b a, ← pair_space]
  refine le_iInf fun t => ?_
  grw [iInf_le _ t, (T.gives_form h).preimage]
  refine sub_mono _ fun s => ?_
  have k := (l.anti (Z := Function.eval 0 ⁻¹' c.thick β (t 0) ∩ Function.eval 1 ⁻¹' c.thick α (t 1)) fun _ m => by simpa using ⟨m.1.1, m.2.1⟩).cancel
    (s := s) ((measurable_pi_apply 0 (c.measurable_thick ..)).inter (measurable_pi_apply 1 (c.measurable_thick ..))) (isFat_box c.pt_mem (t 0) (t 1))
  rw [Jets.app_comp (isOper_point ..) (isOper_point ..)] at k
  simp only [Submodule.mem_comap, LinearMap.mem_ker, Module.End.mul_apply, pointJets_pointJets (c.measurable_thick ..) (c.measurable_thick ..)]
  exact k

end Ladder

end SteinbergRankThree.Lam
