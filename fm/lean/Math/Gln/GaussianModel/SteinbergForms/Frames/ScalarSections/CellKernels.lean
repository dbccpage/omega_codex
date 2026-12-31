import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.ScalarOperators

noncomputable section

namespace SteinbergForms.Lam.Carry
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open GaussianFoundations.Galois SteinbergRankThree.Lam.Label.Source

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Y : Set LeafGroup} {W : Set Width} {α β : Cell 𝔾} {y : Hs₂}

theorem leads_anti {P H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] {Q : Terms σ P H} {Y Z x} (h : Q.Leads Y x) (l : Z ⊆ Y) : Q.Leads Z x :=
  let ⟨a, s, b, e, δ, p, k⟩ := h; ⟨a, l.trans s, b, e, δ, p, fun b d z => k b d (z.mono (Set.inter_subset_inter_right _ l))⟩

theorem leaves_subset (h : β.supp ⊆ onLeaf 1 '' Y) (y t) : Diag.leaves (1, y) β (1, t) ⊆ Y := fun g k =>
  (isOpenEmbedding_onLeaf 1).injective.mem_set_image.1 (h (Cell.mem_supp (a := t) (by simpa [Diag.leaves, shift, onLeaf] using k)))

theorem K_eq (A : Framing K) (l : Y ⊆ A.label.window) (h : β.supp ⊆ onLeaf 1 '' Y) (y) :
    A.frame.K (point y) β = ⨅ t, A.source.sub ((pointIdeal A.label.toCuts y t).comap (A.label.only (Diag.leaves (1, y) β (1, t)))) := by
  have z (t) := Diag.measurable_leaves (1, y) β (1, t)
  have mem {g t} : g ∈ Diag.leaves (1, y) β (1, t) ↔ (onLeaf 1 g, t) ∈ β := by simp [Diag.leaves, shift, onLeaf]
  refine .trans ?_ ((A.source.sub_iInf fun t => comap_pointIdeal (L := A.label.toCuts) (z t) y t ▸ .ker _).trans (inf_eq_right.2 (iInf_le_of_le 0 (sub_le ..))))
  rw [Framing.frame_K, ← sub_sections_inf, ← sub_sections_inf _ (⨅ _, _)]
  refine congrArg _ (Submodule.ext fun s => and_congr_right fun sec => ⟨fun k => (Submodule.mem_iInf _).2 fun t =>
    mem_cellKer.1 k 1 y (one_smul ..) t _ (z t) fun _ => mem.1, fun k => mem_cellKer.2 fun u x e t Z o i => ?_⟩)
  refine mem_cellKer.1 ((mem_cellKer_prod sec (one_smul Gd (point y)) (z t) ((leaves_subset h y t).trans l)).2 ((Submodule.mem_iInf _).1 k t)) u x e t Z o fun g b => ?_
  obtain ⟨a, -, e⟩ := h (Cell.mem_supp (i g b))
  exact ⟨⟨a, mem.2 (e ▸ i g b), e⟩, le_refl t⟩

namespace Ladder
variable (T : Ladder K Y W) {Q Q' : Terms σ Hs₂ LeafGroup} {Λ : Terms σ (Fin 2 → Hs₂) (Fin 2 → LeafGroup)} {u x v w v' w' : W}

theorem map_comm (a : HasWidth Q (v - u)) (b : HasWidth Q' (w - v)) (c : HasWidth Q' (x - u)) (d : HasWidth Q (w - x)) :
    T.map Q' v w * T.map Q u v = T.map Q x w * T.map Q' u x := by
  have h := ((T.gives_map a).comp (T.gives_map b)).2
  rw [Terms.commute, ((T.gives_map c).comp (T.gives_map d)).2, mul_assoc, mul_assoc, ← (T.gives_map a).2, ← (T.gives_map c).2] at h
  exact h.symm

theorem form_map (a : HasWidth Q (v - u)) (b : Takes Λ v v' w w') (c : Takes Λ u v' x w') (d : HasWidth Q (w - x)) :
    T.form Λ v v' w w' * T.map Q u v = T.map Q x w * T.form Λ u v' x w' := by
  have h := ((T.gives_eval a _).comp (T.gives_form b)).2
  have e : (T.pair v v').proj * T.map Q u v = T.map Q u v * (T.pair u v').proj := by
    rw [pair_proj, pair_proj, mul_assoc, ← (T.on_map Q u v).commute (T.on_proj _ _) T.disjoint_sites, ← mul_assoc, ← mul_assoc, ← (T.gives_map a).2, map,
      proj_mul_code _ (T.gives_map a).1]
  rw [Terms.commute, ((T.gives_form c).comp (T.gives_eval d _)).2, mul_assoc, mul_assoc, ← (T.gives_form c).2, ← e, ← mul_assoc, ← (T.gives_form b).2] at h
  exact h.symm

theorem map_K (h : HasWidth Q (w - v)) (x β) : (Bop.val (T.map Q v w)).image ((T.frame 0 v).K x β) ≤ (T.frame 0 w).K x β := by
  refine (T.gives_map h).image_le (A := cellKer _ x (SetLike.coe β)) (B := cellKer _ x (SetLike.coe β)) fun s _ => Absorbs.op ?_ Q
  iterate 7 refine .iInf fun _ => ?_
  exact (Diag.isBox_leaf _).absorbs ‹_› _

theorem form_K (h : Takes Λ v v' w w') (x β α) :
    (Bop.val (T.form Λ v v' w w')).image ((T.frame 0 v).K x β ⊓ (T.frame 1 v').K x α) ≤ (T.frame 0 w).K x β ⊓ (T.frame 1 w').K x α := by
  have k (a) (β : Cell 𝔾) : (Bop.val (T.form Λ v v' w w')).image ((T.pair v v').space ⊓ (T.frame a (![v, v'] a)).K x β) ≤ (T.frame a (![w, w'] a)).K x β := by
    obtain ⟨g, z, rfl⟩ := exists_place x
    exact (Lin.Map.image_mono _ ((T.framings v v').sub_ker_cell (g, z) a β).ge).trans
      (((T.gives_form h).image_le fun s _ => (absorbs_ker (by simp) ..).op Λ).trans (((T.framings w w').sub_ker_cell (g, z) a β).trans_le inf_le_right))
  have l := (inf_le_inf ((T.frame 0 v).K_le x β) ((T.frame 1 v').K_le x α)).trans T.pair_space.ge
  exact le_inf ((Lin.Map.image_mono _ (le_inf l inf_le_left)).trans (k 0 β)) ((Lin.Map.image_mono _ (le_inf l inf_le_right)).trans (k 1 α))

variable (vertex : y ∈ region Hs₂ 0)
include vertex

theorem map_cancel (h : HasWidth Q (w - v)) (l : Q.Leads Y y) (b : β.supp ⊆ onLeaf 1 '' Y) :
    (T.frame 0 v).space ⊓ (Bop.val (T.map Q v w)).preimage ((T.frame 0 w).K (point y) β) ≤ (T.frame 0 v).K (point y) β := by
  rw [K_eq (T.framing 0 v) (T.window 0) b, K_eq (T.framing 0 w) (T.window 0) b]
  refine le_iInf fun t => ?_
  grw [iInf_le _ t]
  exact ((T.gives_map h).preimage _).trans_le ((T.source 0 v).sub_mono fun s => cancel (L := (T.label 0).toCuts) (S := Slot.pi) (x := y) (by simp +contextual)
    (fun _ c k => c k.1 k.2) vertex (fun k _ => (height_pi_le.1 le_rfl).2 k) (leads_anti l (leaves_subset b y t)) (Diag.measurable_leaves ..))

theorem form_cancel (h : Takes Λ v v' w w') (l : Λ.Leads (.pi .univ fun _ => Y) fun _ => y) {ψ : Fin 2 → Cell 𝔾} (b : ∀ a, (ψ a).supp ⊆ onLeaf 1 '' Y) :
    (T.frame 0 v).space ⊓ (T.frame 1 v').space ⊓ (Bop.val (T.form Λ v v' w w')).preimage ((T.frame 0 w).K (point y) (ψ 0) ⊔ (T.frame 1 w').K (point y) (ψ 1)) ≤
      (T.frame 0 v).K (point y) (ψ 0) ⊔ (T.frame 1 v').K (point y) (ψ 1) := by
  let Z (a t) := Diag.leaves (1, y) (ψ a) (1, t)
  have z (a t) : MeasurableSet (Z a t) := Diag.measurable_leaves ..
  let X (A : DisjointFramings K (Fin 2)) (a t) := (A a).source.sub (LinearMap.ker ((A a).label.only (Z a t) * (A a).label.app (Diag.boxPoly (1, y) (1, t))))
  have k (v w : W) : (T.frame 0 v).K (point y) (ψ 0) ⊔ (T.frame 1 w).K (point y) (ψ 1) = ⨅ t : Fin 2 → Width, ⨆ a ∈ Finset.univ, X (T.framings v w) a (t a) := by
    have k (a) : (T.framings v w a).frame.K (point y) (ψ a) = ⨅ t, X (T.framings v w) a t := (K_eq _ (T.window a) (b a) y).trans
      (iInf_congr fun t => congrArg _ (.trans (by simp [Z]) ((Diag.isBox_leaf _).comap_eq (z a t) t)))
    rw [Diag.iInf_biSup_of_on (X := X (T.framings v w)) (T.framings v w).disjoint fun a t => on_sub_ker_app _ (z a t) ((Diag.isBox_leaf _).isOper ..), ← Finset.sup_eq_iSup,
      Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton]
    exact congr($(k 0) ⊔ $(k 1))
  have e (A : DisjointFramings K (Fin 2)) (t : Fin 2 → Width) :
      A.source.sub (LinearMap.ker (Diag.boxJets A (fun _ => (1, y)) ψ (List.finRange 2) (1, t ·))) = A.source.space ⊓ ⨆ a ∈ Finset.univ, X A a (t a) :=
    (sub_ker_prod (fun a => (A a).source) A.disjoint (List.nodup_reverse.2 (List.nodup_finRange 2)) (fun a _ => z a (t a))
      fun a _ => (Diag.isBox_leaf (unitMat 1 • y)).isOper (t a) 0).trans (congrArg _ (by simp only [List.mem_reverse, List.mem_finRange, Finset.mem_univ]; rfl))
  rw [k, k, ← T.pair_space]
  refine le_iInf fun t => le_trans ?_ ((e (T.framings v v') t).trans_le inf_le_right)
  refine le_trans (b := (T.pair v v').space ⊓ (Bop.val (T.form Λ v v' w w')).preimage ((T.pair w w').sub _))
    (fun f x => ⟨x.1, Lin.Map.mem_preimage.2 ((e (T.framings w w') t).ge ⟨sub_le _ _ ((T.gives_form h).image_space_le (B := ⊤) trivial (Lin.Map.mem_image.2 ⟨f, x.1, rfl⟩)),
      iInf_le (fun t : Fin 2 → Width => ⨆ a ∈ Finset.univ, X (T.framings w w') a (t a)) t (Lin.Map.mem_preimage.1 x.2)⟩)⟩) ?_
  refine ((T.gives_form h).preimage _).trans_le ((sub_sections_inf ..).ge.trans ?_)
  refine (T.pair v v').sub_mono fun s ⟨sec, x⟩ => (Diag.boxJets_eq_zero (T.framings v v') _ ψ (List.nodup_finRange 2) _ (Label.mem_sections.1 sec).1).2 ?_
  replace x := (Diag.boxJets_eq_zero (T.framings w w') _ ψ (List.nodup_finRange 2) _ (Λ.isScalar.only_univ (L := T.square.toCuts) s)).1 x
  have eq : ⨆ a ∈ List.finRange 2, T.square.boxIdeal (Edge.dist ⟨.inr (1, y), a⟩ 1) (t a) =
      T.square.boxIdeal (fun (k : Fin 2 × Fin 2) z => gap (y k.2) (z k.1 k.2)) fun k => t k.1 k.2 := by
    unfold Edge.dist; simp [boxIdeal, iSup_prod, Edge.base]
  exact eq.ge (cancel (L := T.square.toCuts) (S := fun k : Fin 2 × Fin 2 => (Slot.pi k.1).comp (.pi k.2)) (x := fun _ => y) (by simp)
    (fun _ c k => c (k.1, k.2.1) k.2.2) (mem_region_pi.2 fun _ => vertex)
    (fun k _ => (height_pi_le.1 ((height_pi_le.1 le_rfl).2 k.1)).2 k.2) (leads_anti l fun g c a _ => leaves_subset (b a) y (t a) (c a (List.mem_finRange a)))
    (Diag.measurable_forall (List.finRange 2) fun a => z a (t a)) (eq.le x))

end Ladder
end SteinbergForms.Lam.Carry
