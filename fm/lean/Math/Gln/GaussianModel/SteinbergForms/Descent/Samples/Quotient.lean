import Gln.GaussianModel.SteinbergForms.Descent.Samples.ChainMapImages

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Picard.Slices Finset
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {I J J₀ W W' α β : Type} [DecidableEq I] [Preorder J] [Preorder J₀] [Preorder W] [Fintype J] [Fintype W] [Fintype W'] [DecidableEq J]
  [DecidableEq W] [DecidableEq W'] [Finite α] [Finite β] {B : FreeIntComplex} {T : Oper Ω B (Finset I) J} {C : CoinSiteAssignment Ω I} {P : Class Ω} {k m : ℕ}
  {G : Cx Ω J₀} {f : W' → Finset I →o J₀}

theorem Gauge.gather {φ} (H : Gauge φ) (g : ∀ w, (G.comap (f w) (f w).mono).In (C.within ⊤)) :
    φ (cl (C.within ⊤) (gather G f fun _ => ⊤)) ≤ ∑ w, φ (cl _ (G.comap (f w) (f w).mono)) := by
  have i (s : Finset W') : (Sample.gather G f fun w => if w ∈ s then ⊤ else ⊥).In (C.within ⊤) := fun n S =>
    Class.pi _ fun w => Class.inf _ (g w n S) (Class.pow _ (by dsimp only; split <;> simp))
  suffices ∀ s : Finset W', φ (cl (C.within ⊤) (Sample.gather G f fun w => if w ∈ s then ⊤ else ⊥)) ≤ ∑ w ∈ s, φ (cl _ (G.comap (f w) (f w).mono)) by
    simpa only [mem_univ, ↓reduceIte] using this univ
  intro s; induction s using Finset.induction with
  | empty => rw [(cl_eq_zero (i _)).2 fun _ _ => (Cx.h_le_rk.trans (by simp)).antisymm (Cx.h_nonneg ..), H.zero, sum_empty]
  | insert w s n ih =>
    let z := Cx.Hom.zero ((G.comap (f w) (f w).mono).shift (-1)) (Sample.gather G f fun w => if w ∈ s then ⊤ else ⊥)
    grw [sum_insert n, ← ih, add_comm, ← H.unshift (g w), ← H.cone z ((g w).shift _) (i s)]
    refine (congrArg φ (Cx.cl_eq_of_bijective (i (insert w s)) (((g w).shift _).cone (i s) z) (.pair (.pull (w, ·)) (keep (·.1 ≠ w))) (fun _ => ?_)
      (fun m S => le_antisymm (map_le_iff.2 fun x h => ?_) fun y h => ?_) fun _ e => funext fun p => ?_)).le
    · ext (p | p); simp; by_cases e : p.1 = w <;> simp [z, Cx.Hom.zero, e]
    · refine mem_prod.2 ⟨by simpa using (Lin.Sub.mem_inf.1 (Lin.Sub.mem_pi.1 h w)).1, Lin.Sub.mem_pi.2 fun v => ?_⟩
      by_cases e : v = w; simp [e]; simpa [e] using Lin.Sub.mem_pi.1 h v
    · obtain ⟨a, b⟩ := mem_prod.1 h
      refine ⟨fun p => if p.1 = w then y (.inl p.2) else y (.inr p), Lin.Sub.mem_pi.2 fun v => ?_, ?_⟩
      · by_cases e : v = w; simpa [e] using a; simpa [e] using Lin.Sub.mem_pi.1 b v
      have := Lin.Sub.mem_pi.1 b w; simp [n, funext_iff] at this
      ext (p | ⟨v, p⟩); simp; by_cases e : v = w <;> simp [e, this]
    simp [funext_iff] at e; obtain ⟨v, p⟩ := p; by_cases c : v = w; exacts [c ▸ e.1 p, e.2 v p c]

theorem flat_mem {A : Cx Ω _} {x} : x ∈ Lin.Sub.pi ((T.act A).cycles 0) ↔ ∃ z : Cycles T A, flat z = x :=
  ⟨fun h => ⟨fun j => ⟨_, Lin.Sub.mem_pi.1 h j⟩, rfl⟩, fun ⟨z, e⟩ => e ▸ Lin.Sub.mem_pi.2 fun j => (z j).2⟩

theorem size_mul_exc_eq_rank_coimage {S : Subquot Ω β} {A E : Cx Ω _} {Q : Cx Ω J} {M : Mat (J × (E.ι × B.κ)) β} {t : Cycles T E → S.top} (e : ∀ z, (t z).1 = M.app (flat z))
    {u : (T.act A).Hom Q} {g : α → A.Hom E} {X Y : S.lin.Sub α} (x : ∀ y, y ∈ X ↔ ∃ z, (fun a => SubquotientOperators.mk S (t (push T (g a) z))) = y)
    (y : ∀ z, (fun a => SubquotientOperators.mk S (t (push T (g a) z))) ∈ Y ↔ ∀ j, (z j).1 ∈ (coimage u).bot j) {U : J →o Set Site} (o : (T.act A).In fun j => On (U j))
    {F} (c : F ∈ adm U) {a : SubquotientOperators.stab S} (k : ∀ x, a.1 (M.app x) = M.app (operate _ F x)) : S.size * exc (turn (SubquotientOperators.op S a).graph X) Y = (coimage u).rank F := by
  obtain ⟨N, hN⟩ : ∃ N : Ω.Map (J × (A.ι × B.κ)) (α × β), ∀ z, N (flat z) = S.flat fun a => t (push T (g a) z) :=
    ⟨.ofMat (.tuple fun a => M.comp (((g a).mat.left _).right J)), fun z => funext fun p => .trans (by unfold flat; simp) (congrFun (e _) p.2).symm⟩
  have act (z : Cycles T A) : ∃ w, flat w = operate _ F (flat z) ∧ ∀ b, SubquotientOperators.op S a (SubquotientOperators.mk S (t (push T (g b) z))) = SubquotientOperators.mk S (t (push T (g b) w)) := by
    obtain ⟨w, h⟩ := flat_mem.1 (Dg.hom_mem (D := (T.act A).dg) ((T.act A).cycles_mono 0) (o.cycles 0) c _ (flat_mem.2 ⟨z, rfl⟩))
    have p (b) (z : Cycles T A) : flat (push T (g b) z) = (((g b).mat.left _).right J).app (flat z) := by unfold flat; simp
    exact ⟨w, h, fun b => (SubquotientOperators.op_mk ..).trans (congrArg _ (Subtype.ext (by simp only [e, k, p, ← operate_right, h]; rfl)))⟩
  have bot (z : Cycles T A) : N (flat z) ∈ S.lift Y ↔ flat z ∈ Lin.Sub.pi (coimage u).bot := by
    rw [hN, S.flat_mem_lift, SubquotientOperators.cls_eq, y]; exact (Lin.Sub.mem_pi (x := flat z)).symm
  have mem {v} (h : v ∈ (operate _ F).image (.pi ((T.act A).cycles 0))) : ∃ w, flat w = v ∧ N (flat (T := T) w) ∈ S.lift (turn (SubquotientOperators.op S a).graph X) := by
    obtain ⟨_, i, rfl⟩ := Lin.Map.mem_image.1 h
    obtain ⟨z, rfl⟩ := flat_mem.1 i
    obtain ⟨w, p, q⟩ := act z
    exact ⟨w, p, by rw [hN, S.flat_mem_lift, turn_eq_image]; exact Lin.Map.mem_image.2 ⟨_, (x _).2 ⟨z, rfl⟩, funext q⟩⟩
  rw [← S.excess_subquotient_lift]
  refine le_antisymm (excess_le_of_onto N (fun v h => ?_) fun v h => let ⟨w, p, _⟩ := mem h; p ▸ (bot w).2)
    (quotRank_le_of_injective_map N (fun v h => let ⟨w, p, q⟩ := mem h; p ▸ q) fun v h => let ⟨w, p, _⟩ := mem h; p ▸ (bot w).1)
  obtain ⟨v, i, rfl⟩ := (S.mem_lift _).1 h
  rw [turn_eq_image] at i
  obtain ⟨_, j, r⟩ := Lin.Map.mem_image.1 i
  obtain ⟨z, rfl⟩ := (x _).1 j
  obtain ⟨w, p, q⟩ := act z
  refine ⟨flat w, Lin.Map.mem_image.2 ⟨_, flat_mem.2 ⟨z, rfl⟩, p.symm⟩, ?_⟩
  rw [hN, ← map_sub, S.flat_mem_lift, map_sub, ← r]; simp only [diag_apply, q, SubquotientOperators.cls_eq, sub_self, zero_mem]

variable (T G f) in
structure Splits (D : Dg Ω W) (e : J × W' ≃ W) : Prop where
  out : ∃ M : Mat (G.ι × B.κ) D.ι, (M.app (M := Ω.M) : _ → _).Surjective ∧ ∀ v w x,
    (M.app x ∈ D.top (e (v, w)) ↔ x ∈ (T.act (G.comap (f w) (f w).mono)).cycles 0 v) ∧ (M.app x ∈ D.bot (e (v, w)) ↔ x ∈ (T.act (G.comap (f w) (f w).mono)).bounds 0 v)

theorem Splits.exists_piece {D : Dg Ω W} {e : J × W' ≃ W} (H : Splits T G f D e) (g : (gather G f fun _ => ⊤).In (C.within P)) {U : W →o Set Site} (o : D.LiesOn U)
    (pos : 0 < D.total) {R : Set (adm (Ω := Ω) U)} (r : ∀ F ∈ R, ∃ A, Acts A G f (fun _ => ⊤) ∧ ∀ w' w, (∀ S, C.within P S (A w' w).graph) ∧
      (∀ v, Indep (T.sub v) (A w' w).graph) ∧ ∀ v' v, F.1 (e (v', w')) (e (v, w)) = if v' = v then A w' w else 0)
    {X Y : (Dg.quot pos).lin.Sub α} (x : Depth (Dg.op o pos '' R) k X) (y : Depth (Dg.op o pos '' R) m Y) :
    ∃ (A Q : Cx Ω _) (u : A.Hom Q), Built C P (gather G f fun _ => ⊤) k A ∧ Built C P (gather G f fun _ => ⊤) (k + m + Nat.card α + k) Q ∧
      ∀ {V : J →o Set Site} {F} (a : adm U), (T.act A).In (fun j => On (V j)) → F ∈ adm V → (∀ v' v w' w, a.1 (e (v', w')) (e (v, w)) = if w' = w then F v' v else 0) →
        D.total * exc (turn (Dg.op o pos a).graph X) Y = (coimage (T.actHom u)).rank F := by
  obtain ⟨N, surj, iff⟩ := H
  obtain ⟨M, hM⟩ : ∃ M : Mat (J × ((W' × G.ι) × B.κ)) (W × D.ι), ∀ (x : _ → Ω.M) p i, M.app x (e p, i) = N.app (fun q => x (p.1, (p.2, q.1), q.2)) i :=
    ⟨.tuple fun u => N.comp (.pull fun q => ((e.symm u).1, ((e.symm u).2, q.1), q.2)), by simp⟩
  have top (x) : M.app x ∈ Lin.Sub.pi D.top ↔ x ∈ Lin.Sub.pi ((T.act (gather G f fun _ => ⊤)).cycles 0) := by
    rw [Lin.Sub.mem_pi, Lin.Sub.mem_pi, ← e.forall_congr_right, Prod.forall]; refine forall_congr' fun v => ?_
    rw [cycles_gather]; simp only [hM, iff, pow_top, inf_top_eq]
  have bot (x) : M.app x ∈ Lin.Sub.pi D.bot ↔ ∀ v, (fun p => x (v, p)) ∈ (T.act (gather G f fun _ => ⊤)).bounds 0 v := by
    rw [Lin.Sub.mem_pi, ← e.forall_congr_right, Prod.forall]; refine forall_congr' fun v => ?_
    rw [bounds_gather fun _ _ => Indep.top_right]; simp only [hM, iff, pow_top, inf_top_eq]
  have hom (F x p i) : D.hom F (M.app x) (e p, i) = ∑ v, ∑ w, F (e p) (e (v, w)) (N.app (fun q => x (v, (w, q.1), q.2)) i) := by
    simp only [Dg.hom_apply, ← e.sum_comp, Fintype.sum_prod_type, hM]
  have ite (p : Prop) [Decidable p] (a : Op Ω) (x) : (if p then a else 0) x = if p then a x else 0 := by split <;> rfl
  have ext {x y : W × D.ι → Ω.M} (h : ∀ v w i, x (e (v, w), i) = y (e (v, w), i)) : x = y := funext (Prod.forall.2 (e.forall_congr_right.1 fun p => h p.1 p.2))
  let t : Cycles T (gather G f fun _ => ⊤) →+ (Dg.quot pos).top :=
    .mk' (fun z => ⟨_, (top _).2 (flat_mem.2 ⟨z, rfl⟩)⟩) fun z w => Subtype.ext (map_add M.app (flat z) (flat w))
  let ψ := (SubquotientOperators.mk _).comp t
  have null (z) : ψ z = 0 ↔ ∀ j, (z j).1 ∈ (T.act (gather G f fun _ => ⊤)).bounds 0 j := by
    rw [← map_zero (SubquotientOperators.mk _)]; exact (SubquotientOperators.mk_eq _).trans (.trans (by rw [ZeroMemClass.coe_zero, sub_zero]; rfl) (bot (flat z)))
  have onto : Function.Surjective ψ := (SubquotientOperators.mk_surjective _).comp fun ⟨y, h⟩ => by
    choose x k using fun p => surj fun i => y (e p, i)
    obtain rfl : M.app (fun p => x (p.1, p.2.1.1) (p.2.1.2, p.2.2)) = y := ext (by simp [hM, k])
    exact (flat_mem.1 ((top _).1 h)).imp fun z e => Subtype.ext (congrArg M.app e)
  have graph (a) (h : a ∈ Dg.op o pos '' R) : Shown C P 1 ψ (a.graph : Set (Unit ⊕ Unit → _)) := by
    obtain ⟨F, h, rfl⟩ := h
    obtain ⟨A, a, k⟩ := r F h
    have i := isIn_graphComplex (A := A) g fun S w' w => (k w' w).1 S
    have key (z) : Dg.op o pos F (ψ (push T (a.ends false) z)) = ψ (push T (a.ends true) z) :=
      (SubquotientOperators.op_mk ..).trans <| congrArg _ <| Subtype.ext <| ext fun v w i => (hom ..).trans <| .trans (by
        have (q : G.ι × B.κ) := congrFun (mem_graphComplex.1 (((mem_act ..).1 (Cx.mem_cycles.1 (z v).2).1).2 q.2)).2 (w, q.1)
        simp only [flat, push_apply]; simp [k, Acts.ends, ← this, app_op, ite]) (hM ..).symm
    refine ⟨_, ⟨i, by simp [a.isQuasi.cl_eq (in_top (in_cls i)) (in_top (in_cls g))]⟩, fun b => ψ.comp (push T (a.ends b.isRight)), fun _ => ⟨_, rfl⟩,
      fun y => Descent.mem_graph.trans ⟨fun h => ?_, fun ⟨z, e⟩ => e ▸ key z⟩⟩
    obtain ⟨z, e⟩ := onto (y (.inl ()))
    obtain ⟨w, rfl⟩ : ∃ w, push T (a.ends false) w = z :=
      ⟨fun j => ⟨_, lift_cycle (fun w' w => (k w' w).2.1 j) (z j).2⟩, by ext; rw [push_apply]; simp [Acts.ends]⟩
    exact ⟨w, funext (Sum.forall.2 ⟨fun _ => e, fun _ => by rw [← h, ← e, key]; rfl⟩)⟩
  obtain ⟨A, Q, u, p, a, q, x, y⟩ := (shown_of_depth g onto null graph x).exists_image g null (shown_of_depth g onto null graph y)
  refine ⟨A, Q, u, a, q, fun a i c k => ?_⟩
  rw [show D.total * _ = (Dg.quot pos).size * _ from congrArg (· * _) Dg.total_eq]
  exact size_mul_exc_eq_rank_coimage (t := t) (a := ⟨D.hom a.1, _⟩) (fun _ => rfl) x y i c fun x => ext fun v w i => (hom a.1 x _ _).trans (by simp [hM, k, app_op, ite])

end SteinbergForms.Descent.Sample
