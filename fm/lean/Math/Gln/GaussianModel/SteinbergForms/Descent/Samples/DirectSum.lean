import Gln.GaussianModel.SteinbergForms.Descent.Samples.RegularSections

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} {J J₀ J' W ι κ : Type} [Preorder J] [Preorder J₀] [Preorder J'] [Fintype W] [Finite ι] [Finite κ] {B : FreeIntComplex}

theorem pi_map (X : W → Ω.Sub ι) (m : Mat ι κ) : (Lin.Sub.pi fun w => (X w).map m) = (Lin.Sub.pi X).map (m.right W) := by
  refine le_antisymm (fun y k => ?_) (map_le_iff.2 fun x k => by simpa using fun w => ⟨_, Lin.Sub.mem_pi.1 k w, rfl⟩)
  choose x p e using Lin.Sub.mem_pi.1 k
  exact ⟨fun i => x i.1 i.2, Lin.Sub.mem_pi.2 p, by ext; simp [e]⟩

theorem pi_sup (X Y : W → Ω.Sub ι) : (Lin.Sub.pi fun w => X w ⊔ Y w) = .pi X ⊔ .pi Y := by
  refine le_antisymm (fun y k => ?_) (sup_le (fun x k => Lin.Sub.mem_pi.2 fun w => le_sup_left (b := Y w) (Lin.Sub.mem_pi.1 k w))
    fun x k => Lin.Sub.mem_pi.2 fun w => le_sup_right (a := X w) (Lin.Sub.mem_pi.1 k w))
  choose a p b q e using fun w => Lin.Sub.mem_sup.1 (Lin.Sub.mem_pi.1 k w)
  exact mem_sup.2 ⟨fun i => a i.1 i.2, Lin.Sub.mem_pi.2 p, fun i => b i.1 i.2, Lin.Sub.mem_pi.2 q, funext fun i => congrFun (e i.1) i.2⟩

theorem pi_finsetSup {α : Type} (s : Finset α) (X : W → α → Ω.Sub ι) : (Lin.Sub.pi fun w => s.sup (X w)) = s.sup fun a => .pi (X · a) := by
  induction s using Finset.cons_induction with
  | empty => ext; simp [funext_iff]
  | cons a s _ ih => simp only [sup_cons, pi_sup, ih]

variable (ι) in
def operate (A : Matrix W W (Op Ω)) : Ω.Map (W × ι) (W × ι) := (Twigs.mat A).left ι

variable {A : Matrix W W (Op Ω)}

@[simp] theorem operate_apply (x) : operate ι A x = fun p => ∑ w, A p.1 w (x (w, p.2)) := by simp [operate]

theorem app_op (m : Mat ι κ) (a : W → Op Ω) (x : W → ι → Ω.M) (k) : m.app (fun i => ∑ w, a w (x w i)) k = ∑ w, a w (m.app (x w) k) := by
  have := Fintype.ofFinite ι; simp [Mat.app_eq_sum m, smul_sum]; exact sum_comm

theorem operate_right (m : Mat ι κ) (x) : (m.right W).app (operate ι A x) = operate κ A ((m.right W).app x) := by ext; simp [app_op]

theorem operate_map (m : Mat ι κ) (X) : (operate κ A).image (.map (m.right W) X) = ((operate ι A).image X).map (m.right W) := by
  ext; simp only [Lin.Map.mem_image, Lin.Sub.mem_map, exists_exists_and_eq_and, operate_right]

section
variable (G : Cx Ω J₀) (f : W → J →o J₀) (t : W → Ω.Sub Unit)

abbrev gather : Cx Ω J where
  ι := W × G.ι
  d := G.d.right W
  sub n j := .pi fun w => G.sub n (f w j) ⊓ (t w).pow _
  dd x := by ext; simp
  mono n _ _ l _ h := Lin.Sub.mem_pi.2 fun w => inf_le_inf_right _ (G.mono n ((f w).mono l)) (Lin.Sub.mem_pi.1 h w)
  d_mem h := Lin.Sub.mem_pi.2 fun w => by simpa only [Mat.right_app] using (G.cut (t w)).d_mem (Lin.Sub.mem_pi.1 h w)
  bounded := G.bounded.mono fun _ h _ => by ext; simp [h, funext_iff]

variable (A) in
def Acts : Prop := ∀ ⦃n j x⦄, x ∈ (gather G f t).sub n j → operate _ A x ∈ (gather G f t).sub n j

variable (A) in
abbrev graphComplex : Cx Ω J where
  ι := W × G.ι ⊕ W × G.ι
  d := (G.d.right W).prod (G.d.right W)
  sub n j := ((gather G f t).sub n j).comap .fst ⊓ (operate _ A).graph
  dd x := by ext (_ | _) <;> simp
  mono n _ _ l := inf_le_inf_right _ (comap_mono _ ((gather G f t).mono n l))
  d_mem h := by
    simp only [Lin.Sub.mem_inf, Lin.Sub.mem_comap, Lin.Map.mem_graph, Mat.prod_app, Mat.pull_app, Sum.elim_inl, Sum.elim_inr] at h ⊢
    exact ⟨(gather G f t).d_mem h.1, by rw [← h.2]; exact (operate_right ..).symm⟩
  bounded := (gather G f t).bounded.mono fun _ h j => by rw [h]; ext; simp +contextual [Lin.Map.mem_graph, funext_iff, eq_comm (a := (0 : Ω.M))]

variable {G f t}

theorem mem_graphComplex {n j} {x : W × G.ι ⊕ W × G.ι → Ω.M} : x ∈ (graphComplex A G f t).sub n j ↔
    (fun i => x (.inl i)) ∈ (gather G f t).sub n j ∧ (operate _ A fun i => x (.inl i)) = fun i => x (.inr i) := by
  rw [Lin.Sub.mem_inf, Lin.Sub.mem_comap, Lin.Map.mem_graph, Mat.pull_app]

def Acts.ends (a : Acts A G f t) (b : Bool) : (graphComplex A G f t).Hom (gather G f t) :=
  ⟨.pull (bif b then .inr else .inl), fun x => by cases b <;> simp, fun h => by
    rw [mem_graphComplex] at h; rw [Mat.pull_app]; cases b; exacts [h.1, Set.mem_of_eq_of_mem h.2.symm (a h.1)]⟩

theorem Acts.isQuasi (a : Acts A G f t) : (a.ends false).IsQuasi :=
  isQuasi_of_bijective _ (fun y h => ⟨Sum.elim y (operate _ A y), mem_graphComplex.2 ⟨h, rfl⟩, by simp [ends]⟩) fun x h z => by
    have := (mem_graphComplex.1 h).2; simp [ends] at z; rw [z, map_zero] at this; ext (i | i); exacts [congrFun z i, congrFun this.symm i]

theorem isIn_graphComplex {P : J → Class Ω} (g : (gather G f t).In P) (a : ∀ j w' w, P j (A w' w).graph) : (graphComplex A G f t).In P :=
  fun n j => Class.inf _ (Class.comap _ (g n j)) (Class.HasMap.left (Twigs.hasMap_mat (a j)))

variable {T : Oper Ω B J J'} {n : ℤ} {j : J'} {x : (W × G.ι) × B.κ → Ω.M}

theorem mem_gather : x ∈ (T.act (gather G f t)).sub n j ↔
    ∀ w, (fun p : G.ι × B.κ => x ((w, p.1), p.2)) ∈ ((T.act (G.comap (f w) (f w).mono)).cut (t w)).sub n j := by
  simp only [mem_act, Lin.Sub.mem_inf, Lin.Sub.mem_pi, Lin.Sub.mem_pow, Oper.mem_apply]
  exact ⟨fun h w => ⟨⟨fun i => h.1 (w, i), fun a => (h.2 a w).1⟩, fun p => (h.2 p.2 w).2 p.1⟩,
    fun h => ⟨fun i => (h i.1).1.1 i.2, fun a w => ⟨(h w).1.2 a, fun i => (h w).2 (i, a)⟩⟩⟩

theorem cycles_gather : x ∈ (T.act (gather G f t)).cycles n j ↔
    ∀ w, (fun p : G.ι × B.κ => x ((w, p.1), p.2)) ∈ (T.act (G.comap (f w) (f w).mono)).cycles n j ⊓ (t w).pow _ := by
  have : (T.act (gather G f t)).d.app x = 0 ↔ ∀ w, (B.total G.d).app (fun p => x ((w, p.1), p.2)) = 0 := by simp [funext_iff]
  rw [Cx.mem_cycles, mem_gather, this, ← forall_and]
  refine forall_congr' fun w => ?_; rw [← cycles_cut]; exact (Cx.mem_cycles (E := (T.act (G.comap (f w) (f w).mono)).cut (t w))).symm

variable [Tensor Ω]

theorem bounds_gather (i : ∀ w n, Indep ((T.act (G.comap (f w) (f w).mono)).sub n j) (t w)) : x ∈ (T.act (gather G f t)).bounds n j ↔
    ∀ w, (fun p : G.ι × B.κ => x ((w, p.1), p.2)) ∈ (T.act (G.comap (f w) (f w).mono)).bounds n j ⊓ (t w).pow _ := by
  simp only [← bounds_cut (i _)]
  refine ⟨fun ⟨y, h, e⟩ w => ⟨_, mem_gather.1 h w, by simp [← e]⟩, fun h => ?_⟩
  choose y h e using h
  exact ⟨fun p => y p.1.1 (p.1.2, p.2), mem_gather.2 h, funext fun p => by simpa using congrFun (e p.1.1) (p.1.2, p.2)⟩

theorem h_gather (i : ∀ w n, Indep ((T.act (G.comap (f w) (f w).mono)).sub n j) (t w)) (n) :
    (T.act (gather G f t)).h n j = ∑ w, (T.act (G.comap (f w) (f w).mono)).h n j * rk (t w) := by
  simp only [← h_cut (i _)]; simp only [Cx.h, cycles_cut, bounds_cut (i _)]; rw [← excess_pi₂]
  exact le_antisymm (quotRank_le_of_injective_map (.ofMat (.pull fun p => ((p.1, p.2.1), p.2.2)))
      (fun x h => by simpa only [Lin.Map.ofMat_apply, Mat.pull_app, Lin.Sub.mem_pi] using cycles_gather.1 h)
      fun x _ h => (bounds_gather i).2 (by simpa only [Lin.Map.ofMat_apply, Mat.pull_app, Lin.Sub.mem_pi] using h))
    (quotRank_le_of_injective_map (.ofMat (.pull fun p => (p.1.1, p.1.2, p.2))) (fun x h => cycles_gather.2 (by simpa only [Lin.Map.ofMat_apply, Mat.pull_app, Lin.Sub.mem_pi] using h))
      fun x _ h => by simpa only [Lin.Map.ofMat_apply, Mat.pull_app, Lin.Sub.mem_pi] using (bounds_gather i).1 h)

theorem acts_of [Preorder W] [DecidableEq W] {U : W →o Set Site} (a : Within U A t) (m : Monotone f) (o : ∀ n w j, On (U w) (G.sub n (f w j))) : Acts A G f t := by
  refine fun n j x h => Lin.Sub.mem_pi.2 fun w' => ?_
  simp only [operate_apply]; rw [← sum_fn _ fun w i => A w' w (x (w, i))]
  refine sum_mem fun w _ => Lin.Sub.mem_inf.2 ⟨?_, mem_pow.2 fun _ => a.range ..⟩
  by_cases l : w ≤ w'
  exacts [G.mono n (m l j) (Op.apply_mem ⟨_, o n w j, (a.adm w' w).2⟩ (Lin.Sub.mem_pi.1 h w).1), by simp [(a.adm w' w).1 l]]

theorem lift_cycle (i : ∀ w' w, Indep (T.sub j) (A w' w).graph) (h : x ∈ (T.act (gather G f t)).cycles n j) :
    (fun p => Sum.elim (fun i => x (i, p.2)) (operate _ A fun i => x (i, p.2)) p.1) ∈ (T.act (graphComplex A G f t)).cycles n j := by
  obtain ⟨h, z⟩ := Cx.mem_cycles.1 h
  obtain ⟨a, b⟩ := (mem_act ..).1 h
  refine Cx.mem_cycles.2 ⟨(mem_act ..).2 ⟨Sum.forall.2 ⟨a, fun p => ?_⟩, fun k => mem_graphComplex.2 ⟨b k, rfl⟩⟩, ?_⟩
  · simpa [sum_fn] using sum_mem (t := univ) fun w _ => Op.apply_mem (i p.1 w) (a (w, p.2))
  ext ⟨p | p, k⟩
  · simpa using congrFun z (p, k)
  · simpa [app_op, smul_sum, sum_add_distrib] using congrArg (fun y => ∑ w, A p.1 w (y ((w, p.2), k))) z

theorem Acts.le_cone (a : Acts A G f t) (i : ∀ w n, Indep ((T.act (G.comap (f w) (f w).mono)).sub n j) (t w)) :
    ∑ w, (T.act (G.comap (f w) (f w).mono)).h 0 j * rk (t w) ≤ (T.act (a.ends true).cone).h 0 j +
      exc ((operate (G.ι × B.κ) A).image (.pi fun w => (T.act (G.comap (f w) (f w).mono)).cycles 0 j)) (.pi fun w => (T.act (G.comap (f w) (f w).mono)).bounds 0 j) := by
  suffices (T.actHom (a.ends true)).rank 0 j ≤ exc ((operate (G.ι × B.κ) A).image (.pi fun w => (T.act (G.comap (f w) (f w).mono)).cycles 0 j))
      (.pi fun w => (T.act (G.comap (f w) (f w).mono)).bounds 0 j) by
    rw [← h_gather i, (T.coneIso _).isQuasi.h_eq, Cx.Hom.h_cone]; linarith [(T.actHom (a.ends true)).rank_le_source (0 + 1) j]
  refine quotRank_le_of_injective_map (.ofMat (.pull fun p => ((p.1, p.2.1), p.2.2))) ?_ fun x h k => (bounds_gather i).2 fun w =>
    ⟨by simpa only [Lin.Map.ofMat_apply, Mat.pull_app] using! Lin.Sub.mem_pi.1 k w, (cycles_gather.1 (Cx.Hom.map_cycles _ 0 j h) w).2⟩
  rintro _ ⟨x, h, rfl⟩
  refine Lin.Map.mem_image.2 ⟨fun p => x (.inl (p.1, p.2.1), p.2.2), Lin.Sub.mem_pi.2 fun w => ?_, funext fun p => ?_⟩
  · convert (Lin.Sub.mem_inf.1 (cycles_gather.1 ((T.actHom (a.ends false)).map_cycles 0 j ⟨x, h, rfl⟩) w)).1 using 1; simp [Oper.actHom, ends]
  · simpa [Oper.actHom, ends] using congrFun (mem_graphComplex.1 (((mem_act ..).1 (Cx.mem_cycles.1 h).1).2 p.2.2)).2 (p.1, p.2.1)

theorem off_gather {j} (z : ∀ w, off G (f w j) = 0) : off (gather G f fun _ => ⊤) j = 0 := by
  refine (off_le fun s m => (sum_nonpos fun n k => ?_)).antisymm (off_nonneg ..)
  have : (gather G f fun _ => ⊤).cycles n j = .pi fun w => G.cycles n (f w j) := by ext; simp [Cx.cycles, funext_iff, forall_and]
  rw [Cx.h, this, Cx.bounds, ← pi_map, excess_pi₂]
  exact sum_nonpos fun w _ => by simpa [z] using! h_le_off G (f w j) (n := n) (by grind)

theorem rank_le_image (a : Acts A G f fun _ => ⊤) (i : ∀ w' w, Indep (T.sub j) (A w' w).graph) (p q r) :
    exc ((operate (G.ι × B.κ) A).image (.pi fun w => (T.act (G.comap (f w) (f w).mono)).cycles 0 j)) (.pi fun w => (T.act (G.comap (f w) (f w).mono)).bounds 0 j) ≤
      letI E := gather G f fun _ => ⊤
      (T.act ⟨E.ι, E.d, fun n j => if n = 0 then (operate _ A).image (E.sub 0 j) ⊔ E.bounds 0 j else E.sub n j, E.dd, p, q, r⟩).h 0 j := by
  refine quotRank_le_of_injective_map (.ofMat (.pull fun p => (p.1.1, p.1.2, p.2))) (fun _ k => ?_) fun x _ k => ?_
  · obtain ⟨x, h, rfl⟩ := Lin.Map.mem_image.1 k
    have c := (cycles_gather (G := G) (f := f) (T := T) (t := fun _ => ⊤) (x := fun p => x (p.1.1, p.1.2, p.2))).2 fun w => ⟨Lin.Sub.mem_pi.1 h w, by simp⟩
    have e := (T.actHom (a.ends true)).map_cycles 0 j ⟨_, lift_cycle i c, (by ext; simp [Oper.actHom, Acts.ends] :
      _ = Lin.Map.ofMat (.pull fun p => (p.1.1, p.1.2, p.2)) (operate _ A x))⟩
    rw [Cx.mem_cycles, mem_act] at c e ⊢
    refine ⟨⟨e.1.1, fun b => ?_⟩, e.2⟩
    dsimp only; split_ifs with z; swap; exact e.1.2 b
    exact SetLike.le_def.1 le_sup_left (Lin.Map.mem_image.2 ⟨_, z ▸ c.1.2 b, by simp⟩)
  obtain ⟨y, h, e⟩ := Cx.mem_bounds.1 k
  rw [mem_act] at h
  have := (bounds_gather (G := G) (f := f) (T := T) (t := fun _ => ⊤) (n := 0) (j := j) (by simp)).1 ⟨y, (mem_act ..).2 ⟨h.1, fun b => ?_⟩, e⟩
  · exact Lin.Sub.mem_pi.2 fun w => by simpa only [Lin.Map.ofMat_apply, Mat.pull_app] using (Lin.Sub.mem_inf.1 (this w)).1
  have := h.2 b; dsimp only at this; split_ifs at this with z; swap; exact this
  rw [z]; exact sup_le (α := Ω.Sub _) (Lin.Map.image_le_iff.2 fun _ k => Lin.Map.mem_preimage.2 (a k)) (((gather G f _).bounds_le 0 _).trans inf_le_left) this

theorem presents_gather {top bot : J₀ → Ω.Sub ι} (p : Presents G top bot) (i : ∀ w j n, Indep (G.sub n (f w j)) (t w)) :
    (∀ j, ∀ n > 0, (gather G f t).sub n j = ⊥) ∧ ∃ (m : Mat ι G.ι) (r : Mat _ _), (∀ x : _ → Ω.M, r.app ((m.right W).app x) = x) ∧ ∀ j,
      (gather G f t).sub 0 j = (Lin.Sub.pi fun w => top (f w j) ⊓ (t w).pow _).map (m.right W) ∧
        (gather G f t).bounds 0 j = (Lin.Sub.pi fun w => bot (f w j) ⊓ (t w).pow _).map (m.right W) := by
  obtain ⟨z, m, r, l, e⟩ := p
  have k (X : Ω.Sub ι) (w) : (X ⊓ (t w).pow _).map m = X.map m ⊓ (t w).pow _ := by
    rw [← map_inf_comap, show ((t w).pow _).comap m = (t w).pow ι from le_antisymm (fun x h => l x ▸ app_mem_pow r h) fun _ => app_mem_pow m]
  refine ⟨fun j n p => by ext; simp [z _ n p, funext_iff], m, r.right W, fun x => by ext; simp [l], fun j => ?_⟩
  simp only [Cx.bounds, ← pi_map, k, ← (e _).1, ← (e _).2, map_inf_pow (i _ _ _), and_self]
end

end SteinbergForms.Descent.Sample
