import Gln.GaussianModel.MaassForms.RichFields.PointCalculus
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations Lin.Sub
noncomputable section

variable {F k : Lin} [Ranked F] [Ranked k] (x : Spec F k) {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν]

def poles (R : F.Sub (ι ⊕ κ)) : k.Sub κ := (x R).comap .inr

def pol (a : F.Map ι κ) : ℝ := rk (poles x a.graph)

def HasValue (a : F.Map ι κ) (a' : k.Map ι κ) : Prop := x a.graph = a'.graph

@[simp] theorem pol_nonneg (a : F.Map ι κ) : 0 ≤ pol x a := rk_nonneg _

theorem rk_poles (R : F.Sub (ι ⊕ κ)) : rk (poles x R) = rk R - rk ((x R).map .fst) := by
  rw [poles, ← x.rk_eq R, ← rk_map_fst_add (x R)]; ring

theorem pol_eq (a : F.Map ι κ) : pol x a = Nat.card ι - rk ((x a.graph).map .fst) := by rw [pol, rk_poles, a.rk_graph]

variable {x}

@[simp] theorem mem_poles {R : F.Sub (ι ⊕ κ)} {w} : w ∈ poles x R ↔ (x R).Rel 0 w := mem_comap_inr

theorem rel_mat {R : F.Sub (ι ⊕ κ)} {u w} (m : (x R).Rel u w) (S : F.Sub (μ ⊕ ν)) (f : Mat (ι ⊕ κ) μ) (g : Mat (ι ⊕ κ) ν)
    (h : ∀ u w, R.Rel u w → S.Rel (f.app (Sum.elim u w)) (g.app (Sum.elim u w)) := by simp) :
    (x S).Rel (f.app (Sum.elim u w)) (g.app (Sum.elim u w)) := by
  simpa [Lin.Sub.Rel] using x.le_comap (f := f.pair g) (X := R) (Y := S) (rel_le_iff.2 (by simpa [Lin.Sub.Rel] using h)) m

theorem pol_mat_comp (m : Mat κ μ) (a : F.Map ι κ) : pol x ((Lin.Map.ofMat m).comp a) ≤ pol x a := by
  rw [pol_eq, pol_eq]; refine sub_le_sub_left (rk_mono fun u h => ?_) _
  obtain ⟨w, h⟩ := mem_map_fst.1 h
  exact mem_map_fst.2 ⟨m.app w, by simpa using rel_mat h ((Lin.Map.ofMat m).comp a).graph .fst (m.comp .snd)⟩

theorem rel_pair {a : F.Map ι κ} {b : F.Map ι μ} {u w z} (h : (x (a.pair b).graph).Rel u (Sum.elim w z)) :
    (x a.graph).Rel u w ∧ (x b.graph).Rel u z :=
  ⟨by simpa using rel_mat h a.graph .fst (Mat.fst.comp .snd), by simpa using rel_mat h b.graph .fst (Mat.snd.comp .snd)⟩

theorem rel_triple {a : F.Map ι κ} {b : F.Map κ μ} {u w z} (h : (x (a.pair (b.comp a)).graph).Rel u (Sum.elim w z)) : (x b.graph).Rel w z := by
  simpa using rel_mat h b.graph (Mat.fst.comp .snd) (Mat.snd.comp .snd)

private theorem pol_pair_aux {a : F.Map ι κ} {b : F.Map ι μ} {Y} (h : ∀ z, (x (a.pair b).graph).Rel 0 (Sum.elim 0 z) → z ∈ (Y : k.Sub μ)) :
    pol x (a.pair b) ≤ pol x a + rk Y := by
  rw [pol, ← rk_map_fst_add]
  refine add_le_add (rk_mono fun w m => ?_) (rk_mono fun z m => h z (mem_poles.1 (mem_comap_inr.1 m)))
  obtain ⟨z, m⟩ := mem_map_fst.1 m
  exact mem_poles.2 (rel_pair (mem_poles.1 m)).1

variable (x)

theorem pol_pair (a : F.Map ι κ) (b : F.Map ι μ) : pol x (a.pair b) ≤ pol x a + pol x b := pol_pair_aux fun _ h => mem_poles.2 (rel_pair h).2

theorem pol_comp (b : F.Map κ μ) (a : F.Map ι κ) : pol x (b.comp a) ≤ pol x b + pol x a := by
  have := (pol_mat_comp .snd (a.pair (b.comp a))).trans (pol_pair_aux (x := x) fun _ h => mem_poles.2 (rel_triple h))
  rwa [show (Lin.Map.ofMat .snd).comp (a.pair (b.comp a)) = b.comp a by ext; simp, add_comm] at this

theorem pol_add (a b : F.Map ι κ) : pol x (a + b) ≤ pol x a + pol x b := a.add_eq b ▸ (pol_mat_comp _ _).trans (pol_pair x a b)

theorem poles_le (a : F.Map ι κ) : poles x a.graph ≤ x a.range := fun w m => by
  simpa using x.le_comap (f := .snd) (X := a.graph) (Y := a.range) (rel_le_iff.2 (by simp)) (mem_poles.1 m)

theorem pol_le_rk (a : F.Map ι κ) : pol x a ≤ rk a.range := (rk_mono (poles_le x a)).trans (x.rk_eq _).le

variable {x} {a : F.Map ι κ} {a' : k.Map ι κ}

theorem exists_value (h : pol x a ≤ 0) : ∃ a', HasValue x a a' := x.exists_map (rk_eq_zero.1 (h.antisymm (pol_nonneg ..)))

namespace HasValue

theorem of_le (h : ∀ u w, (x a.graph).Rel u w → a' u = w) : HasValue x a a' := x.eq_of_le (rel_le_iff.2 (by simpa)) (by simp)
theorem of_ge (h : ∀ u, (x a.graph).Rel u (a' u)) : HasValue x a a' := x.eq_of_ge (rel_le_iff.2 (by simpa)) (by simp)
theorem rel (h : HasValue x a a') {u w} : (x a.graph).Rel u w ↔ a' u = w := by rw [h]; simp
theorem pol_eq (h : HasValue x a a') : pol x a = 0 := by rw [pol, poles, h]; simp
theorem unique {b} (h : HasValue x a a') (h' : HasValue x a b) : a' = b := Lin.Map.graph_injective (h.symm.trans h')

theorem congr {b b'} (h : HasValue x a a') (e : ∀ u, a u = b u := by simp) (e' : ∀ u, a' u = b' u := by simp) : HasValue x b b' := by
  rwa [← Lin.Map.ext e, ← Lin.Map.ext e']

theorem ofMat (m : Mat ι κ) : HasValue x (.ofMat m) (.ofMat m) := by simp only [HasValue, Lin.Map.graph_ofMat, x.map_relOfMat]
theorem one : HasValue x (1 : F.Map ι ι) 1 := (ofMat 1).congr
theorem zero : HasValue x (0 : F.Map ι κ) 0 := (ofMat 0).congr

theorem mat_comp (h : HasValue x a a') (m : Mat κ μ) : HasValue x ((Lin.Map.ofMat m).comp a) ((Lin.Map.ofMat m).comp a') :=
  of_ge fun u => by simpa using rel_mat (h.rel.2 (rfl (a := a' u))) ((Lin.Map.ofMat m).comp a).graph .fst (m.comp .snd)

theorem pair {b : F.Map ι μ} {b'} (h : HasValue x a a') (h' : HasValue x b b') : HasValue x (a.pair b) (a'.pair b') := of_le fun u w m => by
  rw [← Sum.elim_comp_inl_inr w] at m ⊢
  rw [Lin.Map.pair_apply, h.rel.1 (rel_pair m).1, h'.rel.1 (rel_pair m).2]

theorem comp {b : F.Map κ μ} {b'} (h' : HasValue x b b') (h : HasValue x a a') : HasValue x (b.comp a) (b'.comp a') := by
  refine (mat_comp (a := a.pair (b.comp a)) (a' := a'.pair (b'.comp a')) (of_le fun u w m => ?_) .snd).congr
  rw [← Sum.elim_comp_inl_inr w] at m ⊢
  rw [Lin.Map.pair_apply, Lin.Map.comp_apply, h.rel.1 (rel_pair m).1, h'.rel.1 (rel_triple m)]

theorem add {b b'} (h : HasValue x a a') (h' : HasValue x b b') : HasValue x (a + b) (a' + b') := ((h.pair h').mat_comp (.fst + .snd)).congr
theorem sub {b b'} (h : HasValue x a a') (h' : HasValue x b b') : HasValue x (a - b) (a' - b') := ((h.pair h').mat_comp (.fst - .snd)).congr

theorem prod {b : F.Map μ ν} {b'} (h : HasValue x a a') (h' : HasValue x b b') : HasValue x (a.prod b) (a'.prod b') :=
  ((h.comp (ofMat .fst)).pair (h'.comp (ofMat .snd))).congr

theorem mem (h : HasValue x a a') {X Y u} (m : u ∈ x X) (l : ∀ u ∈ X, a u ∈ (Y : F.Sub κ)) : a' u ∈ x Y := by
  simpa using x.le_preimage h (X := X) (Y := Y) (fun u m => by simpa using l u m) m

theorem rel_map {b : F.Map μ ν} {b'} (h : HasValue x a a') (h' : HasValue x b b') {R u w} (m : (x R).Rel u w) (S : F.Sub _)
    (l : ∀ u w, R.Rel u w → S.Rel (a u) (b w) := by simp) : (x S).Rel (a' u) (b' w) := by
  simpa [Lin.Sub.Rel] using (h.prod h').mem m (Y := S) fun v m => l _ _ (mem_iff_rel.1 m)

theorem rk_le (h : HasValue x a a') : rk a'.range ≤ rk a.range := by simpa using rk_mono (x.image_le h ⊤)

theorem rk_eq {e : F.Map ι ι} {e'} (h : HasValue x e e') (i : ∀ u, e (e u) = e u) : rk e'.range = rk e.range := by
  refine h.rk_le.antisymm (x.rk_eq e.range ▸ rk_mono fun u m => ?_)
  have := (h.sub one).mem m (Y := ⊥) (by simp [i])
  exact Lin.Map.mem_image.2 ⟨u, mem_top, by simpa [sub_eq_zero] using this⟩

end HasValue

@[simp] theorem pol_ofMat (m : Mat ι κ) : pol x (.ofMat m) = 0 := (HasValue.ofMat m).pol_eq
@[simp] theorem pol_one : pol x (1 : F.Map ι ι) = 0 := HasValue.one.pol_eq
@[simp] theorem pol_zero : pol x (0 : F.Map ι κ) = 0 := HasValue.zero.pol_eq

theorem le_pol {c : F.Map κ μ} {g} (z : HasValue x c 0) (h : HasValue x (c.comp a) g) : rk g.range ≤ pol x a := by
  have : (x a.graph).map .fst ≤ g.ker := fun u m => by
    obtain ⟨w, m⟩ := mem_map_fst.1 m
    simpa using h.rel.1 (HasValue.one.rel_map z m (c.comp a).graph)
  linarith [rk_mono this, pol_eq x a, g.rk_ker_add_range]

theorem poles_comp_le {b : F.Map μ ι} {b'} (h : HasValue x b b') : poles x (a.comp b).graph ≤ poles x a.graph := fun w m => by
  simpa using h.rel_map .one (mem_poles.1 m) a.graph

theorem pol_split {P : F.Map ι ι} {Q : F.Map κ κ} (p : pol x P ≤ 0) (q : pol x Q ≤ 0) (i : ∀ u, P (P u) = P u) (c : ∀ u, Q (a u) = a (P u)) :
    pol x a = pol x (a.comp P) + pol x (a.comp (1 - P)) := by
  obtain ⟨P', p⟩ := exists_value p; obtain ⟨Q', q⟩ := exists_value q
  refine le_antisymm (by simpa [← Lin.Map.comp_add] using pol_add x (a.comp P) (a.comp (1 - P))) ?_
  have : poles x (a.comp P).graph ⊓ poles x (a.comp (1 - P)).graph = ⊥ := le_bot_iff.1 fun w m => by
    have s := (q.sub .one).mem (poles_le _ _ m.1) (Y := ⊥) (by simp [c, i])
    have t := q.mem (poles_le _ _ m.2) (Y := ⊥) (by simp [c, i])
    simp_all
  rw [pol, pol, ← rk_sup_add_inf, this, rk_bot, add_zero]
  exact rk_mono (sup_le (poles_comp_le p) (poles_comp_le (HasValue.one.sub p)))

theorem graph_pi {K : Lin} (a : μ → K.Map ι κ) : (Lin.Map.pi a).graph = (pi fun i => (a i).graph).reindex (.prodSumDistrib ..) := by
  ext; simp [Lin.Map.mem_graph, funext_iff]

theorem HasValue.pi {a : μ → F.Map ι κ} {a' : μ → k.Map ι κ} (h : ∀ i, HasValue x (a i) (a' i)) : HasValue x (.pi a) (.pi a') := by
  simp only [HasValue] at h ⊢; simp [graph_pi, h]

theorem pol_pi [Fintype μ] (a : μ → F.Map ι κ) : pol x (.pi a) = ∑ i, pol x (a i) := by
  simp only [pol, ← rk_pi]; congr 1; ext w
  simp only [mem_poles, mem_pi, graph_pi, Lax.map_reindex, Lax.map_pi, Lin.Sub.Rel, mem_reindex]
  exact forall_congr' fun i => by congr! 2 with j; cases j <;> rfl

theorem pol_add_inv {c : F.Map κ ι} (p : pol x (c.comp a) ≤ 0) (q : pol x (a.comp c) ≤ 0) (e : ∀ u, a (c (a u)) = a u) (e' : ∀ w, c (a (c w)) = c w) :
    pol x a + pol x c ≤ rk (c.comp a).range := by
  obtain ⟨P, p⟩ := exists_value p; obtain ⟨Q, q⟩ := exists_value q
  have l : poles x c.graph ⊔ P.ker ≤ (x a.graph).map .fst := by
    refine sup_le (fun u m => mem_map_fst.2 ⟨0, ?_⟩) fun u m => mem_map_fst.2 ⟨0, ?_⟩
    · simpa using HasValue.one.rel_map q (R := c.graph.relSymm) (u := u) (w := 0) (by simpa [x.map_relSymm] using m) a.graph (by simp +contextual)
    · have := (HasValue.one.sub p).rel_map (HasValue.zero (ι := ι)) (p.rel.2 (rfl (a := P u))) a.graph (by simp [e])
      simp_all
  have : poles x c.graph ⊓ P.ker = ⊥ := le_bot_iff.1 fun u m => by
    have s := (p.sub .one).mem (poles_le _ _ m.1) (Y := ⊥) (by simp [e'])
    simp_all
  linarith [rk_mono l, this ▸ rk_sup_add_inf (poles x c.graph) P.ker, pol_eq x a, P.rk_ker_add_range, p.rk_le, rk_bot (α := k.Sub ι), pol.eq_1 x c]

end
end Maass.Reduction.ValuationRanks.Valuations
