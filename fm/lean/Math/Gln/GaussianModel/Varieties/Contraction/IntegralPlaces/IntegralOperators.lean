import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.SylvesterRank
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.SmithForm
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms

noncomputable section
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Sheaf Lin.Sub MeasureTheory Set Filter Topology Maass.Reduction.ValuationRanks.Valuations
open Lin.Map (ofMat)
open GaussianFoundations.Laurent (Op Op.graph_mul)
attribute [local simp] Lin.Map.mem_graph

@[scoped simp] theorem elim_eta {α β γ : Type*} (x : α ⊕ β → γ) : Sum.elim (fun i => x (.inl i)) (fun i => x (.inr i)) = x := Sum.elim_comp_inl_inr x

variable {L : Lin} [World L] [Sheaves L] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {s t : ℝ}

theorem map_sheaf_le {X : L.Sub ι} {Y : L.Sub κ} (f : Mat ι κ) (b : Bdl Y) (h : ∀ x ∈ X, f.app x ∈ Y) : (sheaf X).map f ≤ sheaf Y :=
  map_le_iff.2 (sheaf_comap f b ▸ sheaf_mono (Class.comap _ b) h)

theorem map_graph_le (a : L.Map ι κ) {Y : L.Sub μ} (f : Mat _ μ) (b : Bdl Y) (h : ∀ u, f.app (Sum.elim u (a u)) ∈ Y := by simp) : (sheaf a.graph).map f ≤ sheaf Y :=
  map_sheaf_le f b fun x m => by simpa [Lin.Map.mem_graph.1 m] using h (x <| .inl ·)

theorem map_map_eq {K : Lin} (F : K.Sub ι) (f : Mat ι κ) (g : Mat κ μ) (k : Mat ι μ) (h : ∀ x : ι → K.M, g.app (f.app x) = k.app x := by simp) : (F.map f).map g = F.map k := by
  ext; simp [h]

theorem prod_map {K : Lin} (F : K.Sub ι) (G : K.Sub κ) (f : Mat ι μ) (g : Mat κ ν) : (F.prod G).map (f.prod g) = (F.map f).prod (G.map g) := by
  simp only [← Lin.Map.image_ofMat, ← Lin.Map.image_prod]; congr 1; ext1; simp

def dom (a : L.Map ι κ) := (sheaf a.graph).map .fst
def im (a : L.Map ι κ) := (sheaf a.graph).map .snd

variable [Places L] {v : L.Place} {F G : L.Sheaf ι} {a a' : L.Map ι κ} {b : L.Map κ μ}

theorem lenTo_map (f : Mat ι κ) (F : L.Sheaf ι) : lenTo (F.map f) v t ≤ lenTo F v t := by simpa using lenTo_map_le f (bot_le (a := F)) v t

theorem lenTo_map_eq (f : Mat ι κ) (l : F ≤ G) (h : lenTo G v t ≤ lenTo F v t) : lenTo (F.map f) v t = lenTo (G.map f) v t :=
  (lenTo_mono (map_mono f l) v le_rfl).antisymm (by linarith [lenTo_map_le f l v t])

theorem tail_congr (h : ∀ t ≥ 0, lenTo F v t = lenTo G v t) (p : 0 ≤ t) : tail F v t = tail G v t := sub_right_inj.1 <|
  (uniqueDiffWithinAt_Ici t).eq_deriv _ (hasDerivWithinAt_lenTo F v p) ((hasDerivWithinAt_lenTo G v p).congr (fun s m => h s (p.trans m)) (h t p))

theorem tail_mul (I J : L.Sheaf Unit) (h : Sheaf.Apart I J) (p : 0 ≤ s) (q : 0 ≤ t) : tail (I * J) v (s + t) ∈ Icc (tail I v s * tail J v t) (tail I v s + tail J v t) := by
  simp only [tail, law_mul h, Measure.conv, map_measureReal_apply measurable_add measurableSet_Ioi, ENNReal.ofReal_add p q]
  refine ⟨(measureReal_prod_prod ..).ge.trans (measureReal_mono fun _ m => ENNReal.add_lt_add m.1 m.2),
    (measureReal_mono (s₂ := Ioi (.ofReal s) ×ˢ univ ∪ univ ×ˢ Ioi (.ofReal t)) fun _ m => by simpa using lt_or_lt_of_add_lt_add m).trans
      ((measureReal_union_le ..).trans (by simp [measureReal_prod_prod]))⟩

theorem tail_dom_add_im (h : Bdl.HasMap a) : tail (dom a) v t + tail (im a) v t ≤ Nat.card κ := by
  grw [← tail_prod, tail_anti (F := sheaf a.graph) (G := (dom a).prod (im a)) (le_inf (map_le_iff.1 le_rfl) (map_le_iff.1 le_rfl)), tail_sheaf, sheafCorank_sheaf h]; simp

variable (v) in
structure IsWhole (a : L.Map ι κ) : Prop where
  bdl : Bdl.HasMap a
  tail : tail (dom a) v 0 = 0

theorem lenTo_full (h : tail F v 0 = 0) (p : 0 ≤ t) : lenTo F v t = Nat.card ι * t :=
  ((lenTo_mono le_top v le_rfl).trans (lenTo_top v p).le).antisymm (by simpa [h, mul_comm] using le_lenTo F v p)

theorem tail_full (h : ∀ t ≥ 0, Nat.card ι * t ≤ lenTo F v t) : tail F v 0 = 0 :=
  (tail_congr (fun t p => (lenTo_mono le_top v le_rfl).antisymm ((lenTo_top v p).trans_le (h t p))) le_rfl).trans (tail_top ..)

theorem lenTo_graph (h : Bdl.HasMap a) (p : 0 ≤ t) : lenTo (sheaf a.graph) v t = Nat.card ι * t := by simp [lenTo_sheaf h v p]

namespace IsWhole

theorem of_pol (b : Bdl.HasMap a) (h : pol (val v) a = 0) : IsWhole v a :=
  ⟨b, ((tail_le_share ..).trans (by rw [share, dom, image_map, image_sheaf v b, ← pol_eq, h])).antisymm (tail_nonneg ..)⟩

theorem ofMat (m : Mat ι κ) : IsWhole v (ofMat m) := of_pol (.ofMat m) (pol_ofMat m)

theorem lenTo_mat (h : IsWhole v a) (m : Mat κ μ) (f : Mat _ ν) (p : 0 ≤ t) :
    lenTo (((sheaf a.graph).map (.prod 1 m)).map f) v t = lenTo ((sheaf ((Lin.Map.ofMat m).comp a).graph).map f) v t := by
  have b := (Class.HasMap.ofMat m).comp h.bdl
  exact lenTo_map_eq f (map_graph_le _ _ b) (by grw [lenTo_graph b p, ← lenTo_map .fst, map_map_eq _ _ _ .fst, ← dom, lenTo_full h.tail p])

theorem mat (h : IsWhole v a) (m : Mat κ μ) {b : L.Map ι μ} (e : ∀ u, m.app (a u) = b u := by simp) : IsWhole v b := by
  obtain rfl : (Lin.Map.ofMat m).comp a = b := Lin.Map.ext e
  exact ⟨.comp (.ofMat m) h.bdl, tail_full fun t p => by rw [dom, ← h.lenTo_mat m _ p, map_map_eq _ _ _ .fst, ← dom, lenTo_full h.tail p]⟩

theorem lenTo_im (h : IsWhole v a) (p : 0 ≤ t) (m : Mat κ μ) (b : L.Map ι μ) (e : ∀ u, m.app (a u) = b u := by simp) : lenTo ((im a).map m) v t = lenTo (im b) v t := by
  obtain rfl : (Lin.Map.ofMat m).comp a = b := Lin.Map.ext e
  rw [im, im, ← h.lenTo_mat m _ p, Lin.Sub.map_map, map_map_eq _ _ _ (m.comp .snd)]

theorem lenTo_le (h : IsWhole v b) (p : 0 ≤ t) (m : Mat ι κ) {F : L.Sheaf (ι ⊕ μ)} (l : F.map (m.prod 1) ≤ sheaf b.graph) : lenTo F v t ≤ lenTo (F.map .fst) v t := by
  have x := lenTo_map_le (.prod (1 : Mat ι ι) .fst) (F := F.map (.pair .fst (m.prod 1))) (G := prod ⊤ (sheaf b.graph)) (map_le_iff.2 fun x k => by simpa using l ⟨x, k, rfl⟩) v t
  have y := lenTo_map (v := v) (t := t) (.prod (1 : Mat ι ι) .snd) (F.map (.pair .fst (m.prod (1 : Mat μ μ))))
  rw [map_map_eq _ _ _ 1, Lin.Sub.map_one] at y
  rw [map_map_eq _ _ _ (.comp (.pair 1 m) .fst), ← Lin.Sub.map_map, prod_map, Lin.Sub.map_one, lenTo_prod, lenTo_prod, ← dom, lenTo_full h.tail p, lenTo_graph h.bdl p] at x
  linarith [lenTo_map (v := v) (t := t) (.pair (1 : Mat ι ι) m) (F.map .fst)]

theorem extend (h : IsWhole v a) {b : L.Map ν μ} (k : IsWhole v b) (m : Mat (ι ⊕ κ) ν) : IsWhole v (a.pair (b.comp (.comp (.ofMat m) (.pair 1 a)))) := by
  have c := h.bdl.pair (k.bdl.comp (.comp (.ofMat m) (.pair .one h.bdl)))
  refine ⟨c, tail_full fun t p => ?_⟩
  rw [dom, ← map_map_eq _ (.prod 1 .fst) .fst .fst, lenTo_map_eq _ (map_graph_le _ _ h.bdl), ← dom, lenTo_full h.tail p]
  let f : Mat (ι ⊕ κ ⊕ μ) ((ι ⊕ κ) ⊕ μ) := .pair (.prod 1 .fst) (.comp .snd .snd)
  grw [← map_map_eq _ f .fst (.prod 1 .fst) (by simp [f]), ← k.lenTo_le p m (by rw [Lin.Sub.map_map]; exact map_graph_le _ _ k.bdl (by simp [f])),
    ← lenTo_map (.pair (.comp .fst .fst) (.prod .snd (1 : Mat μ μ))) (Lin.Sub.map f _), map_map_eq _ _ _ 1 (by simp [f, funext_iff]), Lin.Sub.map_one, lenTo_graph c p, lenTo_graph h.bdl p]

theorem comp (k : IsWhole v b) (h : IsWhole v a) : IsWhole v (b.comp a) := (h.extend k .snd).mat .snd
theorem pair (h : IsWhole v a) {b : L.Map ι μ} (k : IsWhole v b) : IsWhole v (a.pair b) := (h.extend k .fst).mat 1
theorem add (h : IsWhole v a) (k : IsWhole v a') : IsWhole v (a + a') := (h.pair k).mat (.fst + .snd)

theorem im_le (k : IsWhole v b) (a : L.Map ι κ) : im (a.pair (b.comp a)) ≤ sheaf b.graph := map_graph_le _ _ k.bdl

theorem lenTo_pair (k : IsWhole v b) (h : IsWhole v a) (p : 0 ≤ t) : lenTo (im (a.pair (b.comp a))) v t = lenTo (im a) v t :=
  ((k.lenTo_le p 1 (map_le_iff.2 fun _ m => by simpa using k.im_le a m)).antisymm (lenTo_map ..)).trans ((h.pair (k.comp h)).lenTo_im p _ _)

theorem comp_le (k : IsWhole v b) (h : IsWhole v a) (p : 0 ≤ t) : lenTo (im (b.comp a)) v t ≤ lenTo (im a) v t ∧ lenTo (im (b.comp a)) v t ≤ lenTo (im b) v t := by
  rw [← (h.pair (k.comp h)).lenTo_im p .snd (b.comp a)]
  exact ⟨(lenTo_map ..).trans (k.lenTo_pair h p).le, lenTo_mono (map_mono _ (k.im_le a)) v le_rfl⟩

theorem frobenius {c : L.Map μ ν} (l : IsWhole v c) (k : IsWhole v b) (h : IsWhole v a) (p : 0 ≤ t) :
    lenTo (im (c.comp b)) v t + lenTo (im (b.comp a)) v t ≤ lenTo (im b) v t + lenTo (im (c.comp (b.comp a))) v t := by
  have g := k.pair (l.comp k); have f := h.pair (g.comp h)
  have := lenTo_map_le .snd (map_mono .snd (g.im_le a)) v t
  rw [← im, g.lenTo_im p _ (c.comp b), l.lenTo_pair k p, Lin.Sub.map_map, f.lenTo_im p _ (c.comp (b.comp a)), f.lenTo_im p _ ((b.comp a).pair (c.comp (b.comp a))),
    l.lenTo_pair (k.comp h) p] at this
  linarith

theorem lenTo_add (h : IsWhole v a) (k : IsWhole v a') (p : 0 ≤ t) : lenTo (im (a + a')) v t ≤ lenTo (im a) v t + lenTo (im a') v t := by
  have f := h.pair k
  grw [← f.lenTo_im p (.fst + .snd) (a + a'), ← f.lenTo_im p .fst a, ← f.lenTo_im p .snd a', ← lenTo_prod, lenTo_map]
  exact lenTo_mono (le_inf (map_le_iff.1 le_rfl) (map_le_iff.1 le_rfl)) v le_rfl

end IsWhole

omit [World L] [Sheaves L] [Places L] in
def asMap (x : Op L) : L.Map Unit Unit := ⟨fun u _ => x (u ()), x.graph, by simp [funext_iff, Unique.forall_iff]⟩
omit [World L] [Sheaves L] [Places L] in
@[simp] theorem asMap_apply (x : Op L) (u) : asMap x u = fun _ => x (u ()) := rfl
omit [World L] [Sheaves L] [Places L] in
theorem graph_asMap (x : Op L) : (asMap x).graph = x.graph := rel_ext (by simp [funext_iff, Unique.forall_iff])

variable (v) in
def integralOperators₂ : Subring (Op L) where
  carrier := {x | IsWhole v (asMap x)}
  mul_mem' h k := (h.comp k).mat 1
  one_mem' := (IsWhole.ofMat (1 : Mat Unit Unit)).mat 1
  add_mem' h k := (h.add k).mat 1 (by simp [funext_iff])
  zero_mem' := (IsWhole.ofMat (1 : Mat Unit Unit)).mat 0 (by simp [funext_iff])
  neg_mem' h := h.mat (-1) (by simp [funext_iff])

section
variable {α β : Type} [Fintype α] [Fintype β]

def ofMatrix (m : Matrix α β (integralOperators₂ v)) : L.Map β α := ∑ i, ∑ j, .comp (ofMat (.extend fun _ => i)) ((asMap (m i j).1).comp (ofMat (.pull fun _ => j)))

@[simp] theorem ofMatrix_apply (m : Matrix α β (integralOperators₂ v)) (u) : ofMatrix m u = fun i => ∑ j, (m i j).1 (u j) := by
  classical ext; simp [ofMatrix, Function.extend_def]

theorem isWhole_ofMatrix (m : Matrix α β (integralOperators₂ v)) : IsWhole v (ofMatrix m) :=
  have sum {J : Type} [Fintype J] (f : J → L.Map β α) := Finset.sum_induction (s := .univ) f (IsWhole v) (fun _ _ => .add) ((IsWhole.ofMat (1 : Mat β β)).mat 0)
  by unfold ofMatrix; refine sum _ fun i _ => sum _ fun j _ => ?_; exact .comp (.ofMat _) (.comp (m i j).2 (.ofMat _))

theorem ofMatrix_unit (m : Matrix Unit Unit (integralOperators₂ v)) : ofMatrix m = asMap (m () ()).1 := by ext; simp

theorem lenTo_one (p : 0 ≤ t) : lenTo (im (1 : L.Map ι ι)) v t = Nat.card ι * t := lenTo_full
  (((tail_anti (map_mono .snd (map_graph_le 1 (.pair .snd .fst) (Class.HasMap.one (P := Bdl)))) v 0).trans (by
    rw [map_map_eq _ _ _ .fst]; exact (IsWhole.of_pol .one pol_one).tail.le)).antisymm (tail_nonneg ..)) p

open GaussianFoundations.Laurent GaussianCohomology in
theorem exists_reduction (v : L.Place) [Algebra ℚ (integralOperators₂ v)] (p : 0 < t) : ∃ (N : NeumannAlg ℚ) (φ : integralOperators₂ v →+* N),
    ∀ {α β : Type} [Fintype α] [Fintype β] (m : Matrix α β _), mrank (m.map φ) = lenTo (im (ofMatrix m)) v t / t := by
  have mul {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (a : Matrix α β (integralOperators₂ v)) (b : Matrix β γ (integralOperators₂ v)) : ofMatrix (a * b) = (ofMatrix a).comp (ofMatrix b) := by
    ext; simp [Matrix.mul_apply]; exact Finset.sum_comm
  have w := @isWhole_ofMatrix L _ _ _ v
  refine (exists_neumann_of_rank ℚ (r := fun _ _ _ _ m => lenTo (im (ofMatrix m)) v t / t) ⟨fun a b c => ?_, fun {α β γ δ} _ _ _ _ a b => ?_⟩ (fun α _ _ => ?_) fun a b => ?_).imp
    fun _ ⟨φ, h⟩ => ⟨φ.toRingHom, h⟩
  · grw [mul, ((w _).comp_le (w _) p.le).2, mul, ((w _).comp_le (w _) p.le).1]
  · rw [← add_div, ← lenTo_prod, im, im, im, ← prod_map, ← sheaf_prod (w a).bdl (w b).bdl]; congr 2
    refine le_antisymm ((map_mono _ (map_graph_le _ (.pair (.prod .fst .fst) (.prod .snd .snd)) (Class.prod _ (w a).bdl (w b).bdl))).trans_eq' (map_map_eq _ _ _ _ (by simp [funext_iff])))
      ((map_mono _ (map_sheaf_le (.pair (.prod .fst .fst) (.prod .snd .snd)) (w _).bdl (by simp +contextual [funext_iff]))).trans_eq' (map_map_eq _ _ _ _ (by simp [funext_iff])))
  · rw [show ofMatrix (1 : Matrix α α (integralOperators₂ v)) = 1 by ext u i; rw [ofMatrix_apply]; exact (Fintype.sum_eq_single i (by simp +contextual [Matrix.one_apply_ne'])).trans (by simp), lenTo_one p.le]; simp [p.ne']
  · have := (w a).frobenius (.of_pol .one pol_one) (w b) p.le
    simp only [Lin.Map.comp_one, Lin.Map.one_comp, lenTo_one p.le, Nat.card_eq_fintype_card] at this
    grw [← add_div, this, add_div, mul_div_cancel_right₀ _ p.ne', mul]

end

variable {x y : Op L}

theorem exists_tens (a : Bdl x.graph) (b : Bdl y.graph) (h : Indep x.graph y.graph) :
    ∃ F ≤ sheaf (asMap (x * y)).graph, F.map .fst = dom (asMap x) * dom (asMap y) ∧ F.map .snd = im (asMap x) * im (asMap y) := by
  have k : Sheaf.Apart (sheaf x.graph) (sheaf y.graph) := let ⟨S, p, q⟩ := h; ⟨S, lies_sheaf p, lies_sheaf q⟩
  have e (i : Unit ⊕ Unit) : (sheaf (x.graph.tens y.graph)).map (.pull fun _ : Unit => (i, i)) = (sheaf x.graph).map (.pull fun _ => i) * (sheaf y.graph).map (.pull fun _ => i) := by
    change _ = Lin.Sub.reindex _ (_ ⊠ _)
    rw [map_product _ (by apart), product_map _ k, sheaf_product k, sheaf_tens a b, reindex_eq_map, Lin.Sub.map_map]
    exact (map_map_eq ..).symm
  simp only [dom, im, graph_asMap]
  refine ⟨_, map_sheaf_le (X := x.graph.tens y.graph) (.pull fun i => (i, i)) (Op.graph_mul ▸ Class.relComp _ a b) fun u m => ?_, (map_map_eq ..).trans (e (.inl ())), (map_map_eq ..).trans (e (.inr ()))⟩
  simp [← graph_asMap, funext_iff, Unique.forall_iff] at m ⊢; grind

theorem apart_im (h : Indep x.graph y.graph) (f g : Mat _ Unit) : Sheaf.Apart ((sheaf (asMap x).graph).map f) ((sheaf (asMap y).graph).map g) := by
  obtain ⟨S, p, q⟩ := h
  rw [graph_asMap, graph_asMap]; exact ⟨S, Class.map _ (lies_sheaf p), Class.map _ (lies_sheaf q)⟩

theorem bdl_graph_of_mem_ints (h : x ∈ integralOperators₂ v) : Bdl x.graph := graph_asMap x ▸ h.bdl

theorem lenTo_le_norm (h : x ∈ integralOperators₂ v) (p : 0 ≤ t) : lenTo (im (asMap x)) v t ≤ ‖x‖ * t :=
  (lenTo_le_rk _ v p).trans_eq (by rw [im, Hom.map_map, sat_sheaf h.bdl, graph_asMap]; rfl)

theorem tail_im_mul (a : x ∈ integralOperators₂ v) (b : y ∈ integralOperators₂ v) (h : Indep x.graph y.graph) (p : 0 ≤ s) (q : 0 ≤ t) : tail (im (asMap (x * y))) v (s + t) ∈
    Icc (tail (im (asMap x)) v s * tail (im (asMap y)) v t) (tail (im (asMap x)) v s + tail (im (asMap y)) v t) := by
  obtain ⟨F, l, d, e⟩ := exists_tens (bdl_graph_of_mem_ints a) (bdl_graph_of_mem_ints b) h
  have z := (tail_mul (v := v) (dom _) (dom _) (apart_im h ..) le_rfl le_rfl).2
  rw [a.tail, b.tail, add_zero, ← d] at z
  rw [im.eq_1 (asMap (x * y)), ← tail_congr (fun t p => lenTo_map_eq _ l ?_) (add_nonneg p q), e]; · exact tail_mul _ _ (apart_im h ..) p q
  grw [lenTo_graph (mul_mem a b).bdl p, ← lenTo_map .fst F, lenTo_full (z.antisymm (tail_nonneg ..)) p]

theorem mem_of_tail (a : Bdl x.graph) (b : Bdl y.graph) (h : Indep x.graph y.graph) (p : 0 ≤ t) (l : tail (im (asMap x)) v t = 0) (m : tail (im (asMap (x * y))) v t = 1) : y ∈ integralOperators₂ v := by
  obtain ⟨F, k, -, e⟩ := exists_tens a b h
  rw [← graph_asMap] at b
  have z := (tail_mul (v := v) (im _) (im _) (apart_im h ..) p le_rfl).2; have := tail_dom_add_im (v := v) (t := 0) b
  grw [add_zero, ← e, ← tail_anti (map_mono _ k), ← im] at z
  exact ⟨b, le_antisymm (by rw [Nat.card_unique, Nat.cast_one] at this; linarith) (tail_nonneg ..)⟩

theorem lenTo_dom_le (a : x ∈ integralOperators₂ v) (b : Bdl y.graph) (h : Indep x.graph y.graph) (p : 0 ≤ t) (l : tail (im (asMap x)) v t = 1) :
    lenTo (dom (asMap y)) v t ≤ t * (1 - tail (dom (asMap (x * y))) v 0) := by
  obtain ⟨F, k, d, e⟩ := exists_tens (bdl_graph_of_mem_ints a) b h
  have c : Bdl (asMap (x * y)).graph := graph_asMap _ ▸ Op.graph_mul ▸ Class.relComp _ (bdl_graph_of_mem_ints a) b
  have le : lenTo (dom (asMap y)) v t ≤ lenTo (F.map .fst) v t := setIntegral_mono_on (integrableOn_sub_tail ..) (integrableOn_sub_tail ..) measurableSet_Ioc fun s m =>
    sub_le_sub_left (by simpa [d, a.tail] using (tail_mul (v := v) (dom _) (dom _) (apart_im h ..) le_rfl m.1.le).2) _
  have u : lenTo (F.map .snd) v t ≤ 0 := by grw [e, mul_le_inf, inf_le_left, Places.lenTo_le _ v p, l]; simp
  have w := lenTo_map_le .snd k v t; have := mul_le_mul_of_nonneg_left (tail_dom_add_im (v := v) (t := 0) c) p; have q := le_lenTo (im (asMap (x * y))) v p
  rw [← im, lenTo_graph c p] at w; simp only [Nat.card_unique, Nat.cast_one] at this q w
  linarith [lenTo_map (v := v) (t := t) .fst F]

end GaussianVarieties.Integral
