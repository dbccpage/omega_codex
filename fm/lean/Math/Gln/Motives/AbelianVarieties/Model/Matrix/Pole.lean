import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions
import Gln.GaussianModel.Foundations.Slopes.Morphism

noncomputable section
namespace ShtukaTheory.Theta.Mx
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Sheaf GaussianFoundations.Lin

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] [Finite α]
  {v : L.Place} {a s t : ℝ} {f f' : L.Map ι κ} {g : L.Map κ μ} {H : L.Sub ι} {B : L.Div}

def PoleAt (v : L.Place) (t : ℝ) (f : L.Map ι κ) : Prop :=
  ∃ (N V : L.Div) (n m : ℝ), HasOrder v N n ∧ HasOrder v V m ∧ n - m ≤ t ∧ f.Mor (fun _ => 0) fun _ => N - V

namespace PoleAt
theorem mono (h : PoleAt v s f) (l : s ≤ t) : PoleAt v t f := let ⟨N, V, n, m, x, y, e, k⟩ := h; ⟨N, V, n, m, x, y, e.trans l, k⟩
theorem of_mor (m : f.Mor (fun _ => 0) fun _ => B) (o : HasOrder v B t) : PoleAt v t f := ⟨B, 0, t, 0, o, .zero v, by simp, by simpa using m⟩
theorem ofMat (v : L.Place) (m : GaussianFoundations.Mat ι κ) : PoleAt v 0 (Map.ofMat m : L.Map ι κ) := of_mor (.ofMat (.const m 0)) (.zero v)
theorem bundle_graph₄ (h : PoleAt v t f) : Bdl f.graph := let ⟨_, _, _, _, _, _, _, k⟩ := h; k.bundle_graph₃

theorem exists_mor (h : PoleAt v t f) {U W : L.Div} {u w : ℝ} (hU : HasOrder v U u) (hW : HasOrder v W w) (l : t ≤ u - w) :
    ∃ N, HasOrder v N 0 ∧ f.Mor (fun _ => -(N + U)) fun _ => -W := by
  obtain ⟨N, V, n, m, x, y, e, k⟩ := h
  refine ⟨N + W - (N + W) ⊓ (V + U), ((x.add hW).sub ((x.add hW).inf (y.add hU)) inf_le_left).congr (by rw [min_eq_left (by linarith), sub_self]),
    (k.add_const _).mono (fun _ => (zero_add _).ge) fun _ => ?_⟩
  rw [← sub_nonneg]
  convert sub_nonneg.2 (inf_le_right : (N + W) ⊓ (V + U) ≤ V + U) using 1
  abel

theorem comp (k : PoleAt v t g) (h : PoleAt v s f) : PoleAt v (t + s) (g.comp f) := by
  obtain ⟨N, V, n, m, x, y, e, h⟩ := h
  obtain ⟨N', V', n', m', x', y', e', k⟩ := k
  exact ⟨N' + N, V' + V, _, _, x'.add x, y'.add y, by linarith,
    ((k.add_const (N - V)).mono (fun _ => (zero_add _).ge) fun _ => le_of_eq (by abel)).comp h⟩

theorem exists_common (h : PoleAt v t f) (k : PoleAt v t f') : ∃ (N V : L.Div) (n m : ℝ), HasOrder v N n ∧ HasOrder v V m ∧ n - m ≤ t ∧
    (f.Mor (fun _ => 0) fun _ => N - V) ∧ f'.Mor (fun _ => 0) fun _ => N - V := by
  obtain ⟨N, V, n, m, x, y, e, h⟩ := h
  obtain ⟨N', V', n', m', x', y', e', k⟩ := k
  refine ⟨(N + V') ⊔ (N' + V), V + V', _, _, (x.add y').sup (x'.add y), y.add y', sub_le_iff_le_add.2 (max_le (by linarith) (by linarith)),
    h.mono (fun _ => le_rfl) fun _ => le_sub_iff_add_le.2 (le_sup_left.trans_eq' ?_),
    k.mono (fun _ => le_rfl) fun _ => le_sub_iff_add_le.2 (le_sup_right.trans_eq' ?_)⟩ <;> abel

theorem add (h : PoleAt v t f) (k : PoleAt v t f') : PoleAt v t (f + f') := let ⟨N, V, n, m, x, y, e, h, k⟩ := h.exists_common k; ⟨N, V, n, m, x, y, e, h.add k⟩
theorem sub (h : PoleAt v t f) (k : PoleAt v t f') : PoleAt v t (f - f') := let ⟨N, V, n, m, x, y, e, h, k⟩ := h.exists_common k; ⟨N, V, n, m, x, y, e, h.sub k⟩

theorem tuple {f : α → L.Map ι κ} (h : ∀ c, PoleAt v 0 (f c)) : PoleAt v 0 (Map.tuple f) := by
  have := Fintype.ofFinite α
  choose N o m using fun c => (h c).exists_mor (.zero v) (.zero v) (by simp)
  refine of_mor (B := ∑ c, N c) (.tuple fun c => ((m c).add_const (N c)).mono (by simp) fun _ => ?_)
    ((HasOrder.sum (S := .univ) fun c _ => o c).congr (by simp))
  simpa using Finset.single_le_sum (fun c _ => (o c).1) (Finset.mem_univ c)

end PoleAt

section
omit [Places L]

theorem sheaf_graph_functional (b : Bdl f.graph) : ∀ x ∈ sheaf f.graph, (GaussianFoundations.Mat.fst : GaussianFoundations.Mat (ι ⊕ κ) ι).app x = 0 → x = 0 := by
  have : sheaf f.graph ⊓ Sub.ker .fst = ⊥ := by
    rw [← sat_eq_bot, Hom.map_inf, sat_sheaf b, Hom.map_comap, Lax.map_bot]
    refine le_bot_iff.1 fun x m => ?_
    have e := Map.mem_graph.1 m.1
    have z : (fun i => x (.inl i)) = 0 := by simpa using m.2
    rw [z, map_zero] at e
    refine Sub.mem_bot.2 (funext ?_)
    rintro (i | i); exacts [congrFun z i, (congrFun e i).symm]
  exact fun x m e => this.le ⟨m, e⟩

theorem sheaf_rel {R : L.Sub (ι ⊕ κ)} {S : L.Sub (ι ⊕ μ)} {T : L.Sub (κ ⊕ μ)} (b : Bdl T) (h : ∀ x y z, R.Rel x y → S.Rel x z → T.Rel y z)
    {x y z} (k : (sheaf R).Rel x y) (k' : (sheaf S).Rel x z) : (sheaf T).Rel y z := by
  refine le_sheaf (F := (sheaf S).relComp (sheaf R).relSymm) b ?_ (Sub.rel_relComp.2 ⟨x, Sub.rel_relSymm.2 k, k'⟩)
  rw [Hom.map_relComp, Hom.map_relSymm]
  refine Sub.rel_le_iff.2 fun y z m => ?_
  obtain ⟨x, k, k'⟩ := Sub.rel_relComp.1 m
  exact h x y z (sat_sheaf_le R (Sub.rel_relSymm.1 k)) (sat_sheaf_le S k')

theorem ideals_le_map {N : ι → L.Div} {V : κ → L.Div} (n : ∀ i, 0 ≤ N i) (w : ∀ k, 0 ≤ V k) (m : f.Mor (fun i => -N i) fun k => -V k) :
    ideals N ≤ (sheaf f.graph ⊓ (ideals V).comap .snd).map .fst := by
  have e : (sheaf f.graph ⊓ ideals (Sum.elim N V)).map .fst = ideals N := by
    refine eq_of_le (Sub.map_le_iff.2 (inf_le_right.trans ((ideals_elim N V).le.trans inf_le_left))) (by simp [m.bundle_graph₃]) (le_of_eq ?_)
    rw [height_map_eq (F := sheaf f.graph ⊓ _) fun x h => sheaf_graph_functional m.bundle_graph₃ x h.1, height_inf_ideals (by rintro (i | i); exacts [n i, w i]) m.bundle_graph₃,
      ← top_inf_eq (ideals N), ← sheaf_top, height_inf_ideals n Bdl.top, ← m.deg_eq]
    congr 2; funext p; cases p <;> rfl
  exact e.ge.trans (Sub.map_mono _ (inf_le_inf_left _ ((ideals_elim N V).le.trans inf_le_right)))

theorem exists_rel {N V : L.Div} (n : 0 ≤ N) (w : 0 ≤ V) (m : f.Mor (fun _ => -N) fun _ => -V) {x} (h : x ∈ (ideal N).pow ι) :
    ∃ y, (sheaf f.graph).Rel x y ∧ y ∈ (ideal V).pow κ := by
  simpa only [Sub.rel_inf, Sub.rel_comap_snd, ideals_const] using Sub.mem_map_fst.1 (ideals_le_map (fun _ => n) (fun _ => w) m h)

end

open Classical in
def locMap (v : L.Place) (a : ℝ) (f : L.Map ι κ) : (Loc v a).Map ι κ :=
  if h : ∃ g : (Loc v a).Map ι κ, g.graph = redAt v a f.graph then h.choose else 0

def imSheaf (f : L.Map ι κ) (H : L.Sub ι) (B : L.Div) : L.Sheaf κ :=
  (sheaf (f.graph ⊓ H.comap .fst) ⊓ ((ideal B).pow ι).comap .fst).map .snd

omit [Places L] in
theorem sat_imSheaf (b : Bdl f.graph) (h : Bdl H) (B : L.Div) : sat (imSheaf f H B) = f.image H := by
  rw [imSheaf, Hom.map_map, Hom.map_inf, sat_sheaf (Bdl.inf b (Bdl.comap h)), Hom.map_comap, Lax.map_pow, sat_ideal, Sub.pow_top, Sub.comap_top,
    inf_top_eq, inf_comm]; rfl

omit [Places L] in
theorem lies_imSheaf {T : Set Site} (o : On T f.graph) (h : On T H) (B : L.Div) : Lies T (imSheaf f H B) :=
  (Lies T).map ((Lies T).inf (lies_sheaf ((On T).inf o ((On T).comap h))) ((Lies T).comap ((Lies T).pow (lies_ideal B))))

omit [Places L] in
theorem height_imSheaf_le (m : f.Mor (fun _ => 0) fun _ => B) (n : 0 ≤ B) (h : Bdl H) : height (imSheaf f H B) ≤ ht H + rk H * ddeg B := by
  refine (height_map_le ..).trans_eq ?_
  rw [sheaf_inf m.bundle_graph₃ (Bdl.comap h), sheaf_comap _ h, inf_assoc, ← Sub.comap_inf,
    ← height_map_eq (F := sheaf f.graph ⊓ _) fun x k => sheaf_graph_functional m.bundle_graph₃ x k.1, Sub.map_inf_comap, inf_eq_right.2, height_inf_ideal n h]
  exact fun x k => Sub.mem_map_fst.2 ((exists_rel n le_rfl ((m.add_const (-B)).mono (by simp) (by simp)) k.2).imp fun _ => And.left)

omit [Places L] in
theorem imSheaf_one (h : Bdl H) (B : L.Div) : imSheaf 1 H B = sheaf H ⊓ (ideal B).pow ι := by
  have e : (1 : L.Map ι ι).graph = Sub.relOfMat 1 := by rw [← Map.ofMat_one, Map.graph_ofMat]
  have e' : sheaf (Sub.relOfMat 1 : L.Sub (ι ⊕ ι)) = Sub.relOfMat 1 := sheaf_ker _
  rw [imSheaf, e, sheaf_inf Bdl.relOfMat (Bdl.comap h), sheaf_comap _ h, inf_assoc, ← Sub.comap_inf, e', inf_comm]
  exact (Sub.relImage_relOfMat ..).trans (Sub.map_one _)

theorem locMap_eq {u : (Loc v a).Map ι κ} (h : Reduction.Reduces (redAt v a) f u) : locMap v a f = u := by
  have e : u.graph = redAt v a f.graph := Sub.rel_ext fun x y => Map.rel_graph.trans (h.rel_iff (fun _ _ => Map.rel_graph) x y).symm
  have k : ∃ g : (Loc v a).Map ι κ, g.graph = redAt v a f.graph := ⟨u, e⟩
  rw [locMap, dite_eq_left k]; exact Map.graph_injective (k.choose_spec.trans e.symm)

theorem locMap_ofMat (m : GaussianFoundations.Mat ι κ) : locMap v a (Map.ofMat m : L.Map ι κ) = Map.ofMat m := locMap_eq (.mat m)

variable (r : RegularPlace v) (p : 0 < a)
include r p

theorem imAt_smul {N : L.Div} (o : HasOrder v N 0) (F : L.Sheaf ι) : imAt v a (ideal N • F) = imAt v a F :=
  eq_of_le_of_rk_le (Lax.mono _ (smul_le_self ..)) (mul_left_cancel₀ p.ne' (by rw [r.rk_imAt p, r.rk_imAt p, o.lenTo_smul, sub_zero])).le

theorem exists_rel_redAt (h : PoleAt v (-t) f) (n : 0 ≤ t) (x) : ∃ y, (redAt v a f.graph).Rel x y ∧ y ∈ (twistAt v a t).pow κ := by
  obtain ⟨W, w⟩ := r.exists_order n
  obtain ⟨N, o, m⟩ := h.exists_mor (.zero v) w (by simp)
  rw [add_zero] at m
  have l := (imAt v a).mono (ideals_le_map (fun _ => o.1) (fun _ => w.1) m)
  rw [imAt_map, ideals_const, ideals_const, Lax.map_pow, r.imAt_ideal p o, twistAt_eq_top p le_rfl, Sub.pow_top] at l
  obtain ⟨y, k⟩ := Sub.mem_map_fst.1 (l (Sub.mem_top (x := x)))
  have k' := ((imAt v a).inf_le (sheaf f.graph) _).trans (inf_le_inf_left _ ((imAt v a).comap_le ((ideal W).pow κ) .snd))
  rw [imAt_sheaf v a m.bundle_graph₃, Lax.map_pow _ (ideal W), r.imAt_ideal p w] at k'
  exact ⟨y, by simpa only [Sub.rel_inf, Sub.rel_comap_snd] using Sub.rel_le_iff.1 k' x y k⟩

theorem graph_locMap (h : PoleAt v 0 f) : (locMap v a f).graph = redAt v a f.graph := by
  have t : (redAt v a f.graph).map .fst = ⊤ :=
    top_unique fun x _ => Sub.mem_map_fst.2 ((exists_rel_redAt r p (h.mono neg_zero.ge) le_rfl x).imp fun _ => And.left)
  have b : (redAt v a f.graph).comap .inr = ⊥ := by simpa [t] using rk_map_fst_add (redAt v a f.graph)
  have k : ∃ g : (Loc v a).Map ι κ, g.graph = redAt v a f.graph := ⟨.ofGraph _ t b, Map.graph_ofGraph ..⟩
  rw [locMap, dite_eq_left k]; exact k.choose_spec

theorem reduces_locMap (h : PoleAt v 0 f) : Reduction.Reduces (redAt v a) f (locMap v a f) :=
  ⟨f.graph, fun _ _ => Map.rel_graph, fun _ _ => graph_locMap r p h ▸ Map.rel_graph⟩

theorem redAt_graph_inf (h : PoleAt v 0 f) (X : L.Sub ι) :
    redAt v a (f.graph ⊓ X.comap .fst) = (locMap v a f).graph ⊓ (redAt v a X).comap .fst := by
  rw [((reduces_locMap r p h).keeps fun _ _ => Map.rel_graph).inf_comap (by simp), graph_locMap r p h]

theorem locMap_redAt (h : PoleAt v 0 f) (X : L.Sub ι) : (locMap v a f).image (redAt v a X) ≤ redAt v a (f.image X) :=
  Map.image_le_iff.2 fun x m => Map.mem_preimage.2 ((reduces_locMap r p h).mapsTo (fun x m => Map.mem_image.2 ⟨x, m, rfl⟩) x m)

theorem locMap_congr (h : PoleAt v 0 f) (k : PoleAt v 0 f') {X : L.Sub ι} (e : ∀ x ∈ X, f x = f' x) :
    ∀ x ∈ redAt v a X, locMap v a f x = locMap v a f' x := fun x m => by
  have := ((reduces_locMap r p h).sub (reduces_locMap r p k)).mapsTo (X := X) (Y := ⊥) (fun x m => by simp [e x m]) x m
  rwa [Lax.map_bot, Sub.mem_bot, sub_eq_zero] at this

theorem locMap_comp (k : PoleAt v 0 g) (h : PoleAt v 0 f) : locMap v a (g.comp f) = (locMap v a g).comp (locMap v a f) :=
  locMap_eq ((reduces_locMap r p k).comp (reduces_locMap r p h))
theorem locMap_add (h : PoleAt v 0 f) (k : PoleAt v 0 f') : locMap v a (f + f') = locMap v a f + locMap v a f' :=
  locMap_eq ((reduces_locMap r p h).add (reduces_locMap r p k))
theorem locMap_sub (h : PoleAt v 0 f) (k : PoleAt v 0 f') : locMap v a (f - f') = locMap v a f - locMap v a f' :=
  locMap_eq ((reduces_locMap r p h).sub (reduces_locMap r p k))

theorem locMap_tuple {f : α → L.Map ι κ} (h : ∀ c, PoleAt v 0 (f c)) : locMap v a (Map.tuple f) = Map.tuple fun c => locMap v a (f c) := by
  ext x ⟨c, k⟩
  have e : f c = (Map.ofMat (.pull (c, ·))).comp (Map.tuple f) := by ext; simp
  have := locMap_comp r p (.ofMat v (.pull (c, ·))) (.tuple h)
  rw [← e, locMap_ofMat] at this
  simp [this]

theorem locMap_eq_zero (h : PoleAt v (-a) f) : locMap v a f = 0 := Map.ext fun x => by
  obtain ⟨y, k, m⟩ := exists_rel_redAt r p h p.le x
  rw [twistAt_eq_bot p le_rfl, Sub.pow_bot, Sub.mem_bot] at m
  rw [← graph_locMap r p (h.mono (by linarith)), Map.rel_graph] at k
  exact k.trans m

theorem imAt_imSheaf (m : f.Mor (fun _ => 0) fun _ => B) (o : HasOrder v B t) (h : Bdl H) {l l' : L.Map ι ι}
    (hl : PoleAt v (-t) l) (hl' : PoleAt v t l') (e : ∀ x ∈ H, l x ∈ H ∧ l' x ∈ H ∧ l (l' x) = x) :
    imAt v a (imSheaf f H B) = (locMap v a (f.comp l)).image (redAt v a H) := by
  have q : PoleAt v 0 (f.comp l) := ((PoleAt.of_mor m o).comp hl).mono (by simp)
  have b := Bdl.inf q.bundle_graph₄ (Bdl.comap (f := .fst) h)
  rw [Map.image, Sub.relImage, inf_comm, ← redAt_graph_inf r p q, ← imAt_sheaf v a b, imSheaf, imAt_map]
  obtain ⟨N, n, k⟩ := hl.exists_mor (.zero v) o (by simp)
  obtain ⟨N', n', k'⟩ := hl'.exists_mor o (.zero v) (by simp)
  rw [add_zero] at k
  refine le_antisymm ?_ ?_
  · rw [← imAt_smul r p n', ← imAt_map, ← imAt_map]
    refine Lax.mono _ fun z hz => ?_
    obtain ⟨y, hy⟩ := Sub.mem_map_snd.1 hz
    have i := smul_le_smul_right (I := ideal N') .ideal_left inf_le_right hy
    rw [smul_comap _ .ideal_left, smul_pow_eq, ← ideal_add n'.1 o.1] at i
    obtain ⟨x, hx, -⟩ := exists_rel (add_nonneg n'.1 o.1) le_rfl k' (Sub.rel_comap_fst.1 i.1)
    refine Sub.mem_map_snd.2 ⟨x, sheaf_rel b (fun y x z u w => ?_) hx (smul_le_self _ _ hy).1⟩
    simp only [Sub.rel_inf, Sub.rel_comap_fst, Map.rel_graph, Map.comp_apply] at u w ⊢
    subst u; exact ⟨by rw [(e y w.2).2.2, w.1], (e y w.2).2.1⟩
  · rw [← imAt_smul r p n, ← imAt_map, ← imAt_map]
    refine Lax.mono _ fun z hz => ?_
    obtain ⟨x, hx⟩ := Sub.mem_map_snd.1 hz
    obtain ⟨y, hy, i⟩ := exists_rel n.1 o.1 k (Sub.rel_comap_fst.1 (Sub.pow_le_comap _ .fst (smul_le_pow _ _ hx)))
    refine Sub.mem_map_snd.2 ⟨y, sheaf_rel (Bdl.inf m.bundle_graph₃ (Bdl.comap h)) (fun x y z u w => ?_) hy (smul_le_self _ _ hx), Sub.rel_comap_fst.2 i⟩
    simp only [Sub.rel_inf, Sub.rel_comap_fst, Map.rel_graph, Map.comp_apply] at u w ⊢
    subst u; exact ⟨w.1, (e x w.2).1⟩

end ShtukaTheory.Theta.Mx
