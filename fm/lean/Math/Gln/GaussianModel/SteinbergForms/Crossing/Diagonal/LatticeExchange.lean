import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.NearlyIsomorphicLattices

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Filter
open Finset hiding mem_image mem_preimage
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι] {e E F : ℝ × ℝ} {Z A A' C : K.Sub Unit} {u v : SideOperator K}
set_option linter.unusedSectionVars false

def agree (Z A C : K.Sub Unit) (u v : SideOperator K) : K.Sub (Unit ⊕ Unit) := A.prod C ⊓ (u.copair (-v)).preimage Z

@[simp] theorem rel_agree {x y} : (agree Z A C u v).Rel x y ↔ (x ∈ A ∧ y ∈ C) ∧ u x - v y ∈ Z := by simp [agree, Lin.Sub.Rel, sub_eq_add_neg]

theorem image_prod_le {L : Lin} {u v : SideOperator L} {T S : L.Sub (Unit ⊕ Unit)} : (u.prod v).image T ≤ S ↔ ∀ x y, T.Rel x y → S.Rel (u x) (v y) := by
  rw [image_le_iff, rel_le_iff]; simp [Lin.Sub.Rel]

theorem near_agree (l : ∀ x ∈ A, u x ∈ A') (h : Near e (sub A') (sub (v.image C ⊔ Z))) : Near e (sub A) ((sub (agree Z A C u v)).relPreimage (sub C)) := by
  refine ((h.approxInclusion_preact u).inf (sub A)).mono ?_ ?_ <;> simp only [preact_sub, ← Hom.map_inf, ← Hom.map_relPreimage, sub_le_sub_iff_le] <;> intro x m
  · simp [m, l]
  obtain ⟨m, _, ⟨y, k, rfl⟩, z, r, q⟩ := by simpa only [Lin.Sub.mem_inf, mem_preimage, Lin.Sub.mem_sup, mem_image] using m
  exact mem_relPreimage.2 ⟨y, k, by simp [m, k, r, ← q]⟩

theorem eventually_near {M Y : K.Mod Unit} (w : M ≲ ball 0) (l : span M ≤ span Y) (p : 0 ≤ e.1) (q : 0 < e.2) : ∀ᶠ t in atTop, Near e (twist t M) Y := by
  have h := Lifting.tendsto_len_twist (inf_le_left : M ⊓ Y ≤ M) w
  rw [Hom.map_inf, inf_eq_left.2 l] at h
  filter_upwards [h.eventually_const_lt (sub_lt_self _ q), eventually_gt_atTop 0] with t h z
  obtain ⟨X, -, k, r⟩ := exists_generators (twist t M) (M ⊓ Y)
  refine ⟨p, span X, le_of_mul_le_mul_left ?_ z, by grw [twist_le _ p, k, inf_le_right, ← span_le_iff.1 le_rfl]⟩
  rw [r]; linarith [le_len_sup_twist M (M ⊓ Y) z.le, size_eq (θ := t) (inf_le_left : M ⊓ Y ≤ M), len_twist_self M z.le, (lt_div_iff₀ z).1 h]

abbrev Deg := Fin 2 → ℕ

abbrev Spot := Deg × ℕ

variable (K) in
structure Board where
  (w z : Spot → Spot → K.Sub Unit)
  le (p q) : z p q ≤ w p q

namespace Board
variable (B : Board K) {N : Deg}

abbrev swap : Board K := ⟨fun p q => B.w q p, fun p q => B.z q p, fun _ _ => B.le _ _⟩

structure Moves (u : SideOperator K) (p q : Spot) : Prop where
  w {r x} : x ∈ B.w p r → u x ∈ B.w q r
  z {r x} : x ∈ B.z p r → u x ∈ B.z q r

def plain (t : ℝ) (a b : Deg) : K.Mod Unit := twist t (lat (B.w (a, 0) (b, 0))) ⊔ sub (B.z (a, 0) (b, 0))

def slide (c c' : SideOperator K) (f f' : ι → SideOperator K) (a b : Deg) : K.Sub (Unit ⊕ Unit) := (B.z (a + b, 0) 0).prod (B.z (a, 0) (b, 0)) ⊔
  univ.sup fun i => ((f i).prod (f' i)).image (agree (B.z (a, 0) 0) (B.w (a, 1) 0) (B.w (a, 0) (0, 1)) c c')

variable (e E N) in
structure LeftSideLatticeData where
  M : Spot → K.Mod Unit
  L : Deg → Set (SideOperator K)
  L' : Deg → Set (SideOperator K)
  I : K.Mod Unit
  le (p) : M p ≤ lat (B.w p 0)
  isometry (p q) (t : ℝ) : M p ⊓ twist t (M q) ≤ twist t (M p)
  le_L {d u} : u ∈ L d → u ∈ L' d
  ops {d u} : u ∈ L' d → u.act (ball 0) ≤ ball 0 ∧ ∀ a t, B.Moves u (a, t) (a + d, t) ∧ u.act (M (a, t)) ≤ M (a + d, t)
  start : Near e (lat (B.w 0 0) ⊔ sub (B.z 0 0)) I
  full {c} : c ≤ N + N → Near E (sub (B.w (c, 0) 0) ⊓ I) (M (c, 0) ⊔ sub (B.z (c, 0) 0))
  free {c} : c ≤ N + N → Near E (M (c, 0) ⊓ sub (B.z (c, 0) 0)) ⊥
  count {a b} : a ≤ N → b ≤ N → exc (B.w (a, 0) (b, 0)) (B.z (a, 0) (b, 0)) ≤ freeRk (M (a + b, 0)) + E.2

namespace LeftSideLatticeData
variable {B} (W : B.LeftSideLatticeData e E N) (W' : B.swap.LeftSideLatticeData e E N) {a b d : Deg}

structure Half (b : Deg) (c : SideOperator K) (f : ι → SideOperator K) : Prop where
  int : c.act (ball 0) ≤ ball 0
  den (a t) : B.Moves c (a, t + 1) (a, t)
  num (i a t) : B.Moves (f i) (a, t + 1) (a + b, t)
  keeps (i) : (f i).act W.I ≤ W.I
  div (t) : Near e (sub (B.w (0, t) 0) ⊓ c.submodulePreimage W.I) W.I
  onto {t s} : t ≤ 1 → s ≤ 1 → Near e (sub (B.w (0, t) (0, s))) (sub (c.image (B.w (0, t + 1) (0, s)) ⊔ B.z (0, t) (0, s)))
  gen {a t} : a ≤ N → t ≤ 1 → Near e (W.M (a + b, t)) (univ.sup fun i => (f i).act (W.M (a, t + 1)))

structure Row (ι : Type) [Fintype ι] (W : B.LeftSideLatticeData e E N) (W' : B.swap.LeftSideLatticeData e E N) (b : Deg) where
  c : SideOperator K
  c' : SideOperator K
  f : ι → SideOperator K
  f' : ι → SideOperator K
  all : Set (SideOperator K)
  mem : c ∈ all ∧ c' ∈ all ∧ ∀ i, f i ∈ all ∧ f' i ∈ all
  left : W.Half b c f
  right : W'.Half b c' f'
  comm {d : Deg} {u v : SideOperator K} : u ∈ W.L' d → v ∈ all → ∀ x, u (v x) = v (u x)
  fn {a : Deg} : a ≤ N → Near E ((sub (B.slide c c' f f' a b)).relImage ⊥) (sub (B.z (a, 0) (b, 0)))
  inj {a : Deg} : a ≤ N → Near E ((sub (B.slide c c' f f' a b)).relPreimage ⊥) (sub (B.z (a + b, 0) 0))

theorem keeps_plain (m : u ∈ W.L' d) (t a b) : u.act (B.plain t a b) ≤ B.plain t (a + d) b := by
  obtain ⟨i, h⟩ := W.ops m
  rw [plain, act_sup, act_twist, act_sub]
  refine sup_le_sup (twist_le_twist le_rfl (le_lat_iff.2 ⟨?_, by grw [lat_le_ball, i]⟩)) (sub_le_sub_iff_le.2 (image_le_iff.2 fun _ x => mem_preimage.2 ((h a 0).1.z x)))
  simpa using image_le_iff.2 fun _ x => mem_preimage.2 ((h a 0).1.w x)

namespace Row
variable {W W'} (ρ : Row ι W W' b)

abbrev rel (a : Deg) := B.slide ρ.c ρ.c' ρ.f ρ.f' a b

theorem rel_of {x y} (i) (p : x ∈ B.w (a, 1) 0) (q : y ∈ B.w (a, 0) (0, 1)) (h : ρ.c x - ρ.c' y ∈ B.z (a, 0) 0) : (ρ.rel a).Rel (ρ.f i x) (ρ.f' i y) :=
  image_prod_le.1 (le_sup_of_le_right (Finset.le_sup_of_le (mem_univ i) le_rfl)) x y (rel_agree.2 ⟨⟨p, q⟩, h⟩)

theorem rel_le (a) : ρ.rel a ≤ (B.w (a + b, 0) 0).prod (B.w (a, 0) (b, 0)) :=
  sup_le (rel_le_iff.2 fun _ _ h => rel_prod.2 ((rel_prod.1 h).imp (B.le _ _ ·) (B.le _ _ ·))) <| Finset.sup_le fun i _ => image_prod_le.2 fun _ _ h =>
    rel_prod.2 ((rel_agree.1 h).1.imp (ρ.left.num i a 0).w (zero_add b ▸ ρ.right.num i 0 0 :).w)

theorem le_rel (a) : (sub (B.z (a + b, 0) 0)).prod (sub (B.z (a, 0) (b, 0))) ≤ sub (ρ.rel a) := by
  simpa using sub_le_sub_iff_le.2 (show Lin.Sub.prod _ _ ≤ ρ.rel a from le_sup_left)

theorem keeps_rel (m : u ∈ W.L' d) (a) : (u.prod u).act (sub (ρ.rel a)) ≤ sub (ρ.rel (a + d)) := by
  have h a t := ((W.ops m).2 a t).1
  rw [act_sub, sub_le_sub_iff_le, image_le_iff]
  refine sup_le (image_le_iff.1 (le_sup_of_le_left (image_prod_le.2 fun _ _ r => rel_prod.2 ((rel_prod.1 r).imp (add_right_comm a b d ▸ h (a + b) 0).z (h ..).z))))
    (Finset.sup_le fun i _ => image_prod_le.2 fun x y r => ?_)
  obtain ⟨⟨p, q⟩, r⟩ := rel_agree.1 r
  have := ρ.rel_of i ((h ..).w p) ((h ..).w q) (by simpa only [map_sub, ρ.comm m ρ.mem.1, ρ.comm m ρ.mem.2.1] using (h ..).z r)
  simpa [Lin.Sub.Rel, ρ.comm m (ρ.mem.2.2 i).1, ρ.comm m (ρ.mem.2.2 i).2] using this

def lattice (a : Deg) : K.Mod Unit := (sub (ρ.rel a)).relImage (W.M (a + b, 0))

theorem le_lattice (a) : sub (B.z (a, 0) (b, 0)) ≤ ρ.lattice a := fun _ m => mem_relImage.2 ⟨0, zero_mem _, ρ.le_rel a (rel_prod.2 ⟨zero_mem _, m⟩)⟩

theorem keeps_lattice (m : u ∈ W.L' d) (a) : u.act (ρ.lattice a) ≤ ρ.lattice (a + d) := act_le_iff.2 fun _ h => let ⟨x, k, r⟩ := mem_relImage.1 h
  (mem_preact _).2 (mem_relImage.2 ⟨_, add_right_comm a b d ▸ ((W.ops m).2 ..).2 ((mem_act _).2 ⟨x, k, rfl⟩),
    image_prod_le.1 (by simpa only [Lin.Map.act, Hom.onMap_prod] using ρ.keeps_rel m a) _ _ r⟩)

variable (σ : Row ι W' W a) (comm : ∀ u ∈ ρ.all, ∀ v ∈ σ.all, ∀ x, u (v x) = v (u x))

include comm in
theorem near_entry (i j) : Near ((5 : ℝ) • e) ((ρ.f j).act ((σ.f' i).act (W.M (0, 2))))
    ((sub (ρ.rel a)).relPreimage ((sub (σ.rel b)).relImage W'.I)) := by
  have total := (near_agree (fun _ => (ρ.left.den 0 1).w (r := 0)) (ρ.right.onto zero_le_one le_rfl)).trans
    ((near_agree (fun _ => (σ.right.den 0 0).w (r := (0, 1))) (σ.left.onto le_rfl zero_le_one)).relPreimage _)
  rw [← relPreimage_relComp, ← Hom.map_relComp] at total
  set T : K.Sub (Unit ⊕ Unit) := relComp (κ := Unit) _ _
  have t {x z} (h : T.Rel x z) := (rel_relComp.1 h).imp fun _ => And.imp rel_agree.1 rel_agree.1
  have img : (((ρ.f j).comp (σ.f' i)).prod ((σ.f i).comp (ρ.f' j))).image T ≤ (σ.rel b).relSymm.relComp (ρ.rel a) := image_prod_le.2 fun x z h => by
    obtain ⟨y, ⟨⟨p, q⟩, r⟩, ⟨-, s⟩, k⟩ := t h
    have l t := zero_add a ▸ σ.right.num i 0 t; have m t := zero_add b ▸ ρ.right.num j 0 t
    simp only [Lin.Map.comp_apply]
    refine rel_relComp.2 ⟨_, ρ.rel_of j ((l _).w p) ((l _).w q) ?_, ?_⟩
    · simpa only [map_sub, comm _ ρ.mem.1 _ (σ.mem.2.2 i).2, comm _ ρ.mem.2.1 _ (σ.mem.2.2 i).2] using! (l _).z r
    rw [rel_relSymm, comm _ (ρ.mem.2.2 j).2 _ (σ.mem.2.2 i).2]
    exact σ.rel_of i ((m _).w s) ((m _).w q) (by
      simpa only [map_sub, neg_sub, comm _ (ρ.mem.2.2 j).2 _ σ.mem.1, comm _ (ρ.mem.2.2 j).2 _ σ.mem.2.1] using! (m _).z (neg_mem k))
  have le : T ≤ agree (B.z 0 0) ⊤ (B.w 0 (0, 2)) (σ.c'.comp ρ.c) (ρ.c'.comp σ.c) := rel_le_iff.2 fun x z h => by
    obtain ⟨y, ⟨-, r⟩, ⟨-, s⟩, k⟩ := t h
    exact rel_agree.2 ⟨⟨by simp, s⟩, by simpa [comm _ ρ.mem.2.1 _ σ.mem.2.1] using! add_mem ((σ.right.den 0 0).z r) ((ρ.right.den 0 0).z k)⟩
  clear t; clear_value T
  have int := (((((W'.start.approxInclusion_preact ρ.c').inf _).trans (ρ.right.div 1)).approxInclusion_preact σ.c).inf _).trans (σ.left.div 2)
  replace int := int.left (X' := (sub T).relImage (W.M (0, 2))) fun z h => by
    obtain ⟨x, m, r⟩ := mem_relImage.1 h
    have k := sub_le_sub_iff_le.2 le r
    simp only [agree, Hom.map_inf, sub.map_prod, ← preact_sub, Lin.Sub.mem_inf, mem_preact] at k ⊢
    have up {o : SideOperator K} {A C x} (h : ∀ {x}, x ∈ A → o x ∈ C) (m : x ∈ (sub A : K.Mod Unit)) : sub.onMap o x ∈ sub C :=
      (mem_preact _).1 (preact_sub o C ▸ sub_le_sub_iff_le.2 (fun _ m => mem_preimage.2 (h m)) m)
    have s := (rel_prod.1 k.1).2
    refine ⟨s, up (σ.left.den 0 1).w s, Lin.Sub.mem_sup.2 ⟨_, Lin.Sub.mem_inf.2 ⟨up (σ.right.den 0 0).w (up (ρ.left.den 0 1).w (lat_le_sub _ (W.le _ m))),
      σ.right.int ((mem_act _).2 ⟨_, ρ.left.int ((mem_act _).2 ⟨_, lat_le_ball _ (W.le _ m), rfl⟩), rfl⟩)⟩, _, neg_mem k.2, by simp⟩⟩
  refine (((((total.inf (W.M (0, 2))).mono (le_inf le_rfl ((W.le _).trans (lat_le_sub _))) fun x h => ?_).trans (int.relPreimage (sub T))).act _).act _).right ?_ |>.weaken
  · obtain ⟨m, z, -, r⟩ := by simpa only [Lin.Sub.mem_inf, mem_relPreimage] using h
    exact mem_relPreimage.2 ⟨z, mem_relImage.2 ⟨x, m, r⟩, r⟩
  rw [← act_comp, ← relPreimage_relSymm (R := sub (σ.rel b)), ← relPreimage_relComp, ← Hom.map_relSymm, ← Hom.map_relComp]
  rw [← sub_le_sub_iff_le, ← act_sub, Lin.Map.act, Hom.onMap_prod, image_prod_le] at img
  have keep : ((σ.f i).comp (ρ.f' j)).act W'.I ≤ W'.I := by grw [act_comp, ρ.right.keeps, σ.left.keeps]
  exact act_le_iff.2 fun x h => let ⟨z, m, r⟩ := mem_relPreimage.1 h; (mem_preact _).2 (mem_relPreimage.2 ⟨_, keep ((mem_act _).2 ⟨z, m, rfl⟩), img _ _ r⟩)

include comm in
theorem near_lattice (p : a ≤ N) (q : b ≤ N) (small : e + (Fintype.card ι : ℝ) • (e + (Fintype.card ι : ℝ) • (5 : ℝ) • e) ≤ E) :
    Near (E + E) (W.M (a + b, 0)) ((sub (ρ.rel a)).relPreimage (σ.lattice b)) := by
  have one (j) := ((zero_add a ▸ σ.right.gen (a := 0) zero_le le_rfl :).trans (.finsetSup fun i =>
    ((ρ.near_entry σ comm i j).approxInclusion_preact (ρ.f j)).left (act_le_iff.1 le_rfl))).act (ρ.f j) |>.right (act_le_iff.2 le_rfl)
  refine (((ρ.left.gen p zero_le_one).trans (.finsetSup one)).weaken small).trans ((((W'.full (add_le_add q p)).relImage (sub (σ.rel b))).mono ?_ ?_).relPreimage _) <;>
    intro y h <;> obtain ⟨x, m, r⟩ := mem_relImage.1 h
  · exact mem_relImage.2 ⟨x, Lin.Sub.mem_inf.2 ⟨(rel_prod.1 ((sub_le_sub_iff_le.2 (σ.rel_le b)).trans_eq (sub.map_prod ..) r)).1, m⟩, r⟩
  obtain ⟨x, k, z, l, rfl⟩ := Lin.Sub.mem_sup.1 m
  exact mem_relImage.2 ⟨x, k, by simpa only [add_sub_cancel_right, sub_zero] using r.sub (σ.le_rel b (rel_prod.2 ⟨l, zero_mem _⟩))⟩

variable {X : K.Mod Unit} (p : a ≤ N) (h : Near F (W.M (a + b, 0)) ((sub (ρ.rel a)).relPreimage X))
include p h

theorem near_of (l : sub (B.z (a, 0) (b, 0)) ≤ X) : Near (F + E) (ρ.lattice a) X := (h.relImage _).trans <| (((ρ.fn p).right l).absorb le_rfl).left fun y m => by
  obtain ⟨x, k, r⟩ := mem_relImage.1 m; obtain ⟨z, k, s⟩ := mem_relPreimage.1 k
  exact Lin.Sub.mem_sup.2 ⟨_, mem_relImage.2 ⟨_, by simp, r.sub s⟩, z, k, by simp⟩

theorem joins (q : b ≤ N) (k : Near F X (ρ.lattice a)) (c : core X = B.z (a, 0) (b, 0)) (l : E + E ≤ F) :
    Joins F (B.z (a, 0) (b, 0)) (W.M (a + b, 0)) X (sub (ρ.rel a) ⊓ (W.M (a + b, 0)).prod X) :=
  ⟨inf_le_right, (h.inf _).mono (le_inf le_rfl le_rfl) fun _ => by simp only [mem_map_fst, rel_inf, rel_prod, Lin.Sub.mem_inf, mem_relPreimage]; grind,
    (k.inf _).mono (le_inf le_rfl le_rfl) fun _ => by simp only [lattice, mem_map_snd, rel_inf, rel_prod, Lin.Sub.mem_inf, mem_relImage]; grind,
    ((ρ.fn p).left (relImage_mono inf_le_left le_rfl)).weaken (l.trans' (le_add_of_nonneg_left (ρ.fn p).pos)),
    ((((ρ.inj p).inf _).trans (W.free (add_le_add p q))).left fun _ => by simp only [rel_inf, rel_prod, Lin.Sub.mem_inf, mem_relPreimage]; grind).weaken l,
    fun _ m => mem_relImage.2 ⟨0, zero_mem _, rel_inf.2 ⟨ρ.le_rel a (rel_prod.2 ⟨zero_mem _, m⟩), rel_prod.2 ⟨zero_mem _, le_core_iff.1 c.ge m⟩⟩⟩, c.le⟩

end Row
end LeftSideLatticeData
end Board
end SteinbergForms.Crossing.Diagonal
