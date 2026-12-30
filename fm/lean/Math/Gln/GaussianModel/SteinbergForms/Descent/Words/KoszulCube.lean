import Gln.GaussianModel.SteinbergForms.Descent.Words.RegularModules
import Gln.GaussianModel.SteinbergForms.Descent.WildLangton
import Gln.GaussianModel.SteinbergForms.Descent.Complexes.Basic

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Lin.Sub List Descent
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {Ω : Lin} {I M : Type} [Fintype I] [DecidableEq I] [AddCommGroup M] {F : Set (List I)} {w l f : List I} {k : I}
set_option linter.unusedSectionVars false

def pattern (l f : List I) : Set (List I) := {w | w <+ l ∧ ∀ k ∈ l, k ∉ f → k ∈ w}

theorem pattern_fixed (n : k ∉ l) (m : k ∉ f) : w ∈ pattern (k :: l) f ↔ ∃ v ∈ pattern l f, k :: v = w := by
  refine ⟨fun ⟨r, h⟩ => ?_, by rintro ⟨v, ⟨s, h⟩, rfl⟩; exact ⟨s.cons_cons _, by grind⟩⟩
  obtain s | ⟨v, rfl, s⟩ := sublist_cons_iff.1 r
  exacts [(n (s.subset (h k mem_cons_self m))).elim, ⟨v, ⟨s, by grind⟩, rfl⟩]

theorem pattern_free (n : k ∉ l) : w ∈ pattern (k :: l) (k :: f) ↔ (∃ v ∈ pattern l f, k :: v = w) ∨ w ∈ pattern l f := by
  refine ⟨fun ⟨r, h⟩ => ?_, by rintro (⟨v, ⟨s, h⟩, rfl⟩ | ⟨s, h⟩); exacts [⟨s.cons_cons _, by grind⟩, ⟨s.cons _, by grind⟩]⟩
  obtain s | ⟨v, rfl, s⟩ := sublist_cons_iff.1 r
  exacts [.inr ⟨s, by grind⟩, .inl ⟨v, ⟨s, by grind⟩, rfl⟩]

theorem convex_pattern : Convex (pattern l f) := fun _ _ _ a b r s => ⟨s.trans a.1, fun k m n => r.subset (b.2 k m n)⟩

def push {M : Type} [Zero M] (k : I) (x : List I → M) : List I → M
  | [] => 0
  | a :: w => if a = k then x w else 0

theorem del_zero : del (fun _ => (0 : M)) w = 0 := del_mem (H := ⊥) fun _ _ _ => rfl
theorem del_smul (c : ℤ) (x : List I → M) : del (fun w => c • x w) w = c • del x w := del_natural (zsmulAddGroupHom c) x

theorem del_push (x : List I → M) : del (push k x) w = x w - push k (del x) w := by
  cases w with
  | nil => simp [del, push]
  | cons a w => by_cases e : a = k <;> simp [del, push, e, del_zero]

theorem push_app {a b : Type} (f : List I → Mat a b) (v : a → M) : (push k f w).app v = push k (fun w => (f w).app v) w := by
  cases w <;> simp only [push] <;> (try split) <;> simp

theorem push_eq_zero (n : k ∉ w) (x : List I → M) : push k x w = 0 := by cases w <;> simp_all [push, eq_comm]

variable (G : Cx Ω (Finset I)) (x : I → Ω.Sub Unit)

set_option maxHeartbeats 600000 in
theorem exists_coordinates (r : f <+ l) (n : l.Nodup) : ∃ (Φ : List I → Mat (G.koszul x f).ι G.ι) (s : ℤ), (s = 1 ∨ s = -1) ∧
    (∀ w ∉ pattern l f, ∀ v : _ → Ω.M, (Φ w).app v = 0) ∧ (∀ z : List I → G.ι → Ω.M, ∃ v, ∀ w ∈ pattern l f, (Φ w).app v = z w) ∧
    (∀ (X : Ω.Sub Unit) v, (∀ w ∈ pattern l f, (Φ w).app v ∈ X.pow _) → v ∈ X.pow _) ∧
    (∀ v : _ → Ω.M, ∀ w ∈ pattern l f,
      (Φ w).app ((G.koszul x f).d.app v) = s • (del (fun w => (Φ w).app v) w + (-1 : ℤ) ^ w.length • G.d.app ((Φ w).app v))) ∧
    ∀ n S v, (∀ k ∈ l, k ∈ S → k ∈ f) → (v ∈ (G.koszul x f).sub n S ↔ ∀ w ∈ pattern l f,
      (Φ w).app v ∈ G.sub (n + w.length + f.length - l.length) ((S ∪ l.toFinset) \ w.toFinset) ∧ ∀ k ∈ w, k ∈ f → (Φ w).app v ∈ (x k).pow _) := by
  induction r with
  | slnil =>
    rw [show G.koszul x [] = G from rfl]
    exact ⟨fun w => if w = [] then 1 else 0, 1, .inl rfl, by simp +contextual [pattern, del]⟩
  | @cons f l k r ih =>
    have ⟨a, n⟩ := nodup_cons.1 n
    have b := mt (r.subset ·) a
    obtain ⟨Φ, s, e, z, o, i, d, m⟩ := ih n
    refine ⟨push k Φ, -s, by omega, ?_⟩
    simp only [pattern_fixed a b, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, push_app, del_push]
    refine ⟨by rintro (_ | ⟨j, w⟩) h v <;> simp [push]; exact fun e => z w (by simpa [e] using h) v, fun t => by simpa [push] using o fun w => t (k :: w),
      by simpa only [push, ite_true] using i,
      fun v w p => ?_, fun n S v h => (m n S v fun j p => h j (.tail _ p)).trans (forall₂_congr fun w p => ?_)⟩
    · simp only [push, ite_true, d v w p, z (k :: w) fun h => a (h.1.subset mem_cons_self), length_cons]; module
    rw [show (S ∪ (k :: l).toFinset) \ (k :: w).toFinset = (S ∪ l.toFinset) \ w.toFinset by ext; simp; grind,
      show n + (k :: w).length + f.length - (k :: l).length = n + w.length + f.length - l.length by simp; ring]
    simp [push, b]
  | @cons_cons f l k r ih =>
    have ⟨a, n⟩ := nodup_cons.1 n
    obtain ⟨Φ, s, e, z, o, i, d, m⟩ := ih n
    have b {w} (p : w ∈ pattern l f) : k ∉ w := mt (p.1.subset ·) a
    have sm {ι} [Finite ι] (X : Ω.Sub ι) (v : ι → Ω.M) : s • v ∈ X ↔ v ∈ X := by obtain rfl | rfl := e <;> simp
    rw [show G.koszul x (k :: f) = ((G.koszul x f).arrow k (x k)).cone from rfl]
    generalize G.koszul x f = E at *
    obtain ⟨Ψ, h⟩ : ∃ Ψ : List I → Mat (E.ι ⊕ E.ι) G.ι, ∀ w (v : _ → Ω.M),
        (Ψ w).app v = s • push k (fun w => (Φ w).app fun i => v (.inl i)) w + (Φ w).app fun i => v (.inr i) :=
      ⟨fun w => s • (push k Φ w).comp .fst + (Φ w).comp .snd, by simp [push_app]⟩
    have y (w) := z (k :: w) fun h => b h mem_cons_self
    have one (w) (v : _ → Ω.M) : (Ψ (k :: w)).app v = s • (Φ w).app fun i => v (.inl i) := by simp [h, push, y]
    have two {w} (p : w ∈ pattern l f) (v : _ → Ω.M) : (Ψ w).app v = (Φ w).app fun i => v (.inr i) := by simp [h, push_eq_zero (b p)]
    have all {P : List I → Prop} : (∀ w ∈ pattern (k :: l) (k :: f), P w) ↔ (∀ w ∈ pattern l f, P (k :: w)) ∧ ∀ w ∈ pattern l f, P w := by
      simp [pattern_free a, or_imp, forall_and]
    refine ⟨Ψ, s, e, fun w p v => ?_, fun t => ?_, fun X v p => ?_, fun v => all.2 ⟨fun w p => ?_, fun w p => ?_⟩, fun n S v c => ?_⟩
    · rw [pattern_free a, not_or] at p
      rw [h, z w p.2]; rcases w with _ | ⟨j, w⟩ <;> simp only [push] <;> (try split) <;> simp_all
    · obtain ⟨v, p⟩ := o fun w => s • t (k :: w)
      obtain ⟨v', q⟩ := o t
      exact ⟨Sum.elim v v', all.2 ⟨fun w c => (one ..).trans (by obtain rfl | rfl := e <;> simp [p w c]), fun w c => (two c _).trans (q w c)⟩⟩
    · obtain ⟨p, q⟩ := all.1 p
      exact mem_pow.2 (Sum.rec (mem_pow.1 (i X (fun i => v (.inl i)) fun w c => (sm _ _).1 (one w v ▸ p w c)))
        (mem_pow.1 (i X (fun i => v (.inr i)) fun w c => two c v ▸ q w c)))
    · rw [one, one]; simp only [h, del_add, del_smul, del_push]
      simp only [del, y, del_zero, fun j => z (j :: k :: w) fun h => b h (by simp), push, ite_true, Mat.pair_app, Sum.elim_inl, Mat.neg_app, Mat.comp_app,
        Mat.pull_app, map_neg, map_zsmul, d _ w p, Finset.sum_const_zero, length_cons]
      module
    · rw [two p, two p]; simp only [h, del_add, del_smul, del_push, push_eq_zero (b p)]
      simp only [Mat.pair_app, Sum.elim_inr, Mat.add_app, Mat.comp_app, Mat.pull_app, map_add, d _ w p, Cx.arrow, Mat.one_app]
      obtain rfl | rfl := e <;> module
    rw [all, Lin.Sub.mem_prod, mem_inf, m _ _ _ (by clear * - c a; grind), m _ _ _ (by clear * - c a; grind)]
    have t (v : E.ι → Ω.M) : v ∈ (x k).pow _ ↔ ∀ w ∈ pattern l f, (Φ w).app v ∈ (x k).pow _ := ⟨fun p _ _ => app_mem_pow _ p, i _ _⟩
    rw [t, ← forall₂_and]
    refine and_congr (forall₂_congr fun w p => ?_) (forall₂_congr fun w p => ?_) <;> have := b p
    · rw [show (S ∪ (k :: l).toFinset) \ (k :: w).toFinset = (S.erase k ∪ l.toFinset) \ w.toFinset by ext; simp; grind,
        show n + (k :: w).length + (k :: f).length - (k :: l).length = n + 1 + w.length + f.length - l.length by simp; ring, one]
      simp only [sm, mem_cons]; clear * - this; grind
    · rw [show (S ∪ (k :: l).toFinset) = insert k S ∪ l.toFinset by simp,
        show n + w.length + (k :: f).length - (k :: l).length = n + w.length + f.length - l.length by simp; ring, two p]
      simp only [mem_cons]; clear * - this; grind

variable [Ranked Ω] {x}

theorem homology_le_quotRank (q) (U : Finset I → Obj Ω) (a) :
    homol q U F a ≤ exc (src U (deg F a) ⊓ (diff q).preimage (nullSubspace U F)) (nullSubspace U F ⊔ (diff q).image (src U (deg F (a + 1)))) := by
  set X := src U (deg F a); set Z := X ⊓ (diff q).preimage (nullSubspace U F); set B := (diff q).image (src U (deg F (a + 1)))
  have r : exc X Z ≤ rank q U (deg F a) F :=
    (excess_congr₃ (inf_left_idem ..)).trans_le ((excess_mono₃ ((diff q).gc.le_u_l _) le_rfl).trans (Lin.Map.excess_preimage_le₄ ..))
  have s : size U (deg F a) ≤ exc X (nullSubspace U F) := excess_mono₃ le_rfl (nullSubspace_anti fun _ => And.left)
  have t : exc (nullSubspace U F ⊔ B) (nullSubspace U F) = rank q U (deg F (a + 1)) F := by simp [rank, exc, B, sup_comm]
  unfold homol; linarith [excess_triangle₄ X Z (nullSubspace U F), excess_triangle₄ Z (nullSubspace U F ⊔ B) (nullSubspace U F)]

theorem homol_le_koszul (D : Diagram Ω (Finset I)) (r : f <+ l) (n : l.Nodup) {U : Finset I → Obj Ω}
    (top : ∀ t, (U t).top = D.top tᶜ ⊓ (t ∩ f.toFinset).inf x) (rel : ∀ t, (U t).rel = D.bot tᶜ ⊓ (t ∩ f.toFinset).inf x) (a : ℕ) :
    homol 0 U (pattern l f) a ≤ (D.toTwoTermComplex.koszul x f).h (l.length - f.length - a) l.toFinsetᶜ := by
  obtain ⟨Φ, s, e, z, o, i, d, m⟩ := exists_coordinates D.toTwoTermComplex x r n
  generalize D.toTwoTermComplex.koszul x f = E at *
  change List I → Mat E.ι (Unit ⊕ Unit) at Φ
  set F := pattern l f
  have dd (v : Unit ⊕ Unit → Ω.M) : D.toTwoTermComplex.d.app v = Sum.elim (0 : Unit → Ω.M) fun _ : Unit => v (.inl ()) := by
    change (Mat.pair _ _ : Mat (Unit ⊕ Unit) (Unit ⊕ Unit)).app v = _; simp
  have mem (c : ℤ) (v) : v ∈ E.sub (l.length - f.length - c) l.toFinsetᶜ ↔ ∀ w ∈ F,
      (Φ w).app v (.inl ()) ∈ els (if w.length + 1 = c then (U w.toFinset).rel else ⊥) ∧
        (Φ w).app v (.inr ()) ∈ els (if w.length = c then (U w.toFinset).top else ⊥) := (m _ _ _ (by simp +contextual)).trans <| forall₂_congr fun w p => by
    change (Φ w).app v ∈ Lin.Sub.prod (ite ..) (ite ..) ∧ (∀ k ∈ w, k ∈ f → (Φ w).app v ∈ (x k).pow (Unit ⊕ Unit)) ↔ _
    rw [show (l.toFinsetᶜ ∪ l.toFinset) \ w.toFinset = w.toFinsetᶜ by ext; simp [em']]
    split_ifs <;> try omega
    all_goals simp only [mem_elements₄, top, rel]; simp +contextual [funext_iff, Unique.forall_iff, iff_iff_implies_and_implies]
  let Θ : Mat E.ι (Word I) := .of (fun v w => (Φ w.1).app v (.inr ())) fun g v w => Mat.app_natural ..
  have th (v : E.ι → Ω.M) : fill (Θ.app v) = fun w => (Φ w).app v (.inr ()) := funext fun w => by
    by_cases h : w.Nodup
    exacts [by simp [fill_of_nodup _ h, Θ], (fill_eq_zero _ h).trans (congrFun (z w (fun p => h (n.sublist p.1)) v) _).symm]
  have ev (y : List I → Unit ⊕ Unit → Ω.M) (w j) : del y w j = del (y · j) w := (del_natural (Pi.evalAddMonoidHom _ j) y).symm
  replace d (v : E.ι → Ω.M) (w) (p : w ∈ F) (j : Unit ⊕ Unit) : (Φ w).app (E.d.app v) j =
      s • (del (fun w => (Φ w).app v j) w + (-1 : ℤ) ^ w.length • Sum.elim (0 : Unit → Ω.M) (fun _ => (Φ w).app v (.inl ())) j) := by
    rw [← ev fun w => (Φ w).app v, ← dd]; exact congrFun (d v w p) j
  refine (homology_le_quotRank ..).trans (le_trans ?_ (excess_map_le₃ Θ ..))
  refine excess_mono₃ (fun y ⟨p, q⟩ => ?_) (map_le_iff.2 (map_le_iff.2 fun v p => ?_))
  · replace p := mem_src.1 p
    replace q (w) (c : w ∈ F) : del (fill y) w ∈ els (U w.toFinset).rel := by simpa [fill_bdry] using mem_nullSubspace.1 (mem_preimage.1 q) w c
    have b {w : List I} (h : w.length + 1 ≠ a ∨ ¬w <+ l) : del (fill y) w = 0 :=
      del_mem (H := ⊥) fun u r e => p.2 u fun c => h.elim (· (e ▸ c.2)) (· (r.trans c.1.1))
    obtain ⟨v, h⟩ := o fun w => (Sum.elim (fun _ => (-1 : ℤ) ^ a • del (fill y) w) fun _ => fill y w : Unit ⊕ Unit → _)
    have one {w} (c : w ∈ F) : (Φ w).app v (.inl ()) = (-1 : ℤ) ^ a • del (fill y) w := congrFun (h w c) _
    have two (w) : (Φ w).app v (.inr ()) = fill y w := by
      by_cases c : w ∈ F; exacts [congrFun (h w c) _, (congrFun (z w c v) _).trans (p.2 w (c ·.1)).symm]
    refine ⟨v, ⟨(mem ..).2 fun w c => ⟨?_, ?_⟩, ?_⟩, funext fun w => by simpa [two] using congrFun (th v) w⟩
    · rw [one c]; split; exacts [zsmul_mem (q w c) _, by simp [b (w := w) (.inl (by omega))]]
    · rw [two]; split; exacts [p.1 w, by simp [p.2 w fun h => by have := h.2; omega]]
    suffices E.d.app v ∈ Lin.Sub.pow _ ⊥ from Lin.Sub.mem_comap.2 (by simpa [funext_iff] using this)
    refine i _ _ fun w c => mem_pow.2 fun (j : Unit ⊕ Unit) => mem_elements₄.1 ?_
    change (Φ w).app _ j ∈ _; rw [d v w c, elements_bot₂]; refine zsmul_mem ?_ _
    rcases j with j | j
    · have := del_mem (H := ⊥) (w := w) (x := fun w => (Φ w).app v (.inl ()) - (-1 : ℤ) ^ a • del (fill y) w) fun u r _ => by
        by_cases k : u ∈ F
        · simp [one k]
        rw [b (.inr fun h => k ⟨h, fun k x y => r.subset (c.2 k x y)⟩), smul_zero, sub_zero]; exact congrFun (z u k v) _
      simpa [del_sub, del_smul, del_del] using this
    obtain rfl | k := eq_or_ne (w.length + 1) a
    exacts [by simp [two, one c, smul_smul, pow_succ, ← mul_pow], by simp [two, one c, b (.inl k)]]
  rw [sub_sub _ (a : ℤ)] at p; replace p := (mem ..).1 p
  refine Lin.Sub.mem_comap.2 (Lin.Sub.mem_comap.2 (mem_sup.2 ⟨_, mem_nullSubspace.2 fun w c => ?_, _, mem_image.2 ⟨s • Θ.app v, zsmul_mem (mem_total.2 fun w => ?_) _, rfl⟩,
    sub_add_cancel ..⟩))
  · simp only [map_sub, map_zsmul, diff_zero, Lin.Map.ofMat_apply, fill_bdry, th, Pi.sub_apply, Pi.smul_apply, d v w c, smul_add, add_sub_cancel_left]
    refine zsmul_mem (zsmul_mem ?_ _) _
    have := (p w c).1; split_ifs at this; exacts [this, bot_le (α := Ω.Sub Unit) this]
  rw [th]; by_cases c : w ∈ F
  · convert (p w c).2 using 3; exact (and_iff_right c).trans (by omega)
  · convert zero_mem (els _); exact congrFun (z w c v) _

theorem homol_const (k : k ∈ l) (n : l.Nodup) (a) : homol 0 (fun _ : Finset I => (⟨⊤, ⊥, le_top⟩ : Obj Ω)) (pattern l [‹I›]) a ≤ 0 := by
  let D : Diagram Ω (Finset I) := ⟨⊤, ⊥, 1, monotone_const, monotone_const, fun _ => le_top, one_pos⟩
  refine (homol_le_koszul (x := fun _ => ⊤) D (singleton_sublist.2 k) n (by simp [D]) (by simp [D]) a).trans_eq (excess_eq_zero₂.2 ?_)
  have e (n S T) : D.toTwoTermComplex.sub n S ≤ D.toTwoTermComplex.sub n T := le_rfl
  generalize D.toTwoTermComplex = E at e
  change (E.arrow _ ⊤).cone.cycles _ _ ≤ (E.arrow _ ⊤).cone.bounds _ _
  rintro v ⟨p, q⟩
  replace q := Lin.Sub.mem_bot.1 (Lin.Sub.mem_comap.1 q)
  refine ⟨Sum.elim (fun i => v (.inr i)) 0, Lin.Sub.mem_prod.2 ⟨⟨?_, mem_pow.2 fun _ => trivial⟩, fun_zero_mem _⟩, ?_⟩
  · rw [sub_add_cancel]; exact e _ _ _ (Lin.Sub.mem_prod.1 p).2
  ext (i | i)
  exacts [by simpa [Cx.arrow, neg_eq_iff_add_eq_zero, add_comm] using congrFun q (.inr i), by simp [Cx.arrow]]

end SteinbergForms.ModuleWords
