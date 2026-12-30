import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.AbelianModel.Ranks
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.Pencil
import Mathlib.Algebra.GradedMonoid

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Subquot
open GaussianFoundations CategoryTheory Limits Cubes

variable {ι S : Type} [DecidableEq ι] [CommRing S] {D a b c : ι → ℕ} (R : Pencils ι S) {s t : S}

def Fit (a b : ι → ℕ) (s : S) : Prop := ∃ d, a + d = b ∧ s ∈ R.sec d

theorem compatible_one₂ (a) : Fit R a a 1 := ⟨0, add_zero a, R.one_mem⟩

variable {R} in
theorem Fit.add (h : Fit R a b s) (n) : Fit R (n + a) (n + b) s := let ⟨d, e, m⟩ := h; ⟨d, e ▸ add_assoc .., m⟩

variable [Fintype ι]

def monomial {a b : Deg ι} (f : a ⟶ b) : S := ∏ k, R.x k 0 ^ f.exp k 0 * R.x k 1 ^ f.exp k 1

theorem fit_monomial_degree {a b : Deg ι} (f : a ⟶ b) : Fit R a.val b.val (monomial R f) := by
  have : SetLike.GradedMonoid R.sec := { one_mem := R.one_mem, mul_mem := fun _ _ _ _ => R.mul_mem }
  refine ⟨_, ?_, SetLike.prod_mem_graded R.sec _ _ fun k _ =>
    R.mul_mem (SetLike.pow_mem_graded _ (R.x_mem k 0)) (SetLike.pow_mem_graded _ (R.x_mem k 1))⟩
  ext k; simpa [Finset.sum_add_distrib, Pi.single_apply] using f.deg k

theorem monomial_comp {a b c : Deg ι} (f : a ⟶ b) (g : b ⟶ c) : monomial R (f ≫ g) = monomial R g * monomial R f := by
  simp only [monomial, ← Finset.prod_mul_distrib, Deg.comp_exp, Pi.add_apply]
  exact Finset.prod_congr rfl fun _ _ => by ring

theorem monomial_x {k} (e : a + Pi.single k 1 = b) (i) : monomial R (Deg.x e i) = R.x k i := by
  rw [monomial, Fintype.prod_eq_single k fun j n => by simp [n]]
  fin_cases i <;> simp

variable {R} {E : Graded R.sec D}

variable (E) in
structure Pair where
  (top bot : E.Sub)
  le : bot.obj ≤ top.obj

namespace Pair

instance : Preorder (Pair E) := .lift fun p => (p.top.obj, p.bot.obj)

variable (p q : Pair E) {r : Pair E}

abbrev graded : Graded R.sec D := p.top.quot p.bot p.le

abbrev piece (a : ι → ℕ) : Obj E.L :=
  ⟨.unit, if a ≤ D then p.bot.obj a else ⊤, if a ≤ D then p.top.obj a else ⊤, by split_ifs; exacts [p.le a, le_rfl]⟩

def mul (a b : ι → ℕ) (s : S) : p.piece a ⟶ q.piece b := ofMap _ _ (E.act a b s)

variable {p q}

theorem maps (l : p ≤ q) (h : Fit R a b s) : Maps (p.piece a) (q.piece b) (E.act a b s) := by
  obtain ⟨d, e, m⟩ := h
  by_cases w : b ≤ D
  · simp only [Maps, w, le_of_add_le_left (e.trans_le w), ite_true]
    exact ⟨fun _ h => q.top.act_mem e w m (l.1 a h), fun _ h => q.bot.act_mem e w m (l.2 a h)⟩
  · simp [Maps, w]

theorem hom_ext {f g : p.piece a ⟶ q.piece b} (l : a ≤ b)
    (h : b ≤ D → ∀ x ∈ (p.piece a).top, x ∈ E.top a → ∃ y, f.graph.Rel x y ∧ g.graph.Rel x y) : f = g := by
  by_cases w : b ≤ D
  · exact Arrow.ext fun x m => h w x m (p.top.le_top a (by simpa [l.trans w] using m))
  · exact (eq_zero_iff.2 (by simp [w])).trans (eq_zero_iff.2 (by simp [w])).symm

theorem mul_one : p.mul p a a 1 = 𝟙 _ :=
  hom_ext le_rfl fun w _ m n => ⟨_, (maps le_rfl (compatible_one₂ R a)).rel m, by rw [E.act_one w n]; exact Arrow.id_rel m⟩

theorem mul_mul (l : p ≤ q) (k : q ≤ r) (h : Fit R a b t) (h' : Fit R b c s) : p.mul q a b t ≫ q.mul r b c s = p.mul r a c (s * t) := by
  obtain ⟨⟨d, e, u⟩, d', e', v⟩ := And.intro h h'
  have z : a + (d' + d) = c := by rw [← e', ← e]; abel
  refine hom_ext (z ▸ le_self_add) fun w x m n => ⟨_, comp_rel ((maps l h).rel m) ((maps k h').rel ((maps l h).1 x m)), ?_⟩
  rw [← E.act_mul e e' w v u n]
  exact (maps (l.trans k) ⟨_, z, R.mul_mem v u⟩).rel m

theorem mul_add {d} (e : a + d = b) (u : s ∈ R.sec d) (v : t ∈ R.sec d) : p.mul p a b (s + t) = p.mul p a b s + p.mul p a b t := by
  refine hom_ext (e ▸ le_self_add) fun w x m n => ⟨_, (maps le_rfl ⟨d, e, add_mem u v⟩).rel m, ?_⟩
  rw [E.act_add e w u v n]
  exact add_rel ((maps le_rfl ⟨d, e, u⟩).rel m) ((maps le_rfl ⟨d, e, v⟩).rel m)

theorem mul_eq_zero (u : s ∈ R.sec 0) (h : E.Kills 0 s) : p.mul p a a s = 0 :=
  hom_ext le_rfl fun w x m n => ⟨_, (maps le_rfl ⟨0, add_zero a, u⟩).rel m,
    Lin.Sub.rel_prod.2 ⟨m, by simpa [w] using p.bot.bot_le _ (h a (by simpa) x n)⟩⟩

variable (p) in
abbrev functor : Deg ι ⥤ Obj E.L where
  obj a := p.piece a.val
  map f := p.mul p _ _ (monomial R f)
  map_id _ := by simpa [monomial] using mul_one
  map_comp f g := by rw [monomial_comp, mul_mul le_rfl le_rfl (fit_monomial_degree R f) (fit_monomial_degree R g)]

def incl (l : p ≤ q) : p.functor ⟶ q.functor where
  app _ := p.mul q _ _ 1
  naturality _ _ f := by
    dsimp only
    rw [mul_mul le_rfl l (fit_monomial_degree R f) (compatible_one₂ ..), mul_mul l le_rfl (compatible_one₂ ..) (fit_monomial_degree R f), mul_comm]

open Classical in
variable (p) in
def act (a b : ι → ℕ) (s : S) : (tw a).obj p.functor ⟶ (tw b).obj p.functor := if h : Fit R a b s then
  ⟨fun _ => p.mul p _ _ s, fun _ _ f => (mul_mul le_rfl le_rfl (fit_monomial_degree R ((Deg.add a).map f)) (h.add _)).trans <|
    (congrArg _ (mul_comm ..)).trans (mul_mul le_rfl le_rfl (h.add _) (fit_monomial_degree R ((Deg.add b).map f))).symm⟩ else 0

theorem act_app (h : Fit R a b s) (n) : (p.act a b s).app n = p.mul p (n.val + a) (n.val + b) s := by rw [act, dite_eq_left h]

theorem incl_act (l : p ≤ q) (h : Fit R a b s) : (tw a).map (incl l) ≫ q.act a b s = p.act a b s ≫ (tw b).map (incl l) := by
  ext n
  simp only [NatTrans.comp_app, act_app h]
  exact (mul_mul l le_rfl (compatible_one₂ ..) (h.add _)).trans ((congrArg _ (mul_comm ..)).trans (mul_mul le_rfl l (h.add _) (compatible_one₂ ..)).symm)

theorem incl_incl (l : p ≤ q) (k : q ≤ r) : incl l ≫ incl k = incl (l.trans k) := by
  ext n; exact (mul_mul l k (compatible_one₂ ..) (compatible_one₂ ..)).trans (congrArg _ (one_mul _))

theorem shortExact (l : p ≤ q) (k : q ≤ r) (a : p.bot = q.bot) (b : p.top = r.bot) (c : q.top = r.top) :
    ∃ z, (ShortComplex.mk (incl l) (incl k) z).ShortExact := by
  have K {p q : Pair E} (l : p ≤ q) (n) : ker (p.mul q n n 1) = (p.piece n).top ⊓ (q.piece n).bot ∧ range (p.mul q n n 1) = (p.piece n).top ⊔ (q.piece n).bot := by
    have h : Maps (p.piece n) (q.piece n) 1 := by dsimp [Maps]; split_ifs; exacts [⟨l.1 n, l.2 n⟩, by simp]
    rw [show p.mul q n n 1 = ofMap _ _ 1 from hom_ext le_rfl fun w _ m t => ⟨_, (maps l (compatible_one₂ R n)).rel m, by rw [E.act_one w t]; exact h.rel m⟩]
    simp [h.ker_eq, h.range_eq]
  have e (n) : range (p.mul q n n 1) = ker (q.mul r n n 1) := by
    rw [(K l n).2, (K k n).1]; by_cases w : n ≤ D <;> simp [w, ← a, ← b, p.le n, show p.top.obj n ≤ q.top.obj n from l.1 n]
  have z : incl l ≫ incl k = 0 := by ext n; exact comp_eq_zero.2 (e _).le
  have s (n) : ((ShortComplex.mk _ _ z).map ((evaluation _ _).obj n)).ShortExact := by
    refine shortExact_iff.2 ⟨(K l _).1.trans (?_ : _ = (p.piece n.val).bot), e _, (K k _).2.trans (?_ : _ = (r.piece n.val).top)⟩ <;>
      by_cases w : n.val ≤ D <;> simp [w, ← a, c, p.le n.val, r.le n.val]
  exact ⟨z, .mk' ((ShortComplex.exact_iff_isZero_homology _).2 (Functor.isZero _ fun n =>
    ((ShortComplex.exact_iff_isZero_homology _).1 (s n).exact).of_iso (ShortComplex.mapHomologyIso (.mk _ _ z) ((evaluation _ _).obj n)).symm))
    ((NatTrans.mono_iff_mono_app _).2 fun n => (s n).mono_f) ((NatTrans.epi_iff_epi_app _).2 fun n => (s n).epi_g)⟩

theorem rank_eq (w : a ≤ D) : rank (p.functor.obj ⟨a⟩) = p.graded.rank a := by simp [Subquot.rank_eq, w, Graded.rank]

theorem near {η} (h : p.graded.Regular R.x η) : Near D η p.functor := fun k a b c e f w => by
  have v := le_of_add_le_left (f.trans_le w)
  have u := le_of_add_le_left (e.trans_le v)
  have M {a b} (e : a + Pi.single k 1 = b) (i) := maps (le_refl p) ⟨_, e, R.x_mem k i⟩
  have A : ran (biprod.lift (p.functor.map (Deg.x e 0)) (p.functor.map (Deg.x e 1))) = p.graded.rank a - p.graded.defect₀ (R.x k) a b := by
    simp only [monomial_x, ran_eq_ker, ker_lift, mul, (M e _).ker_eq, u, v, ite_true, ← inf_inf_distrib_left]
    rw [Graded.defect₀, excess_of_ge₂, Graded.rank, sub_sub_sub_cancel_right]
    exact fun x m => ⟨p.le a m, by simpa using ⟨p.bot.act_mem e v (R.x_mem k 0) m, p.bot.act_mem e v (R.x_mem k 1) m⟩⟩
  have B : ran (biprod.desc (p.functor.map (Deg.x f 1)) (-p.functor.map (Deg.x f 0))) = p.graded.rank c - p.graded.defect₂ (R.x k) b c := by
    have l := sup_le (range_le (p.mul p b c (R.x k 0))) (range_le (p.mul p b c (R.x k 1)))
    rw [ran_eq_range, range_desc, range_neg, sup_comm]
    simp only [monomial_x, mul, (M f _).range_eq, v, w, ite_true, ← sup_sup_distrib_right] at l ⊢
    rw [Graded.defect₂, excess_of_ge₂ l, Graded.rank, sub_sub_sub_cancel_left]
  rw [A, B, rank_eq u, rank_eq v, rank_eq w]
  linarith [h k a (by rwa [two_smul, ← add_assoc, e, f]), p.graded.defect_two (R.x_mem k) e f w, p.graded.euler_two (R.x_mem k) e f w]

end Pair

end SteinbergRankThree.Picard.Slices.Subquot
