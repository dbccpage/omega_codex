import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SubquotientsAndProducts
import Gln.GaussianModel.RationalPoints.Construction.Poincare.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
open Lin.Sub Zeros Filter Topology Herm
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι κ σ U T : Type} [Finite ι] [Finite κ] [Fintype σ] [Variety k T]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] (W : FlatSheaf k U K) {x : U}
  {X X' Y Y' N N' : K.Sub ι} {c t : ℝ}

theorem h0_inf_inf_le (h : W.IsBundleQuotientAlong x X' X) (h' : W.IsBundleQuotientAlong x Y' Y) (t) : W.h0 x (X' ⊓ Y') (X ⊓ Y) t ≤ W.h0 x X' X t + W.h0 x Y' Y t := by
  simpa only [FlatSheaf.h0, (W.ev x).map_inf h.1 h'.1, (W.ev x).map_inf h.2 h'.2] using GaussianFoundations.h0_inf_inf h.ev h'.ev t

theorem h1_bot_sup_le (h : W.Fin x X) (h' : W.Fin x Y) (t) : W.h1 x ⊥ (X ⊔ Y) t ≤ W.h1 x ⊥ X t + W.h1 x ⊥ Y t := by
  simpa [FlatSheaf.h1, h, h'] using GaussianFoundations.h1_sup_sup (W.isBundleQuotientAlong_bot h).ev (W.isBundleQuotientAlong_bot h').ev t

theorem h0_le_mul_rk (h : W.IsBundleQuotientAlong x Y' Y) (z : W.h0 x Y' Y (-c) ≤ 0) (t) : W.h0 x Y' Y t ≤ max (c + t) 0 * (rk Y - rk Y') := by
  rcases le_total t (-c) with l | l
  · exact ((W.h0_mono h l).trans z).trans (mul_nonneg (le_max_right ..) (sub_nonneg.2 (rk_mono h.le)))
  · rw [max_eq_left (by linarith)]; linarith [W.h0_le_add h l]

theorem ht_direct_sum (n : W.Neutral x N) (n' : W.Neutral x N') (d : Disjoint N N') (h : W.Fin x X) (h' : W.Fin x X') (l : X ≤ N) (l' : X' ≤ N') :
    W.ht x (X ⊔ X') = W.ht x X + W.ht x X' := by
  have f := W.fin_of_neutral n
  have a := W.ht_sup_add_inf (Class.sup _ h h') f
  have b := W.ht_inf_neutral (Class.sup _ h' f) n'
  rw [sup_inf_assoc_of_le _ l, (d.symm.mono_left l').eq_bot, sup_bot_eq, sup_comm X, sup_assoc, sup_eq_right.2 l, sup_comm X' X] at a
  rw [sup_inf_assoc_of_le _ l', d.eq_bot, sup_bot_eq] at b
  linarith [W.ht_sup_le h h', W.ht_of_neutral n]

structure Capped (x : U) (c : ℝ) (Y : K.Sub ι) : Prop where
  fin : W.Fin x Y
  le : W.h0 x Y ⊤ (-c) ≤ 0

variable {W}

namespace Capped

theorem eq (h : W.Capped x c Y) (l : t ≤ -c) : W.h0 x Y ⊤ t = 0 :=
  W.h0_eq_zero (W.isBundleQuotientAlong_top h.fin) (h.le.antisymm (W.h0_nonneg (W.isBundleQuotientAlong_top h.fin) _)) l

theorem inf (h : W.Capped x c X) (h' : W.Capped x c Y) : W.Capped x c (X ⊓ Y) :=
  ⟨Class.inf _ h.1 h'.1, by simpa using (W.h0_inf_inf_le (W.isBundleQuotientAlong_top h.1) (W.isBundleQuotientAlong_top h'.1) (-c)).trans (add_nonpos h.2 h'.2)⟩

theorem comap (h : W.Capped x c Y) (f : Mat κ ι) : W.Capped x c (Y.comap f) :=
  ⟨Class.comap _ h.1, le_trans (by simpa [FlatSheaf.h0, h.1] using GaussianFoundations.h0_comap_le f (W.isBundleQuotientAlong_top h.1).ev (-c)) h.2⟩

theorem inter {Y : κ → K.Sub ι} (h : ∀ a, W.Capped x c (Y a)) : W.Capped x c (inter Y) :=
  Finset.inf_induction ⟨Class.top _, by simp⟩ (fun _ a _ b => a.inf b) fun a _ => h a

theorem left (h : W.Capped x c Y) : W.Capped x c (Y.left κ) := inter fun _ => h.comap _

theorem tens {Y : K.Sub κ} (h : W.Capped x c X) (h' : W.Capped x c Y) : W.Capped x c (X.tens Y) := h.left.inf (inter fun _ => h'.comap _)

theorem of_le (f : W.Fin x Y) (n : W.Neutral x N) (l : Y ≤ N) (p : 0 ≤ c) (h : W.h0 x Y N (-c) ≤ 0) : W.Capped x c Y :=
  have q := W.isBundleQuotientAlong_top (W.fin_of_neutral n)
  ⟨f, (W.h0_subadd ⟨f, q.1, l⟩ q _).trans (add_nonpos h (W.h0_of_nonpos q n (neg_nonpos.2 p)).le)⟩

end Capped

namespace Exact
variable [Ground k] {P : LPoint T K} (h : W.Exact x P) {u v w : Vect T}
include h

theorem subquotient_pullback_vectorBundle (A : QuotientVectorBundle T) : W.IsBundleQuotientAlong x (P A.bot) (P A.top) := ⟨h.fin.mem _, h.fin.mem _, P.mono A.bot_bundle A.top_bundle A.le⟩

theorem h0_covers {A B : QuotientVectorBundle T} {f} (c : A.Covers B f) (t) :
    W.h0 x (P A.bot) (P A.top) t = W.h0 x (P B.bot) (P B.top) t ∧ W.h1 x (P A.bot) (P A.top) t = W.h1 x (P B.bot) (P B.top) t := by
  have i := P.inter f A.top_bundle B.bot_bundle A.bot_bundle c.bot
  have a := h.ht_eq f A.top_bundle B.top_bundle c.top
  have b := h.ht_eq f A.bot_bundle B.bot_bundle c.map_bot
  rw [show P A.bot ⊓ scalarKer f = P A.top ⊓ scalarKer f by rw [i, inf_assoc, ← scalarComap_inf, inf_bot_eq]] at b
  exact W.h0_eq_of_bijective (h.subquotient_pullback_vectorBundle A) (h.subquotient_pullback_vectorBundle B) (by rw [← P.image f A.top_bundle B.top_bundle c.top, sup_eq_left]; exact (h.subquotient_pullback_vectorBundle B).le)
    i.symm (by linarith) t

def pullbackH0 (t : ℝ) : Vect T → ℝ := Vect.lift (fun A => W.h0 x (P A.bot) (P A.top) t) fun _ _ _ c => (h.h0_covers c t).1
def pullbackH1 (t : ℝ) : Vect T → ℝ := Vect.lift (fun A => W.h1 x (P A.bot) (P A.top) t) fun _ _ _ c => (h.h0_covers c t).2

theorem pullbackH0_class (A : QuotientVectorBundle T) : h.pullbackH0 t A.cls = W.h0 x (P A.bot) (P A.top) t := rfl

theorem sec_exact (e : Vect.Exact u v w) (t) : h.pullbackH0 t u ≤ h.pullbackH0 t v ∧ h.pullbackH0 t v ≤ h.pullbackH0 t u + h.pullbackH0 t w ∧ h.pullbackH1 t w ≤ h.pullbackH1 t v := by
  obtain ⟨a, b, c, l, l'⟩ := e
  have p := h.subquotient_pullback_vectorBundle ⟨b, a, l⟩; have q := h.subquotient_pullback_vectorBundle ⟨c, b, l'⟩
  exact ⟨W.h0_sub_le p q t, W.h0_subadd p q t, W.h1_quot_le p q t⟩

theorem sec_natCast_mul (t) (n : ℕ) (w : Vect T) : h.pullbackH0 t (n * w) = n * h.pullbackH0 t w ∧ h.pullbackH1 t (n * w) = n * h.pullbackH1 t w := by
  let f : Vect T →+ ℝ × ℝ := .mk' (fun w => (h.pullbackH0 t w, h.pullbackH1 t w)) <| Vect.ind fun A => Vect.ind fun B => by
    simp only [Vect.cls_add, pullbackH0, pullbackH1, Vect.lift_cls, P.apply_submoduleDirectSum_eq_prod A.top_bundle B.top_bundle, P.apply_submoduleDirectSum_eq_prod A.bot_bundle B.bot_bundle,
      W.h0_prod (h.subquotient_pullback_vectorBundle A) (h.subquotient_pullback_vectorBundle B), W.h1_prod (h.subquotient_pullback_vectorBundle A) (h.subquotient_pullback_vectorBundle B), Prod.mk_add_mk]
  simpa [f, Prod.ext_iff] using f.map_nsmul n w

theorem pullbackH0_nonpos {n : ℕ} (e : Vect.Exact u (n * v) w) (z : h.pullbackH0 t v ≤ 0) : h.pullbackH0 t u ≤ 0 :=
  (h.sec_exact e t).1.trans ((h.sec_natCast_mul ..).1.trans_le (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg z))

end Exact

variable [Ground k] {P : LPoint (σ → M k) K}

theorem Exact.pullbackH0_sub_square_nonpos (h : W.Exact x P) {N : Herm σ} (z : h.pullbackH0 t (Vect.L k N) ≤ 0) (a) (m : ℕ) : h.pullbackH0 t (Vect.L k (N - m • square a)) ≤ 0 :=
  h.pullbackH0_nonpos (n := 2) (Vect.exact_pencil N a m) z

theorem Exact.pullbackH0_add_square_nonpos (h : W.Exact x P) {N : Herm σ} {a} (z : h.pullbackH0 t (Vect.L k N) ≤ 0)
    (d : ∀ m : ℕ, h.pullbackH0 t (Vect.L k (N + m • square a)) - h.pullbackH1 t (Vect.L k (N + m • square a)) = c) : h.pullbackH0 t (Vect.L k (N + square a)) ≤ 0 := by
  have two (w) := h.sec_natCast_mul t 2 w
  push_cast at two
  have grow (r : ℕ) : 2 ^ r * h.pullbackH0 t (Vect.L k (N + square a)) ≤ h.pullbackH0 t (Vect.L k (N + (2 ^ r : ℕ) • square a)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have := (h.sec_exact (Vect.exact_pencil (N + (2 ^ r : ℕ) • square a) a (2 ^ r)) t).2.1
      rw [(two _).1, add_sub_cancel_right, add_assoc, ← add_smul, ← mul_two, ← pow_succ] at this
      rw [pow_succ (2 : ℝ)]; linarith
  by_contra! p
  obtain ⟨r, l⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const p).eventually_gt_atTop (c + 2 * h.pullbackH1 t (Vect.L k N))).exists
  linarith [grow r, d (2 ^ r), (h.sec_exact (Vect.exact_pencil N a (2 ^ r)) t).2.2, (two (Vect.L k N)).2]

end GaussianFoundations.Points.Construction.FlatSheaf
