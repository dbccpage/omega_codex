import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Piece
import Gln.GaussianModel.RationalPoints.Scalars.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι κ : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]

namespace Piece
variable (P : Piece c U) (x : U)

abbrev ev : PartialRankEmbedding P.vars.Mov L := P.vars.ev (P.vars.lift (P.probe x))

def shift : ℝ := P.vars.ν (P.vars.lift (P.probe x)) - P.form x

abbrev defect : ℝ := P.h0 x P.lo P.hi 0 + P.h1 x P.lo P.hi 0

def raw (A : L.Sub ι) : ℝ := ht A - ht (P.ev x (P.bot : L.Sub ι)) - P.shift x * P.rk A

theorem h0_eq (X Y : L.Sub ι) (t) : P.h0 x X Y t = h0 (P.ev x X) (P.ev x Y) (P.shift x + t) := congrArg (h0 _ _) (by rw [shift]; ring)
theorem h1_eq (X Y : L.Sub ι) (t) : P.h1 x X Y t = h1 (P.ev x X) (P.ev x Y) (P.shift x + t) := congrArg (h1 _ _) (by rw [shift]; ring)
@[simp] protected theorem ht_bot : P.ht x (P.bot : L.Sub ι) = 0 := by simp [Piece.ht]

variable {P} {A X Y Y' : L.Sub ι} {s t : ℝ}

theorem Has.moving_of_has (h : P.Has X) : P.vars.Mov X := Vars.moving_of_subsheaf h.sh
theorem Has.rk_ev (h : P.Has X) (x) : rk (P.ev x X) = rk X := PartialRankEmbedding.rk_eq _ h.moving_of_has
theorem Has.ht_eq (h : P.Has X) (x) : P.ht x X = P.raw x (P.ev x X) := by simp only [Piece.ht, raw, Vars.deg, shift, Piece.rk, h.rk_ev]; ring

theorem Has.h0_sub_h1 (h : P.Has X) (h' : P.Has Y) (x t) : P.h0 x X Y t - P.h1 x X Y t = P.ht x X - P.ht x Y + t * (P.rk Y - P.rk X) := by
  simp only [Piece.h0, Piece.h1, Vars.h0_sub_h1 h.sh h'.sh, Piece.ht, Piece.rk]; ring

namespace Fin
variable (h : P.Fin X) (h' : P.Fin Y)
include h

theorem bundle_stage_eval (x) : Bdl (P.ev x X) := ((P.vars.lifts _).fin_iff h.sh h.le_ambient_pow).1 (h.fin x)

theorem ht_kfibre {Y : L.Sub κ} (h' : P.Fin Y) (f : Matrix κ ι k) (x) : P.ht x (X ⊓ Y.scalarComap f) + P.ht x (X.scalarMap₂ f ⊔ Y) ≤ P.ht x X + P.ht x Y := by
  have d := Vars.deg_fibre (P.vars.Coef.hasMap_ofMatrix f) (h.fin x) (h'.fin x)
  have e := excess_scalarMap_eq_excess_scalarComap f X Y
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂ X, exc] at e
  simp only [Lin.Map.image_ofMatrix, Lin.Map.preimage_ofMatrix] at d
  simp only [Piece.ht, Piece.rk]; linear_combination d + P.form x * e

include h'

theorem isSubbundlePair_ev_of_le (l : X ≤ Y) (x) : IsSubbundlePair (P.ev x X) (P.ev x Y) := (P.vars.lifts _).isFiniteDegreeSubquotient_eval (h.isSubbundlePair_of_fin h' l x)
theorem h0_nonneg (l : X ≤ Y) (x t) : 0 ≤ P.h0 x X Y t := GaussianFoundations.h0_nonneg (h.isSubbundlePair_ev_of_le h' l x) _
theorem h1_nonneg (l : X ≤ Y) (x t) : 0 ≤ P.h1 x X Y t := GaussianFoundations.h1_nonneg (h.isSubbundlePair_ev_of_le h' l x) _
theorem h0_mono (l : X ≤ Y) (x) : Monotone (P.h0 x X Y) := fun _ _ _ => GaussianFoundations.h0_mono (h.isSubbundlePair_ev_of_le h' l x) (by linarith)
theorem h1_anti (l : X ≤ Y) (x) : Antitone (P.h1 x X Y) := fun _ _ _ => GaussianFoundations.h1_anti (h.isSubbundlePair_ev_of_le h' l x) (by linarith)

theorem ht_sup_add_inf (x) : P.ht x (X ⊔ Y) + P.ht x (X ⊓ Y) ≤ P.ht x X + P.ht x Y := by
  simp only [Piece.ht]; linear_combination Vars.deg_super (h.fin x) (h'.fin x) + P.form x * P.rk_sup_add_inf X Y

theorem le_h0 (a : P.Fin A) (l : X ≤ A) (l' : A ≤ Y) (x t) : P.ht x X - P.ht x A + t * (P.rk A - P.rk X) ≤ P.h0 x X Y t := by
  simp only [Piece.ht, Piece.rk, Piece.h0]; linarith [Vars.le_h0 (h.isSubbundlePair_of_fin h' (l.trans l') x) (a.fin x) l l' (t - P.form x)]

theorem le_h1 (a : P.Fin A) (l : X ≤ A) (l' : A ≤ Y) (x t) : P.ht x Y - P.ht x A - t * (P.rk Y - P.rk A) ≤ P.h1 x X Y t := by
  linarith [h.le_h0 h' a l l' x t, h.h0_sub_h1 h'.1 x t]

end Fin

theorem Fin.h0_pow {X Y : L.Sub Unit} (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) (x t) : P.h0 x (X.pow ι) (Y.pow ι) t = Nat.card ι * P.h0 x X Y t := by
  have := Fintype.ofFinite ι
  have s := h.isSubbundlePair_ev_of_le h' l x
  have e (Q : L.Sub Unit) : (pi fun _ : ι => Q) = (Q.pow ι).reindex (Equiv.prodPUnit ι).symm := by ext; simp [Unique.forall_iff]; try rfl
  have a := h0_pi (fun _ : ι => s) (P.shift x + t)
  have p := h.pow.isSubbundlePair_ev_of_le (h'.pow (ι := ι)) (by gcongr) x
  rw [PHom.map_pow _ h.moving_of_has, PHom.map_pow _ h'.moving_of_has] at p
  rw [e, e, (alike_reindex _ p).h0_eq] at a
  simpa [h0_eq, h.moving_of_has, h'.moving_of_has] using a

theorem Fin.ht_pow {X : L.Sub Unit} (h : P.Fin X) (x) : P.ht x (X.pow ι) = Nat.card ι * P.ht x X := by
  rw [h.ht_eq, h.pow.ht_eq]
  simp only [raw, Piece.rk, PHom.map_pow _ h.moving_of_has, PHom.map_pow _ P.fin_lo.moving_of_has, GaussianFoundations.ht_pow (h.bundle_stage_eval x), GaussianFoundations.ht_pow (P.fin_lo.bundle_stage_eval x), rk_pow, Nat.card_unique]
  push_cast; ring

theorem Fin.h1_pow {X Y : L.Sub Unit} (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) (x t) : P.h1 x (X.pow ι) (Y.pow ι) t = Nat.card ι * P.h1 x X Y t := by
  have a := h.pow.h0_sub_h1 (h'.1.pow (ι := ι)) x t
  have b := h.h0_sub_h1 h'.1 x t
  simp only [h.h0_pow h' l, h.ht_pow, h'.ht_pow, Piece.rk, rk_pow] at a b
  linear_combination Nat.card ι * b - a

theorem defect_nonneg (P : Piece c U) (x) : 0 ≤ P.defect x := add_nonneg (P.fin_lo.h0_nonneg P.fin_hi P.lo_le_hi ..) (P.fin_lo.h1_nonneg P.fin_hi P.lo_le_hi ..)

theorem defect_pow (P : Piece c U) (x) : Nat.card ι * P.defect x = P.h0 x (P.bot : L.Sub ι) P.top 0 + P.h1 x (P.bot : L.Sub ι) P.top 0 := by
  rw [P.fin_lo.h0_pow P.fin_hi P.lo_le_hi, P.fin_lo.h1_pow P.fin_hi P.lo_le_hi, mul_add]

theorem ht_top_le (P : Piece c U) (x) : P.ht x (P.top : L.Sub ι) ≤ Nat.card ι * P.defect x := by
  linarith [P.defect_pow (ι := ι) x, P.has_bot.h0_sub_h1 (P.has_top (ι := ι)) x 0, P.ht_bot (ι := ι) x, P.fin_bot.h0_nonneg (P.fin_top (ι := ι)) P.bot_le_top x 0]

namespace Fin
variable (h : P.Fin X)
include h

theorem le_ht (x) : -(Nat.card ι * P.defect x) ≤ P.ht x X := by
  linarith [P.defect_pow (ι := ι) x, P.fin_bot.le_h0 P.fin_top h h.bot_le h.le_top x 0, P.ht_bot (ι := ι) x, P.fin_bot.h1_nonneg (P.fin_top (ι := ι)) P.bot_le_top x 0]

theorem price_pieceDegreeExcess_nonneg (x t) : 0 ≤ P.price x X t := add_nonneg (h.h0_nonneg P.fin_top h.le_top ..) (P.fin_bot.h1_nonneg h h.bot_le ..)

theorem price_pieceDegreeExcess_antitone (x) : Antitone (P.price x X) := fun _ _ l =>
  add_le_add (h.h0_mono P.fin_top h.le_top x (neg_le_neg l)) (P.fin_bot.h1_anti h h.bot_le x l)

theorem height_le_raw_add_slopeTail_add_dist {x} (a : Bdl A) (l : P.ev x P.bot ≤ A) (l' : A ≤ P.ev x P.top) (t) : P.ht x X ≤ P.raw x A + P.price x X t + t * dist (P.ev x X) A := by
  have u := h.isSubbundlePair_ev_of_le P.fin_top h.le_top x
  have d := P.fin_bot.isSubbundlePair_ev_of_le h h.bot_le x
  simp only [h.ht_eq, raw, price, h0_eq, h1_eq, dist_eq_rk, Piece.rk]
  linear_combination GaussianFoundations.le_h0 u (Bdl.sup u.1 a) le_sup_left (sup_le u.3 l') (P.shift x + -t) + GaussianFoundations.ht_sup_add_inf u.1 a +
    GaussianFoundations.le_h1 d (Bdl.inf u.1 a) (le_inf d.3 l) inf_le_left (P.shift x + t) - P.shift x * GaussianFoundations.rk_sup_add_inf (P.ev x X) A

theorem price_height_le_add_pieceDegreeExcess (h' : P.Fin Y) (x t) : P.ht x X ≤ P.ht x Y + P.price x X t + t * dist X Y := by
  rw [h'.ht_eq, ← (P.ev x).dist_eq h.moving_of_has h'.moving_of_has]
  exact h.height_le_raw_add_slopeTail_add_dist (h'.bundle_stage_eval x) (P.fin_bot.isSubbundlePair_ev_of_le h' h'.bot_le x).3 (h'.isSubbundlePair_ev_of_le P.fin_top h'.le_top x).3 t

theorem price_pieceDegreeExcess_le (h' : P.Fin Y) (x) (p : 0 ≤ t) : P.price x X t ≤ 2 * (P.ht x X - P.ht x Y + P.price x Y t + t * dist X Y) := by
  have u := h.isSubbundlePair_ev_of_le P.fin_top h.le_top x
  have d := P.fin_bot.isSubbundlePair_ev_of_le h h.bot_le x
  have key {A} (a : Bdl A) (l : P.ev x P.bot ≤ A) (l' : A ≤ P.ev x P.top) :
      P.raw x (P.ev x X) - P.raw x A - t * dist (P.ev x X) A ≤ P.ht x X - P.ht x Y + P.price x Y t + t * dist X Y := by
    linear_combination h'.height_le_raw_add_slopeTail_add_dist a l l' t + t * dist_triangle_left (P.ev x Y) A (P.ev x X) + t * (P.ev x).dist_eq h.moving_of_has h'.moving_of_has - h.ht_eq x
  rw [two_mul, price, h0_eq, h1_eq]
  refine add_le_add (h0_le u fun A a l l' => le_trans ?_ (key a (d.3.trans l) l')) (h1_le d fun A a l l' => le_trans ?_ (key a l (l'.trans u.3)))
  · simp only [raw, Piece.rk, dist_of_le l]; linarith
  · simp only [raw, Piece.rk, dist_comm _ A, dist_of_le l']; linarith

end Fin
end Piece

namespace Stage
variable (W : Stage c U)

theorem defect_nonneg (x) : 0 ≤ W.defect x := W.sum_nonneg fun _ => Piece.defect_nonneg ..
@[simp] protected theorem ht_bot (x) : W.ht x (fun j => ((W j).bot : L.Sub ι)) = 0 := by simp [Stage.ht]
theorem ht_top_le (x) : W.ht x (fun j => ((W j).top : L.Sub ι)) ≤ Nat.card ι * W.defect x := by gather_sums; exact W.sum_le fun _ => Piece.ht_top_le ..

end Stage

namespace Stages
variable {W : Stages c U I} {𝒰 : Ultrafilter I} {A X Y : W.Family ι} {x : U} {t : ℝ}

theorem Has.h0_sub_h1 (h : W.Has X) (h' : W.Has Y) (n x t) :
    (W n).h0 x (X n) (Y n) t - (W n).h1 x (X n) (Y n) t = (W n).ht x (X n) - (W n).ht x (Y n) + t * ((W n).rk (Y n) - (W n).rk (X n)) := by
  gather_sums; exact (W n).sum_congr fun j => (h.has n j).h0_sub_h1 (h'.has n j) ..

namespace Fin
variable (h : W.Fin X)
include h

theorem le_ht (n x) : -(Nat.card ι * (W n).defect x) ≤ (W n).ht x (X n) := by gather_sums; exact (W n).sum_le fun j => (h.piece n j).le_ht x

theorem ht_kfibre {Y : W.Family κ} (h' : W.Fin Y) (f : Matrix κ ι k) (n x) :
    (W n).ht x (fun j => X n j ⊓ (Y n j).scalarComap f) + (W n).ht x (fun j => (X n j).scalarMap₂ f ⊔ Y n j) ≤ (W n).ht x (X n) + (W n).ht x (Y n) := by
  gather_sums; exact (W n).sum_le fun j => (h.piece n j).ht_kfibre (h'.piece n j) f x

theorem ht_sup_add_inf (h' : W.Fin Y) (n x) :
    (W n).ht x (fun j => X n j ⊔ Y n j) + (W n).ht x (fun j => X n j ⊓ Y n j) ≤ (W n).ht x (X n) + (W n).ht x (Y n) := by
  gather_sums; exact (W n).sum_le fun j => (h.piece n j).ht_sup_add_inf (h'.piece n j) x

theorem le_h0 (h' : W.Fin Y) (a : W.Fin A) (l : X ≤ A) (l' : A ≤ Y) (n x t) :
    (W n).ht x (X n) - (W n).ht x (A n) + t * ((W n).rk (A n) - (W n).rk (X n)) ≤ (W n).h0 x (X n) (Y n) t := by
  gather_sums; exact (W n).sum_le fun j => (h.piece n j).le_h0 (h'.piece n j) (a.piece n j) (l n j) (l' n j) x t

theorem price_stageDegreeExcess_nonneg (n x t) : 0 ≤ (W n).price x (X n) t := (W n).sum_nonneg fun j => (h.piece n j).price_pieceDegreeExcess_nonneg x t
theorem price_stageDegreeExcess_antitone (n x) : Antitone ((W n).price x (X n)) := fun _ _ l => (W n).sum_le fun j => (h.piece n j).price_pieceDegreeExcess_antitone x l

theorem price_height_le_add_stageDegreeExcess (h' : W.Fin Y) (n x t) : (W n).ht x (X n) ≤ (W n).ht x (Y n) + (W n).price x (X n) t + t * (W n).dist (X n) (Y n) := by
  gather_sums; exact (W n).sum_le fun j => (h.piece n j).price_height_le_add_pieceDegreeExcess (h'.piece n j) x t

theorem price_stageDegreeExcess_le (h' : W.Fin Y) (n x) (p : 0 ≤ t) :
    (W n).price x (X n) t ≤ 2 * ((W n).ht x (X n) - (W n).ht x (Y n) + (W n).price x (Y n) t + t * (W n).dist (X n) (Y n)) := by
  gather_sums; exact (W n).sum_le fun j => (h.piece n j).price_pieceDegreeExcess_le (h'.piece n j) x p

end Fin

theorem BestOn.mono {B B' : Set U} (h : W.BestOn 𝒰 X B) (l : B' ⊆ B) : W.BestOn 𝒰 X B' := fun q p => (h q p).imp fun _ e => e.mono fun _ e x m => e x (l m)

theorem BestOn.best [FiniteDimensional ℝ U] {B : Set U} (h : W.BestOn 𝒰 X B) (m : x ∈ B) : W.Best 𝒰 X x := fun ε p => by
  obtain ⟨q, d⟩ := Form.exists_posDef U
  obtain ⟨δ, r, l⟩ := exists_pos_mul_lt p (q x)
  obtain ⟨t, e⟩ := h (δ • q) fun y n => mul_pos r (d y n)
  exact ⟨_, e.mono fun n e => (e x m).trans (by simpa [mul_comm] using l.le)⟩

end Stages
end GaussianFoundations.Points.Construction.Flat
