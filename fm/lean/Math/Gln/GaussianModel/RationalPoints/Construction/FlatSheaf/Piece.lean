import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Stage
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Main
import Gln.GaussianModel.RationalPoints.Scalars.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] {I ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {k : Type} [Field k] [Module k L.M] [Scalars k L]
  [c.C.toClass.HasScalars k]

instance (V : Vars c) (x) : (V.Fin x).HasScalars k :=
  ⟨fun a => ⟨V.SubsheafClass.scalar a, V.Mov.scalar a, show Bdl (V.ev _ _) by rw [Vars.ev_rat (V.Rat.scalar a)]; exact Class.scalar _ a⟩⟩

namespace Piece
variable (P : Piece c U) {X Y : L.Sub ι}

theorem lo_le_hi : P.lo ≤ P.hi := (P.subq 0).le
theorem bot_le_top : (P.bot : L.Sub ι) ≤ P.top := pow_mono P.lo_le_hi
theorem top_le_ambient_pow : (P.top : L.Sub ι) ≤ P.vars.amb.pow ι := pow_mono (by simpa using (P.subq 0).le_ambient_pow)
theorem sh_lo : P.vars.SubsheafClass P.lo := (P.subq 0).left.1
theorem sh_hi : P.vars.SubsheafClass P.hi := (P.subq 0).right.1
theorem fin_bot : P.Fin (P.bot : L.Sub ι) := ⟨⟨Class.pow _ P.sh_lo, le_rfl, P.bot_le_top⟩, fun v => Class.pow _ (P.subq v).left⟩
theorem fin_top : P.Fin (P.top : L.Sub ι) := ⟨⟨Class.pow _ P.sh_hi, P.bot_le_top, le_rfl⟩, fun v => Class.pow _ (P.subq v).right⟩
theorem has_bot : P.Has (P.bot : L.Sub ι) := P.fin_bot.1
theorem has_top : P.Has (P.top : L.Sub ι) := P.fin_top.1
theorem fin_lo : P.Fin P.lo := by simpa using P.fin_bot (ι := Unit)
theorem fin_hi : P.Fin P.hi := by simpa using P.fin_top (ι := Unit)

theorem has_induced (h : P.vars.SubsheafClass X) : P.Has (X ⊓ P.top ⊔ P.bot) :=
  ⟨Class.sup _ (Class.inf _ h P.has_top.sh) P.has_bot.sh, le_sup_right, sup_le inf_le_right P.bot_le_top⟩

theorem fin_induced (h : ∀ v, P.vars.Fin (P.probe v) X) : P.Fin (X ⊓ P.top ⊔ P.bot) :=
  ⟨P.has_induced (h 0).1, fun v => Class.sup _ (Class.inf _ (h v) (P.fin_top.fin v)) (P.fin_bot.fin v)⟩

theorem isClosed_has : IsClosed {X : L.Sub ι | P.Has X} := by
  convert (P.vars.closed_sh ι).inter (isClosed_Icc (a := P.bot) (b := P.top)) using 1
  exact Set.ext fun _ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

variable {P}

namespace Has
theorem le_ambient_pow (h : P.Has X) : X ≤ P.vars.amb.pow ι := h.le_top.trans P.top_le_ambient_pow
theorem induced_eq (h : P.Has X) : X ⊓ P.top ⊔ P.bot = X := by rw [inf_eq_left.2 h.le_top, sup_eq_left.2 h.bot_le]
protected theorem inf (h : P.Has X) (h' : P.Has Y) : P.Has (X ⊓ Y) := ⟨Class.inf _ h.1 h'.1, le_inf h.2 h'.2, inf_le_of_left_le h.3⟩
protected theorem sup (h : P.Has X) (h' : P.Has Y) : P.Has (X ⊔ Y) := ⟨Class.sup _ h.1 h'.1, le_sup_of_le_left h.2, sup_le h.3 h'.3⟩

protected theorem piece_has_scalarMap (h : P.Has X) (f : Matrix κ ι k) : P.Has (X.scalarMap₂ f ⊔ P.bot) :=
  ⟨Class.sup _ (Class.kmap _ h.1) P.has_bot.1, le_sup_right, sup_le (scalarMap_le_iff_le_scalarComap.2 (h.3.trans (pow_le_scalarComap ..))) P.bot_le_top⟩

protected theorem piece_has_scalarComap (h : P.Has X) (f : Matrix ι κ k) : P.Has (X.scalarComap f ⊓ P.top) :=
  ⟨Class.inf _ (Class.kcomap _ h.1) P.has_top.1, le_inf ((pow_le_scalarComap ..).trans (scalarComap_mono f h.2)) P.bot_le_top, inf_le_right⟩

protected theorem map (h : P.Has X) (f : Mat ι κ) : P.Has (X.map f ⊔ P.bot) :=
  ⟨Class.sup _ (Class.map _ h.1) P.has_bot.1, le_sup_right, sup_le (map_le_iff.2 (h.3.trans (pow_le_comap ..))) P.bot_le_top⟩

protected theorem comap (h : P.Has X) (f : Mat κ ι) : P.Has (X.comap f ⊓ P.top) :=
  ⟨Class.inf _ (Class.comap _ h.1) P.has_top.1, le_inf ((pow_le_comap ..).trans (comap_mono f h.2)) P.bot_le_top, inf_le_right⟩

protected theorem prod {Y : L.Sub κ} (h : P.Has X) (h' : P.Has Y) : P.Has (X.prod Y) :=
  ⟨Class.prod _ h.1 h'.1, (pow_sum ..).trans_le (prod_le_prod.2 ⟨h.2, h'.2⟩), (prod_le_prod.2 ⟨h.3, h'.3⟩).trans (pow_sum ..).ge⟩

protected theorem pi {X : α → L.Sub ι} (h : ∀ a, P.Has (X a)) : P.Has (.pi X) :=
  ⟨Class.pi _ fun a => (h a).1, (pow_right ..).ge.trans (pi_le_pi.2 fun a => (h a).2), (pi_le_pi.2 fun a => (h a).3).trans (pow_right ..).le⟩

protected theorem pow {Q : L.Sub Unit} (h : P.Has Q) : P.Has (Q.pow ι) :=
  ⟨Class.pow _ h.1, pow_mono (by simpa using h.2), pow_mono (by simpa using h.3)⟩

protected theorem reindex (h : P.Has X) (e : ι ≃ κ) : P.Has (X.reindex e) :=
  ⟨Class.reindex _ h.1, (pow_reindex _ e).ge.trans (comap_mono _ h.2), (Lin.Sub.comap_mono _ h.3).trans (pow_reindex _ e).le⟩

end Has

namespace Fin
theorem isSubbundlePair_of_fin (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) (v : U) : P.vars.IsFiniteDegreeSubquotient (P.probe v) X Y := ⟨h.2 v, h'.2 v, l, h'.le_ambient_pow⟩
protected theorem inf (h : P.Fin X) (h' : P.Fin Y) : P.Fin (X ⊓ Y) := ⟨h.1.inf h'.1, fun v => Class.inf _ (h.2 v) (h'.2 v)⟩
protected theorem sup (h : P.Fin X) (h' : P.Fin Y) : P.Fin (X ⊔ Y) := ⟨h.1.sup h'.1, fun v => Class.sup _ (h.2 v) (h'.2 v)⟩

protected theorem piece_fin_scalarMap (h : P.Fin X) (f : Matrix κ ι k) : P.Fin (X.scalarMap₂ f ⊔ P.bot) :=
  ⟨h.1.piece_has_scalarMap f, fun v => Class.sup _ (Class.kmap _ (h.2 v)) (P.fin_bot.2 v)⟩

protected theorem piece_fin_scalarComap (h : P.Fin X) (f : Matrix ι κ k) : P.Fin (X.scalarComap f ⊓ P.top) :=
  ⟨h.1.piece_has_scalarComap f, fun v => Class.inf _ (Class.kcomap _ (h.2 v)) (P.fin_top.2 v)⟩

protected theorem map (h : P.Fin X) (f : Mat ι κ) : P.Fin (X.map f ⊔ P.bot) := ⟨h.1.map f, fun v => Class.sup _ (Class.map _ (h.2 v)) (P.fin_bot.2 v)⟩
protected theorem comap (h : P.Fin X) (f : Mat κ ι) : P.Fin (X.comap f ⊓ P.top) := ⟨h.1.comap f, fun v => Class.inf _ (Class.comap _ (h.2 v)) (P.fin_top.2 v)⟩
protected theorem prod {Y : L.Sub κ} (h : P.Fin X) (h' : P.Fin Y) : P.Fin (X.prod Y) := ⟨h.1.prod h'.1, fun v => Class.prod _ (h.2 v) (h'.2 v)⟩
protected theorem pi {X : α → L.Sub ι} (h : ∀ a, P.Fin (X a)) : P.Fin (.pi X) := ⟨.pi fun a => (h a).1, fun v => Class.pi _ fun a => (h a).2 v⟩
protected theorem pow {Q : L.Sub Unit} (h : P.Fin Q) : P.Fin (Q.pow ι) := ⟨h.1.pow, fun v => Class.pow _ (h.2 v)⟩
protected theorem reindex (h : P.Fin X) (e : ι ≃ κ) : P.Fin (X.reindex e) := ⟨h.1.reindex e, fun v => Class.reindex _ (h.2 v)⟩

end Fin

variable (P)

theorem size_nonneg : 0 ≤ P.size := sub_nonneg.2 (rk_mono P.lo_le_hi)
@[simp] theorem rk_bot : P.rk (P.bot : L.Sub ι) = 0 := sub_self _
@[simp] theorem rk_top : P.rk (P.top : L.Sub ι) = Nat.card ι * P.size := by simp [Piece.rk, size, mul_sub]
theorem excess_eq_piece_rk_sub (X Y : L.Sub ι) : exc X Y = P.rk X - P.rk (X ⊓ Y) := by simp [Piece.rk, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
theorem rk_sup_add_inf (X Y : L.Sub ι) : P.rk (X ⊔ Y) + P.rk (X ⊓ Y) = P.rk X + P.rk Y := by unfold Piece.rk; linarith [GaussianFoundations.rk_sup_add_inf X Y]
@[gcongr] theorem rk_mono (l : X ≤ Y) : P.rk X ≤ P.rk Y := sub_le_sub_right (GaussianFoundations.rk_mono l) _

variable {P}

theorem Has.rk_nonneg (h : P.Has X) : 0 ≤ P.rk X := P.rk_bot.ge.trans (P.rk_mono h.2)
theorem Has.rk_le (h : P.Has X) : P.rk X ≤ Nat.card ι * P.size := (P.rk_mono h.3).trans P.rk_top.le

theorem Has.dist_le (h : P.Has X) (h' : P.Has Y) : dist X Y ≤ Nat.card ι * P.size := by
  have a := (h.sup h').rk_le; have b := (h.inf h').rk_nonneg
  unfold Piece.rk at a b; linarith [dist_eq_rk X Y]

theorem Has.rk_exact (h : P.Has X) (f : Mat ι κ) : P.rk (X ⊓ (P.bot : L.Sub κ).comap f) + P.rk (X.map f ⊔ P.bot) = P.rk X := by
  have a := GaussianFoundations.rk_exact f X; have b := GaussianFoundations.rk_exact f (X ⊓ (P.bot : L.Sub κ).comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f _root_.bot_le)] at b
  unfold Piece.rk; linarith [GaussianFoundations.rk_sup_add_inf (X.map f) P.bot, h.2]

end Piece

namespace Stage
variable (W : Stage c U) (f g : W.J → ℝ) (t : ℝ) (X Y Y' : W.J → L.Sub ι)

@[simp] theorem sum_zero : W.sum (fun _ => 0) = 0 := by simp [sum]
theorem sum_add : W.sum (fun j => f j + g j) = W.sum f + W.sum g := by simp [sum, mul_add, Finset.sum_add_distrib]
theorem sum_sub : W.sum (fun j => f j - g j) = W.sum f - W.sum g := by simp [sum, mul_sub]
theorem sum_neg : W.sum (fun j => -f j) = -W.sum f := by simp [sum]
theorem sum_const_mul : W.sum (fun j => t * f j) = t * W.sum f := by simp [sum, Finset.mul_sum, mul_left_comm]
theorem sum_mul_const : W.sum (fun j => f j * t) = W.sum f * t := by simp [sum, Finset.sum_mul, mul_assoc]

theorem sum_sum {β : Type*} (s : Finset β) (f : β → W.J → ℝ) : W.sum (fun j => ∑ a ∈ s, f a j) = ∑ a ∈ s, W.sum (f a) := by
  simp only [sum, Finset.mul_sum]; exact Finset.sum_comm

variable {f g}

@[gcongr] theorem sum_le (h : ∀ j, f j ≤ g j) : W.sum f ≤ W.sum g := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (W.nonneg j)
theorem sum_nonneg (h : ∀ j, 0 ≤ f j) : 0 ≤ W.sum f := W.sum_zero.ge.trans (W.sum_le h)
theorem sum_congr (h : ∀ j, f j = g j) : W.sum f = W.sum g := congrArg _ (funext h)

macro "gather_sums" : tactic => `(tactic| simp only [Stage.size, Stage.rk, Stage.exc, Stage.dist, Stage.ht, Stage.h0, Stage.h1, Stage.price, Stage.defect,
  ← Stage.sum_add, ← Stage.sum_sub, ← Stage.sum_neg, ← Stage.sum_const_mul, ← Stage.sum_mul_const])

theorem size_nonneg : 0 ≤ W.size := W.sum_nonneg fun j => (W j).size_nonneg
@[simp] theorem rk_bot : W.rk (fun j => ((W j).bot : L.Sub ι)) = 0 := by simp [Stage.rk]
@[simp] theorem rk_top : W.rk (fun j => ((W j).top : L.Sub ι)) = Nat.card ι * W.size := by simp [Stage.rk, size, sum_const_mul]
theorem stage_excess_nonneg : 0 ≤ W.exc X Y := W.sum_nonneg (by simp)
theorem dist_nonneg : 0 ≤ W.dist X Y := W.sum_nonneg (by simp)
@[simp] theorem stage_excess_self : W.exc X X = 0 := by simp [Stage.exc]
@[simp] theorem dist_self : W.dist X X = 0 := by simp [Stage.dist]
theorem dist_comm : W.dist X Y = W.dist Y X := W.sum_congr fun _ => _root_.dist_comm ..
theorem dist_eq : W.dist X Y = W.exc X Y + W.exc Y X := W.sum_add ..
theorem stage_excess_le_dist : W.exc X Y ≤ W.dist X Y := W.sum_le fun _ => GaussianFoundations.excess_le_dist₂ ..
theorem stage_excess_eq_rk_sub : W.exc X Y = W.rk X - W.rk fun j => X j ⊓ Y j := by gather_sums; exact W.sum_congr fun j => (W j).excess_eq_piece_rk_sub ..
theorem stage_excess_triangle : W.exc X Y' ≤ W.exc X Y + W.exc Y Y' := by gather_sums; exact W.sum_le fun _ => GaussianFoundations.excess_triangle₄ ..
theorem dist_triangle : W.dist X Y' ≤ W.dist X Y + W.dist Y Y' := by gather_sums; exact W.sum_le fun _ => _root_.dist_triangle ..

theorem rk_sub_rk : W.rk X - W.rk Y = W.exc X Y - W.exc Y X := by
  gather_sums; exact W.sum_congr fun j => by unfold Piece.rk; linarith [excess_swap₂ (X j) (Y j)]

theorem abs_rk_sub_le : |W.rk X - W.rk Y| ≤ W.dist X Y := by
  rw [rk_sub_rk, dist_eq, abs_le]; constructor <;> linarith [W.stage_excess_nonneg X Y, W.stage_excess_nonneg Y X]

theorem rk_sup_add_inf : W.rk (fun j => X j ⊔ Y j) + W.rk (fun j => X j ⊓ Y j) = W.rk X + W.rk Y := by
  gather_sums; exact W.sum_congr fun j => (W j).rk_sup_add_inf ..

variable {X Y}

theorem rk_mono (l : X ≤ Y) : W.rk X ≤ W.rk Y := W.sum_le fun j => (W j).rk_mono (l j)
theorem stage_excess_of_le (l : X ≤ Y) : W.exc X Y = 0 := (W.sum_congr fun j => excess_eq_zero₂.2 (l j)).trans W.sum_zero
theorem stage_excess_of_ge (l : Y ≤ X) : W.exc X Y = W.rk X - W.rk Y := by rw [rk_sub_rk, W.stage_excess_of_le l, sub_zero]
theorem dist_of_le (l : X ≤ Y) : W.dist X Y = W.rk Y - W.rk X := by rw [dist_eq, W.stage_excess_of_le l, W.stage_excess_of_ge l, zero_add]
theorem rk_nonneg (h : ∀ j, (W j).Has (X j)) : 0 ≤ W.rk X := W.sum_nonneg fun j => (h j).rk_nonneg
theorem rk_le (h : ∀ j, (W j).Has (X j)) : W.rk X ≤ Nat.card ι * W.size := (W.rk_mono fun j => (h j).3).trans W.rk_top.le

theorem dist_le (h : ∀ j, (W j).Has (X j)) (h' : ∀ j, (W j).Has (Y j)) : W.dist X Y ≤ Nat.card ι * W.size := by
  gather_sums; exact W.sum_le fun j => (h j).dist_le (h' j)

end Stage

namespace Stages
variable (W : Stages c U I) {X Y : W.Family ι}

theorem has_bot : W.Has (W.bot : W.Family ι) := ⟨fun _ _ => Piece.has_bot _, fun n j => Class.pow _ (W.on_lo n j)⟩
theorem has_top : W.Has (W.top : W.Family ι) := ⟨fun _ _ => Piece.has_top _, fun n j => Class.pow _ (W.on_hi n j)⟩
theorem fin_bot : W.Fin (W.bot : W.Family ι) := ⟨W.has_bot, fun _ _ => (Piece.fin_bot _).2⟩
theorem fin_top : W.Fin (W.top : W.Family ι) := ⟨W.has_top, fun _ _ => (Piece.fin_top _).2⟩

theorem has_induced (h : ∀ n j, (W n j).vars.SubsheafClass (X n j)) (o : ∀ n j, On W.sites (X n j)) : W.Has fun n j => X n j ⊓ (W n j).top ⊔ (W n j).bot :=
  ⟨fun n j => Piece.has_induced _ (h n j), fun n j => Class.sup _ (Class.inf _ (o n j) (W.has_top.2 n j)) (W.has_bot.2 n j)⟩

theorem fin_induced (h : ∀ n j v, (W n j).vars.Fin ((W n j).probe v) (X n j)) (o : ∀ n j, On W.sites (X n j)) :
    W.Fin fun n j => X n j ⊓ (W n j).top ⊔ (W n j).bot := ⟨W.has_induced (fun n j => (h n j 0).1) o, fun n j => (Piece.fin_induced _ (h n j)).2⟩

variable {W}

namespace Has
protected theorem inf (h : W.Has X) (h' : W.Has Y) : W.Has fun n j => X n j ⊓ Y n j :=
  ⟨fun n j => (h.1 n j).inf (h'.1 n j), fun n j => Class.inf _ (h.2 n j) (h'.2 n j)⟩

protected theorem sup (h : W.Has X) (h' : W.Has Y) : W.Has fun n j => X n j ⊔ Y n j :=
  ⟨fun n j => (h.1 n j).sup (h'.1 n j), fun n j => Class.sup _ (h.2 n j) (h'.2 n j)⟩

protected theorem stages_has_scalarMap (h : W.Has X) (f : Matrix κ ι k) : W.Has fun n j => (X n j).scalarMap₂ f ⊔ (W n j).bot :=
  ⟨fun n j => (h.1 n j).piece_has_scalarMap f, fun n j => Class.sup _ (Class.kmap _ (h.2 n j)) (W.has_bot.2 n j)⟩

protected theorem stages_has_scalarComap (h : W.Has X) (f : Matrix ι κ k) : W.Has fun n j => (X n j).scalarComap f ⊓ (W n j).top :=
  ⟨fun n j => (h.1 n j).piece_has_scalarComap f, fun n j => Class.inf _ (Class.kcomap _ (h.2 n j)) (W.has_top.2 n j)⟩

protected theorem map (h : W.Has X) (f : Mat ι κ) : W.Has fun n j => (X n j).map f ⊔ (W n j).bot :=
  ⟨fun n j => (h.1 n j).map f, fun n j => Class.sup _ (Class.map _ (h.2 n j)) (W.has_bot.2 n j)⟩

protected theorem comap (h : W.Has X) (f : Mat κ ι) : W.Has fun n j => (X n j).comap f ⊓ (W n j).top :=
  ⟨fun n j => (h.1 n j).comap f, fun n j => Class.inf _ (Class.comap _ (h.2 n j)) (W.has_top.2 n j)⟩

protected theorem prod {Y : W.Family κ} (h : W.Has X) (h' : W.Has Y) : W.Has fun n j => (X n j).prod (Y n j) :=
  ⟨fun n j => (h.1 n j).prod (h'.1 n j), fun n j => Class.prod _ (h.2 n j) (h'.2 n j)⟩

protected theorem pi {X : α → W.Family ι} (h : ∀ a, W.Has (X a)) : W.Has fun n j => .pi (X · n j) :=
  ⟨fun n j => .pi fun a => (h a).1 n j, fun n j => Class.pi _ fun a => (h a).2 n j⟩

protected theorem pow {Q : W.Family Unit} (h : W.Has Q) : W.Has fun n j => (Q n j).pow ι := ⟨fun n j => (h.1 n j).pow, fun n j => Class.pow _ (h.2 n j)⟩

theorem splice {β : Type*} {X : β → W.Family ι} (h : ∀ a, W.Has (X a)) (a : I → β) : W.Has fun n => X (a n) n := ⟨fun n => (h _).1 n, fun n => (h _).2 n⟩

end Has

namespace Fin
theorem piece (h : W.Fin X) (n j) : (W n j).Fin (X n j) := ⟨h.has n j, h.fin n j⟩
theorem of (h : ∀ n j, (W n j).Fin (X n j)) (o : ∀ n j, On W.sites (X n j)) : W.Fin X := ⟨⟨fun n j => (h n j).1, o⟩, fun n j => (h n j).2⟩
protected theorem inf (h : W.Fin X) (h' : W.Fin Y) : W.Fin fun n j => X n j ⊓ Y n j := ⟨h.1.inf h'.1, fun n j => ((h.piece n j).inf (h'.piece n j)).2⟩
protected theorem sup (h : W.Fin X) (h' : W.Fin Y) : W.Fin fun n j => X n j ⊔ Y n j := ⟨h.1.sup h'.1, fun n j => ((h.piece n j).sup (h'.piece n j)).2⟩
protected theorem stages_fin_scalarMap (h : W.Fin X) (f : Matrix κ ι k) : W.Fin fun n j => (X n j).scalarMap₂ f ⊔ (W n j).bot := ⟨h.1.stages_has_scalarMap f, fun n j => ((h.piece n j).piece_fin_scalarMap f).2⟩

protected theorem stages_fin_scalarComap (h : W.Fin X) (f : Matrix ι κ k) : W.Fin fun n j => (X n j).scalarComap f ⊓ (W n j).top :=
  ⟨h.1.stages_has_scalarComap f, fun n j => ((h.piece n j).piece_fin_scalarComap f).2⟩

protected theorem map (h : W.Fin X) (f : Mat ι κ) : W.Fin fun n j => (X n j).map f ⊔ (W n j).bot := ⟨h.1.map f, fun n j => ((h.piece n j).map f).2⟩
protected theorem comap (h : W.Fin X) (f : Mat κ ι) : W.Fin fun n j => (X n j).comap f ⊓ (W n j).top := ⟨h.1.comap f, fun n j => ((h.piece n j).comap f).2⟩

protected theorem prod {Y : W.Family κ} (h : W.Fin X) (h' : W.Fin Y) : W.Fin fun n j => (X n j).prod (Y n j) :=
  ⟨h.1.prod h'.1, fun n j => ((h.piece n j).prod (h'.piece n j)).2⟩

protected theorem pi {X : α → W.Family ι} (h : ∀ a, W.Fin (X a)) : W.Fin fun n j => .pi (X · n j) :=
  ⟨.pi fun a => (h a).1, fun n j => (Piece.Fin.pi fun a => (h a).piece n j).2⟩

protected theorem pow {Q : W.Family Unit} (h : W.Fin Q) : W.Fin fun n j => (Q n j).pow ι := ⟨h.1.pow, fun n j => (h.piece n j).pow.2⟩
theorem splice {β : Type*} {X : β → W.Family ι} (h : ∀ a, W.Fin (X a)) (a : I → β) : W.Fin fun n => X (a n) n := ⟨.splice (fun a => (h a).1) a, fun n => (h _).2 n⟩

end Fin
end Stages
end GaussianFoundations.Points.Construction.Flat
