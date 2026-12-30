import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Limit
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Heights

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] (k : Type) [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]

structure Piece.Iso (P P' : Piece c U) (S : Set Site) where
  up {ι : Type} [Finite ι] : L.Sub ι → L.Sub ι
  has {ι : Type} [Finite ι] {X : L.Sub ι} : P.Has X → P'.Has (up X)
  surjective {ι : Type} [Finite ι] {Y : L.Sub ι} : P'.Has Y → ∃ X, P.Has X ∧ up X = Y
  on_iff {ι : Type} [Finite ι] {X : L.Sub ι} : P.Has X → (On S (up X) ↔ On S X)
  inf {ι : Type} [Finite ι] {X Y : L.Sub ι} : P.Has X → P.Has Y → up (X ⊓ Y) = up X ⊓ up Y
  liftMatrixMapSupBot {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} (f : Matrix κ ι k) : P.Has X → up (X.scalarMap₂ f ⊔ P.bot) = (up X).scalarMap₂ f ⊔ P'.bot
  kcomap {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub κ} (f : Matrix κ ι k) : P.Has X → up (X.scalarComap f ⊓ P.top) = (up X).scalarComap f ⊓ P'.top
  rk {ι : Type} [Finite ι] {X : L.Sub ι} : P.Has X → P'.rk (up X) = P.rk X
  fin_iff {ι : Type} [Finite ι] {X : L.Sub ι} (x) : P.Has X → (P'.vars.Fin (P'.probe x) (up X) ↔ P.vars.Fin (P.probe x) X)
  ht {ι : Type} [Finite ι] {X : L.Sub ι} (x) : P.Fin X → P'.ht x (up X) = P.ht x X
  h0 {ι : Type} [Finite ι] {X Y : L.Sub ι} (x t) : P.Fin X → P.Fin Y → X ≤ Y → P'.h0 x (up X) (up Y) t = P.h0 x X Y t

def Piece.Iso.refl (P : Piece c U) (S) : P.Iso k P S :=
  ⟨id, id, fun h => ⟨_, h, rfl⟩, fun _ => .rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => .rfl, fun _ _ => rfl, by intros; rfl⟩

variable {k} [c.spectrum.Growth]

namespace Piece.Iso
variable {P P' : Piece c U} {S : Set Site} (e : P.Iso k P' S) {X Y : L.Sub ι}

theorem bot : e.up (P.bot : L.Sub ι) = P'.bot := by simpa using e.liftMatrixMapSupBot (0 : Matrix ι ι k) P.has_bot
theorem top : e.up (P.top : L.Sub ι) = P'.top := by simpa using e.kcomap (0 : Matrix ι ι k) P.has_bot
theorem mono (h : P.Has X) (h' : P.Has Y) (l : X ≤ Y) : e.up X ≤ e.up Y := by rw [← inf_eq_left, ← e.inf h h', inf_eq_left.2 l]

theorem h1 (x t) (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) : P'.h1 x (e.up X) (e.up Y) t = P.h1 x X Y t := by
  have := (e.has h.1).h0_sub_h1 (e.has h'.1) x t
  rw [e.h0 x t h h' l, e.ht x h, e.ht x h', e.rk h.1, e.rk h'.1] at this
  linarith [h.1.h0_sub_h1 h'.1 x t]

theorem price (x t) (h : P.Fin X) : P'.price x (e.up X) t = P.price x X t := by
  rw [Piece.price, ← e.top, ← e.bot, e.h0 x _ h P.fin_top h.le_top, e.h1 x _ P.fin_bot h h.bot_le]; rfl

include e in
theorem defect (x) : P'.defect x = P.defect x := by
  have a := e.h0 x 0 (P.fin_bot (ι := Unit)) P.fin_top P.bot_le_top
  have b := e.h1 x 0 (P.fin_bot (ι := Unit)) P.fin_top P.bot_le_top
  rw [e.bot, e.top] at a b
  simpa using congr($a + $b)

end Piece.Iso

namespace Stages
variable {W : Stages c U I}

variable (W) in
structure Change where
  piece (n : I) : (W n).J → Piece c U
  subset (n j) : (piece n j).vars.sites ⊆ W.sites
  on_lo (n j) : On W.sites (piece n j).lo
  on_hi (n j) : On W.sites (piece n j).hi

variable {C : W.Change}

variable (C) in
@[reducible] def Change.stages : Stages c U I :=
  ⟨fun n => ⟨(W n).J, C.piece n, (W n).weight, (W n).nonneg⟩, W.sites, W.countable, C.subset, C.on_lo, C.on_hi⟩

variable (e : ∀ n j, (C.piece n j).Iso k (W n j) W.sites) {X : C.stages.Family ι} {𝒰 : Ultrafilter I} {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

theorem Has.up (h : C.stages.Has X) : W.Has fun n j => (e n j).up (X n j) :=
  ⟨fun n j => (e n j).has (h.has n j), fun n j => ((e n j).on_iff (h.has n j)).2 (h.on n j)⟩

theorem Fin.up (h : C.stages.Fin X) : W.Fin fun n j => (e n j).up (X n j) := ⟨h.1.up e, fun n j v => ((e n j).fin_iff v (h.has n j)).2 (h.fin n j v)⟩

theorem Has.exists_up {Y : W.Family ι} (h : W.Has Y) : ∃ X, C.stages.Has X ∧ (fun n j => (e n j).up (X n j)) = Y := by
  choose X x u using fun n j => (e n j).surjective (h.has n j)
  exact ⟨X, ⟨x, fun n j => ((e n j).on_iff (x n j)).1 (u n j ▸ h.on n j)⟩, funext₂ u⟩

theorem Fin.price_slopeTail_up (h : C.stages.Fin X) (n x t) : (W n).price x (fun j => (e n j).up (X n j)) t = (C.stages n).price x (X n) t :=
  (W n).sum_congr fun j => (e n j).price x t (h.piece n j)

def Limit.change (Λ : W.Limit 𝒰 k K) : C.stages.Limit 𝒰 k K where
  To X Y := C.stages.Has X ∧ Λ.To (fun n j => (e n j).up (X n j)) Y
  has h := h.1
  exists_lim h := (Λ.exists_lim (h.up e)).imp fun _ t => ⟨h, t⟩
  exists_to Y := by
    obtain ⟨_, t⟩ := Λ.exists_to Y
    obtain ⟨X, h, rfl⟩ := t.has.exists_up e
    exact ⟨X, h, t⟩
  inf h h' := ⟨h.1.inf h'.1, (h.2.inf h'.2).of_eq fun n j => ((e n j).inf (h.1.has n j) (h'.1.has n j)).symm⟩
  kmap f h := ⟨h.1.stages_has_scalarMap f, (h.2.limit_scalarMap_sup_bot f).of_eq fun n j => ((e n j).liftMatrixMapSupBot f (h.1.has n j)).symm⟩
  kcomap f h := ⟨h.1.stages_has_scalarComap f, (h.2.limit_scalarComap_inf_top f).of_eq fun n j => ((e n j).kcomap f (h.1.has n j)).symm⟩
  tendsto_rk h := h.2.tendsto_rk.congr fun n => (W n).sum_congr fun j => (e n j).rk (h.1.has n j)

theorem Limit.Gives.change {Λ : W.Limit 𝒰 k K} {F} (g : Λ.Gives F) : (Λ.change e).Gives F where
  neutral.size := g.neutral.size.congr fun n => (W n).sum_congr fun j => by simpa [(e n j).top, -Lin.Sub.pow_unit] using (e n j).rk (Piece.has_top (ι := Unit) _)
  neutral.defect q p := (g.neutral.defect q p).mono fun n h x => ((W n).sum_congr fun j => (e n j).defect x).symm.trans_le (h x)
  ht_le {_ _ _ _ x _} t f l := g.ht_le t.2 (f.up e) (l.mono fun n => ((W n).sum_congr fun j => (e n j).ht x (f.piece n j)).trans_le)
  exists_best Y := by
    obtain ⟨_, t, f, b⟩ := g.exists_best Y
    obtain ⟨X, h, rfl⟩ := t.has.exists_up e
    have f : C.stages.Fin X := ⟨h, fun n j v => ((e n j).fin_iff v (h.has n j)).1 (f.fin n j v)⟩
    exact ⟨X, ⟨h, t⟩, f, by simpa only [BestOn, f.price_slopeTail_up e] using b⟩
  tendsto_h0 {_ _ _ _ _ _ x} t' t f' f b' b l s := by
    refine (g.tendsto_h0 t'.2 t.2 (f'.up e) (f.up e) ?_ ?_ (fun n j => (e n j).mono (f'.has n j) (f.has n j) (l n j)) s).congr fun n =>
      (W n).sum_congr fun j => (e n j).h0 x s (f'.piece n j) (f.piece n j) (l n j)
    · simpa only [Best, f'.price_slopeTail_up e] using b'
    · simpa only [Best, f.price_slopeTail_up e] using b

end Stages
end GaussianFoundations.Points.Construction.Flat
