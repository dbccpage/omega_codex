import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Limit
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Heights

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι κ : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ] {k : Type} [Field k] [Module k L.M] [Scalars k L]

structure Piece.Raises (P Q : Piece c U) : Prop where
  vars : Q.vars = P.vars
  probe : Q.probe = P.probe
  form : Q.form = P.form
  lo : P.hi ⊓ Q.lo = P.lo
  hi : P.hi ⊔ Q.lo = Q.hi
  deg (x) : P.vars.deg (P.probe x) Q.hi - P.vars.deg (P.probe x) Q.lo ≤ P.vars.deg (P.probe x) P.hi - P.vars.deg (P.probe x) P.lo

namespace Piece.Raises
variable {P Q : Piece c U} (r : P.Raises Q) {X Y : L.Sub ι}
include r

theorem bot_eq : P.top ⊓ Q.bot = (P.bot : L.Sub ι) := by rw [← pow_inf, r.lo]
theorem top_eq : P.top ⊔ Q.bot = (Q.top : L.Sub ι) := by rw [← pow_sup, r.hi]
theorem inf_bot (h : P.Has X) : X ⊓ Q.bot = P.bot := by have := r.bot_eq (ι := ι); have := h.2; have := h.3; order
theorem sup_inf (h : P.Has X) : (X ⊔ Q.bot) ⊓ P.top = X := by rw [sup_inf_assoc_of_le _ h.3, inf_comm, r.bot_eq, sup_eq_left.2 h.2]
theorem inf_sup (h : Q.Has X) : X ⊓ P.top ⊔ Q.bot = X := by rw [inf_sup_assoc_of_le _ h.2, r.top_eq, inf_eq_left.2 h.3]
theorem has_up (h : P.Has X) : Q.Has (X ⊔ Q.bot) := ⟨Class.sup _ (r.vars ▸ h.1) Q.has_bot.1, le_sup_right, (sup_le_sup_right h.3 _).trans r.top_eq.le⟩

theorem has_down (h : Q.Has X) : P.Has (X ⊓ P.top) :=
  ⟨Class.inf _ (r.vars ▸ h.1) P.has_top.1, le_inf (r.bot_eq.ge.trans (inf_le_right.trans h.2)) P.bot_le_top, inf_le_right⟩

theorem fin_iff (h : P.Has X) : Q.Fin (X ⊔ Q.bot) ↔ P.Fin X :=
  ⟨fun f => ⟨h, fun v => by rw [← r.sup_inf h]; exact Class.inf _ (r.vars ▸ r.probe ▸ f.2 v) (P.fin_top.2 v)⟩,
    fun f => ⟨r.has_up h, fun v => Class.sup _ (by rw [r.vars, r.probe]; exact f.2 v) (Q.fin_bot.2 v)⟩⟩

theorem rk_eq (h : P.Has X) : Q.rk (X ⊔ Q.bot) = P.rk X := by unfold Piece.rk; linarith [r.inf_bot h ▸ GaussianFoundations.rk_sup_add_inf X Q.bot]

theorem inf_kcomap {Y : L.Sub κ} (h : P.Has X) (h' : P.Has Y) (f : Matrix κ ι k) : X ⊓ Y.scalarComap f ⊔ Q.bot = (X ⊔ Q.bot) ⊓ (Y ⊔ Q.bot).scalarComap f := by
  rw [sup_comm X, sup_inf_assoc_of_le _ ((pow_le_scalarComap f _).trans (scalarComap_mono f le_sup_right)), sup_comm]; congr 1
  conv_lhs => rw [← r.sup_inf h', scalarComap_inf, ← inf_assoc]
  exact inf_eq_left.2 (inf_le_of_left_le (h.3.trans (pow_le_scalarComap ..)))

theorem ev_eq (x) (X : L.Sub ι) : Q.ev x X = P.ev x X := by unfold ev; rw [r.vars, r.probe]
theorem shift_eq (x) : Q.shift x = P.shift x := by unfold shift; rw [r.vars, r.probe, r.form]
theorem fin_bot (x) : P.vars.Fin (P.probe x) (Q.bot : L.Sub ι) := r.vars ▸ r.probe ▸ Q.fin_bot.2 x

theorem ht_eq (h : P.Fin X) (x) : Q.ht x (X ⊔ Q.bot) = P.ht x X := by
  have a := Vars.deg_super (h.2 x) (r.fin_bot x); rw [r.inf_bot h.1] at a
  have b := Vars.deg_super (Class.sup _ (h.2 x) (r.fin_bot x)) (P.fin_top.2 x)
  rw [r.sup_inf h.1, sup_right_comm, sup_eq_right.2 h.le_top, r.top_eq] at b
  have e {ι : Type} [Finite ι] : Q.rk (Q.top : L.Sub ι) = P.rk (P.top : L.Sub ι) := by rw [← r.top_eq, r.rk_eq P.has_top]
  have d : P.ht x (P.top : L.Sub ι) ≤ Q.ht x (Q.top : L.Sub ι) := by
    rw [P.fin_hi.ht_pow, Q.fin_hi.ht_pow]; gcongr _ * ?_
    have e := e (ι := Unit)
    simp only [Piece.ht, pow_unit, r.vars, r.probe, r.form] at e ⊢; rw [e]; linarith [r.deg x]
  simp only [Piece.ht, e, r.rk_eq h.1, r.vars, r.probe, r.form] at d ⊢; linarith

theorem h0_eq (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) (x t) : Q.h0 x (X ⊔ Q.bot) (Y ⊔ Q.bot) t = P.h0 x X Y t := by
  have f := (r.fin_iff h.1).2 h; have f' := (r.fin_iff h'.1).2 h'
  have m : P.vars.Mov (X ⊔ Q.bot) := r.vars ▸ f.moving_of_has
  rw [Piece.h0_eq, Piece.h0_eq, r.shift_eq, (alike_of_sup_inf (h.isSubbundlePair_ev_of_le h' l x) (f.isSubbundlePair_ev_of_le f' (sup_le_sup_right l _) x) ?_ ?_ ?_).h0_eq, one_mul]
  · rw [r.ev_eq, r.ev_eq, ← PHom.map_sup _ h'.moving_of_has m, ← sup_assoc, sup_eq_left.2 l]
  · rw [r.ev_eq, ← PHom.map_inf _ h'.moving_of_has m, inf_comm, sup_inf_assoc_of_le _ l, inf_comm, r.inf_bot h'.1, sup_eq_left.2 h.bot_le]
  · have a := r.ht_eq h x; have b := r.ht_eq h' x
    have e {P : Piece c U} {X : L.Sub ι} (h : P.Fin X) : P.rk (P.ev x X) = P.rk X := congrArg (· - _) (h.rk_ev x)
    simp only [f.ht_eq, f'.ht_eq, h.ht_eq, h'.ht_eq, raw, e f, e f', e h, e h', r.shift_eq, r.rk_eq h.1, r.rk_eq h'.1] at a b; linarith

end Piece.Raises

namespace Stages
variable {W W' : Stages c U I} {𝒰 : Ultrafilter I} {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

variable (k W W') in
structure Iso where
  Rel {ι : Type} [Finite ι] : W.Family ι → W'.Family ι → Prop
  has_iff {ι : Type} [Finite ι] {X : W.Family ι} : W.Has X ↔ ∃ X', Rel X X'
  has_iff' {ι : Type} [Finite ι] {X' : W'.Family ι} : W'.Has X' ↔ ∃ X, Rel X X'
  inf {ι : Type} [Finite ι] {X Y : W.Family ι} {X' Y'} : Rel X X' → Rel Y Y' → Rel (fun n j => X n j ⊓ Y n j) fun n j => X' n j ⊓ Y' n j
  kmap {ι κ : Type} [Finite ι] [Finite κ] {X : W.Family ι} {X'} (f : Matrix κ ι k) :
    Rel X X' → Rel (fun n j => (X n j).scalarMap₂ f ⊔ (W n j).bot) fun n j => (X' n j).scalarMap₂ f ⊔ (W' n j).bot
  kcomap {ι κ : Type} [Finite ι] [Finite κ] {X : W.Family κ} {X'} (f : Matrix κ ι k) :
    Rel X X' → Rel (fun n j => (X n j).scalarComap f ⊓ (W n j).top) fun n j => (X' n j).scalarComap f ⊓ (W' n j).top
  le_iff {ι : Type} [Finite ι] {X Y : W.Family ι} {X' Y'} : Rel X X' → Rel Y Y' → (X ≤ Y ↔ X' ≤ Y')
  fin_iff {ι : Type} [Finite ι] {X : W.Family ι} {X'} : Rel X X' → (W.Fin X ↔ W'.Fin X')
  rk_eq {ι : Type} [Finite ι] {X : W.Family ι} {X'} : Rel X X' → ∀ n, (W' n).rk (X' n) = (W n).rk (X n)
  ht_eq {ι : Type} [Finite ι] {X : W.Family ι} {X'} : Rel X X' → W.Fin X → ∀ n x, (W' n).ht x (X' n) = (W n).ht x (X n)
  h0_eq {ι : Type} [Finite ι] {X Y : W.Family ι} {X' Y'} : Rel X X' → Rel Y Y' → W.Fin X → W.Fin Y → X ≤ Y →
    ∀ n x t, (W' n).h0 x (X' n) (Y' n) t = (W n).h0 x (X n) (Y n) t

namespace Iso
variable (i : W.Iso k W') {X Y : W.Family ι} {X' Y' : W'.Family ι}

def symm : W'.Iso k W :=
  ⟨fun X' X => i.Rel X X', i.has_iff', i.has_iff, i.inf, i.kmap, i.kcomap, fun r s => (i.le_iff r s).symm, fun r => (i.fin_iff r).symm,
    fun r n => (i.rk_eq r n).symm, fun r f n x => (i.ht_eq r ((i.fin_iff r).2 f) n x).symm,
    fun r s f g l n x t => (i.h0_eq r s ((i.fin_iff r).2 f) ((i.fin_iff s).2 g) ((i.le_iff r s).2 l) n x t).symm⟩

theorem rel_bot : i.Rel (W.bot : W.Family ι) W'.bot := (i.has_iff.1 (W.has_bot (ι := ι))).elim fun _ r => by simpa using i.kmap (0 : Matrix ι ι k) r
theorem rel_top : i.Rel (W.top : W.Family ι) W'.top := (i.has_iff.1 (W.has_bot (ι := ι))).elim fun _ r => by simpa using i.kcomap (0 : Matrix ι ι k) r

theorem h1_eq (r : i.Rel X X') (s : i.Rel Y Y') (f : W.Fin X) (g : W.Fin Y) (l : X ≤ Y) (n x t) : (W' n).h1 x (X' n) (Y' n) t = (W n).h1 x (X n) (Y n) t := by
  have := ((i.fin_iff r).1 f).1.h0_sub_h1 ((i.fin_iff s).1 g).1 n x t
  rwa [i.h0_eq r s f g l, i.ht_eq r f, i.ht_eq s g, i.rk_eq r, i.rk_eq s, ← f.1.h0_sub_h1 g.1, sub_right_inj] at this

theorem price_stageDegreeExcess_eq_of_rel (r : i.Rel X X') (f : W.Fin X) (n x t) : (W' n).price x (X' n) t = (W n).price x (X n) t := by
  simp only [Stage.price, Piece.price, Stage.sum_add]
  exact congrArg₂ _ (i.h0_eq r i.rel_top f W.fin_top (fun n j => (f.has n j).3) ..) (i.h1_eq i.rel_bot r W.fin_bot f (fun n j => (f.has n j).2) ..)

include i in
theorem neutral (h : W.Neutral 𝒰) : W'.Neutral 𝒰 := by
  have l : (W.bot : W.Family Unit) ≤ W.top := fun n j => Piece.bot_le_top _
  have e (n x) : (W' n).defect x = (W n).defect x := by
    simpa only [Stage.defect, Stage.sum_add, Stage.h0, Stage.h1, bot, top, pow_unit] using
      congrArg₂ (· + ·) (i.h0_eq i.rel_bot i.rel_top W.fin_bot W.fin_top l n x 0) (i.h1_eq i.rel_bot i.rel_top W.fin_bot W.fin_top l n x 0)
  exact ⟨h.size.congr fun n => by simpa using ((W n).rk_top.symm.trans (i.rk_eq (i.rel_top (ι := Unit)) n).symm).trans (W' n).rk_top,
    by simpa only [e] using h.defect⟩

def limit (Λ : W.Limit 𝒰 k K) : W'.Limit 𝒰 k K where
  To X' Y := ∃ X, i.Rel X X' ∧ Λ.To X Y
  has := fun ⟨X, r, _⟩ => i.has_iff'.2 ⟨X, r⟩
  exists_lim h := let ⟨X, r⟩ := i.has_iff'.1 h; (Λ.exists_lim (i.has_iff.2 ⟨_, r⟩)).imp fun _ t => ⟨X, r, t⟩
  exists_to Y := let ⟨X, t⟩ := Λ.exists_to Y; (i.has_iff.1 t.has).imp fun _ r => ⟨X, r, t⟩
  inf := fun ⟨_, r, t⟩ ⟨_, s, u⟩ => ⟨_, i.inf r s, t.inf u⟩
  kmap f := fun ⟨_, r, t⟩ => ⟨_, i.kmap f r, t.limit_scalarMap_sup_bot f⟩
  kcomap f := fun ⟨_, r, t⟩ => ⟨_, i.kcomap f r, t.limit_scalarComap_inf_top f⟩
  tendsto_rk := fun ⟨_, r, t⟩ => by simpa only [i.rk_eq r] using t.tendsto_rk

theorem gives {Λ : W.Limit 𝒰 k K} {F} (g : Λ.Gives F) : (i.limit Λ).Gives F where
  neutral := i.neutral g.neutral
  ht_le := fun ⟨_, r, t⟩ f l => have f := (i.fin_iff r).2 f; g.ht_le t f (by simpa only [i.ht_eq r f] using l)
  exists_best Y := let ⟨X, t, f, b⟩ := g.exists_best Y
    (i.has_iff.1 t.has).imp fun _ r => ⟨⟨X, r, t⟩, (i.fin_iff r).1 f, by simpa only [BestOn, i.price_stageDegreeExcess_eq_of_rel r f] using b⟩
  tendsto_h0 := fun ⟨_, r, t⟩ ⟨_, s, u⟩ f f' b b' l w => by
    rw [← i.fin_iff r] at f; rw [← i.fin_iff s] at f'; rw [← i.le_iff r s] at l
    simp only [Best, i.price_stageDegreeExcess_eq_of_rel r f, i.price_stageDegreeExcess_eq_of_rel s f'] at b b'
    simpa only [i.h0_eq r s f f' l] using g.tendsto_h0 t u f f' b b' l w

end Iso

variable (W W') in
structure Raises where
  index (n) : (W n).J ≃ (W' n).J
  sites : W'.sites = W.sites
  weight (n j) : (W' n).weight (index n j) = (W n).weight j
  piece (n j) : (W n j).Raises (W' n (index n j))

namespace Raises
variable (r : W.Raises W') {X : W.Family ι} {X' : W'.Family ι}

theorem sum_eq (n) {f : (W n).J → ℝ} {f' : (W' n).J → ℝ} (e : ∀ j, f' (r.index n j) = f j) : (W' n).sum f' = (W n).sum f :=
  (Fintype.sum_equiv (r.index n) _ _ fun j => by rw [r.weight, e]).symm

def up (X : W.Family ι) : W'.Family ι := fun n j => X n ((r.index n).symm j) ⊔ (W' n j).bot
def down (X' : W'.Family ι) : W.Family ι := fun n j => X' n (r.index n j) ⊓ (W n j).top

@[simp] theorem up_index (n j) : r.up X n (r.index n j) = X n j ⊔ (W' n (r.index n j)).bot := by simp [up]
theorem ext {Y' : W'.Family ι} (e : ∀ n j, X' n (r.index n j) = Y' n (r.index n j)) : X' = Y' := funext₂ fun n => (r.index n).surjective.forall.2 (e n)

theorem has_up (h : W.Has X) : W'.Has (r.up X) :=
  ⟨fun n => (r.index n).surjective.forall.2 fun j => by rw [up_index]; exact (r.piece n j).has_up (h.has n j),
    fun n j => Class.sup _ (r.sites ▸ h.on n _) (W'.has_bot.on n j)⟩

theorem has_down (h : W'.Has X') : W.Has (r.down X') :=
  ⟨fun n j => (r.piece n j).has_down (h.has n _), fun n j => Class.inf _ (r.sites ▸ h.on n _) (W.has_top.on n j)⟩

theorem down_up (h : W.Has X) : r.down (r.up X) = X := funext₂ fun n j => by rw [down, up_index, (r.piece n j).sup_inf (h.has n j)]
theorem up_down (h : W'.Has X') : r.up (r.down X') = X' := r.ext fun n j => by rw [up_index, down, (r.piece n j).inf_sup (h.has n _)]

variable (k) [c.C.toClass.HasScalars k]

def iso : W.Iso k W' where
  Rel X X' := W.Has X ∧ r.up X = X'
  has_iff := by simp
  has_iff' := ⟨fun h => ⟨_, r.has_down h, r.up_down h⟩, fun ⟨_, h, e⟩ => e ▸ r.has_up h⟩
  inf := by
    classical
    rintro ι _ X Y _ _ ⟨h, rfl⟩ ⟨h', rfl⟩
    exact ⟨h.inf h', r.ext fun n j => by simpa using (r.piece n j).inf_kcomap (k := k) (h.has n j) (h'.has n j) 1⟩
  kmap := by
    rintro ι κ _ _ X _ f ⟨h, rfl⟩
    refine ⟨h.stages_has_scalarMap f, r.ext fun n j => ?_⟩
    have := scalarMap_le_iff_le_scalarComap.2 (pow_le_scalarComap f (W' n (r.index n j)).lo); have := (r.piece n j).bot_eq (ι := κ)
    simp only [up_index, scalarMap_sup]; order
  kcomap := by
    rintro ι κ _ _ X _ f ⟨h, rfl⟩
    refine ⟨h.stages_has_scalarComap f, r.ext fun n j => ?_⟩
    simp only [up_index]; rw [inf_comm, (r.piece n j).inf_kcomap (Piece.has_top _) (h.has n j), (r.piece n j).top_eq, inf_comm]
  le_iff := by
    rintro ι _ X Y _ _ ⟨h, rfl⟩ ⟨h', rfl⟩
    exact ⟨fun l n j => sup_le_sup_right (l n _) _, fun l => by rw [← r.down_up h, ← r.down_up h']; exact fun n j => inf_le_inf_right _ (l n _)⟩
  fin_iff := by
    rintro ι _ X _ ⟨h, rfl⟩
    have e n j := (r.piece n j).fin_iff (h.has n j); simp only [← up_index] at e
    exact ⟨fun f => .of (fun n => (r.index n).surjective.forall.2 fun j => (e n j).2 (f.piece n j)) (r.has_up h).on, fun f => .of (fun n j => (e n j).1 (f.piece n _)) h.on⟩
  rk_eq := by rintro ι _ X _ ⟨h, rfl⟩ n; exact r.sum_eq n fun j => by rw [up_index, (r.piece n j).rk_eq (h.has n j)]
  ht_eq := by rintro ι _ X _ ⟨h, rfl⟩ f n x; exact r.sum_eq n fun j => by rw [up_index, (r.piece n j).ht_eq (f.piece n j)]
  h0_eq := by
    rintro ι _ X Y _ _ ⟨-, rfl⟩ ⟨-, rfl⟩ f f' l n x t
    exact r.sum_eq n fun j => by rw [up_index, up_index, (r.piece n j).h0_eq (f.piece n j) (f'.piece n j) (l n j)]

end Raises
end Stages
end GaussianFoundations.Points.Construction.Flat
