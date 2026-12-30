import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.IsomorphicPieces

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Piece
open Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] {P P' : Piece c U} {S : Set Site} {τ : PartialRankEmbedding P.vars.Mov L} {X Y : L.Sub ι}

variable (P P' S τ) in
structure Moves : Prop where
  le : τ P.hi ≤ P'.hi
  inf : τ P.hi ⊓ P'.lo = τ P.lo
  size : P'.size = P.size
  form : P'.form = P.form
  deg (x) : P'.vars.deg (P'.probe x) P'.hi - P'.vars.deg (P'.probe x) P'.lo = P.vars.deg (P.probe x) P.hi - P.vars.deg (P.probe x) P.lo
  sh {ι : Type} [Finite ι] {X : L.Sub ι} : P.vars.SubsheafClass X → P'.vars.SubsheafClass (τ X)
  surjective {ι : Type} [Finite ι] {Y : L.Sub ι} : P'.vars.SubsheafClass Y → Y ≤ (τ P.hi).pow ι → ∃ X, P.vars.SubsheafClass X ∧ τ X = Y
  on_iff {ι : Type} [Finite ι] {X : L.Sub ι} : P.vars.SubsheafClass X → (On S (τ X) ↔ On S X)
  on_hi : On S P.hi
  on_lo : On S P'.lo
  agree (ι : Type) [Finite ι] (x) : P.vars.Agree P'.vars (P.probe x) (P'.probe x) (fun Y : L.Sub ι => P.vars.SubsheafClass Y ∧ Y ≤ P.vars.amb.pow ι) (τ ·)

namespace Moves
variable [c.spectrum.Growth] (m : P.Moves P' S τ)

theorem map_top : τ (P.top : L.Sub ι) = (τ P.hi).pow ι := τ.map_pow P.fin_hi.moving_of_has
theorem map_bot : τ (P.bot : L.Sub ι) = (τ P.lo).pow ι := τ.map_pow P.fin_lo.moving_of_has
theorem le_top (h : P.Has X) : τ X ≤ τ P.top := τ.mono h.moving_of_has P.has_top.moving_of_has h.le_top
theorem bot_le (h : P.Has X) : τ P.bot ≤ τ X := τ.mono P.has_bot.moving_of_has h.moving_of_has h.bot_le

include m

theorem le_top' (h : P.Has X) : τ X ≤ P'.top := (le_top h).trans (map_top.trans_le (pow_mono m.le))

theorem inf_bot (h : P.Has X) : τ X ⊓ P'.bot = τ P.bot := by
  have e : τ (P.top : L.Sub ι) ⊓ P'.bot = τ P.bot := by rw [map_top, map_bot, ← m.inf, pow_inf]
  exact le_antisymm (e ▸ inf_le_inf_right _ (le_top h)) (le_inf (bot_le h) (e ▸ inf_le_right))

theorem has (h : P.Has X) : P'.Has (τ X ⊔ P'.bot) := ⟨Class.sup _ (m.sh h.sh) P'.has_bot.sh, le_sup_right, sup_le (m.le_top' h) P'.bot_le_top⟩

theorem rk_eq (h : P.Has X) : P'.rk (τ X ⊔ P'.bot) = P.rk X := by
  have := GaussianFoundations.rk_sup_add_inf (τ X) P'.bot
  rw [m.inf_bot h, τ.rk_eq h.moving_of_has, τ.rk_eq P.has_bot.moving_of_has] at this
  unfold Piece.rk; linarith

theorem top_sup : τ (P.top : L.Sub ι) ⊔ P'.bot = P'.top := eq_of_le_of_rk_le (m.has P.has_top).le_top <| by
  have := m.rk_eq (P.has_top (ι := ι))
  rw [P.rk_top, ← m.size, ← P'.rk_top] at this
  exact (sub_left_inj.1 this).ge

theorem sup_inf (h : P.Has X) : (τ X ⊔ P'.bot) ⊓ τ P.top = τ X := by
  rw [sup_inf_assoc_of_le _ (le_top h), inf_comm, m.inf_bot P.has_top, sup_eq_left.2 (bot_le h)]

theorem inf_sup (h : P'.Has Y) : Y ⊓ τ P.top ⊔ P'.bot = Y := by rw [inf_sup_assoc_of_le _ h.bot_le, m.top_sup, inf_eq_left.2 h.le_top]

theorem fin (h : P.Fin X) (x) : P'.vars.Fin (P'.probe x) (τ X) := ((m.agree ι x).fin ⟨h.sh, h.le_ambient_pow⟩).2 (h.fin x)
theorem deg_eq (h : P.Fin X) (x) : P'.vars.deg (P'.probe x) (τ X) = P.vars.deg (P.probe x) X := (m.agree ι x).deg ⟨h.sh, h.le_ambient_pow⟩ (h.fin x)
theorem fin_sup (h : P.Fin X) : P'.Fin (τ X ⊔ P'.bot) := ⟨m.has h.1, fun x => Class.sup _ (m.fin h x) (P'.fin_bot.fin x)⟩

theorem ht_eq (h : P.Fin X) (x) : P'.ht x (τ X ⊔ P'.bot) = P.ht x X := by
  have a := Vars.deg_super (m.fin h x) (P'.fin_bot.fin x)
  have b := Vars.deg_super ((m.fin_sup h).fin x) (m.fin P.fin_top x)
  have e : P'.ht x (P'.top : L.Sub ι) = P.ht x (P.top : L.Sub ι) := by
    rw [P'.fin_hi.ht_pow, P.fin_hi.ht_pow]; congr 1
    have := m.size
    simp only [Piece.ht, Piece.rk, Piece.size, Piece.bot, pow_unit, m.form] at this ⊢
    rw [this]; linarith [m.deg x]
  rw [m.inf_bot h.1] at a
  rw [m.sup_inf h.1, sup_right_comm, sup_eq_right.2 (le_top h.1), m.top_sup] at b
  simp only [m.deg_eq h, m.deg_eq P.fin_bot, m.deg_eq P.fin_top] at a b
  simp only [Piece.ht, m.rk_eq h.1, Piece.rk_top, m.size, m.form] at e ⊢
  linarith

theorem h0_eq (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) (x t) : P'.h0 x (τ X ⊔ P'.bot) (τ Y ⊔ P'.bot) t = P.h0 x X Y t := by
  have le := τ.mono h.moving_of_has h'.moving_of_has l
  have mov {X : L.Sub ι} (h : P.Fin X) := Vars.moving_of_subsheaf (m.sh h.sh)
  have a := alike_of_sup_inf ((P'.vars.lifts _).isFiniteDegreeSubquotient_eval ⟨m.fin h x, m.fin h' x, le, (m.le_top' h'.1).trans P'.top_le_ambient_pow⟩)
    ((m.fin_sup h).isSubbundlePair_ev_of_le (m.fin_sup h') (sup_le_sup_right le _) x)
    (by rw [← PHom.map_sup _ (mov h') (m.has h.1).moving_of_has, ← sup_assoc, sup_eq_left.2 le])
    (by rw [← PHom.map_inf _ (mov h') (m.has h.1).moving_of_has, inf_comm, sup_inf_assoc_of_le _ le, inf_comm, m.inf_bot h'.1, sup_eq_left.2 (bot_le h.1)])
    (by
      have e {X : L.Sub ι} (h : P.Fin X) : ht (P'.ev x (τ X ⊔ P'.bot)) - ht (P'.ev x (τ X)) =
          P.vars.deg (P.probe x) (P.bot : L.Sub ι) - P'.vars.deg (P'.probe x) (P'.bot : L.Sub ι) +
            P'.vars.ν (P'.vars.lift (P'.probe x)) * (rk (P'.bot : L.Sub ι) - rk (P.bot : L.Sub ι)) := by
        have a := m.ht_eq h x
        have r := m.rk_eq h.1
        rw [Piece.ht, Piece.ht, r, m.form, ← m.deg_eq h] at a
        simp only [Vars.deg, Piece.rk, τ.rk_eq h.moving_of_has] at a r ⊢
        linear_combination a + P'.vars.ν (P'.vars.lift (P'.probe x)) * r
      linarith [e h, e h'])
  rw [Piece.h0, Piece.h0, ← (m.agree ι x).h0 ⟨h.sh, h.le_ambient_pow⟩ ⟨h'.sh, h'.le_ambient_pow⟩ (h.isSubbundlePair_of_fin h' l x), m.form]
  exact (a.h0_eq _).trans (one_mul _)

variable (k : Type) [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] [τ.KeepsScalars k]

@[simps] def iso : P.Iso k P' S where
  up X := τ X ⊔ P'.bot
  has := m.has
  surjective {ι _ Y} h := by
    obtain ⟨X, s, e⟩ := m.surjective (Class.inf _ h.sh (m.sh (P.has_top (ι := ι)).sh)) (inf_le_right.trans map_top.le)
    have v := Vars.moving_of_subsheaf s
    refine ⟨X, ⟨s, (τ.le_iff P.has_bot.moving_of_has v).1 ?_, (τ.le_iff v P.has_top.moving_of_has).1 (e ▸ inf_le_right)⟩, by rw [e, m.inf_sup h]⟩
    rw [e, ← m.inf_bot P.has_top, inf_comm]; exact inf_le_inf_right _ h.bot_le
  on_iff h := ⟨fun o => (m.on_iff h.sh).1 (m.sup_inf h ▸ Class.inf _ o ((m.on_iff P.has_top.sh).2 (Class.pow _ m.on_hi))),
    fun o => Class.sup _ ((m.on_iff h.sh).2 o) (Class.pow _ m.on_lo)⟩
  inf h h' := by rw [← m.inf_sup ((m.has h).inf (m.has h')), inf_inf_distrib_right, m.sup_inf h, m.sup_inf h', τ.map_inf h.moving_of_has h'.moving_of_has]
  liftMatrixMapSupBot f h := by
    rw [τ.map_sup (Class.kmap _ h.moving_of_has) P.has_bot.moving_of_has, τ.map_scalarMap_of_class f h.moving_of_has, scalarMap_sup, sup_assoc, sup_assoc,
      sup_eq_right.2 (scalarMap_le_iff_le_scalarComap.2 (pow_le_scalarComap f P'.lo)), ← m.inf_bot P.has_top]
    exact congrArg _ (sup_eq_right.2 inf_le_right)
  kcomap {ι _ _ _ _} f h := by
    rw [← m.inf_sup ((m.has h).piece_has_scalarComap f), τ.map_inf (Class.kcomap _ h.moving_of_has) P.has_top.moving_of_has, τ.map_kcomap f h.moving_of_has, inf_assoc,
      inf_eq_right.2 (m.le_top' (P.has_top (ι := ι))), map_top, scalarComap_inf_pow f (_ ⊔ _), ← map_top, ← map_top, m.sup_inf h]
  rk := m.rk_eq
  fin_iff {ι _ _} x h := .trans ⟨fun f => m.sup_inf h ▸ Class.inf _ f (m.fin P.fin_top x), fun f => Class.sup _ f (P'.fin_bot.fin x)⟩
    ((m.agree ι x).fin ⟨h.sh, h.le_ambient_pow⟩)
  ht x h := m.ht_eq h x
  h0 x t h h' l := m.h0_eq h h' l x t

end Moves
end GaussianFoundations.Points.Construction.Flat.Piece
