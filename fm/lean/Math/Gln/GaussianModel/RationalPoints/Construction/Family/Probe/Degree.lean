import Gln.GaussianModel.RationalPoints.Construction.Family.Defs
import Gln.GaussianModel.RationalPoints.Construction.Family.Probe.Sections
import Gln.GaussianModel.RationalPoints.Construction.Peeling.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology MeasureTheory Fam
variable {k : Type} [Field k] [Ground k] [Uncountable k] {X X' : Type} [Variety k X] [Variety k X'] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  {ι κ : Type} [Finite ι] [Finite κ] {Y Y' : (Fam X L).Sub ι} {β : Type*} [Nonempty β]

def common (f : X → β) : β := Classical.epsilon fun r => ∀ᶠ p in general X, f p = r

theorem eq_common {f : X → β} (h : ∃ r, ∀ᶠ p in general X, f p = r) : ∀ᶠ p in general X, f p = common f := Classical.epsilon_spec h

theorem common_eq {f : X → β} {r} (h : ∀ᶠ p in general X, f p = r) : common f = r :=
  let ⟨_, a, b⟩ := (h.and (eq_common ⟨r, h⟩)).exists; b.symm.trans a

variable (X) in
def Fam.copy (g : Equiv.Perm Site) : Emb (Fam X L) (Fam X L) :=
  (((perm g).toPartialRankEmbedding (⊤ : Class L)).fam X).compEmb (.id _) fun _ _ _ => Eventually.of_forall fun _ => trivial

theorem Fam.fibre_copy (Y : (Fam X L).Sub ι) (g) : ∀ᶠ p in general X, (Fam.copy X g Y).fibre p = perm g (Y.fibre p) :=
  fibre_fam ((perm g).toPartialRankEmbedding (⊤ : Class L)) (Eventually.of_forall fun _ => trivial)

theorem Fam.exists_on (Y : (Fam X L).Sub ι) : ∃ S : Set Site, S.Countable ∧ (On S : Class L).fam X Y := (isFamily Y).exists_on

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] [c.Spectral] {F : Axis c}

def _root_.GaussianFoundations.Points.Axis.famΓ (F : Axis c) (Y : (Fam X L).Sub ι) : (Fam X L).Sub ι := of fun p => F.Γ (Y.fibre p)

namespace Vars
variable (V : Vars c) (x : Axis c → c.spectrum.N)

def famDeg (Y : (Fam X L).Sub ι) : ℝ := common fun p => V.deg x (Y.fibre p)
def familyH0 (Y' Y : (Fam X L).Sub ι) : ℝ → ℝ := common fun p => V.h0 x (Y'.fibre p) (Y.fibre p)
def familyH1 (Y' Y : (Fam X L).Sub ι) : ℝ → ℝ := common fun p => V.h1 x (Y'.fibre p) (Y.fibre p)
def famSlopes (Y' Y : (Fam X L).Sub ι) : Measure ℝ := common fun p => V.slopes x (Y'.fibre p) (Y.fibre p)

def FamFin (Y : (Fam X L).Sub ι) : Prop := ∀ᶠ p in general X, V.Fin x (Y.fibre p) ∧ Y.fibre p ≤ V.amb.pow ι

variable {V x}

theorem famFin_iff : V.FamFin x Y ↔ (V.Fin x).fam X Y ∧ Y ≤ const X (V.amb.pow ι) := by
  rw [le_iff]; exact eventually_and.trans (and_congr_right' (eventually_congr ((fibre_const X (V.amb.pow ι)).mono fun _ e => by rw [e])))

theorem FamFin.fin (h : V.FamFin x Y) : (V.Fin x).fam X Y := (famFin_iff.1 h).1
theorem FamFin.le (h : V.FamFin x Y) : Y ≤ const X (V.amb.pow ι) := (famFin_iff.1 h).2
theorem famFin_bot : V.FamFin x (⊥ : (Fam X L).Sub ι) := famFin_iff.2 ⟨Class.bot _, bot_le⟩
theorem FamFin.inf (h : V.FamFin x Y) (h' : V.FamFin x Y') : V.FamFin x (Y ⊓ Y') := famFin_iff.2 ⟨Class.inf _ h.fin h'.fin, inf_le_left.trans h.le⟩
theorem FamFin.sup (h : V.FamFin x Y) (h' : V.FamFin x Y') : V.FamFin x (Y ⊔ Y') := famFin_iff.2 ⟨Class.sup _ h.fin h'.fin, sup_le h.le h'.le⟩

theorem FamFin.eventually_isFiniteDegreeSubquotient (h' : V.FamFin x Y') (h : V.FamFin x Y) (l : Y' ≤ Y) : ∀ᶠ p in general X, V.IsFiniteDegreeSubquotient x (Y'.fibre p) (Y.fibre p) := by
  filter_upwards [h', h, le_iff.1 l] with p h' h l using ⟨h'.1, h.1, l, h.2⟩

theorem FamFin.pull {φ : X' → X} (s m) (h : V.FamFin x Y) : V.FamFin x (pull φ s m Y) := by
  filter_upwards [(m.general s).eventually h, fibre_pull Y s m] with p h e using e ▸ h

@[simp] theorem famDeg_const (N : L.Sub ι) : V.famDeg x (const X N) = V.deg x N := common_eq ((fibre_const X N).mono fun _ e => by rw [e])

variable [c.spectrum.Growth]

theorem _root_.GaussianFoundations.Points.Axis.fibre_famΓ (o : F.Off.fam X Y) (b : (Bdl : Class L).fam X Y) :
    ∀ᶠ p in general X, (F.famΓ Y).fibre p = F.Γ (Y.fibre p) := fibre_of ((isFamily Y).Γ o b)

private theorem family_ev (h : (V.Fin x).fam X Y) : IsFamily fun p => V.ev (V.lift x) (Y.fibre p) :=
  (isFamily Y).pemb (Eventually.mono h fun _ h => moving_of_subsheaf h.1) _

private theorem alg_ev (h : (V.Fin x).fam X Y) : ∀ᶠ p in general X, c.Alg (V.ev (V.lift x) (Y.fibre p)) :=
  Eventually.mono h fun _ h => alg_of_moving ((V.lifts x).fits.moving_eval (moving_of_subsheaf h.1))

theorem deg_general (h : (V.Fin x).fam X Y) : ∀ᶠ p in general X, V.deg x (Y.fibre p) = V.famDeg x Y := eq_common <|
  let ⟨r, e⟩ := (family_ev h).exists_ht (alg_ev h) (Eventually.mono h fun _ h => h.2.2)
  ⟨V.ν (V.lift x) * rk Y - r, by filter_upwards [e, fibre_rk Y] with p a b; rw [Vars.deg, a, b]⟩

private theorem eventually_isFiniteDegreeSubquotient_fibre (h' : (V.Fin x).fam X Y') (h : (V.Fin x).fam X Y) (l : Y' ≤ Y) :
    ∀ᶠ p in general X, GaussianFoundations.IsSubbundlePair (V.ev (V.lift x) (Y'.fibre p)) (V.ev (V.lift x) (Y.fibre p)) := by
  filter_upwards [h', h, le_iff.1 l] with p h' h l using ⟨h'.2.2, h.2.2, (V.ev _).mono h'.2.1 h.2.1 l⟩

theorem h0_general (h' : (V.Fin x).fam X Y') (h : (V.Fin x).fam X Y) (l : Y' ≤ Y) :
    ∀ᶠ p in general X, V.h0 x (Y'.fibre p) (Y.fibre p) = V.familyH0 x Y' Y := eq_common <|
  let ⟨r, e⟩ := (family_ev h').exists_h0 (family_ev h) (alg_ev h') (alg_ev h) (eventually_isFiniteDegreeSubquotient_fibre h' h l)
  ⟨fun a => r (a + V.ν (V.lift x)), e.mono fun _ e => e ▸ rfl⟩

theorem h0_bot_general (h : (V.Fin x).fam X Y) : ∀ᶠ p in general X, V.h0 x ⊥ (Y.fibre p) = V.familyH0 x ⊥ Y := by
  filter_upwards [h0_general (Class.bot _) h bot_le, fibre_bot X ι L] with p a b using b ▸ a

theorem h1_general (h' : (V.Fin x).fam X Y') (h : (V.Fin x).fam X Y) (l : Y' ≤ Y) :
    ∀ᶠ p in general X, V.h1 x (Y'.fibre p) (Y.fibre p) = V.familyH1 x Y' Y :=
  eq_common ⟨fun a => V.familyH0 x Y' Y a - (V.famDeg x Y - V.famDeg x Y' + a * (rk Y - rk Y')), by
    filter_upwards [h', h, h0_general h' h l, deg_general h, deg_general h', fibre_rk Y, fibre_rk Y'] with p h' h a b c d e
    ext w; rw [← a, ← b, ← c, ← d, ← e, ← h0_sub_h1 h'.1 h.1]; ring⟩

theorem slopes_general (h' : (V.Fin x).fam X Y') (h : (V.Fin x).fam X Y) (l : Y' ≤ Y) :
    ∀ᶠ p in general X, V.slopes x (Y'.fibre p) (Y.fibre p) = V.famSlopes x Y' Y := by
  have s := eventually_isFiniteDegreeSubquotient_fibre h' h l
  obtain ⟨r, e⟩ := (family_ev h').exists_h0 (family_ev h) (alg_ev h') (alg_ev h) s
  obtain ⟨q, sq, eq⟩ := (s.and e).exists
  refine eq_common ⟨V.slopes x (Y'.fibre q) (Y.fibre q), ?_⟩
  filter_upwards [s, e] with p s e
  rw [Vars.slopes, slopes_eq s (integrable_slopes sq) fun w => by rw [e, ← eq, h0_eq_integral sq]]; rfl

@[simp] theorem famDeg_bot : V.famDeg x (⊥ : (Fam X L).Sub ι) = 0 := common_eq ((fibre_bot X ι L).mono fun _ e => by rw [e, deg_bot])

theorem famDeg_pull {φ : X' → X} (s m) (h : (V.Fin x).fam X Y) : V.famDeg x (pull φ s m Y) = V.famDeg x Y := common_eq <| by
  filter_upwards [(m.general s).eventually (deg_general h), fibre_pull Y s m] with p h e; rw [e, h]

theorem famDeg_nonpos (h : V.FamFin x Y) : V.famDeg x Y ≤ 0 := let ⟨_, h, e⟩ := (Eventually.and h (deg_general h.fin)).exists; e ▸ deg_nonpos h.1 h.2

theorem famDeg_super (h : (V.Fin x).fam X Y) (h' : (V.Fin x).fam X Y') :
    V.famDeg x Y + V.famDeg x Y' ≤ V.famDeg x (Y ⊔ Y') + V.famDeg x (Y ⊓ Y') := eventually_const (f := general X).1 <| by
  filter_upwards [h, h', deg_general h, deg_general h', deg_general (Class.sup _ h h'), deg_general (Class.inf _ h h'), fibre_sup Y Y',
    fibre_inf Y Y'] with p h h' a b c d e f
  rw [← a, ← b, ← c, ← d, e, f]; exact deg_super h h'

theorem famDeg_prod {Y' : (Fam X L).Sub κ} (h : (V.Fin x).fam X Y) (h' : (V.Fin x).fam X Y') :
    V.famDeg x (Y.prod Y') = V.famDeg x Y + V.famDeg x Y' := common_eq <| by
  filter_upwards [h, h', deg_general h, deg_general h', fibre_prod Y Y'] with p h h' a b e; rw [e, deg_prod h h', a, b]

theorem famDeg_pi {κ : Type} [Fintype κ] {Y : κ → (Fam X L).Sub ι} (h : ∀ j, (V.Fin x).fam X (Y j)) :
    V.famDeg x (pi Y) = ∑ j, V.famDeg x (Y j) := common_eq <| by
  filter_upwards [eventually_all.2 h, eventually_all.2 fun j => deg_general (h j), fibre_pi Y] with p h a e; simp only [e, deg_pi h, a]

theorem famDeg_kfibre {Y' : (Fam X L).Sub κ} (f : Matrix κ ι k) (h : (V.Fin x).fam X Y) (h' : (V.Fin x).fam X Y') :
    V.famDeg x Y + V.famDeg x Y' ≤ V.famDeg x (Y ⊓ Y'.scalarComap f) + V.famDeg x (Y.scalarMap₂ f ⊔ Y') := eventually_const (f := general X).1 <| by
  filter_upwards [h, h', deg_general h, deg_general h', deg_general (Class.inf _ h (Class.kcomap _ (f := f) h')),
    deg_general (Class.sup _ (Class.kmap _ (f := f) h) h'), fibre_sup (Y.scalarMap₂ f) Y', fibre_inf Y (Y'.scalarComap f), eventually_fibre_scalarMap_eq Y f,
    fibre_kcomap Y' f] with p h h' a b c d e₁ e₂ e₃ e₄
  rw [← a, ← b, ← c, ← d, e₁, e₂, e₃, e₄]; simpa using deg_fibre (V.Coef.hasMap_ofMatrix f) h h'

theorem famDeg_eq_mul {V' : Vars c} {v} {Y' : (Fam X L).Sub κ} {r : ℝ} (h : (V.Fin x).fam X Y)
    (e : ∀ᶠ p in general X, V'.deg v (Y'.fibre p) = r * V.deg x (Y.fibre p)) : V'.famDeg v Y' = r * V.famDeg x Y := common_eq <| by
  filter_upwards [e, deg_general h] with p e d; rw [e, d]

theorem le_famDeg_iff {t : ℝ} : (V.Fin x).fam X Y ∧ t ≤ V.famDeg x Y ↔ ∀ᶠ p in general X, V.Fin x (Y.fibre p) ∧ t ≤ V.deg x (Y.fibre p) := by
  rw [eventually_and]
  exact and_congr_right fun h => (eventually_const (f := general X)).symm.trans (eventually_congr ((deg_general h).mono fun _ e => by rw [e]))

variable (V x)

theorem isClosed_famDeg (t : ℝ) : IsClosed {Y : (Fam X L).Sub ι | (V.Fin x).fam X Y ∧ t ≤ V.famDeg x Y} :=
  IsSeqClosed.isClosed fun _ _ h l => le_famDeg_iff.2 <| by
    filter_upwards [eventually_countable_forall.2 fun n => le_famDeg_iff.1 (h n), tendsto_fibre l] with p h l
    exact (V.isClosed_deg x t).mem_of_tendsto l (.of_forall h)

variable (X ι) in
@[simps] def degreeAlongProbe : Peel.Deg ((Fam X L).Sub ι) where
  C := V.FamFin x
  d := V.famDeg x
  bot := famFin_bot
  d_bot := famDeg_bot
  sup := FamFin.sup
  inf := FamFin.inf
  super h h' := famDeg_super h.fin h'.fin
  bdd := ⟨0, fun _ => famDeg_nonpos⟩
  closed t := by
    convert (V.isClosed_famDeg x t).inter (isClosed_Iic (a := const X (V.amb.pow ι))) using 1
    exact Set.ext fun _ => (and_congr_left' famFin_iff).trans and_right_comm

variable (X ι) in
@[simps] def famAlong : Peel.Along ((Fam X L).Sub ι) :=
  have key {Y : (Fam X L).Sub ι} (h : V.FamFin x Y) : ∃ B : L.Sub ι, Bdl B ∧
      ∀ a : ℝ, V.familyH0 x ⊥ Y a - a * rk Y = V.famDeg x Y + GaussianFoundations.h1 ⊥ B (a + V.ν (V.lift x)) := by
    obtain ⟨p, f, e, d, r⟩ := (Eventually.and h.fin ((h0_bot_general h.fin).and ((deg_general h.fin).and (fibre_rk Y)))).exists
    refine ⟨_, f.2.2, fun a => ?_⟩
    have := h0_sub_h1 (x := x) V.SubsheafClass.bot f.1 a
    simp [e, d, r, rk_bot, Vars.h1] at this; linarith
  { C := V.FamFin x
    d := V.famDeg x
    h0 Y' Y a := V.familyH0 x Y' Y a
    inf := FamFin.inf
    small h' h l := let ⟨_, s, e⟩ := ((eventually_isFiniteDegreeSubquotient_fibre h'.fin h.fin l).and (h0_general h'.fin h.fin l)).exists
      e ▸ (tendsto_h0 s).comp (tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 tendsto_id))
    anti h a b l := let ⟨_, f, e⟩ := key h; by simpa [e] using h1_anti (isSubbundlePair_bot f) (by simpa)
    large {Y} h := let ⟨_, f, e⟩ := key h; by
      simpa [e] using ((tendsto_h1 (isSubbundlePair_bot f)).comp (tendsto_atTop_add_const_right _ (V.ν (V.lift x)) tendsto_natCast_atTop_atTop)).const_add (V.famDeg x Y) }

end Vars
end GaussianFoundations.Points.Construction
