import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Basic
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Restrictions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language FormsAsCovers.Tests Transport Grand.GradedComplexes Filter
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso)

theorem eventually_nef {P} {Y : Space P} {Φ : Sheaves P → Prop} (h : ∀ᶠ T in Y.rich, Φ T) : ∀ᶠ T in Y.rich, ∀ T' : Sheaves P, T'.Nef = T.Nef → Φ T' := by
  obtain ⟨s, l, c, k⟩ := mem_countableGenerate_iff.1 h
  refine mem_countableGenerate_iff.2 ⟨s, l, c, fun T m T' e => k fun t o => ?_⟩
  obtain ⟨u, -, rfl⟩ := l o
  exact e.ge (m _ o)

variable {G B S P : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 𝔸' : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {h g : G} {M : 𝔸.Mod R}

section
variable [s : Same 𝔸 𝔸']

theorem kills_switch {y : Form 𝒜} (k : Kills y (𝟙 M.obj)) : Kills y (𝟙 ((switch 𝔸').obj M).obj) := by
  have s := (Strict.toTwist (x := y.cen) (a := y.g) M.obj.complexIso).map (model 𝔸 𝔸' (𝟭 _))
  rw [Strict, show (𝔸.toTwist R y.cen y.g).app M.obj = 0 from kills_id.1 k, Functor.map_zero, zero_comp, eq_comm, Preadditive.IsIso.comp_left_eq_zero] at s
  exact kills_id.2 ((times_eq_zero_iff ((model 𝔸 𝔸' (𝟭 _)).on M.obj.complexIso)).2 s)

variable (𝔸') in
def other (M : IsomorphismClass 𝔸 R) : IsomorphismClass 𝔸' R := ob ((switch 𝔸').obj M.out)

@[simp] theorem ob_eq_ob_switch : other 𝔸' (ob M) = ob ((switch 𝔸').obj M) := ob_eq_ob_iff_nonempty_iso.2 ⟨Functor.mapIso _ (Cox.outIso M)⟩

theorem other_other [Same 𝔸' 𝔸] (M : IsomorphismClass 𝔸 R) : other 𝔸 (other 𝔸' M) = M := by
  induction M with | _ M => rw [ob_eq_ob_switch, ob_eq_ob_switch]; exact ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ (Same.back.app M.obj)⟩

theorem twist_other (M : IsomorphismClass 𝔸 R) : (other 𝔸' M).twist g = other 𝔸' (M.twist g) := by
  induction M with | _ M => simp only [ob_eq_ob_switch, Cox.twist_isoClass]; exact ob_eq_ob_iff_nonempty_iso.2 ⟨switchTw g M⟩

@[simp] theorem size_out : size h (ob M).out = size h M := (isSize_size h).iso (Cox.outIso M)

theorem size_other (M : IsomorphismClass 𝔸 R) : size h (other 𝔸' M).out = size h M.out := by rw [other, size_out, size_switch]

end

variable [NeZero r] [Algebra ℚ R] (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 0) {A : Rich 𝔸} (same : A.nef = K.nef) (am : IsAmple A h)

variable (R h) in
abbrev withAmpleMass : Objects P := { K.objects R (Cox.const r 0) with mass M := size h M.out, H := K.ord h }

include same am in
variable (R) in
theorem exists_copy : ∃ (T : Sheaves P) (e : IsomorphismClass 𝔸 R → T.Ob), T.Nef = K.nef.map K.ord ∧ T.H = K.ord h ∧ T.C = Cox.const r 0 ∧ (∀ M, T.mass (e M) = size h M.out) ∧
    (∀ u M, T.twist u (e M) = e (M.twist (K.deg u))) ∧ (∀ D M, T.Kills D (e M) ↔ K.Killed D M) ∧ ∀ Q c M, T.Built Q c (e M) → (withAmpleMass R h K).Built (Q <| e ·) c M := by
  let K' : Cox am.axes P := { K with toAmple := am.rich.toAmple, apart := fun e i =>
    Hall.Angles.Ordinary.pow_mem_of_noZero (am.axes.central i) (Same.right (𝔸 := 𝔸) i) (K.apart e) }
  have := Same.symm (inferInstance : Same 𝔸 am.axes)
  refine ⟨K'.sheaves (n₀ := 0) (fun n _ => am.rich.good (nsmul_mem am.nef n)) R, other am.axes, congrArg (·.map K.ord) same, rfl, rfl,
    fun M => (size_polar _).symm.trans (size_other M), fun _ => twist_other, fun D M => ?_, fun Q c M b => ?_⟩
  · refine ⟨fun k => other_other (𝔸' := am.axes) M ▸ K.killed_ob_iff.2 ?_, fun k => K'.killed_ob_iff.2 ?_⟩ <;> exact k.imp fun _ k => ⟨k.1, k.2.1, kills_switch k.2.2⟩
  have mass (M : IsomorphismClass am.axes R) : size h (other 𝔸 M).out = M.mass := (size_other M).trans (size_polar (𝔸 := am.axes) _)
  rw [← other_other (𝔸' := am.axes) M]
  exact b.rec (motive := fun c M _ => (withAmpleMass R h K).Built (Q <| other am.axes ·) c (other 𝔸 M)) (fun z p => .zero ((mass _).trans z) p)
    (@fun _ M q m => .of ((other_other (𝔸' := 𝔸) M).symm ▸ q) ((mass _).trans_le m)) fun e _ _ m a b => .ext (Cox.ext_ob_iff_isExt.2 (IsExt.map e (switch 𝔸))) a b m

variable (R) in
def resize : Sheaves P :=
  have zero (M : IsomorphismClass 𝔸 R) : size h M.out = 0 ↔ M.mass = 0 := by
    obtain ⟨T, e, -, -, -, m, -, k, -⟩ := exists_copy R K same am
    rw [← m, ← T.kills_zero, k]; exact (K.sheaves reg R).kills_zero
  { K.sheaves reg R with
    T := withAmpleMass R h K
    nef := ⟨h, same.le am.nef, rfl⟩
    absorbs := by rintro _ ⟨g, -, rfl⟩; exact (am.eventually g).exists.imp fun c h => ⟨_, same.le h.2, by simp⟩
    rotate {A B C} t := by
      induction A using IsomorphismClass.ind with | _ A => induction B using IsomorphismClass.ind with | _ B => induction C using IsomorphismClass.ind with | _ C =>
      refine ⟨_, Cox.ext_ob_iff_isExt.2 (Cox.ext_ob_iff_isExt.1 t).rot, by simp [(isSize_size h).shift], fun D => ?_⟩
      simp only [Cox.killed_ob_iff, ← Mods.kills_shift (E := A.obj) 1]
      exact exists_congr fun _ => and_congr_right' <| and_congr_right' ⟨Mods.kills_iso (FinPart.shiftIso ..), Mods.kills_iso (FinPart.shiftIso ..).symm⟩
    mass_nonneg _ := size_nonneg ..
    mass_ext t := (isSize_size h).le_add t
    ext_zero z := (K.sheaves reg R).ext_zero ((zero _).1 z)
    kills_zero := (K.sheaves reg R).kills_zero.trans (zero _).symm
    koszul m M := ((K.sheaves reg R).koszul m M).imp fun _ k => ⟨k.1, (zero _).2 k.2.1, k.2.2⟩
    mass_twist {x u v M} l a b eq := by
      obtain ⟨T, e, n, H, C, m, t, -⟩ := exists_copy R K same am
      simpa only [t, m, Objects.cost, C] using T.mass_twist (u := u) (v := v) (M := e M) l (by rwa [n, H]) (by rwa [n, H]) (by rw [t, t]; exact congrArg e eq)
    cut {x M j D} l z mono d o := by
      obtain ⟨T, e, n, H, C, m, -, k, b⟩ := exists_copy R K same am
      simpa only [k, m, Objects.cost, C] using b _ _ _ (T.cut l z mono (by simp only [Objects.Dom, n, H]; exact d) ((k _ _).2 o))
    layers {u M} x y o := by
      obtain ⟨T, e, n, H, C, m, -, k, b⟩ := exists_copy R K same am
      simpa only [k, m, Objects.cost, C] using b _ _ _ (T.layers (n.ge x) (n.ge y) (o.imp fun _ => (k _ _).2)) }

theorem resize_op : (resize R K reg same am).op = (K.sheaves reg R).op := rfl

theorem resize_res : (resize R K reg same am).res = (K.sheaves reg R).res := rfl

end FormsAsCovers.Summit.Hecke
