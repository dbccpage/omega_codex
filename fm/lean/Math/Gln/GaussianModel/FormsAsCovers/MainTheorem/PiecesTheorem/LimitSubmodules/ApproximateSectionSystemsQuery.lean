import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.InnerMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.Pencil
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.UnionsOfImages
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.Defs

noncomputable section
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over
open Products (power GradedSubmodules Shifted)
open Products.Rough (wide limitNearSectionAct limVec)
open Products.Lat (Stage Mult Presented Leg Query Dir)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex}

section
variable {Y : X.Over} {M : Y.Mod H} (L : Flat fun _ => M) {a b e : Deg H} {s t : Y.flat.Fn}

omit [NeZero d]

theorem wideMul_add_apply (V : Wide Y H) (m : s ∈ Y.wideSec ↑(b - a)) (k : t ∈ Y.wideSec ↑(b - a)) (v) : nearSectionMul V a b (s + t) v = nearSectionMul V a b s v + nearSectionMul V a b t v := by
  rw [nearSectionMul, Y.wide.of_add m k, map_add]; rfl

def oddMap (space : ∀ a, IsLat Y.C (M.obj a)) (m : s ∈ Y.wideSec e) : Shifted (spread L.mod) e := ⟨fun a b => limitNearSectionAct L a b (od s), by
  rintro a b _ _ rfl rfl x v
  obtain ⟨t, k, eq⟩ : ∃ t ∈ Y.flat.all.sec ↑(b - a), ∀ a' b', b' - a' = b - a → (spread L.mod).act a' b' x = mul (spread L.mod) a' b' t := by
    obtain ⟨t, k, eq⟩ := Tests.Filtration.exists_of (DirectSum.decompose (Y.flat.all.deg H) x (b - a)).2
    exact ⟨t, k, fun a' b' e => by rw [mul, e, eq, ← e, RamanujanBound.GrMod.act_decompose]⟩
  have deg := add_sub_add_right_eq_sub b a e
  have even : Y.flat.fn (Y.flat.toEven t) ∈ Y.wideSec ↑(b - a) := (Y.flatMap H).mem (toEven_mem k)
  replace m (a : Deg H) : od s ∈ Y.wideSec ↑(a + e - a) := by rw [add_sub_cancel_left]; exact auxMap_mem m
  rw [eq _ _ rfl, eq _ _ deg, Products.Rough.mul_spread L k, Products.Rough.mul_spread L (deg ▸ k)]
  exact (Free.act_act L even (m _) v).trans (.trans (by rw [fn_toEven, (evenEmbedding_apart_oddEmbedding ..).commute.eq]; rfl) (Free.act_act L (m _) (deg ▸ even) v).symm)⟩

theorem Lim.sends_pow {κ : Type} [Fintype κ] [DecidableEq κ] {V : Wide Y H} (A : Lim M V) {act p q r} (f : Products.Rough.Copy (Y' := Y.flat) 1 M ⟨V.obj, act, p, q, r⟩)
    (h : ∀ u : Shifted M e, A.Sends (u.app a b) ((f.hom u).app a b)) (u : Shifted (power M κ) e) : (A.pow κ).Sends (u.app a b) (((f.pow κ).hom u).app a b) := fun v => funext fun i => by
  refine (LinearMap.sum_apply ..).trans ((Finset.sum_congr rfl fun j _ => h _ (v · j)).trans ((map_sum ..).symm.trans (congrArg _ (funext fun q => ?_))))
  conv_rhs => beta_reduce; rw [← Finset.univ_sum_single (v q), map_sum, Finset.sum_apply]
  rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ => congrArg (u.app a b · i) (by rw [LinearMap.coe_single]; congr!)

theorem od_steady_center (z : Subring.center Y.Ring) : od (Y.steady z) = Y.steady z := by
  obtain ⟨θ, -, -, e⟩ := exists_odd (Y := Y) fun _ _ : Unit => Y.steady z
  rw [e () (), Units.mul_inv_eq_iff_eq_mul]; exact Subring.mem_center_iff.1 (seq_central fun _ => z.2) _

end

variable {F : Products.Lat.Frame ι X H} (E : Stage F)

omit [NeZero d] in
theorem vertex_eq (x : F.Axis) (t : ℚ≥0) (j n) : (E.vertex x t j).1 n = Products.Lat.unit _ ((t : ℚ) • x.Q.vertex n j) :=
  Subtype.ext (by simp [Stage.vertex, Stage.form, Products.Lat.unit, Products.Lat.Poly.monomial, Pi.single_apply, apply_ite])

structure Ready : Prop where
  full : F.IsFull
  taut (n) : IsTaut (E.M n)

namespace Ready
variable {E} (h : Ready E) (ν ν' : Mult ι) (n : ι) {a b : Deg H}

abbrev flat := (h.taut n).flat F.big

theorem exists_ultra : ∃ U : Transport.Ultra F.n₀ tripleUltrafilter (E.M n) (spread (h.flat n).mod), ∀ a b u v, U.lim a b u (limVec _ a v) = limVec _ b fun q => u q (v q) :=
  have := (h.taut n).space; Products.Rough.exists_sends _ _ F.big (h.taut n).thick

def sheaf : (E.Y n).Sheaf H := ⟨E.M n, (h.taut n).1, E.isTame.regular n, (E.isTame.regular n).thick ((h.taut n).isOver · |>.finite) (E.isTame.thick n)⟩

theorem tidy : (h.sheaf n).IsTidy (N := E.M n) (𝟙 _) := ⟨fun _ _ => IsIso.id _, fun _ => (h.taut n).steady _, (h.taut n).thick, id⟩

def load : Products.Bridges.Load F.n₀ (E.M n) := ⟨Products.Rough.copyOfUltra (h.exists_ultra n).choose, one_pos, fun _ _ _ _ _ l => by
  rw [← (h.exists_ultra n).choose.scalar l]; exact congrArg ModuleCat.Hom.hom ((h.exists_ultra n).choose.comp (fun _ => 𝟙 _) _),
  Products.Rough.isSheaf_of ((h.tidy n).flat (h.flat n) F.big).spread⟩

theorem light : Products.Bridges.AreLight h.load 0 := .of_forall fun n =>
  have k := (h.tidy n).isLike (h.flat n) F.big; ⟨fun c => by simp only [zero_mul, zero_div, add_zero]; exact (k.size c).trans_le (one_mul _).ge, fun a b c e => (k.kernels a b c e).mono (one_mul _).ge⟩

abbrev stage : Stage F := ⟨(E.Y · |>.flat), E.unit, (spread <| h.flat · |>.mod), E.pos, by simpa only [load, one_mul] using (h.light.stage h.full).isTame⟩

def copy : Products.Lat.Copy E h.stage := .ofLevels (h.load · |>.copy) (fun n => (div_self (E.pos n).ne').symm) (h.load · |>.keeps)

abbrev all : Wide (E.Y n) H := power (power (wide (h.flat n)) (Fin (ν'.q n))) (Fin (ν.q n))

def lim : Lim (((E.pow ν').pow ν).M n) (h.all ν ν' n) := ((spreadLim _ F.big (h.taut n)).pow _).pow _

theorem sends {e} (u : ((E.pow ν').pow ν).Endo e) (a b) : (h.lim ν ν' n).Sends ((u.u n).app a b) (((((h.copy.pow ν').pow ν).endo u).u n).app a b) :=
  have one := (spreadLim (h.flat n) F.big (h.taut n)).sends_pow (κ := Fin (ν'.q n)) (a := a) (b := b) (e := u.shift n) (Products.Rough.copyOfUltra (h.exists_ultra n).choose)
    fun u => (h.exists_ultra n).choose_spec a b fun _ => ModuleCat.ofHom (u.app a b)
  ((spreadLim (h.flat n) F.big (h.taut n)).pow _).sends_pow (κ := Fin (ν.q n)) ((Products.Rough.copyOfUltra (h.exists_ultra n).choose).pow (Fin (ν'.q n))) one (u.u n)

theorem act_unit {φ : X.E F.n₀} (l : ∀ p, X.val F.n₀ p φ ≤ (b - a).1 p) (v) :
    mul (((h.stage.pow ν').pow ν).M n) a b (Products.Lat.unit (E.Y n).flat φ).1 v = nearSectionMul (h.all ν ν' n) a b ((E.Y n).steady (Products.Lat.unit (E.Y n) φ)) v := funext₂ fun i j => by
  obtain ⟨x, e⟩ := (h.flat n).lim_surjective (v i j)
  have m := Products.Lat.unit_mem (E.Y n) l
  change mul (spread (h.flat n).mod) a b (Transport.fixed _ _) (v i j) = Free.act _ a b _ (v i j)
  rw [← (h.exists_ultra n).choose.scalar l, ← e]
  exact ((h.exists_ultra n).choose_spec ..).trans (Free.act_lim _ (fun _ => m) (steady_mem m) x).symm

theorem sends_vertex (x : F.Axis) (t j a) : (h.lim ν ν' n).Sends (((((E.pow ν').pow ν).vertex x t j).endo.u n).app a (a + F.deg (x.i.by t) n))
    (((((h.stage.pow ν').pow ν).vertex x t j).endo.u n).app a (a + F.deg (x.i.by t) n)) := fun v => by
  have l (p) : X.val F.n₀ p ((t : ℚ) • x.Q.vertex n j) ≤ (a + F.deg (x.i.by t) n - a).1 p := by
    rw [add_sub_cancel_left, F.deg_by, x.eq, map_rat_smul]; exact mul_le_mul_of_nonneg_left ((x.Q.greatest n p).2 ⟨j, rfl⟩) (by positivity)
  have m := Products.Lat.unit_mem (E.Y n) l
  have e := (h.act_unit ν ν' n l ((h.lim ν ν' n).vec a v)).trans ((h.lim ν ν' n).act (fun _ => m) (steady_mem m) v)
  rw [mul, mul, add_sub_cancel_left] at e; simp only [Stage.Scalar.endo, vertex_eq]; exact e

def Follows (N : ((E.pow ν').pow ν).Sub) (N' : ((h.stage.pow ν').pow ν).Sub) : Prop := ∀ n, HasSmallDefect (N n) ∧ ∀ a, (h.lim ν ν' n).Fills ((N n).1 a) ((N' n).1 a)

include h in
theorem taut_pow : IsTaut (((E.pow ν').pow ν).M n) :=
  ((h.taut n).of_reach ((E.pow ν').isTame.plain n) (Products.Lat.reach_power _)).of_reach (((E.pow ν').pow ν).isTame.plain n) (Products.Lat.reach_power _)

theorem follows (r : Presented ((E.pow ν').pow ν)) (s t) : h.Follows ν ν' (Products.Generic.relations r s t) (Products.Generic.relations (r.copy ((h.copy.pow ν').pow ν)) s t) := by
  have := (h.taut_pow ν ν' · |>.space)
  have top : h.Follows ν ν' ⊤ ⊤ := fun n => ⟨(tendsToZeroOnNarrowUnits_both (h.taut_pow ν ν' n)).1, fun _ => Lim.fills_top⟩
  have divide {N N'} (k : h.Follows ν ν' N N') (x t) : h.Follows ν ν' (Products.Generic.divide x t N) (Products.Generic.divide x t N') := by
    unfold Products.Generic.divide
    induction (Finset.univ : Finset (Fin (x.r + 1))) using Finset.cons_induction with
    | empty => exact top
    | cons j _ _ ih =>
    rw [Finset.inf_cons, Finset.inf_cons]
    exact fun n => ⟨((k n).1.comap (h.taut_pow ν ν' n) _).inf (h.taut_pow ν ν' n) (ih n).1, fun a => ((h.sends_vertex ν ν' n x t j a).comap ((k n).2 _)).inf ((ih n).2 a)⟩
  have base : h.Follows ν ν' r.base (r.copy ((h.copy.pow ν').pow ν)).base := by
    change h.Follows ν ν' (Finset.univ.sup _) (Finset.sup (.univ : Finset (Fin r.k)) fun i => (((h.copy.pow ν').pow ν).endo (r.u (some i))).push ⊤)
    induction (Finset.univ : Finset (Fin r.k)) using Finset.cons_induction with
    | empty => exact fun n => ⟨isCalm_bot, fun _ => Lim.fills_bot⟩
    | cons j _ _ ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    exact fun n => ⟨((top n).1.map _).sup (ih n).1, fun a => ((h.sends ν ν' n (r.u (some j)) _ a).map Lim.fills_top).sup ((ih n).2 a)⟩
  exact divide (divide (N := r.ker) (N' := (r.copy ((h.copy.pow ν').pow ν)).ker) (fun n => ⟨(base n).1.comap (h.taut_pow ν ν' n) _, fun a => (h.sends ν ν' n (r.u none) a _).comap ((base n).2 _)⟩) _ _) _ _

end FormsAsCovers.Summit.Prime.Ends.Ready
