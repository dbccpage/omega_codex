import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.FirmCellProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.BoundaryMultiples
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TwoModelBrackets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GroundModelTerm

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open Prime.Inner Inner.Folding Inner.Folding.Term
open GaussianFoundations.Laurent QuaternionForms Filter Topology Finset Summit.Prime.Strong
open Generic (koszul)
open Transport.Frame (gauge_eq)
open Tests.Filtration (of_mem of_mul)
open scoped ENNReal

open CategoryTheory
open Generic (lowered act_lowered intoGround window Casts rung gauge_torsion mem_torsion)
open Products.Rough (hom_act)

variable {B : Ground} {P K : Type} [Grand.Limit.Divisors P] [OpField K] {d m : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {Q : Inner 𝕐 H A}
  {h : B.SplitsAt tripleUltrafilter} {c : B.Cell tripleUltrafilter} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {a g q x : Deg H} {η : ℝ≥0∞}

local notation "root" => Diagonal.PartialClassEmbedding.ground

theorem exists_same {R V V' M : Type} [Ring R] [AddCommGroup V] [AddCommGroup V'] [AddCommGroup M] [Module R V] [Module R V'] [Module R M] {f : V →ₗ[R] M} {g : V' →ₗ[R] M}
    (p : Function.Injective f) (q : Function.Injective g) (e : f.range = g.range) : ∃ u : V ≃ₗ[R] V', ∀ v, g (u v) = f v :=
  ⟨(LinearEquiv.ofInjective f p).trans ((LinearEquiv.ofEq _ _ e).trans (LinearEquiv.ofInjective g q).symm), fun _ => by simp⟩

theorem exists_twin {V M M' : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {𝓡} (f : Generic.Shadow V M 𝓡) (g : V ⟶ M')
    (k : ∀ a, Function.Surjective (f.app a) ∧ Function.Surjective (g.app a) ∧ (f.app a).hom.ker = (g.app a).hom.ker) : ∃ u : Generic.Shadow M M' 𝓡, ∀ a, Function.Bijective (u.app a) := by
  have each (a : 𝓡) : ∃ u : M.obj a ≃ₗ[Kᵐᵒᵖ] M'.obj a, ∀ v, u ((f.app a).hom v) = (g.app a).hom v :=
    ⟨((f.app a).hom.quotKerEquivOfSurjective (k a).1).symm.trans ((Submodule.quotEquivOfEq _ _ (k a).2.2).trans ((g.app a).hom.quotKerEquivOfSurjective (k a).2.1)), fun v => by simp⟩
  choose u val using each
  refine ⟨⟨fun a => ModuleCat.ofHom (u a).1, fun a b s mem => ModuleCat.hom_ext (LinearMap.ext ((k a).1.forall.2 fun v => ?_))⟩, (u · |>.bijective)⟩
  exact (congrArg (u b) congr($(f.comm a b mem) v).symm).trans ((val b _).trans ((hom_act g s v).trans (congrArg (M'.act a b s).hom (val a v).symm)))

theorem hull_le {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {S T} (i : a ∈ S) : (hull (V := V) S T).row a ≤ T a := fun _ l => by
  simpa using mem_hull.1 l a i 1 (sub_self a ▸ SetLike.one_mem_graded _)

theorem exists_whole {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (U : Generic.Part V) :
    ∃ g : V ⟶ Generic.Part.mod ⊤ U, ∀ a, Function.Surjective (g.app a) ∧ (g.app a).hom.ker = U.row a :=
  ⟨RamanujanBound.GrMod.homMk (fun a => ModuleCat.ofHom ((U.row a).mkQ.codRestrict _ fun v => ⟨v, trivial, rfl⟩)) fun a _ s _ => ModuleCat.hom_ext (LinearMap.ext fun v =>
    Subtype.ext ((hom_act U.proj s v).trans (hom_act (Generic.Part.map ⊤ U.proj).ι (a := a) s ⟨_, v, trivial, rfl⟩).symm)),
    fun _ => ⟨fun y => y.2.imp fun _ k => Subtype.ext k.2, (LinearMap.ker_codRestrict ..).trans (Submodule.ker_mkQ _)⟩⟩

theorem casts_twin {V V' M : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {𝓡 κ o n δ} (u : Generic.Shadow V V' 𝓡) (bij : ∀ a, Function.Bijective (u.app a))
    (cv : ∀ a : window κ g n, a.1 + o ∈ 𝓡) (l : Casts (V'.twist o) M κ g n δ) : Casts (V.twist o) M κ g n δ := by
  obtain ⟨f, small⟩ := l.near
  have same (a : 𝓡) : RamanujanBound.elen (V.obj a.1) = RamanujanBound.elen (V'.obj a.1) := RamanujanBound.objectLength_congr (LinearEquiv.ofBijective _ (bij a)).toModuleIso
  refine ⟨fun i => (same ⟨_, cv ⟨_, i⟩⟩).trans_ne (l.finite i), ⟨fun a => u.app ⟨_, cv a⟩ ≫ f.app a, fun a b s deg => ?_⟩, fun j i => le_of_eq_of_le ?_ (small j i)⟩
  · exact (congrArg (· ≫ f.app b) (u.comm ⟨_, cv a⟩ ⟨_, cv b⟩ (by rwa [add_sub_add_right_eq_sub]))).trans (congrArg (u.app ⟨_, cv a⟩ ≫ ·) (f.comm a b deg))
  have := (ModuleCat.epi_iff_surjective _).2 (bij ⟨_, cv (rung i)⟩).2
  exact congrArg₂ (fun x y : ℝ≥0∞ => x.toReal + _ - 2 * y.toReal) (same ⟨_, cv (rung i)⟩) (RamanujanBound.imageLength_epi_comp (u.app ⟨_, cv (rung i)⟩) _)

theorem Spans.lower {𝓑} (k : Q.IsLean 𝓑) : Spans (Q.under (.root 𝕐)) := fun c m a g b p q e => by
  obtain ⟨z, divides, low⟩ := Prime.exists_rooted (Y := 𝕐) p
  choose y mem same using low
  obtain rfl := funext same
  exact ⟨(y ·), mem, (k.onto c m (δ := d • g) divides q p e (q.add (p.times d)).of).imp fun _ => (congrArg Mx.rk (Inner.on_under ..)).trans_le⟩

theorem broad_root {t w} (k : 𝕏.self.IsBroad w t) : 𝕐.IsBroad w (root 𝕐 t) := by
  obtain ⟨D, E, cD, cE, le, k⟩ := k
  obtain ⟨z, divides, low⟩ := Prime.exists_rooted (Y := 𝕐) cD
  have many := (convex P).Convex.nsmul_mem cD d
  refine ⟨d • D + D, d • D + E, Grand.Limit.Divisors.add_mem many cD, Grand.Limit.Divisors.add_mem many cE, by grw [le, add_assoc], fun s mem => ?_⟩
  obtain ⟨u, lies, rfl⟩ := divides.out (D := 0) (convex P).Convex.zero_mem s (by rwa [zero_add])
  rw [zero_add] at lies
  rw [sum_mul]
  refine sum_mem fun j _ => ?_
  obtain ⟨y, mem, same⟩ := low j
  rw [← Subring.mem_center_iff.1 (z j).2, mul_assoc, ← same]
  exact 𝕐.all.mul (lies j) (Set.mem_of_eq_of_mem (map_mul (root 𝕐) y.1 t).symm (Diagonal.PartialClassEmbedding.ground_mem 𝕐 (k _ mem)))

variable (Q h c m) in
structure Raises extends Generic.Shadow ((Q.under (.root 𝕐)).module h c m) (lowered (Q.module h c m)) {a | Nef a} where
  bij (a : {a : Deg H | Nef a}) : Function.Bijective (app a)
  val {a : Deg H} (p : Nef a) (v : ((Q.under (.root 𝕐)).module h c m).obj a) : (Q.cone h c m).val p ((app ⟨a, p⟩).hom v) = ((Q.under (.root 𝕐)).cone h c m).val p v

theorem act_root (V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) {s b} (mem : s ∈ 𝕏.self.all.sec g) (e : b - a = g) :
    (lowered V).act a b (𝕏.self.all.of g s) = V.act a b (𝕐.all.of g (root 𝕐 s)) := (act_lowered V (e ▸ of_mem ..)).trans (congrArg _ ((intoGround 𝕐 H).map.alg_of mem))

variable (Q h c m) in
theorem nonempty_raises : Nonempty (Raises m Q h c) := by
  have each (a : {a : Deg H | Nef a}) : ∃ u : ((Q.under (.root 𝕐)).module h c m).obj a ≃ₗ[(Op (c.Λ m).L)ᵐᵒᵖ] (Q.module h c m).obj a,
      ∀ v, (Q.cone h c m).val a.2 (u v) = ((Q.under (.root 𝕐)).cone h c m).val a.2 v :=
    exists_same (Weak.Cone.val_injective _ a.2) (Weak.Cone.val_injective _ a.2) ((((Q.under (.root 𝕐)).cone h c m).range_val a.2).trans
      ((congrArg (fun M => Mx.img ((c.mat m M).map Q.hide)) (Q.under_one (.root 𝕐))).trans ((Q.cone h c m).range_val a.2).symm))
  choose u val using each
  refine ⟨⟨fun a => ModuleCat.ofHom (u a).1, fun a b _ deg => ?_⟩, (u · |>.bijective), fun p => val ⟨_, p⟩⟩
  obtain ⟨s, mem, rfl⟩ := Tests.Filtration.exists_of deg
  rw [act_root _ mem rfl]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => (Q.cone h c m).val_injective b.2 ((val b _).trans ((val_act _ a.2 b.2 deg v).trans (.trans ?_ (val_act _ a.2 b.2 (of_mem ..) (u a v)).symm))))
  rw [val, Tests.Filtration.value_of mem, Tests.Filtration.value_of (Diagonal.PartialClassEmbedding.ground_mem 𝕐 mem)]; rfl

namespace Raises
variable (k : Raises m Q h c) (U : Generic.Part (Q.module h c m))

def up (p : Nef a) : ((Q.under (.root 𝕐)).module h c m).obj a →ₗ[(Op (c.Λ m).L)ᵐᵒᵖ] (Q.module h c m).obj a := (k.app ⟨a, p⟩).hom

theorem act {s b} (p : Nef a) (r : Nef b) (mem : s ∈ 𝕏.self.all.sec g) (e : b - a = g) :
    k.up r ∘ₗ (((Q.under (.root 𝕐)).module h c m).act a b (𝕏.self.all.of g s)).hom = ((Q.module h c m).act a b (𝕐.all.of g (root 𝕐 s))).hom ∘ₗ k.up p :=
  congrArg ModuleCat.Hom.hom ((k.comm ⟨a, p⟩ ⟨b, r⟩ (e ▸ of_mem ..)).trans (congrArg (_ ≫ ·) (act_root _ mem e)))

def part : Generic.Part ((Q.under (.root 𝕐)).module h c m) := hull {a | Nef a} fun a => ⨅ p : Nef a, (U.row a).comap (k.up p)

theorem row (p : Nef a) : (k.part U).row a = (U.row a).comap (k.up p) := by
  refine le_antisymm (fun v l => ?_) fun v l => mem_hull.2 fun b _ _ deg => (Submodule.mem_iInf _).2 fun r => ?_
  · exact (Submodule.mem_iInf _).1 (hull_le (S := {a | Nef a}) p l) p
  obtain ⟨s, mem, rfl⟩ := Tests.Filtration.exists_of deg
  exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem congr($(k.act p r mem rfl) v) (U.keeps (of_mem ..) l))

theorem extend {ι : Type} [Fintype ι] [DecidableEq ι] {deg : ι → Deg H} {F : Q.Folding deg} {p : Q.Poles h} {Z} (ext : Lift.Extends F p Z U) :
    Lift.Extends (F.under (.root 𝕐)) (p.under (.root 𝕐)) Z (k.part U) := by
  refine ⟨fun {e} v same => ?_, fun {a u y} ⟨mem, z, pole, same⟩ v cv => ?_, fun cv => (ext.ker cv).imp fun _ => .imp fun M => .imp_right fun same => ?_, ext.range⟩
  · obtain ⟨w, val⟩ := (F.equiv h c m).surjective ((F.under (.root 𝕐)).equiv h c m v)
    rw [← val, ext.rows w same]
    refine forall_congr' fun i => ?_
    rw [k.row U (F.isConvex i), show w i = k.up (F.isConvex i) (v i) from (Q.cone h c m).val_injective (F.isConvex i) (.trans (funext fun j =>
      ((F.exists_equiv h c m).choose_spec.1 w i j).trans ((congrArg _ val).trans (((F.under (.root 𝕐)).exists_equiv h c m).choose_spec.1 v i j).symm)) (k.val _ _).symm)]
    rfl
  · have later := Nef.add cv (p.isConvex pole)
    rw [k.row U cv, k.row U later]
    refine .trans (iff_of_eq (congrArg (· ∈ U.row (a + u)) ?_)) (ext.steady pole (k.up cv v) cv)
    have := k.act cv later (Model.Over.mem_step mem a) rfl
    erw [((Q.under (.root 𝕐)).cone h c m).act_eq (of_mem ..), (Q.cone h c m).act_eq (of_mem ..)] at this
    simp only [← show z.1 = root 𝕐 y from same, Tests.Filtration.value_of (Model.Over.mem_step mem a), Tests.Filtration.value_of (Model.Over.mem_step (p.sec pole) a)] at this
    exact congr($this v)
  rw [k.row U cv, same, ← LinearMap.ker_comp]; exact congrArg _ (LinearMap.ext fun v => congrArg (Mx.lin M) (k.val cv v))

theorem twin {M} (g : (Q.under (.root 𝕐)).module h c m ⟶ M) (l : ∀ a, Function.Surjective (g.app a) ∧ (g.app a).hom.ker = (k.part U).row a) :
    ∃ u : Generic.Shadow (lowered U.quot) M {a | Nef a}, ∀ a, Function.Bijective (u.app a) := by
  refine exists_twin (M := lowered U.quot) ⟨fun a => k.app a ≫ U.proj.app a, fun a b s deg => ?_⟩ g fun a =>
    ⟨(Submodule.mkQ_surjective _).comp (k.bij a).2, (l a).1, ((l a).2.trans ((k.row U a.2).trans (congrArg _ (Submodule.ker_mkQ _).symm))).symm⟩
  rw [← Category.assoc, k.comm a b deg, act_lowered _ deg, act_lowered _ deg]; exact congrArg (k.app a ≫ ·) (U.proj.comm ..)

theorem koszul_le (𝔸 : RamanujanBound.Axes (𝕏.self.all.deg H) d) (p : Nef a) (r : Nef 𝔸.h) : koszul 𝔸 (Generic.Part.mod ⊤ (k.part U)) a ≤ koszul 𝔸 (lowered U.quot) a := by
  obtain ⟨u, bij⟩ := k.twin U _ (exists_whole (k.part U)).choose_spec
  simpa using koszul_shadow (𝔸 := 𝔸) (a := a) (δ := 0) u (fun a => ⟨(bij a).2, by rw [LinearMap.ker_eq_bot.2 (bij a).1]; simp⟩) fun n _ => p.add (r.times n)

theorem len (p : Nef a) (X Y : Submodule (Op (c.Λ m).L)ᵐᵒᵖ (((Q.under (.root 𝕐)).module h c m).obj a)) : Rk X Y = Rk (X.map (k.up p)) (Y.map (k.up p)) := (Rk.map_eq (k.bij ⟨a, p⟩).1 X Y).symm

theorem rest (p : Nef a) : Rk ⊤ ((k.part U).row a) = Rk ⊤ (U.row a) := k.row U p ▸ Rk.comap_eq (f := k.up p) (k.bij ⟨a, p⟩).2 ⊤ _

theorem casts {M κ o n δ} (cv : ∀ a : window κ g n, Nef (a.1 + o)) (l : Casts ((k.part U).quot.twist o) M κ g n δ) : Casts ((lowered U.quot).twist o) M κ g n δ :=
  let ⟨u, bij⟩ := k.twin U (k.part U).proj fun _ => ⟨Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩; casts_twin u bij cv l

theorem vanishes {U Y : Generic.Part (Q.module h c m)} (l : Vanishes U Y a q x η) (p : Nef a) (r : Nef q) : Vanishes (k.part U) (k.part Y) a q x η := fun g late ρ mem broad => by
  have cv : Nef (a + g) := (late.add r).of
  rw [Rk.map_left, k.row U cv, k.row Y p, ← Submodule.comap_comp, k.act p cv mem (add_sub_cancel_left ..), Submodule.comap_comp]
  exact (Rk.comap_le ..).trans ((Rk.map_left ..).ge.trans (l late _ (Diagonal.PartialClassEmbedding.ground_mem 𝕐 mem) (broad_root broad)))

end Raises

theorem torsion_root [Algebra ℚ Kᵐᵒᵖ] {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {U : Generic.Part V} {𝔸 : RamanujanBound.Axes (𝕏.self.all.deg H) d} {n : ℕ} (late : Nef (a + n • 𝔸.h - q))
    (l : ∀ j < n, koszul 𝔸 (lowered U.quot) (a + j • 𝔸.h) ≤ η) : Rk ((nefHull U q).row a) (U.row a) ≤ (d + 2) ^ n * η := by
  refine (((Rk.comap_le (U.row a).mkQ ..).trans (gauge_eq ..).ge).trans (gauge_torsion (A := 𝕏.self.all.rich H) (q := q) n late l)).trans' (Rk.mono (fun v k => ?_) (Submodule.ker_mkQ _).le)
  refine Submodule.mem_comap.2 (mem_torsion.2 fun b i t deg => ?_)
  rw [act_lowered _ deg]; exact (hom_act U.proj _ v).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 (mem_hull.1 k b i _ ((intoGround 𝕐 H).map.alg_mem _ _ deg)))

end FormsAsCovers.Summit.Prime.Rays.Edge
