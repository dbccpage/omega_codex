import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.DirectImage

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Model.Hom.Extends
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Finset FormsAsCovers.Summit.Transport Filter Topology
open GaussianFoundations.Laurent (OpField)
open Grand.Variety (Consts HasPoints)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Summit.Transport.Frame (rowModuleFunctor rowsOf pointsIso irreg)
open Grand.Limit (Divisors IsConvex)

variable {P P' K A A' R : Type} [Divisors P] [Divisors P'] {d : ℕ} {pull : (P → ℝ) → P' → ℝ} {X : Summit.Model P d} {X' : Summit.Model P' d} {H : (Summit.convex P).Convex}
  {H' : (Summit.convex P').Convex} [OpField K] [Algebra ℚ K] [OpField A] [Consts K A] [HasPoints K A] [OpField A'] [Consts K A'] [HasPoints K A'] [Ring R] [BigLength R]
  {f : X.Hom X' pull} {c : Summit.Change X.k X.F K A} {c' : Summit.Change X'.k X'.F K A'} (e : f.Extends c c') (dom : pull H.1 ∈ Deg H')

local notation "𝐘" => Model.Over.mk (X := X) K A c
local notation "𝐙" => Model.Over.mk (X := X') K A' c'
local notation "↟" => IsPull.deg (Model.Hom.isPull f) dom

structure IsDirect (E : (𝐙.all.axes H').Mod R) (F : (𝐘.all.axes H).Mod R) : Prop where
  rows (a) : F.obj.hl a = E.obj.hl (↟ a)
  iso (j) : Nonempty (coh j F ≅ (e.map dom).res (coh j E))

theorem isAmple_smul (Y : X.Over) {t : ℝ} (p : 0 < t) : IsAmple (Y.all.rich H) (t • (Y.all.axes H).h) := ⟨t, p, by rw [sub_self]; exact zero_mem _⟩

theorem exists_isDirect (E : (𝐙.all.axes H').Mod R) : ∃ F, e.IsDirect dom E F :=
  (Fibres.Polytope.exists_direct (isAmple_smul (H := H) 𝐘 one_pos) (e.isProper dom).axes E).imp fun _ h => ⟨h.1, h.2⟩

omit [OpField K] [Algebra ℚ K] in
theorem dom_deg {Y : X.Over} (Y' : X'.Over) {h a} (k : Dom (Y.all.rich H) h a) : Dom (Y'.all.rich H') (↟ h) (↟ a) :=
  ⟨by rw [← map_add]; exact f.isPull.convex k.1, by rw [← map_sub]; exact f.isPull.convex k.2⟩

namespace IsDirect
variable {e dom}

section
variable {E : ((Model.Over.mk (X := X') K A' c').all.axes H').Mod R} {F} (k : e.IsDirect dom E F) {h a b g : Deg H}
include k

theorem chi_eq : F.obj.chi = E.obj.chi ∘ ↟ := funext fun a => by simp only [Function.comp_apply, Large.chi, k.rows]

theorem row_eq (a) : Tests.Mods.row F a = Tests.Mods.row E (↟ a) := congrArg (fun x => (finiteSupportSum x).toReal) (k.rows a)

theorem size_eq (h) : Transport.size h F = Transport.size (↟ h) E := by simp only [size_eq_sum, k.row_eq, map_nsmul]

theorem len_eq (j a) : len ((coh j F).obj a) = len ((coh j E).obj (↟ a)) := len_congr ((GrMod.eval _ _ a).mapIso (k.iso j).some)

theorem irreg_eq (a) : irreg F a = irreg E (↟ a) := congrArg₂ (· - ·) (k.row_eq a) (k.len_eq 0 a)

theorem rank_eq (j) {x} (m : x ∈ 𝐘.all.deg H (b - a)) : rank ((coh j F).act a b x) = rank ((coh j E).act (↟ a) (↟ b) ((e.map dom).alg x)) := by
  obtain ⟨i⟩ := k.iso j
  have this (a) : IsIso (i.hom.app a) := ((GrMod.eval _ _ a).mapIso i).isIso_hom
  have same := congrArg rank (i.hom.comm a b x)
  rw [rank_comp_mono, rank_epi_comp] at same
  exact Eq.trans (by first | exact same | exact same.symm) (congrArg rank (GrMod.restrict_act (e.map dom).deg _ (e.map dom).alg_mem (coh j E) m))

theorem loss_eq (h) {x} (m : x ∈ 𝐘.all.deg H g) : loss h g x F = loss (↟ h) (↟ g) ((e.map dom).alg x) E := sum_congr rfl fun n _ => tsum_congr fun j => by
  rw [← map_nsmul, ← map_add, isoError_eq, isoError_eq, k.len_eq, k.len_eq, k.rank_eq j (by simpa using m)]

theorem loss_of (h) {s} (m : s ∈ 𝐘.all.sec g) : loss h g (𝐘.all.of g s) F = loss (↟ h) (↟ g) (𝐙.all.of (↟ g) (e.ring s)) E :=
  (k.loss_eq h (Tests.Filtration.of_mem ..)).trans (congrArg (loss _ _ · E) ((e.map dom).alg_of m))

end

variable {E : (Model.Over.mk (X := X') K A' c').Cx H'} {F : (Model.Over.mk (X := X) K A c).Cx H} (k : e.IsDirect dom E F) {h g : Deg H}
include k

theorem along_eq (h) (pos : 0 ≤ g.1) : along h g F = along (↟ h) (↟ g) E := by rw [Transport.along, k.loss_of h (𝐘.all.one pos), map_one]

theorem thin_le (h g) : thin (injective 𝐘 H) h g F ≤ thin (injective 𝐙 H') (↟ h) (↟ g) E := thin_le_of (thin_nonneg ..) fun _ ⟨_, _, m, unit, same⟩ mem =>
  (k.loss_eq h mem).trans_le (loss_le_thin ⟨_, _, (e.map dom).mem m, unit.map _, same ▸ ((e.map dom).alg_of m).symm⟩ ((e.map dom).alg_mem _ _ mem))

theorem thinAt_le (h θ) : thinAt h θ F ≤ thinAt (↟ h) θ E := by simpa only [map_smul] using k.thin_le h (θ • h)

theorem thin_eq (h) (onto : ∀ s ∈ 𝐙.all.sec (pull g), IsUnit s → ∃ t ∈ 𝐘.all.sec g, IsUnit t ∧ e.ring t = s) :
    thin (injective 𝐘 H) h g F = thin (injective 𝐙 H') (↟ h) (↟ g) E := (k.thin_le h g).antisymm <| thin_le_of (thin_nonneg ..) fun x ⟨_, s, m, unit, first⟩ mem => by
  obtain ⟨t, m, unit, same⟩ := onto _ (Tests.Filtration.value_mem mem) (by rwa [← first, Tests.Filtration.value_of m])
  rw [← Tests.Filtration.of_value mem, ← same, ← k.loss_of h m]
  exact loss_le_thin ⟨_, _, m, unit, rfl⟩ (Tests.Filtration.of_mem ..)

theorem thick (t : IsThick E) : IsThick F := by
  obtain ⟨x, p, l⟩ := ((eventually_gt_atTop 0).and ((isAmple_smul (H := H') 𝐙 one_pos).eventually (↟ ((Summit.convex P).polar H)))).exists
  rw [one_smul] at l
  have am := isAmple_smul (H := H') 𝐙 p; have := cost_twist_constant_pos d 1
  refine squeeze_zero' (.of_forall fun _ => thin_nonneg ..) ?_ (mul_zero (cost d 1 * (1 + cost d 1)) ▸ ((isThick_iff am).1 t).const_mul _)
  filter_upwards [Ioc_mem_nhdsGT one_half_pos] with θ m
  grw [k.thinAt_le, thinAt, Transport.thin_le (K := 1) am.nef (by rwa [one_smul]), Fibres.Polytope.thin_le_at am.nef (l.smul m.1.le) m.2, mul_assoc]

theorem fine {D D' h'} (fine : IsFine D' h' E) (le : IsConvex (h'.1 - pull h.1)) (sub : ∀ Z ∈ D, pull Z ∈ D') : IsFine D h F := by
  have up {a} (l : Dom (𝐘.all.rich H) h a) : Dom (𝐙.all.rich H') h' (↟ a) := .mono (h := ↟ h) (dom_deg (f := f) dom _ l) (by exact le)
  let φ := e.map dom
  refine ⟨fun a l j n => (congrFun (k.rows a) j).trans (fine.regular (up l) j n), k.thick fine.thick,
    ⟨rowsOf F, ⟨fun _ => (pointsIso _).inv.app _, fun _ _ _ => (pointsIso _).inv.naturality _⟩, fun a l => ⟨((pointsIso _).app _).isIso_inv.epi_of_iso, ?_⟩⟩, fun Z m a x b y sum => ?_⟩
  · have i := (rowModuleFunctor _ _).mapIso (k.iso 0).some
    have : IsIso (i.hom.app a) := ((GrMod.eval _ _ a).mapIso i).isIso_hom
    refine Model.Over.IsOver.sub ?_ i.hom ((Rate.elen_kernel_eq_Rk _).symm.trans (elength_zero (isZero_kernel_of_mono _)))
    refine (fine.lies.rows (up l)).imp fun n ⟨ι, null, act⟩ => ⟨ι, null, fun z v => .trans (congrArg (fun u => ι ((Transport.Frame.points _).map (InducedCategory.Hom.hom u) v)) ?_) (act z v)⟩
    exact (GrMod.restrict_act φ.deg φ.alg φ.alg_mem (coh 0 E) (Tests.Filtration.of_mem (F := 𝐘.all) (a - a) _)).trans
      (congrArg _ ((φ.alg_of (Model.Over.const_mem_sub z a)).trans (congrArg₂ 𝐙.all.of (map_sub ..) (e.ring_const z))))
  by_cases one : 1 ∈ 𝐘.all.sec ↑(b - a)
  · rw [k.rank_eq 0 (Tests.Filtration.of_mem ..), φ.alg_of one, map_one, map_sub]
    exact fine.lies.kills _ (sub Z m) _ (up x) _ (up y) ((f.isPull.linear.map_add ..).symm.trans (congrArg pull sum))
  simp only [Tests.Filtration.of, one, dite_false]; simp

end IsDirect

theorem _root_.FormsAsCovers.Summit.Model.Over.exists_again {Y : X.Over} {H' : (Summit.convex P).Convex} (dom : H.1 ∈ Deg H') (E : Y.Cx H') :
    ∃ F : Y.Cx H, ∀ (h : Deg H) (h' : Deg H'), h.1 = h'.1 → F.obj.chi h = E.obj.chi h' ∧ Transport.size h F = Transport.size h' E ∧
      (∀ θ, thinAt h θ F = thinAt h' θ E) ∧ ∀ D, IsFine D h' E → IsFine D h F := by
  obtain ⟨F, k⟩ := Y.again.exists_isDirect (H := H) dom E
  refine ⟨F, fun h h' same => ?_⟩
  obtain rfl : (Hom.refl X).isPull.deg (H := H) dom h = h' := Subtype.ext same
  refine ⟨congrFun k.chi_eq h, k.size_eq h, fun θ => k.thin_eq (g := θ • h) h fun s m unit => ⟨s, m, unit, funext fun n => ?_⟩,
    fun D fine => k.fine fine (Grand.Limit.IsConvex.zero.congr fun _ => (sub_self _).symm) fun _ => id⟩
  obtain ⟨t, rep⟩ := GaussianFoundations.Laurent.UltraPower.mk_surjective _ (s n)
  change GaussianFoundations.Laurent.UltraPower.map _ _ (s n) = _
  rw [← rep]; exact GaussianFoundations.Laurent.UltraPower.map_mk ..

end FormsAsCovers.Summit.Model.Hom.Extends
