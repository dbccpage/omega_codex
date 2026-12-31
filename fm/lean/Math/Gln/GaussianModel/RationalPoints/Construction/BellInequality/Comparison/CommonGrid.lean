import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.SumsAndGradings
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Functor
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.PieceSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι]

structure Spot.Under (σ σ' : Spot c U) : Prop where
  vars : σ'.P.vars = σ.P.vars
  probe : σ'.P.probe = σ.P.probe
  x : σ'.x = σ.x
  S : σ'.S = σ.S
  F : σ'.F = σ.F
  w : σ'.w = σ.w
  pole : σ'.pole = σ.pole
  grid : σ'.grid = σ.grid
  le : σ.P.lo ≤ σ'.P.lo

namespace Spot.Under
variable {σ σ' : Spot c U} (u : σ.Under σ') {X X' : L.Sub ι}
include u

theorem vars_eq : σ'.vars = σ.vars := by
  obtain ⟨⟨⟩⟩ := σ'; obtain ⟨⟨⟩⟩ := σ; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := u; rfl

omit [c.spectrum.Growth] in
theorem D_eq : σ'.D = σ.D := by simp only [D, u.vars, u.probe, u.x]

omit [c.spectrum.Growth] in
theorem tr_eq (k) (X : L.Sub ι) : σ'.tr k X = σ.tr k X := by
  obtain ⟨⟨⟩⟩ := σ'; obtain ⟨⟨⟩⟩ := σ; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := u; rfl

omit [c.spectrum.Growth] in
theorem unit_eq : σ'.unit = σ.unit := by simp only [unit, u.grid, u.F]

variable (h : σ.Has X) (h' : σ'.Has X')
include h h'

omit [c.spectrum.Growth] in
theorem has_inf : σ.Has (X ⊓ X') :=
  ⟨⟨Class.inf _ h.sh (u.vars ▸ h'.sh), le_inf h.bot_le ((pow_mono u.le).trans h'.bot_le), inf_le_left.trans h.le_top⟩, Class.inf _ h.on (u.S ▸ h'.on)⟩

theorem val_inf (k) : σ.val k X ⊓ σ'.val k X' = σ.val k (X ⊓ X') := by
  have l : (σ.tr k σ.P.lo ⊔ σ.residue k).pow ι ≤ (σ.tr k σ'.P.lo ⊔ σ.residue k).pow ι :=
    pow_mono (sup_le_sup_right ((σ.tr k).mono σ.has_lo.moves (u.vars ▸ σ'.has_lo.moves) u.le) _)
  rw [h.val_eq, h'.val_eq, (u.has_inf h h').val_eq, u.tr_eq, u.tr_eq, (σ.tr k).map_inf h.moves (u.vars ▸ h'.moves),
    show σ'.residue k = σ.residue k by simp only [residue, u.grid, u.pole]]
  order

theorem Φ_inf (s) : σ.Φ s X ⊓ σ'.Φ s X' = σ.Φ s (X ⊓ X') := by
  rw [Φ, Φ, Φ, values_eq fun _ => h, values_eq fun _ => h', values_eq fun _ => u.has_inf h h', u.vars_eq, ← inf_inf_distrib_left, ← Finset.inf_inf]
  refine congrArg _ (Finset.inf_congr rfl fun k _ => ?_)
  have := h'.indep_J k
  rw [Pi.inf_apply, ← u.val_inf h h']; rw [u.grid, u.F] at this ⊢
  simpa only [sup_comm] using (inf_sup_pow (h.indep_J k) this).symm

theorem H_inf (a : ℝ) : σ.H (a + σ.P.form σ.x) X ⊓ σ'.H (a + σ'.P.form σ'.x) X' = σ.H (a + σ.P.form σ.x) (X ⊓ X') := by
  have e (σ : Spot c U) {X : L.Sub ι} (h : σ.Has X) : σ.movingSubsheaf X = (σ.P.vars.ev σ.D σ.P.bot ⊔ σ.pole.B.pow ι) ⊓ σ.P.vars.ev σ.D X := by
    rw [sup_inf_assoc_of_le _ ((σ.P.vars.ev σ.D).mono σ.has_bot.moves h.moves h.bot_le), inf_comm]; rfl
  have m : σ.movingSubsheaf (X ⊓ X') = σ.movingSubsheaf X ⊓ σ'.movingSubsheaf X' := by
    have := sup_le_sup_right ((σ.P.vars.ev σ.D).mono σ.has_bot.moves (u.vars ▸ σ'.has_bot.moves) (pow_mono u.le)) (σ.pole.B.pow ι)
    rw [e σ h, e σ' h', e σ (u.has_inf h h'), u.D_eq, u.vars, u.pole, (σ.P.vars.ev σ.D).map_inf h.moves (u.vars ▸ h'.moves), inf_inf_inf_comm, inf_eq_left.2 this]
  have v : σ'.van (a + σ'.P.form σ'.x) = σ.van (a + σ.P.form σ.x) := by
    simp only [van, width, add_sub_cancel_right, u.D_eq, u.vars, u.pole, u.F, u.grid, u.w]
  simp only [H, sec, v, m, u.F, u.w, Axis.Γ_inf]; order

end Spot.Under

variable [FiniteDimensional ℝ U]

@[reducible] def PolesAndGrids.master {S} (τ : PolesAndGrids c S) (W : Stages c U I) (h : W.sites = S) (x : U) : Master W :=
  ⟨⟨τ.F, τ.w, τ.pole, τ.Γ, τ.𝒱, τ.grid, τ.sites, τ.countable, h ▸ τ.disjoint, τ.subset, τ.nonempty, τ.on, τ.good, τ.dom, τ.lt_w, τ.w_lt, τ.order, τ.wide, τ.thin⟩,
    x, fun n j => (W n j).form⟩

namespace Stages

structure Comparison (V W₀ W : Stages c U I) extends CommonGrading V W₀ W where
  τ : PolesAndGrids c V.sites
  x : U
  N : Submodule ℝ c.spectrum.N
  [isProbeSpace₂ : IsProbeSpace N]
  mem (f : Form U) (v) : f.kappa x v ∈ N
  same₀ : W₀.sites = V.sites ∧ ∀ n j, (W₀ n j).probe = (V n (over₀ n j)).probe
  same : W.sites = V.sites ∧ ∀ n j, (W n j).probe = (V n (over₁ n j)).probe
  lo_le (n j) : (V n (over₁ n j)).lo ≤ (W n j).lo
  hi_le (n j) : (W n j).hi ≤ (V n (over₁ n j)).hi
  spans (n) : toCommonGrading.Spans n

attribute [instance] Comparison.isProbeSpace₂

namespace Comparison
variable {V W₀ W : Stages c U I} (C : Comparison V W₀ W) (A : ℝ) (i : C.τ.Index I)

abbrev M := C.τ.master V rfl C.x
abbrev M₀ := C.τ.master W₀ C.same₀.1 C.x
abbrev M₁ := C.τ.master W C.same.1 C.x
abbrev S : Stages c (U × C.N) (C.τ.Index I) := C.M.stages C.N (C.M.first A)
abbrev S₀ : Stages c (U × C.N) (C.τ.Index I) := C.M₀.stages C.N (C.M₀.first A)
abbrev S₁ : Stages c (U × C.N) (C.τ.Index I) := C.M₁.stages C.N (C.M₁.first A)

omit [c.spectrum.Growth] in
theorem under₀ (j) : (C.M.spot i (C.over₀ i.1 j)).Under (C.M₀.spot i j) :=
  ⟨C.vars₀ .., C.same₀.2 .., rfl, C.same₀.1, rfl, rfl, rfl, rfl, ((C.valid i.1).part_inf j).ge.trans inf_le_right⟩

omit [c.spectrum.Growth] in
theorem under₁ (j) : (C.M.spot i (C.over₁ i.1 j)).Under (C.M₁.spot i j) := ⟨C.vars .., C.same.2 .., rfl, C.same.1, rfl, rfl, rfl, rfl, C.lo_le ..⟩

omit [c.spectrum.Growth] in
theorem has_part (j) : (C.M.spot i (C.over₀ i.1 j)).Has (C.part i.1 j) := ⟨(C.fin_part ..).toHas, On.mono (C.on_part ..) C.same.1.le⟩

@[reducible] def apply (w : (V i.1).J → ℝ) (Θ : (V i.1).J → Spot c U → L.Sub Unit → L.Sub Unit) : Regrading (L.Sub Unit) (W₀ i.1).J (W i.1).J (V i.1).J :=
  ⟨C.over₀ i.1, C.over₁ i.1, w, fun m => Θ m (C.M.spot i m) (V i.1 m).lo, fun m => Θ m (C.M.spot i m) (V i.1 m).hi,
    fun j => Θ (C.over₀ i.1 j) (C.M.spot i (C.over₀ i.1 j)) (C.part i.1 j), fun j => Θ (C.over₀ i.1 j) (C.M₀.spot i j) (W₀ i.1 j).lo,
    fun j => Θ (C.over₀ i.1 j) (C.M₀.spot i j) (W₀ i.1 j).hi, fun j => Θ (C.over₁ i.1 j) (C.M₁.spot i j) (W i.1 j).lo,
    fun j => Θ (C.over₁ i.1 j) (C.M₁.spot i j) (W i.1 j).hi⟩

theorem valid_apply (w) {Θ : (V i.1).J → Spot c U → L.Sub Unit → L.Sub Unit}
    (h : ∀ m {σ σ' X X'}, σ.Under σ' → σ.Has X → σ'.Has X' → Θ m σ X ⊓ Θ m σ' X' = Θ m σ (X ⊓ X')) : (C.apply i w Θ).Valid := by
  have v := C.valid i.1
  have mono (m) (σ : Spot c U) : Θ m σ σ.P.lo ≤ Θ m σ σ.P.hi := by
    rw [← inf_eq_left, h m ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl⟩ σ.has_lo σ.has_hi, inf_eq_left.2 σ.P.lo_le_hi]
  refine ⟨fun m => mono m (C.M.spot i m), fun j => ?_, fun j => ?_, fun j => ?_, fun j => mono _ (C.M₀.spot i j), fun j => mono _ (C.M₁.spot i j),
    fun m => (v.fills₀ m).map (Θ m (C.M.spot i m)) fun j e => ?_, fun m => (v.fills m).map (Θ m (C.M.spot i m)) fun j e => ?_⟩
  · exact inf_eq_left.1 ((h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl⟩ (C.has_part i j) (Spot.has_hi _)).trans (congrArg _ (inf_eq_left.2 (v.part_le_top j))))
  · exact inf_eq_left.1 ((h _ (C.under₀ i j) (C.has_part i j) (Spot.has_hi _)).trans (congrArg _ (inf_eq_left.2 (v.part_le j))))
  · exact (h _ (C.under₀ i j) (C.has_part i j) (Spot.has_lo _)).trans (congrArg _ (v.part_inf j))
  · obtain rfl : C.over₀ i.1 j = m := by simpa using e
    exact ⟨h _ (C.under₀ i j) (Spot.has_hi _) (Spot.has_lo _), h _ (C.under₀ i j) (Spot.has_hi _) (Spot.has_hi _)⟩
  · obtain rfl : C.over₁ i.1 j = m := by simpa using e
    exact ⟨h _ (C.under₁ i j) (Spot.has_hi _) (Spot.has_lo _), h _ (C.under₁ i j) (Spot.has_hi _) (Spot.has_hi _)⟩

def twist (f : Form U) (p : U × C.N) : U × C.N := (p.1, p.2 + ⟨f.kappa C.x p.1, C.mem ..⟩)

omit [c.spectrum.Growth] in
theorem twist_surjective (f) : (C.twist f).Surjective := fun p => ⟨(p.1, p.2 - ⟨f.kappa C.x p.1, C.mem ..⟩), by simp [twist]⟩

theorem probe_twist_eq_probe_over_zero (j p) :
    (C.S₀ A i j).probe (C.twist ((W₀ i.1 j).form - (V i.1 (C.over₀ i.1 j)).form) p) = (C.S A i (C.over₀ i.1 j)).probe p := by
  simp only [Spot.testMap_eq_update, twist, C.same₀.2]; congr 1; simp; abel

theorem probe_twist_eq_probe_over_one (j p) :
    (C.S₁ A i j).probe (C.twist ((W i.1 j).form - (V i.1 (C.over₁ i.1 j)).form) p) = (C.S A i (C.over₁ i.1 j)).probe p := by
  simp only [Spot.testMap_eq_update, twist, C.same.2]; congr 1; simp; abel

@[reducible] def values : CommonGrading (C.S A) (C.S₀ A) (C.S₁ A) where
  over₀ i := C.over₀ i.1
  over₁ i := C.over₁ i.1
  part i j := (C.M.spot i (C.over₀ i.1 j)).Φ ((C.τ.grid i.2.2).even A) (C.part i.1 j)
  sites₀ := Set.union_subset_union_left _ C.sites₀
  sites := Set.union_subset_union_left _ C.sites
  on_part i j := Spot.on_values (fun _ => C.has_part i j) (C.sites.trans Set.subset_union_left) ((C.τ.subset _).trans Set.subset_union_right)
    (On.mono (C.τ.on _) fun _ h => .inr h.1)
  vars₀ i j := (C.under₀ i j).vars_eq
  vars i j := (C.under₁ i j).vars_eq
  probe_over_base i j := ((C.twist_surjective _).range_comp _).symm.trans (congrArg _ (funext (C.probe_twist_eq_probe_over_zero A i j)))
  probe i j := ((C.twist_surjective _).range_comp _).symm.trans (congrArg _ (funext (C.probe_twist_eq_probe_over_one A i j)))
  weight₀ i j := congrArg (· * _) (C.weight₀ i.1 j)
  weight i j := congrArg (· * _) (C.weight i.1 j)
  fin_part i j :=
    have h := C.has_part i j
    ⟨⟨Spot.sh_values fun _ => h, Spot.pow_Φ_lo.trans_le (Spot.Φ_mono (Spot.has_bot _) h h.bot_le), (Spot.Φ_mono h (Spot.has_top _) h.le_top).trans Spot.pow_Φ_hi.ge⟩,
      fun p => by simp only [Spot.testMap_eq_update]; exact Spot.fin_values (fun _ => h) (fun _ => (C.fin_part ..).fin _) _⟩
  valid i := by
    exact C.valid_apply i (C.S A i).weight (Θ := fun _ σ X => Spot.Φ σ ((C.τ.grid i.2.2).even A) X) fun _ _ _ _ _ u h h' => Spot.Under.Φ_inf u h h' _

variable {A i}

theorem spans_values (f : C.M.Fine (C.M.first A) i) : (C.values A).Spans i := by
  have v := (C.values A).valid i
  refine ⟨fun j => eq_of_le_of_rk_le (sup_le (v.part_le j) (v.le₀ j)) ?_, fun j p => ?_⟩
  · have r := f.room (C.over₀ i.1 j)
    have e {σ : Spot c U} {s} (r : σ.Room s) {X : L.Sub Unit} (h : σ.Has X) : rk (σ.Φ s X) - rk (σ.Φ s σ.P.lo) = σ.unit * s.card * (rk X - rk σ.P.lo) := by
      rw [Spot.rk_values (fun _ => h) r, Spot.rk_values (fun _ => σ.has_lo) r]; simp only [Finset.sum_const, nsmul_eq_mul, Piece.rk]; ring
    have a := e r (C.has_part i j)
    have b := e (σ := C.M₀.spot i j) r (Spot.has_hi _)
    have m := (rk_sup_add_inf _ _).symm.trans (congrArg (_ + rk ·) (v.part_inf j))
    have m' := (rk_sup_add_inf _ _).symm.trans (congrArg₂ (rk · + rk ·) ((C.spans i.1).sup j) ((C.valid i.1).part_inf j))
    rw [(C.under₀ i j).unit_eq] at b
    dsimp only [Master.first] at a b m m' ⊢
    linear_combination m - a + b - (C.M.spot i (C.over₀ i.1 j)).unit * ((C.τ.grid i.2.2).even A).card * m'
  · have r := f.room (C.over₀ i.1 j)
    have u := C.under₀ i j
    have h := C.fin_part i.1 j
    have a := Spot.deg_values (fun _ => Spot.has_lo _) (fun _ => C.has_part i j) (fun _ => (Piece.fin_lo _).isSubbundlePair_of_fin h ((pow_unit _).ge.trans h.bot_le) p.1) r
    have b := Spot.deg_values (σ := C.M₀.spot i j) (fun _ => Spot.has_lo _) (fun _ => Spot.has_hi _) (fun _ => (W₀ i.1 j).subq p.1) r
    rw [u.vars_eq, u.unit_eq, u.probe, u.vars] at b
    simp only [Spot.testMap_eq_update]
    exact (b _).trans_le (le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => (C.spans i.1).deg j p.1) (Spot.unit_pos _).le) (a _).ge)

end Comparison
end Stages
end GaussianFoundations.Points.Construction.Flat
