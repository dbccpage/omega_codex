import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.VanishingFamilies
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Vanishing
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} (s : v.Stage) {c ε η : ℝ}

theorem Stage.exists_cell : ∃ ζ : Profile G, ζ ≠ 0 ∧ s.level.Fixes ζ.star ∧ tsupport ζ ⊆ interior S.nhd :=
  (s.level.thin_ne_zero.and (s.level.thin_fixes_star.and
    (s.level.thin_support (isOpen_interior.mem_nhdsSet.2 (subset_interior_iff_mem_nhdsSet.2 s.small))))).exists

def Stage.cell : Profile G := s.exists_cell.choose

theorem Stage.area_cell_pos : 0 < s.cell.area := area_pos.2 s.exists_cell.choose_spec.1

variable [IsRich Ω] [v.Pointed]

variable (v) in
@[reducible] def vanishing (ζ : Profile G) : Vanishing v.const v.field where
  Pt := {x // v.Rational x}
  generic := v.rationals
  Vanishes t := v.Vanish (t • ζ)
  mono p l a _ _ _ y i h := h.mono (le_def.2 fun g => by simpa [p.le, p.le.trans l] using mul_le_mul_of_nonneg_right l (ζ.nonneg g)) i a y
  old _ := vanish_const
  sup _ _ _ _ := .sup
  inf _ _ _ _ := .inf
  copy g _ _ _ := .copy g
  mul p p' _ _ _ y r a _ a' o h h' := by
    obtain ⟨R, c, n⟩ := y.sites
    have := HasLim.of_on c n
    convert h.mul r a a' o h' using 1
    ext; simp [p.le, p'.le, (add_pos p p').le, add_mul]
  le := v.const_le

namespace Stage

abbrev points : Hodge.Points v.const s.field := (v.vanishing s.cell).points le_rfl s.le_field

theorem eventually_frequently_of_area_lt (l : s.cell.area < c) :
    ∀ᶠ ρ in atTop, ∀ ε > 0, ∀ t > 0, ∃ᶠ p in v.pads s.level (ρ * t), s.points.HasVanishingSubspace p.1 t (c * p.2 * t ^ 2) ε := by
  obtain ⟨-, f, i⟩ := s.exists_cell.choose_spec
  obtain ⟨ρ₀, h⟩ := v.exists_vanish s.small f i l
  filter_upwards [eventually_ge_atTop ρ₀, eventually_gt_atTop 0] with ρ w r ε e t p
  have : (v.pads s.level _).NeBot := (v.polarised _ s.small).pads_neBot (mul_pos r p)
  refine (eventually_pads.2 fun T m width => ?_).frequently
  obtain ⟨E, area, h⟩ := h t p T m (by rw [width]; gcongr)
  filter_upwards [h, s.thin_fits m] with α h f
  have := area_pos.2 f.ne_zero
  refine (v.vanishing s.cell).small_codim_sys_of_vanishes (Y := (T.K · E)) _ _ ⟨fun y => y.2 T m E, _, T.countable, fun _ => T.on_K ..⟩ (by simp) (v.field_K m α) h
    ((excess_self₃ _).trans_le (mul_nonneg e.le (exc_nonneg ..))) (.of_forall fun y => (T.excess_space_le₂ ..).trans ?_)
  rw [S.exc_K f.fits]
  exact (mul_le_mul_of_nonneg_left area T.unit_pos.le).trans_eq (by field_simp)

theorem frequently_not_of_lt_area (l : c + s.cell.area * ε < s.cell.area) :
    ∃ ρ > 0, ∃ᶠ t in atTop, ∃ᶠ p in v.pads s.level (ρ * t), ¬s.points.HasVanishingSubspace p.1 t (c * p.2 * t ^ 2) ε := by
  obtain ⟨z, f, i⟩ : s.cell ≠ 0 ∧ s.level.Fixes s.cell.star ∧ _ := s.exists_cell.choose_spec
  have r := mul_pos S.bound_pos (peak_pos.2 z)
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (sub_pos.2 l) s.cell.area
  refine ⟨_, r, (eventually_gt_atTop 0).frequently.mono fun t p => ?_⟩
  have : (v.pads s.level _).NeBot := (v.polarised _ s.small).pads_neBot (mul_pos r p)
  have area : (t • s.cell).area = t ^ 2 * s.cell.area := by simp [p.le]
  refine (eventually_pads.2 fun T m width => ?_).frequently
  filter_upwards [s.thin_fits m, v.le_excess_of_vanishing_family (E := t • s.cell) (c := t ^ 2 * (c + s.cell.area * (ε + δ))) s.small
    (by convert f.smul t using 1; ext; simp) m
    ⟨v.subset m, (tsupport_smul_subset ..).trans (i.trans interior_subset), le_of_eq (by simp [p.le, width]; ring)⟩
    (by rw [area]; gcongr; linarith)] with α f h cheap
  obtain ⟨Q, N, A, B, Y, q, -, e, -, -, -, -, van, near, cost⟩ := Vanishing.exists_vanishes_exc_lt _ _ _ cheap f.over p (lt_add_of_pos_right ε d)
  have rank : exc N A = T.unit * α.area * rk Q := by simpa [v.rank_pad f.fits] using congr(Sys.rank $e)
  obtain ⟨g, b, o⟩ := exists_perm_off (X := (⊥ : Ω.Sub Unit)) T.countable (Class.bot _) Q
  rw [← sys_perm g Q, b, pad, sys_mul T.on_space (T.on_K ..) o (Class.bot _), sup_bot_eq] at e
  obtain ⟨k, n, a⟩ := sys_eq_iff.1 e
  replace h := h _ _ _ (c * (1 / α.area) * t ^ 2 * exc N A) (v.const.perm_mem g q) o (Vanish.copy k van) (by simpa [← n] using cost)
  have pos := area_pos.2 f.ne_zero
  refine h.not_gt (lt_of_eq_of_lt (by simp [← a, p.le]) ((mul_lt_mul_of_pos_left near (mul_pos (pow_pos p 2) s.area_cell_pos)).trans_eq ?_))
  rw [rank, (perm g).rk_eq]; field_simp; ring

def variety : Variety Ω :=
  { v.polarised s.level s.small with
    const := v.const
    field := s.field
    le := s.const_le
    swaps := s.field_eq ▸ (v.polarised s.level s.small).swaps
    width_over x := s.field_eq ▸ Width.over x
    points := s.points
    cheap := ⟨_, (s.eventually_frequently_of_area_lt (lt_add_one _)).frequently.mono fun _ h => (eventually_gt_atTop 0).mono fun t p ε e => h ε e t p⟩
    dear := let ⟨c, p, l⟩ := exists_pos_mul_lt s.area_cell_pos (1 + s.cell.area); ⟨c, p, s.frequently_not_of_lt_area (by linarith)⟩ }

@[simp] theorem variety_const : s.variety.const = v.const := rfl

@[simp] theorem variety_field : s.variety.field = s.field := rfl

theorem toPolarised_eq : s.variety.toPolarised = v.polarised s.level s.small := by obtain ⟨_, _, _, rfl⟩ := s; rfl

theorem eventually_pads {Q : Sys Ω × ℝ → Prop} :
    (∀ᶠ p in s.variety.pads η, Q p) ↔ ∀ T ∈ v.frames, T.width = η → ∀ᶠ α in s.level.thin, Q (v.pad T α, 1 / α.area) := Var.eventually_pads

theorem isSharp : s.variety.IsSharp := ⟨_, s.area_cell_pos, fun _ l => (s.eventually_frequently_of_area_lt l).frequently, fun _ l =>
  let ⟨ε, p, l⟩ := exists_pos_mul_lt (sub_pos.2 l) s.cell.area; ⟨ε, p, s.frequently_not_of_lt_area (by linarith)⟩⟩

end Stage
end SteinbergRankThree.Surface.Var
