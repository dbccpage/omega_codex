import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Packing.Main

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge Surface.Var

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {s : v.Stage}
  {ζ : Profile G} {c ε : ℝ}

variable (s ζ) in
structure IsCell : Prop where
  ne_zero : ζ ≠ 0
  fixes : s.level.Fixes ζ
  fixes_star : s.level.Fixes ζ.star
  small : tsupport ζ ⊆ interior S.nhd

variable (s) in
theorem thin_isCell : ∀ᶠ ζ in s.level.thin, IsCell s ζ := by
  filter_upwards [s.level.thin_ne_zero, s.level.thin_fixes, s.level.thin_fixes_star,
    s.level.thin_support (isOpen_interior.mem_nhdsSet.2 (subset_interior_iff_mem_nhdsSet.2 s.small))] with ζ a b c d using ⟨a, b, c, d⟩

variable [IsRich Ω] [v.Pointed]

variable (s ζ) in
abbrev points : Hodge.Points v.const s.field := (v.vanishing ζ).points le_rfl s.le_field

namespace IsCell
variable (z : IsCell s ζ)
include z

theorem eventually_frequently_codim_at_points_le (l : ζ.area < c) :
    ∀ᶠ ρ in atTop, ∀ ε > 0, ∀ t > 0, ∃ᶠ p in v.pads s.level (ρ * t), (points s ζ).HasVanishingSubspace p.1 t (c * p.2 * t ^ 2) ε := by
  obtain ⟨ρ₀, h⟩ := v.exists_vanish s.small z.fixes_star z.small l
  filter_upwards [eventually_ge_atTop ρ₀, eventually_gt_atTop 0] with ρ w r ε e t p
  have : (v.pads s.level _).NeBot := (v.polarised _ s.small).pads_neBot (mul_pos r p)
  refine (eventually_pads.2 fun T m width => ?_).frequently
  obtain ⟨E, area, h⟩ := h t p T m (by rw [width]; gcongr)
  filter_upwards [h, s.thin_fits m] with α h f
  have := area_pos.2 f.ne_zero
  refine (v.vanishing ζ).small_codim_sys_of_vanishes (Y := (T.K · E)) _ _ ⟨fun y => y.2 T m E, _, T.countable, fun _ => T.on_K ..⟩ (by simp) (v.field_K m α) h
    ((excess_self₃ _).trans_le (mul_nonneg e.le (exc_nonneg ..))) (.of_forall fun y => (T.excess_space_le₂ ..).trans ?_)
  rw [S.exc_K f.fits]
  exact (mul_le_mul_of_nonneg_left area T.unit_pos.le).trans_eq (by field_simp)

theorem frequently_not_hasVanishingSubspace (l : c + ζ.area * ε < ζ.area) :
    ∃ ρ > 0, ∃ᶠ t in atTop, ∃ᶠ p in v.pads s.level (ρ * t), ¬(points s ζ).HasVanishingSubspace p.1 t (c * p.2 * t ^ 2) ε := by
  have r := mul_pos S.bound_pos (peak_pos.2 z.ne_zero)
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (sub_pos.2 l) ζ.area
  refine ⟨_, r, (eventually_gt_atTop 0).frequently.mono fun t p => ?_⟩
  have : (v.pads s.level _).NeBot := (v.polarised _ s.small).pads_neBot (mul_pos r p)
  have area : (t • ζ).area = t ^ 2 * ζ.area := by simp [p.le]
  refine (eventually_pads.2 fun T m width => ?_).frequently
  filter_upwards [s.thin_fits m, v.le_excess_of_vanishing_family (E := t • ζ) (c := t ^ 2 * (c + ζ.area * (ε + δ))) s.small
    (by convert z.fixes_star.smul t using 1; ext; simp) m
    ⟨v.subset m, (tsupport_smul_subset ..).trans (z.small.trans interior_subset), le_of_eq (by simp [p.le, width]; ring)⟩
    (by rw [area]; gcongr; linarith)] with α f h cheap
  obtain ⟨Q, N, A, B, Y, q, -, e, -, -, -, -, van, near, cost⟩ := Vanishing.exists_vanishes_exc_lt _ _ _ cheap f.over p (lt_add_of_pos_right ε d)
  have rank : exc N A = T.unit * α.area * rk Q := by simpa [v.rank_pad f.fits] using congr(Sys.rank $e)
  obtain ⟨g, b, o⟩ := exists_perm_off (X := (⊥ : Ω.Sub Unit)) T.countable (Class.bot _) Q
  rw [← sys_perm g Q, b, pad, sys_mul T.on_space (T.on_K ..) o (Class.bot _), sup_bot_eq] at e
  obtain ⟨k, n, a⟩ := sys_eq_iff.1 e
  replace h := h _ _ _ (c * (1 / α.area) * t ^ 2 * exc N A) (v.const.perm_mem g q) o (Vanish.copy k van) (by simpa [← n] using cost)
  have pos := area_pos.2 f.ne_zero
  refine h.not_gt (lt_of_eq_of_lt (by simp [← a, p.le]) ((mul_lt_mul_of_pos_left near (mul_pos (pow_pos p 2) (area_pos.2 z.ne_zero))).trans_eq ?_))
  rw [rank, (perm g).rk_eq]; field_simp; ring

def variety : Variety Ω where
  toPolarised := s.variety.toPolarised
  points := points s ζ
  cheap := ⟨_, (z.eventually_frequently_codim_at_points_le (lt_add_one _)).frequently.mono fun _ h => (eventually_gt_atTop 0).mono fun t p ε e => h ε e t p⟩
  dear := let ⟨c, p, l⟩ := exists_pos_mul_lt (area_pos.2 z.ne_zero) (1 + ζ.area); ⟨c, p, z.frequently_not_hasVanishingSubspace (by linarith)⟩

theorem cost_pointCodim_le_area : z.variety.cost ≤ ζ.area := le_of_forall_gt_imp_ge_of_dense fun C l => by
  obtain ⟨c, l, u⟩ := exists_between l
  have p := ζ.area_nonneg.trans_lt l
  exact (Variety.boundsCostPadVanishing_of_small_codim (V := z.variety) p u ((z.eventually_frequently_codim_at_points_le l).frequently.mono fun ρ h =>
    ⟨0, le_rfl, fun _ => rfl, fun t p ε e => (h ε e t p).mono fun _ h => ⟨_, le_rfl, h⟩⟩)).pointCodim_le_of_bound (p.trans u)

unseal Variety.classes in
theorem exists_packing {X : Sys Ω} (x : s.variety.Finite X) (e : 0 < ε) : ∀ᶠ r : ℕ in atTop, ∀ᶠ t : ℝ in atTop, ∀ n : ℕ,
    r * ζ.area * t ^ 2 ≤ n ^ 2 * (s.variety.cls X ⬝ s.variety.cls X) → ∃ Q N A Y, s.variety.Finite Q ∧ s.variety.cls Q ≤ (n : ℝ) • ε • s.H ∧
      sys N A = X ^ n * Q ∧ IsNew v.const Y ∧ (v.vanishing ζ).defect t A Y ≤ ε * exc N A ∧
        ∀ᶠ E in Form.lists v.rationals r, exc N (Form.meet N Y E ⊔ A) ≤ ε * exc N A :=
  (z.variety.sharp_packing (h := ε • s.H) x (s.timelike_H.of_pos (a := ε • s.H) (by simp [e]) (by simp [e.le])) e).mono fun r h => h.mono fun t h n l =>
    h n (le_trans (by grw [z.cost_pointCodim_le_area]) l)

end IsCell
end SteinbergRankThree.Gauss.Lists
