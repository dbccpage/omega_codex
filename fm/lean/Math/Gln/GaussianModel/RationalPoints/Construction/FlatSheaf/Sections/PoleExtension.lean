import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Values
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Points

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Spot
open Lin.Sub Function
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] (σ : Spot c U) (s : Finset ℕ)

def full (Y : L.Sub Unit) : L.Sub Unit := σ.vars.amb ⊓ s.inf fun k => σ.grid.J k σ.F ⊔ σ.tr k Y

def split : ℕ → L.Sub Unit
  | 0 => σ.full s σ.P.lo
  | 1 => σ.Φ s σ.P.hi
  | _ => σ.full s σ.P.hi

theorem full_eq (Y) : σ.full s Y = onGrid σ.new σ.grid s (σ.tr · Y) := by simp only [full, onGrid, pow_unit]

theorem Φ_eq_onGrid {Y : L.Sub Unit} (h : σ.Has Y) : σ.Φ s Y = onGrid σ.new σ.grid s fun k => σ.tr k σ.P.lo ⊔ σ.tr k Y ⊓ (σ.residue k).pow Unit := by
  rw [Φ, values_eq fun _ => h]; simp only [onGrid, val, pow_unit]

theorem Φ_lo_eq_full : σ.Φ s σ.P.lo = σ.full s σ.P.lo := by simp only [σ.Φ_eq_onGrid s σ.has_lo, full_eq, sup_inf_self]

theorem on_full {T Y} (l : σ.S ⊆ T) (l' : σ.F.sites ⊆ T) (h : σ.P.vars.SubsheafClass Y) (o : On σ.S Y) : On T (σ.full s Y) :=
  σ.full_eq s Y ▸ on_onGrid (n := σ.new) (σ.subset.trans l) l' fun k => On.mono ((σ.fits_list k).on_tr σ.good.general (Vars.moving_of_subsheaf h) σ.subset o) l

theorem on_split {T} (l : σ.S ⊆ T) (l' : σ.F.sites ⊆ T) (o : On T σ.pole.B) : ∀ b, On T (σ.split s b)
  | 0 => σ.on_full s l l' σ.has_lo.sh σ.on_lo
  | 1 => on_values (fun _ => σ.has_hi) l l' o
  | _ + 2 => σ.on_full s l l' σ.has_hi.sh σ.on_hi

theorem exists_splits (b : Fin 2) (v) : ∃ A A' : ℕ → L.Sub Unit, σ.split s b = onGrid σ.new σ.grid s A ∧ σ.split s (b + 1) = onGrid σ.new σ.grid s A' ∧
    ∀ k, On σ.F.sitesᶜ (A k) ∧ On σ.F.sitesᶜ (A' k) ∧
      Splits σ.wide (σ.P.probe v) (A k) (A' k) σ.wide (σ.P.probe v) (fun _ => σ.tr k σ.P.lo) (fun _ => σ.tr k σ.P.hi) {0} 2⁻¹ := by
  have lo (k) := σ.has_lo.fin_tr k (σ.P.subq v).left
  have q (k) : σ.wide.IsFiniteDegreeSubquotient (σ.P.probe v) (σ.tr k σ.P.lo) (σ.tr k σ.P.hi) :=
    ⟨lo k, σ.has_hi.fin_tr k (σ.P.subq v).right, (σ.tr k).mono σ.has_lo.moves σ.has_hi.moves (σ.P.subq v).le, σ.has_hi.tr_le k⟩
  have off {Y : L.Sub Unit} (h : σ.Has Y) (k) : On σ.F.sitesᶜ (σ.tr k Y) := On.mono (h.on_tr k) σ.disjoint.subset_compl_right
  have mid (k) := Class.sup _ (off σ.has_lo k) (Class.inf _ (off σ.has_hi k) (Class.pow (κ := Unit) _ (on_residue σ.pole_on k)))
  match b with
  | 0 =>
    refine ⟨_, _, σ.full_eq .., σ.Φ_eq_onGrid s σ.has_hi, fun k => ⟨off σ.has_lo k, mid k, ?_⟩⟩
    simpa only [sup_inf_self, rk_residue] using splits_const (σ.coef_residue k) ⟨lo k, lo k, le_rfl, σ.has_lo.tr_le k⟩ (q k) σ.subset (on_residue σ.pole_off k)
      (σ.has_lo.on_tr k) (σ.has_lo.on_tr k) (σ.has_hi.on_tr k)
  | 1 =>
    refine ⟨_, _, σ.Φ_eq_onGrid s σ.has_hi, σ.full_eq .., fun k => ⟨mid k, off σ.has_hi k, ?_⟩⟩
    convert splits_quot (σ.coef_residue k) (q k) σ.subset (on_residue σ.pole_off k) (σ.has_lo.on_tr k) (σ.has_hi.on_tr k); norm_num

theorem subquotient_split_succ (b : Fin 2) (v φ) : σ.vars.IsFiniteDegreeSubquotient (update (σ.P.probe v) σ.F φ) (σ.split s b) (σ.split s (b + 1)) := by
  obtain ⟨A, A', e, e', h⟩ := σ.exists_splits s b v
  choose o o' h using h
  rw [e, e']
  exact ⟨fin_onGrid σ.good o σ.lt_w (fun k => (h k).subq.left) (fun k => (h k).subq.le.trans (h k).subq.le_ambient_pow) φ,
    fin_onGrid σ.good o' σ.lt_w (fun k => (h k).subq.right) (fun k => (h k).subq.le_ambient_pow) φ, onGrid_mono fun k _ => (h k).subq.le, inf_le_left⟩

variable {s} in
theorem slopes_split (r : σ.Room s) (b : Fin 2) (v φ) : σ.vars.slopes (update (σ.P.probe v) σ.F φ) (σ.split s b) (σ.split s (b + 1)) =
    ENNReal.ofReal (σ.unit * s.card) • σ.P.vars.slopes (σ.P.probe v) σ.P.lo σ.P.hi := by
  obtain ⟨A, A', e, e', h⟩ := σ.exists_splits s b v
  choose o o' h using h
  have tr (k) : σ.wide.slopes (σ.P.probe v) (σ.tr k σ.P.lo) (σ.tr k σ.P.hi) = σ.P.vars.slopes (σ.P.probe v) σ.P.lo σ.P.hi := σ.wide_list k ▸
    ((σ.fits_list k).agree σ.good.general _).slopes ⟨σ.has_lo.sh, σ.has_lo.le_ambient_pow⟩ ⟨σ.has_hi.sh, σ.has_hi.le_ambient_pow⟩ (σ.P.subq v)
  rw [e, e', (splits_onGrid σ.good o o' σ.lt_w r (fun k => (h k).subq) φ).slopes_eq]
  simp only [(h _).slopes_eq, Finset.sum_singleton, tr]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ENNReal, smul_smul, smul_smul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (by simp), ← ENNReal.ofReal_mul' (by simp), unit]
  congr 2; ring

end GaussianFoundations.Points.Construction.Flat.Spot
