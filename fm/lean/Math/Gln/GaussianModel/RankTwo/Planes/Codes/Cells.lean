import Gln.GaussianModel.RankTwo.Planes.PascalLattice.Defs
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.Colouring

noncomputable section
namespace RankTwoForms.Planes.Codes
open Lattices Pascal Matrix Filter Topology MeasureTheory
open Letters (arch)

theorem tendsto_cube {ι : Type} [Fintype ι] {f : (ι → ℝ) →ₗ[ℝ] ι → ℝ} (d : f.det ≠ 0) {φ : (ι → ℤ) → ι → ℝ} {C : ℝ}
    (near : ∀ x, ‖φ x - f (x ·)‖ ≤ C) (lo : ι → ℝ) (len : ℝ) :
    Tendsto (fun R : ℝ => {x | ∀ j, lo j * R ≤ φ x j ∧ φ x j < (lo j + len) * R}.ncard / R ^ Fintype.card ι) atTop
      (𝓝 (max len 0 ^ Fintype.card ι / |f.det|)) := by
  obtain ⟨c, near⟩ : ∃ c, ∀ (y : ι → ℝ) j, |φ (⌊y ·⌋) j - f y j| ≤ c := by
    refine ⟨C + ‖f.toContinuousLinearMap‖ * 1, fun y j => (norm_le_pi_norm (φ _ - f y) j).trans ((norm_sub_le_norm_sub_add_norm_sub ..).trans
      (add_le_add (near _) ?_))⟩
    rw [← map_sub]
    exact f.toContinuousLinearMap.le_opNorm_of_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      simpa [abs_sub_comm, Int.abs_fract] using (Int.fract_lt_one (y j)).le)
  let K (R t : ℝ) := f ⁻¹' .pi .univ fun j => Set.Ico (lo j * R - t) ((lo j + len) * R + t)
  have vol R t : volume (K R t) = .ofReal (max (len * R + 2 * t) 0 ^ Fintype.card ι / |f.det|) := by
    rw [Measure.addHaar_preimage_linearMap _ d, Real.volume_pi_Ico, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by simp)]
    simp [show ∀ a : ℝ, (a + len) * R + t - (a * R - t) = len * R + 2 * t by intro; ring]
  have lim (t : ℝ) : Tendsto (fun R : ℝ => max (len * R + 2 * t) 0 ^ Fintype.card ι / |f.det| / R ^ Fintype.card ι) atTop
      (𝓝 (max len 0 ^ Fintype.card ι / |f.det|)) := by
    have := (((((tendsto_const_nhds (x := 2 * t)).div_atTop tendsto_id).const_add len).max (tendsto_const_nhds (x := 0))).pow (Fintype.card ι)).div_const |f.det|
    rw [add_zero] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun R p => ?_)
    dsimp only [id]
    rw [div_right_comm, ← div_pow, ← max_div_div_right p.le, zero_div, add_div, mul_div_cancel_right₀ _ p.ne']
  have key R : ({x | ∀ j, lo j * R ≤ φ x j ∧ φ x j < (lo j + len) * R}.ncard : ℝ) ∈
      Set.Icc (max (len * R + 2 * -c) 0 ^ Fintype.card ι / |f.det|) (max (len * R + 2 * c) 0 ^ Fintype.card ι / |f.det|) := by
    set S := {x | ∀ j, lo j * R ≤ φ x j ∧ φ x j < (lo j + len) * R}
    have fib (x : ι → ℤ) : (fun (y : ι → ℝ) j => ⌊y j⌋) ⁻¹' {x} = .pi .univ fun j => Set.Ico (x j : ℝ) (x j + 1) := by
      ext; simp [funext_iff, Int.floor_eq_iff]
    have e : volume ((fun (y : ι → ℝ) j => ⌊y j⌋) ⁻¹' S) = S.encard := by
      rw [← tsum_measure_preimage_singleton S.to_countable fun x _ => fib x ▸ .univ_pi fun _ => measurableSet_Ico]
      simp [fib, Real.volume_pi_Ico]
    have a : volume (K R (-c)) ≤ S.encard := e ▸ measure_mono fun y h j => by
      obtain ⟨_, _⟩ := h j trivial; have := abs_le.1 (near y j); constructor <;> linarith
    have b : S.encard ≤ volume (K R c) := e ▸ measure_mono fun y h j _ => by
      obtain ⟨_, _⟩ := h j; have := abs_le.1 (near y j); constructor <;> linarith
    rw [vol] at a b
    have : S.Finite := Set.encard_ne_top_iff.1 fun h => by simp [h] at b
    rw [← this.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at a b
    exact ⟨a, b⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (-c)) (lim c) ?_ ?_ <;>
    refine (eventually_gt_atTop 0).mono fun R p => div_le_div_of_nonneg_right ?_ (by positivity)
  exacts [(key R).1, (key R).2]

abbrev Axis := Fin 2 × Fin fldDeg

instance : Nonempty Axis := ⟨0, 0, fldDeg_pos⟩

theorem card_axis : Fintype.card Axis = 2 * fldDeg := by simp

def coord : (Fin 2 → Arch) ≃ₗ[ℝ] Axis → ℝ := (LinearEquiv.piCongrRight fun _ => archBasis.equivFun).trans (LinearEquiv.curry ℝ ℝ _ _).symm
def intCoord : Pt ≃ₗ[ℤ] Axis → ℤ := (LinearEquiv.piCongrRight fun _ => intBasis.equivFun).trans (LinearEquiv.curry ℤ ℤ _ _).symm

theorem coord_apply (u j) : coord u j = archBasis.repr (u j.1) j.2 := rfl
theorem intCoord_apply (a j) : intCoord a j = intBasis.repr (a j.1) j.2 := rfl

theorem abs_coord_le (u j) : |coord u j| ≤ Adele.cellSize * ‖u‖ :=
  ((norm_le_pi_norm (archBasis.equivFun (u j.1)) j.2).trans (Adele.exists_cellSize.choose_spec.2.2 _)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm u j.1) Adele.cellSize_pos.le)

theorem norm_le_of_coord {u} {r : ℝ} (h : ∀ j, |coord u j| ≤ r) : ‖u‖ ≤ Adele.cellSize * r := (pi_norm_le_iff_of_nonempty _).2 fun j =>
  (Adele.exists_cellSize.choose_spec.2.1 _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (h (Classical.arbitrary _)))).2 fun i => h (j, i)) Adele.cellSize_pos.le)

def lat (Z : Matrix (Fin 2) (Fin 2) Arch) : Pt →+ Fin 2 → Arch :=
  .mk' (fun a => Z *ᵥ fun j => toArch (a j : Fld)) fun a b => by rw [← mulVec_add]; congr 1; ext1; simp

theorem lat_apply (Z a) : lat Z a = Z *ᵥ fun j => toArch (a j : Fld) := rfl
theorem lat_one (a j) : lat 1 a j = toArch (a j : Fld) := by rw [lat_apply, one_mulVec]
theorem lat_mul (Z Z' a) : lat (Z * Z') a = Z *ᵥ lat Z' a := by simp only [lat_apply, mulVec_mulVec]
theorem lat_smul (c : ℝ) (Z a) : lat (c • Z) a = c • lat Z a := by simp only [lat_apply, smul_mulVec]
theorem coord_lat_one (a j) : coord (lat 1 a) j = intCoord a j := by rw [coord_apply, lat_one]; exact archBasis_repr ..

theorem norm_mulVec_le (Z : Matrix (Fin 2) (Fin 2) Arch) (u) : ‖Z *ᵥ u‖ ≤ (∑ j, ∑ k, ‖Z j k‖) * ‖u‖ := (pi_norm_le_iff_of_nonempty _).2 fun j => by
  grw [← Finset.single_le_sum (f := fun j => ∑ k, ‖Z j k‖) (fun _ _ => by positivity) (Finset.mem_univ j), Finset.sum_mul]
  exact norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le le_rfl (norm_le_pi_norm u k)

theorem exists_norm_le {Z : Matrix (Fin 2) (Fin 2) Arch} (u : IsUnit Z.det) : ∃ C ≥ 0, ∀ (a : Pt) j, ‖(a j : Adele)‖ ≤ C * ‖lat Z a‖ :=
  ⟨_, by positivity, fun a j => le_trans (by rw [← lat_mul, nonsing_inv_mul _ u, norm_toAdele, ← lat_one]; apply norm_le_pi_norm) (norm_mulVec_le Z⁻¹ _)⟩

variable (P : Board) (N : ℕ)

export Board (axes)

theorem det_axes : (axes P).det = P.area⁻¹.val.1 := by rw [axes, det_smul, Letters.det_arch, mul_one, ← Leg.root_sq]; rfl

theorem isUnit_axes : IsUnit (axes P).det := det_axes P ▸ (Leg.isUnit_val _).map (MonoidHom.fst ..)

theorem site_eq (a) : site P N a = (fldRoot N ^ 2)⁻¹ • lat (axes P) a := rfl

theorem site_add (a b) : site P N (a + b) = site P N a + site P N b := by simp only [site_eq, map_add, smul_add]

theorem lat_axes (a) : lat (axes P) a = fldRoot N ^ 2 • site P N a := by rw [site_eq, smul_inv_smul₀ (by positivity)]

theorem tendsto_radius : Tendsto (fun N : ℕ => fldRoot N ^ 2) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp (tendsto_fldRoot.comp tendsto_natCast_atTop_atTop)

theorem tendsto_site (a) : Tendsto (site P · a) atTop (𝓝 0) := by
  simpa only [site_eq, zero_smul, Pi.inv_apply] using tendsto_radius.inv_tendsto_atTop.smul_const (lat (axes P) a)

theorem exists_radius (r : ℝ) : ∃ ϱ : ℝ, ∀ (N : ℕ) (a : Pt), ‖site P N a‖ ≤ r → ∀ j, ‖(a j : Adele)‖ ≤ ϱ * fldRoot N ^ 2 :=
  let ⟨C, _, h⟩ := exists_norm_le (isUnit_axes P)
  ⟨C * r, fun N a l j => by grw [h, lat_axes P N, norm_smul, l, Real.norm_of_nonneg (by positivity)]; exact le_of_eq (by ring)⟩

theorem finite_rect (lo : Axis → ℝ) (len : ℝ) : {a | ∀ j, lo j ≤ coord (site P N a) j ∧ coord (site P N a) j < lo j + len}.Finite :=
  let ⟨_, h⟩ := exists_radius P (Adele.cellSize * max ‖lo‖ ‖(lo · + len)‖)
  (Set.Finite.pi fun _ => Adele.finite_ball 0 _).subset fun a m j _ => mem_closedBall_zero_iff.2 (h N a (norm_le_of_coord fun j =>
    (abs_le_max_abs_abs (m j).1 (m j).2.le).trans (max_le_max (norm_le_pi_norm lo j) (norm_le_pi_norm (lo · + len) j))) j)

def points (lo : Axis → ℝ) (len : ℝ) : Finset Pt := (finite_rect P N lo len).toFinset

variable {P N}

theorem mem_points {lo len a} : a ∈ points P N lo len ↔ ∀ j, lo j ≤ coord (site P N a) j ∧ coord (site P N a) j < lo j + len := Set.Finite.mem_toFinset _

structure Grid where
  side : ℝ
  n : ℕ
  side_pos : 0 < side
  n_pos : 0 < n

namespace Grid
variable (Γ : Grid)

abbrev Cell := Axis → Fin Γ.n

instance : NeZero Γ.n := ⟨Γ.n_pos.ne'⟩

def mesh : ℝ := Γ.side / Γ.n

theorem mesh_pos : 0 < Γ.mesh := div_pos Γ.side_pos (mod_cast Γ.n_pos)

theorem n_mul : Γ.n * Γ.mesh = Γ.side := mul_div_cancel₀ _ (mod_cast Γ.n_pos.ne')

def In (t : Γ.Cell) (u : Fin 2 → Arch) : Prop := ∀ j, t j * Γ.mesh ≤ coord u j ∧ coord u j < t j * Γ.mesh + Γ.mesh

theorem exists_in {u} (h : ∀ j, 0 ≤ coord u j ∧ coord u j < Γ.side) : ∃ t, Γ.In t u :=
  have p := Γ.mesh_pos
  ⟨fun j => ⟨⌊coord u j / Γ.mesh⌋₊, (Nat.floor_lt' Γ.n_pos.ne').2 ((div_lt_iff₀ p).2 (Γ.n_mul ▸ (h j).2))⟩, fun j =>
    ⟨(le_div_iff₀ p).1 (Nat.floor_le (div_nonneg (h j).1 p.le)), ((div_lt_iff₀ p).1 (Nat.lt_floor_add_one _)).trans_eq (add_one_mul ..)⟩⟩

variable {Γ} in
theorem In.abs_le {t u} (h : Γ.In t u) (j) : |coord u j| ≤ Γ.side := by
  have p := Γ.mesh_pos
  have l : (t j + 1 : ℝ) ≤ Γ.n := mod_cast (t j).2
  rw [abs_of_nonneg (le_trans (by positivity) (h j).1)]; nlinarith [(h j).2, Γ.n_mul]

variable {Γ} in
theorem In.norm_le {t u} (h : Γ.In t u) : ‖u‖ ≤ Adele.cellSize * Γ.side := norm_le_of_coord h.abs_le

variable (P N) in
def cell (t : Γ.Cell) : Finset Pt := points P N (fun j => t j * Γ.mesh) Γ.mesh

theorem mem_cell {t a} : a ∈ Γ.cell P N t ↔ Γ.In t (site P N a) := mem_points

variable (P) in
theorem exists_radius : ∃ ϱ : ℝ, ∀ (N : ℕ) t, ∀ a ∈ Γ.cell P N t, ∀ j, ‖(a j : Adele)‖ ≤ ϱ * fldRoot N ^ 2 :=
  (Codes.exists_radius P _).imp fun _ h N _ a m => h N a (Γ.mem_cell.1 m).norm_le

end Grid
end RankTwoForms.Planes.Codes
