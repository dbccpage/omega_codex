import Gln.GaussianModel.RankTwo.Planes.Codes.Cells
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.LevelStructure

noncomputable section
namespace RankTwoForms.Planes.Codes
open Lattices Pascal Matrix Filter Topology
open Letters (Colour Level)
variable {n : Ideal FldInt} (k : Level n) (P : Board) {N : ℕ}

def colour (a : Pt) : Colour n := k.1 *ᵥ (Letters.residue <| a ·)

theorem colour_add (a b) : colour k (a + b) = colour k a + colour k b := by rw [colour, colour, colour, ← mulVec_add]; congr 1

theorem colour_surjective : Function.Surjective (colour k) := fun c => by
  choose b e using fun j => Letters.residue_surjective ((k⁻¹.1 *ᵥ c) j)
  exact ⟨b, by rw [colour, funext e, mulVec_mulVec, k.mul_inv, one_mulVec]⟩

theorem colour_smul (x : FldInt) (a) : colour k (x • a) = (Letters.residue x : Letters.Residue n) • colour k a := by rw [colour, colour, ← mulVec_smul]; congr 1

theorem exists_colour [Letters.Clear n] (c) : ∃ a ∈ P.pts, colour k a = c := by
  obtain ⟨j, m⟩ := Ample.out (Λ := P.pts)
  obtain ⟨u, e⟩ := ((Letters.Clear.isUnit (n := n)).pow j).exists_right_inv
  obtain ⟨a, h⟩ := colour_surjective k (u • c)
  exact ⟨_, m a, by rw [colour_smul, h, smul_smul, map_pow, e, one_smul]⟩

theorem place_eq (Z a) : Letters.place Z k a = (lat Z a, colour k a) := rfl

theorem tendsto_class {C : Type} [AddCommGroup C] [Fintype C] [DecidableEq C] (χ : Pt →+ C) (onto : Function.Surjective χ) (lo : Axis → ℝ) (len : ℝ) (c) :
    Tendsto (fun N : ℕ => (({a ∈ points P N lo len | χ a = c} : Finset _).card / N ^ 2 : ℝ))
      atTop (𝓝 (max len 0 ^ (2 * fldDeg) * archNorm P.area.val.1 / Fintype.card C)) := by
  choose b e using onto
  let f := coord.toLinearMap ∘ₗ (axes P).toLin'.restrictScalars ℝ ∘ₗ coord.symm.toLinearMap
  have d : |f.det| = (archNorm P.area.val.1)⁻¹ := by
    rw [LinearMap.det_conj, LinearMap.det_restrictScalars, LinearMap.det_toLin', abs_norm_eq, det_axes]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Prod.fst_mul, Leg.val_inv_mul]; exact map_one _)
  obtain ⟨M, l⟩ := Finite.exists_le fun c => ‖coord (lat (axes P) (b c))‖
  let g a := a + b (c - χ a)
  have H := (tendsto_cube (f := f) (abs_pos.1 (by rw [d, Leg.archNorm_val]; simp)) (φ := fun x => coord (lat (axes P) (g (intCoord.symm x)))) (C := M)
    (intCoord.surjective.forall.2 fun a => by
      simp only [← coord_lat_one]
      have : f (coord (lat 1 a)) = coord (lat (axes P) a) := by simp [-mulVec_fin_two, f, ← lat_mul]
      simpa [this, g] using l (c - χ a)) lo len).comp tendsto_radius
  rw [d, div_inv_eq_mul, card_axis] at H
  refine (H.div_const _).congr' ((eventually_gt_atTop 0).mono fun N p => ?_)
  rw [Function.comp, div_right_comm, ← pow_mul, mul_comm 2, pow_mul, fldRoot_pow (mod_cast p)]
  congr 1
  rw [div_eq_iff (by positivity), ← Nat.cast_mul, ← Finset.card_univ, ← Finset.card_product, ← Set.ncard_coe_finset]; congr 1
  have m a : a ∈ points P N lo len ↔ ∀ j, lo j * fldRoot N ^ 2 ≤ coord (lat (axes P) a) j ∧ coord (lat (axes P) a) j < (lo j + len) * fldRoot N ^ 2 := by
    have : 0 < fldRoot N ^ 2 := by positivity
    simp only [mem_points, site_eq, map_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ this, div_lt_iff₀ this]
  simp only [← m]
  refine Set.ncard_congr (fun x _ => (g (intCoord.symm x), c - χ (intCoord.symm x))) (fun x h => by simpa [g, e] using h)
    (fun x y _ _ h => ?_) fun ⟨a, c'⟩ h => ?_
  · obtain ⟨u, v⟩ := Prod.mk.inj h
    simpa only [g, v, add_left_inj, EmbeddingLike.apply_eq_iff_eq] using u
  · obtain ⟨a, rfl⟩ : ∃ x, x + b c' = a := ⟨_, sub_add_cancel ..⟩
    obtain ⟨h, rfl⟩ := Finset.mem_filter.1 (Finset.mem_product.1 h).1
    exact ⟨intCoord a, by simpa [g, e] using h, by simp [g, e]⟩

open scoped Classical

theorem tendsto_colour [Letters.Clear n] (lo : Axis → ℝ) (len : ℝ) (c) :
    Tendsto (fun N : ℕ => (({a ∈ points P N lo len | colour k a = c ∧ a ∈ P.pts} : Finset _).card / N ^ 2 : ℝ))
      atTop (𝓝 (max len 0 ^ (2 * fldDeg) * (P.s * P.w) / Fintype.card (Colour n))) := by
  have card : Nat.card (Pt ⧸ P.pts) = ∏ j, (P.ideal j).absNorm := (Nat.card_congr (Submodule.quotientPi P.ideal).toEquiv).trans Nat.card_pi
  have z : Nat.card (Pt ⧸ P.pts) ≠ 0 := fun e => by have := P.volume; rw [← card, e] at this; simp [(auxNorm_pos _).ne'] at this
  have := Nat.finite_of_card_ne_zero z; have := Fintype.ofFinite (Pt ⧸ P.pts)
  convert tendsto_class P ((AddMonoidHom.mk' _ (colour_add k)).prod P.pts.mkQ.toAddMonoidHom) (fun ⟨c, x⟩ => ?_) lo len (c, 0) using 2
  · simp
  · rw [P.volume, ← card, Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul]; field
  obtain ⟨x, rfl⟩ := P.pts.mkQ_surjective x
  obtain ⟨a, m, e⟩ := exists_colour k P (c - colour k x)
  exact ⟨x + a, by simp [colour_add, e, m]⟩

def Roomy (ϱ : ℝ) : Prop := ∀ N > 0, ∃ x : Fin 2 → Fin (N + 1) → FldInt, (∀ j, (x j).Injective) ∧
  ∀ (a : Fin 2 → _) j, coord (site P N fun i => x i (a i)) j ∈ Set.Ico 0 ϱ

theorem eventually_roomy : ∀ᶠ ϱ in atTop, Roomy P ϱ := by
  have := Adele.cellSize_pos
  obtain ⟨C, C0, H⟩ : ∃ C ≥ 0, ∀ a (r : ℝ), (∀ j, |coord (lat 1 a) j| ≤ r) → ∀ j, |coord (lat (axes P) a) j| ≤ C * r :=
    ⟨Adele.cellSize ^ 2 * ∑ j, ∑ k, ‖axes P j k‖, by positivity, fun a r h j => by
      grw [abs_coord_le, ← mul_one (axes P), lat_mul, norm_mulVec_le, norm_le_of_coord h, mul_one]; exact le_of_eq (by ring)⟩
  obtain ⟨b, B⟩ : ∃ b, ∀ j, C ≤ coord (lat (axes P) b) j := by
    obtain ⟨N, z, o⟩ := (((tendsto_class P (0 : Pt →+ Unit) (fun _ => ⟨0, rfl⟩) (fun _ => C) 1 0).eventually_ne (b₂ := 0)
      (by simp [(auxNorm_pos _).ne'])).and (tendsto_radius.eventually_ge_atTop 1)).exists
    obtain ⟨b, m⟩ := Finset.card_ne_zero.1 (Nat.cast_ne_zero.1 (div_ne_zero_iff.1 z).1)
    refine ⟨b, fun j => ?_⟩
    have l := (mem_points.1 (Finset.mem_filter.1 m).1 j).1
    rw [lat_axes P N, map_smul]; exact l.trans (le_mul_of_one_le_left (C0.trans l) o)
  filter_upwards [eventually_all.2 fun j => eventually_gt_atTop (3 * coord (lat (axes P) b) j)] with ϱ big N p
  obtain ⟨e⟩ : Nonempty (Fin (N + 1) ↪ (Fin fldDeg → Fin (⌊fldRoot N ^ 2⌋₊ + 1))) := Function.Embedding.nonempty_of_card_le <| by
    have := pow_lt_pow_left₀ (Nat.lt_floor_add_one (fldRoot N ^ 2)) (by positivity) fldDeg_pos.ne'
    rw [← pow_mul, fldRoot_pow (mod_cast p)] at this
    generalize ⌊fldRoot N ^ 2⌋₊ = k at *
    simpa using (mod_cast this : N < (k + 1) ^ fldDeg)
  refine ⟨fun j m => ⌈fldRoot N ^ 2⌉₊ • b j + Adele.digit (e m), fun j =>
    (add_right_injective _).comp ((Function.Injective.of_comp (Adele.digit_bijective (Nat.succ_pos _)).1).comp e.2), fun a j => ?_⟩
  have small := abs_le.1 <| H (fun i => Adele.digit (e (a i))) (fldRoot N ^ 2) (fun j => by
    rw [coord_lat_one, intCoord_apply, ← intBasis.equivFun_apply]
    simp only [Adele.digit, LinearEquiv.apply_symm_apply, Int.cast_natCast, Nat.abs_cast]
    exact (Nat.le_floor_iff (by positivity)).1 (Fin.is_le _)) j
  have o : 1 ≤ fldRoot N ^ 2 := one_le_pow₀ (one_le_fldRoot (mod_cast p))
  change coord (site P N (⌈fldRoot N ^ 2⌉₊ • b + fun i => Adele.digit (e (a i)))) j ∈ _
  simp only [site_eq, map_smul, map_add, map_nsmul, Pi.smul_apply, Pi.add_apply]
  rw [smul_eq_mul, nsmul_eq_mul]
  refine ⟨mul_nonneg (by positivity) ?_, (inv_mul_lt_iff₀ (by positivity)).2 ?_⟩ <;>
    nlinarith only [B j, C0, o, big j, small.1, small.2, Nat.le_ceil (fldRoot N ^ 2), Nat.ceil_lt_add_one (zero_le_one.trans o)]

theorem exists_stableSide : ∃ ϱ ≥ 2, ∀ r ≥ ϱ, ∀ i ≤ 1, Roomy (.free (dil (.mu ^ i))⁻¹ 1 rfl) r :=
  ((eventually_ge_atTop 2).and (eventually_forall_ge_atTop.2 ((Set.finite_Iic 1).eventually_all.2 fun _ _ => eventually_roomy _))).exists

def stableSide : ℝ := exists_stableSide.choose

theorem two_le_stableSide : 2 ≤ stableSide := exists_stableSide.choose_spec.1

namespace Grid
variable (Γ : Grid)

abbrev Tile (n : Ideal FldInt) := Γ.Cell × Colour n

variable (N) in
def tile (t : Γ.Tile n) : Finset Pt := {a ∈ Γ.cell P N t.1 | colour k a = t.2 ∧ a ∈ P.pts}

variable {P} in
theorem mem_tile {t a} : a ∈ Γ.tile k P N t ↔ Γ.In t.1 (site P N a) ∧ colour k a = t.2 ∧ a ∈ P.pts := by rw [tile, Finset.mem_filter, Γ.mem_cell]

variable {k P} in
theorem tile_subset {t} : Γ.tile k P N t ⊆ Γ.cell P N t.1 := Finset.filter_subset _ _

def unit : ℝ := Γ.side ^ (2 * fldDeg) * (P.s * P.w)

theorem unit_pos : 0 < Γ.unit P := mul_pos (pow_pos Γ.side_pos _) (by positivity)

variable [Letters.Clear n]

theorem card_mul (x : ℝ) : Fintype.card (Γ.Tile n) * (x / Fintype.card (Colour n)) = Γ.n ^ (2 * fldDeg) * x := by
  rw [Fintype.card_prod, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (by positivity)]; simp

theorem tendsto_tile (t) : Tendsto (fun N : ℕ => ((Γ.tile k P N t).card / N ^ 2 : ℝ)) atTop (𝓝 (Γ.unit P / Fintype.card (Γ.Tile n))) := by
  convert tendsto_colour k P (fun j => t.1 j * Γ.mesh) Γ.mesh t.2 using 2
  · rfl
  rw [max_eq_left Γ.mesh_pos.le, div_eq_iff (by positivity), mul_comm (_ / _), card_mul, unit, ← Γ.n_mul]; ring

end Grid
end RankTwoForms.Planes.Codes
