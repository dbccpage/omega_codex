import Gln.GaussianModel.RankTwo.Points.Balance.ConstantExponent
import Gln.GaussianModel.RankTwo.Points.Grid.RandomGrids
import Gln.GaussianModel.RankTwo.Points.RandomPoints.HaarLaw
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Finset MeasureTheory Balance Grid Lattices
open scoped BigOperators

theorem Balance.sequence_pair {P : Type*} [Inhabited P] (w : Weight P) [w.IsMean] {j k : ℕ} (l : j < k) (f : P → P → ℝ) :
    (w.sequence fun z => f (z j) (z k)) = w fun a => w (f a) := by
  refine (w.sequence_apply fun z : Fin (k + 1) → P => f (z (Fin.castSucc ⟨j, l⟩)) (z (.last k))).trans ?_
  simp only [Weight.pow_succ_apply', Fin.snoc_castSucc, Fin.snoc_last]
  exact w.pow_eval (fun a => w (f a)) _

theorem Balance.Level.nonpos {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {G : Component.Grids K w} {g : P → ℝ} {D : ℝ}
    (h : Level G g) (e : ∀ᶠ C in G.filter, ∀ r c d, c < d → (G.mean fun ω => |g (C.pt ω r c) - g (C.pt ω r d)|) = D) : D ≤ 0 := by
  by_contra! p
  obtain ⟨C, e, h, fine, long⟩ := (e.and ((h (D / 4) (by positivity)).and ((G.fine one_pos).and (G.long 2)))).exists
  have two (a : Component.Axis) (e : a.ε ≤ 1) (l : 2 ≤ a.mass univ) : 2 ≤ a.n :=
    mod_cast (by simpa [Component.Axis.mass] using l : 2 ≤ a.n * a.ε).trans (mul_le_of_le_one_right (by positivity) e)
  have n := two _ fine.2 long.2
  let r : C.ρ := ⟨0, by have := two _ fine.1 long.1; omega⟩
  have : Nonempty C.γ := ⟨0, by omega⟩
  have (c d : C.γ) : (G.mean fun ω => |g (C.pt ω r c) - g (C.pt ω r d)|) = D - if c = d then D else 0 := by
    rcases lt_trichotomy c d with l | rfl | l
    exacts [by simp [e r c d l, l.ne], by simp, by simp only [abs_sub_comm (g (C.pt _ r c))]; simp [e r d c l, l.ne']]
  have h := h r
  have k (c : C.γ) : (𝔼 d, if c = d then D else 0) = D / C.γ.n := by simp [expect_eq_sum_div_card]
  simp only [spread, this, expect_sub_distrib, k, Fintype.expect_const] at h
  have : D / C.γ.n ≤ D / 2 := by gcongr; exact_mod_cast n
  linarith

namespace Far
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) {g : F.Pt → ℝ}

def IsPlanar (g : F.Pt → ℝ) : Prop := ∃ φ : Lattices.Lat → ℝ, Measurable φ ∧ Bdd φ ∧ (F.w fun z => |g z - φ (F.plane z)|) = 0

theorem lusin {φ : Lattices.Lat → ℝ} (m : Measurable φ) (b : Bdd φ) : (F.lattice fun l => |ultrafilterLimitMean F.𝒰 (fun i => φ (l i)) - φ (limUnder F.𝒰 l)|) ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  have int {φ : Lattices.Lat → ℝ} (m : Measurable φ) (b : Bdd φ) : Integrable φ := b.elim fun C k => .of_bound m.aestronglyMeasurable C (.of_forall k)
  obtain ⟨ψ, near, -⟩ := (int m b).exists_boundedContinuous_integral_sub_le (half_pos e)
  have d : Bdd fun Λ => |φ Λ - ψ Λ| := (b.sub ⟨_, ψ.norm_coe_le_norm⟩).abs
  have n : Measurable fun Λ => |φ Λ - ψ Λ| := by fun_prop
  have ⟨C, k⟩ := d
  have mean : (F.lattice fun l => ultrafilterLimitMean F.𝒰 fun i => |φ (l i) - ψ (l i)|) = ∫ Λ, |φ Λ - ψ Λ| :=
    (Weight.ulim_ultrafilterLimitMean_comm (f := fun _ Λ => |φ Λ - ψ Λ|) (C := C) _ (.of_forall fun _ => k)).trans
      ((ultrafilterLimitMean_eq tendsto_const_nhds).trans (Weight.ofMeasure_apply (int n d)))
  refine (F.lattice.mono_ae (g := fun l => (ultrafilterLimitMean F.𝒰 fun i => |φ (l i) - ψ (l i)|) + |φ (limUnder F.𝒰 l) - ψ (limUnder F.𝒰 l)|)
    (F.ae_tendsto_lattice.mono fun l t => ?_) ((Weight.bdd_apply _ (b.comp _)).sub (b.comp _)).abs ((Weight.bdd_apply _ (d.comp _)).add (d.comp _))).trans ?_
  · refine (abs_sub_le _ (ψ (limUnder F.𝒰 l)) _).trans (add_le_add ?_ (abs_sub_comm ..).le)
    rw [← ultrafilterLimitMean_eq ((ψ.continuous.tendsto _).comp t)]; exact Weight.abs_sub_le _ (b.comp _) ⟨_, fun _ => ψ.norm_coe_le_norm _⟩
  · rw [Weight.map_add, mean, F.lattice_law n d]; simp only [Real.norm_eq_abs] at near; linarith

theorem ae_tendsto_basis : ∀ᶠ l in F.lattice.ae, ∃ B, Tendsto (fun i => basis (l i)) F.𝒰 (𝓝 B) := by
  obtain ⟨C, -, h⟩ := volume_altitude
  refine F.lattice.ae_iff.2 (le_antisymm (ge_of_tendsto (x := atTop) (f := fun t : ℝ => C / t ^ 2) (tendsto_const_nhds.div_atTop (by simp)) ?_) (by simp))
  filter_upwards [eventually_gt_atTop 0] with t p
  refine (F.lattice.prob_mono fun l n => ?_).trans
    ((F.prob_lattice (measurableSet_le measurable_const (continuous_size.measurable.comp measurable_basis))).trans_le (h t p))
  by_contra k
  obtain ⟨B, -, h⟩ := (isCompact_size_le t).ultrafilter_le_nhds' (F.𝒰.map fun i => basis (l i))
    ((Ultrafilter.eventually_not.2 k).mono fun _ => le_of_not_ge (α := ℝ))
  exact n ⟨B, h⟩

def Smooth (g : F.Pt → ℝ) : Prop :=
  (∀ z z' : F.Pt, Tendsto (fun i => (z' i).1 * (z i).1⁻¹) F.𝒰 (𝓝 1) → (∀ i, (z i).2 = (z' i).2) → g z = g z') ∧
    ∀ ε > 0, ∀ᶠ u in 𝓝 1, ∀ z, |g (F.translate u z) - g z| ≤ ε

theorem isPlanar_of_level [HasModels F] (b : Bdd g) (s : F.Smooth g) (row : Level F.grids g) (column : Level F.grids.swap g) : F.IsPlanar g := by
  have row : (F.lattice fun l => F.slope fun y => F.slope fun x => F.slope fun x' => |g (F.point l y x) - g (F.point l y x')|) ≤ 0 :=
    row.nonpos <| eventually_grid_all fun _ _ _ _ _ r c d h => by
      simp only [drawMean, Weight.prod_apply, Draw.pt, Draw.rows, Draw.cols, Weight.const, Weight.IsMean.mass_eq, one_mul]
      exact F.lattice.congr fun l => (F.slope.sequence.congr fun y => sequence_pair F.slope h fun x x' => |g (F.point l (y r) x) - g (F.point l (y r) x')|).trans
        (F.slope.sequence_eval r fun y => F.slope fun x => F.slope fun x' => |g (F.point l y x) - g (F.point l y x')|)
  have column : (F.lattice fun l => F.slope fun y => F.slope fun y' => F.slope fun x => |g (F.point l y x) - g (F.point l y' x)|) ≤ 0 :=
    column.nonpos <| eventually_map.2 <| eventually_grid_all fun _ _ _ _ _ c r d h => by
      simp only [drawMean, Weight.prod_apply, Draw.pt, Draw.rows, Draw.cols, Weight.const, Weight.IsMean.mass_eq, one_mul]
      exact F.lattice.congr fun l => (F.slope.sequence.congr fun y => F.slope.sequence_eval c fun x => |g (F.point l (y r) x) - g (F.point l (y d) x)|).trans
        (sequence_pair F.slope h fun y y' => F.slope fun x => |g (F.point l y x) - g (F.point l y' x)|)
  let pt (B : G) (y x : F.I → ℕ) : F.Pt := fun i => (B * ofInt (.upper (y i) * .fricke), intEmb (F.p i).gen / (intEmb auxMu * (y i - x i)))
  let Ψ (B) := F.slope fun y => F.slope fun x => g (pt B y x)
  have d : Bdd Ψ := by unfold Ψ; fun_prop
  have c : Continuous Ψ := continuous_iff_continuousAt.2 fun B => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => by
    filter_upwards [((continuous_mul_const B⁻¹).tendsto' B 1 (by simp)).eventually (s.2 ε e)] with u h
    refine F.slope.abs_sub_le_const fun y => F.slope.abs_sub_le_const fun x => ?_
    convert h (pt B y x) using 4; ext i : 1; simp [translate, pt, mul_assoc]
  have m := c.measurable.comp measurable_basis
  refine ⟨_, m, d.comp _, le_antisymm ?_ (F.w.nonneg (fun _ => abs_nonneg _) (b.sub (d.comp _)).abs)⟩
  have last : (F.lattice fun l => |(F.slope fun y => F.slope fun x => g (F.point l y x)) - Ψ (basis (limUnder F.𝒰 l))|) ≤ 0 := by
    refine (F.lattice.congr_ae (F.ae_tendsto_basis.mono fun l ⟨B, t⟩ => ?_) (by fun_prop)
      ((Weight.bdd_apply _ (d.comp _)).sub (d.comp _)).abs).trans_le (F.lusin m (d.comp _))
    congr 2
    refine .trans (F.slope.congr fun y => F.slope.congr fun x => (s.1 (pt B y x) (F.point l y x) ?_ fun _ => rfl).symm) (ultrafilterLimitMean_eq ((c.tendsto B).comp t)).symm
    simpa [pt, crossing, rowBasis, mul_assoc] using t.mul_const B⁻¹
  refine le_trans ?_ (add_nonpos (add_nonpos row column) last)
  calc _ ≤ F.lattice fun l => F.slope fun y => F.slope fun x => (F.slope fun x' => |g (F.point l y x) - g (F.point l y x')|) +
        (F.slope fun y' => F.slope fun x => |g (F.point l y x) - g (F.point l y' x)|) +
        |(F.slope fun y => F.slope fun x => g (F.point l y x)) - Ψ (basis (limUnder F.𝒰 l))| := by
        simp only [w_apply, plane_point, Function.comp]
        refine F.lattice.mono fun l => F.slope.mono fun y => F.slope.mono fun x => ?_
        refine (abs_sub_le ..).trans (add_le_add_left ((abs_sub_le _ (F.slope fun x => g (F.point l y x)) _).trans (add_le_add ?_ ?_)) _)
        · exact le_of_eq_of_le (by simp) F.slope.abs_sub_le
        · exact le_trans (le_of_eq_of_le (by simp) F.slope.abs_sub_le) (F.slope.mono fun y' => F.slope.abs_sub_le)
    _ = _ := by simp

variable {F}

theorem IsPlanar.const_mul (h : F.IsPlanar g) (c : ℝ) : F.IsPlanar fun z => c * g z :=
  let ⟨φ, _, _, h⟩ := h
  ⟨fun Λ => c * φ Λ, by fun_prop, by fun_prop, by simp [← mul_sub, h]⟩

theorem IsPlanar.of_tendsto {f : ℕ → F.Pt → ℝ} (h : ∀ n, F.IsPlanar (f n)) (m : ∀ n, Measurable (f n)) (d : ∀ n, Bdd (f n)) (b : Bdd g)
    (t : ∀ z, Tendsto (f · z) atTop (𝓝 (g z))) : F.IsPlanar g := by
  choose φ k c h using h
  have ⟨C, p, l⟩ := b.exists_pos
  have near := F.isLimit_w.ae_forall (p := fun (n : ℕ) z => |f n z - φ n (F.plane z)| ≤ 1 / (n + 1))
    (fun n => measurableSet_le ((m n).sub ((k n).comp F.measurable_plane)).abs measurable_const)
    fun n => (F.w.eq_zero_iff (fun _ => abs_nonneg _) ((d n).sub ((c n).comp _)).abs).1 (h n) _ Nat.one_div_pos_of_nat
  have u : Bdd fun Λ => max (-C) (min C (limsup (φ · Λ) atTop)) := ⟨C, fun _ => by grind⟩
  refine ⟨_, measurable_const.max (measurable_const.min (.limsup k)), u,
    (F.w.congr_ae (g := fun _ => 0) (near.mono fun z h => ?_) (b.sub (u.comp _)).abs).trans (by simp)⟩
  have := ((t z).congr_dist (squeeze_zero (fun _ => dist_nonneg) h tendsto_one_div_add_atTop_nhds_zero_nat)).limsup_eq
  have := l z
  grind

end Far
end RankTwoForms.Points
