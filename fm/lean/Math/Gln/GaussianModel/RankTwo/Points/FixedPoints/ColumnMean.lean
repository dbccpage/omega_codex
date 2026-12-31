import Gln.GaussianModel.RankTwo.Points.FixedPoints.Defs
import Gln.GaussianModel.RankTwo.Points.FixedPoints.DiscCoordinate
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Laws
import Gln.GaussianModel.RankTwo.Points.RowBasisChange

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Planes Filter Topology Finset Lattices Fixed
open ValuedField hiding move
open _root_.RankTwoForms.Points.Rows (IntegralAtPrime)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) (Y : Rules W) {α : Type} [Fintype α] {n : ℕ} {θ ε : ℝ}
  (p : α → Equiv.Perm Site) (m : α → Member) (X : (F.K.Red θ).Sub (Σ _ : α, Unit))

@[fun_prop] theorem bdd_testOf : Bdd (F.testOf Y p m X) := .exc ..

theorem measurable_testOf (o : 0 < θ) : Measurable (F.testOf Y p m X) := by
  obtain ⟨R, e⟩ := Rows.exists_map_lat (raiseMod_le_ball X)
  convert (ValuedLimit.Definable.const R).measurable_excMod ((ValuedLimit.Definable.block (F.definable_value Y) p m).comap .snd) o with z
  rw [testOf, ← fibMod_raiseMod X, ← fibMod_sub, excess_fibMod, inf_eq_left.2 (raiseMod_le_ball X), ← e, len_map _ _ _, excMod]
  have (Z : F.K.Mod (Σ _ : α, Unit)) : Z.comap .snd = (⊤ : F.K.Mod (Σ _ : α, Unit)).prod Z := by ext; simp
  rw [Hom.map_comap, this, this, ← ball_prod, ← Lin.Sub.prod_sup, top_sup_eq]

theorem abs_testOf_le (z) : |F.testOf Y p m X z| ≤ Fintype.card α := (abs_of_nonneg (exc_nonneg ..)).trans_le ((excess_le_rk₂ ..).trans ((rk_mono le_top).trans (by simp)))

theorem testOf_congr {z z'} (h : F.value Y z = F.value Y z') : F.testOf Y p m X z = F.testOf Y p m X z' := by rw [testOf, h, testOf]

theorem abs_testOf_sub_le (m' z z') : |F.testOf Y p m X z - F.testOf Y p m' X z'| ≤ ∑ j, dist (F.value Y z (m j)) (F.value Y z' (m' j)) := by
  have this (m m' z z') : F.testOf Y p m' X z' - F.testOf Y p m X z ≤ ∑ j, dist (F.value Y z (m j)) (F.value Y z' (m' j)) := by
    grw [testOf, excess_triangle₄ _ (redMod θ (blockOf (F.value Y z) p m)), (redMod θ).excess_spec_le, excess_le_dist₂ (blockOf (F.value Y z) p m)]
    simp [testOf, dist_sigma]
  exact abs_sub_le_iff.2 ⟨by simpa only [dist_comm] using this m' m z' z, this ..⟩

theorem abs_sub_le_excess {Λ : Planes.Levels W} (d : Disjoint Λ.sites Y.sites) (l) (o : 0 < θ) (pos : 0 < n) {c : Bool × Fin n → F.I → _}
    (h : ∀ᶠ i in F.𝒰, (∀ a, Powers (IntegralAtPrime W (F.p i)) (c a i)) ∧ ∀ b, Pairwise fun a a' => Distinct (IntegralAtPrime W (F.p i)) (c (b, a) i) (c (b, a') i)) (z : _ → F.Pt) :
    |(Weight.uniform _ fun a => F.testOf Y p m X (z (true, a))) - Weight.uniform _ fun a => F.testOf Y p m X (z (false, a))| ≤
      2 * ∑ j, excess F Λ l θ c fun a => F.value Y (z a) (m j) := by
  simp only [Weight.uniform_apply, Fintype.card_fin]
  exact (nodes F Λ l o h).abs_le o pos (A := fun j a => F.value Y (z a) (m j)) Λ.finite.countable Y.countable d (fun _ _ => F.on_member ..) (fun _ _ => F.rk_member ..) p X

theorem eventually_distinct (n) : ∀ᶠ i in F.𝒰, ∀ k b, Pairwise fun a a' : Fin n => Distinct (IntegralAtPrime W (F.p i)) (num k (b, a)) (num k (b, a')) :=
  (F.tendsto.eventually_gt_atTop n).mono fun i l k b a a' h => ⟨by simpa [num, Fin.val_inj], by
    simpa [num] using Rows.powers_inv (W := W) (p := F.p i) (u := a - a') fun d => by have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega); omega⟩

theorem value_lower (g : F.I → G) {k k' : F.I → FldInt} (h : ∀ i, (F.p i).residue (k i) = (F.p i).residue (k' i)) :
    F.value Y (fun i => (g i * slide (k i : Adele), 0)) = F.value Y fun i => (g i * slide (k' i : Adele), 0) := F.value_eq_of_near Y fun m _ o =>
  ((F.tendsto_real.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1 * 1)).mono fun i l => by
    rw [← add_sub_cancel (k' i) (k i), map_add, slide_add]
    simpa [Member.problem, mul_assoc] using (near_row (F.p i) (g := m.g * (g i * slide (k' i))) (s := m.leg 0 * (F.p i).leg) (w := m.leg 1) (α := 0) (α' := 0)
      (.slide (k i - k' i)) (by simp [RayPrime.mem_ideal, h]) (by rwa [Leg.coe_mul, RayPrime.coe_leg, ← mul_one (m.leg 1 : ℝ)]) (by simp)).mono o.le

def columnMean (g : F.I → G) : ℝ := F.slope fun k => F.testOf Y p m X fun i => (g i * slide ((k i : FldInt) : Adele), 0)

@[fun_prop] theorem bdd_columnMean : Bdd (F.columnMean Y p m X) := by unfold columnMean; fun_prop

theorem slope_eq_columnMean (o : 0 < θ) (g : F.I → G) (e : F.I → ℕ → FldInt) (σ : ∀ i, Equiv.Perm (ZMod (F.p i).1)) (h : ∀ i (k : ℕ), (F.p i).residue (e i k) = σ i k) :
    (F.slope fun k => F.testOf Y p m X fun i => (g i * slide (e i (k i) : Adele), 0)) = F.columnMean Y p m X g := by
  let z (i) (r : ZMod (F.p i).1) : G × Motives.Qbar := (g i * slide ((r.val : FldInt) : Adele), 0)
  have lim (σ : ∀ i, Equiv.Perm (ZMod (F.p i).1)) : Weight.IsLimit F.𝒰 (fun i => (Weight.uniform _).map (z i)) (F.slope.map fun k i => z i (σ i (k i))) := by
    have e (i) : (slopes (F.p i)).map (fun k => z i (σ i k)) = (Weight.uniform _).map (z i) :=
      Weight.ext fun f => (slopes_residue fun r => f (z i (σ i r))).trans (uniform_bijective (σ i).bijective fun r => f (z i r))
    simpa only [e] using (Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)).map fun i (k : ℕ) => z i (σ i k)
  have := (lim σ).unique (lim 1) (F.measurable_testOf Y p m X o) (by fun_prop)
  rw [Weight.map_apply, Weight.map_apply] at this
  refine Eq.trans (F.slope.congr fun k => ?_) (this.trans (F.slope.congr fun k => ?_)) <;> dsimp only [z]
  all_goals apply testOf_congr; apply value_lower; simp [h]

end RankTwoForms.Points.Far
