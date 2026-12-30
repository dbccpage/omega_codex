import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Cells
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.Basic
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.LatticeCancellation
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers

noncomputable section
namespace RankTwoForms.Integers.Cells
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology ValuedField Square Planes
open Maass.Reduction.ValuationRanks.Valuations (ord Numbers pol HasValue)
open Real (exp log)

section
variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {θ : ℝ} {S : Set Site} {M J : (K.Red θ).Sub ι} {E E' : K.Sub Unit}
  (p : 0 < θ) (e : On S E) (j : On Sᶜ J)
include p e j

theorem corank_sup_redMod : exc ⊤ (J ⊔ (redMod θ E).pow ι) = exc ⊤ J * (1 - rk E) := by
  have := rk_sup_add_inf J ((redMod θ E).pow ι)
  rw [rk_inf_redMod_pow p e j, rk_pow, (redMod θ).rk_eq] at this
  simp only [excess_of_ge₂ le_top, rk_top]; linarith

theorem excess_inf_redMod_eq_sub_rank_mul (e' : On S E') (m : On Sᶜ M) (l : E' ≤ E) :
    exc (M ⊓ (redMod θ E).pow ι) (J ⊔ (redMod θ E').pow ι) = (rk E - rk E') * exc M J := by
  have r {V : (K.Red θ).Sub ι} := rk_inf_redMod_pow (V := V) p e; have r' {V : (K.Red θ).Sub ι} := rk_inf_redMod_pow (V := V) p e'
  have le : (redMod θ E').pow ι ≤ (redMod θ E).pow ι := by gcongr
  generalize (redMod θ E).pow ι = A at *; generalize (redMod θ E').pow ι = B at *
  have mj : On Sᶜ (M ⊓ J) := by sites
  have d : M ⊓ J ⊔ M ⊓ B = M ⊓ (J ⊔ B) := eq_of_le_of_rk_le le_inf_sup (by
    have a := rk_sup_add_inf (M ⊓ J) (M ⊓ B); have b := rk_sup_add_inf M (J ⊔ B)
    rw [← inf_inf_distrib_left, ← inf_assoc] at a; rw [← sup_assoc] at b
    have c := rk_sup_add_inf M J
    linear_combination b - a - rk_sup_add_inf (M ⊔ J) B + rk_sup_add_inf J B + r' mj - r' m - r' j + r' (V := M ⊔ J) (by sites) + (rk E' - 1) * c)
  have a := rk_sup_add_inf (M ⊓ B) (M ⊓ J ⊓ A)
  rw [show M ⊓ B ⊓ (M ⊓ J ⊓ A) = M ⊓ J ⊓ B by order, r' mj, r mj, r' m] at a
  rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, ← d, sup_comm, sup_inf_assoc_of_le _ (inf_le_right.trans le), r m, excess_eq_rank_sub_rank_inf₂]; linarith

end

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L} (Φ : HugePrime Q W)
  {ι κ : Type} [Finite ι] [Finite κ] {p : RayPrime} {θ : ℝ} {u : Posn} {ℓ a b : ℝ}

structure Local (p : RayPrime) where
  v : L.Place
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  point : Galois.Point L K
  unit_pos : 0 < Q.unit (p, v)
  ord_pos : 0 < ord (power W p 1) v
  test_eq {ι κ : Type} [Finite ι] [Finite κ] {θ} (f : Mat ι κ) (X) : 0 < θ →
    test θ f (point X) = testAt (power W p 1) v (θ * (Q.unit (p, v) / Φ.unit / ord (power W p 1) v)) f X

attribute [instance] Local.tensor Local.valued

theorem exists_local [HasCopies L] {v} (u : 0 < Q.unit (p, v)) (o : 0 < ord (power W p 1) v) : ∃ x : Local Φ p, x.v = v := by
  obtain ⟨A, -⟩ := ValuedLimits.of_places (hyperfilter ℕ) (fun _ => L) (fun _ => Numbers.power W p one_pos) (fun _ => v)
    (.of_forall fun _ => ⟨o, div_pos (div_pos u Φ.unit_pos) o⟩)
  exact ⟨⟨v, A.K, A.diagPoint, u, o, fun f X h => tendsto_nhds_unique (A.tendsto_test f (fun _ => X) h) tendsto_const_nhds⟩, rfl⟩

namespace Local
variable {Φ} (x : Local Φ p)

def red (θ : ℝ) : Galois.Point L (x.K.Red θ) :=
  ⟨⟨(redMod θ).toLax.comp x.point.toLax, fun X => ((redMod θ).rk_eq _).trans (x.point.rk_eq X)⟩,
    fun g X => (congrArg (redMod θ ·) (x.point.map_perm g X)).trans ((redMod θ).map_perm g _)⟩

theorem red_apply (X : L.Sub ι) : x.red θ X = redMod θ (x.point X) := rfl

variable (h : 0 < θ)
include h

theorem rk_map_red (f : Mat ι κ) (X) :
    rk ((x.red θ X).map f) = testAt (power W p 1) x.v (θ * (Q.unit (p, x.v) / Φ.unit / ord (power W p 1) x.v)) f X := by
  rw [← x.test_eq f X h, test_eq_rk _ _ h]; rfl

theorem excess_red_eq_reductionRankModulo (X Y : L.Sub ι) : exc (x.red θ X) (x.red θ Y) = Q.reductionRankModulo (p, x.v) (θ / Φ.unit) X Y := by
  have := x.unit_pos; have := x.ord_pos; have := Φ.unit_pos
  rw [reductionRankModulo, show θ / Φ.unit * Q.unit (p, x.v) = ord (power W p 1) x.v * (θ * (Q.unit (p, x.v) / Φ.unit / ord (power W p 1) x.v)) by field_simp,
    excTo_eq_testAt _ _ (by positivity), mul_div_cancel_left₀ _ (by positivity), Tests.exc, ← x.test_eq _ _ h, red_apply, red_apply,
    ← excMod_eq_excess _ _ h, excMod_eq_test _ _ h, x.point.rk_eq, Lax.map_prod]

theorem excess_val_le_excess_red (X Y : L.Sub ι) : exc (val x.v X) (val x.v Y) ≤ exc (x.red θ X) (x.red θ Y) :=
  x.excess_red_eq_reductionRankModulo h X Y ▸ Q.excess_val_le_reductionRankModulo (x := (p, x.v)) X Y x.unit_pos (div_pos h Φ.unit_pos)

theorem pol_le (a : L.Map ι κ) : pol (x.red θ).toSpec a ≤ pol (val x.v) a := by
  simp only [Reduction.ValuationRanks.Valuations.pol_eq]
  exact sub_le_sub_left ((rk_val_le_testAt ..).trans (x.rk_map_red h _ _).ge) _

theorem red_cell_le (F : Q.Factor) (n : 0 ≤ b) (l : b + θ / Φ.unit ≤ a) :
    x.red θ (F.K (cell u ℓ a)) ≤ x.red θ (F.K (shift p.frob (cell u ℓ b))) ∧ x.red θ (F.K (shift p.frob (cell u ℓ a))) ≤ x.red θ (F.K (cell u ℓ b)) := by
  have r := profile_cell (u := u) (ℓ := ℓ) n; have q := profile_cell (u := u) (ℓ := ℓ) (a := a) (by linarith [div_pos h Φ.unit_pos])
  have k σ (z : cell u ℓ b σ ≠ 0) : cell u ℓ b σ + θ / Φ.unit * exp (-σ.1) ≤ cell u ℓ a σ := by
    simp only [cell, strip_of_mem (mem_of_cell z)]; grw [← l]; linarith
  have s := Crossings.vanishes F (τ := θ / Φ.unit) 1 x.unit_pos .zero q (r.shift p.frob) le_rfl (.of_forall fun σ => by
    simpa [shift_apply, (log_prime_pos p).le] using k σ)
  have t := Crossings.vanishes F (τ := θ / Φ.unit) (-1) x.unit_pos .zero (q.shift p.frob) r le_rfl (.of_forall fun σ => by
    simpa [shift_apply, (log_prime_pos p).le, ← sub_eq_add_neg] using k (σ - p.frob))
  simp only [zero_add, F.T_width, inf_top_eq] at s t
  simp only [← excess_eq_zero₂, x.excess_red_eq_reductionRankModulo h, reductionRankModulo, s, t, zero_div, and_self]

theorem corank_cell_sup_shift_cell (F : Q.Factor) (l : sideOf ℓ ≤ 1 / 8) (n : 0 ≤ a) (n' : 0 ≤ b) (big : 2 * (a + b) < θ / Φ.unit)
    (m : (a + b) * mass (cell u ℓ 1) ≤ F.width) :
    F.width * exc ⊤ (x.red θ (F.K (cell u ℓ a)) ⊔ x.red θ (F.K (shift p.frob (cell u ℓ b)))) = Φ.unit * a * b / θ * mass (cell u ℓ 1) := by
  have := x.unit_pos; have := Φ.unit_pos
  have e := x.excess_red_eq_reductionRankModulo h (F.K (cell u ℓ a)) (F.K (shift p.frob (cell u ℓ b)))
  have r := F.rk_K ((profile_cell (u := u) (ℓ := ℓ) n').shift p.frob) (by
    rw [mass_shift, mass_cell]; linarith [mul_nonneg n (profile_cell (u := u) (ℓ := ℓ) zero_le_one).mass_nonneg])
  rw [mass_shift, mass_cell] at r
  rw [exc, (x.red θ).rk_eq, sub_eq_iff_eq_add] at e
  rw [excess_of_ge₂ le_top, e, mul_sub, mul_add, r, reductionRankModulo, ← mul_div_assoc, excTo_cell (Q.onOrbit x.unit_pos) l n n' big F m]
  simp; field_simp; ring

end Local
end RankTwoForms.Integers.Cells
