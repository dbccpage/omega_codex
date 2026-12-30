import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LineExistence
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) (Λ : Levels W) (l : F.I → ℝ)

theorem polys_mono {v w : ℝ} (h : v ≤ w) : Grid.polys F Λ l v ≤ Grid.polys F Λ l w :=
  have k (v : ℝ) : HasLim fun i => (Λ.frame (l i)).polys Unit v :=
    .of_on (S := Λ.sites) (countable_levels Λ) fun i => Λ.sites_frame (l i) ▸ Frame.on_polys _
  have := k v; have := k w
  F.limit.lim_le_lim fun _ => Acts.polys_mono _ h

theorem rk_polys_le {v : ℝ} (z : 0 ≤ v) : rk (Grid.polys F Λ l v) ≤ v :=
  have : HasLim fun i => (Λ.frame (l i)).polys Unit v := .of_on (countable_levels Λ) fun i => Λ.sites_frame (l i) ▸ Frame.on_polys _
  F.limit.rk_lim_le (.of_forall fun _ => (Acts.rk_polys_eq_min _ z).trans_le (min_le_left ..))

def line (n : ℕ) [NeZero n] : Line F.K (Slope F) := (exists_line F Λ l (NeZero.pos n)).choose

variable (n : ℕ) [NeZero n]

@[simp] theorem line_sites : (line F Λ l n).sites = Λ.sites := (exists_line F Λ l (NeZero.pos n)).choose_spec.1
@[simp] theorem line_N : (line F Λ l n).N = n := (exists_line F Λ l (NeZero.pos n)).choose_spec.2.1
@[simp] theorem line_ε : (line F Λ l n).ε = (n : ℝ)⁻¹ := (exists_line F Λ l (NeZero.pos n)).choose_spec.2.2.1
@[simp] theorem line_apart : (line F Λ l n).apart = Slope.Apart := (exists_line F Λ l (NeZero.pos n)).choose_spec.2.2.2.1
@[simp] theorem line_P (k) : (line F Λ l n).P k = Grid.polys F Λ l (k / n) := congrFun (exists_line F Λ l (NeZero.pos n)).choose_spec.2.2.2.2.1 k
@[simp] theorem line_E (c) : (line F Λ l n).E c = Grid.zeros F Λ l (fun i => c.val i) n := congrFun (exists_line F Λ l (NeZero.pos n)).choose_spec.2.2.2.2.2 c

@[simp] theorem line_van (Θ B S) : (line F Λ l n).van Θ B S = van Λ l n Θ B S := by simp only [Line.van, van, line_E]
@[simp] theorem line_size (Θ B k S) : (line F Λ l n).size Θ B k S = n * total Λ l n Θ (k / n) B S := by simp [Line.size, total, mul_comm]

end RankTwoForms.Integers.Dense
