import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Tower
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.DirectImage

namespace FormsAsCovers.Near.Line
open GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Graph Tests FormsAsCovers.Near.Lift

theorem eq_of_ray {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (V : PolyFun G) (V' : PolyFun G') {g h g' h'} {k : ℕ}
    (e : ∀ j ≥ k, V (g + j • h) = V' (g' + j • h')) : V g = V' g' := by
  have ray {G : Type} [AddCommGroup G] (V : PolyFun G) (g h : G) : ∀ᶠ n in .atTop, (fwdDiff 1)^[n] (fun j : ℕ => V (g + j • h)) = 0 := by
    obtain ⟨n, z⟩ := V.exists_iterate h
    refine Filter.eventually_atTop.2 ⟨n, Nat.le_induction (funext fun j => ?_) fun n _ z => by rw [Function.iterate_succ_apply', z]; exact sub_self _⟩
    simpa [fwdDiff_iter_eq_sum_shift, add_smul, add_assoc] using congrFun z (g + j • h)
  obtain ⟨n, a, b⟩ := ((ray V g h).and (ray V' g' h')).exists
  suffices ∀ f f' : ℕ → ℝ, (fwdDiff 1)^[n] f = (fwdDiff 1)^[n] f' → (∀ j ≥ k, f j = f' j) → f = f' by simpa using congrFun (this _ _ (a.trans b.symm) e) 0
  clear a b
  induction n with
  | zero => exact fun _ _ e _ => e
  | succ n ih =>
    intro f f' a b
    have c j : f (j + 1) - f j = f' (j + 1) - f' j := congrFun (ih (fwdDiff 1 f) (fwdDiff 1 f') a fun j l => by simp [fwdDiff, b j l, b (j + 1) (by omega)]) j
    have s j : f j - f 0 = f' j - f' 0 := by simp only [← Finset.sum_range_sub, c]
    exact funext fun j => by linarith [s j, s k, b k le_rfl]

variable {K P : Type} [OpField K] [Algebra ℚ K] {d : ℕ} [Meets d P] {S : ℕ → Stage K P} {big : ∃ D Q, Stage.Near S D Q ∧ 0 < volume (D ⊔ 0)}
  {H : (Stage.tower S big).space.Convex} {H' : (tower S big).space.Convex}

theorem hilbert_pt (dom : H.1 ∘ Prod.fst ∈ Space.under H') {V : PolyFun (Space.under H)} {V' : PolyFun (Space.under H')}
    (v : ∀ g : (frame _ H).nef, V g = volume g.1.1) (v' : ∀ g : (frame _ H').nef, V' g = (tower S big).vol g) {c : ℝ} (p : 0 ≤ c) {U : Space.under H'}
    (e : U.1 = c • pt) (g) : V' (pullDeg (hom S big) dom g + U) = c * V g := by
  obtain ⟨k, m⟩ := (frame _ H).absorbs g
  refine eq_of_ray V' (c • V) (h := pullDeg (hom S big) dom (Space.polar H)) (h' := Space.polar H) (k := k) fun j l => ?_
  obtain ⟨j, rfl⟩ := exists_add_of_le l
  replace m : g + (k + j) • Space.polar H ∈ (frame _ H).nef := by rw [add_smul, ← add_assoc]; exact add_mem m (nsmul_mem (frame _ H).mem j)
  rw [add_right_comm _ U, ← map_nsmul, ← map_add]
  generalize g + (k + j) • Space.polar H = g at m
  have u : U.1 ∈ (tower S big).space.Convex := e ▸ (tower S big).space.Convex.smul_mem p (pt_mem S big)
  exact (v' ⟨pullDeg (hom S big) dom g + U, (tower S big).space.Convex.add_mem ((hom S big).convex m) u⟩).trans
    ((congrArg (fun u => (tower S big).vol (g.1 ∘ Prod.fst + u)) e).trans ((vol_pt S big m p).trans (congrArg (c * ·) (v ⟨g, m⟩).symm)))

end FormsAsCovers.Near.Line
