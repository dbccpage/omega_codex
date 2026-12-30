import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {K K' K'' : Lin} [Tensor K] [Tensor K'] [Tensor K''] [ValuedField K] [ValuedField K'] [ValuedField K''] {ι κ : Type} [Finite ι] [Finite κ] {c d θ : ℝ}

structure SameReducedTests (c : ℝ) (X : K.Sub ι) (X' : K'.Sub ι) : Prop where
  pos : 0 < c
  test_eq {κ : Type} [Finite κ] (M : Mat ι κ) {θ : ℝ} : 0 < θ → test (c * θ) M X' = test θ M X

namespace SameReducedTests
variable {X Z : K.Sub ι} {X' Z' : K'.Sub ι} {X'' : K''.Sub ι}

theorem symm (h : SameReducedTests c X X') : SameReducedTests c⁻¹ X' X := have := h.pos; ⟨by positivity, fun M _ _ => by
  rw [← h.test_eq M (by positivity), mul_inv_cancel_left₀ this.ne']⟩

theorem trans (h : SameReducedTests c X X') (k : SameReducedTests d X' X'') : SameReducedTests (d * c) X X'' := ⟨mul_pos k.pos h.pos, fun M _ p => by
  rw [mul_assoc, k.test_eq M (mul_pos h.pos p), h.test_eq M p]⟩

theorem rk_map (h : SameReducedTests c X X') (M : Mat ι κ) : rk (X'.map M) = rk (X.map M) :=
  tendsto_nhds_unique_of_eventuallyEq ((tendsto_test_atTop M X').comp (tendsto_id.const_mul_atTop h.pos)) (tendsto_test_atTop M X)
    ((eventually_gt_atTop 0).mono fun _ => h.test_eq M)

theorem rk_map_red (h : SameReducedTests c X X') (M : Mat ι κ) : rk ((red X').map M) = rk ((red X).map M) :=
  tendsto_nhds_unique_of_eventuallyEq ((tendsto_test_zero M X').comp (f := (c * ·)) (by simpa using Filter.TendstoNhdsWithinIoi.const_mul h.pos (tendsto_id (x := 𝓝[>] 0))))
    (tendsto_test_zero M X) (eventually_nhdsWithin_of_forall fun _ => h.test_eq M)

theorem excMod_eq (h : SameReducedTests c (X.prod Z) (X'.prod Z')) (p : 0 < θ) : excMod (c * θ) X' Z' = excMod θ X Z := by
  rw [excMod_eq_test _ _ p, excMod_eq_test _ _ (mul_pos h.pos p), h.test_eq _ p]; simpa using h.rk_map .snd

theorem excess_eq_of_sameReducedTests (h : SameReducedTests c (X.prod Z) (X'.prod Z')) : exc X' Z' = exc X Z := by
  simpa [exc, ← Lin.Sub.sup_eq_map] using congr($(h.rk_map (.fst + .snd)) - $(h.rk_map .snd))

theorem excess_reduction_eq (h : SameReducedTests c (X.prod Z) (X'.prod Z')) : exc (red X') (red Z') = exc (red X) (red Z) := by
  simpa [exc, ← Lin.Sub.sup_eq_map] using congr($(h.rk_map_red (.fst + .snd)) - $(h.rk_map_red .snd))

end SameReducedTests
end RankTwoForms.Points
