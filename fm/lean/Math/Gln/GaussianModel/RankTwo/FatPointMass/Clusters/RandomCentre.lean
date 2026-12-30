import Gln.GaussianModel.RankTwo.FatPointMass.Clusters
import Gln.GaussianModel.RankTwo.FatPointMass.HullRank
import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.Torsion
import Gln.GaussianModel.RankTwo.Points.Values.GenericityBaseChange
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset Filter Topology Points Stable
variable {Ω K k : Lin} [Tensor Ω] [Tensor K] [Tensor k] {α : Type} [Fintype α] (p : α → Perm Site) (m : α → Member)

theorem emb_kernel (σ : SitedFieldEmbedding K k) (x) : σ (kernel p m x) = kernel p m fun u => σ (x u) := by simp [kernel, Hom.map_finsetSup]

variable [Complete Ω] [Complete k] [ValuedField K] [IsAddTorsionFree K.M] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w : Weight Q.P}

theorem hull_centre_le (h : Q.IsGeneric w) {N : Ω.Sub Unit} {N'} (v : Q.Values w (fnOver S f N) N') (z : SitedFieldEmbedding Ω k) {Λ ε : ℝ} (l : 1 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ y in w.ae, rawHull (Fun.const k).range Λ (Fun.const k (z N)) (fnOver S (z.comp S.const.incl) (kernel p m S.member)) ≤
      w.hull Λ (N' y) (fun x => kernel p m (Q.value x)) + ε := by
  let u := ultrafilterLimitMean (hyperfilter ℕ)
  let A n := kernel p m fun u => S.const.toLin (S.value (S.generic n) u)
  have eq {L : Lin} [Tensor L] (σ : SitedFieldEmbedding S.const.lin L) : fnOver S σ (kernel p m S.member) = ulim _ fun n => σ (A n) := by
    simp only [← fnEmb_apply, A, emb_kernel]
    simp only [fnEmb_apply, fnOver_member]; simp [kernel, sup_eq_map_sum]
  have sh J : w.share (fun x => kernel p m (Q.value x)) J = u.share (fun n => f (A n)) J := by
    rw [share_ultrafilterLimitMean, ← eq]; refine h.share_eq ?_ J
    rw [← fnEmb_apply, emb_kernel]; simp only [kernel, sup_eq_map_sum]
    exact .map (.sigma fun a => (Q.values_member w _).copy _) _
  have late : ∀ᶠ n in u.ae, ∀ J, exc J (f (A n)) ≤ u.share (fun n => f (A n)) J + ε / 4 / Λ := by
    have d : 0 < ε / 4 / Λ / 2 := by positivity
    have b := below_limitMean_block f p m _ d
    rw [late, Weight.ae_map, eventually_map] at b
    filter_upwards [b, ae_ultrafilterLimitMean.le ((tendsto_ultrafilterLimitMean _ fun n => rk (f (A n))).eventually_const_le (sub_lt_self _ d))] with n b c J
    have q n : exc J (f (A n)) = exc ((fixedPt f (S.generic n)).block p m) (J.comap (sumMat _)) + rk J - rk (f (A n)) := by
      rw [excess_swap₂, ← excess_map_eq_comap, emb_kernel, ← sup_eq_map_sum]; rfl
    simp only [Weight.share, q, Weight.map_sub, Weight.map_add, Weight.const, Weight.IsMean.mass_eq, Weight.map_apply] at b ⊢
    linarith [b (J.comap (sumMat _))]
  have := (torsionFree_emb S.const.incl).2 ((torsionFree_emb f).1 ‹_›)
  obtain ⟨a, n, pos, le, t⟩ := exists_meanRank l (ε := ε / 4) (by positivity)
  have pos : (0 : ℝ) < a := mod_cast pos
  have d : 0 < a * (ε / 4) := by positivity
  obtain ⟨x, big, late⟩ := (((u.pow n).frequently_const_lt ((sub_lt_self _ d).trans_le (t Ω ℕ u N fun n => S.const.incl (A n)))).and_eventually (u.ae_pow late)).exists
  have r := h.type.tendsto_excess (Tracks.finsetInf (fun i : Fin a => v.comap (.pull fun _ => i)) univ) (Q.values_of_const w (S.const.incl_mem (relations a fun j => A (x j))))
  have r : Tendsto (fun y => exc ((N' y).pow (Fin a)) (relations a fun j => f (A (x j)))) w.ae (𝓝 (exc (N.pow (Fin a)) (relations a fun j => S.const.incl (A (x j))))) := by
    rw [← (fnEmb S f).excess_hom_eq]; simp only [← fnEmb_apply, SubField.toLin_incl] at r
    have pow {L : Lin} (X : L.Sub Unit) : (univ.inf fun i : Fin a => X.comap (.pull fun _ => i)) = X.pow _ := by ext; simp [mem_finsetInf]
    simpa [relations, pow, -Emb.excess_hom_eq] using r
  filter_upwards [r.eventually_const_lt big] with y big
  rw [eq, ← hull_eq_rawHull (share_ultrafilterLimitMean _), ← sub_le_iff_le_add]
  refine (sub_le_sub_right (u.hull_emb z N fun n => S.const.incl (A n)).le _).trans (w.le_hull fun J => le_of_mul_le_mul_left ?_ pos)
  have b : exc (J.pow (Fin a)) (relations a fun j => f (A (x j))) ≤ a * Λ * (u.share (fun n => f (A n)) J + ε / 4 / Λ) := calc
    _ ≤ ∑ j, exc J (f (A (x j))) := by
      rw [relations, excess_comap₄, ← excess_pi₂]; refine excess_mono₃ ?_ le_rfl
      rintro _ ⟨x, m, rfl⟩; exact mem_pi.2 fun j => map_ev_le J j.1 ⟨x, m, rfl⟩
    _ ≤ _ := (sum_le_sum fun j _ => late j J).trans <| by
      have := u.share_nonneg (fun n => f (A n)) J
      rw [sum_const, card_fin, nsmul_eq_mul]; gcongr
  have c := excess_triangle₄ ((N' y).pow (Fin a)) (J.pow _) (relations a fun j => f (A (x j)))
  rw [excess_pow, Nat.card_fin] at c; rw [mul_add, mul_assoc _ Λ (_ / Λ), mul_div_cancel₀ _ (by positivity)] at b
  rw [sh]; linarith

end RankTwoForms.Mass
