import Gln.GaussianModel.Foundations.Motives.NumberFields.Faithful.Main
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.Faithful.Separation
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.Faithful.Congruence
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.Faithful.Twist
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.FaithfulCode
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.MarkedLine.Main
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.LocalSolutions.Main
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Marks.Main

open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields
namespace LanglandsGroupTheory.AnyScale.Fields
open Finset Filter Topology GaussianFoundations.Theta AnyScale.Fields.Faithful
open GaussianFoundations.Motives.Fields.Faithful (conjPrime exists_cluster frequently_conjPrime_ne le_atTop pnorm_conjPrime)
open Ideles hiding Class
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K]

variable {L : Lin} [World L] {C : ℝ}

theorem exists_line (𝓜 : LargeMatrices K L) (charges : Marks.HasCharges L C) {g : K ≃ₐ[ℚ] K} (ne : g ≠ 1) {𝒰 : Ultrafilter ℕ}
    (H : ∀ k > 0, ∀ᶠ m in 𝒰, 0 < m ∧ k ∣ m) :
    ∃ X : Line 𝓜, 0 ∈ X.unmarkedPoints₃ ∧ ∃ c > 0, ∀ᶠ m in 𝒰, c ≤ 𝔼 i ∈ range m, dist ((conjLine g X).value m 0 i) (X.value m 0 i) := by
  by_contra! fixed
  obtain ⟨⟨_, B⟩, _, B'⟩ := And.intro (exists_bubbles 𝓜) (exists_bubbles (Faithful.twist g 𝓜))
  have := Marks.marksSeparate 𝓜 B charges
  obtain ⟨u, u1, n, cluster⟩ := exists_cluster (pnorm_conjPrime g) (frequently_conjPrime_ne ne)
  obtain ⟨T, c, c0, k, k0, apart⟩ := Faithful.exists_apart B u1 n
  have same (x ε) (e : 0 < ε) : ∀ᶠ m in 𝒰, ∀ z ∈ cube K 1, dist ((twistTest g T).val m x z) (T.val m x z) ≤ ε := by
    filter_upwards [(T.isStep_line x).finite.eventually_all.2 fun X _ =>
      eventually_imp_distrib_left.2 fun r => fixed X r ε e] with m h z z1
    unfold Test.val; split_ifs with r
    · rw [twistTest_line, value_twistLine, dist_stack]
      simpa only [expect_eq_sum_div_card, card_range] using (h _ ⟨z, z1, rfl⟩ (T.zero_mem z1 r x)).le
    · simpa using e.le
  have e : 0 < c / 9 := by positivity
  obtain ⟨O, o, -, near⟩ := T.exists_near e
  obtain ⟨p, ⟨j, o⟩, h⟩ := ((cluster O o).and_eventually
    (Faithful.invariant T B H (twistTest g T) B' (conjPrime g) (fun _ => rfl) (pnorm_conjPrime g) same e)).exists
  have t : Tendsto (u * ·) (fine K) (fine K) := tendsto_comap_iff.2 (by simpa [Function.comp_def, u1] using tendsto_inorm)
  obtain ⟨b, b0, all⟩ := eventually_fine.1 ((h j).and (apart.and (t.eventually near)))
  obtain ⟨h, apart, near⟩ := all (realIdele K (-Real.log b)) (by simp [Real.exp_log b0])
  generalize realIdele K (-Real.log b) = x at *
  generalize (primeIdele (conjPrime g p) / primeIdele p) ^ j = v at *
  obtain ⟨m, h, ⟨-, d⟩, apart, thick⟩ := (h.and ((H k k0).and (Faithful.le_atTop H
    (apart.and ((tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).eventually_le_const e))))).exists
  have := meanDist_le (V := 0) fun z k => (near (v * x) (by rwa [mul_div_mul_right_eq_div]) z k).1 m
  rw [meanDist_comm] at this
  linarith [apart d, meanDist_triangle (V := 0) (T.isStep_val m (u * x)) (T.isStep_val m (v * x)) (T.isStep_val m x)]

end LanglandsGroupTheory.AnyScale.Fields
