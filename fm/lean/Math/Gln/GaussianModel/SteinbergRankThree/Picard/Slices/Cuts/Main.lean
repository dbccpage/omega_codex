import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cuts.SubquotientSlicing

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] (R : Pencils ι S)

theorem Pencils.exists_slices {T : Finset ((ι → ℕ) × S)} (h : ∀ s ∈ T, s.2 ∈ R.sec s.1) (r : ℕ) : ∃ D₀, ∀ b v D, D₀ ≤ D → Fits b v D →
    ∃ C, ∀ (E : Graded R.sec (3 • b)) (A B : E.Sub), E.Regular R.x → (∃ M, E.Kills 0 (R.ϖ ^ M)) → B.obj ≤ A.obj →
      ∀ η > 0, A.graded.Regular R.x η → B.graded.Regular R.x η → ∃ Y : List (Graded R.sec D), (∀ P ∈ Y, P.Regular R.x ∧ P.Kills 0 R.ϖ ∧ P.IsPrime T r) ∧
        ∃ u > 0, ∀ a ≤ D, |(Y.map (·.rank a)).sum / u - (charge A v (b + a) - charge B v (b + a))| ≤ C * η := by
  obtain ⟨e, spans⟩ := R.exists_spans
  let m := T.sup (·.1) + e
  obtain ⟨δ, d0, d1⟩ : ∃ δ > (0 : ℝ), δ + T.card * (r * δ) = 1 := ⟨(1 + T.card * r)⁻¹, by positivity, by field_simp⟩
  obtain ⟨D₀, heart⟩ := R.exists_heart ((m + m) ⊔ (m + r • m)) d0
  refine ⟨D₀ ⊔ ((m + m) ⊔ (m + r • m)), fun b v D l fits => ?_⟩
  obtain ⟨C, heart⟩ := heart b v D (le_sup_left.trans l) fits
  refine ⟨2 * (4 ^ (∑ k, D k) + 1) * C, fun E₀ A B reg ⟨M, kills⟩ le η pos ra rb => ?_⟩
  obtain ⟨E, _, H, f, u, u0, keeps, mono, near⟩ := heart E₀ reg
  replace kills := keeps _ (R.pow_mem M) kills
  obtain ⟨F, na, ca⟩ := near A η pos ra
  obtain ⟨G, nb, cb⟩ := near B η pos rb
  obtain ⟨A', B', ⟨Y, good, sum⟩, close⟩ := na.sliced (m := m) (spans D E M H.bot_eq kills) le_sup_left (le_sup_right.trans l) d0.le
    (fun s i => ⟨h s i, add_le_add (Finset.le_sup i) le_rfl⟩) le_sup_right nb (mono A B le) (by simp [m]) kills d1.le
  refine ⟨Y, good, u, u0, fun a p => ?_⟩
  have key {x y z : ℝ} (p : |x - y| ≤ 4 ^ (∑ k, D k) * (u * (C * η))) (q : |y / u - z| ≤ C * η) : |x / u - z| ≤ (4 ^ (∑ k, D k) + 1) * C * η := by
    grw [abs_sub_le _ (y / u), q, ← sub_div, abs_div, abs_of_pos u0, p]; apply le_of_eq; field_simp
  grw [sum a p, sub_div, sub_sub_sub_comm, abs_sub, key (close a p).1 (ca a p), key (close a p).2 (cb a p)]; linarith

end SteinbergRankThree.Picard.Slices
