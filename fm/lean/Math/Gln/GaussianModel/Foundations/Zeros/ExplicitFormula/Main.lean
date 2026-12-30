import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.Strips

noncomputable section
namespace GaussianFoundations.Zeros
open Formula

instance [Riemann] : EnergyFormula where
  out {Z 𝓔 κ} h l := by
    classical
    obtain ⟨J⟩ := exists_weights h
    have o := J.j_one l
    let m (χ t) := if h : χ ∈ Irr Z then J.m ⟨χ, t, h⟩ else 0
    have irr {χ t} (n : m χ t ≠ 0) : χ ∈ Irr Z := by_contra fun h => n (by simp [m, h])
    have e {χ} (h : χ ∈ Irr Z) (t) : m χ t = J.m ⟨χ, t, h⟩ := by simp [m, h]
    have sum {A x} : HasSum (fun π : (Z → ℂ) × ℝ => m π.1 π.2 * normSq π.1 π.2 A) x ↔ HasSum (fun π => J.m π * π.sq A) x := by
      rw [← Function.Injective.hasSum_iff (g := fun π : Mode Z => (π.χ, π.t)) (fun _ _ => by simp [Mode.ext_iff])
        fun π => Not.imp_symm fun n => ⟨⟨π.1, π.2, irr (left_ne_zero_of_mul n)⟩, rfl⟩]
      simp only [Function.comp_def, e (Mode.irr _)]
    refine ⟨⟨m, irr, fun n => e (irr n) _ ▸ J.one_le o (e (irr n) _ ▸ n), fun χ t => ?_, fun χ => ?_, fun t => ?_⟩, fun a => sum.2 ?_, fun a s => ?_⟩
    · by_cases h : χ ∈ Irr Z
      · rw [e h, e (Irr.star h)]; exact J.m_bar ⟨χ, t, h⟩
      · simp [m, h, show star χ ∉ Irr Z from fun k => h (by simpa using Irr.star k)]
    · by_cases h : χ ∈ Irr Z
      · simpa only [e h] using J.sparse l h
      · simp [m, h]
    · exact (e one_mem_irr t).trans (congrArg Complex.re (J.j_plain l t))
    · have s := J.summable o a
      have p := J.term_nonneg o (𝓔.profile a).isBdd
      exact s.hasSum_iff.2 (le_antisymm (s.tsum_le_of_sum_le fun S => (div_le_iff₀' two_pos).1 (J.Q_le o a S)) ((le_div_iff₀' two_pos).1
        (J.energy_le o (𝓔.profile a) fun S => div_le_div_of_nonneg_right (s.sum_le_tsum S fun π _ => p π) zero_le_two).2))
    · exact (J.energy_le o a fun S => div_le_div_of_nonneg_right (sum_le_hasSum S (fun π _ => J.term_nonneg o a.isBdd π) (sum.1 s.hasSum)) zero_le_two).1

end GaussianFoundations.Zeros
