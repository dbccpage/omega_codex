import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.RankTwo.BaseField.Basic

namespace RankTwoForms.Arithmetic.Values
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory

variable {L : Lin} [World L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {ι : Type} [Finite ι] {B : L.Sub ι} {ε : ℝ}

theorem exists_event {S : Set Site} (b : N.field B) (count : S.Countable) (o : On S B) (e : 0 < ε) :
    ∃ Q Q' : L.Sub Unit, N.field Q ∧ N.field Q' ∧ On Sᶜ Q ∧ On Sᶜ Q' ∧ IsCompl Q Q' ∧ 0 < rk Q ∧ ∀ s, ∃ R, Θ.field R ∧
      exc (N.act (Z.real s) B ⊓ Q.pow ι) R ≤ ε * rk Q ∧ exc R (N.act (Z.real s) B ⊔ Q'.pow ι) ≤ ε * rk Q := by
  classical
  obtain ⟨u, T, d, n⟩ := (Theory.out L).exists_normal N.galExt (Integers.rich Θ.constants_le) count
  have off : u.In (On Sᶜ) := fun V => On.compl (n.on V) d
  obtain ⟨g₀, -, heavy⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure (μ := u.law) (s := .univ) (by simp)
  let V : Set N.ker := {g | dist (N.act (g₀.1⁻¹ * g) B) B < ε}
  have op : IsOpen V := isOpen_lt (((N.act.continuous b).comp (by fun_prop)).dist continuous_const) continuous_const
  have m := op.measurableSet
  refine ⟨u V, u Vᶜ, n.mem _, n.mem _, off _, off _, u.isCompl m, ?_, fun s => ?_⟩
  · rw [u.rk_eq m]
    exact ENNReal.toReal_pos (heavy V (nhdsWithin_le_nhds (op.mem_nhds (by simpa [V, b])))).ne' (by finiteness)
  have on z : On Tᶜ (N.act z B) := On.compl (N.act.on z b o) d.symm
  have b' := N.act.mem (Z.real s * g₀.1⁻¹) b
  have h := Label.hasIntegral_of_continuous (N.galExt.continuous b') n.on fun g => N.act.on _ b' (on _)
  have k := Label.hasIntegral_on n.on (on (Z.real s))
  have near {g} (v : g ∈ V) : dist (N.galExt g (N.act (Z.real s * g₀.1⁻¹) B)) (N.act (Z.real s) B) ≤ ε := by
    rw [Cover.galExt_apply, N.act.apply_apply _ _ b, mul_assoc, Z.real_comm, N.act.mul_apply _ _ b, (N.act _).dist_eq (N.act.mem _ b) b]
    exact le_of_lt v
  have bound {f : N.ker → ℝ} (p : ∀ g, 0 ≤ f g) (l : ∀ g, f g ≤ if g ∈ V then ε else 0) : ∫ g, f g ∂u.law ≤ ε * rk (u V) :=
    (integral_mono_of_nonneg (.of_forall p) ((integrable_const ε).indicator m) (.of_forall fun g => (l g).trans_eq (Set.indicator_apply V (fun _ => ε) g).symm)).trans_eq
      (by rw [integral_indicator_const _ m, u.rk_eq m, smul_eq_mul, mul_comm])
  refine ⟨_, ((Theory.out L).normalFacts (Integers.rich Θ.constants_le) n).direct_image b' (on _), ?_, ?_⟩
  · refine ((k.inf (u.hasIntegral_event m)).exc_eq_integral h).trans_le (bound (by simp) fun g => ?_)
    split_ifs with v
    · rw [inf_top_eq]; exact (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (near v))
    · exact (excess_eq_zero₂.2 (by simp)).le
  · refine (h.exc_eq_integral (k.sup (u.hasIntegral_event m.compl))).trans_le (bound (by simp) fun g => ?_)
    by_cases v : g ∈ V
    · simpa only [Set.mem_compl_iff, v, not_true, ↓reduceIte, sup_bot_eq] using (excess_le_dist₂ ..).trans (near v)
    · exact (excess_eq_zero₂.2 (by simp [v])).trans_le (by simp [v])

end RankTwoForms.Arithmetic.Values
