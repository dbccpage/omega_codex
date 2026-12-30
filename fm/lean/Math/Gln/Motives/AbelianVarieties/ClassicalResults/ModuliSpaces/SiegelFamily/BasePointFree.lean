import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open Complex Filter Topology
open scoped Real

namespace ThetaBasePointFree
variable {g : ℕ}

lemma cl_prod {τ : sym g} {a : Fin g → ℂ} {f h : (Fin g → ℂ) → ℂ} (e : ℕ) (hf : IsClassicalThetaFunction 1 τ a f)
    (hh : IsClassicalThetaFunction 1 τ (-((e : ℂ) • a)) h) : IsClassicalThetaFunction (e + 1) τ 0 fun z => f z ^ e * h z where
  diff := (hf.diff.pow e).mul hh.diff
  one j z := by rw [hf.one, hh.one]
  tau j z := by
    rw [hf.tau, hh.tau, mul_pow, ← exp_nat_mul, mul_mul_mul_comm, ← exp_add]
    congr 2
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    push_cast
    ring

lemma exists_shift {f : (Fin g → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ) (h0 : f ≠ 0) {e : ℕ} (he : 0 < e)
    (w : Fin g → ℂ) : ∃ a, f (w + a) ^ e * f (w + -((e : ℂ) • a)) ≠ 0 := by
  by_contra! H
  obtain ⟨p, hp⟩ := Function.ne_iff.mp h0
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hc : Continuous f := hf.continuous
  have h1 : ∀ᶠ a in 𝓝 (p - w), f (w + a) ≠ 0 :=
    (show Continuous fun a => f (w + a) by fun_prop).continuousAt.eventually_ne (by simpa using hp)
  have h2 : AnalyticOnNhd ℂ (fun a => f (w + -((e : ℂ) • a))) Set.univ := fun a _ =>
    AnalyticAt.comp (f := fun a => w + -((e : ℂ) • a)) (hf _ trivial) (by fun_prop)
  have h3 := h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ (p - w))
    (h1.mono fun a ha => (mul_eq_zero.mp (H a)).resolve_left (pow_ne_zero _ ha))
  have h4 := h3 (Set.mem_univ ((e : ℂ)⁻¹ • (w - p)))
  apply hp
  simpa [smul_smul, he'] using h4

lemma eq_zero_of_indep {ι κ : Type} [Fintype ι] [Fintype κ] (γ : ι → κ → ℂ) (hγ : LinearIndependent ℂ γ)
    (hc : Fintype.card ι = Fintype.card κ) (v : κ → ℂ) (hv : ∀ i, ∑ c, γ i c * v c = 0) (c : κ) : v c = 0 := by
  classical
  have h1 := hγ.span_eq_top_of_card_eq_finrank' (by simpa using hc)
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h1 ▸ Submodule.mem_top (x := Pi.single c (1 : ℂ)))
  calc v c = ∑ c', (Pi.single c (1 : ℂ) : κ → ℂ) c' * v c' := by simp [Pi.single_apply]
    _ = ∑ i, k i * ∑ c', γ i c' * v c' := by
        simp only [← hk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hv]

end ThetaBasePointFree
open ThetaBasePointFree

theorem noBase : AppellHumbertInputs → StSeries → StBasis → StNoBase := by
  intro _ hS hB g n d m hd hn hm z hz
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h1 := eq_zero_of_indep m.2.2 hm.2 (by simpa using hn) _ (congrFun hz)
  obtain ⟨han, hcl⟩ := (hS g).2.2 1 0 one_pos
  have h2 : AnalyticOnNhd ℂ (classicalThetaSeries 1 0 m.1) Set.univ := fun y _ =>
    AnalyticAt.comp (f := fun y => (m.1, y)) (han (m.1, y) hm.1) (by fun_prop)
  have h3 : classicalThetaSeries 1 0 m.1 ≠ 0 := by simpa using (hB g 1 m.1 0 one_pos hm.1).1.ne_zero 0
  obtain ⟨a, ha⟩ := exists_shift h2 h3 (e := e) (by omega) (z + m.2.1)
  obtain ⟨k, hk⟩ := (hB g (e + 1) m.1 0 (by omega) hm.1).2 _ (cl_prod e ((hcl _ hm.1).2 a) ((hcl _ hm.1).2 _))
  apply ha
  rw [hk]
  simp [h1]

end AbelianMotives.ClassicalResults₂.SiegelFamily
