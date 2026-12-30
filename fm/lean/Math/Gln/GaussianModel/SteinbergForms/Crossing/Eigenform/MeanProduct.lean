import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.Defs
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Volume
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.CocompactLattice

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations.Ideles Finset Filter Topology MeasureTheory ComplexConjugate IsLattice

variable [Datum] {p : ℕ} [Fact p.Prime] {P : SplitPrime D p} {a : Place F → ℂ} {φ : (Full D)ˣ → ℂ} {h h' : (Full D)ˣ}

def corr (φ : (Full D)ˣ → ℂ) (h h' : (Full D)ˣ) : ℂ := ∫ x, conj (φ (x.1 * h)) * φ (x.1 * h') ∂prob (NormOneGroup.of (B := D) FullAdeleRing)

theorem conj_correlation_swap : conj (corr φ h h') = corr φ h' h := by simp only [corr, ← integral_conj, map_mul, Complex.conj_conj, mul_comm]

namespace IsForm
variable (f : IsForm a φ)
include f

theorem integrable (h h') : Integrable (fun x => conj (φ (x.1 * h)) * φ (x.1 * h')) (prob (NormOneGroup.of (B := D) FullAdeleRing)) := by
  have := f.continuous
  have c : Continuous fun x : NormOneGroup D FullAdeleRing => conj (φ (x.1 * h)) * φ (x.1 * h') := by fun_prop
  exact (c.continuousOn.integrableOn_compact (μ := volume) (exists_domain (NormOneGroup.of (B := D) FullAdeleRing)).choose_spec.2.1 |>.mono_set subset_closure).integrable.smul_measure
    (ENNReal.inv_ne_top.2 ((isFundamentalDomain _).measure_ne_zero (NeZero.ne _)))

theorem translateMeanProduct_mul_left (g : NormOneGroup D FullAdeleRing) (h h') : corr φ (g * h) (g * h') = corr φ h h' := by
  simpa [corr, mul_assoc] using Periodic.integral_mul_right (d := NormOneGroup.of (B := D) FullAdeleRing) (f := fun x => conj (φ (x.1 * h)) * φ (x.1 * h'))
    (fun γ x => by simp [mul_assoc, f.left]) g

theorem translateMeanProduct_unitOf_mul (δ h h') : corr φ (Alg.unitOf FullAdeleRing δ * h) (Alg.unitOf FullAdeleRing δ * h') = corr φ h h' := by
  let d := NormOneGroup.of (B := D) FullAdeleRing
  let c := G.conj (Alg.unitOf FullAdeleRing δ)
  let u (x : NormOneGroup D FullAdeleRing) := conj (φ (x.1 * (Alg.unitOf FullAdeleRing δ * h))) * φ (x.1 * (Alg.unitOf FullAdeleRing δ * h'))
  have pres : MeasurePreserving c := G.measurePreserving_conj _
  have e (γ) : c (d γ) = d (MulAut.conjNormal δ γ) := Subtype.ext (by simp [c, d])
  have k (x) : u (c x) = conj (φ (x.1 * h)) * φ (x.1 * h') := by simp [u, c, mul_assoc, f.left]
  have dom := isFundamentalDomain_of d (pres.measurable (exists_domain d).choose_spec.1) fun x =>
    ((MulAut.conjNormal δ).toEquiv.existsUnique_congr fun γ => by simp [e]).2 ((exists_domain d).choose_spec.2.2 (c x))
  simp only [corr, prob, integral_smul_measure]; congr 1
  rw [← pres.setIntegral_preimage_emb (equivOfBijective c.toMonoidHom (G.continuous_conj continuous_const continuous_id) c.bijective).toHomeomorph.measurableEmbedding u]
  simp only [k]
  exact dom.setIntegral_eq (isFundamentalDomain d) (by rintro ⟨_, γ, rfl⟩ x; simp [d, Subgroup.smul_def, mul_assoc, f.left])

theorem trace_eq_zero {b} (t : HasTrace P b φ) (ne : φ 1 ≠ 0) (z : ∀ x : NormOneGroup D FullAdeleRing, φ (x * (P.full.gl (step p))⁻¹) = 0) : b = 0 := by
  by_contra nb
  let r := (unitReducedNorm (P.full.gl (step p)))⁻¹
  have all (j : ℕ) : ∀ g, unitReducedNorm g = r ^ (j + 1) → φ g = 0 := by
    induction j with
    | zero => exact fun g e => by simpa using z ⟨g * P.full.gl (step p), by simp [NormOneGroup, e, r]⟩
    | succ j ih =>
      intro g e
      obtain ⟨ι, _, k, -, sum⟩ := t.sum
      have := (sum g).symm.trans <| sum_eq_zero fun i _ => by
        obtain ⟨u, w, -, wm, o⟩ := exists_special (k i).2 (.mk0 (p : ℚ_[p]) (NeZero.ne _))
        rw [step, o, map_mul, ← mul_assoc, t.unramified _ wm, ← step]
        exact ih _ (by rw [map_mul, map_mul, map_mul, ← Split.val_sl, G.unitReducedNorm_eq_one, e, one_mul, pow_succ, inv_mul_cancel_right])
      simpa [nb, NeZero.ne p] using this
  exact ne (by rw [← f.fixed.central r, mul_one]; exact all m _ (Units.ext (by simp [-val_unitNrd, val_unitNrd (central r)])))

theorem translateMeanProduct_mul_step {b} (t : HasTrace P b φ) (i : P.full.glAt (h⁻¹ * h') ∈ integralGL ℚ_[p]) :
    (∑ i ∈ range n, p ^ i : ℕ) * corr φ h (h' * P.full.gl (step p)) = (√p : ℝ) ^ m * b * corr φ h h' := by
  obtain ⟨ι, _, k, card, sum⟩ := t.sum
  have e (j) : corr φ h (h' * P.full.gl (k j * step p)) = corr φ h (h' * P.full.gl (step p)) := by
    obtain ⟨u, w, um, wm, e⟩ := exists_special (k j).2 (.mk0 (p : ℚ_[p]) (NeZero.ne _))
    rw [← f.translateMeanProduct_mul_left (G.conj h' (P.full.sl u)) h (h' * P.full.gl (step p))]
    refine integral_congr_ae (.of_forall fun x => congrArg₂ (fun a b => conj a * b) ?_ ?_)
    · rw [G.val_conj, Split.val_sl, Split.conj_gl, gl_mul_eq, ← mul_assoc, t.unramified]
      simpa [mul_assoc] using mul_mem (mul_mem i um) (inv_mem i)
    · rw [step, e, map_mul, ← mul_assoc, ← mul_assoc, t.unramified _ wm]; simp [mul_assoc]
  rw [← card, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_congr rfl fun j _ => e j]
  simp only [corr]
  rw [← integral_finsetSum _ fun _ _ => f.integrable .., ← integral_const_mul]
  congr 1; ext x
  simp only [← mul_sum, ← mul_assoc x.1, sum]; ring

end IsForm
end SteinbergForms.Crossing
