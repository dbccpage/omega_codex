import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Main

namespace SteinbergRankThree.Analysis.More

open Matrix ComplexConjugate Image
open scoped ComplexOrder

variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] {d : ℕ} (σ : G →ₜ* unitaryGroup (Fin d) ℂ)

theorem isChar_projection {P : Matrix (Fin d) (Fin d) ℂ} (p : IsStarProjection P) (k : ∀ g, Commute P (σ g).1) (ne : P ≠ 0) :
    ∃ (n : ℕ) (_ : NeZero n), IsChar n fun g => (P * (σ g).1).trace := by
  have s : P.IsHermitian := p.isSelfAdjoint
  obtain ⟨f, c, e⟩ := trace_hermitian ((Submonoid.subtype _).comp σ.1) (continuous_subtype_val.comp σ.2) (fun g => (σ g).2) s k
  obtain ⟨n, c⟩ : ∃ n, IsChar n (∑ r ∈ Finset.univ.image s.eigenvalues, fun g => r * f r g) := by
    refine Finset.sum_induction _ (∃ n, IsChar n ·) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) ⟨0, (Automorphic.isChar_const 0).of_eq rfl (by simp)⟩
      (Finset.forall_mem_image.2 fun i _ => ?_)
    obtain e | (e : _ = _) := p.isIdempotentElem.spectrum_subset ℝ (s.eigenvalues_mem_spectrum_real i)
    exacts [⟨0, (Automorphic.isChar_const 0).of_eq rfl (by simp [e])⟩, by simpa [e] using c 1]
  replace c : IsChar n fun g => (P * (σ g).1).trace := c.of_eq rfl fun g => (Finset.sum_apply ..).trans (e g).symm
  refine ⟨n, ⟨fun z => ne (trace_conjTranspose_mul_self_eq_zero_iff.1 ?_)⟩, c⟩
  simpa [s.eq, p.isIdempotentElem.eq, z] using c.map_one

variable [MeasurableSpace G] [OpensMeasurableSpace G] (W : Weil F G) (one : HasMean (fun v => ‖(σ (W.Fr v)).1.trace‖ ^ 2) 1)
include one

theorem projection_eq {P : Matrix (Fin d) (Fin d) ℂ} (p : IsStarProjection P) (k : ∀ g, Commute P (σ g).1) : P = 0 ∨ P = 1 := by
  by_contra! n
  obtain ⟨_, _, a⟩ := isChar_projection σ p k n.1
  obtain ⟨_, _, b⟩ := isChar_projection σ p.one_sub (fun g => (Commute.one_left _).sub_left (k g)) (sub_ne_zero.2 n.2.symm)
  obtain ⟨x, _, u⟩ := mean_square W a
  obtain ⟨y, _, w⟩ := mean_square W b
  obtain ⟨z, r⟩ := Covers.residue_char W (a.mul b.star) 0
  have := one.unique <| ((u.add w).add ((hasMean_of_residue (fun _ => (a.mul b.star).norm_le _) r).re.const_mul 2)).of_eq (fun v => by
    simp only [Complex.sq_norm, Pi.mul_apply, Pi.star_apply, RCLike.star_def, ← Complex.normSq_add, ← trace_add, ← add_mul, add_sub_cancel, one_mul]) rfl
  rw [Complex.natCast_re] at this
  linarith [z.cast_nonneg (α := ℝ)]

theorem irreducible {V : Submodule ℂ (Fin d → ℂ)} (h : ∀ g, ∀ v ∈ V, (σ g).1 *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := V.comap (WithLp.linearEquiv 2 ℂ _).toLinearMap
  obtain ⟨P, e⟩ := EquivLike.surjective (toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) U.starProjection
  have s : star P = P := EquivLike.injective (toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (by rw [map_star, e]; exact isSelfAdjoint_starProjection U)
  have a (v) : P *ᵥ v = (U.starProjection (.toLp 2 v)).ofLp := by rw [← e]; rfl
  have m (v) : P *ᵥ v ∈ V := a v ▸ U.starProjection_apply_mem _
  have f {v} (m : v ∈ V) : P *ᵥ v = v := by rw [a, (U.starProjection_eq_self_iff (v := .toLp 2 v)).2 m]
  have i (g) : P * ((σ g).1 * P) = (σ g).1 * P := ext_iff_mulVec.2 fun v => by simpa using f (h g _ (m v))
  obtain rfl | rfl := projection_eq σ W one (P := P) ⟨ext_iff_mulVec.2 fun v => by simpa using f (m v), s⟩
    fun g => Eq.trans (by simpa [s, mul_assoc] using congrArg star (i g⁻¹).symm) (i g)
  · exact .inl (V.eq_bot_iff.2 fun v k => by simpa using (f k).symm)
  · exact .inr (V.eq_top_iff'.2 fun v => by simpa using m v)

end SteinbergRankThree.Analysis.More
