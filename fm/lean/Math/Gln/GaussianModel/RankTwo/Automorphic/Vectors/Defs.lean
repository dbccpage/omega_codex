import Gln.GaussianModel.RankTwo.Automorphic.Vectors.WhittakerDecay

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate Tate
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {S T : Finset (Place F)} {φ φ' : Fn F} {Ω : Set (GA F)} {v : Place F}

structure Space (f : Eigenform F) where
  (casimir centre : (F →+* ℂ) → ℂ)
  P : Place F → Polynomial ℂ
  ne (v : Place F) : P v ≠ 0

structure Space.Has (R : Space f) (S : Finset (Place F)) (φ : Fn F) : Prop extends IsVector f S φ where
  casimir (σ) : Vectors.casimir σ φ = R.casimir σ • φ
  centre (σ) : lie σ 1 φ = R.centre σ • φ
  recur (v : Place F) : ∀ᶠ g in low v, (R.P v).aeval (leftBy (diagonalGL (primeIdele v) 1)) (W φ) g = 0
  units (v : Place F) : ¬v.asIdeal ∣ f.level → ∀ᶠ g in low v, ∀ u : (v.adicCompletion F)ˣ, ‖u.1‖ = 1 → W φ (diagonalGL (atFin v u) 1 * g) = W φ g

theorem exists_ratio_le (c : IsCompact Ω) (v : Place F) : ∃ C > 0, ∀ k ∈ Ω, ∀ g : GA F,
    ‖fun j => ev v ((g * k).1 0 j)‖ / ‖fun j => ev v ((g * k).1 1 j)‖ ≤ C * (‖fun j => ev v (g.1 0 j)‖ / ‖fun j => ev v (g.1 1 j)‖) := by
  obtain ⟨C, p, l⟩ := ((c.union c.inv).image (f := fun k i j => ev v (k.1 i j))
    (Units.continuous_val.matrix_map (continuous_ev v))).isBounded.exists_pos_norm_le
  have key {k} (m : k ∈ Ω ∪ Ω⁻¹) (g : GA F) (i) : ‖fun j => ev v ((g * k).1 i j)‖ ≤ ‖fun j => ev v (g.1 i j)‖ * C := by
    refine (pi_norm_le_iff_of_nonempty _).2 fun j => ?_
    rw [Units.val_mul, Matrix.mul_apply, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun n _ => ?_
    rw [map_mul]
    exact norm_mul_le_of_le (norm_le_pi_norm (fun j => ev v (g.1 i j)) n)
      ((pi_norm_le_iff_of_nonempty _).1 ((pi_norm_le_iff_of_nonempty _).1 (l _ ⟨k, m, rfl⟩) n) j)
  refine ⟨C * C, by positivity, fun k m g => ?_⟩
  have a := key (k := k⁻¹) (.inr (by simpa)) (g * k) 1
  rw [mul_inv_cancel_right, ← div_le_iff₀ p] at a
  obtain z | q := (norm_nonneg fun j => ev v (g.1 1 j)).eq_or_lt'
  · rw [le_antisymm ((key (.inl m) g 1).trans_eq (by rw [z, zero_mul])) (norm_nonneg _), div_zero]; positivity
  · exact (div_le_div₀ (by positivity) (key (.inl m) g 0) (by positivity) a).trans_eq (by field_simp)

theorem eventually_low {P : GA F → Prop} (h : ∀ᶠ g in low v, P g) (c : IsCompact Ω) : ∀ᶠ g in low v, ∀ k ∈ Ω, P (g * k) := by
  obtain ⟨C, p, l⟩ := exists_ratio_le c v
  simp only [low, (Metric.nhds_basis_ball.comap _).eventually_iff, Set.mem_preimage, mem_ball_zero_iff, norm_div, norm_norm] at h ⊢
  obtain ⟨r, q, h⟩ := h
  exact ⟨r / C, by positivity, fun g s k m => h ((l k m g).trans_lt ((lt_div_iff₀' p).1 s))⟩

theorem eventually_low_arch {P : GA F → Prop} (h : ∀ᶠ g in low v, P g) : ∀ᶠ g in low v, ∀ y, P (g * archGL y) := by
  have e (g : GA F) (y i j) : ev v ((g * archGL y).1 i j) = ev v (g.1 i j) := congr(($(show map (ev v) (g * archGL y) = map (ev v) g by simp)).1 i j)
  rw [low, Filter.eventually_comap] at h ⊢
  exact h.mono fun _ h g q y => h _ (by simpa only [e])

theorem exists_low {P : GA F → Prop} (h : ∀ᶠ g in low v, P g) (c : IsCompact Ω) :
    ∃ r > 0, ∀ k ∈ Ω, ∀ y : Idele F, ‖ev v y.1‖ ≤ r → P (diagonalGL y 1 * k) := by
  obtain ⟨r, p, h⟩ := (Metric.nhds_basis_closedBall.comap _).eventually_iff.1 (eventually_low h c)
  exact ⟨r, p, fun k m y l => h (by simpa [Pi.norm_def, Finset.univ_fin2]) k m⟩

theorem aeval_rightBy (P : Polynomial ℂ) (t h : GA F) : P.aeval (leftBy t) (rightBy h φ) = rightBy h (P.aeval (leftBy t) φ) :=
  congr($((Algebra.commute_of_mem_adjoin_singleton_of_commute (P.aeval_mem_adjoin_singleton ℂ (leftBy t))
    (show Commute (rightBy h) (leftBy t) by ext; simp [mul_assoc])).symm.eq) φ)

namespace Space.Has
variable {R : Space f} (m : R.Has S φ)

theorem zero : R.Has S 0 := ⟨.zero, by simp, by simp, by simp, by simp⟩

include m

theorem add (m' : R.Has S φ') : R.Has S (φ + φ') :=
  ⟨m.1.add m'.1, by simp [m.casimir, m'.casimir], by simp [m.centre, m'.centre], fun v => ((m.recur v).and (m'.recur v)).mono (by simp +contextual),
    fun v n => ((m.units v n).and (m'.units v n)).mono (by simp +contextual)⟩

theorem smul (c : ℂ) : R.Has S (c • φ) :=
  ⟨m.1.smul c, fun _ => by rw [map_smul, m.casimir, smul_comm], fun _ => by rw [map_smul, m.centre, smul_comm],
    fun v => (m.recur v).mono (by simp +contextual), fun v n => (m.units v n).mono (by simp +contextual)⟩

theorem mono (s : S ⊆ T) : R.Has T φ := ⟨m.1.mono s, m.2, m.3, m.4, m.5⟩

theorem right {h : GA F} (i : ∀ v ∉ S, ¬v.asIdeal ∣ f.level → map (ev v) h ∈ localLevel v ⊤) : R.Has S (rightBy h φ) :=
  ⟨m.1.right i, fun _ => by rw [← m.smooth.rightBy_casimir, m.casimir, map_smul], fun _ => by rw [← m.smooth.rightBy_centre, m.centre, map_smul],
    fun v => by simpa [W_rightBy, aeval_rightBy] using eventually_low (m.recur v) (isCompact_singleton (x := h)),
    fun v n => by simpa [W_rightBy, mul_assoc] using eventually_low (m.units v n) (isCompact_singleton (x := h))⟩

theorem right_arch (y) : R.Has S (rightBy (archGL y) φ) := m.right (by simp)

theorem of_span (s : Smooth φ') (a : ∀ σ, Vectors.casimir σ φ' = R.casimir σ • φ') (b : ∀ σ, lie σ 1 φ' = R.centre σ • φ')
    (h : ∀ M : Submodule ℂ (Fn F), IsClosed (M : Set (Fn F)) → (∀ y, rightBy (archGL y) φ ∈ M) → φ' ∈ M) : R.Has S φ' := by
  have key (l : Fn F →L[ℂ] ℂ) : (∀ y, l (rightBy (archGL y) (W φ)) = 0) → l (W φ') = 0 := by simpa [W_rightBy] using h _ (l ∘L W).isClosed_ker
  let e := BoundedContinuousFunction.evalCLM (α := GA F) (β := ℂ) ℂ
  refine ⟨m.imp s fun _ e => h _ isClosed_eigen e.translate_arch, a, b, fun v => (eventually_low_arch (m.recur v)).mono fun g p => ?_,
    fun v n => (eventually_low_arch (m.units v n)).mono fun g p u q => sub_eq_zero.1 (key (e _ - e _) fun y => ?_)⟩
  · exact key (e g ∘L _) fun y => congr($(aeval_rightBy ..) g).trans (p y)
  · simp [e, mul_assoc, p y u q]

protected theorem lie (σ X) : R.Has S (lie σ X φ) :=
  m.of_span (smooth_lie _ _ _) (fun τ => by rw [← map_smul, ← m.casimir]; exact congr($((commute_casimir τ σ X).eq) φ))
    (fun τ => by rw [← map_smul, ← m.centre]; exact congr($((commute_centre τ σ X).eq) φ)) fun _ c h => lie_mem σ X (m.smooth.der_mem c h)

protected theorem der (X) : R.Has S (der X φ) := by
  rw [der_eq_sum, LinearMap.sum_apply]; exact Finset.sum_induction _ _ (fun _ _ => add) zero fun _ _ => m.lie ..

theorem W_units (b : ¬v.asIdeal ∣ f.level) (c : IsCompact Ω) : ∃ r > 0, ∀ k ∈ Ω, ∀ y : Idele F, ‖ev v y.1‖ ≤ r → ∀ u : (v.adicCompletion F)ˣ, ‖u.1‖ = 1 →
    W φ (diagonalGL (y * atFin v u) 1 * k) = W φ (diagonalGL y 1 * k) := by
  simpa only [← mul_assoc, diagonalGL_mul, mul_one, mul_comm (atFin v _)] using exists_low (m.units v b) c

end Space.Has

def Space.vectors (R : Space f) (S : Finset (Place F)) : Submodule ℂ (Fn F) where
  carrier := {φ | R.Has S φ}
  zero_mem' := Has.zero
  add_mem' := Has.add
  smul_mem' c _ m := Has.smul m c

end Automorphic.Vectors
