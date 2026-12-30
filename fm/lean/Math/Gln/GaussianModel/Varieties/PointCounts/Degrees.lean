import Gln.GaussianModel.Varieties.Tate.Spectrum
import Gln.GaussianModel.Varieties.YoungSymmetricGroup.Main

noncomputable section

namespace GaussianVarieties.Statement.EquivariantWeilCohomology
open Filter Module Finset GaussianFoundations.Laurent Asymptotics Young

variable {F R Z J : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {γ : Germs F R} [Group Z] [TopologicalSpace Z]
  {modulus : Z →* ℝ} {σ φ} (T : EquivariantWeilCohomology γ modulus σ φ) (X : Factor)

def basis : Basis (Σ j, Fin (finrank ℂ (T.deg X j))) ℂ (T.H X) := (DirectSum.Decomposition.isInternal _).collectedBasis fun j => finBasis ℂ (T.deg X j)

theorem basis_mem (a) : T.basis X a ∈ T.deg X a.1 := DirectSum.IsInternal.collectedBasis_mem ..

instance : Fintype (Σ j, Fin (finrank ℂ (T.deg X j))) := ⟨(range (2 * X.d + 1)).sigma fun _ => univ, fun a => by
  simpa using not_lt.1 fun l => a.2.pos.ne' (Submodule.finrank_eq_zero.2 (T.deg_eq_bot X l))⟩

theorem isBigO_repr (pos : ∀ z, 0 ≤ modulus z) (a b) : (fun z => (T.basis X).repr (T.act z (T.basis X b)) a) =O[⊤] fun z => √(modulus z) ^ a.1 := by
  obtain h | h := eq_or_ne b.1 a.1
  · obtain ⟨n, e, u⟩ := T.unitary X b.1
    refine ((((T.basis X).coord a ∘ₗ e.symm.toLinearMap).toContinuousLinearMap.isBigO_comp (fun z => e (T.act z (T.basis X b))) _).congr_left (by simp)).trans
      (.of_bound ‖e (T.basis X b)‖ (.of_forall fun z => ((sq_eq_sq₀ (by positivity) (by positivity)).1 ?_).le))
    rw [u z _ (T.basis_mem X b), mul_pow, Real.norm_eq_abs, sq_abs, pow_right_comm, Real.sq_sqrt (pos z), h, mul_comm]
  · exact (isBigO_zero ..).congr_left fun z => (DirectSum.IsInternal.collectedBasis_repr_of_mem_ne _ _ h (T.act_mem X _ z _ (T.basis_mem X b))).symm

theorem eventually_traces {P : End ℂ (T.H X)} (par : ∀ j, ∀ x ∈ T.deg X j, P x = (-1 : ℂ) ^ j • x) {l : Filter J} {z : J → Z} (big : ∀ j, 9 ≤ modulus (z j)) {N : J → ℕ → ℂ}
    (H : ∀ e : J → ℕ, (∀ j, 0 < e j) → ∀ m > 0, ∀ (c : Equiv.Perm (Fin m) → ℝ) (W : ℕ), (∀ f : _ → Σ j, Fin (finrank ℂ (T.deg X j)), W ≤ ∑ k, (f k).1 → Kills Sigma.fst c f) →
      (fun j => ∑ σ, c σ • (cyc (fun n => N j (e j * n)) σ - cyc (fun n => (P * (T.act (z j ^ e j)).toLinearMap ^ n).trace ℂ _) σ)) =o[l]
        fun j => ∑ v ∈ range W, √(modulus (z j ^ e j)) ^ v) :
    ∀ᶠ j in l, ∀ n > 0, N j n = ∑ i ∈ range (2 * X.d + 1), (-1) ^ i * (T.on X i (z j ^ n)).trace ℂ _ := by
  have (z : Z) (j) : ∃ x : Fin (finrank ℂ (T.deg X j)) → ℂ, univ.val.map x = T.spec X j z := by
    rw [← (T.on X j z).charpoly_natDegree, ← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.length_toList]
    exact ⟨List.get _, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList, spec]⟩
  choose x h using this
  have pow (z n) : power Sigma.fst (Sigma.uncurry (x z)) n = ∑ i ∈ range (2 * X.d + 1), (-1) ^ i * (T.on X i (z ^ n)).trace ℂ _ :=
    (sum_sigma ..).trans (sum_congr rfl fun j _ => by rw [T.trace_pow, ← h, GaussianCohomology.Weil.powerSum, Multiset.map_map, sum_map_val, mul_sum]; rfl)
  have tr (z n) : (P * (T.act z).toLinearMap ^ n).trace ℂ _ = power Sigma.fst (Sigma.uncurry (x z)) n := by
    rw [pow, ← show (T.act (X := X) (z ^ n)).toLinearMap = _ from map_pow (AlgHom.toEnd.comp T.act) z n |>.trans (rfl : _ = (T.act z).toLinearMap ^ n), LinearMap.trace_eq_matrix_trace ℂ (T.basis X)]
    refine (sum_sigma ..).trans (sum_congr rfl fun j _ => ?_)
    rw [LinearMap.trace_eq_matrix_trace ℂ (finBasis ..), Matrix.trace, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have m := T.act_mem X j (z ^ n) _ (finBasis ℂ (T.deg X j) i).2
    generalize z ^ n = z at *
    simp [LinearMap.toMatrix_apply, basis, par _ _ m, DirectSum.IsInternal.collectedBasis_repr_of_mem _ _ m]; rfl
  have pos (j) : 0 ≤ modulus (z j) := by linarith [big j]
  have sqrt (j) (n : ℕ) : √(modulus (z j) ^ n) = √(modulus (z j)) ^ n := by rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg (pos j) n) (by positivity), pow_right_comm, Real.sq_sqrt (pos j)]
  simp only [← pow]
  refine Young.eventually_eq (ρ := fun j => √(modulus (z j))) (fun j => Real.le_sqrt_of_sq_le (by linarith [big j])) (fun j a => ?_) fun e e0 m m0 c W k => ?_
  · rw [← sqrt, ← norm_spec (h (z j) a.1 ▸ Multiset.mem_map_of_mem _ (mem_univ_val a.2)), Real.sqrt_sq (norm_nonneg _)]; rfl
  refine (H e e0 m m0 c W k).congr (fun j => ?_) (by simp [sqrt])
  have (n : ℕ) : power Sigma.fst (Sigma.uncurry (x (z j ^ e j))) n = power Sigma.fst (Sigma.uncurry (x (z j))) (e j * n) := by rw [pow, pow, pow_mul]
  simp only [tr, this]; simp only [power, pow_mul]; rfl

end GaussianVarieties.Statement.EquivariantWeilCohomology
