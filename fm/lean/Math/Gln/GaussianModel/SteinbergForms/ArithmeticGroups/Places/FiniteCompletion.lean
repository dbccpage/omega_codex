import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.Basic
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.FiniteCompletion
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SimpleAlgebra

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology Matrix Function

open SteinbergRankThree.Places (eventually_unramified exists_padicEquiv)

variable {K : Type} [NontriviallyNormedField K]

theorem exists_conj_integral [Base] {S : Set (Mat K)} (c : IsCompact S) (m : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) :
    ∃ g : GL (Fin n) K, ∀ a ∈ S, ∀ i j, ‖(g.1 * a * g⁻¹.1) i j‖ ≤ 1 := by
  let L : Set (Fin n → K) := ⋃ i, (fun a : Mat K => a i) '' insert 1 S
  have l : IsCompact {g : Mat K | ∀ i, g i ∈ L} := isCompact_pi_infinite fun _ => isCompact_iUnion fun i => (c.insert 1).image (continuous_apply i)
  have one (i) : (1 : Mat K) i ∈ L := Set.mem_iUnion.2 ⟨i, 1, .inl rfl, rfl⟩
  obtain ⟨g, h, top⟩ := l.exists_isMaxOn ⟨1, one⟩ (f := fun g => ‖g.det‖) (by fun_prop)
  have pos : 0 < ‖g.det‖ := lt_of_lt_of_le (by simp) (isMaxOn_iff.1 top 1 one)
  obtain ⟨g, rfl⟩ := g.isUnit_iff_isUnit_det.2 (norm_pos_iff.1 pos).isUnit
  refine ⟨g, fun a s i j => ?_⟩
  have := isMaxOn_iff.1 top (g.1.updateRow j ((g.1 * a) i)) fun k => by
    obtain rfl | n := eq_or_ne k j
    · obtain ⟨r, b, t, (e : b r = _)⟩ := Set.mem_iUnion.1 (h i)
      refine Set.mem_iUnion.2 ⟨r, b * a, .inr (t.elim (by rintro rfl; simpa) (m _ · _ s)), ?_⟩
      simp [mul_apply_eq_vecMul, e]
    · rw [updateRow_ne n]; exact h k
  rwa [← g.inv_mul_cancel_right (g.1 * a), mul_apply_eq_vecMul, vecMul_eq_sum, det_updateRow_sum, norm_smul, mul_le_iff_le_one_left pos] at this

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)}

theorem exists_dual : ∃ c : Fin (n ^ 2) → B, ∀ (K : Type) [NormedField K] [Algebra F K] (x : Alg B K) i, Alg.coords x i = trd (Alg.of K (c i) * x) := by
  choose c e using Alg.exists_repr_eq (B := B)
  exact ⟨c, fun K _ _ x i => (e i K x).trans (reducedTrace_mul_comm ..)⟩

section
variable [Algebra F K]

theorem det_algEquiv (ρ : Alg B K ≃ₐ[K] Mat K) (x) : (ρ x).det = reducedNorm₂ x := det_eq_reducedNorm₂ (ρ : Alg B K →+* Mat K) (.id K) (by simp) x
theorem trace_algEquiv (ρ : Alg B K ≃ₐ[K] Mat K) (x) : (ρ x).trace = trd x := trace_eq_reducedTrace₂ (ρ : Alg B K →+* Mat K) (.id K) (by simp) x

end

variable (B S)

theorem eventually_algEquiv : ∀ᶠ v : Place F in cofinite, ∃ ρ : Alg B (v.adicCompletion F) ≃ₐ[v.adicCompletion F] Mat (v.adicCompletion F),
    ∀ x r, ‖Alg.coords x‖ ≤ r ↔ ∀ i j, ‖ρ x i j‖ ≤ r := by
  obtain ⟨c, e⟩ := exists_dual (B := B)
  have int (a : Fin (n ^ 2) → F) : ∀ᶠ v : Place F in cofinite, ∀ i, ‖algebraMap F (v.adicCompletion F) (a i)‖ ≤ 1 :=
    eventually_all.2 fun i => (eventually_norm_le (algebraMap F _ (a i))).mono fun v h => ev_algebraMap v _ ▸ h
  filter_upwards [eventually_norm_nat F (Fact.out : ℓ.Prime).ne_zero, eventually_all.2 fun i => int ((basisD B).repr (c i))] with v nb ic
  let K := v.adicCompletion F
  have cb (i) : Alg.coords (Alg.of K ((basisD B) i)) = Pi.single i 1 := funext fun j => by
    rw [Alg.coords_apply, ← Alg.basis_apply, Module.Basis.repr_self, Finsupp.single_eq_pi_single]
  obtain ⟨ρ⟩ : Nonempty (Alg B K ≃ₐ[K] Mat K) := by
    refine ((Cyclic.split_or (B := B) v).resolve_right fun h => ?_).map Alg.equivOf
    exact ((norm_int_lt_iff v _).2 h.1).ne (by simpa using nb)
  obtain ⟨ρ, h⟩ : ∃ ρ : Alg B K ≃ₐ[K] Mat K, ∀ x, ‖Alg.coords x‖ ≤ 1 → ∀ i j, ‖ρ x i j‖ ≤ 1 := by
    have k : IsCompact {x : Alg B K | ‖Alg.coords x‖ ≤ 1} := by
      convert (Alg.coords (B := B) (R := K)).toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)
      exact Set.ext fun x => (mem_closedBall_zero_iff (a := Alg.coords x)).symm
    obtain ⟨g, h⟩ := exists_conj_integral (k.image (f := ρ) (IsModuleTopology.continuous_of_linearMap ρ.toLinearMap)) <| by
      rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
      exact ⟨x * y, (Alg.norm_coords_mul x y).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans b), map_mul ..⟩
    exact ⟨ρ.trans (MulSemiringAction.toAlgEquiv K _ (ConjAct.toConjAct g)), fun x m => h _ ⟨x, m, rfl⟩⟩
  refine ⟨ρ, fun x r => ⟨fun l i j => ?_, fun l => Alg.norm_coords_le.2 fun k => ?_⟩⟩
  · rw [← Alg.sum_coord x, map_sum, Matrix.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun k _ => ?_
    rw [map_smul, Matrix.smul_apply, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h (Alg.of K ((basisD B) k)) (by rw [cb, Pi.norm_single, norm_one]) i j)).trans (Alg.norm_coords_le.1 l k)
  · rw [e, ← trace_algEquiv ρ, map_mul]
    simp only [trace, Matrix.diag_apply, mul_apply]
    iterate 2 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun _ _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h _ (Alg.norm_coords_le.2 fun i => by rw [Alg.coord_of]; exact ic k i) _ _)).trans (l _ _)

theorem eventually_split : ∀ᶠ v : Place F in cofinite, ∃ s : Split B (Away S) (v.adicCompletion F), (∀ r, s.val r = ev v (Away.adele r)) ∧ s.Integral := by
  filter_upwards [eventually_algEquiv B, S.eventually_cofinite_notMem] with v ⟨ρ, k⟩ h
  exact ⟨.ofAlgEquiv h ρ, fun _ => rfl, fun N m => by simp [Addr.single_mem_lattice, k]⟩

theorem eventually_split_padic : ∀ᶠ v : Place F in cofinite, ∀ (p : ℕ) [Fact p.Prime], pnorm v = p → ∃ s : Split B (Away S) ℚ_[p], s.IsAt v ∧ s.Integral := by
  filter_upwards [eventually_split B S, eventually_unramified F] with v ⟨s, a, b⟩ u p P e
  obtain ⟨φ, k⟩ := exists_padicEquiv e (e ▸ u (e ▸ P.1))
  have k' (x) : ‖φ.symm x‖ = ‖x‖ := by simp [← k]
  exact ⟨{
    val := φ.symm.toRingHom.comp s.val
    mat := (φ.mapMatrix (m := Fin n)).symm.toRingHom.comp s.mat
    single := s.single.comp (φ.mapMatrix (m := Fin n)).toNonUnitalRingHom
    idem := s.idem
    mat_algebraMap r := by ext i j; simp [algebraMap_matrix_apply, apply_ite φ.symm]
    mat_single m := by ext; simp
    single_mat x := (congrArg s.single (φ.mapMatrix.apply_symm_apply _)).trans (s.single_mat x)
    continuous_mat := s.continuous_mat.matrix_map (AddMonoidHomClass.isometry_of_norm _ k').continuous
    continuous_single := s.continuous_single.comp (continuous_id.matrix_map (AddMonoidHomClass.isometry_of_norm _ k).continuous) },
    fun r => by simp [k', a], fun N m => (b N _).trans (by simp [← k])⟩

end SteinbergForms
