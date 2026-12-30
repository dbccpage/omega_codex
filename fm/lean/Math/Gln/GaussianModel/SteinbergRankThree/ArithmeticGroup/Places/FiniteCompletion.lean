import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.Basic
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.CubicForm
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra

noncomputable section

namespace SteinbergRankThree.Places

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology Matrix Function

variable {K : Type} [NontriviallyNormedField K]

theorem exists_conj_integral {S : Set (M3 K)} (c : IsCompact S) (m : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) :
    ∃ g : GL (Fin 3) K, ∀ a ∈ S, ∀ i j, ‖(g.1 * a * g⁻¹.1) i j‖ ≤ 1 := by
  let L : Set (Fin 3 → K) := ⋃ i, (fun a : M3 K => a i) '' insert 1 S
  have l : IsCompact {g : M3 K | ∀ i, g i ∈ L} := isCompact_pi_infinite fun _ => isCompact_iUnion fun i => (c.insert 1).image (continuous_apply i)
  have one (i) : (1 : M3 K) i ∈ L := Set.mem_iUnion.2 ⟨i, 1, .inl rfl, rfl⟩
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

variable [Datum]

theorem exists_dual : ∃ c : Fin 9 → D, ∀ (K : Type) [NormedField K] [Algebra E K] (x : Alg K) i, Alg.coords x i = trd (Alg.of K (c i) * x) := by
  have s : Surjective (Alg.of E) := Alg.induction (fun r d => ⟨r • d, Alg.of_smul ..⟩) (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add ..⟩)
  choose c e using fun i => s.exists.1 (Alg.exists_eq_reducedTrace ((Alg.basis E).coord i))
  refine ⟨c, fun K _ _ x i => Alg.induction (fun r d => ?_) (fun x y a b => by simp [mul_add, a, b]) x⟩
  have : basisD.repr d i = divisionReducedTrace (c i * d) := by simpa [← map_mul] using e i (Alg.of E d)
  simp [Alg.coord_of, ← map_mul, this]

section
variable [Algebra E K]

private theorem reducedNorm_eq_algebraMap_mul (x : Alg K) : reducedNorm₂ x = algebraMap E K 6⁻¹ * (trd x ^ 3 - 3 * trd x * trd (x ^ 2) + 2 * trd (x ^ 3)) := rfl

theorem isCubic_reducedNorm : IsCubic (reducedNorm₂ (R := K)) := by
  let B := (LinearMap.mul K (Alg K)).compr₂ trd
  refine ⟨algebraMap E K 6⁻¹ • (trd.smulRight (trd.smulRight trd) + (-3 : K) • trd.smulRight B + (2 : K) • (LinearMap.mul K (Alg K)).compr₂ B), fun x => ?_⟩
  simp [reducedNorm_eq_algebraMap_mul, B, pow_succ]; ring

theorem reducedNorm_algebraMap_add (t : K) (x : Alg K) : reducedNorm₂ (algebraMap K _ t + x) = t ^ 3 + trd x * t ^ 2 + reducedMiddleCoeff x * t + reducedNorm₂ x := by
  have := charZero_of_injective_algebraMap (algebraMap E K).injective
  simp [reducedNorm_eq_algebraMap_mul, reducedMiddleCoeff, Algebra.algebraMap_eq_smul_one t, pow_succ, mul_add, add_mul, map_ofNat]; ring

theorem det_algEquiv (ρ : Alg K ≃ₐ[K] M3 K) (x) : (ρ x).det = reducedNorm₂ x := det_eq_reducedNorm (ρ : Alg K →+* M3 K) (.id K) (by simp) x
theorem trace_algEquiv (ρ : Alg K ≃ₐ[K] M3 K) (x) : (ρ x).trace = trd x := trace_eq_reducedTrace (ρ : Alg K →+* M3 K) (.id K) (by simp) x

theorem norm_reducedTrace_pow_three_le [IsUltrametricDist K] [ProperSpace K] (a : ∀ x : Alg K, reducedNorm₂ x = 0 → x = 0) (x : Alg K) : ‖trd x‖ ^ 3 ≤ ‖reducedNorm₂ x‖ := by
  by_cases! d : ∃ t : K, x = t • 1
  · obtain ⟨t, rfl⟩ := d
    rw [reducedNorm_smul, map_one, mul_one, norm_pow, map_smul, reducedTrace_one₂, norm_smul]
    gcongr; exact mul_le_of_le_one_right (by simp) (IsUltrametricDist.norm_natCast_le_one K 3)
  exact hensel_norm_cube_le_of_cubic_rootless (c := reducedMiddleCoeff x) fun t z => d (-t) (by
    rw [neg_smul, ← Algebra.algebraMap_eq_smul_one]; exact eq_neg_of_add_eq_zero_right (a _ ((reducedNorm_algebraMap_add t x).trans z)))

theorem exists_reducedNorm_eq [IsUltrametricDist K] [ProperSpace K] {π : K} (p : π ≠ 0) (d : ∀ y : K, y ≠ 0 → ∃ n : ℤ, ‖y‖ = ‖π‖ ^ n) (a : K) : ∃ x, reducedNorm₂ x = a := by
  by_cases! h : ∃ x : Alg K, reducedNorm₂ x = 0 ∧ x ≠ 0
  · obtain ⟨x, z, n⟩ := h
    obtain ⟨ρ⟩ := Alg.nonempty_algEquiv n z
    exact ⟨ρ.symm (diagonal (Pi.mulSingle 0 a)), by simp [← det_algEquiv ρ]⟩
  have c : IsCubic fun u : Fin 10 → K => reducedNorm₂ ((Alg.coords (R := K)).symm fun i => u i.succ) + -a * u 0 ^ 3 :=
    (isCubic_reducedNorm.comp ((Alg.coords (R := K)).symm.toLinearMap ∘ₗ LinearMap.funLeft K K Fin.succ)).add ((isCubic_cube (-a)).comp (.proj (φ := fun _ : Fin 10 => K) 0))
  obtain ⟨u, z, n⟩ := c.exists_zero (by fun_prop) (by simp) p d
  have : u 0 ≠ 0 := fun e => n (funext (Fin.cases e (congrFun ((Alg.coords (R := K)).symm.map_eq_zero_iff (x := fun i => u i.succ) |>.1 (h _ (by simpa [e] using z))))))
  exact ⟨(u 0)⁻¹ • Alg.coords.symm fun i => u i.succ, by rw [reducedNorm_smul, eq_neg_of_add_eq_zero_left z]; field_simp⟩

end

theorem eventually_algEquiv : ∀ᶠ v : Place E in cofinite, ∃ ρ : Alg (v.adicCompletion E) ≃ₐ[v.adicCompletion E] M3 (v.adicCompletion E),
    ∀ x r, ‖Alg.coords x‖ ≤ r ↔ ∀ i j, ‖ρ x i j‖ ≤ r := by
  obtain ⟨c, e⟩ := exists_dual
  have int (a : Fin 9 → E) : ∀ᶠ v : Place E in cofinite, ∀ i, ‖algebraMap E (v.adicCompletion E) (a i)‖ ≤ 1 :=
    eventually_all.2 fun i => (eventually_norm_le (algebraMap E _ (a i))).mono fun v h => ev_algebraMap v _ ▸ h
  filter_upwards [int fun i => divisionReducedNorm (basisD i), int fun i => divisionReducedNorm (c i), eventually_all.2 fun i => int (basisD.repr (c i))] with v nb nc ic
  let K := v.adicCompletion E
  have cb (i) : Alg.coords (Alg.of K (basisD i)) = Pi.single i 1 := funext fun j => by
    rw [Alg.coords_apply, ← Alg.basis_apply, Module.Basis.repr_self, Finsupp.single_eq_pi_single]
  obtain ⟨ρ⟩ : Nonempty (Alg K ≃ₐ[K] M3 K) := by
    by_contra n
    have a (x : Alg K) (z : reducedNorm₂ x = 0) : x = 0 := not_not.1 fun h => n (Alg.nonempty_algEquiv h z)
    obtain ⟨t, ⟨j, one⟩, l⟩ := isCubic_reducedNorm.exists_lt a (fun i => Alg.of K (basisD (i.castAdd 5))) one_ne_zero fun i => by rw [reducedNorm_of, norm_one]; exact nb _
    have := norm_reducedTrace_pow_three_le a (Alg.of K (c (j.castAdd 5)) * ∑ i, t i • Alg.of K (basisD (i.castAdd 5)))
    rw [← e, map_mul, norm_mul, reducedNorm_of] at this
    replace := (this.trans (mul_le_of_le_one_left (norm_nonneg _) (nc _))).trans_lt l
    simp [cb, Pi.single_apply, one, Fin.ext_iff (n := 9), Fin.val_inj (n := 4)] at this
  obtain ⟨ρ, h⟩ : ∃ ρ : Alg K ≃ₐ[K] M3 K, ∀ x, ‖Alg.coords x‖ ≤ 1 → ∀ i j, ‖ρ x i j‖ ≤ 1 := by
    have k : IsCompact {x : Alg K | ‖Alg.coords x‖ ≤ 1} := by
      convert (Alg.coords (R := K)).toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)
      exact Set.ext fun x => (mem_closedBall_zero_iff (a := Alg.coords x)).symm
    obtain ⟨g, h⟩ := exists_conj_integral (k.image (f := ρ) (IsModuleTopology.continuous_of_linearMap ρ.toLinearMap)) <| by
      rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
      exact ⟨x * y, (Alg.norm_coords_mul x y).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans b), map_mul ..⟩
    exact ⟨ρ.trans (MulSemiringAction.toAlgEquiv K _ (ConjAct.toConjAct g)), fun x m => h _ ⟨x, m, rfl⟩⟩
  refine ⟨ρ, fun x r => ⟨fun l i j => ?_, fun l => Alg.norm_coords_le.2 fun k => ?_⟩⟩
  · rw [← Alg.sum_coord x, map_sum, Matrix.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun k _ => ?_
    rw [map_smul, Matrix.smul_apply, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h (Alg.of K (basisD k)) (by rw [cb, Pi.norm_single, norm_one]) i j)).trans (Alg.norm_coords_le.1 l k)
  · rw [e, ← trace_algEquiv ρ, map_mul]
    simp only [trace, Matrix.diag_apply, mul_apply]
    iterate 2 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun _ _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h _ (Alg.norm_coords_le.2 fun i => by rw [Alg.coord_of]; exact ic k i) _ _)).trans (l _ _)

theorem reducedNorm_surjective_completion (v : Place E) : Surjective (reducedNorm₂ (R := v.adicCompletion E)) :=
  have : ‖(algebraMap E (v.adicCompletion E) (uniformiser v))⁻¹‖ = pnorm v := by rw [norm_inv, norm_uniformiser, inv_inv]
  exists_reducedNorm_eq (norm_pos_iff.1 ((pnorm_pos v).trans_eq this.symm)) fun _ n => by rw [this]; exact exists_norm_eq_zpow n

theorem eventually_split : ∀ᶠ v : Place E in cofinite, ∃ s : Split (v.adicCompletion E), (∀ r, s.val r = ev v (Away.adele r)) ∧ s.Integral := by
  filter_upwards [eventually_algEquiv, eventually_cofinite_ne lam] with v ⟨ρ, k⟩ h
  exact ⟨.ofAlgEquiv h ρ, fun _ => rfl, fun N m => by simp [Addr.single_mem_lattice, k]⟩

theorem eventually_split_padic : ∀ᶠ v : Place E in cofinite, ∀ (p : ℕ) [Fact p.Prime], pnorm v = p → ∃ s : Split ℚ_[p], s.IsAt v ∧ s.Integral := by
  filter_upwards [eventually_split, eventually_unramified E] with v ⟨s, a, b⟩ u p P e
  obtain ⟨φ, k⟩ := exists_padicEquiv e (e ▸ u (e ▸ P.1))
  have k' (x) : ‖φ.symm x‖ = ‖x‖ := by simp [← k]
  exact ⟨{
    val := φ.symm.toRingHom.comp s.val
    mat := (φ.mapMatrix (m := Fin 3)).symm.toRingHom.comp s.mat
    single := s.single.comp (φ.mapMatrix (m := Fin 3)).toNonUnitalRingHom
    idem := s.idem
    mat_algebraMap r := by ext i j; simp [algebraMap_matrix_apply, apply_ite φ.symm]
    mat_single m := by ext; simp
    single_mat x := (congrArg s.single (φ.mapMatrix.apply_symm_apply _)).trans (s.single_mat x)
    continuous_mat := s.continuous_mat.matrix_map (AddMonoidHomClass.isometry_of_norm _ k').continuous
    continuous_single := s.continuous_single.comp (continuous_id.matrix_map (AddMonoidHomClass.isometry_of_norm _ k).continuous) },
    fun r => by simp [k', a], fun N m => (b N _).trans (by simp [← k])⟩

end SteinbergRankThree.Places
