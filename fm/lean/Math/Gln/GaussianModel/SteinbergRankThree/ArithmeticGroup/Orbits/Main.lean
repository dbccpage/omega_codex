import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Orbits.ClosedDoubleCosets
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Orbits.SparseDoubleCosets
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Orbits.LocalGlobalCubes
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces

namespace SteinbergRankThree

open Filter Topology Set Γ
open scoped MatrixGroups Pointwise

variable [Datum] {g : G}

theorem Orbits.exists_openSubgroup {U : Set SL(3, ℚ_[ℓ])} (h : U ∈ 𝓝 1) : ∃ K : OpenSubgroup SL(3, ℚ_[ℓ]), ↑K ⊆ U := by
  have : TotallyDisconnectedSpace SL(3, ℚ_[ℓ]) := inferInstanceAs (TotallyDisconnectedSpace {m : Fin 3 → Fin 3 → ℚ_[ℓ] // Matrix.det m = 1})
  obtain ⟨B, nhd, sub, c⟩ := local_compact_nhds h
  obtain ⟨W, o : IsClopen W, one, le⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 nhd
  obtain ⟨V, m, k⟩ := compact_open_separated_mul_left (c.of_isClosed_subset o.1 le) o.2 subset_rfl
  refine ⟨⟨MulAction.stabilizer _ W, Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (inter_mem m (inv_mem_nhds_one _ m)) fun v h => ?_)⟩,
    fun v (e : v • W = W) => sub (le (e.subset ⟨1, one, mul_one v⟩))⟩
  exact ((smul_set_subset_mul h.1).trans k).antisymm (subset_smul_set_iff.2 ((smul_set_subset_mul (a := v⁻¹) h.2).trans k))

theorem Orbits.dense (far : ¬IsNearlyCentralTranslate g) (K) : Dense (image2 (· * g * ·⁻¹) (Λ K : Set G) (Λ K : Set G)) := fun _ => by_contra fun n =>
  far <| isNearlyCentralTranslate_of_finite K (realSplit (Classical.arbitrary _)) (fun γ p δ q => subset_closure (mem_image2.2 ⟨γ, p, δ⁻¹, inv_mem q, by simp [mul_assoc]⟩))
    fun _ => finite_image (K := K) _ isClosed_closure (fun γ p δ q _ m => map_mem_closure (f := (γ * · * δ⁻¹)) (by fun_prop) m <|
      forall_mem_image2.2 fun a u b v => ⟨γ * a, mul_mem p u, δ * b, mul_mem q v, by simp [mul_assoc]⟩) n

theorem denseRange_pair (far : ¬IsNearlyCentralTranslate g) : DenseRange fun p : Γ × Γ => (toG p.2 * g * (toG p.1)⁻¹, toSL p.1, toSL p.2) := by
  rintro ⟨x, a, b⟩
  refine (mem_closure_iff_nhds_basis ((nhds_basis_opens x).prod_nhds ((nhds_basis_opens a).prod_nhds (nhds_basis_opens b)))).2 fun ⟨W, U, V⟩ ⟨w, u, v⟩ => ?_
  obtain ⟨γ, p⟩ := denseRange_toSL.exists_mem_open u.2 ⟨a, u.1⟩
  obtain ⟨δ, q⟩ := denseRange_toSL.exists_mem_open v.2 ⟨b, v.1⟩
  obtain ⟨K, sub⟩ := Orbits.exists_openSubgroup (inter_mem ((continuous_mul_const _).tendsto' 1 _ (one_mul _) (u.2.mem_nhds p))
    ((continuous_mul_const _).tendsto' 1 _ (one_mul _) (v.2.mem_nhds q)))
  obtain ⟨_, ⟨_, ⟨δ', q, rfl⟩, _, ⟨γ', p, rfl⟩, rfl⟩, m⟩ := (Orbits.dense (g := toG δ * g * (toG γ)⁻¹)
    (fun ⟨ε, C, c, h⟩ => far ⟨γ.1⁻¹ * ε * δ, C, c, fun x => by simpa [mul_assoc] using h (toG γ * x)⟩) K).exists_mem_open w.2 ⟨x, w.1⟩
  exact ⟨_, ⟨(γ' * γ, δ' * δ), rfl⟩, by simpa [mul_assoc] using m, by simpa using (sub p).1, by simpa using (sub q).2⟩

theorem IsNearlyCentralTranslate.exists_Γ : IsNearlyCentralTranslate g → ∃ γ, NearlyCentral (toG γ * g).1 := by
  rintro ⟨δ, h⟩
  obtain ⟨b, e⟩ := exists_pow_of_local Nat.prime_three (a := divisionReducedNorm δ) <| by
    filter_upwards [eventually_split, eventually_cofinite_ne lam] with v ⟨s, e, _⟩ n
    let _ := Valued.toNontriviallyNormedField (v.adicCompletion E) _
    obtain ⟨z, k⟩ := h.mat s
    exact ⟨z, by simpa [e, ← Away.fin_apply n, Matrix.algebraMap_eq_diagonal] using (congrArg Matrix.det k).symm.trans (s.det_mat _)⟩
  have z : b ≠ 0 := fun z => by simpa [z] using e.symm
  let u : Dˣ := .mk0 (algebraMap E D b⁻¹) (by simpa)
  have comm (x) : Commute (unitAddr u) x := .units_of_val (by rw [val_unitAddr, Units.val_mk0, Alg.of_algebraMap]; exact Algebra.commutes ..)
  obtain ⟨C, c, h⟩ := h
  refine ⟨⟨u * δ, mem_Γ.2 ?_⟩, _, c.image (continuous_const_mul (unitAddr u)), fun x => ⟨_, h x, by simp [mul_assoc, (comm _).left_comm]⟩⟩
  rw [Units.val_mul, map_mul, Units.val_mk0, divisionReducedNorm_algebraMap, ← e, ← mul_pow, inv_mul_cancel₀ z, one_pow]

theorem NearlyCentral.mem_closure (h : NearlyCentral g) (m) : (g, m) ∈ closure (range fun δ : Γ => (toG δ * g * (toG δ)⁻¹, toSL δ)) := by
  let s := realSplit (Classical.arbitrary _)
  obtain ⟨z, e⟩ := h.mat s
  have comm (m) : Commute g (s.sl m) := Orbits.commute_sl s (Subtype.ext (by simpa [e] using Algebra.commutes z m.1))
  simpa using map_mem_closure (f := fun p : AllPlacesGroup₂ => (p.1 * g * p.1⁻¹, p.2)) (t := range fun δ : Γ => (toG δ * g * (toG δ)⁻¹, toSL δ)) (by fun_prop)
    (s.denseRange (1, m)) (forall_mem_range.2 fun p => ⟨p.1, by simp [mul_assoc, ← (comm _).left_comm]⟩)

end SteinbergRankThree
