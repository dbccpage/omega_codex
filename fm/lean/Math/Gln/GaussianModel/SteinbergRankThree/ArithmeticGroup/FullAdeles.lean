import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.Basic
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra

noncomputable section

namespace SteinbergRankThree

open NumberField IsDedekindDomain GaussianFoundations.Ideles Topology Function Module

section
variable {K : Type} [Field K] [NumberField K] {v : Place K} {p : ℕ} [Fact p.Prime] (e : K →+* ℚ_[p])
  (n : ∀ a, ‖e a‖ = ‖algebraMap K (v.adicCompletion K) a‖)

open Classical in
@[fun_prop] theorem continuous_adeleAt : Continuous (adeleAt v) := by
  let f : v.adicCompletion K →+ Adele K := .mk' (adeleAt v) fun a b => Adele.ext (by simp) fun w => by
    obtain rfl | h := eq_or_ne w v
    · simp
    · simp [ev_adeleAt_ne h]
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero]
  refine hasBasis_small.tendsto_right_iff.2 fun N z => ?_
  filter_upwards [Metric.closedBall_mem_nhds 0 (norm_pos_iff.2 (Nat.cast_ne_zero.2 z : (N : v.adicCompletion K) ≠ 0))] with a m
  refine ⟨by simp [f], fun w => ?_⟩
  obtain rfl | h := eq_or_ne w v
  · simpa [f] using m
  · simp [f, ev_adeleAt_ne h]

include n in
theorem exists_completionEquiv : ∃ φ : v.adicCompletion K ≃+* ℚ_[p], (∀ a, φ (algebraMap K _ a) = e a) ∧ ∀ x, ‖φ x‖ = ‖x‖ := by
  let _ : UniformSpace K := .comap (algebraMap K (v.adicCompletion K)) inferInstance
  have i : IsUniformInducing (algebraMap K (v.adicCompletion K)) := ⟨rfl⟩
  have d : DenseRange (algebraMap K (v.adicCompletion K)) := v.denseRange_algebraMap K
  have u : UniformContinuous e := ((i.basis_uniformity Metric.uniformity_basis_dist).uniformContinuous_iff Metric.uniformity_basis_dist).2
    fun ε h => ⟨ε, h, fun x y h => show dist _ _ < ε by rw [dist_eq_norm, ← map_sub, n, map_sub, ← dist_eq_norm]; exact h⟩
  let φ := IsDenseInducing.extendRingHom i d u
  have a : ∀ a, φ (algebraMap K _ a) = e a := uniformly_extend_of_ind i d u
  have k x : ‖φ x‖ = ‖x‖ := d.induction_on x (isClosed_eq (uniformContinuous_uniformly_extend i d u).continuous.norm continuous_norm)
    fun x => by rw [a, n]
  refine ⟨.ofBijective φ ⟨φ.injective, fun y => ?_⟩, a, k⟩
  exact (Padic.denseRange_ratCast p).induction_on (p := (· ∈ Set.range φ)) y
    (AddMonoidHomClass.isometry_of_norm φ k).isClosedEmbedding.isClosed_range fun q => ⟨q, by simp⟩

def completionEquiv : v.adicCompletion K ≃+* ℚ_[p] := (exists_completionEquiv e n).choose

@[simp] theorem completionEquiv_algebraMap (a) : completionEquiv e n (algebraMap K _ a) = e a := (exists_completionEquiv e n).choose_spec.1 a
@[simp] theorem norm_completionEquiv (x) : ‖completionEquiv e n x‖ = ‖x‖ := (exists_completionEquiv e n).choose_spec.2 x
@[simp] theorem norm_completionEquiv_symm (x) : ‖(completionEquiv e n).symm x‖ = ‖x‖ := by rw [← norm_completionEquiv e n, RingEquiv.apply_symm_apply]
@[simp] theorem completionEquiv_symm_apply (a) : (completionEquiv e n).symm (e a) = algebraMap K _ a := by rw [RingEquiv.symm_apply_eq, completionEquiv_algebraMap]
theorem isometry_completionEquiv : Isometry (completionEquiv e n) := AddMonoidHomClass.isometry_of_norm _ (norm_completionEquiv e n)
@[fun_prop] theorem continuous_completionEquiv : Continuous (completionEquiv e n) := (isometry_completionEquiv e n).continuous

@[fun_prop] theorem continuous_completionEquiv_symm : Continuous (completionEquiv e n).symm :=
  (AddMonoidHomClass.isometry_of_norm _ (norm_completionEquiv_symm e n)).continuous

end

variable [Datum]

abbrev equivL : lam.adicCompletion E ≃+* ℚ_[ℓ] := completionEquiv embL norm_embL

def scalEquiv : Adele E ≃+* Scal × ℚ_[ℓ] where
  __ := (Away.proj lam).prod ((equivL : _ →+* ℚ_[ℓ]).comp (ev lam))
  invFun x := Away.adele x.1 + adeleAt lam (equivL.symm x.2)
  left_inv z := Adele.ext (by simp) fun w => by
    obtain rfl | h := eq_or_ne w lam
    · simp
    · simp [ev_adeleAt_ne h, Away.ev_proj h]
  right_inv x := by simp

theorem scalEquiv_apply (z) : scalEquiv z = (Away.proj lam z, equivL (ev lam z)) := rfl
theorem scalEquiv_symm_apply (x) : scalEquiv.symm x = Away.adele x.1 + adeleAt lam (equivL.symm x.2) := rfl

@[simp] theorem scalEquiv_algebraMap (a : E) : scalEquiv (algebraMap E _ a) = (algebraMap E _ a, embL a) := by
  rw [scalEquiv_apply, ev_algebraMap, completionEquiv_algebraMap]; rfl

@[fun_prop] theorem continuous_scalEquiv : Continuous scalEquiv :=
  Away.continuous_proj.prodMk ((continuous_completionEquiv ..).comp (continuous_ev lam))

@[fun_prop] theorem continuous_scalEquiv_symm : Continuous scalEquiv.symm :=
  (Away.continuous_adele.comp continuous_fst).add (continuous_adeleAt.comp ((continuous_completionEquiv_symm ..).comp continuous_snd))

theorem exists_basisL : ∃ b : Basis (Fin 9) ℚ_[ℓ] (M3 ℚ_[ℓ]), ∀ i, b i = matL (basisD i) := by
  let _ := embL.toAlgebra
  let ρ : Alg ℚ_[ℓ] →ₐ[ℚ_[ℓ]] M3 ℚ_[ℓ] := ⟨Alg.lift (.id _) matL matL_algebraMap, Alg.lift_algebraMap _ _ _⟩
  exact ⟨(Alg.basis _).map (.ofBijective ρ.toLinearMap (Alg.bijective ρ)), fun i =>
    (congrArg ρ (Alg.basis_apply i)).trans (Alg.lift_of ..)⟩

def coordsL : M3 ℚ_[ℓ] ≃L[ℚ_[ℓ]] (Fin 9 → ℚ_[ℓ]) := exists_basisL.choose.equivFun.toContinuousLinearEquiv

theorem coordsL_symm (c) : coordsL.symm c = ∑ i, c i • matL (basisD i) := by
  exact (exists_basisL.choose.equivFun_symm_apply c).trans (Finset.sum_congr rfl fun i _ => by rw [exists_basisL.choose_spec i])

@[simp] theorem coordsL_matL (d i) : coordsL (matL d) i = embL (basisD.repr d i) := by
  conv_lhs => rw [← basisD.sum_repr d, map_sum]
  simp only [matL_smul, ← coordsL_symm, coordsL.apply_symm_apply]

abbrev Full := Alg (Adele E)

namespace Full

def addr : Full →+* Addr := Alg.map ⟨Away.proj lam, Away.proj_algebraMap⟩

def mat : Full →+* M3 ℚ_[ℓ] := Alg.lift ((equivL : _ →+* ℚ_[ℓ]).comp (ev lam)) matL fun a => by
  rw [matL_algebraMap, RingHom.comp_apply, ev_algebraMap, RingHom.coe_coe, completionEquiv_algebraMap]

@[simp] theorem addr_of (d) : addr (Alg.of _ d) = SteinbergRankThree.addr d := Alg.map_of ..
@[simp] theorem mat_of (d) : mat (Alg.of _ d) = matL d := Alg.lift_of ..
@[simp] theorem addr_algebraMap (z) : addr (algebraMap (Adele E) _ z) = algebraMap Scal _ (Away.proj lam z) := Alg.map_algebraMap ..
@[simp] theorem mat_algebraMap (z) : mat (algebraMap (Adele E) _ z) = algebraMap ℚ_[ℓ] _ (equivL (ev lam z)) := Alg.lift_algebraMap ..
@[simp] theorem addr_smul (z : Adele E) (x) : addr (z • x) = Away.proj lam z • addr x := Alg.map_smul ..
@[simp] theorem mat_smul (z : Adele E) (x) : mat (z • x) = equivL (ev lam z) • mat x := Alg.lift_smul ..
@[simp] theorem reducedTrace_addr (x) : trd (addr x) = Away.proj lam (trd x) := reducedTrace_map ..
@[simp] theorem reducedMiddleCoeff_addr (x) : reducedMiddleCoeff (addr x) = Away.proj lam (reducedMiddleCoeff x) := reducedMiddleCoeff_map ..
@[simp] theorem reducedNorm_addr (x) : reducedNorm₂ (addr x) = Away.proj lam (reducedNorm₂ x) := reducedNorm_map₂ ..
@[simp] theorem trace_mat (x) : (mat x).trace = equivL (ev lam (trd x)) := trace_eq_reducedTrace mat ((equivL : _ →+* ℚ_[ℓ]).comp (ev lam)) mat_algebraMap x
@[simp] theorem det_mat (x) : (mat x).det = equivL (ev lam (reducedNorm₂ x)) := det_eq_reducedNorm mat ((equivL : _ →+* ℚ_[ℓ]).comp (ev lam)) mat_algebraMap x
@[simp] theorem coords_addr (x i) : Alg.coords (addr x) i = Away.proj lam (Alg.coords x i) := Alg.coord_map ..

@[simp] theorem coordsL_mat (x i) : coordsL (mat x) i = equivL (ev lam (Alg.coords x i)) := by
  conv_lhs => rw [← Alg.sum_coord x, map_sum]
  simp only [mat_smul, mat_of, ← coordsL_symm, coordsL.apply_symm_apply]

@[fun_prop] theorem continuous_addr : Continuous addr := Alg.continuous_map Away.continuous_proj

@[fun_prop] theorem continuous_mat : Continuous mat := coordsL.toHomeomorph.comp_continuous_iff.1 <| continuous_pi fun i =>
  ((continuous_completionEquiv ..).comp ((continuous_ev lam).comp ((continuous_apply i).comp Alg.coords.continuous))).congr fun x => (coordsL_mat x i).symm

def equiv : Full ≃+* Addr × M3 ℚ_[ℓ] where
  __ := addr.prod mat
  invFun x := Alg.coords.symm fun i => scalEquiv.symm (Alg.coords x.1 i, coordsL x.2 i)
  left_inv x := Alg.ext_coord fun i => by simp [← scalEquiv_apply]
  right_inv x := Prod.ext (Alg.ext_coord fun i => by simp [scalEquiv_symm_apply])
    (coordsL.injective <| funext fun i => by simp [scalEquiv_symm_apply])

@[simp] theorem equiv_apply (x) : equiv x = (addr x, mat x) := rfl
@[simp] theorem addr_symm (x) : addr (equiv.symm x) = x.1 := congrArg Prod.fst (equiv.apply_symm_apply x)
@[simp] theorem mat_symm (x) : mat (equiv.symm x) = x.2 := congrArg Prod.snd (equiv.apply_symm_apply x)
theorem ext {x y : Full} (a : addr x = addr y) (m : mat x = mat y) : x = y := equiv.injective (Prod.ext a m)
@[simp] theorem symm_addr_matL (d) : equiv.symm (SteinbergRankThree.addr d, matL d) = Alg.of _ d := ext (by simp) (by simp)

theorem coords_symm (x i) : Alg.coords (equiv.symm x) i = scalEquiv.symm (Alg.coords x.1 i, coordsL x.2 i) :=
  congrFun (Alg.coords.apply_symm_apply _) i

theorem reducedNorm_equiv_symm (x) : reducedNorm₂ (equiv.symm x) = scalEquiv.symm (reducedNorm₂ x.1, x.2.det) := by
  rw [RingEquiv.eq_symm_apply, scalEquiv_apply, ← reducedNorm_addr, ← det_mat, addr_symm, mat_symm]

@[fun_prop] theorem continuous_equiv : Continuous equiv := continuous_addr.prodMk continuous_mat

@[fun_prop] theorem continuous_symm : Continuous equiv.symm := Alg.coords.symm.continuous.comp <| continuous_pi fun i =>
  continuous_scalEquiv_symm.comp (((continuous_apply i).comp Alg.coords.continuous).prodMap ((continuous_apply i).comp coordsL.continuous))

def homeomorph : Full ≃ₜ Addr × M3 ℚ_[ℓ] := ⟨equiv, continuous_equiv, continuous_symm⟩

def unitsOf {A B C : Type} [Ring A] [Ring B] [Ring C] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (e : A ≃+* B × C) (c : Continuous e) (s : Continuous e.symm) : Aˣ ≃ₜ* Bˣ × Cˣ where
  __ := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  continuous_toFun := Homeomorph.prodUnits.continuous.comp (c.units_map e.toMonoidHom)
  continuous_invFun := (s.units_map e.symm.toMonoidHom).comp Homeomorph.prodUnits.symm.continuous

def units : Fullˣ ≃ₜ* Addrˣ × GL (Fin 3) ℚ_[ℓ] := unitsOf equiv continuous_equiv continuous_symm
def ideles : Idele E ≃ₜ* Scalˣ × ℚ_[ℓ]ˣ := unitsOf scalEquiv continuous_scalEquiv continuous_scalEquiv_symm

def unitOf : Dˣ →* Fullˣ := Units.map (Alg.of _).toMonoidHom

@[simp] theorem val_unitOf (δ) : (unitOf δ).1 = Alg.of _ δ := rfl
@[simp] theorem val_units_fst (x) : (units x).1.1 = addr x := rfl
@[simp] theorem val_units_snd (x) : (units x).2.1 = mat x := rfl
@[simp] theorem val_units_symm (x) : (units.symm x).1 = equiv.symm (x.1, x.2) := rfl
@[simp] theorem val_ideles_fst (x) : (ideles x).1.1 = Away.proj lam x.1 := rfl
@[simp] theorem val_ideles_snd (x) : (ideles x).2.1 = equivL (ev lam x.1) := rfl
@[simp] theorem val_ideles_symm (x) : (ideles.symm x).1 = scalEquiv.symm (x.1, x.2) := rfl
@[simp] theorem units_unitOf (δ) : units (unitOf δ) = (unitAddr δ, unitMat δ) := Prod.ext (Units.ext (addr_of _)) (Units.ext (mat_of _))

theorem ideles_map_reducedNorm (x : Fullˣ) : ideles (Units.map reducedNorm₂ x) = (unitReducedNorm₂ (units x).1, Matrix.GeneralLinearGroup.det (units x).2) :=
  Prod.ext (Units.ext (reducedNorm_addr _).symm) (Units.ext (det_mat _).symm)

theorem ideles_symm_one (z) : ideles.symm (z, 1) = Away.idele z :=
  Units.ext <| show Away.adele z.1 + adeleAt lam (equivL.symm 1) = Away.adele z.1 + adeleAt lam 1 by rw [map_one]

theorem inorm_ideles_symm (z t) : inorm (ideles.symm (z, t)) = inorm (Away.idele z) * ‖t.1‖ := by
  rw [← Prod.fst_mul_snd (z, t), map_mul, map_mul, ideles_symm_one, inorm_eq (ideles.symm _), finprod_eq_single _ lam]
  · simp [scalEquiv_symm_apply, Away.adele_one]
  · intro w h; simp [scalEquiv_symm_apply, Away.adele_one, ev_adeleAt_ne h]

theorem inorm_map_reducedNorm (x : Fullˣ) : inorm (Units.map reducedNorm₂ x) = modulus (units x).1 * ‖(mat x).det‖ := by
  rw [← ideles.symm_apply_apply (Units.map reducedNorm₂ x), ideles_map_reducedNorm, inorm_ideles_symm]; rfl

end Full

end SteinbergRankThree
