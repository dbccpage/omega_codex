import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.CyclotomicTwist
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility.MonodromyExponentialCocycle
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}

theorem matrix_map_smul_ringHom₃ {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : R)
    (N : Matrix (Fin n) (Fin n) R) : (c • N).map f = f c • N.map f :=
  Matrix.ext fun _ _ => by simp
theorem nilM {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {N : Matrix (Fin n) (Fin n) R}
    (h : IsNilpotent N) : IsNilpotent (N.map f) := h.map f.mapMatrix
theorem nexp_smul_map (hE : T.NilpotentExpLaws p) {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {N : Matrix (Fin n) (Fin n) R} (h : IsNilpotent N) (c : R) :
    (nilpotentExp (c • N)).map f = nilpotentExp (f c • N.map f) := by
  rw [hE.map R R' f n _ hf (h.smul c), matrix_map_smul_ringHom₃]
theorem nexp_mul_nexp_neg (hE : T.NilpotentExpLaws p) {R : Type} [CommRing R] (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R))
    {M : Matrix (Fin n) (Fin n) R} (h : IsNilpotent M) : nilpotentExp M * nilpotentExp (-M) = 1 := by
  rw [← hE.add R n M (-M) hf h h.neg (Commute.neg_right (Commute.refl M)), add_neg_cancel, hE.zero]
theorem nexp_neg_mul_nexp (hE : T.NilpotentExpLaws p) {R : Type} [CommRing R] (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R))
    {M : Matrix (Fin n) (Fin n) R} (h : IsNilpotent M) : nilpotentExp (-M) * nilpotentExp M = 1 := by
  simpa using nexp_mul_nexp_neg hE hf h.neg

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}
theorem rexp_A0 (hE : T.NilpotentExpLaws p) (hL : T.LogCocycleLaws p) {δ : Dat lam o} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (hN : IsMon δ N) (g : Γ p) : rexp N g * δ.A0.val = δ.A0.val * (rexp N g).map (fB A) := by
  have hf := fun i => (hE.facB A i).1
  rw [rexp, nexp_smul_map hE (fB A) hf hN.nil, hL.phi A g]
  apply hE.expIntertwine _ n n _ _ _ (hN.nil.smul _) ((nilM (fB A) hN.nil).smul _)
  rw [Matrix.smul_mul, hN.rel, Matrix.mul_smul, smul_smul, mul_comm]
end

theorem rexp_mul (hE : T.NilpotentExpLaws p) (hL : T.LogCocycleLaws p) {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsNilpotent N)
    (a b : Γ p) (ha : N.map (gB A a) = N) : rexp N (a * b) = rexp N a * (rexp N b).map (gB A a) := by
  have hf := fun i => (hE.facB A i).1
  rw [rexp, rexp, rexp, nexp_smul_map hE (gB A a) hf hN, ha, hL.mul A a b, add_smul]
  exact hE.add _ n _ _ hf (hN.smul _) (hN.smul _) (((Commute.refl N).smul_left _).smul_right _)

theorem zB_mem_FB_zero (z : ℤ_[p]) : W.zB p A z ∈ FB p A 0 :=
  ⟨algebraMap _ _ (iR p A (algebraMap _ _ z)), by simp [rB, W.zB]⟩
theorem p_pow_mul_mem_FB {a : ℤ} {x : BmaxPlusWithCoefficients p A} (h : x ∈ FB p A a) (k : ℕ) : (p : BmaxPlusWithCoefficients p A) ^ k * x ∈ FB p A (k + a) := by
  have := (pU_zpow_mul_mem_FB_add_iff a k x).2 h
  rwa [zpow_natCast, Units.val_pow_eq_pow_val, unit_p_val_bmaxPlus] at this

theorem rexp_near (hE : T.NilpotentExpLaws p) (hL : T.LogCocycleLaws p) {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsNilpotent N)
    (a : ℤ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, ∀ i j, (rexp N g - 1) i j ∈ FB p A a := by
  obtain ⟨k, hk⟩ := hN
  obtain ⟨z, hz, hzU, -⟩ := hL.zt
  choose b hb using fun x : Fin k × Fin n × Fin n =>
    exists_mem_FB (Ring.inverse (((x.1.val + 1) ! : ℕ) : BmaxPlusWithCoefficients p A) *
      (tB p A ^ (x.1.val + 1) * (N ^ (x.1.val + 1)) x.2.1 x.2.2))
  obtain ⟨b0, hb0⟩ := (Set.finite_range b).bddBelow
  obtain ⟨U, hU, hUz⟩ := hzU (a - b0).toNat
  refine ⟨U, hU, fun g hg i j => ?_⟩
  obtain ⟨w, hw⟩ := hUz g hg
  have e : rexp N g = ∑ m ∈ Finset.range (k + 1), Ring.inverse ((m ! : ℕ) : BmaxPlusWithCoefficients p A) • (logKummerCocycle A g • N) ^ m :=
    hE.sum _ n (k + 1) _ (by rw [smul_pow, pow_succ N, hk, Matrix.zero_mul, smul_zero])
  rw [e, Finset.sum_range_succ', Finset.sum_range]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, Ring.inverse_one, one_smul, add_sub_cancel_right,
    Matrix.sum_apply, Matrix.smul_apply, smul_pow, smul_eq_mul]
  refine sum_mem fun m _ => ?_
  have e1 : z g ^ (m.val + 1) = (p : ℤ_[p]) ^ (a - b0).toNat * (w * z g ^ m.val) := by
    rw [pow_succ', hw]; ring
  have e2 : Ring.inverse (((m.val + 1) ! : ℕ) : BmaxPlusWithCoefficients p A) * (logKummerCocycle A g ^ (m.val + 1) * (N ^ (m.val + 1)) i j) =
      (p : BmaxPlusWithCoefficients p A) ^ (a - b0).toNat * W.zB p A (w * z g ^ m.val) * (Ring.inverse (((m.val + 1) ! : ℕ) : BmaxPlusWithCoefficients p A) *
        (tB p A ^ (m.val + 1) * (N ^ (m.val + 1)) i j)) := by
    rw [hz A g, mul_pow, ← map_pow, e1, map_mul, map_pow, map_natCast]; ring
  rw [e2]
  refine FB_le_FB_of_le ?_ (mul_mem_scaledAmaxLattice (p_pow_mul_mem_FB (zB_mem_FB_zero _) _) (hb (m, i, j)))
  have := hb0 ⟨(m, i, j), rfl⟩
  omega
end
end SemistableCompatibility.MonodromyExponentialCocycle
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.MonodromyExponentialCocycle

namespace SemistableCompatibility.GaloisFrobeniusMatrixMaps
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem mul_apply_mem_FB {a b : ℤ} {X Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hX : ∀ i j, X i j ∈ FB p A a)
    (hY : ∀ i j, Y i j ∈ FB p A b) (i j : Fin n) : (X * Y) i j ∈ FB p A (a + b) := by
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => mul_mem_scaledAmaxLattice (hX i l) (hY l j)

theorem map_galois_frobenius_comm (g : Γ p) (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :
    (X.map (gB A g)).map (fB A) = (X.map (fB A)).map (gB A g) :=
  Matrix.ext fun _ _ => (σB_φB g _).symm

theorem inv_tw (δ : Dat lam o) (hD : T.DeRhamRingEmbedding p A) {g : Γ p} {R : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (h : R.map (iota p A) * δ.γ.val.map (gD A g) = δ.γ.val) :
    δ.γ⁻¹.val * R.map (ιH hD) = δ.γ⁻¹.val.map (gD A g) := by
  have gg : δ.γ.val.map (gD A g) * δ.γ⁻¹.val.map (gD A g) = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv]; exact Matrix.map_one _ (map_zero _) (map_one _)
  calc δ.γ⁻¹.val * R.map (ιH hD)
      = δ.γ⁻¹.val * R.map (ιH hD) * (δ.γ.val.map (gD A g) * δ.γ⁻¹.val.map (gD A g)) := by
        rw [gg, Matrix.mul_one]
    _ = δ.γ⁻¹.val * (R.map (ιH hD) * δ.γ.val.map (gD A g)) * δ.γ⁻¹.val.map (gD A g) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ιH_eq, h, Units.inv_mul, Matrix.one_mul]

theorem W_phi (hA : Coef p A) (hE : T.NilpotentExpLaws p) (hL : T.LogCocycleLaws p) (δ : Dat lam o) {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (hN : IsMon δ N) {g : Γ p} (g3 : δ.A0.val.map (gB A g) = δ.A0.val) :
    (δ.P * (rexp N g * δ.Q.map (gB A g))).map (fB A) =
      (p : BmaxPlusWithCoefficients p A) ^ δ.c • (δ.P * (rexp N g * δ.Q.map (gB A g))) := by
  have e1 := congrArg (·.map (gB A g)) (δ.mul_map_frobenius_eq_p_pow_smul (max A hA))
  simp only [Matrix.map_mul, matrix_map_smul_ringHom₃, map_pow, map_natCast] at e1
  erw [g3] at e1
  rw [Matrix.map_mul, Matrix.map_mul, δ.phi, map_galois_frobenius_comm, Matrix.mul_assoc, ← Matrix.mul_assoc δ.A0.val,
    ← rexp_A0 hE hL hN, Matrix.mul_assoc, e1, Matrix.mul_smul, Matrix.mul_smul]

theorem map_galois_map_deRhamEmbedding (hD : T.DeRhamRingEmbedding p A) (g : Γ p) (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :
    (X.map (gB A g)).map (ιH hD) = (X.map (ιH hD)).map (gD A g) :=
  Matrix.ext fun _ _ => by simpa only [Matrix.map_apply, ιH_eq] using hD.iota_σ g _

theorem W_iota (hA : Coef p A) (δ : Dat lam o) {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {g : Γ p}
    (hg : ∀ (σ : Sg E) a, g (σ a) = σ a)
    (hT : (rexp N g).map (iota p A) * δ.γ.val.map (gD A g) = δ.γ.val) :
    ∃ V, (δ.P * (rexp N g * δ.Q.map (gB A g))).map (iota p A) = xiD p A ^ δ.c • V := by
  have hc := coord A hA; have hM := max A hA; have hD := drs A hA
  obtain ⟨V, hV⟩ := exists_GL_mul_map_gD_Del_eq (lam := lam) (o := o) hc hM hD deRham_component_decomposition g hg
  obtain ⟨u, hu⟩ := (hD.iota_t.symm.map (gD A g)).symm.trans (associated_gD_xiD hc hM hD g) |>.symm
  refine ⟨u.val ^ δ.c • (δ.M.val * V.val * δ.M⁻¹.val.map (gD A g)), ?_⟩
  have e := congrArg (·.map (gD A g)) (δ.mul_map_deRham_eq_t_pow_smul_for_lattice hD)
  simp only [Matrix.map_mul, matrix_map_smul_ringHom₃, map_pow] at e
  rw [← map_galois_map_deRhamEmbedding] at e
  rw [smul_smul, ← mul_pow, hu, ← Matrix.mul_smul, ← ιH_eq hD, ← e, Matrix.map_mul, Matrix.map_mul,
    δ.lat' hD]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (δ.M.val * Del lam o) δ.γ⁻¹.val, inv_tw δ hD hT, Matrix.mul_assoc δ.M.val V.val, hV]
end
end SemistableCompatibility.GaloisFrobeniusMatrixMaps
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.MonodromyExponentialCocycle SemistableCompatibility.GaloisFrobeniusMatrixMaps

namespace SemistableCompatibility.GaloisMatrixExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem exists_galois_matrix_congr_one (hA : Coef p A) (hE : T.NilpotentExpLaws p) (hL : T.LogCocycleLaws p) (δ : Dat lam o)
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsMon δ N) {U0 : Subgroup (Γ p)}
    (hU0 : IsOpen (U0 : Set (Γ p))) (hT : TwFix N U0 δ.γ.val) (s : ℕ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, (g ∈ U0 ∧ N.map (gB A g) = N ∧
      ∀ (σ : Sg E) a, g (σ a) = σ a) ∧ ∃ r : Matrix (Fin n) (Fin n) A,
      (∀ i j, (p : A) ^ s ∣ (r - 1) i j) ∧
      r.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P * rexp N g := by
  have hc := coord A hA; have hM := max A hA; have hF := fs A hA
  obtain ⟨c, hcc⟩ := coef_near hM δ.c
  obtain ⟨c1, hc1⟩ := coef_near hM 1
  choose b hb using fun x : Fin n × Fin n => exists_mem_FB (δ.P x.1 x.2)
  obtain ⟨b0, hb0⟩ := (Set.finite_range b).bddBelow
  choose bq hbq using fun x : Fin n × Fin n => exists_mem_FB (δ.Q x.1 x.2)
  obtain ⟨q0, hq0⟩ := (Set.finite_range bq).bddBelow
  obtain ⟨U, h0, hU⟩ := exists_open_and (exists_open_and ⟨U0, hU0, fun g hg => hg⟩ (exists_open_subgroup_fix_embeddings E))
    (exists_open_and (smoothM _ _ δ.sm) (exists_open_and (smoothM _ _ hN.sm)
      (exists_open_and (exists_open_subgroup_sub_mem_scaledAmaxLattice hM (tB p A) (0 + s + c1 : ℕ))
      (exists_open_and (exists_open_fin (fun (x : Fin n × Fin n) g =>
          (mσ A g).B (δ.Q x.1 x.2) - δ.Q x.1 x.2 ∈ FB p A (s + c - b0))
        fun x => exists_open_subgroup_sub_mem_scaledAmaxLattice hM (δ.Q x.1 x.2) _) (rexp_near hE hL hN.nil (s + c - b0 - q0))))))
  refine ⟨U, h0, fun g hg => ?_⟩
  obtain ⟨⟨g0, g1⟩, g3, g2, g4, g5, g6⟩ := hU g hg
  refine ⟨⟨g0, g2, g1⟩, ?_⟩
  obtain ⟨V, hV⟩ := W_iota hA δ g1 (hT g g0)
  obtain ⟨k, hk⟩ := exists_p_pow_smul_eq_t_pow_smul_matrix hF δ.c (δ.P * (rexp N g * δ.Q.map (gB A g))) (W_phi hA hE hL δ hN g3) V hV
  obtain ⟨a, ha⟩ := hk k le_rfl
  have hp : ∀ i j, δ.P i j ∈ FB p A b0 := fun i j => FB_le_FB_of_le (hb0 ⟨(i, j), rfl⟩) (hb (i, j))
  have hq : ∀ i j, (δ.Q.map (gB A g)) i j ∈ FB p A q0 := fun i j =>
    FB_le_FB_of_le (hq0 ⟨(i, j), rfl⟩) (map_mem_FB_of_mem_FB _ (hbq (i, j)))
  have h3 : ∀ i j, ((rexp N g - 1) * δ.Q.map (gB A g) + (δ.Q.map (gB A g) - δ.Q)) i j ∈
      FB p A (s + c - b0) := fun i j =>
    add_mem (FB_le_FB_of_le (by omega) (mul_apply_mem_FB g6 hq i j)) (g5 (i, j))
  choose a' ha' using fun i j => hcc k s ((a - (p : A) ^ k • (1 : Matrix (Fin n) (Fin n) A)) i j) (by
    have h1 : (δ.P * (rexp N g * δ.Q.map (gB A g) - δ.Q)) i j ∈ FB p A (s + c) := by
      have e : rexp N g * δ.Q.map (gB A g) - δ.Q =
          (rexp N g - 1) * δ.Q.map (gB A g) + (δ.Q.map (gB A g) - δ.Q) := by
        rw [Matrix.sub_mul, Matrix.one_mul]; abel
      rw [e]
      exact FB_le_FB_of_le (by omega) (mul_apply_mem_FB hp h3 i j)
    have h2 := (pU_zpow_mul_mem_FB_add_iff _ k _).2 h1
    rw [zpow_natCast, Units.val_pow_eq_pow_val, unit_p_val_bmaxPlus, ← smul_eq_mul, ← Matrix.smul_apply,
      Matrix.mul_sub, smul_sub, ha, δ.PQ] at h2
    refine FB_le_FB_of_le (b := k + (s + c)) (by push_cast; omega) ?_
    convert h2 using 1
    by_cases e : i = j <;> simp [e, mul_sub, mul_comm])
  obtain ⟨x, hx⟩ := hc1 0 s (cyclotomicCharacterUnits₃ A g - 1) (by
    rw [σ_t hc hM] at g4
    convert g4 using 1
    simp only [map_sub, map_one]; ring)
  have e1 : a = (p : A) ^ k • (1 + (p : A) ^ s • Matrix.of a') := by
    rw [smul_add, smul_smul, ← pow_add, ← sub_eq_iff_eq_add']
    exact Matrix.ext ha'
  refine ⟨(cyclotomicCharacterUnits₃ A g)⁻¹.val ^ δ.c • (1 + (p : A) ^ s • Matrix.of a'), fun i j => ?_, ?_⟩
  · have h3 : (p : A) ^ s ∣ (cyclotomicCharacterUnits₃ A g)⁻¹.val ^ δ.c - 1 := by
      refine Dvd.dvd.trans ⟨-(cyclotomicCharacterUnits₃ A g)⁻¹.val * x, ?_⟩ (sub_one_dvd_pow_sub_one _ _)
      rw [zero_add] at hx
      linear_combination (cyclotomicCharacterUnits₃ A g).inv_mul - (cyclotomicCharacterUnits₃ A g)⁻¹.val * hx
    obtain ⟨y, hy⟩ := h3
    refine ⟨y * (1 : Matrix (Fin n) (Fin n) A) i j + (cyclotomicCharacterUnits₃ A g)⁻¹.val ^ δ.c * a' i j, ?_⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.of_apply]
    linear_combination (1 : Matrix (Fin n) (Fin n) A) i j * hy
  · have e2 := congrArg (·.map (mσ A g).B) (δ.datumQ_mul_datumP_eq_t_pow_smul_one hM)
    simp only [Matrix.map_mul, map_smul_one, map_pow, σ_t hc hM,
      Matrix.map_one _ (map_zero _) (map_one _)] at e2
    have e3 := congrArg (· * δ.P.map (mσ A g).B) ha
    rw [e1, map_smul_one] at e3
    simp only [Matrix.smul_mul, Matrix.mul_assoc, e2, Matrix.mul_smul, Matrix.mul_one, map_pow,
      map_natCast] at e3
    rw [smul_comm (tB p A ^ δ.c), mul_pow, mul_comm, ← smul_smul] at e3
    have e4 := smul_cancel (pow_mem hM.t_nzd _) (smul_cancel (isUnit_p_bmaxPlus.pow k).mem_nonZeroDivisors e3)
    rw [map_smul_one, Matrix.smul_mul, ← e4, smul_smul, map_pow, ← mul_pow, RingHom.comp_apply,
      ← map_mul, ← map_mul]
    simp
end
end SemistableCompatibility.GaloisMatrixExistence
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin Ideal SemistableCompatibility.MonodromyExponentialCocycle SemistableCompatibility.GaloisMatrixExistence

namespace SemistableCompatibility.GaloisActionWithMonodromy
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem exists_galN_of_twisted_fixed (hA : Coef p A) (hE : T.NilpotentExpLaws p) (hL : T.LogCocycleLaws p) (δ : Dat lam o)
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsMon δ N) {U0 : Subgroup (Γ p)}
    (hU0 : IsOpen (U0 : Set (Γ p))) (hT : TwFix N U0 δ.γ.val) : ∃ H ρ, GalN δ N H ρ := by
  classical
  have hc := coord A hA; have hM := max A hA
  obtain ⟨H, h0, hH⟩ := exists_galois_matrix_congr_one hA hE hL δ hN hU0 hT 1
  have : ∀ g, ∃ r : GL (Fin n) A, g ∈ H → (∀ i j, (p : A) ∣ (r.val - 1) i j) ∧
      r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P * rexp N g := fun g => by
    by_cases hg : g ∈ H
    · obtain ⟨r, h1, h2⟩ := (hH g hg).2
      obtain ⟨a, ha⟩ := mem_span_singleton'.1 (det_add_sub (span {(p : A)}) 1 (r - 1)
        fun i j => mem_span_singleton.2 (by simpa using h1 i j))
      obtain ⟨r', rfl⟩ : IsUnit r := (Matrix.isUnit_iff_isUnit_det _).2 (by
        have := isUnit_one_add_p hA a
        rwa [mul_comm, ha, add_sub_cancel, Matrix.det_one, add_sub_cancel] at this)
      exact ⟨r', fun _ => ⟨by simpa using h1, h2⟩⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose ρ hρ using this
  refine ⟨H, ρ, ⟨hN, h0, fun a ha b hb => Units.ext (δ.galois_matrix_unique₂ hc hM (a * b) ?_), fun g hg => (hρ g hg).1,
    fun k => ?_, fun g hg => (hρ g hg).2, fun g hg => (hH g hg).1.2.1, fun g hg => hT g (hH g hg).1.1,
    fun g hg => (hH g hg).1.2.2⟩⟩
  · have e := congrArg (·.map (mσ A a).B) (hρ b hb).2
    simp only [Matrix.map_mul, Matrix.map_map] at e
    have e' : (ρ b).val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A (a * b)).B =
        δ.P.map (mσ A a).B * (rexp N b).map (mσ A a).B := by
      rw [← e]
      congr 2
      · funext y; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]
      · funext y; exact σB_mul a b y
    rw [(hρ _ (mul_mem ha hb)).2, rexp_mul hE hL hN.nil a b (hH a ha).1.2.1, Units.val_mul, Matrix.map_mul,
      Matrix.mul_assoc, e', ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hρ a ha).2]
  · obtain ⟨U, u0, hU⟩ := exists_galois_matrix_congr_one hA hE hL δ hN hU0 hT k
    refine ⟨U, u0, fun g hg hg' => ?_⟩
    obtain ⟨r, h1, h2⟩ := (hU g hg).2
    rwa [δ.galois_matrix_unique₂ hc hM g ((hρ g hg').2.trans h2.symm)]
end
end SemistableCompatibility.GaloisActionWithMonodromy
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.MonodromyExponentialCocycle SemistableCompatibility.GaloisFrobeniusMatrixMaps

namespace SemistableCompatibility.NilpotentExponentialDensity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem nexp_smul_mul_nexp_smul (hE : T.NilpotentExpLaws p) {R : Type} [CommRing R] (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R))
    {N : Matrix (Fin n) (Fin n) R} (hN : IsNilpotent N) (a b : R) :
    nilpotentExp (a • N) * nilpotentExp (b • N) = nilpotentExp ((a + b) • N) := by
  rw [add_smul, hE.add R n _ _ hf (hN.smul a) (hN.smul b) (((Commute.refl N).smul_left a).smul_right b)]

theorem exists_mem_GD_neg (hD : T.DeRhamRingEmbedding p A) (κ : ℕ) (y : BdRPlusWithCoefficients p A) : ∃ c : ℕ, y ∈ PrimeXiPowerSubgroup hD κ (-c) := by
  obtain ⟨c, hc⟩ := hD.bdd κ y
  refine ⟨c, (pV_zpow_mul_mem_GD_add_iff hD κ (-c) c y).1 ?_⟩
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_pV_eq_natCast, add_neg_cancel]
  simpa using (mem_GD_natCast_iff_SmD hD κ 0 _).2 hc

theorem dens (hA : Coef p A) (hE : T.NilpotentExpLaws p) (hL : T.LogCocycleLaws p) (δ : Dat lam o)
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsMon δ N) (κ m : ℕ) :
    ∃ (γ' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) (U : Subgroup (Γ p)), IsOpen (U : Set (Γ p)) ∧
      TwFix N U γ' ∧ ∀ i j, IsSmallInDeRham p A κ m ((γ' - δ.γ.val) i j) := by
  have hD := drs A hA
  have hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : BdRPlusWithCoefficients p A) := fun i => (hE.facB A i).2 hA
  have hfB : ∀ i : ℕ, IsUnit ((i ! : ℕ) : BmaxPlusWithCoefficients p A) := fun i => (hE.facB A i).1
  obtain ⟨l, -, hl⟩ := hL.ell
  have hN' : IsNilpotent (N.map (ιH hD)) := nilM _ hN.nil
  have hBX : nilpotentExp ((-jD p A l) • N.map (ιH hD)) * (nilpotentExp (jD p A l • N.map (ιH hD)) * δ.γ.val) = δ.γ.val := by
    rw [← Matrix.mul_assoc, nexp_smul_mul_nexp_smul hE hf hN', neg_add_cancel, zero_smul, hE.zero, Matrix.one_mul]
  choose e he using fun x : Fin n × Fin n =>
    exists_mem_GD_neg hD κ (nilpotentExp ((-jD p A l) • N.map (ιH hD)) x.1 x.2)
  obtain ⟨e0, he0⟩ := (Set.finite_range e).bddAbove
  choose Y hY1 hY2 using fun i j => (deRham_component_decomposition (p := p)).dens A hA
    ((nilpotentExp (jD p A l • N.map (ιH hD)) * δ.γ.val) i j) κ (m + e0)
  obtain ⟨U1, u1, hU1⟩ := smoothM _ (Matrix.of Y) fun i j => hY1 i j
  obtain ⟨U2, u2, hU2⟩ := smoothM _ _ hN.sm
  refine ⟨nilpotentExp ((-jD p A l) • N.map (ιH hD)) * Matrix.of Y, U1 ⊓ U2, u1.inter u2, fun g hg => ?_,
    fun i j => ?_⟩
  · have g2 : (N.map (ιH hD)).map (gD A g) = N.map (ιH hD) := by
      rw [← map_galois_map_deRhamEmbedding]; exact congrArg (·.map (ιH hD)) (hU2 g hg.2)
    have y1 : (Matrix.of Y).map (gD A g) = Matrix.of Y := hU1 g hg.1
    rw [← ιH_eq hD, rexp, nexp_smul_map hE (ιH hD) hfB hN.nil, Matrix.map_mul, nexp_smul_map hE (gD A g) hf hN', g2,
      y1, ← Matrix.mul_assoc, nexp_smul_mul_nexp_smul hE hf hN']
    rw [show ιH hD (logKummerCocycle A g) + gD A g (-jD p A l) = -jD p A l by rw [map_neg, hl A hA g, ιH_eq]; ring]
  · have e1 : nilpotentExp ((-jD p A l) • N.map (ιH hD)) * Matrix.of Y - δ.γ.val =
        nilpotentExp ((-jD p A l) • N.map (ιH hD)) * (Matrix.of Y - nilpotentExp (jD p A l • N.map (ιH hD)) * δ.γ.val) := by
      rw [Matrix.mul_sub, hBX]
    rw [e1, Matrix.mul_apply, ← mem_GD_natCast_iff_SmD hD]
    refine sum_mem fun k _ => GD_le_GD_of_le_of_le hD le_rfl ?_ (mul_mem_deRhamLattice hD (he (i, k)) ((mem_GD_natCast_iff_SmD hD _ _ _).2 (hY2 k j)))
    have := he0 ⟨(i, k), rfl⟩
    push_cast; omega
end
end SemistableCompatibility.NilpotentExponentialDensity
end
section

open PadicHodge BreuilKisin

namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime]

theorem galT_of_logCocycleLaws (hE : T.NilpotentExpLaws p) (hL : T.LogCocycleLaws p) : T.TwistedDatumGaloisAction p := fun _ _ _ _ _ _ _ _ δ _ hA hN =>
  ⟨fun ⟨_, hU, hT⟩ => GaloisActionWithMonodromy.exists_galN_of_twisted_fixed hA hE hL δ hN hU hT, fun κ m => NilpotentExponentialDensity.dens hA hE hL δ hN κ m⟩
end SemistableCompatibility
end
section

open scoped Matrix

noncomputable section
namespace SemistableCompatibility
namespace JordanTypeCounting

theorem finrank_split {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (f : V →ₗ[ℚ] V)
    (W : Submodule ℚ V) :
    Module.finrank ℚ (W.map f) + Module.finrank ℚ (W ⊓ LinearMap.ker f : Submodule ℚ V) =
      Module.finrank ℚ W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict] at h
  rw [← h, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  rfl

theorem frob {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (f : V →ₗ[ℚ] V) (d : ℕ) :
    Module.finrank ℚ (LinearMap.range (f ^ (d + 1))) + Module.finrank ℚ (LinearMap.range (f ^ (d + 1))) ≤
      Module.finrank ℚ (LinearMap.range (f ^ d)) + Module.finrank ℚ (LinearMap.range (f ^ (d + 2))) := by
  have e : ∀ k, LinearMap.range (f ^ (k + 1)) = (LinearMap.range (f ^ k)).map f := fun k => by
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
  have le : LinearMap.range (f ^ (d + 1)) ≤ LinearMap.range (f ^ d) := by
    rw [pow_succ, Module.End.mul_eq_comp]; exact LinearMap.range_comp_le_range _ _
  have k1 : Module.finrank ℚ (LinearMap.range (f ^ (d + 1))) +
      Module.finrank ℚ (LinearMap.range (f ^ d) ⊓ LinearMap.ker f : Submodule ℚ V) =
      Module.finrank ℚ (LinearMap.range (f ^ d)) := by
    rw [e]; exact finrank_split f _
  have k2 : Module.finrank ℚ (LinearMap.range (f ^ (d + 2))) +
      Module.finrank ℚ (LinearMap.range (f ^ (d + 1)) ⊓ LinearMap.ker f : Submodule ℚ V) =
      Module.finrank ℚ (LinearMap.range (f ^ (d + 1))) := by
    rw [show d + 2 = d + 1 + 1 from rfl, e (d + 1)]; exact finrank_split f _
  have m : Module.finrank ℚ (LinearMap.range (f ^ (d + 1)) ⊓ LinearMap.ker f : Submodule ℚ V) ≤
      Module.finrank ℚ (LinearMap.range (f ^ d) ⊓ LinearMap.ker f : Submodule ℚ V) :=
    Submodule.finrank_mono (inf_le_inf_right _ le)
  omega

theorem lin_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (d : ℕ) : (A ^ d).mulVecLin = A.mulVecLin ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero, Matrix.mulVecLin_one]; rfl
  | succ d ih => rw [pow_succ, Matrix.mulVecLin_mul, ih, pow_succ, Module.End.mul_eq_comp]

theorem rk_eq {n : ℕ} (J : Matrix (Fin n) (Fin n) ℤ) (d : ℕ) :
    rkJ J d = Module.finrank ℚ (LinearMap.range ((J.map (Int.castRingHom ℚ)).mulVecLin ^ d)) := by
  rw [rkJ, Matrix.rank, lin_pow]

theorem sum_sub_mul_eq_summation_by_parts (F : ℕ → ℚ) (d N : ℕ) :
    ∑ s ∈ Finset.range N, (F s - F (s + 1)) * ((s + 1 - d : ℕ) : ℚ) =
      ∑ e ∈ Finset.range N, (if d ≤ e then F e else 0) - F N * ((N - d : ℕ) : ℚ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rcases le_or_gt d N with h | h
    · rw [if_pos h, show N + 1 - d = N - d + 1 by omega]; push_cast; ring
    · rw [if_neg (by omega), show N + 1 - d = 0 by omega, show N - d = 0 by omega]; simp

theorem sum_range_ite_sub_telescope (R : ℕ → ℚ) (d N : ℕ) :
    ∑ e ∈ Finset.range N, (if d ≤ e then R e - R (e + 1) else 0) = if d ≤ N then R d - R N else 0 := by
  induction N with
  | zero =>
    by_cases h : d ≤ 0
    · obtain rfl : d = 0 := by omega
      simp
    · simp [h]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : d ≤ N
    · rw [if_pos h1, if_pos h1, if_pos (by omega)]; ring
    · by_cases h2 : d = N + 1
      · subst h2; simp
      · rw [if_neg h1, if_neg h1, if_neg (by omega)]; simp

theorem exists_jordan_block_sizes_rank_formula (n : ℕ) (J : Matrix (Fin n) (Fin n) ℤ) (hJ : J ^ n = 0) :
    ∃ ty : Fin (2 * n) → ℕ, (∀ i, 1 ≤ ty i) ∧
      ∀ d : ℕ, (2 * rkJ J d : ℚ) = ∑ i, ((ty i - d : ℕ) : ℚ) / ty i := by
  set f := (J.map (Int.castRingHom ℚ)).mulVecLin with hf
  have r0 : rkJ J 0 = n := by simp [rkJ, Matrix.rank_one]
  have rz : ∀ d, n ≤ d → rkJ J d = 0 := by
    intro d hd
    have : J ^ d = 0 := by rw [← Nat.add_sub_cancel' hd, pow_add, hJ, zero_mul]
    rw [rkJ, ← Matrix.map_pow, this]; simp
  have rmono : ∀ d, rkJ J (d + 1) ≤ rkJ J d := by
    intro d
    rw [rk_eq, rk_eq, pow_succ, Module.End.mul_eq_comp]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have fr : ∀ d, rkJ J (d + 1) + rkJ J (d + 1) ≤ rkJ J d + rkJ J (d + 1 + 1) := by
    intro d; rw [rk_eq, rk_eq, rk_eq]; exact frob _ d
  set fb : ℕ → ℕ := fun e => rkJ J e - rkJ J (e + 1) with hfb
  set m : ℕ → ℕ := fun s => fb s - fb (s + 1) with hm
  have cf : ∀ e, (fb e : ℚ) = rkJ J e - rkJ J (e + 1) := fun e => by
    simp only [hfb]; rw [Nat.cast_sub (rmono e)]
  have cm : ∀ s, (m s : ℚ) = fb s - fb (s + 1) := fun s => by
    simp only [hm]
    rw [Nat.cast_sub]
    simp only [hfb]
    have := fr s; have := rmono s; have := rmono (s + 1)
    omega
  have ident : ∀ d, ∑ s ∈ Finset.range n, (m s : ℚ) * ((s + 1 - d : ℕ) : ℚ) = rkJ J d := by
    intro d
    rw [Finset.sum_congr rfl (fun s _ => by rw [cm]), sum_sub_mul_eq_summation_by_parts (fun e => (fb e : ℚ)) d n]
    rw [Finset.sum_congr rfl (fun e _ => by rw [cf]), sum_range_ite_sub_telescope (fun e => (rkJ J e : ℚ)) d n, cf, rz n le_rfl,
      rz (n + 1) (by omega)]
    by_cases h : d ≤ n
    · rw [if_pos h]; simp
    · rw [if_neg h, rz d (by omega)]; simp
  have hc : Fintype.card (Σ s : Fin n, Fin (2 * (s + 1) * m s)) = 2 * n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun s => 2 * (s + 1) * m s)]
    have h0 := ident 0
    simp only [Nat.sub_zero, r0] at h0
    apply Nat.cast_injective (R := ℚ)
    push_cast at h0 ⊢
    rw [← h0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  set e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).1 + 1, fun i => Nat.le_add_left 1 _, fun d => ?_⟩
  rw [Equiv.sum_comp e (fun x => (((x.1 : ℕ) + 1 - d : ℕ) : ℚ) / (((x.1 : ℕ) + 1 : ℕ) : ℚ)),
    Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun s => ((2 * (s + 1) * m s : ℕ) : ℚ) *
    (((s + 1 - d : ℕ) : ℚ) / ((s + 1 : ℕ) : ℚ))), ← ident d, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : ((s + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [mul_div_assoc', eq_div_iff this]
  push_cast
  ring

end JordanTypeCounting
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace SemistableCompatibility.EmbeddingRestrictionAgreement
variable {p : ℕ} [Fact p.Prime]

def twistedEmbedding₂ (j : Qb →+* Ql p) (K : Fld) (γ : Γ p) : K →+* Qp p :=
  ((γ : Qp p →+* Qp p).comp j).comp (algebraMap K Qb)

theorem twistedEmbedding_apply₂ (j : Qb →+* Ql p) (K : Fld) (γ : Γ p) (x : K) :
    twistedEmbedding₂ j K γ x = γ (j (algebraMap K Qb x)) := rfl

variable {K : Fld} [FiniteDimensional ℚ K] {P : Ideal Zb} {j : Qb →+* Ql p}

theorem mem_localSubgroup_iff_fixes (hj : Ind j P) {g : Γ p} :
    g ∈ localGaloisComap j K P ↔ ∀ x : K, g (j (algebraMap K Qb x)) = j (algebraMap K Qb x) := by
  rw [((trans p).op P j K hj inferInstance).2.1, Subgroup.mem_comap]
  change res j g ∈ K.fixingSubgroup ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x
    rw [← res_spec]
    exact congrArg j (h _ x.2)
  · intro h y hy
    apply j.injective
    rw [res_spec]
    exact h ⟨y, hy⟩

theorem twistedEmbedding_eq_iff (hj : Ind j P) {γ γ' : Γ p} : twistedEmbedding₂ j K γ = twistedEmbedding₂ j K γ' ↔ γ⁻¹ * γ' ∈ localGaloisComap j K P := by
  rw [mem_localSubgroup_iff_fixes hj]
  constructor
  · intro h x
    have := congrArg (fun φ : K →+* Qp p => φ x) h
    simp only [twistedEmbedding_apply₂] at this
    rw [AlgEquiv.mul_apply, ← this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · intro h
    ext x
    rw [twistedEmbedding_apply₂, twistedEmbedding_apply₂]
    conv_lhs => rw [← h x]
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]

theorem sameOn_iff (hj : Ind j P) {γ γ' : Γ p} : SameOn (localGaloisComap j K P) γ γ' ↔ twistedEmbedding₂ j K γ = twistedEmbedding₂ j K γ' := by
  constructor
  · intro h
    ext x
    exact h _ fun g hg => (mem_localSubgroup_iff_fixes hj).1 hg x
  · intro h a ha
    have := ha _ ((twistedEmbedding_eq_iff hj).1 h)
    rw [AlgEquiv.mul_apply] at this
    calc γ a = γ (γ⁻¹ (γ' a)) := by rw [this]
      _ = γ' a := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

end SemistableCompatibility.EmbeddingRestrictionAgreement
end
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace GaloisMonodromyMonotone
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A}

theorem isMon_congr {δ δ' : Dat lam o} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (e : δ'.A0 = δ.A0)
    (h : IsMon δ N) : IsMon δ' N :=
  ⟨h.nil, h.sm, by rw [e]; exact h.rel⟩

theorem galN_of_open_le {δ : Dat lam o} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {H H' : Subgroup (Γ p)} {ρ}
    (h : GalN δ N H ρ) (ho : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) : GalN δ N H' ρ :=
  ⟨h.mon, ho, fun a ha b hb => h.hom a (hle ha) b (hle hb), fun g hg => h.one g (hle hg),
    fun k => (h.cont k).imp fun _ hU => ⟨hU.1, fun g a b => hU.2 g a (hle b)⟩,
    fun g hg => h.inv g (hle hg), fun g hg => h.fixN g (hle hg), fun g hg => h.fixγ g (hle hg),
    fun g hg => h.fixE g (hle hg)⟩

theorem rexp_map (hX : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) {A' : Type} [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsNilpotent N) (g : Γ p) :
    (rexp N g).map (mx x).B = rexp (N.map (mx x).B) g := by
  unfold rexp
  rw [hX.map _ _ (mx x).B n _ (fun i => (hX.facB A i).1) (hN.smul _)]
  congr 1
  ext i j
  simp [hC.map A A' x g]

theorem galN_map_coefficients (hX : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hM : T.MonodromyTypeBasicLaws p) (hNat : PadicHodge.T.Nat p) (hA : Coef p A)
    {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (hA' : Coef p A') (x : A →ₐ[ℤ_[p]] A')
    {o' : OE E →ₐ[ℤ_[p]] A'} {δ : Dat lam o} {δ' : Dat lam o'} (e : Over x δ δ')
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {H ρ} (h : GalN δ N H ρ) :
    GalN δ' (N.map (mx x).B) H fun g => Matrix.GeneralLinearGroup.map x.toRingHom (ρ g) := by
  have k : ∀ g (s : A) i j, s ∣ ((ρ g).val - 1) i j →
      x s ∣ ((Matrix.GeneralLinearGroup.map x.toRingHom (ρ g)).val - 1) i j := fun g s i j hs => by
    convert map_dvd x hs using 1
    by_cases e : i = j <;> simp [e]
  refine ⟨hM.map E n lam A A' o o' x δ δ' N e.2.1 h.mon, h.op, fun a ha b hb => by
    rw [h.hom a ha b hb, map_mul], fun g hg i j => by simpa using k g _ i j (h.one g hg i j),
    fun m => (h.cont m).imp fun U hU => ⟨hU.1, fun g a b i j => by simpa using k g _ i j (hU.2 g a b i j)⟩,
    fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, h.fixE⟩
  · rw [e.1, ← rexp_map hX hC x h.mon.nil g]
    have := congrArg (·.map (mx x).B) (h.inv g hg)
    simp only [Matrix.map_mul, Matrix.map_map] at this
    have f3 : (Matrix.GeneralLinearGroup.map x.toRingHom (ρ g)).val.map (aB A') =
        (ρ g).val.map ((mx x).B ∘ aB A) := by
      ext i j; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mx]
    have f4 : (δ.P.map (mx x).B).map (gB A' g) = δ.P.map ((mx x).B ∘ gB A g) := by
      rw [Matrix.map_map]; congr 1; funext y; exact (coeffMap_galois_comm x g y).symm
    rw [f3, f4]; exact this
  · rw [Matrix.map_map]
    conv_rhs => rw [← h.fixN g hg]
    rw [Matrix.map_map]
    congr 1; funext y; exact (coeffMap_galois_comm x g y).symm
  · rw [e.2.2, ← rexp_map hX hC x h.mon.nil g]
    have := congrArg (·.map (xD x)) (h.fixγ g hg)
    simp only [Matrix.map_mul, Matrix.map_map] at this
    have f1 : (rexp N g).map (iota p A' ∘ (mx x).B) = (rexp N g).map (xD x ∘ iota p A) := by
      congr 1; funext y; exact hNat.iota_x A A' x hA hA' y
    have f2 : δ.γ.val.map (gD A' g ∘ xD x) = δ.γ.val.map (xD x ∘ gD A g) := by
      congr 1; funext y; exact (xD_gD_comm x g y).symm
    rw [Matrix.map_map, Matrix.map_map, f1, f2]; exact this

theorem rel_of_eq (B : PadicHodge.Bas p) (hR : T.MonodromyDatumPoints p) {E' : PadicCoeffField p} (hE : FiniteDimensional ℚ_[p] E')
    {h : E ≤ E'} {δ δ' : Dat lam (inc h)} (h1 : δ'.A0 = δ.A0) (h2 : δ'.γ = δ.γ)
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))} {J : Matrix (Fin n) (Fin n) ℤ} (hJ : TyN J N)
    {H H' ρ ρ'} (g1 : GalN δ N H ρ) (g2 : GalN δ' N H' ρ') : OrbitConnected J (toL ρ) (toL ρ') := by
  have hA := (B.N.fin E' hE).1
  obtain ⟨c, c', k, e1, e2⟩ := (B.L _ E n lam _ δ hA).uq δ' h1 h2
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e3 : (((p : Qp p) ^ k)⁻¹ • c.map (OE E').val) * (((p : Qp p) ^ k)⁻¹ • c'.map (OE E').val) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, e1, smul_smul]
    ext i j
    by_cases hij : i = j <;> simp [hij, two_mul, pow_add, Matrix.one_apply]
    field_simp
  let X : GL (Fin n) (Qp p) := ⟨_, _, e3, mul_eq_one_comm.1 e3⟩
  have ho := g1.op.inter g2.op
  obtain ⟨r1, -, -, r4⟩ := hR n E E' h lam δ N _ ρ hE (galN_of_open_le g1 ho inf_le_left)
  refine .single (.inl ⟨H ⊓ H', X, r1, (r4 J).1 hJ, isIntegralRepOn_toAlgClosure _ _, isIntegralRepOn_toAlgClosure _ _, fun g hg => ?_⟩)
  have e4 : (ρ' g).val * c = c * (ρ g).val := by
    refine δ.galois_matrix_unique₂ (B.c _ hA) (B.M _ hA) g ?_
    have e5 : c.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B =
        (p : BmaxPlusWithCoefficients p (OE E')) ^ k • δ'.P.map (mσ _ g).B := by
      have hc : c.map ((rB p _).comp (aR p _)) = (c.map ((rB p _).comp (aR p _))).map (mσ _ g).B := by
        ext i j; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]
      rw [hc, ← Matrix.map_mul, ← e2]
      ext i j; simp
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, e5]
    have i1 := g1.inv g hg.1
    have i2 := g2.inv g hg.2
    simp only [BreuilKisin.aB, BreuilKisin.gB] at i1 i2
    rw [i1, ← Matrix.mul_assoc, ← e2, Matrix.mul_smul, i2, Matrix.smul_mul]
  rw [eq_mul_inv_iff_mul_eq]
  ext1
  change (ρ' g).val.map (OE E').val * (_ • c.map _) = (_ • c.map _) * (ρ g).val.map (OE E').val
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, e4]
end GaloisMonodromyMonotone
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace FamilyApproxInterpolation
open GaloisMonodromyMonotone
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem rel_fam (B : PadicHodge.Bas p) (hX : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hM : T.MonodromyTypeBasicLaws p) (hR : T.MonodromyDatumPoints p)
    (S : Dom E A) {δ : Dat lam S.o} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {J : Matrix (Fin n) (Fin n) ℤ}
    (hJ : TyN J N) {H ρ} (hg : GalN δ N H ρ) (x y : S.X) :
    OrbitConnected J (toL (ptR S x ρ)) (toL (ptR S y ρ)) := by
  have k : ∀ g (m : ℕ) z i j, (p : A) ^ m ∣ ((ρ g).val - 1) i j →
      ‖((toL (ptR S z ρ) g).val - 1) i j‖ ≤ ‖(p : Qp p)‖ ^ m := fun g m z i j h => by
    have h' := map_dvd (S.pt z) h
    rw [map_pow, map_natCast] at h'
    have := norm_of_dvd m _ h'
    convert this using 2
    by_cases e : i = j <;> simp [e, toL, ptR]
  have hp : ‖(p : Qp p)‖ < 1 := by
    have := norm_p_lt (p := p)
    rwa [← PadicComplex.coe_natCast, PadicComplex.norm_extends] at this
  refine .single (.inr ⟨H, S.X, S.𝒜, fun z => toL (ptR S z ρ), fun γ => Finset.univ.val.map fun l =>
    (lam ((γ⁻¹ : Γ p).toAlgHom.comp E.val) l : ℤ), x, y, S.dom, S.closed,
    fun g _ i j => S.mem _, fun z g h i j => by simpa using k g 1 z i j (by simpa using hg.one g h i j),
    fun ε hε => ?_, fun z => ?_, rfl, rfl⟩)
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hp
    obtain ⟨U, h1, h2⟩ := hg.cont m
    exact ⟨U, h1, fun g a b z i j => (k g m z i j (h2 g a b i j)).trans hm.le⟩
  · have hz := (B.N.fin _ (S.fin z)).1
    obtain ⟨δ', h1, -⟩ := (B.L _ E n lam _ δ S.coef).map _ (S.pt z) _ hz (S.pt_o z)
    have gz := galN_map_coefficients hX hC hM B.N S.coef hz (S.pt z) h1 hg
    obtain ⟨r1, r2, r3, r4⟩ := hR n E _ (S.le z) lam δ' _ H _ (S.fin z) gz
    exact ⟨r1, (r4 J).1 (hM.tymap n A _ (S.pt z) J N hJ), r2, fun γ => r3 γ _ fun a => by simp⟩

theorem approx (B : PadicHodge.Bas p) (hG : T.TwistedDatumGaloisAction p) (hA : Coef p A) {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat lam o)
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsMon δ N) (κ m : ℕ) :
    ∃ (δ' : Dat lam o) (H : _) (ρ : _), δ'.A0 = δ.A0 ∧
      (∀ i j, IsSmallInDeRham p A κ m ((δ'.γ.val - δ.γ.val) i j)) ∧ GalN δ' N H ρ := by
  obtain ⟨κ₀, m₀, h⟩ := (B.L _ E n lam _ δ hA).near
  obtain ⟨γ', U, hU, hf, hs⟩ := (hG A E n lam o δ N hA hN).2 (max κ κ₀) (max m m₀)
  obtain ⟨δ', e1, e2⟩ := h γ' fun i j => (hs i j).mono (B.D A hA) (le_max_right _ _) (le_max_right _ _)
  obtain ⟨H, ρ, hg⟩ := (hG A E n lam o δ' N hA (isMon_congr e1 hN)).1 ⟨U, hU, e2 ▸ hf⟩
  exact ⟨δ', H, ρ, e1, fun i j => e2 ▸ (hs i j).mono (B.D A hA) (le_max_left _ _) (le_max_left _ _), hg⟩

theorem interp (B : PadicHodge.Bas p) (hG : T.TwistedDatumGaloisAction p) (hX : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hM : T.MonodromyTypeBasicLaws p)
    (hR : T.MonodromyDatumPoints p) (hL : T.OrbitConnectedBasicLaws p) {E' : PadicCoeffField p} (hE : FiniteDimensional ℚ_[p] E') {h : E ≤ E'}
    (δ : Dat lam (inc h)) {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))} {J : Matrix (Fin n) (Fin n) ℤ}
    (hN : IsMon δ N) (hJ : TyN J N) :
    ∃ κ m, ∀ (δ₁ δ₂ : Dat lam (inc h)) H₁ H₂ ρ₁ ρ₂, δ₁.A0 = δ.A0 →
      δ₂.A0 = δ.A0 → (∀ i j, IsSmallInDeRham p _ κ m ((δ₁.γ.val - δ.γ.val) i j)) →
      (∀ i j, IsSmallInDeRham p _ κ m ((δ₂.γ.val - δ.γ.val) i j)) → GalN δ₁ N H₁ ρ₁ → GalN δ₂ N H₂ ρ₂ →
      OrbitConnected J (toL ρ₁) (toL ρ₂) := by
  obtain ⟨A, _, _, S, -⟩ := B.U E' 1 hE (by simp) (by simp)
  have hA := (B.N.fin E' hE).1
  obtain ⟨δA, o1, -⟩ := (B.L _ E n lam _ δ hA).map A S.o (S.res h).o S.coef rfl
  obtain ⟨κ, m, hn⟩ := (B.L _ E n lam _ δA S.coef).near
  refine ⟨κ, m, fun δ₁ δ₂ H₁ H₂ ρ₁ ρ₂ a1 a2 n1 n2 g1 g2 => ?_⟩
  obtain ⟨δs, s1, s2⟩ := hn ((1 - S.sD) • δ₁.γ.val.map (xD S.o) + S.sD • δ₂.γ.val.map (xD S.o))
    fun i j => by
      obtain ⟨r, d, e⟩ := (n1 i j).map S.o
      obtain ⟨r', d', e'⟩ := (n2 i j).map S.o
      refine ⟨(1 - aR p A S.s) * r + aR p A S.s * r', (1 - S.sD) * d + S.sD * d', ?_⟩
      simp only [o1.2.2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, map_sub, map_add, map_mul, map_one, Dom.sD] at e e' ⊢
      linear_combination (1 - coeffAinfToBdRPlus p A (aR p A S.s)) * e + coeffAinfToBdRPlus p A (aR p A S.s) * e'
  have hNA : IsMon δs (N.map (mx S.o).B) :=
    isMon_congr s1 (hM.map E n lam (OE E') A (inc h) (S.res h).o S.o δ δA N o1.2.1 hN)
  obtain ⟨H, ρ, hg⟩ := (hG A E n lam _ δs _ S.coef hNA).1 ⟨H₁ ⊓ H₂, g1.op.inter g2.op, fun g hg => by
    have b3 : gD A g S.sD = S.sD := by rw [Dom.sD, gD_rD_eq_rD_galois, Mor.morphism_map_coeff]; rfl
    have f1 : (rexp N g).map (iota p A ∘ (mx S.o).B) = (rexp N g).map (xD S.o ∘ iota p (OE E')) := by
      congr 1; funext y; exact B.N.iota_x _ A S.o hA S.coef y
    have c1 : ∀ γ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E')),
        (rexp N g).map (iota p _) * γ.map (gD _ g) = γ →
        (rexp N g).map (xD S.o ∘ iota p (OE E')) * (γ.map (xD S.o)).map (gD A g) = γ.map (xD S.o) := by
      intro γ hγ
      have := congrArg (·.map (xD S.o)) hγ
      simp only [Matrix.map_mul, Matrix.map_map] at this
      rw [Matrix.map_map]
      convert this using 3
      funext y; exact (xD_gD_comm S.o g y).symm
    have hmap : ((1 - S.sD) • δ₁.γ.val.map (xD S.o) + S.sD • δ₂.γ.val.map (xD S.o)).map (gD A g) =
        (1 - S.sD) • (δ₁.γ.val.map (xD S.o)).map (gD A g) + S.sD • (δ₂.γ.val.map (xD S.o)).map (gD A g) := by
      ext i j; simp [b3]
    rw [s2, ← rexp_map hX hC S.o hN.nil g, Matrix.map_map, f1, hmap, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, c1 _ (g1.fixγ g hg.1), c1 _ (g2.fixγ g hg.2)]⟩
  have key : ∀ (x : S.X) (δ' : Dat lam (inc h)) H' ρ', δ'.A0 = δ.A0 → GalN δ' N H' ρ' →
      δs.γ.val.map (xD (S.pt x)) = δ'.γ.val.map (xD (inc (S.le x))) →
      OrbitConnected J (toL ρ') (toL (ptR (S.res h) x ρ)) := fun x δ' H' ρ' a g e => by
    have hx := (B.N.fin _ (S.fin x)).1
    obtain ⟨d1, b1, -⟩ := (B.L _ E n lam _ δ' hA).map _ (inc (S.le x)) (inc (h.trans (S.le x))) hx rfl
    obtain ⟨d2, b2, -⟩ := (B.L _ E n lam _ δs S.coef).map _ (S.pt x) (inc (h.trans (S.le x))) hx
      ((S.res h).pt_o x)
    have G1 := galN_map_coefficients hX hC hM B.N hA hx (inc (S.le x)) b1 g
    have G2 := galN_map_coefficients hX hC hM B.N S.coef hx (S.pt x) b2 hg
    have eN : (N.map (mx S.o).B).map (mx (S.pt x)).B = N.map (mx (inc (S.le x))).B := by
      rw [Matrix.map_map]; congr 1; funext y; rw [Function.comp_apply, mx_B_mx_B_eq_comp, S.pt_o]
    rw [eN] at G2
    refine rel_of_eq B hR (S.fin x) (Units.ext ?_) (Units.ext ?_) (hM.tymap n _ _ (inc (S.le x)) J N hJ)
      G1 G2
    · rw [b1.2.1, b2.2.1, s1, o1.2.1, a, Matrix.map_map, ← S.pt_o x]
      congr 1; funext y; exact mx_B_mx_B_eq_comp _ _ y
    · rw [b1.2.2, b2.2.2, e]
  refine ((key S.x0 δ₁ _ _ a1 g1 ?_).trans
    (rel_fam B hX hC hM hR (S.res h) (hM.tymap n _ _ S.o J N hJ) hg S.x0 S.x1)).trans
    (hL.symm _ _ _ _ (key S.x1 δ₂ _ _ a2 g2 ?_))
  · ext i j; simp [s2, S.sD_pt, S.s0, xD_xD_eq_comp, S.pt_o]
  · ext i j; simp [s2, S.sD_pt, S.s1, xD_xD_eq_comp, S.pt_o]
end FamilyApproxInterpolation
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace AttachedFamilyRealisation
open GaloisMonodromyMonotone FamilyApproxInterpolation
variable {n : ℕ} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {E' : PadicCoeffField p} {h : E ≤ E'}

theorem isAttachedWithMonodromy_of_relN {o : OE E →ₐ[ℤ_[p]] OE E'} {δ : Dat lam o} {N J ρ ρ'} (h1 : IsAttachedWithMonodromy J δ N ρ)
    (h2 : OrbitConnected J ρ' ρ) : IsAttachedWithMonodromy J δ N ρ' := fun κ m => by
  obtain ⟨δ', H, r, a, b, c, d⟩ := h1 κ m
  exact ⟨δ', H, r, a, b, c, h2.trans d⟩
theorem isAttachedWithMonodromy_congr {o : OE E →ₐ[ℤ_[p]] OE E'} {δ δ' : Dat lam o} {N J ρ} (h1 : IsAttachedWithMonodromy J δ N ρ)
    (a : δ'.A0 = δ.A0) (b : δ'.γ = δ.γ) : IsAttachedWithMonodromy J δ' N ρ := fun κ m => by simpa only [a, b] using h1 κ m
theorem isAttachedWithMonodromy_of_galN {o : OE E →ₐ[ℤ_[p]] OE E'} {δ : Dat lam o} {N J H ρ} (g : GalN δ N H ρ) :
    IsAttachedWithMonodromy J δ N (toL ρ) := fun _ _ => ⟨δ, H, ρ, rfl, fun _ _ => ⟨0, 0, by simp⟩, g, .refl⟩
theorem isMon_of_isAttachedWithMonodromy {o : OE E →ₐ[ℤ_[p]] OE E'} {δ : Dat lam o} {N J ρ} (ha : IsAttachedWithMonodromy J δ N ρ) : IsMon δ N := by
  obtain ⟨δ', _, _, a, _, g, _⟩ := ha 0 0
  exact isMon_congr a.symm g.mon

section
variable (hG : T.TwistedDatumGaloisAction p) (hR : T.MonodromyDatumPoints p) (hL : T.OrbitConnectedBasicLaws p) (hM : T.MonodromyTypeBasicLaws p) (hX : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p)
include hG hR hL hM hX hC

theorem exists_isAttachedWithMonodromy (hE : FiniteDimensional ℚ_[p] E') (δ : Dat lam (inc h)) {N J} (hN : IsMon δ N)
    (hJ : TyN J N) : ∃ ρ, IsAttachedWithMonodromy J δ N ρ := by
  have B := PadicHodge.bas p
  have hA := (B.N.fin E' hE).1
  obtain ⟨κ₀, m₀, hi⟩ := interp B hG hX hC hM hR hL hE δ hN hJ
  obtain ⟨δ₀, H₀, ρ₀, a0, n0, g0⟩ := approx B hG hA δ hN κ₀ m₀
  refine ⟨toL ρ₀, fun κ m => ?_⟩
  obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1⟩ := approx B hG hA δ hN (max κ κ₀) (max m m₀)
  exact ⟨δ₁, H₁, ρ₁, a1, fun i j => (n1 i j).mono (B.D _ hA) (le_max_left _ _) (le_max_left _ _), g1,
    hi _ _ _ _ _ _ a0 a1 n0
      (fun i j => (n1 i j).mono (B.D _ hA) (le_max_right _ _) (le_max_right _ _)) g0 g1⟩

theorem relN_of_isAttachedWithMonodromy (hE : FiniteDimensional ℚ_[p] E') {δ : Dat lam (inc h)} {N J ρ ρ'} (hJ : TyN J N)
    (h1 : IsAttachedWithMonodromy J δ N ρ) (h2 : IsAttachedWithMonodromy J δ N ρ') : OrbitConnected J ρ ρ' := by
  obtain ⟨κ₀, m₀, hi⟩ := interp (PadicHodge.bas p) hG hX hC hM hR hL hE δ (isMon_of_isAttachedWithMonodromy h1) hJ
  obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1, r1⟩ := h1 κ₀ m₀
  obtain ⟨δ₂, H₂, ρ₂, a2, n2, g2, r2⟩ := h2 κ₀ m₀
  exact (r1.trans (hi _ _ _ _ _ _ a1 a2 n1 n2 g1 g2)).trans (hL.symm _ _ _ _ r2)

theorem isAttachedWithMonodromy_extend_iff {E'' : PadicCoeffField p} (h' : E' ≤ E'') (hE : FiniteDimensional ℚ_[p] E'')
    {δ : Dat lam (inc h)} {δ' : Dat lam (inc (h.trans h'))} {N J} (hN : IsMon δ N) (hJ : TyN J N)
    (ho : Over (inc h') δ δ') (ρ) : IsAttachedWithMonodromy J δ N ρ ↔ IsAttachedWithMonodromy J δ' (N.map (mx (inc h')).B) ρ := by
  have B := PadicHodge.bas p
  have hE' : FiniteDimensional ℚ_[p] E' :=
    Module.Finite.of_injective (IntermediateField.inclusion h').toLinearMap
      (IntermediateField.inclusion h').injective
  have fw : ∀ ρ, IsAttachedWithMonodromy J δ N ρ → IsAttachedWithMonodromy J δ' (N.map (mx (inc h')).B) ρ := fun ρ ha κ m => by
    obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1, r1⟩ := ha κ m
    obtain ⟨d, b, -⟩ := (B.L _ E n lam _ δ₁ (B.N.fin _ hE').1).map _ (inc h') (inc (h.trans h'))
      (B.N.fin _ hE).1 rfl
    exact ⟨d, H₁, _, b.eq ho a1, b.near ho n1,
      galN_map_coefficients hX hC hM B.N (B.N.fin _ hE').1 (B.N.fin _ hE).1 (inc h') b g1, r1⟩
  refine ⟨fw ρ, fun ha => ?_⟩
  obtain ⟨ρ₀, h0⟩ := exists_isAttachedWithMonodromy hG hR hL hM hX hC hE' δ hN hJ
  exact isAttachedWithMonodromy_of_relN h0 (relN_of_isAttachedWithMonodromy hG hR hL hM hX hC hE (hM.tymap n _ _ (inc h') J N hJ) ha (fw _ h0))

theorem isAttachedWithMonodromy_of_family_point {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Dom E A) (δ : Dat lam S.o)
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {J} (x y : S.X) (δx : Dat lam (inc (S.le x)))
    (δy : Dat lam (inc (S.le y))) (hN : IsMon δ N) (hJ : TyN J N) (ox : Over (S.pt x) δ δx)
    (oy : Over (S.pt y) δ δy) (ρ) (ha : IsAttachedWithMonodromy J δx (N.map (mx (S.pt x)).B) ρ) :
    IsAttachedWithMonodromy J δy (N.map (mx (S.pt y)).B) ρ := fun κ m => by
  have B := PadicHodge.bas p
  have hNx := hM.map E n lam A _ S.o (inc (S.le x)) (S.pt x) δ δx N ox.2.1 hN
  obtain ⟨κ₀, m₀, hi⟩ := interp B hG hX hC hM hR hL (S.fin x) δx hNx (hM.tymap n A _ (S.pt x) J N hJ)
  obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1⟩ := approx B hG S.coef δ hN (max κ κ₀) (max m m₀)
  obtain ⟨dx, bx, -⟩ := (B.L _ E n lam _ δ₁ S.coef).map _ (S.pt x) _ (B.N.fin _ (S.fin x)).1 (S.pt_o x)
  obtain ⟨dy, by', -⟩ := (B.L _ E n lam _ δ₁ S.coef).map _ (S.pt y) _ (B.N.fin _ (S.fin y)).1 (S.pt_o y)
  obtain ⟨δ₂, H₂, ρ₂, a2, n2, g2, r2⟩ := ha κ₀ m₀
  refine ⟨dy, H₁, _, by'.eq oy a1, by'.near oy fun i j =>
    (n1 i j).mono (B.D _ S.coef) (le_max_left _ _) (le_max_left _ _),
    galN_map_coefficients hX hC hM B.N S.coef (B.N.fin _ (S.fin y)).1 (S.pt y) by' g1,
    (r2.trans (hi _ _ _ _ _ _ a2 (bx.eq ox a1) n2 (bx.near ox fun i j =>
      (n1 i j).mono (B.D _ S.coef) (le_max_right _ _) (le_max_right _ _)) g2
      (galN_map_coefficients hX hC hM B.N S.coef (B.N.fin _ (S.fin x)).1 (S.pt x) bx g1))).trans
      (rel_fam B hX hC hM hR S hJ g1 x y)⟩

omit hG hM hX hC in
theorem semistable_hodgeTate_of_isAttachedWithMonodromy (hE : FiniteDimensional ℚ_[p] E') {δ : Dat lam (inc h)} {N J ρ} (hJ : TyN J N)
    (ha : IsAttachedWithMonodromy J δ N ρ) : ∃ H, SSt H ρ ∧ TyL J H ρ ∧ IsIntegralRepOn H ρ ∧ ∀ γ : Γ p,
      HasHT H ρ γ (Finset.univ.val.map fun l => (lam ((γ⁻¹ : Γ p).toAlgHom.comp E.val) l : ℤ)) := by
  obtain ⟨δ', H, ρ', -, -, g, r⟩ := ha 0 0
  obtain ⟨r1, -, -, r4⟩ := hR n E E' h lam δ' N H ρ' hE g
  obtain ⟨H', hle, s1, t1, i1, ht⟩ :=
    hL.wt n J (toL ρ') ρ H r1 ((r4 J).1 hJ) (isIntegralRepOn_toAlgClosure _ _) (hL.symm _ _ _ _ r)
  obtain ⟨-, -, r3, -⟩ := hR n E E' h lam δ' N H' ρ' hE (galN_of_open_le g s1.1.1 hle)
  exact ⟨H', s1, t1, i1, fun γ => (ht γ _).1 (r3 γ _ fun a => by simp)⟩
end
end AttachedFamilyRealisation

open AttachedFamilyRealisation in
theorem attachedDatumLaws_of_laws (hG : T.TwistedDatumGaloisAction p) (hR : T.MonodromyDatumPoints p) (hL : T.OrbitConnectedBasicLaws p) (hM : T.MonodromyTypeBasicLaws p) (hX : T.NilpotentExpLaws p)
    (hC : T.LogCocycleLaws p) (_hW : T.WeilDeligneLaws p) : T.AttachedDatumLaws p where
  left := by intro E E' _ h n lam δ N J ρ ρ' h1 h2; exact isAttachedWithMonodromy_of_relN h1 h2
  congr := by intro E E' _ h n lam δ δ' N J ρ a b h1; exact isAttachedWithMonodromy_congr h1 a b
  gal := by intro E E' _ h n lam δ N J H ρ g; exact isAttachedWithMonodromy_of_galN g
  ex := by intro E E' _ h n lam δ N J hE hN hJ; exact exists_isAttachedWithMonodromy hG hR hL hM hX hC hE δ hN hJ
  uq := by intro E E' _ h n lam δ N J ρ ρ' hE hJ h1 h2; exact relN_of_isAttachedWithMonodromy hG hR hL hM hX hC hE hJ h1 h2
  fam := by
    intro E _ n lam A _ _ S δ N J x y δx δy hN hJ ox oy ρ ha
    exact isAttachedWithMonodromy_of_family_point hG hR hL hM hX hC S δ x y δx δy hN hJ ox oy ρ ha
  ext := by
    intro E E' E'' _ h h' n lam δ δ' N J hE hN hJ ho ρ
    exact isAttachedWithMonodromy_extend_iff hG hR hL hM hX hC h' hE hN hJ ho ρ
  real := by intro E E' _ h n lam δ N J ρ hE hJ ha; exact semistable_hodgeTate_of_isAttachedWithMonodromy hR hL hE hJ ha
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace AttachedNearbyDatum
open GaloisMonodromyMonotone FamilyApproxInterpolation
variable {n : ℕ} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {E' : PadicCoeffField p} {h : E ≤ E'}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem fix_of_conj {f : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A} (c : GL (Fin n) (BmaxPlusWithCoefficients p A)) {N N' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (e : c.val * N' = N * c.val) (hc : c.val.map f = c.val) (hN : N.map f = N) : N'.map f = N' := by
  refine (Units.mul_right_inj c).1 ?_
  conv_lhs => rw [← hc]
  rw [← Matrix.map_mul, e, Matrix.map_mul, hc, hN]

theorem isSmoothMatrix_of_conj (c : GL (Fin n) (BmaxPlusWithCoefficients p A)) {N N' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (e : c.val * N' = N * c.val) (hc : IsSmoothMatrix c.val) (hN : IsSmoothMatrix N) : IsSmoothMatrix N' := by
  obtain ⟨U, u1, u2⟩ := smoothM _ _ hc
  obtain ⟨V, v1, v2⟩ := smoothM _ _ hN
  intro i j
  exact ⟨U ⊓ V, u1.inter v1, fun g hg =>
    congrFun (congrFun (fix_of_conj c e (u2 g hg.1) (v2 g hg.2)) i) j⟩

theorem nil_conj (c : GL (Fin n) (BmaxPlusWithCoefficients p A)) {N N' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (e : c.val * N' = N * c.val) (hN : IsNilpotent N) : IsNilpotent N' := by
  have : N' = (c⁻¹ : GL (Fin n) (BmaxPlusWithCoefficients p A)).val * N * c.val := by
    rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  obtain ⟨k, hk⟩ := hN
  exact ⟨k, by rw [this, Units.conj_pow', hk, Matrix.mul_zero, Matrix.zero_mul]⟩

theorem rexp_conj (hX : T.NilpotentExpLaws p) (c : GL (Fin n) (BmaxPlusWithCoefficients p A)) {N N' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (e : c.val * N' = N * c.val) (hN : IsNilpotent N) (g : Γ p) :
    rexp N g * c.val = c.val * rexp N' g := by
  unfold rexp
  exact hX.expIntertwine _ n n _ _ _ (hN.smul _) ((nil_conj c e hN).smul _)
    (by rw [Matrix.smul_mul, Matrix.mul_smul, e])

theorem isMon_of_intertwining {o : OE E →ₐ[ℤ_[p]] A} {δ δ' : Dat lam o} {N N' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (c : GL (Fin n) (BmaxPlusWithCoefficients p A)) (hc : IsSmoothMatrix c.val) (e1 : c.val * δ'.A0.val = δ.A0.val * c.val.map (fB _))
    (e : c.val * N' = N * c.val) (hN : IsMon δ N) : IsMon δ' N' where
  nil := nil_conj c e hN.nil
  sm := isSmoothMatrix_of_conj c e hc hN.sm
  rel := by
    refine (Units.mul_right_inj c).1 ?_
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, e1, ← Matrix.mul_assoc N, hN.rel, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.map_mul, ← e, Matrix.map_mul, ← Matrix.mul_assoc δ.A0.val,
      ← e1, Matrix.mul_assoc]

theorem isAttachedWithMonodromy_basis_change (hX : T.NilpotentExpLaws p) (hE : FiniteDimensional ℚ_[p] E') (δ δ' : Dat lam (inc h))
    {N N' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))} {J ρ} (c : GL (Fin n) (BmaxPlusWithCoefficients p (OE E'))) (sm : IsSmoothMatrix c.val)
    (e1 : c.val * δ'.A0.val = δ.A0.val * c.val.map (fB _)) (eN : c.val * N' = N * c.val)
    (e2 : c.val.map (iota p _) * δ'.γ.val = δ.γ.val) (ha : IsAttachedWithMonodromy J δ N ρ) : IsAttachedWithMonodromy J δ' N' ρ := fun κ m => by
  have B := PadicHodge.bas p
  have hF : PadicHodge.T.FundamentalExactSequenceAllCoeffs p := PadicHodge.fs
  have hA := (B.N.fin E' hE).1
  have hD := B.D _ hA
  let S := ab (B.M _ hA) hD (hF _ hA)
  let c' := Matrix.GeneralLinearGroup.map (ιH hD) c
  have hc : c'.val = c.val.map (iota p _) := by rw [← ιH_eq hD]; rfl
  obtain ⟨b, hb⟩ := Ab.exists_hasEntriesInLattice (S := S) κ c'⁻¹.val
  obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1, r1⟩ := ha κ (m - b).toNat
  obtain ⟨U, u1, u2⟩ := smoothM _ _ sm
  let δ₂ : Dat lam (inc h) :=
    { P := δ₁.P * c.val
      Q := c⁻¹.val * δ₁.Q
      c := δ₁.c
      PQ := by rw [Matrix.mul_assoc, Units.mul_inv_cancel_left, δ₁.PQ]
      A0 := δ'.A0
      phi := by rw [Matrix.map_mul, δ₁.phi, Matrix.mul_assoc, Matrix.mul_assoc, e1, a1]
      sm := δ'.sm
      γ := c'⁻¹ * δ₁.γ
      M := δ₁.M
      lat := by
        rw [← δ₁.lat, ← ιH_eq hD, Matrix.map_mul, Units.val_mul, Matrix.mul_assoc]
        exact congrArg _ (Units.mul_inv_cancel_left c' _) }
  have g2 := galN_of_open_le g1 (g1.op.inter u1) (inf_le_left (b := U))
  have rc : ∀ g, rexp N g * c.val = c.val * rexp N' g := rexp_conj hX c eN g1.mon.nil
  refine ⟨δ₂, H₁ ⊓ U, ρ₁, rfl, fun i j => ?_,
    ⟨isMon_of_intertwining c sm (by rw [a1]; exact e1) eN g1.mon, g2.op, g2.hom, g2.one, g2.cont, fun g hg => ?_,
      fun g hg => fix_of_conj c eN (u2 g hg.2) (g1.fixN g hg.1), fun g hg => ?_, g2.fixE⟩, r1⟩
  · have : δ₂.γ.val - δ'.γ.val = c'⁻¹.val * (δ₁.γ.val - δ.γ.val) := by
      rw [← e2, ← hc, Matrix.mul_sub, Units.inv_mul_cancel_left]; rfl
    rw [this, ← mem_GD_natCast_iff_SmD hD]
    exact (hb.mul (S := S) fun i j => (mem_GD_natCast_iff_SmD hD _ _ _).2 (n1 i j)).mono le_rfl (by omega) i j
  · change _ * (δ₁.P * c.val).map _ = δ₁.P * c.val * _
    rw [Matrix.map_mul, ← Matrix.mul_assoc, g2.inv g hg, u2 g hg.2, Matrix.mul_assoc, rc,
      Matrix.mul_assoc]
  · have f1 : c'.val.map (gD _ g) = c'.val := by
      rw [hc]
      conv_rhs => rw [← u2 g hg.2]
      ext i j; exact (hD.iota_σ g _).symm
    have hγ : c'.val * δ₂.γ.val = δ₁.γ.val := Units.mul_inv_cancel_left c' _
    have hγg : c'.val * δ₂.γ.val.map (gD _ g) = δ₁.γ.val.map (gD _ g) := by
      rw [← hγ, Matrix.map_mul, f1]
    have hr : c'.val * (rexp N' g).map (iota p _) = (rexp N g).map (iota p _) * c'.val := by
      rw [hc, ← ιH_eq hD, ← Matrix.map_mul, ← Matrix.map_mul, rc]
    refine (Units.mul_right_inj c').1 ?_
    rw [← Matrix.mul_assoc, hr, Matrix.mul_assoc, hγg, g1.fixγ g hg.1, hγ]

theorem smallDeRham_add_closed {κ m : ℕ} {x y : BdRPlusWithCoefficients p A} (hx : IsSmallInDeRham p A κ m x) (hy : IsSmallInDeRham p A κ m y) : IsSmallInDeRham p A κ m (x + y) := by
  obtain ⟨r, d, rfl⟩ := hx
  obtain ⟨r', d', rfl⟩ := hy
  exact ⟨r + r', d + d', by rw [map_add]; ring⟩

theorem unit_fix {R : Type} [CommRing R] {f : R →+* R} (u : GL (Fin n) R) (hu : u.val.map f = u.val) :
    (u⁻¹).val.map f = (u⁻¹).val := by
  have k : (u⁻¹).val.map f * u.val = 1 := by
    conv_lhs => rw [← hu]
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero f) (map_one f)]
  calc _ = (u⁻¹).val.map f * (u.val * (u⁻¹).val) := by rw [Units.mul_inv, Matrix.mul_one]
    _ = (u⁻¹).val := by rw [← Matrix.mul_assoc, k, Matrix.one_mul]

theorem dat_basis (hE : FiniteDimensional ℚ_[p] E') (δ' : Dat lam (inc h)) (c : GL (Fin n) (BmaxPlusWithCoefficients p (OE E')))
    (sm : IsSmoothMatrix c.val) : ∃ δ : Dat lam (inc h), c.val * δ'.A0.val = δ.A0.val * c.val.map (fB _) ∧
      c.val.map (iota p _) * δ'.γ.val = δ.γ.val := by
  have B := PadicHodge.bas p
  have hA := (B.N.fin E' hE).1
  have hD := B.D _ hA
  let c' := Matrix.GeneralLinearGroup.map (ιH hD) c
  have hc : c'.val = c.val.map (iota p _) := by rw [← ιH_eq hD]; rfl
  let fc := Matrix.GeneralLinearGroup.map (fB (OE E')) c
  have hf : fc.val = c.val.map (fB _) := rfl
  have hfi : (fc⁻¹).val = (c⁻¹).val.map (fB _) := by rw [← map_inv]; rfl
  obtain ⟨U, u1, u2⟩ := smoothM _ _ sm
  obtain ⟨V, v1, v2⟩ := smoothM _ _ δ'.sm
  have fix : ∀ g ∈ U ⊓ V, (c * δ'.A0 * fc⁻¹).val.map (mσ (OE E') g).B = (c * δ'.A0 * fc⁻¹).val :=
    fun g hg => by
    have k : fc.val.map (mσ (OE E') g).B = fc.val := by
      rw [hf, Matrix.map_map]
      conv_rhs => rw [← u2 g hg.1]
      rw [Matrix.map_map]
      congr 1; funext y; exact σB_φB g y
    rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, u2 g hg.1, v2 g hg.2, unit_fix fc k]
  let δ : Dat lam (inc h) :=
    { P := δ'.P * (c⁻¹).val
      Q := c.val * δ'.Q
      c := δ'.c
      PQ := by rw [Matrix.mul_assoc, Units.inv_mul_cancel_left, δ'.PQ]
      A0 := c * δ'.A0 * fc⁻¹
      phi := by
        rw [Matrix.map_mul, δ'.phi, ← hfi, Units.val_mul, Units.val_mul]
        simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
      sm := fun i j => ⟨U ⊓ V, u1.inter v1, fun g hg => congrFun (congrFun (fix g hg) i) j⟩
      γ := c' * δ'.γ
      M := δ'.M
      lat := by
        rw [← ιH_eq hD, Matrix.map_mul, Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((c⁻¹).val.map _),
          show c'.val = c.val.map (ιH hD) from rfl, ← Matrix.map_mul, Units.inv_mul,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, ιH_eq hD, δ'.lat] }
  refine ⟨δ, ?_, ?_⟩
  · change c.val * δ'.A0.val = (c * δ'.A0 * fc⁻¹).val * c.val.map (fB _)
    rw [Units.val_mul, Units.val_mul, ← hf, Matrix.mul_assoc _ (fc⁻¹).val, Units.inv_mul, Matrix.mul_one]
  · change _ = (c' * δ'.γ).val
    rw [Units.val_mul, hc]

section
variable (hG : T.TwistedDatumGaloisAction p) (hR : T.MonodromyDatumPoints p) (hL : T.OrbitConnectedBasicLaws p) (hM : T.MonodromyTypeBasicLaws p) (hX : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p)
include hG hR hL hM hX hC

theorem isAttachedWithMonodromy_iff_of_close (hE : FiniteDimensional ℚ_[p] E') (δ : Dat lam (inc h)) {N J} (hN : IsMon δ N)
    (hJ : TyN J N) : ∃ κ μ : ℕ, ∀ (δ' : Dat lam (inc h)) ρ, δ'.A0 = δ.A0 →
      (∀ i j, IsSmallInDeRham p _ κ μ ((δ'.γ.val - δ.γ.val) i j)) → (IsAttachedWithMonodromy J δ N ρ ↔ IsAttachedWithMonodromy J δ' N ρ) := by
  have B := PadicHodge.bas p
  have hA := (B.N.fin E' hE).1
  have hD := B.D _ hA
  obtain ⟨κ₀, m₀, hi⟩ := interp B hG hX hC hM hR hL hE δ hN hJ
  have tr : ∀ (X Y : Dat lam (inc h)) ρ, X.A0 = δ.A0 → Y.A0 = δ.A0 →
      (∀ i j, IsSmallInDeRham p _ κ₀ m₀ ((X.γ.val - δ.γ.val) i j)) → (∀ i j, IsSmallInDeRham p _ κ₀ m₀ ((Y.γ.val - δ.γ.val) i j)) →
      IsAttachedWithMonodromy J X N ρ → IsAttachedWithMonodromy J Y N ρ := fun X Y ρ aX aY nX nY ha κ m => by
    obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1⟩ := approx B hG hA Y (isMon_congr aY hN) (max κ κ₀) (max m m₀)
    obtain ⟨δ₂, H₂, ρ₂, a2, n2, g2, r2⟩ := ha κ₀ m₀
    have c1 : ∀ i j, IsSmallInDeRham p _ κ₀ m₀ ((δ₁.γ.val - δ.γ.val) i j) := fun i j => by
      have e : (δ₁.γ.val - δ.γ.val) i j = (δ₁.γ.val - Y.γ.val) i j + (Y.γ.val - δ.γ.val) i j := by
        simp only [Matrix.sub_apply]; ring
      rw [e]
      exact smallDeRham_add_closed ((n1 i j).mono hD (le_max_right _ _) (le_max_right _ _)) (nY i j)
    have c2 : ∀ i j, IsSmallInDeRham p _ κ₀ m₀ ((δ₂.γ.val - δ.γ.val) i j) := fun i j => by
      have e : (δ₂.γ.val - δ.γ.val) i j = (δ₂.γ.val - X.γ.val) i j + (X.γ.val - δ.γ.val) i j := by
        simp only [Matrix.sub_apply]; ring
      rw [e]
      exact smallDeRham_add_closed (n2 i j) (nX i j)
    exact ⟨δ₁, H₁, ρ₁, a1, fun i j => (n1 i j).mono hD (le_max_left _ _) (le_max_left _ _), g1,
      r2.trans (hi _ _ _ _ _ _ (a2.trans aX) (a1.trans aY) c2 c1 g2 g1)⟩
  have z : ∀ i j, IsSmallInDeRham p _ κ₀ m₀ ((δ.γ.val - δ.γ.val) i j) := fun _ _ => ⟨0, 0, by simp⟩
  exact ⟨κ₀, m₀, fun δ' ρ a n => ⟨tr δ δ' ρ rfl a z n, tr δ' δ ρ a rfl n z⟩⟩
end
end AttachedNearbyDatum

open AttachedNearbyDatum in
theorem datBas : T.DatBas p := by
  intro E E' _ h n lam δ' c hE sm
  exact dat_basis hE δ' c sm

open AttachedNearbyDatum in
theorem attBas (hX : T.NilpotentExpLaws p) : T.AttachedBasisChange p := by
  intro E E' _ h n lam δ δ' N N' J ρ c hE sm e1 eN e2 _ _ ha
  exact isAttachedWithMonodromy_basis_change hX hE δ δ' c sm e1 eN e2 ha

open AttachedNearbyDatum in
theorem attNear (hG : T.TwistedDatumGaloisAction p) (hR : T.MonodromyDatumPoints p) (hL : T.OrbitConnectedBasicLaws p) (hM : T.MonodromyTypeBasicLaws p) (hX : T.NilpotentExpLaws p)
    (hC : T.LogCocycleLaws p) : T.AttachedCloseLattices p := by
  intro E E' _ h n lam δ N J hE hN hJ
  exact isAttachedWithMonodromy_iff_of_close hG hR hL hM hX hC hE δ hN hJ
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace CurveClosenessThreshold
open AttachedMonodromyNilpotent DatumOnCurveAndPoint GaloisMonodromyMonotone

section small
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem smallDeRham_mono {κ κ' m m' : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ' m' y) (h1 : κ ≤ κ') (h2 : m ≤ m') :
    IsSmallInDeRham p A κ m y := by
  obtain ⟨r, d, rfl⟩ := h
  refine ⟨(p : AinfWithCoefficients p A) ^ (m' - m) * r, xiD p A ^ (κ' - κ) * d, ?_⟩
  rw [map_mul, map_pow, map_natCast]
  conv_lhs => rw [show m' = m + (m' - m) by omega, show κ' = κ + (κ' - κ) by omega]
  ring

theorem smD_neg_of_smD {κ m : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) : IsSmallInDeRham p A κ m (-y) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨-r, -d, by rw [map_neg]; ring⟩

theorem cancel_phi {m : ℕ} (c : GL (Fin m) (BmaxPlusWithCoefficients p A)) {X Y : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)}
    (h : X * c.val.map (fB A) = Y * c.val.map (fB A)) : X = Y := by
  have k : c.val.map (fB A) * (c⁻¹ : GL (Fin m) (BmaxPlusWithCoefficients p A)).val.map (fB A) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  calc X = X * c.val.map (fB A) * (c⁻¹ : GL (Fin m) (BmaxPlusWithCoefficients p A)).val.map (fB A) := by
        rw [Matrix.mul_assoc, k, Matrix.mul_one]
    _ = Y := by rw [h, Matrix.mul_assoc, k, Matrix.mul_one]
end small

set_option maxHeartbeats 1000000 in
theorem curve_attached_of_close (hA : T.AttachedDatumLaws p) (hMo : T.MonodromyTypeBasicLaws p) (hL : T.AttachedSameLattice p) (hB : T.AttachedBasisChange p) (hD : T.DatBas p)
    (hN : T.AttachedCloseLattices p) {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] {m : ℕ} {lam : Sg E' → Fin m → ℕ}
    (cv : CurveOfData E' m lam) (J : Matrix (Fin m) (Fin m) ℤ) (Ah : GL (Fin m) (BmaxPlusWithCoefficients p (OE E')))
    (Nh : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E'))) (tNh : TyN J Nh) (δa : Dat lam (inc (le_refl E')))
    (ea : δa.A0 = Ah) (ma : IsMon δa Nh) (hc : IsSmoothMatrix cv.c.val)
    (hA0 : cv.c.val * cv.δ₀.A0.val = Ah.val.map (mx (inc (cv.S.le cv.S.x0))).B * cv.c.val.map (fB _))
    (hN0 : cv.c.val * cv.CurveMatrix.map (mx (cv.S.pt cv.S.x0)).B = Nh.map (mx (inc (cv.S.le cv.S.x0))).B * cv.c.val) :
    ∃ κ μ : ℕ, ∀ (δh : Dat lam (inc (le_refl E'))) (κ' μ' : ℕ), δh.A0 = Ah → IsMon δh Nh → κ ≤ κ' → μ ≤ μ' →
      cv.Close δh κ' μ' → ∀ ρ ρc : LRep p m,
      (IsAttachedWithMonodromy J δh Nh ρ → IsAttachedWithMonodromy J cv.δ₀ (cv.CurveMatrix.map (mx (cv.S.pt cv.S.x0)).B) ρ) ∧
      (IsAttachedWithMonodromy 0 δh 0 ρc → IsAttachedWithMonodromy 0 cv.δ₀ 0 ρc) := by
  classical
  have := cv.S.fin cv.S.x0
  obtain ⟨δs, e1, e2⟩ := hD E' (cv.S.fld cv.S.x0) (cv.S.le cv.S.x0) m lam cv.δ₀ cv.c inferInstance hc
  have eA : δs.A0.val = Ah.val.map (mx (inc (cv.S.le cv.S.x0))).B :=
    cancel_phi cv.c (by rw [← e1, hA0])
  have mS : IsMon δs (Nh.map (mx (inc (cv.S.le cv.S.x0))).B) :=
    hMo.map E' m lam (OE E') (OE (cv.S.fld cv.S.x0)) (inc (le_refl E')) (inc (cv.S.le cv.S.x0))
      (inc (cv.S.le cv.S.x0)) δa δs Nh (by rw [eA, ea]) ma
  have tS := hMo.tymap m _ _ (inc (cv.S.le cv.S.x0)) J Nh tNh
  obtain ⟨δ1, a1, g1, f1⟩ := hL E' _ (cv.S.le cv.S.x0) m lam δs _ J cv.u cv.u' inferInstance cv.hu mS tS
  obtain ⟨δ2, a2, g2, f2⟩ := hL E' _ (cv.S.le cv.S.x0) m lam δs 0 0 cv.u cv.u' inferInstance cv.hu
    (isMon_zero _) zero_hasType_zero
  have m1 : IsMon δ1 (Nh.map (mx (inc (cv.S.le cv.S.x0))).B) := isMon_congr a1 mS
  obtain ⟨κ1, μ1, n1⟩ := hN E' _ (cv.S.le cv.S.x0) m lam δ1 _ J inferInstance m1 tS
  obtain ⟨κ2, μ2, n2⟩ := hN E' _ (cv.S.le cv.S.x0) m lam δ2 0 0 inferInstance (isMon_zero _) zero_hasType_zero
  refine ⟨max κ1 κ2, max μ1 μ2, fun δh κ' μ' eh mh hk hm cl ρ ρc => ?_⟩
  obtain ⟨δx, ox⟩ := toPt (cv.S.le cv.S.x0) δh
  have eγ : δs.γ.val * cv.u.val = cv.c.val.map (iota p _) * cv.δ₀.γ.val * cv.u.val := by rw [← e2]
  have cl' : ∀ (δ' : Dat lam (inc (cv.S.le cv.S.x0))) κ₀ μ₀, κ₀ ≤ κ' → μ₀ ≤ μ' → δ'.γ = δs.γ * cv.u →
      ∀ i j, IsSmallInDeRham p _ κ₀ μ₀ ((δx.γ.val - δ'.γ.val) i j) := by
    intro δ' κ₀ μ₀ l1 l2 e i j
    have k := smD_neg_of_smD (smallDeRham_mono (cl i j) l1 l2)
    rw [e, Units.val_mul, eγ, ox.2.2]
    simp only [Matrix.sub_apply] at k ⊢
    rwa [neg_sub] at k
  have ex : δx.A0.val = Ah.val.map (mx (inc (cv.S.le cv.S.x0))).B := by rw [ox.2.1, eh]
  constructor
  · intro h
    have h1 := (hA.ext E' E' _ (le_refl E') (cv.S.le cv.S.x0) m lam δh δx Nh J inferInstance mh
      (tNh) ox ρ).1 h
    have h2 := (n1 δx ρ (Units.ext (by rw [ex, a1, eA]))
      (cl' δ1 κ1 μ1 ((le_max_left _ _).trans hk) ((le_max_left _ _).trans hm) g1)).2 h1
    have h3 := (f1 ρ).2 h2
    exact hB E' _ (cv.S.le cv.S.x0) m lam δs cv.δ₀ _ _ J ρ cv.c inferInstance hc e1 hN0 e2 mS tS h3
  · intro h
    have h1 := (hA.ext E' E' _ (le_refl E') (cv.S.le cv.S.x0) m lam δh δx 0 0 inferInstance
      (isMon_zero _) zero_hasType_zero ox ρc).1 h
    rw [Matrix.map_zero _ (map_zero _)] at h1
    have h2 := (n2 δx ρc (Units.ext (by rw [ex, a2, eA]))
      (cl' δ2 κ2 μ2 ((le_max_right _ _).trans hk) ((le_max_right _ _).trans hm) g2)).2 h1
    have h3 := (f2 ρc).2 h2
    exact hB E' _ (cv.S.le cv.S.x0) m lam δs cv.δ₀ 0 0 0 ρc cv.c inferInstance hc e1 (by simp) e2
      (isMon_zero _) zero_hasType_zero h3

end CurveClosenessThreshold
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace AttachedLatticeChain
open AttachedMonodromyNilpotent CopiesHodgeTateIntegral CrystallineCharacterDatum TripleTensorAttached DatumOnCurveAndPoint RestrictionCrystallineCopies AttachedDatumChainTwo GaloisMonodromyMonotone CurveClosenessThreshold
variable {n : ℕ}

theorem open_inf {H K : Subgroup (Γ p)} (h : IsOpen (H : Set (Γ p))) (k : IsOpen (K : Set (Γ p))) :
    IsOpen ((H ⊓ K : Subgroup (Γ p)) : Set (Γ p)) := h.inter k

theorem open_iInf {ι : Type} [Finite ι] (K : ι → Subgroup (Γ p)) (h : ∀ i, IsOpen (K i : Set (Γ p))) :
    IsOpen ((⨅ i, K i : Subgroup (Γ p)) : Set (Γ p)) := by
  rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite h

set_option maxHeartbeats 1000000 in
theorem exists_crystalline_attached_lattice (hRb : T.Reb p) (hA : T.AttachedDatumLaws p) (hR : T.OrbitConnectedBasicLaws p) (hMo : T.MonodromyTypeBasicLaws p) (hN : T.SemistableRepLaws p)
    {E E0 : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E0] (le : E ≤ E0)
    {lam : Sg E → Fin n → ℕ} (δ : Dat lam (inc (le_refl E))) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)))
    (J : Matrix (Fin n) (Fin n) ℤ) (r : LRep p n) (m : IsMon δ N) (t : TyN J N) (a : IsAttachedWithMonodromy J δ N r) :
    ∃ (δ0 : Dat (fun σ : Sg E0 => lam (σ.comp (IntermediateField.inclusion le))) (inc (le_refl E0)))
      (N0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E0))) (χ : Fin n → Γ p → (Qp p)ˣ) (K : Subgroup (Γ p)),
      IsMon δ0 N0 ∧ TyN J N0 ∧ IsAttachedWithMonodromy J δ0 N0 r ∧ IsAttachedWithMonodromy 0 δ0 0 (dgL χ) ∧ IsOpen (K : Set (Γ p)) ∧
      ∀ H' : Subgroup (Γ p), H' ≤ K → IsOpen (H' : Set (Γ p)) →
        Crys H' (dgL χ) ∧ IsIntegralRepOn H' (dgL χ) ∧ ∀ γ M, HasHT H' r γ M ↔ HasHT H' (dgL χ) γ M := by
  obtain ⟨δ0, -, -, f0⟩ := rebase hRb hA hMo le δ
  obtain ⟨a0, m0, t0⟩ := f0 N J r m t a
  obtain ⟨χ, Hχ, cχ, iχ, aχ⟩ := exists_crystalline_diagonal_attached hA hR (le_refl _) δ0
  obtain ⟨Hr, sr, -, -, htr⟩ := hA.real _ _ (le_refl _) n _ δ0 _ J r inferInstance t0 a0
  obtain ⟨Hr', sr', -, -, htr'⟩ := hA.real _ _ (le_refl _) n _ δ0 0 0 (dgL χ) inferInstance zero_hasType_zero aχ
  refine ⟨δ0, _, χ, Hχ ⊓ Hr ⊓ Hr', m0, t0, a0, aχ, (cχ.1.1.inter sr.1.1).inter sr'.1.1,
    fun H' le' o' => ⟨crysRes cχ (le'.trans (inf_le_left.trans inf_le_left)) o',
      integralRep_mono iχ (le'.trans (inf_le_left.trans inf_le_left)), fun γ M => hasHodgeTateWeights_iff_of_common
        (htRes hN sr (le'.trans (inf_le_left.trans inf_le_right)) o' (htr γ))
        (htRes hN sr' (le'.trans inf_le_right) o' (htr' γ)) M⟩⟩

set_option maxHeartbeats 1000000 in
theorem chainK (hRb : T.Reb p) (hA : T.AttachedDatumLaws p) (hR : T.OrbitConnectedBasicLaws p) (hT : T.DatumTensorProducts p) (hM : T.Move p)
    (hW : T.TwoFactorSwap p) (hMo : T.MonodromyTypeBasicLaws p) {E0 E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E0] [FiniteDimensional ℚ_[p] E']
    (le : E0 ≤ E') {lr : Sg E0 → Fin n → ℕ} (δ0 : Dat lr (inc (le_refl E0)))
    (N0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E0))) (J : Matrix (Fin n) (Fin n) ℤ) (nJ : IsNilpotent J)
    (m0 : IsMon δ0 N0) (t0 : TyN J N0) {lam : Sg E' → Fin n → ℕ} (cv : CurveOfData E' n lam)
    (mC : IsMon cv.δ cv.CurveMatrix) (tC : TyN J cv.CurveMatrix) (o₀ : Over (cv.S.pt cv.S.x0) cv.δ cv.δ₀)
    (iso : IsSmoothlyIsomorphicPhiN (cv.δ.A0.val.map (mx (cv.S.pt cv.S.x1)).B) (cv.CurveMatrix.map (mx (cv.S.pt cv.S.x1)).B)
      (cv.k • δ0.A0.val.map (mx (inc (le.trans (cv.S.le cv.S.x1)))).B)
      (N0.map (mx (inc (le.trans (cv.S.le cv.S.x1)))).B))
    (r C : LRep p n) (χ c : Fin n → Γ p → (Qp p)ˣ) (ar : IsAttachedWithMonodromy J δ0 N0 r) (aχ : IsAttachedWithMonodromy 0 δ0 0 (dgL χ))
    (ac0 : IsAttachedWithMonodromy 0 cv.δ₀ 0 (dgL c)) (aC0 : IsAttachedWithMonodromy J cv.δ₀ (cv.CurveMatrix.map (mx (cv.S.pt cv.S.x0)).B) C)
    (τ τ' : LRep p (n * n)) (i1 : IsTensorOn Set.univ r (dgL c) τ) (i2 : IsTensorOn Set.univ (dgL χ) C τ') :
    OrbitConnected (reindexedKronecker₂ J (1 : Matrix (Fin n) (Fin n) ℤ)) τ τ' := by
  obtain ⟨δr, er, -, fr⟩ := rebase hRb hA hMo le δ0
  obtain ⟨ar', mr', tr'⟩ := fr N0 J r m0 t0 ar
  have aχ' : IsAttachedWithMonodromy 0 δr 0 (dgL χ) := by
    have k := (fr 0 0 (dgL χ) (isMon_zero _) zero_hasType_zero aχ).1
    rwa [Matrix.map_zero _ (map_zero _)] at k
  refine chain2 hA hR hT hM hW hMo cv.S δr cv.δ cv.δ₀ _ cv.CurveMatrix J nJ mr' mC tr' tC o₀ cv.k ?_ r C χ c ar' aχ'
    ac0 aC0 τ τ' i1 i2
  rw [er, matrix_map_periodRing_comp, matrix_map_periodRing_comp]
  exact iso

set_option maxHeartbeats 1000000 in
theorem goodG (hA : T.AttachedDatumLaws p) (hR : T.OrbitConnectedBasicLaws p) (hN : T.SemistableRepLaws p) {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E']
    {m G : ℕ} {lam : Sg E' → Fin m → ℕ}
    (hlam : ∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun i : Fin m => i.val * G)
    (J : Matrix (Fin m) (Fin m) ℤ) (Nh : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E'))) (tNh : TyN J Nh)
    (δh : Dat lam (inc (le_refl E'))) (F : ℕ) [NeZero F] (ε : ZMod F → AinfWithCoefficients p (OE E'))
    (α : ZMod F → Fin m → OE E') (ν : ZMod F → Matrix (Fin m) (Fin m) (OE E'))
    (cs : Sg E' → ∀ i : ℕ, i ≤ m → FinSubsetsOfCard m i) (blk lev : Fin m → ℕ) (β : ℕ → Qp p)
    (gsd : GenericSemistableDatum lam δh Nh F ε α ν cs)
    (hcs : ∀ σ i hi, ∀ l ∈ (cs σ i hi).1, ∀ l' ∉ (cs σ i hi).1, lam σ l < lam σ l')
    (Hg : Subgroup (Γ p)) (ρ₀ : Γ p → GL (Fin m) (OE E')) (gal : GalN δh Nh Hg ρ₀)
    (hα : ∀ l, ((∏ ψ, α ψ l : OE E') : Qp p) = β (blk l) * (p : Qp p) ^ (F * lev l)) (hβ : ∀ a, β a ≠ 0)
    (hind : ∀ (e : ℕ →₀ ℤ) (k : ℕ) (j : ℤ), 0 < k → ∏ a ∈ e.support, β a ^ (e a * k) = (p : Qp p) ^ j → e = 0)
    (hν : ∀ a b, ν 0 a b ≠ 0 ↔ blk a = blk b ∧ lev a + 1 = lev b)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (hmono : Monotone blk)
    (H' : Subgroup (Γ p)) (oH' : IsOpen (H' : Set (Γ p))) :
    ∃ (H'' : Subgroup (Γ p)) (c : Fin m → Γ p → (Qp p)ˣ), H'' ≤ H' ∧ Crys H'' (dgL c) ∧ IsIntegralRepOn H'' (dgL c) ∧
      (∀ γ, HasHT H'' (dgL c) γ (Finset.univ.val.map fun i : Fin m => ((i.val * G : ℕ) : ℤ))) ∧
      IsRealisedByMonodromyDatum H'' (toL ρ₀) J G ∧ IsAttachedWithMonodromy J δh Nh (toL ρ₀) ∧ IsAttachedWithMonodromy 0 δh 0 (dgL c) := by
  classical
  have aC : IsAttachedWithMonodromy J δh Nh (toL ρ₀) := hA.gal E' E' (le_refl E') m lam δh Nh J Hg ρ₀ gal
  obtain ⟨HC, sC, ⟨rr, hrr⟩, iC, -⟩ := hA.real E' E' (le_refl E') m lam δh Nh J _ inferInstance tNh aC
  obtain ⟨c, Hc, cc, ic, ac⟩ := exists_crystalline_diagonal_attached hA hR (le_refl E') δh
  obtain ⟨Hc2, sc2, -, -, htc⟩ := hA.real _ _ (le_refl _) m _ δh 0 0 (dgL c) inferInstance zero_hasType_zero ac
  choose Kε oKε hKε using gsd.eps.sm
  let H'' : Subgroup (Γ p) := H' ⊓ Hg ⊓ HC ⊓ Hc ⊓ Hc2 ⊓ ⨅ ψ, Kε ψ
  have o'' : IsOpen (H'' : Set (Γ p)) :=
    open_inf (open_inf (open_inf (open_inf (open_inf oH' gal.op) sC.1.1) cc.1.1) sc2.1.1) (open_iInf Kε oKε)
  have l1 : H'' ≤ H' :=
    inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  have lg : H'' ≤ Hg :=
    inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  have lC : H'' ≤ HC := inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have lc : H'' ≤ Hc := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have lc2 : H'' ≤ Hc2 := inf_le_left.trans inf_le_right
  have lε : ∀ ψ, H'' ≤ Kε ψ := fun ψ => inf_le_right.trans (iInf_le _ ψ)
  have hL := PadicHodge.local_admissibility_laws (p := p)
  have e := hL.res m HC H'' (toL ρ₀) (toL ρ₀) 1 1 o'' (fun g hg => by simpa using lC hg) (fun g _ => by simp)
  refine ⟨H'', c, l1, crysRes cc lc o'', integralRep_mono ic lc, fun γ => ?_, ⟨e.2.1 sC, integralRep_mono iC lC,
    ⟨_, e.2.2.2.2 rr _ hrr⟩, E', inferInstance, lam, δh, Nh, F, inferInstance, ε, α, ν, cs, blk, lev, β, gsd,
    tNh, aC, fun g hg ψ => hKε ψ g (lε ψ hg), hlam, hcs, ⟨ρ₀, galN_of_open_le gal o'' lg, fun g _ => rfl⟩, hα, hβ,
    hind, hν, hlev, hmono⟩, aC, ac⟩
  have k := htRes hN sc2 lc2 o'' (htc γ)
  have e2 := congrArg (Multiset.map (fun k : ℕ => (k : ℤ))) (hlam ((γ⁻¹ : Γ p).toAlgHom.comp E'.val))
  simp only [Multiset.map_map, Function.comp_def] at e2
  rw [e2] at k
  exact k

end AttachedLatticeChain
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace CrystallineBasePoint
open AttachedMonodromyNilpotent CurveClosenessThreshold AttachedLatticeChain

variable (p) in
def BaseCaseBoundedWeights : Prop := ∀ (ι : Type) [Fintype ι] (n h : ℕ) (H : Subgroup (Γ p)) (r : ι → LRep p n)
  (J : Matrix (Fin n) (Fin n) ℤ), IsOpen (H : Set (Γ p)) → 0 < n → IsNilpotent J →
  (∀ k, SWt H (r k) (Set.Icc 0 h) ∧ IsIntegralRepOn H (r k) ∧ TyL J H (r k)) →
  ∃ (H' : Subgroup (Γ p)) (χ : ι → Fin n → Γ p → (Qp p)ˣ) (G₀ : ℕ), H' ≤ H ∧
    (∀ k, Crys H' (dgL (χ k)) ∧ IsIntegralRepOn H' (dgL (χ k)) ∧ ∀ γ M, HasHT H' (r k) γ M ↔ HasHT H' (dgL (χ k)) γ M) ∧
    ∀ G ≥ G₀, Even G → ∃ (H'' : Subgroup (Γ p)) (c : Fin n → Γ p → (Qp p)ˣ) (C : LRep p n)
      (J' : Matrix (Fin n) (Fin n) ℤ), H'' ≤ H' ∧ Crys H'' (dgL c) ∧ IsIntegralRepOn H'' (dgL c) ∧
      (∀ γ, HasHT H'' (dgL c) γ (Finset.univ.val.map fun i : Fin n => ((i.val * G : ℕ) : ℤ))) ∧
      IsRealisedByMonodromyDatum H'' C J' G ∧ (∀ i, rkJ J' i = rkJ J i) ∧
      ∀ k (τ τ' : LRep p (n * n)), IsTensorOn Set.univ (r k) (dgL c) τ → IsTensorOn Set.univ (dgL (χ k)) C τ' →
        OrbitConnected (reindexedKronecker₂ J 1) τ τ'

set_option maxHeartbeats 4000000 in
theorem baseCaseBoundedWeights_of_laws (hS : T.StartN p) (hRb : T.Reb p) (hA : T.AttachedDatumLaws p) (hT : T.DatumTensorProducts p) (hM : T.Move p)
    (hW : T.TwoFactorSwap p) (hTri : T.ExistsCommonModuleCurves p) (hMo : T.MonodromyTypeBasicLaws p) (hR : T.OrbitConnectedBasicLaws p) (hN : T.SemistableRepLaws p)
    (hB : T.AttachedBasisChange p) (hL : T.AttachedSameLattice p) (hD : T.DatBas p) (hNr : T.AttachedCloseLattices p) : BaseCaseBoundedWeights p := by
  intro ι _ n h H r J oH hn nJ w
  classical
  choose E fE lam δ N hm ht ha using fun k => hS n h H (r k) J (w k).1 (w k).2.1 (w k).2.2
  have := fE
  have : FiniteDimensional ℚ_[p] (⨆ k, E k : PadicCoeffField p) := IntermediateField.finiteDimensional_iSup_of_finite
  choose δ0 N0 χ K m0 t0 a0 aχ oK hK using fun k =>
    exists_crystalline_attached_lattice hRb hA hR hMo hN (le_iSup E k) (δ k) (N k) J (r k) (hm k) (ht k) (ha k)
  obtain ⟨E', _, le, G₀, hG⟩ := hTri (⨆ k, E k) n J ι (fun k => (δ0 k).A0) N0 hn nJ (fun k => (δ0 k).sm)
    (fun k => (m0 k).sm) (fun k => (m0 k).rel) t0
  let H' : Subgroup (Γ p) := H ⊓ ⨅ k, K k
  have oH' : IsOpen (H' : Set (Γ p)) := open_inf oH (open_iInf K oK)
  refine ⟨H', χ, G₀, inf_le_left, fun k => hK k H' (inf_le_right.trans (iInf_le _ k)) oH',
    fun G hGe hev => ?_⟩
  obtain ⟨lamC, Ah, Nh, hlam, tNh, cv, hcv, hub⟩ := hG G hGe hev
  obtain ⟨δa, _, _, _, _, _, _, _, _, _, ea, gsa, -⟩ := hub 0 0
  choose κs μs hκ using fun s => curve_attached_of_close hA hMo hL hB hD hNr (cv s) J Ah Nh tNh δa ea gsa.ismon
    (hcv s).2.2.2.1 (hcv s).2.2.2.2.1 (hcv s).2.2.2.2.2.1
  obtain ⟨δh, F, _, ε, α, ν, cs, blk, lev, β, eh, gsd, hcs, ⟨Hg, ρ₀, gal⟩, hα, hβ, hind, hν, hlev, hmono, hcl⟩ :=
    hub (Finset.univ.sup κs) (Finset.univ.sup μs)
  obtain ⟨H'', c, l1, cc, ic, htc, gC, aC, ac⟩ := goodG hA hR hN hlam J Nh tNh δh F ε α ν cs blk lev β gsd hcs
    Hg ρ₀ gal hα hβ hind hν hlev hmono H' oH'
  refine ⟨H'', c, toL ρ₀, J, l1, cc, ic, htc, gC, fun i => rfl, fun s τ τ' i1 i2 => ?_⟩
  have tr := hκ s δh _ _ eh gsd.ismon (Finset.le_sup (Finset.mem_univ s)) (Finset.le_sup (Finset.mem_univ s))
    (hcl s) (toL ρ₀) (dgL c)
  exact chainK hRb hA hR hT hM hW hMo le (δ0 s) (N0 s) J nJ (m0 s) (t0 s) (cv s) (hcv s).1 (hcv s).2.1
    (hcv s).2.2.1 (hcv s).2.2.2.2.2.2 (r s) (toL ρ₀) (χ s) c (a0 s) (aχ s) (tr.2 ac) (tr.1 aC) τ τ' i1 i2

end CrystallineBasePoint
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open CyclotomicTwistWeightBound CrystallineBasePoint in
set_option maxHeartbeats 2000000 in
theorem baseL3_of (hS : T.StartN p) (hRb : T.Reb p) (hA : T.AttachedDatumLaws p) (hT : T.DatumTensorProducts p) (hM : T.Move p)
    (hW : T.TwoFactorSwap p) (hTri : T.ExistsCommonModuleCurves p) (hMo : T.MonodromyTypeBasicLaws p) (hR : T.OrbitConnectedBasicLaws p) (hR2 : T.OrbitConnectedTensorTwistLaws p) (_hWD : T.WeilDeligneLaws p)
    (hN : T.SemistableRepLaws p) (hB : T.AttachedBasisChange p) (hL : T.AttachedSameLattice p) (hD : T.DatBas p) (hNr : T.AttachedCloseLattices p) :
    T.BaseL3 p := by
  intro ι _ n H r J hn nJ oH w
  classical
  have hLw := PadicHodge.local_admissibility_laws (p := p)
  choose cb hcb using fun k => exists_hodgeTateWeight_bound hLw (hN.dR _ _ _ (w k).1)
  have hC : ∀ k, cb k ≤ Finset.univ.sup cb := fun k => Finset.le_sup (Finset.mem_univ k)
  obtain ⟨H', χ0, G₀, hH, k1, k2⟩ := baseCaseBoundedWeights_of_laws hS hRb hA hT hM hW hTri hMo hR hN hB hL hD hNr ι n
    (2 * Finset.univ.sup cb) H (fun k => twL (-((Finset.univ.sup cb : ℕ) : ℤ)) (r k)) J oH hn nJ
    (fun k => ⟨swt hLw (hC k) (hcb k) (w k).1, (w k).2.1.tw _, hR2.tyw _ _ _ _ _ (w k).2.2⟩)
  refine ⟨H', fun k l g => epsL g ^ ((Finset.univ.sup cb : ℕ) : ℤ) * χ0 k l g, G₀, hH, fun k => ?_,
    fun G hG hE => ?_⟩
  · beta_reduce
    have eχ := tateTwist_diagonal ((Finset.univ.sup cb : ℕ) : ℤ) (χ0 k)
    obtain ⟨a1, a2, a3⟩ := k1 k
    refine ⟨?_, ?_, fun γ M => ?_⟩
    · rw [← eχ]; exact (hLw.twist n H' _ _ _ fun g _ => tateTwist_val _ _ g).1 a1
    · rw [← eχ]; exact a2.tw _
    · rw [← eχ]
      have := ht_iff hLw ((Finset.univ.sup cb : ℕ) : ℤ) a3 γ M
      rwa [cyclotomicTwist_neg_cancel] at this
  · obtain ⟨H'', c, C, J', l1, l2, l3, l4, l5, l6, l7⟩ := k2 G hG hE
    refine ⟨H'', c, C, J', l1, l2, l3, l4, l5, l6, fun k τ τ' m1 m2 => ?_⟩
    beta_reduce at m2
    have q := l7 k (twL (-((Finset.univ.sup cb : ℕ) : ℤ)) τ) (twL (-((Finset.univ.sup cb : ℕ) : ℤ)) τ')
      (isTensorOn_cyclotomicTwist_left _ m1) ?_
    · have := hR2.tw _ _ _ _ ((Finset.univ.sup cb : ℕ) : ℤ) q
      simp only [cyclotomicTwist_neg_cancel] at this
      exact this
    · have := isTensorOn_cyclotomicTwist_left (-((Finset.univ.sup cb : ℕ) : ℤ)) m2
      rwa [← tateTwist_diagonal, cyclotomicTwist_add, neg_add_cancel, cyclotomicTwist_zero₂] at this
end
end SemistableCompatibility
end
