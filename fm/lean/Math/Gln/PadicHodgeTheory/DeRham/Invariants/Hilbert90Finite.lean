import Gln.PadicHodgeTheory.DeRham.Tilt.CyclotomicGaloisGroup
import Gln.PadicHodgeTheory.DeRham.RobbaRings.Action
import Gln.PadicHodgeTheory.DeRham.TateSen.Matrices

noncomputable section

namespace DeRhamLocal.HilbertAux

open Filter Topology

theorem sum_out_mul {H M : Type} [Group H] [AddCommMonoid M] {J : Subgroup H} [Fintype (H ⧸ J)]
    (G : H → M) (inv : ∀ g, ∀ u ∈ J, G (g * u) = G g) (h : H) :
    ∑ q : H ⧸ J, G (h * q.out) = ∑ q : H ⧸ J, G q.out := by
  refine Fintype.sum_equiv (MulAction.toPerm h) _ _ fun q => ?_
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul J (h * q.out)
  have e : (MulAction.toPerm h q : H ⧸ J) = QuotientGroup.mk (h * q.out) := by
    rw [MulAction.toPerm_apply]
    exact (MulAction.Quotient.mk_smul_out J h q).symm
  rw [e, hu, inv _ _ u.2]

theorem exists_det_ne_zero {H R d : Type} [Group H] [CommRing R] [IsDomain R] [MulSemiringAction H R]
    [Fintype d] [DecidableEq d] (J : Subgroup H) [J.FiniteIndex]
    (faithful : ∀ g : H, (∀ x : R, (∀ u ∈ J, u • x = x) → g • x = x) → g ∈ J)
    (σ : H →* Matrix d d R) (triv : ∀ u ∈ J, σ u = 1) (fix : ∀ (h g : H) i j, h • σ g i j = σ g i j) :
    ∃ P : Matrix d d R, P.det ≠ 0 ∧ ∀ h : H, P.map (h • ·) * σ h⁻¹ = P := by
  classical
  let : Fintype (H ⧸ J) := Fintype.ofFinite _
  let K := FractionRing R
  let S : Submonoid R :=
    { carrier := {x | ∀ u ∈ J, u • x = x}
      one_mem' := fun u _ => smul_one u
      mul_mem' := fun {x y} hx hy u hu => by rw [smul_mul', hx u hu, hy u hu] }
  let v : S × d → d → R := fun a j => ∑ q : H ⧸ J, q.out • (a.1 : R) * σ q.out⁻¹ a.2 j
  have hv : ∀ (h : H) a j, ∑ k, h • v a k * σ h⁻¹ k j = v a j := by
    intro h a j
    have := sum_out_mul (J := J) (fun g => g • (a.1 : R) * σ g⁻¹ a.2 j) (fun g u hu => by
      simp only [mul_inv_rev, map_mul, triv _ (J.inv_mem hu), one_mul, mul_smul, a.1.2 u hu]) h
    refine Eq.trans ?_ this
    simp only [v, Finset.smul_sum, Finset.sum_mul, smul_mul', fix, mul_inv_rev, map_mul, Matrix.mul_apply,
      Finset.mul_sum, mul_smul, mul_assoc]
    exact Finset.sum_comm
  let χ : H ⧸ J → S →* K := fun q =>
    ((algebraMap R K).toMonoidHom.comp (MulSemiringAction.toRingHom H R q.out).toMonoidHom).comp S.subtype
  have inj : Function.Injective χ := by
    intro q q' e
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 (faithful _ fun x hx => ?_)
    have : q.out • x = q'.out • x := IsFractionRing.injective R K (DFunLike.congr_fun e ⟨x, hx⟩)
    rw [mul_smul, ← this, inv_smul_smul]
  have li := (linearIndependent_monoidHom S K).comp χ inj
  let w : S × d → d → K := fun a j => algebraMap R K (v a j)
  have top : Submodule.span K (Set.range w) = ⊤ := by
    by_contra ne
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
    refine f0 ((Pi.basisFun K d).ext fun i => ?_)
    have := Fintype.linearIndependent_iff.1 li (fun q => f fun j => algebraMap R K (σ q.out⁻¹ i j)) (by
      funext a
      have z : f (w (a, i)) = 0 := hf (Submodule.subset_span ⟨_, rfl⟩)
      have e : w (a, i) = ∑ q : H ⧸ J, χ q a • fun j => algebraMap R K (σ q.out⁻¹ i j) := by
        funext j
        simp [w, v, χ, Algebra.smul_def]
      rw [e, map_sum] at z
      simpa [mul_comm] using z) (QuotientGroup.mk 1)
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul J (1 : H)
    simp only [hu, one_mul, triv _ (J.inv_mem u.2)] at this
    rw [LinearMap.zero_apply, ← this]
    congr 1
    funext j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  obtain ⟨κ, a, -, sp, ind⟩ := exists_linearIndependent' K w
  let e : d ≃ κ := (Pi.basisFun K d).indexEquiv (Module.Basis.mk ind (by rw [sp, top]))
  refine ⟨Matrix.of fun i => v (a (e i)), fun z => ?_, fun h => ?_⟩
  · have u : IsUnit ((algebraMap R K).mapMatrix (Matrix.of fun i => v (a (e i)))) :=
      Matrix.linearIndependent_rows_iff_isUnit.1 (ind.comp e e.injective)
    have := (Matrix.isUnit_iff_isUnit_det _).1 u
    rw [← RingHom.map_det, z, map_zero] at this
    exact not_isUnit_zero this
  · ext i j
    simpa [Matrix.mul_apply] using hv h _ j

variable {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]

theorem map_castHom (e : Flat p →+* Flat p) (x : ZMod p) :
    e (ZMod.castHom (dvd_refl p) (Flat p) x) = ZMod.castHom (dvd_refl p) (Flat p) x :=
  DFunLike.congr_fun (RingHom.ext_zmod (e.comp (ZMod.castHom (dvd_refl p) (Flat p))) _) x

theorem exists_lt_tiltNorm_root₂ {x : Flat p} (ne : x ≠ 0) {c : ℝ} (lt : c < 1) : ∃ n, c < nrm (rt n x) := by
  have pos : 0 < nrm x := (nrm_nonneg x).lt_of_ne' fun z => ne (nrm_eq_zero.1 z)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos lt
  refine ⟨n, lt_of_not_ge fun le => hn.not_ge ?_⟩
  calc nrm x = nrm (rt n x) ^ p ^ n := by rw [← nrm_pow, root_pow₂]
    _ ≤ nrm (rt n x) ^ n := pow_le_pow_of_le_one (nrm_nonneg _) (nrm_le_one _)
        (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    _ ≤ c ^ n := pow_le_pow_left₀ (nrm_nonneg _) le n

theorem basis_mod {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} (cont : ∀ i j, Continuous fun g => ρ g i j) {c : ℝ}
    (lt : c < 1) : ∃ P : Matrix d d (Flat p), c < nrm P.det ∧
    ∀ h ∈ (chi p).ker, P.map (h • ·) *
      (ρ h⁻¹).map ((ZMod.castHom (dvd_refl p) (Flat p)).comp PadicInt.toZMod) = P := by
  set φ := (ZMod.castHom (dvd_refl p) (Flat p)).comp PadicInt.toZMod with hφ
  have hU : {g : PadicAbsoluteGaloisGroup₃ p | ∀ i j, ‖ρ g i j - ρ 1 i j‖ < 1} ∈ 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    exact (isOpen_lt ((cont i j).sub continuous_const).norm continuous_const).mem_nhds (by simp)
  obtain ⟨l, hl, -⟩ := exists_level hU ∅ (by simp)
  have := l.finiteIndex
  obtain ⟨P, ne, hP⟩ := exists_det_ne_zero l.J l.faithful
    ((φ.mapMatrix.toMonoidHom.comp ρ).comp (chi p).ker.subtype) (fun u hu => by
      have : φ.mapMatrix (ρ u) = φ.mapMatrix (ρ 1) := by
        ext i j : 2
        have m : ρ u i j - ρ 1 i j ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
          rw [PadicInt.ker_toZMod]
          exact PadicInt.mem_nonunits.2 (hl u hu i j)
        rw [RingHom.sub_mem_ker_iff] at m
        exact congrArg (ZMod.castHom (dvd_refl p) (Flat p)) m
      rw [map_one, map_one] at this
      exact this) (fun h g i j => map_castHom (flatMap (h : PadicAbsoluteGaloisGroup₃ p)) _)
  obtain ⟨n, hn⟩ := exists_lt_tiltNorm_root₂ ne lt
  refine ⟨(rt n).mapMatrix P, by rwa [← RingHom.map_det], fun h hh => ?_⟩
  have := congrArg (rt n).mapMatrix (hP ⟨h, hh⟩)
  rw [map_mul] at this
  refine Eq.trans ?_ this
  congr 1
  · ext i j : 2
    exact map_root₂ (flatMap h) n _
  · ext i j : 2
    exact (map_castHom (rt n) _).symm

end DeRhamLocal.HilbertAux
