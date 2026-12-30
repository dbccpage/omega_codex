import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Frame
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.DeRhamCoefficients
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.CrystallineReading
import Gln.Reciprocity.FontaineMazur.Local.Periods.FrobeniusBound

open PeriodRingTheory Filter Topology Matrix FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters.AtEll

variable {ℓ j w : ℕ} [Fact ℓ.Prime] {Ω n : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Fintype n] [DecidableEq n]
  {ρ : Gal(Ω/ℚ) →* Matrix n n (PadicAlgCl ℓ)} {bad : Finset ℕ} {e : Ω →+* PadicAlgCl ℓ} {g : GalK ℚ_[ℓ]}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

namespace Bound

open Periods (Bmax restrict IsBounded)
open Periods.Range (chi)

variable {α : PadicAlgCl ℓ} {f N : ℕ} {m : Type} {Z : Matrix n m (PeriodRing ℓ)}

theorem isArithmetic_kron (ar : IsArithmetic bad ⊤ w fun g => (ρ g).trace) {H : Subgroup Gal(Ω/ℚ)} [Fintype (Gal(Ω/ℚ) ⧸ H)]
    [DecidableEq (Gal(Ω/ℚ) ⧸ H)] (isOpen : IsOpen (H : Set Gal(Ω/ℚ))) :
    ∃ bad, IsArithmetic bad ⊤ w (Science.ChevalleyTensorSemisimple.ofMatrix (kron (perm ℓ H) ρ)).character := by
  classical
  obtain ⟨bad', inertia, sub⟩ := ((eventually_inertiaOutside_le isOpen).and (eventually_ge_atTop bad)).exists
  refine ⟨bad', ?_⟩
  convert ((ar.mono sub).restrict le_top isOpen inertia).induce
  refine funext fun γ => (Matrix.trace_toLin'_eq (kron (perm ℓ H) ρ γ)).trans ?_
  rw [kron_apply, trace_kronecker, ind, finsum_eq_sum_of_fintype, trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => (boole_mul ..).trans (if_congr ?_ (ar.isTrace.conj x.out trivial γ).symm rfl)
  rw [SetLike.mem_coe, mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm, ← smul_eq_mul, MulAction.Quotient.mk_smul_out]

theorem of_form (h : IsAdmissible ρ) (ar : IsArithmetic bad ⊤ w fun g => (ρ g).trace) (D : (n → 𝕜) →ₗ[ℚ_[ℓ]] Bmax ℓ) (pos : 0 < f)
    {x} (ne : D x ≠ 0) (galois : ∀ᶠ g : GalK ℚ_[ℓ] in 𝓝 1, ∀ x, g • D x = chi g ^ (N + w) • D (ρ (restrict e g) *ᵥ x))
    (eigen : ∀ x, fr^[f] (D x) = D (α • x)) : IsBounded ((ℓ ^ (w + 2 * N)) ^ f) α := by
  classical
  rw [((continuous_restrict e).isClosedEmbedding (restrict_injective e)).isInducing.nhds_eq_comap, map_one, eventually_comap] at galois
  obtain ⟨O, near, isOpen, one⟩ := eventually_nhds_iff.1 galois
  obtain ⟨⟨⟨H, hH⟩, _⟩, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  have := H.quotient_finite_of_isOpen hH
  let := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ H)
  have := (H.comap (restrict e)).quotient_finite_of_isOpen (hH.preimage (continuous_restrict e))
  have : (H.comap (restrict e)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨o, keeps⟩ : ∃ o : Gal(Ω/ℚ) ⧸ H, ∀ γ : Gal(Ω/ℚ), γ⁻¹ • o = o ↔ γ ∈ H :=
    ⟨(1 : Gal(Ω/ℚ)), fun γ => QuotientGroup.eq.trans (by simp)⟩
  let R := Science.ChevalleyTensorSemisimple.ofMatrix (kron (perm ℓ H) ρ)
  obtain ⟨D', eq⟩ : ∃ D' : ((Gal(Ω/ℚ) ⧸ H) × n → 𝕜) →ₗ[ℚ_[ℓ]] Bmax ℓ, ∀ y, D' y = D fun a => y (o, a) :=
    ⟨D ∘ₗ .funLeft ℚ_[ℓ] 𝕜 (o, ·), fun _ => rfl⟩
  have moved γ y : D' (R γ y) = D (ρ γ *ᵥ fun a => y (γ⁻¹ • o, a)) := (eq _).trans <| congrArg D <| funext fun a => by
    change (kron (perm ℓ H) ρ γ *ᵥ y) (o, a) = _
    simp [mulVec, dotProduct, Fintype.sum_prod_type, smul_eq_iff_eq_inv_smul γ]
  obtain ⟨D'', period⟩ := Periods.exists_isFrobeniusEigenperiod e (ρ := R) (M := N + w) (f := f) (α := α) (H.comap (restrict e)) D'
    (fun g m y => by rw [moved, (keeps _).2 m, eq]; exact near _ (sub m) g rfl _) (fun y => by rw [eq, eq]; exact eigen _)
    (x := fun z => if z.1 = o then x z.2 else 0) (by simpa only [eq, if_true] using ne) fun g m => by
      simp only [moved, if_neg (mt (keeps _).1 m)]
      exact (congrArg D (mulVec_zero _)).trans D.map_zero
  exact period.isBounded pos (isArithmetic_kron ar hH).choose_spec fun φ y =>
    mem_deRhamAlgClosure (((isAdmissible_perm ℓ hH).kron h).form (φ ∘ₗ LinearMap.applyₗ y ∘ₗ toLin'.toLinearMap))

theorem of_frobenius (h : IsAdmissible ρ) (ar : IsArithmetic bad ⊤ w fun g => (ρ g).trace) (ne : Z ≠ 0)
    (fixes : ∀ᶠ g in 𝓝 1, Fixes (ρ.comp (restrict e)) g Z) (flat : Z.map (der ℓ) = 0) (pos : 0 < f)
    (eigen : Z.map (weil f 1) = α • Z) : ∃ N : ℕ, IsBounded ((ℓ ^ (w + 2 * N)) ^ f) (((ℓ : 𝕜) ^ f) ^ N * α) := by
  obtain ⟨a, c, ne⟩ : ∃ a c, Z a c ≠ 0 := by simpa [← Matrix.ext_iff] using ne
  obtain ⟨N, mem⟩ := (eventually_all.2 fun a => eventually_mem_entire (z := Z a c) (congrFun₂ flat a c)).exists
  obtain ⟨l, hl⟩ := not_forall.1 (mt (eq_zero_of_readMax (mem a)) (mt (isUnit_tt.pow N).mul_right_eq_zero.1 ne))
  obtain ⟨S, hS⟩ : ∃ S : (n → 𝕜) →ₗ[𝕜] 𝔹, ∀ x, S x = ∑ a, x a • (tt ℓ ^ N * Z a c) :=
    ⟨Fintype.linearCombination 𝕜 fun a => tt ℓ ^ N * Z a c, fun _ => rfl⟩
  have ent x : S x ∈ entire ℓ := hS x ▸ sum_mem fun a _ => Submodule.smul_mem _ _ (mem a)
  have moves {i g} {X : Matrix n n 𝕜} (eq : Z.map (weil i g) = up X * Z) x : weil i g (S x) = ((ℓ : 𝕜) ^ i * cyc g) ^ N • S (x ᵥ* X) := by
    have entry a : weil i g (Z a c) = ∑ b, X a b • Z b c := (congrFun₂ eq a c).trans (by simp [mul_apply, up_apply, Algebra.smul_def])
    simp only [hS, map_sum, map_smul, map_mul, map_pow, weil_tt, smul_pow, entry, Finset.mul_sum, Finset.smul_sum, vecMul, dotProduct,
      Finset.sum_smul, smul_mul_smul_comm, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (x _)]
  obtain ⟨D, hD⟩ : ∃ D : (n → 𝕜) →ₗ[ℚ_[ℓ]] Bmax ℓ, ∀ x, D x = readMax l (S x) := ⟨readMax l ∘ₗ S.restrictScalars ℚ_[ℓ], fun _ => rfl⟩
  refine ⟨N, of_form (e := e) (bad := bad) (h.dual.twist w) ?_ D pos (x := Pi.single a 1) ?_ (fixes.mono fun g k x => ?_) fun x => ?_⟩
  · simpa only [twist_apply, dual_apply, trace_smul, trace_transpose, smul_eq_mul] using ar.dual (isTate_inverseCyclotomic (Ω := Ω) (ℓ := ℓ))
  · rwa [hD, hS, Fintype.sum_single_smul, one_smul]
  · have eq : Z.map (weil 0 g) = up (ρ (restrict e g)⁻¹) * Z := by
      conv_rhs => rw [← k, ← Matrix.mul_assoc, ← up_mul, MonoidHom.comp_apply, ← map_mul, inv_mul_cancel, map_one, up_one, Matrix.one_mul]
      rw [weil_zero]
    have inv : inverseCyclotomic Ω ℓ (restrict e g) = (cyc g)⁻¹ := by rw [← Periods.algebraMap_tate, Periods.tate_restrict, map_inv₀, cyc_apply]
    rw [hD, hD, ← (readMax_act l (ent x) g).2, ← (readMax l).map_smul, ← weil_zero, moves eq]
    refine congrArg _ ?_
    rw [twist_apply, dual_apply, smul_mulVec, mulVec_transpose, S.map_smul, ← algebraMap_smul 𝕜 (chi g ^ (N + w)), smul_smul, map_pow,
      ← cyc_apply, inv, inv_pow, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ (cyc_ne_zero g)), pow_zero, one_mul]
  · have iter b : (Periods.frobAlg ℓ ^ f).toLinearMap b = fr^[f] b := congrFun (AlgHom.coe_pow (Periods.frobAlg ℓ) f) b
    rw [hD, hD, ← iter, ← (readMax_map l (ent x) (weil f 1).toLinearMap (Periods.frobAlg ℓ ^ f).toLinearMap fun b => by
      rw [iter, AlgHom.toLinearMap_apply, weil_ofMax, one_smul]).2]
    refine congrArg _ ((moves (X := α • 1) (by simpa using eigen) x).trans ?_)
    simp [vecMul_smul, smul_smul]

theorem of_pow {i : ℕ} (pos : 0 < i) (h : IsBounded ((ℓ ^ (w + 2 * N)) ^ (j * i)) (((ℓ : 𝕜) ^ (j * i)) ^ N * α ^ i)) :
    IsBounded (((ℓ ^ j : ℕ) : ℝ) ^ w) α := by
  obtain ⟨⟨k, int⟩, le⟩ := h
  refine ⟨⟨k + j * N, .of_pow pos ?_⟩, fun σ => le_of_pow_le_pow_left₀ pos.ne' (by positivity) ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
    convert int.nsmul (ℓ ^ (k * i)) using 1
    rw [nsmul_eq_mul]; push_cast; ring
  · have := (Fact.out : ℓ.Prime).pos
    specialize le σ
    simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast] at le
    refine le_of_mul_le_mul_left (a := (ℓ : ℝ) ^ (2 * N * j * i)) ?_ (by positivity)
    push_cast
    exact (le_of_eq (by ring)).trans (le.trans (le_of_eq (by ring)))

end Bound

theorem IsAdmissible.isBounded (h : IsAdmissible ρ) (ar : IsArithmetic bad ⊤ w fun g => (ρ g).trace) {m : Type}
    {Z : Matrix n m (PeriodRing ℓ)} (ne : Z ≠ 0) (fixes : ∀ᶠ g in 𝓝 1, Fixes (ρ.comp (Periods.restrict e)) g Z)
    (flat : Z.map (der ℓ) = 0) (pos : 0 < j) {α : PadicAlgCl ℓ}
    (eigen : up (ρ (Periods.restrict e g)) * Z.map (weil j g) = α • Z) : Periods.IsBounded (((ℓ ^ j : ℕ) : ℝ) ^ w) α := by
  let W (j g) (Z : Matrix n m 𝔹) := up (ρ (Periods.restrict e g)) * Z.map (weil j g)
  have mul i j g g' : W (i + j) (g * g') Z = W i g (W j g' Z) := by
    simp only [W, map_mul_alg, map_up, map_mul, up_mul, Matrix.mul_assoc, weil_mul]; rfl
  have power (i : ℕ) : W (j * i) (g ^ i) Z = α ^ i • Z := by
    induction i with
    | zero => ext; simp [W]
    | succ i ih =>
      rw [mul_add_one, pow_succ, mul, show W j g Z = _ from eigen, pow_succ', mul_smul, ← ih, ← Matrix.mul_smul]
      exact congrArg (_ * ·) (Matrix.ext fun _ _ => map_smul (weil (j * i) (g ^ i)) α _)
  obtain ⟨i, back, i0⟩ := (((mapClusterPt_one_atTop_pow g).frequently fixes).and_eventually (eventually_gt_atTop 0)).exists
  have eq := mul (j * i) 0 1 (g ^ i)
  rw [add_zero, one_mul, power, show W 0 (g ^ i) Z = Z by simp only [W, weil_zero]; exact back] at eq
  exact Bound.of_pow i0 (Bound.of_frobenius (α := α ^ i) h ar ne fixes flat (Nat.mul_pos pos i0) (by simpa [W] using eq.symm)).choose_spec

end FontaineMazurTheory.Local.Parameters.AtEll
