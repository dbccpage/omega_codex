import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Frame
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Defs

noncomputable section

open PeriodRingTheory Filter Topology Matrix

namespace FontaineMazurTheory.Local.Parameters.AtEll

theorem exists_factor {k n m : Type} [Field k] [CharZero k] [Fintype n] [DecidableEq n] [Fintype m] {e : Matrix m m k} (idem : e * e = e)
    (tr : e.trace = Fintype.card n) : ∃ (X : Matrix m n k) (Y : Matrix n m k), X * Y = e ∧ Y * X = 1 := by
  classical
  have proj := LinearMap.IsIdempotentElem.isProj_range (toLin' e) ((toLin'_mul e e).symm.trans (congrArg _ idem))
  have rank := proj.trace
  rw [Matrix.trace_toLin'_eq, tr, Nat.cast_inj] at rank
  let b : (n → k) ≃ₗ[k] LinearMap.range (toLin' e) := .ofFinrankEq _ _ (by simpa using rank)
  refine ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ b.toLinearMap), LinearMap.toMatrix' (b.symm.toLinearMap ∘ₗ proj.codRestrict), ?_, ?_⟩ <;>
    refine toLin'.injective (LinearMap.ext fun v => ?_) <;> rw [toLin'_mul, toLin'_toMatrix', toLin'_toMatrix'] <;> simp

variable {ℓ i j : ℕ} [Fact ℓ.Prime] {g h : GalK ℚ_[ℓ]} {n m l : Type} [Fintype n]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

theorem map_up_mul (f : 𝔹 →ₗ[𝕜] 𝔹) (X : Matrix m n 𝕜) (Z : Matrix n l 𝔹) : (up X * Z).map f = up X * Z.map f := by
  ext; simp [mul_apply, up_apply, ← Algebra.smul_def]

theorem map_mul_up (f : 𝔹 →ₗ[𝕜] 𝔹) (Z : Matrix m n 𝔹) (X : Matrix n l 𝕜) : (Z * up X).map f = Z.map f * up X := by
  ext; simp [mul_apply, up_apply, ← Algebra.commutes, ← Algebra.smul_def]

variable [DecidableEq n] {ρ : GalK ℚ_[ℓ] →* Matrix n n (PadicAlgCl ℓ)}

variable (ρ) in
structure PeriodBasis where
  H : OpenNormalSubgroup (GalK ℚ_[ℓ])
  ε : 𝔹
  mem : ε ∈ fixed (H : Set (GalK ℚ_[ℓ]))
  value_eq : value ℓ ε = 1
  scalar : ∀ c ∈ fixed (H : Set (GalK ℚ_[ℓ])), c * ε = value ℓ c • ε
  A : Matrix n n 𝔹
  A' : Matrix n n 𝔹
  left : ∀ g ∈ H, Fixes ρ g A
  right : ∀ g ∈ H, FixesRows ρ g A'
  smul : ε • A = A
  smul' : ε • A' = A'
  mul : A * A' = ε • 1
  mul' : A' * A = ε • 1

theorem Frame.nonempty_basis (F : Frame ρ) : Nonempty (PeriodBasis ρ) := by
  obtain ⟨O, near, isOpen, one⟩ := eventually_nhds_iff.1 (F.left.and F.right)
  obtain ⟨H, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  obtain ⟨ε, mem, val, scalar⟩ := exists_idempotent (ℓ := ℓ) (s := (H : Set (GalK ℚ_[ℓ]))) H.mem_nhds_one
  have idem : ε * ε = ε := by rw [scalar ε mem, val, one_smul]
  have const := F.mul_mem F.left
  have square : F.V * F.U * (F.V * F.U) = F.V * F.U := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc F.U, F.mul_eq, Matrix.one_mul]
  obtain ⟨X, Y, XY, YX⟩ := exists_factor (n := n) (e := (F.V * F.U).map (value ℓ))
    (Matrix.ext fun a b => by
      conv_rhs => rw [← square, map_apply, mul_apply, map_sum]
      exact Finset.sum_congr rfl fun c _ => (value_mul (const ..) (const ..)).symm)
    (by rw [← AddMonoidHom.map_trace, trace_mul_comm, F.mul_eq, trace_one, ← map_natCast (algebraMap 𝕜 𝔹), value_algebraMap])
  have key : ε • (F.V * F.U) = ε • (up X * up Y) := Matrix.ext fun a b => by
    rw [← up_mul, XY, Matrix.smul_apply, smul_eq_mul, mul_comm, scalar _ fun g m => (near g (sub m)).2.act_mul (near g (sub m)).1 a b,
      Algebra.smul_def, mul_comm]; rfl
  refine ⟨⟨H, ε, mem, val, scalar, ε • (F.U * up X), ε • (up Y * F.V), fun g m => ?_, fun g m => ?_, by rw [smul_smul, idem],
    by rw [smul_smul, idem], ?_, ?_⟩⟩
  · rw [Fixes, map_smul_alg, mem g m, map_mul_alg, map_up, Matrix.mul_smul, ← Matrix.mul_assoc, (near g (sub m)).1]
  · rw [FixesRows, map_smul_alg, mem g m, map_mul_alg, map_up, Matrix.smul_mul, Matrix.mul_assoc, (near g (sub m)).2]
  · simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, idem, ← Matrix.mul_assoc, F.mul_eq, Matrix.one_mul] using
      congrArg (F.U * · * F.V) key.symm
  · simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, idem, ← Matrix.mul_assoc, Matrix.one_mul,
      show up Y * up X = 1 by rw [← up_mul, YX, up_one]] using congrArg (up Y * · * up X) key

namespace PeriodBasis

variable (B : PeriodBasis ρ)

theorem constant : B.ε ∈ constants ℓ := fixed_le B.H.mem_nhds_one B.mem

theorem eventually_left : ∀ᶠ g in 𝓝 1, Fixes ρ g B.A := eventually_of_mem B.H.mem_nhds_one B.left

def coords (Z : Matrix n m 𝔹) : Matrix n m 𝕜 := (B.A' * Z).map (value ℓ)

@[simp] theorem coords_mul (X : Matrix n m 𝕜) : B.coords (B.A * up X) = X := by
  ext; simp [coords, ← Matrix.mul_assoc, B.mul', up_apply, mul_comm B.ε, ← Algebra.smul_def (X _ _), B.value_eq]

theorem cancel {X Y : Matrix n m 𝕜} (h : B.A * up X = B.A * up Y) : X = Y := by simpa using congrArg B.coords h

theorem mul_coords {Z : Matrix n m 𝔹} (fixes : ∀ g ∈ B.H, Fixes ρ g Z) (smul : B.ε • Z = Z) : B.A * up (B.coords Z) = Z := by
  have key : B.ε • (B.A' * Z) = B.ε • up (B.coords Z) := Matrix.ext fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm, B.scalar _ fun g m => (B.right g m).act_mul (fixes g m) a b, Algebra.smul_def, mul_comm]; rfl
  rw [← B.smul, Matrix.smul_mul, ← Matrix.mul_smul, ← key, Matrix.mul_smul, ← Matrix.mul_assoc, B.mul, Matrix.smul_mul, Matrix.one_mul, smul, smul]

def mat (j : ℕ) (g : GalK ℚ_[ℓ]) : Matrix n n 𝕜 := B.coords (up (ρ g) * B.A.map (weil j g))

def N : Matrix n n 𝕜 := B.coords (B.A.map (der ℓ))

theorem mat_eq (w : IsWeil j g) : B.A * up (B.mat j g) = up (ρ g) * B.A.map (weil j g) :=
  B.mul_coords (fun h m => (B.left _ (B.H.isNormal'.conj_mem' h m g)).weil j) <| by
    rw [← Matrix.mul_smul, ← w.constant B.constant, ← map_smul_alg, B.smul]

theorem N_eq : B.A * up B.N = B.A.map (der ℓ) := by
  refine B.mul_coords (fun g m => ?_) ?_
  · rw [Fixes]
    conv_rhs => rw [← B.left g m, map_up_mul]
    simp only [Matrix.map_map, Function.comp_def, der_act]
  · conv_rhs => rw [← B.smul]
    ext; simp [der_mul, der_constant B.constant]

theorem weil_mul_up (w : IsWeil j g) (X : Matrix n m 𝕜) : up (ρ g) * (B.A * up X).map (weil j g) = B.A * up (B.mat j g * X) := by
  rw [map_mul_alg, map_up, ← Matrix.mul_assoc, ← B.mat_eq w, up_mul, Matrix.mul_assoc]

theorem der_mul_up (X : Matrix n m 𝕜) : (B.A * up X).map (der ℓ) = B.A * up (B.N * X) := by
  rw [map_mul_up, ← B.N_eq, up_mul, Matrix.mul_assoc]

theorem mat_mul (w : IsWeil i g) (w' : IsWeil j h) : B.mat (i + j) (g * h) = B.mat i g * B.mat j h := by
  rw [← B.coords_mul (B.mat i g * _), ← B.weil_mul_up w, B.mat_eq w', map_mul_alg, map_up, ← Matrix.mul_assoc, ← up_mul, ← map_mul ρ, mat, weil_mul]
  rfl

theorem mat_of_mem (m : g ∈ B.H) : B.mat 0 g = 1 := by
  rw [mat, weil_zero, B.left g m, ← B.coords_mul 1, up_one, Matrix.mul_one]

theorem shifts (w : IsWeil j g) : B.N * B.mat j g = (ℓ : 𝕜) ^ j • (B.mat j g * B.N) := B.cancel <| by
  rw [← B.der_mul_up, B.mat_eq w, map_smul, Matrix.mul_smul, ← B.weil_mul_up w, B.N_eq, map_up_mul, ← Matrix.mul_smul]
  exact congrArg _ (Matrix.ext fun _ _ => der_weil ..)

theorem trace_mat (F : Frame ρ) (w : IsWeil j g) : (B.mat j g).trace = value ℓ (F.trace j g) := by
  rw [mat, coords, ← AddMonoidHom.map_trace, ← F.theta_mul w B.eventually_left, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, B.mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_smul]
  exact (value_mul B.constant (F.trace_mem j g)).trans (by rw [B.value_eq, one_mul])

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}

@[simps] def weilDeligne (E : Embedding ℓ 𝔓) : WeilDeligne 𝔓 𝕜 n where
  act j φ := B.mat j (E.lift φ)
  act_mul a b := by rw [map_mul, B.mat_mul (E.isWeil a) (E.isWeil b)]
  N := B.N
  shifts _ a := by rw [B.shifts (E.isWeil a), E.eq]
  smooth := (E.tendsto_lift.eventually_mem B.H.mem_nhds_one).mono fun _ m _ => ⟨0, .zero_left _, by simp [B.mat_of_mem m]⟩

end PeriodBasis

end FontaineMazurTheory.Local.Parameters.AtEll
