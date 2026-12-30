import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.WeilGroup
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.PeriodSpace
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Purity
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Semistable

noncomputable section

open PeriodRingTheory NumberField Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace FontaineMazurTheory.Automorphy.CMFields

variable {ℓ r : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] [DecidableEq n]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

namespace Summand

variable {m : Type} [Fintype m] [DecidableEq m]

def push (X : Matrix m n 𝕜) : (n → 𝔹) →ₗ[𝕜] m → 𝔹 := (up X).mulVecLin.restrictScalars 𝕜

theorem push_apply (X : Matrix m n 𝕜) (d : n → 𝔹) : push X d = up X *ᵥ d := rfl

theorem col_push (X : Matrix m n 𝕜) (d : n → 𝔹) : replicateCol Unit (push X d) = up X * replicateCol Unit d := rfl

theorem monodromy_push (X : Matrix m n 𝕜) (d : n → 𝔹) : monodromy ℓ m (push X d) = push X (monodromy ℓ n d) :=
  replicateCol_injective (ι := Unit) (map_up_mul (der ℓ) X (replicateCol Unit d))

section

variable {ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)} {ρ' : GalK ℚ_[ℓ] → Matrix m m (PadicAlgCl ℓ)} {X : Matrix m n (PadicAlgCl ℓ)} {g : GalK ℚ_[ℓ]}

theorem col_action (j : ℕ) (d : n → 𝔹) : replicateCol Unit (weilAction ρ j g d) = up (ρ g) * (replicateCol Unit d).map (weil j g) :=
  Matrix.ext fun _ _ => (LinearMap.sum_apply ..).trans (Finset.sum_congr rfl fun _ _ => Algebra.smul_def (R := 𝕜) (A := 𝔹) ..)

theorem weilAction_push (h : X * ρ g = ρ' g * X) (j : ℕ) (d : n → 𝔹) : weilAction ρ' j g (push X d) = push X (weilAction ρ j g d) :=
  replicateCol_injective (ι := Unit) (by simp only [col_action, col_push, map_mul_alg, map_up, ← Matrix.mul_assoc, ← up_mul, h])

theorem push_mem {H : Subgroup (GalK ℚ_[ℓ])} (h : ∀ g ∈ H, X * ρ g = ρ' g * X) (ι : 𝔹 → 𝕜) :
    weilDeligne ρ H ι ≤ (weilDeligne ρ' H ι).comap (push X) :=
  Submodule.span_le.2 fun d k => Submodule.mem_comap.2 <| Submodule.subset_span ⟨fun g mem => by rw [weilAction_push (h g mem), k.1 g mem],
    fun c mem => by rw [← (push X).map_smul (ι c), ← k.2 c mem, push_apply, push_apply, mulVec_smul]⟩

end

variable {ρ : GalK ℚ_[ℓ] →* Matrix n n (PadicAlgCl ℓ)} (B : PeriodBasis ρ)

include B in
theorem exists_small_basis {U : Set (GalK ℚ_[ℓ])} (isOpen : IsOpen U) (one : 1 ∈ U) : ∃ C : PeriodBasis ρ, ∀ g ∈ C.H, g ∈ U := by
  obtain ⟨H, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen.inter B.H.isOpen) ⟨one, B.H.one_mem⟩
  obtain ⟨ε, mem, val, scalar⟩ := exists_idempotent (ℓ := ℓ) (s := (H : Set (GalK ℚ_[ℓ]))) H.mem_nhds_one
  have idem : ε * ε = ε := by rw [scalar ε mem, val, one_smul]
  have below : ε * B.ε = ε := by rw [mul_comm, scalar _ fun g m => B.mem g (sub m).2, B.value_eq, one_smul]
  refine ⟨⟨H, ε, mem, val, scalar, ε • B.A, ε • B.A', fun g m => ?_, fun g m => ?_, by rw [smul_smul, idem], by rw [smul_smul, idem], ?_, ?_⟩,
    fun g m => (sub m).1⟩
  · rw [Fixes, map_smul_alg, mem g m, Matrix.mul_smul, B.left g (sub m).2]
  · rw [FixesRows, map_smul_alg, mem g m, Matrix.smul_mul, B.right g (sub m).2]
  all_goals simp only [Matrix.smul_mul, Matrix.mul_smul, B.mul, B.mul', smul_smul, below, idem]

theorem exists_projector {p : Matrix m n 𝕜} {s : Matrix n m 𝕜} (one : p * s = 1) (comm : ∀ g ∈ B.H, s * p * ρ g = ρ g * (s * p)) :
    ∃ (X : Matrix n m 𝕜) (Y : Matrix m n 𝕜), Y * X = 1 ∧ ∀ v, push s (push p (B.combine v)) = B.combine (X *ᵥ Y *ᵥ v) := by
  have eq := B.mul_coords (fun g mem => (B.left g mem).mul_left (ρ' := ρ) (comm g mem)) (by rw [← Matrix.mul_smul, B.smul])
  obtain ⟨X, Y, XY, YX⟩ := exists_factor (n := m) (e := B.coords (up (s * p) * B.A))
    (B.cancel (by
      rw [up_mul (B.coords _), ← Matrix.mul_assoc, eq, Matrix.mul_assoc, eq, ← Matrix.mul_assoc, ← up_mul, Matrix.mul_assoc s,
        ← Matrix.mul_assoc p, one, Matrix.one_mul]))
    (by
      rw [PeriodBasis.coords, ← AddMonoidHom.map_trace, trace_mul_comm, Matrix.mul_assoc, B.mul, Matrix.mul_smul, Matrix.mul_one, trace_smul,
        up_mul, trace_mul_comm, ← up_mul, one, up_one, trace_one, smul_eq_mul, ← nsmul_eq_mul', map_nsmul, B.value_eq, nsmul_one])
  refine ⟨X, Y, YX, fun v => replicateCol_injective (ι := Unit) ?_⟩
  rw [mulVec_mulVec, XY, col_push, col_push, B.col_combine, B.col_combine, replicateCol_mulVec, up_mul (B.coords _), ← Matrix.mul_assoc B.A, eq]
  simp only [up_mul, Matrix.mul_assoc]

theorem exists_basis {M : GalK ℚ_[ℓ] → Matrix m m 𝕜} {p : Matrix m n 𝕜} {s : Matrix n m 𝕜} (one : p * s = 1)
    (hp : ∀ g ∈ B.H, p * ρ g = M g * p) (hs : ∀ g ∈ B.H, s * M g = ρ g * s) :
    ∃ (b : (m → 𝕜) →ₗ[𝕜] m → 𝔹) (X : Matrix n m 𝕜) (Y : Matrix m n 𝕜), Y * X = 1 ∧ Function.Injective b ∧
      LinearMap.range b = weilDeligne M B.H.toSubgroup (value ℓ) ∧ ∀ (L : (n → 𝔹) → n → 𝔹) (L' : (m → 𝔹) → m → 𝔹) (T : Matrix n n 𝕜),
        (∀ d, L (push s d) = push s (L' d)) → (∀ v, L (B.combine v) = B.combine (T *ᵥ v)) →
        X * (Y * T * X) = T * X ∧ ∀ y, L' (b y) = b ((Y * T * X) *ᵥ y) := by
  obtain ⟨X, Y, YX, proj⟩ := exists_projector B one fun g mem => by
    rw [Matrix.mul_assoc, hp g mem, ← Matrix.mul_assoc, hs g mem, Matrix.mul_assoc]
  have back d : push p (push s d) = d := by rw [push_apply, push_apply, mulVec_mulVec, ← up_mul, one, up_one, one_mulVec]
  have cancel y : Y *ᵥ X *ᵥ y = y := by rw [mulVec_mulVec, YX, one_mulVec]
  obtain ⟨b, eq⟩ : ∃ b : (m → 𝕜) →ₗ[𝕜] m → 𝔹, ∀ y, b y = push p (B.combine (X *ᵥ y)) := ⟨push p ∘ₗ B.combine ∘ₗ X.mulVecLin, fun _ => rfl⟩
  have into y : push s (b y) = B.combine (X *ᵥ y) := by rw [eq, proj, cancel]
  have onto v : push p (B.combine v) = b (Y *ᵥ v) := by rw [eq, ← proj, back]
  refine ⟨b, X, Y, YX, fun y y' e => Function.LeftInverse.injective cancel (B.combine_injective (by rw [← into, e, into])),
    le_antisymm ?_ fun d mem => ?_, fun L L' T comm mat => ?_⟩
  · rintro _ ⟨y, rfl⟩
    rw [eq]
    exact push_mem (H := B.H.toSubgroup) hp _ (B.range_combine.le ⟨_, rfl⟩)
  · obtain ⟨v, e⟩ := B.range_combine.ge (push_mem (H := B.H.toSubgroup) hs _ mem)
    exact ⟨Y *ᵥ v, by rw [← onto, e, back]⟩
  have key y : L' (b y) = b ((Y * T * X) *ᵥ y) := by rw [← back (L' _), ← comm, into, mat, onto, mulVec_mulVec, mulVec_mulVec]
  exact ⟨ext_iff_mulVec.2 fun y => B.combine_injective (by rw [← mulVec_mulVec, ← into, ← key, ← comm, into, mat, mulVec_mulVec]), key⟩

end Summand

open Summand in
theorem exists_isFontaine (x : WeilDeligneTheory.Pt) (mem : (ℓ : CharactersWithLocalConditions.Zb) ∈ x.P) {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) 𝕜} {R : CharactersWithLocalConditions.G →* Matrix n n 𝕜}
    (a : IsAdmissible R) {p : Matrix (Fin r) n 𝕜} {s : Matrix n (Fin r) 𝕜} (one : p * s = 1)
    (hp : ∀ g ∈ CharactersWithLocalConditions.Gal x.k, p * R g = M g * p) (hs : ∀ g ∈ CharactersWithLocalConditions.Gal x.k, R g * s = s * M g) : ∃ V, IsFontaine x M V := by
  have := x.max
  obtain ⟨e, lift, mem_iff, near, lifts, isWeil⟩ : ∃ (e : CharactersWithLocalConditions.Qb →+* 𝕜) (lift : x.W →* GalK ℚ_[ℓ]), (∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1) ∧
      Continuous lift ∧ (∀ φ, Periods.restrict e (lift φ) = φ) ∧ ∀ {j} {φ : x.W}, IsFrobeniusPow x.P ℓ j φ.val → IsWeil j (lift φ) := by
    let 𝔓 : PrimeAbove CharactersWithLocalConditions.Qb ⟨ℓ, Fact.out⟩ := ⟨x.P, x.max, mem⟩
    obtain ⟨E⟩ := nonempty_embedding (ℓ := ℓ) 𝔓 rfl
    have le : x.W ≤ 𝔓.group := fun _ m => (WeilDeligneTheory.weilGroup_le_loc m).1
    exact ⟨E.e, E.lift.toMonoidHom.comp (Subgroup.inclusion le), E.mem_iff, E.continuous_lift.comp (continuous_inclusion le),
      fun _ => E.restrict_lift _, fun h => E.isWeil h⟩
  obtain ⟨F⟩ := a.nonempty_frame e
  obtain ⟨B, small⟩ := exists_small_basis F.nonempty_basis.some (x.k.fixingSubgroup_isOpen.preimage (continuous_restrict e))
    ((CharactersWithLocalConditions.Gal x.k).comap (Periods.restrict e)).one_mem
  obtain ⟨b, X, Y, YX, injective, range, operator⟩ := exists_basis B (M := fun g => M (Periods.restrict e g)) one (fun g m => hp _ (small g m))
    fun g m => (hs _ (small g m)).symm
  obtain ⟨keeps, mono⟩ := operator (monodromy ℓ n) (monodromy ℓ (Fin r)) B.N (monodromy_push s) fun v => by
    simpa only [pow_one] using B.monodromy_combine v 1
  have action {j} {φ : x.W} (h : IsFrobeniusPow x.P ℓ j φ.val) := operator (weilAction (R.comp (Periods.restrict e)) j (lift φ))
    (weilAction (fun g => M (Periods.restrict e g)) j (lift φ)) (B.mat j (lift φ))
    (weilAction_push (hs _ (lifts φ ▸ (WeilDeligneTheory.weilGroup_le_loc φ.2).2)).symm j) fun v => B.weilAction_combine v (isWeil h)
  have mul {S T : Matrix n n 𝕜} (h : X * (Y * T * X) = T * X) : Y * S * X * (Y * T * X) = Y * (S * T) * X := by
    rw [Matrix.mul_assoc, h]; simp only [Matrix.mul_assoc]
  obtain ⟨V, same, eq⟩ := WeilGroup.exists_weilDeligne x mem (fun j φ => Y * B.mat j (lift φ) * X) (Y * B.N * X)
    (fun j φ h => by
      obtain ⟨D, pair, -⟩ := B.exists_dual (w := 0) (ρ' := (dual R).comp (Periods.restrict e)) (by simp) (isWeil h)
      have inverse : (D.mat j (lift φ))ᵀ * B.mat j (lift φ) = 1 := by simpa using congrArg transpose pair
      exact .of_mul_eq_one_right (Y * (D.mat j (lift φ))ᵀ * X) (by rw [mul (action h).1, inverse, Matrix.mul_one, YX]))
    (fun i j φ ψ h h' => by rw [mul (action h').1, map_mul, B.mat_mul (isWeil h) (isWeil h')])
    (fun j φ h => by rw [mul (action h).1, mul keeps, B.shifts (isWeil h), Matrix.mul_smul, Matrix.smul_mul])
    (((near.tendsto' 1 1 (map_one _)).eventually_mem B.H.mem_nhds_one).mono fun φ m => by rw [B.mat_of_mem m, Matrix.mul_one, YX])
  refine ⟨V, e, B.H.toOpenSubgroup, value ℓ, b, mem_iff, small, injective, range, same ▸ mono, fun φ g j k h => ?_⟩
  obtain rfl := restrict_injective e (k.trans (lifts φ).symm)
  exact eq j φ h ▸ (action h).2

end FontaineMazurTheory.Automorphy.CMFields
