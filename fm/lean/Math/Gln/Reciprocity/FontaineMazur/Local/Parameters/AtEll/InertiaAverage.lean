import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Basis
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.WeilCharacters

noncomputable section

open PeriodRingTheory Filter Topology Matrix

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} {n m l : Type} [Fintype n] [DecidableEq n]

theorem WeilDeligne.HasMultiplicity.exists_matrix {k : Type} [Field k] {W : WeilDeligne 𝔓 k n} {α : k} {μ : ℕ}
    (h : W.HasMultiplicity α μ) {φ : 𝔓.group} (deg : HasDegree 1 φ) :
    ∃ d ≥ μ, ∃ (X : Matrix n (Fin d) k) (X' : Matrix (Fin d) n k) (Φ : Matrix (Fin d) (Fin d) k), X' * X = 1 ∧ W.N * X = 0 ∧
      (∀ ι, HasDegree 0 ι → W.act 0 ι * X = X) ∧ W.act 1 φ * X = X * Φ ∧ IsNilpotent (Φ - α • 1) := by
  obtain ⟨m, x, indep, h⟩ := h
  obtain ⟨V, mem⟩ : ∃ V : Submodule k (n → k), ∀ v, v ∈ V ↔
      W.N *ᵥ v = 0 ∧ (∀ ι, HasDegree 0 ι → W.act 0 ι *ᵥ v = v) ∧ (W.act 1 φ - α • 1) ^ m *ᵥ v = 0 :=
    ⟨LinearMap.ker W.N.mulVecLin ⊓ ((⨅ (ι) (_ : HasDegree 0 ι), LinearMap.eqLocus (W.act 0 ι).mulVecLin .id) ⊓
      LinearMap.ker ((W.act 1 φ - α • 1) ^ m).mulVecLin), by simp⟩
  have stable : ∀ v ∈ V, toLin' (W.act 1 φ) v ∈ V := by
    simp only [mem, toLin'_apply, mulVec_mulVec]
    refine fun v ⟨a, b, c⟩ => ⟨?_, fun ι hι => ?_, ?_⟩
    · rw [W.shifts one_pos deg, smul_mulVec, ← mulVec_mulVec, a, mulVec_zero, smul_zero]
    · conv_rhs => rw [← b _ (hι.conj φ), mulVec_mulVec, ← W.act_mul deg (hι.conj φ)]
      rw [← W.act_mul hι deg, mul_assoc, mul_inv_cancel_left]
    · rw [(((Commute.refl (W.act 1 φ)).sub_left ((Commute.one_left _).smul_left α)).pow_left m).eq, ← mulVec_mulVec, c, mulVec_zero]
  let b := (Module.finBasis k V).equivFun
  obtain ⟨r, hr⟩ := b.toLinearMap.exists_extend
  obtain ⟨X, hX⟩ : ∃ X : Matrix n _ k, ∀ v, X *ᵥ v = (b.symm v).val :=
    ⟨LinearMap.toMatrix' (V.subtype ∘ₗ b.symm.toLinearMap), fun _ => LinearMap.toMatrix'_mulVec ..⟩
  have read (v : V) : LinearMap.toMatrix' r *ᵥ v.val = b v := (LinearMap.toMatrix'_mulVec ..).trans (LinearMap.congr_fun hr v)
  generalize LinearMap.toMatrix' r = X' at read
  have one : X' * X = 1 := ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, hX, read, b.apply_symm_apply, one_mulVec]
  have inside v : X *ᵥ v ∈ V := hX v ▸ (b.symm v).2
  obtain ⟨Φ, semi⟩ : ∃ Φ, W.act 1 φ * X = X * Φ := ⟨X' * (W.act 1 φ * X), ext_iff_mulVec.2 fun v => by
    simp only [← mulVec_mulVec]
    rw [read ⟨W.act 1 φ *ᵥ X *ᵥ v, stable _ (inside v)⟩, hX (b _), b.symm_apply_apply]⟩
  have pow (i : ℕ) : (W.act 1 φ - α • 1) ^ i * X = X * (Φ - α • 1) ^ i := by
    have step : (W.act 1 φ - α • 1) * X = X * (Φ - α • 1) := by simp [Matrix.sub_mul, Matrix.mul_sub, semi]
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Matrix.mul_assoc, step, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]
  simp only [mem, mulVec_mulVec] at inside
  refine ⟨_, ?_, X, X', Φ, one, ext_iff_mulVec.2 fun v => by rw [(inside v).1, zero_mulVec],
    fun ι hι => ext_iff_mulVec.2 fun v => (inside v).2.1 ι hι, semi, m, ext_iff_mulVec.2 fun v => ?_⟩
  · let y i : V := ⟨x i, (mem _).2 ⟨(h i).1, (h i).2.1, (h i).2.2 φ deg⟩⟩
    simpa using (LinearIndependent.of_comp V.subtype (v := y) indep).fintype_card_le_finrank
  · simpa [pow, ← Matrix.mul_assoc, one] using congrArg (X' *ᵥ ·) (inside v).2.2

namespace AtEll

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

structure IsCrystalline [Fintype m] (ρ : GalK ℚ_[ℓ] → Matrix n n 𝕜) (Z : Matrix n m 𝔹) (Φ : Matrix m m 𝕜) : Prop where
  fixes : ∀ g, Fixes ρ g Z
  flat : Z.map (der ℓ) = 0
  frobenius : Z.map (frob ℓ) = Z * up Φ
  independent : ∀ {l : Type} (X : Matrix m l 𝕜), Z * up X = 0 → X = 0

namespace Average

variable (ρ : GalK ℚ_[ℓ] →* Matrix n n (PadicAlgCl ℓ)) (i j : ℕ) (g h : GalK ℚ_[ℓ]) (Z : Matrix n m (PeriodRing ℓ))

def move : Matrix n m 𝔹 →+ Matrix n m 𝔹 :=
  .mk' (fun Z => up (ρ g) * Z.map (weil j g)) fun _ _ => by rw [Matrix.map_add _ (map_add _), Matrix.mul_add]

theorem move_apply : move ρ j g Z = up (ρ g) * Z.map (weil j g) := rfl

theorem fixes_iff : Fixes ρ g Z ↔ move ρ 0 g Z = Z := by rw [move_apply, weil_zero]; rfl

theorem move_move : move ρ i g (move ρ j h Z) = move ρ (i + j) (g * h) Z := by
  simp only [move_apply, map_mul_alg, map_up, map_mul ρ, up_mul, Matrix.mul_assoc, weil_mul]; rfl

theorem move_one : move ρ 0 1 Z = Z := by rw [move_apply, map_one, up_one, Matrix.one_mul, weil_zero, act_one]; rfl

theorem move_frob : move ρ 1 1 Z = Z.map (frob ℓ) := by rw [move_apply, map_one, up_one, Matrix.one_mul, weil, act_one, one_mul, pow_one]

theorem move_smul (c : 𝔹) : move ρ j g (c • Z) = weil j g c • move ρ j g Z := by simp only [move_apply, map_smul_alg, Matrix.mul_smul]

theorem move_mul_up [Fintype m] (X : Matrix m l 𝕜) : move ρ j g (Z * up X) = move ρ j g Z * up X := by
  simp only [move_apply, map_mul_alg, map_up, Matrix.mul_assoc]

theorem der_move : (move ρ 0 g Z).map (der ℓ) = move ρ 0 g (Z.map (der ℓ)) := by
  simp only [move_apply, map_up_mul, weil_zero, Matrix.map_map, Function.comp_def, der_act]

variable [IsGalois ℚ Ω] [IsAlgClosed Ω] (E : Embedding ℓ 𝔓) {ρ Z} {φ : 𝔓.group} (deg : HasDegree 1 φ)
include deg

theorem fixes_of_frobenius (smooth : ∀ᶠ g in 𝓝 1, Fixes ρ g Z) (inertia : ∀ ι, HasDegree 0 ι → Fixes ρ (E.lift ι) Z)
    (fr : Fixes ρ (E.lift φ) Z) : Fixes ρ g Z := by
  let S : Submonoid 𝔓.group :=
    { carrier := {ψ | move ρ 0 (E.lift ψ) Z = Z}
      one_mem' := by rw [Set.mem_setOf, map_one, move_one]
      mul_mem' := fun {a b} (h : _ = _) (k : _ = _) => by rw [Set.mem_setOf, map_mul, ← move_move ρ 0 0, k, h] }
  have mem {ψ} : Fixes ρ (E.lift ψ) Z ↔ ψ ∈ S := fixes_iff ..
  obtain ⟨ψ, rfl⟩ := E.lift.surjective g
  obtain ⟨δ, ⟨j, hδ⟩, near⟩ := (Count.dense_degree (𝔓 := 𝔓)).inter_nhds_nonempty
    (((continuous_inv.mul (continuous_const (y := ψ))).tendsto' ψ 1 (inv_mul_cancel ψ)).eventually (E.tendsto_lift.eventually smooth))
  have := mul_mem (mul_mem (pow_mem (mem.1 fr) j) (mem.1 (inertia _ ((deg.pow j).inv_mul (ψ := δ) (j := 0) (by simpa))))) (mem.1 near)
  exact mem.2 (by simpa using this)

theorem fixes_sum (smooth : ∀ᶠ g in 𝓝 1, Fixes ρ g Z) (inertia : ∀ ι, HasDegree 0 ι → Fixes ρ (E.lift ι) Z) {f : ℕ}
    (period : Fixes ρ (E.lift φ ^ f) Z) : Fixes ρ g (∑ i ∈ .range f, move ρ 0 (E.lift φ ^ i) Z) := by
  have sum h (k : ∀ i ∈ Finset.range f, Fixes ρ ((E.lift φ ^ i)⁻¹ * h * E.lift φ ^ i) Z) :
      Fixes ρ h (∑ i ∈ .range f, move ρ 0 (E.lift φ ^ i) Z) := by
    rw [fixes_iff, map_sum]; exact Finset.sum_congr rfl fun i m => (fixes_iff ..).1 ((k i m).weil 0)
  refine fixes_of_frobenius g E deg (((eventually_all_finset _).2 fun i _ => (tendsto_conj _).eventually smooth).mono sum)
    (fun ι hι => sum _ fun i _ => by simpa only [map_mul, map_inv, map_pow] using inertia _ (hι.conj (φ ^ i))) ?_
  have := Finset.sum_range_succ' (fun i => move ρ 0 (E.lift φ ^ i) Z) f
  rw [Finset.sum_range_succ, (fixes_iff ..).1 period, pow_zero, move_one, add_left_inj] at this
  rw [fixes_iff, map_sum, this]
  simp only [move_move, pow_succ', add_zero]

end Average

open Average in
theorem PeriodBasis.exists_isCrystalline [IsGalois ℚ Ω] [IsAlgClosed Ω] {ρ : GalK ℚ_[ℓ] →* Matrix n n 𝕜} (B : PeriodBasis ρ)
    (E : Embedding ℓ 𝔓) {α : 𝕜} {μ : ℕ} (h : (B.weilDeligne E).HasMultiplicity α μ) :
    ∃ d ≥ μ, ∃ (Z : Matrix n (Fin d) 𝔹) (Φ : Matrix (Fin d) (Fin d) 𝕜), IsCrystalline ρ Z Φ ∧ IsNilpotent (Φ - α • 1) := by
  obtain ⟨φ, deg⟩ := 𝔓.exists_degree 1
  obtain ⟨d, le, X, X', Φ, one, flat, inertia, semi, nil⟩ := h.exists_matrix deg
  simp only [weilDeligne_act, weilDeligne_N] at flat inertia semi
  obtain ⟨f, pos, period⟩ : ∃ f > 0, E.lift φ ^ f ∈ B.H :=
    ⟨_, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, B.H.toSubgroup.pow_index_mem _⟩
  obtain ⟨η, const, val, split⟩ := exists_splitting (ℓ := ℓ) pos
  have power (i : ℕ) : IsWeil i (E.lift φ ^ i) := by simpa using E.isWeil (deg.pow i)
  have base g (m : g ∈ B.H) : Fixes ρ g (B.A * up X) := by rw [fixes_iff, move_mul_up, (fixes_iff ..).1 (B.left g m)]
  have both {g} (a : act g η = η) (b : Fixes ρ g (B.A * up X)) : Fixes ρ g (η • (B.A * up X)) := by
    rw [fixes_iff] at b ⊢; rw [move_smul, weil_zero, a, b]
  have fixes g := fixes_sum g E deg ((Eventually.and const B.H.mem_nhds_one).mono fun g k => both k.1 (base g k.2))
    (fun ι hι => both ((split 0 _ (E.isWeil hι)).1 (dvd_zero f)) (by rw [fixes_iff, move_apply, B.weil_mul_up (E.isWeil hι), inertia ι hι]))
    (both ((split f _ (power f)).1 dvd_rfl) (base _ period))
  refine ⟨d, le, _, Φ, ⟨fixes, ?_, ?_, fun Y zero => ?_⟩, nil⟩
  · have : (η • (B.A * up X)).map (der ℓ) = η • (B.A * up X).map (der ℓ) := by ext; simp [der_mul, der_constant const]
    rw [← LinearMap.mapMatrix_apply, map_sum]
    simp only [LinearMap.mapMatrix_apply, der_move, this, B.der_mul_up, flat, map_zero, Matrix.mul_zero, smul_zero, Finset.sum_const_zero]
  · have : η • (B.A * up X) * up Φ = move ρ 1 (E.lift φ) (η • (B.A * up X)) := by
      rw [move_smul, (E.isWeil deg).constant const, move_apply, B.weil_mul_up (E.isWeil deg), semi, up_mul, Matrix.smul_mul, Matrix.mul_assoc]
    conv_lhs => rw [← move_frob ρ, ← (fixes_iff ..).1 (fixes (E.lift φ))]
    simp only [map_sum, Matrix.sum_mul, ← move_mul_up, this, move_move, one_mul, ← pow_succ, ← pow_succ', add_zero, zero_add]
  have term g : B.coords (move ρ 0 g (η • (B.A * up X))) = value ℓ (act g η) • B.coords (move ρ 0 g (B.A * up X)) := by
    rw [move_smul, weil_zero, coords, Matrix.mul_smul]
    exact Matrix.ext fun a b => value_mul (act_mem const g) <| fixed_le B.H.mem_nhds_one fun k m =>
      (B.right k m).act_mul ((base _ (B.H.isNormal'.conj_mem' k m g)).weil 0) a b
  have sum (Z : ℕ → Matrix n (Fin d) 𝔹) : B.coords (∑ i ∈ .range f, Z i) = ∑ i ∈ .range f, B.coords (Z i) := by
    rw [coords, Matrix.mul_sum]; exact map_sum (value ℓ).mapMatrix ..
  have mul (Z : Matrix n (Fin d) 𝔹) : B.coords (Z * up Y) = B.coords Z * Y := by
    rw [coords, coords, ← Matrix.mul_assoc]
    generalize B.A' * Z = Z'
    ext; simp only [map_apply, mul_apply, map_sum, up_apply, mul_comm (Z' _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (Y _ _)]
  have := congrArg (X' * B.coords ·) zero
  simp only [mul, sum, term] at this
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 pos) fun i m ne => by
    rw [(split i _ (power i)).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) (Finset.mem_range.1 m)), zero_smul],
    pow_zero, act_one, AlgHom.one_apply, val, one_smul, move_one, coords_mul, ← Matrix.mul_assoc, one] at this
  simpa [coords] using this

end AtEll

end FontaineMazurTheory.Local.Parameters
