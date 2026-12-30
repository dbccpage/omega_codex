import Gln.Reciprocity.FontaineMazur.Local.Transport.FrobeniusBound
import Gln.Reciprocity.FontaineMazur.Local.Transport.ConstantPeriod
import Gln.Reciprocity.FontaineMazur.Character.Galois.Inertia

noncomputable section

open NumberField Real Filter MeasureTheory Function FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {q : ℕ} {B : Base} {r w : ℕ}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)]
  {𝔔 : Ideal (𝓞 Ω)} {s : Situation T.toSites q} {v : T.Place} {N : ℕ → Level Ω} {P : Situation T.toSites q → Prop}
  {j : ℕ → ℕ} {ε : ℝ} {D : Radii B}

variable {a b c : ℕ}

variable (B r) in
abbrev Constants (a k : ℕ) := Matrix (Fin a) (Fin r) (Res B k)

instance : s.scale.Moderate (Constants B r a) := inferInstanceAs (s.scale.Moderate fun k => Fin a → Fin r → Res B k)

theorem log_card_constants (k : ℕ) : log (Nat.card (Constants B r a k)) = a * r * B.unit * k := by
  change log (Nat.card (Fin a → Fin r → Res B k)) = _
  simp [Nat.card_fun, log_card_res]; ring

variable (r) in
def leftMul (V : Matrix (Fin a) (Fin b) B.Adic) (k : ℕ) : Constants B r b k →ₗ[B.Adic] Constants B r a k where
  toFun m := V.map (Ideal.Quotient.mk (.span {B.gen ^ k})) * m
  map_add' := Matrix.mul_add _
  map_smul' _ _ := by simp only [Matrix.mul_smul, RingHom.id_apply]

theorem leftMul_leftMul (V : Matrix (Fin a) (Fin b) B.Adic) (W : Matrix (Fin b) (Fin c) B.Adic) (k m) :
    leftMul r V k (leftMul r W k m) = leftMul r (V * W) k m := by
  simp [leftMul, Matrix.map_mul, Matrix.mul_assoc]

theorem leftMul_scalar (α : B.Adic) (k) (m : Constants B r a k) : leftMul r (α • 1) k m = α • m := by
  ext i l
  simp [leftMul, Matrix.smul_one_eq_diagonal, Algebra.smul_def α (m i l)]

variable (r) in
def leftMulHom (k : ℕ) : Matrix (Fin a) (Fin a) B.Adic →ₐ[B.Adic] Module.End B.Adic (Constants B r a k) where
  toFun V := leftMul r V k
  map_one' := LinearMap.ext fun m => by simpa using leftMul_scalar 1 k m
  map_mul' V W := LinearMap.ext fun m => (leftMul_leftMul V W k m).symm
  map_zero' := LinearMap.ext fun m => by simp [leftMul]
  map_add' V W := LinearMap.ext fun m => by simp [leftMul, Matrix.map_add, Matrix.add_mul]
  commutes' α := LinearMap.ext fun m => by rw [Algebra.algebraMap_eq_smul_one, leftMul_scalar]; rfl

theorem exists_conj_prime {𝔔' : Ideal (𝓞 Ω)} (hq : q.Prime) (h : 𝔔.IsMaximal) (h' : 𝔔'.IsMaximal) (mem : (q : 𝓞 Ω) ∈ 𝔔)
    (mem' : (q : 𝓞 Ω) ∈ 𝔔') : ∃ γ : Gal(Ω/ℚ), ∀ x, γ • x ∈ 𝔔' → x ∈ 𝔔 := by
  obtain ⟨γ, rfl⟩ := Character.exists_smul_eq_of_natCast_mem hq mem mem'
  exact ⟨γ, fun _ => Ideal.smul_mem_pointwise_smul_iff.1⟩

variable (T) in
theorem hasPeriod_of_invariant (hq : q.Prime) (max : 𝔔.IsMaximal) (mem : (q : 𝓞 Ω) ∈ 𝔔) {φ : Gal(Ω/ℚ)}
    (frob : IsFrobeniusPow 𝔔 q 1 φ) {V : Matrix (Fin r) (Fin a) B.Adic} {V' : Matrix (Fin a) (Fin r) B.Adic}
    {Φ : Matrix (Fin a) (Fin a) B.Adic} (split : V' * V = 1) (fixed : ∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), R ι * V = V)
    (eq : R φ * V = V * Φ) : HasPeriod T q R fun k => leftMulHom r k Φ := by
  have N : Level Ω := ⟨⊤, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨fun _ => N, fun _ => True, T.isMild_of_logRootDiscr (logRootDiscr N.Fixed) 0 (by simp),
    by simp, fun 𝔔' max' mem' => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_conj_prime hq max max' mem mem'
  have pow (j : ℕ) : R (φ ^ j) * V = V * Φ ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, Matrix.mul_assoc, eq, ← Matrix.mul_assoc, ih, pow_succ, Matrix.mul_assoc]
  refine (T.exists_constant_period (q := q) (𝔔 := 𝔔') (fun k => bijective_acts k R) (leftMul r (R γ * V))
    (fun k => LeftInverse.injective (g := leftMul r (V' * R γ⁻¹) k) fun m => ?_) (fun k => leftMulHom r k Φ)
    (fun k j σ h c => ?_) (r ^ 2 * B.unit) fun k => ?_).imp fun y h => ⟨h.1 _, fun s _ => h.2 s⟩
  · rw [leftMul_leftMul, Matrix.mul_assoc, ← Matrix.mul_assoc (R _), ← map_mul]
    simpa [split] using leftMul_scalar 1 k m
  · have conj : IsFrobeniusPow 𝔔 q (1 * j) (γ⁻¹ * σ * γ) := fun x => hγ _ (by simpa [smul_sub, mul_smul] using h (γ • x))
    rw [← map_pow]
    change leftMul r (R σ) k _ = leftMul r _ k (leftMul r (Φ ^ j) k c)
    rw [leftMul_leftMul, leftMul_leftMul, Matrix.mul_assoc, ← pow]
    conv_rhs => rw [← fixed _ ((frob.pow j).inv_mul_mem_inertia conj)]
    simp only [← Matrix.mul_assoc, ← map_mul]
    congr 4; group
  · have := B.unit_pos
    rw [log_card_adicReg, mul_assoc, mul_comm B.unit]; gcongr; linarith

end FontaineMazurTheory.Local.Transport
