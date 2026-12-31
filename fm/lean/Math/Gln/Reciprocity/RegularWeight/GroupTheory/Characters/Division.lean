import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
section
noncomputable section
namespace WeightedShifting
open AutomorphicRepresentationsGL.GaloisRepresentationBasics (IsSemisimpleMatrixRep)
def Div : Prop := ∀ (K Γ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Group Γ] (N : ℕ) (s : Γ →* Kˣ)
  (R : ℕ → Γ →* Matrix (Fin N) (Fin N) K), (∀ e : ℕ, 0 < e → s ^ e ≠ 1) → (∀ i ≤ N + 1, IsSemisimpleMatrixRep (R i)) →
  (∀ i ≤ N + 1, ∀ g, (1 - (s g : K)) * ((R 0 g).trace - (R i g).trace) =
    (1 - (s g : K) ^ i) * ((R 0 g).trace - (R 1 g).trace)) →
  ∃ (a b : ℕ) (A : Γ →* Matrix (Fin a) (Fin a) K) (B : Γ →* Matrix (Fin b) (Fin b) K), a + b = N ∧ IsSemisimpleMatrixRep A ∧ IsSemisimpleMatrixRep B ∧
    (∀ i ≤ N + 1, ∀ g, (R i g).trace = (A g).trace + (s g : K) ^ i * (B g).trace) ∧
    (∃ (I : Matrix (Fin N) (Fin a) K) (P : Matrix (Fin a) (Fin N) K), P * I = 1 ∧ ∀ g, R 0 g * I = I * A g) ∧
    ∃ (I : Matrix (Fin N) (Fin b) K) (P : Matrix (Fin b) (Fin N) K), P * I = 1 ∧ ∀ g, R 0 g * I = I * B g
def TraceEqOfEqOffCharacterKernel : Prop := ∀ (K Γ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Group Γ] (a b : ℕ) (ψ : Γ →* Kˣ)
  (A : Γ →* Matrix (Fin a) (Fin a) K) (B : Γ →* Matrix (Fin b) (Fin b) K),
  (∀ e : ℕ, 0 < e → e ≤ (a + b) ^ 2 → ψ ^ e ≠ 1) → IsSemisimpleMatrixRep A → IsSemisimpleMatrixRep B →
  (∀ g, ψ g ≠ 1 → (A g).trace = (B g).trace) → ∀ g, (A g).trace = (B g).trace
def MultisetEqOfPowerSumsEq : Prop := ∀ (K : Type) [Field K] [CharZero K] (s t : Multiset K), 0 ∉ s → 0 ∉ t →
  (∀ m : ℕ, 1 ≤ m → m ≤ s.card + t.card → (s.map (· ^ m)).sum = (t.map (· ^ m)).sum) → s = t
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace CharacterDivision
open AutomorphicRepresentationsGL.GaloisRepresentationBasics (IsSemisimpleMatrixRep)

def tw {K Γ : Type} [Field K] [Group Γ] (s : Γ →* Kˣ) (k : ℤ) (f : Γ → K) : Γ → K :=
  fun g => (((s g) ^ k : Kˣ) : K) * f g

def Comb : Prop := ∀ (X : Type) (T : ℤ → X → X) (N L : ℕ) (M : ℕ → Multiset X),
  (∀ j k x, T j (T k x) = T (j + k) x) → (∀ x, T 0 x = x) → N + 1 ≤ L →
  (∀ i ≤ L, ∀ x ∈ M i, ∀ k : ℤ, T k x = x → k = 0) → (∀ i ≤ L, Multiset.card (M i) ≤ N) →
  (∀ i ≤ L, (M i).map (T 1) + M 1 + (M 0).map (T i) = M i + (M 0).map (T 1) + (M 1).map (T i)) →
  ∃ A B : Multiset X, ∀ i ≤ L, M i = A + B.map (T i)

def Split : Prop := ∀ (K Γ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Group Γ] (n : ℕ)
  (ρ : Γ →* Matrix (Fin n) (Fin n) K), IsSemisimpleMatrixRep ρ → ∃ M : Multiset (Γ → K), (∀ θ ∈ M, θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ) ∧
  M.sum = WeilDeligneTheory.trc ρ ∧ ∀ A B : Multiset (Γ → K), M = A + B →
  ∃ (a b : ℕ) (σ : Γ →* Matrix (Fin a) (Fin a) K) (τ : Γ →* Matrix (Fin b) (Fin b) K), a + b = n ∧
    IsSemisimpleMatrixRep σ ∧ IsSemisimpleMatrixRep τ ∧ WeilDeligneTheory.trc σ = A.sum ∧ WeilDeligneTheory.trc τ = B.sum ∧
    (∃ (I : Matrix (Fin n) (Fin a) K) (P : Matrix (Fin a) (Fin n) K), P * I = 1 ∧ ∀ g, ρ g * I = I * σ g) ∧
    ∃ (I : Matrix (Fin n) (Fin b) K) (P : Matrix (Fin b) (Fin n) K), P * I = 1 ∧ ∀ g, ρ g * I = I * τ g

def TwIrr : Prop := ∀ (K Γ : Type) [Field K] [Group Γ] (s : Γ →* Kˣ) (k : ℤ) (θ : Γ → K),
  θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ → tw s k θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ

def TwFree : Prop := ∀ (K Γ : Type) [Field K] [CharZero K] [Group Γ] (s : Γ →* Kˣ),
  (∀ e : ℕ, 0 < e → s ^ e ≠ 1) → ∀ (k : ℤ) (θ : Γ → K), θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ → tw s k θ = θ → k = 0

end CharacterDivision
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace CharacterDivisionAssembly
open AutomorphicRepresentationsGL.GaloisRepresentationBasics (IsSemisimpleMatrixRep)
open CharacterDivision

variable {K Γ : Type} [Field K] [Group Γ]

lemma tw_tw (s : Γ →* Kˣ) (j k : ℤ) (f : Γ → K) : tw s j (tw s k f) = tw s (j + k) f := by
  funext g; simp only [tw, zpow_add, Units.val_mul]; ring

lemma tw_zero (s : Γ →* Kˣ) (f : Γ → K) : tw s 0 f = f := by
  funext g; simp [tw]

lemma tw_sum (s : Γ →* Kˣ) (k : ℤ) (M : Multiset (Γ → K)) : (M.map (tw s k)).sum = tw s k M.sum := by
  induction M using Multiset.induction_on with
  | empty => funext g; simp [tw]
  | cons θ M ih => funext g; simp only [Multiset.map_cons, Multiset.sum_cons, ih, tw, Pi.add_apply]; ring

lemma card_le (M : Multiset (Γ → K)) (h : ∀ θ ∈ M, θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ) :
    ∃ d : ℕ, Multiset.card M ≤ d ∧ M.sum 1 = d := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons θ M ih =>
    obtain ⟨d, h1, h2⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    obtain ⟨m, ρ, hρ, rfl⟩ := h θ (Multiset.mem_cons_self _ _)
    refine ⟨m + d, by simp; have := hρ.1; omega, ?_⟩
    simp [h2, WeilDeligneTheory.trc]

theorem asm (hC : Comb) (hS : Split) (hI : TwIrr) (hF : TwFree) : Div := by
  intro K Γ _ _ _ _ N s R hs hSS hrel
  have ex : ∀ i, ∃ M : Multiset (Γ → K), i ≤ N + 1 →
      (∀ θ ∈ M, θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ) ∧ M.sum = WeilDeligneTheory.trc (R i) := fun i => by
    by_cases h : i ≤ N + 1
    · obtain ⟨M, h1, h2, -⟩ := hS K Γ N (R i) (hSS i h)
      exact ⟨M, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose M hM using ex
  have hcard : ∀ i ≤ N + 1, Multiset.card (M i) ≤ N := fun i hi => by
    obtain ⟨d, h1, h2⟩ := card_le (M i) (hM i hi).1
    have e : (d : K) = N := by
      rw [← h2, (hM i hi).2]; simp [WeilDeligneTheory.trc]
    exact (Nat.cast_injective e) ▸ h1
  have hrelM : ∀ i ≤ N + 1, (M i).map (tw s 1) + M 1 + (M 0).map (tw s (i : ℤ)) =
      M i + (M 0).map (tw s 1) + (M 1).map (tw s (i : ℤ)) := fun i hi => by
    have mem : ∀ (P : Multiset (Γ → K)) (k : ℤ), (∀ θ ∈ P, θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ) →
        ∀ θ ∈ P.map (tw s k), θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ := fun P k hP θ hθ => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hθ
      exact hI K Γ s k x (hP x hx)
    have h0 := hM 0 (by omega); have h1 := hM 1 (by omega); have hi' := hM i hi
    refine WeilDeligneTheory.multiset_eq_of_sum_irreducible_eq ?_ ?_ ?_
    · intro θ hθ
      simp only [Multiset.mem_add] at hθ
      rcases hθ with (h | h) | h
      · exact mem _ _ hi'.1 θ h
      · exact h1.1 θ h
      · exact mem _ _ h0.1 θ h
    · intro θ hθ
      simp only [Multiset.mem_add] at hθ
      rcases hθ with (h | h) | h
      · exact hi'.1 θ h
      · exact mem _ _ h0.1 θ h
      · exact mem _ _ h1.1 θ h
    · simp only [Multiset.sum_add, tw_sum, h0.2, h1.2, hi'.2]
      funext g
      have := hrel i hi g
      simp only [Pi.add_apply, tw, WeilDeligneTheory.trc, zpow_one, zpow_natCast, Units.val_pow_eq_pow_val]
      linear_combination this
  obtain ⟨A, B, hAB⟩ := hC (Γ → K) (tw s) N (N + 1) M (tw_tw s) (tw_zero s) le_rfl
    (fun i hi x hx k hk => hF K Γ s hs k x ((hM i hi).1 x hx) hk) hcard hrelM
  obtain ⟨M', m1, m2, m3⟩ := hS K Γ N (R 0) (hSS 0 (by omega))
  have e0 : M' = M 0 := WeilDeligneTheory.multiset_eq_of_sum_irreducible_eq m1 (hM 0 (by omega)).1 (m2.trans (hM 0 (by omega)).2.symm)
  have e1 : M' = A + B := by
    rw [e0, hAB 0 (by omega)]; congr 1
    conv_rhs => rw [← Multiset.map_id B]
    exact Multiset.map_congr rfl fun x _ => tw_zero s x
  obtain ⟨a, b, σ, τ, hab, hσ, hτ, tσ, tτ, hI1, hI2⟩ := m3 A B e1
  refine ⟨a, b, σ, τ, hab, hσ, hτ, fun i hi g => ?_, hI1, hI2⟩
  have := congrFun (hM i hi).2 g
  rw [hAB i hi, Multiset.sum_add, tw_sum] at this
  simp only [WeilDeligneTheory.trc] at this tσ tτ
  rw [← this, Pi.add_apply, ← tσ, ← tτ]
  simp [tw, zpow_natCast]
  rfl

end CharacterDivisionAssembly
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace TwistActionFreeness
open CharacterDivision

variable {K Γ : Type} [Field K] [Group Γ] {n : ℕ}

def twR (s : Γ →* Kˣ) (k : ℤ) (ρ : Γ →* Matrix (Fin n) (Fin n) K) : Γ →* Matrix (Fin n) (Fin n) K where
  toFun g := (((s g) ^ k : Kˣ) : K) • ρ g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, mul_zpow, Units.val_mul, smul_mul_smul_comm]

lemma twR_traceChar (s : Γ →* Kˣ) (k : ℤ) (ρ : Γ →* Matrix (Fin n) (Fin n) K) :
    WeilDeligneTheory.trc (twR s k ρ) = tw s k (WeilDeligneTheory.trc ρ) := by
  funext g; simp [WeilDeligneTheory.trc, twR, tw, Matrix.trace_smul]

lemma irred_twR (s : Γ →* Kˣ) (k : ℤ) {ρ : Γ →* Matrix (Fin n) (Fin n) K} (h : WeilDeligneTheory.Irred ρ) :
    WeilDeligneTheory.Irred (twR s k ρ) := by
  refine ⟨h.1, fun V hV => h.2 V fun g v hv => ?_⟩
  have := V.smul_mem ((((s g) ^ k : Kˣ) : K)⁻¹) (hV g v hv)
  simp only [twR, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_mulVec, smul_smul] at this
  rwa [inv_mul_cancel₀ (Units.ne_zero _), one_smul] at this

theorem twIrr : TwIrr := by
  intro K Γ _ _ s k θ ⟨m, ρ, hρ, e⟩
  exact ⟨m, twR s k ρ, irred_twR s k hρ, by rw [twR_traceChar, e]⟩

lemma det_ne (ρ : Γ →* Matrix (Fin n) (Fin n) K) (g : Γ) : (ρ g).det ≠ 0 := fun h0 => by
  have e : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have := congrArg Matrix.det e
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem twFree : TwFree := by
  intro K Γ _ _ _ s hs k θ ⟨m, ρ, hρ, e⟩ he
  by_contra hk
  have et : WeilDeligneTheory.trc ρ = WeilDeligneTheory.trc (twR s k ρ) := by rw [twR_traceChar, ← e, he]
  obtain ⟨A, B, h1, -, h3⟩ := WeilDeligneTheory.bn' hρ (irred_twR s k hρ) et
  have hA : A.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have key : ∀ g, (s g : K) ^ (k * (m : ℤ)) = 1 := fun g => by
    have h0 := det_ne ρ g
    have := congrArg Matrix.det (h3 g)
    simp only [Matrix.det_mul, twR, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.det_smul,
      Fintype.card_fin] at this
    have h2 : (((s g) ^ k : Kˣ) : K) ^ m = 1 := by
      apply mul_left_cancel₀ (mul_ne_zero hA h0)
      linear_combination -this
    rw [zpow_mul, zpow_natCast]
    simpa using h2
  have hkm : k * (m : ℤ) ≠ 0 := mul_ne_zero hk (by exact_mod_cast hρ.1.ne')
  apply hs (k * (m : ℤ)).natAbs (Int.natAbs_pos.2 hkm)
  ext g
  simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, MonoidHom.one_apply, Units.val_one]
  rcases Int.natAbs_eq (k * (m : ℤ)) with h | h
  · have := key g; rw [h, zpow_natCast] at this; exact this
  · have := key g; rw [h, zpow_neg, zpow_natCast, inv_eq_one] at this; exact this

end TwistActionFreeness
end WeightedShifting
end
end
section
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistStabiliserDivision
variable {K Γ : Type} [Field K] [Group Γ]

def twist (ψ : Γ →* Kˣ) (k : ℕ) (θ : Γ → K) : Γ → K := fun g => (ψ g : K) ^ k * θ g

lemma twist_sum (ψ : Γ →* Kˣ) (k : ℕ) (M : Multiset (Γ → K)) :
    (M.map (twist ψ k)).sum = twist ψ k M.sum := by
  induction M using Multiset.induction_on with
  | empty => funext g; simp [twist]
  | cons θ M ih => funext g; simp [ih, twist, mul_add]

lemma twist_succ (ψ : Γ →* Kˣ) (k : ℕ) (θ : Γ → K) :
    twist ψ (k + 1) θ = twist ψ 1 (twist ψ k θ) := by
  funext g; simp only [twist]; ring

lemma twist_zero (ψ : Γ →* Kˣ) (θ : Γ → K) : twist ψ 0 θ = θ := by
  funext g; simp [twist]

lemma twist_inj (ψ : Γ →* Kˣ) (k : ℕ) : Function.Injective (twist ψ k) := fun θ θ' h =>
  funext fun g => by
    have := congrFun h g
    simp only [twist] at this
    exact mul_left_cancel₀ (pow_ne_zero _ (ψ g).ne_zero) this

lemma irr_dim {θ : Γ → K} (h : θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ) : ∃ d : ℕ, 1 ≤ d ∧ θ 1 = d := by
  obtain ⟨n, ρ, hi, rfl⟩ := h
  exact ⟨n, hi.1, by simp [WeilDeligneTheory.trc]⟩

lemma twR_traceChar (ψ : Γ →* Kˣ) (k : ℕ) {n : ℕ} (ρ : Γ →* Matrix (Fin n) (Fin n) K) :
    WeilDeligneTheory.trc (WeilDeligneTheory.twR (((Units.coeHom K).comp ψ) ^ k) ρ) = twist ψ k (WeilDeligneTheory.trc ρ) := by
  funext g
  simp [twist, WeilDeligneTheory.trc, WeilDeligneTheory.twistRep_apply₅, Matrix.trace_smul, MonoidHom.pow_apply]

lemma irr_twist (ψ : Γ →* Kˣ) (k : ℕ) {θ : Γ → K} (h : θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ) :
    twist ψ k θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ := by
  obtain ⟨n, ρ, hi, rfl⟩ := h
  exact ⟨n, WeilDeligneTheory.twR (((Units.coeHom K).comp ψ) ^ k) ρ, hi.tw _, (twR_traceChar ψ k ρ).symm⟩

lemma dimB [CharZero K] (M : Multiset (Γ → K)) (h : ∀ θ ∈ M, ∃ d : ℕ, 1 ≤ d ∧ θ 1 = d) :
    ∃ D : ℕ, M.sum 1 = D ∧ M.card ≤ D ∧ ∀ θ ∈ M, ∀ d : ℕ, θ 1 = d → d ≤ D := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons θ M ih =>
    obtain ⟨D, h1, h2, h3⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    obtain ⟨d, hd, e⟩ := h θ (Multiset.mem_cons_self _ _)
    refine ⟨d + D, by simp [h1, e], by simp; omega, fun x hx d' hd' => ?_⟩
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · have : (d' : K) = d := hd'.symm.trans e
      have := Nat.cast_injective this
      omega
    · have := h3 x hx d' hd'
      omega

lemma decomp [CharZero K] {n : ℕ} (ρ : Γ →* Matrix (Fin n) (Fin n) K) :
    ∃ M : Multiset (Γ → K), (∀ θ ∈ M, θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ) ∧ M.sum = WeilDeligneTheory.trc ρ ∧ M.card ≤ n ∧
      ∀ θ ∈ M, ∀ d : ℕ, θ 1 = d → d ≤ n := by
  obtain ⟨M, h1, h2, -⟩ := WeilDeligneTheory.IsCharacterWithCoeffsIn.dec (A := ⊤) n _ ⟨ρ, fun _ _ => Algebra.mem_top, rfl⟩
  have h1' : ∀ θ ∈ M, θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ := fun θ hθ => (h1 θ hθ).mem_irreducibleCharacters
  obtain ⟨D, e1, e2, e3⟩ := dimB M fun θ hθ => irr_dim (h1' θ hθ)
  have hD : D = n := by
    have := e1.symm.trans (congrFun h2 1)
    simp [WeilDeligneTheory.trc] at this
    omega
  subst hD
  exact ⟨M, h1', h2, e2, e3⟩


lemma stab [IsAlgClosed K] [CharZero K] (ψ : Γ →* Kˣ) {e : ℕ} {θ : Γ → K} (h : θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ)
    (he : twist ψ e θ = θ) : ∃ d : ℕ, 1 ≤ d ∧ θ 1 = d ∧ ψ ^ (e * d) = 1 := by
  obtain ⟨d, ρ, hi, rfl⟩ := h
  refine ⟨d, hi.1, by simp [WeilDeligneTheory.trc], ?_⟩
  have ht := ((twR_traceChar ψ e ρ).trans he).symm
  obtain ⟨X, Y, hXY, -, hX⟩ := WeilDeligneTheory.bn' hi (hi.tw (((Units.coeHom K).comp ψ) ^ e)) ht
  refine MonoidHom.ext fun g => Units.ext ?_
  simp only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val, Units.val_one]
  have h1 := congrArg Matrix.det (hX g)
  rw [Matrix.det_mul, Matrix.det_mul, WeilDeligneTheory.twistRep_apply₅, Matrix.det_smul, Fintype.card_fin] at h1
  simp only [MonoidHom.pow_apply, MonoidHom.comp_apply, Units.coeHom_apply] at h1
  have hX0 : X.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hXY
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hr0 : (ρ g).det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (show ρ g * ρ g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have h2 : (((ψ g : K) ^ e) ^ d - 1) * (X.det * (ρ g).det) = 0 := by
    linear_combination (-1 : K) * h1
  rw [pow_mul]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (mul_ne_zero hX0 hr0))

theorem div0 : TraceEqOfEqOffCharacterKernel := by
  intro K Γ _ _ _ _ a b ψ A B hψ _ _ hAB
  obtain ⟨MA, a1, a2, a3, a4⟩ := decomp A
  obtain ⟨MB, b1, b2, b3, b4⟩ := decomp B
  have hf : ∀ g, (ψ g : K) * ((A g).trace - (B g).trace) = (A g).trace - (B g).trace := fun g => by
    by_cases h : ψ g = 1
    · simp [h]
    · rw [hAB g h]; simp
  have hsum : (MA.map (twist ψ 1) + MB).sum = (MA + MB.map (twist ψ 1)).sum := by
    rw [Multiset.sum_add, Multiset.sum_add, twist_sum, twist_sum, a2, b2]
    funext g
    have := hf g
    simp only [Pi.add_apply, twist, pow_one, WeilDeligneTheory.trc]
    linear_combination this
  have hE := WeilDeligneTheory.multiset_eq_of_sum_irreducible_eq (fun x hx => by
      rcases Multiset.mem_add.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact irr_twist ψ 1 (a1 y hy)
      · exact b1 x hx)
    (fun x hx => by
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact a1 x hx
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact irr_twist ψ 1 (b1 y hy)) hsum
  have hc : ∀ θ, (MA.count (twist ψ 1 θ) : ℤ) - MB.count (twist ψ 1 θ) =
      (MA.count θ : ℤ) - MB.count θ := fun θ => by
    have := congrArg (Multiset.count (twist ψ 1 θ)) hE
    simp only [Multiset.count_add, Multiset.count_map_eq_count' _ _ (twist_inj ψ 1)] at this
    omega
  have hck : ∀ k θ, (MA.count (twist ψ k θ) : ℤ) - MB.count (twist ψ k θ) =
      (MA.count θ : ℤ) - MB.count θ := by
    intro k
    induction k with
    | zero => intro θ; rw [twist_zero]
    | succ k ih => intro θ; rw [twist_succ, hc, ih]
  have hzero : ∀ θ, MA.count θ = MB.count θ := by
    intro θ
    by_contra hne
    have hmem : ∀ k, twist ψ k θ ∈ (MA + MB).toFinset := fun k => by
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, Multiset.count_add]
      have := hck k θ
      omega
    have hθ : θ ∈ MA + MB := by
      have := hmem 0
      rwa [twist_zero, Multiset.mem_toFinset] at this
    have hirr : θ ∈ WeilDeligneTheory.IrreducibleCharacters K Γ := by
      rcases Multiset.mem_add.1 hθ with h | h
      · exact a1 θ h
      · exact b1 θ h
    have key : ∀ i j, i < j → j ≤ a + b → twist ψ i θ = twist ψ j θ → False := by
      intro i j hlt hj h
      have he : twist ψ (j - i) θ = θ := funext fun g => by
        have := congrFun h g
        simp only [twist] at this ⊢
        have hp : (ψ g : K) ^ j = (ψ g : K) ^ i * (ψ g : K) ^ (j - i) := by
          rw [← pow_add]; congr 1; omega
        rw [hp, mul_assoc] at this
        exact (mul_left_cancel₀ (pow_ne_zero _ (ψ g).ne_zero) this).symm
      obtain ⟨d, hd, hd1, hd2⟩ := stab ψ hirr he
      have hdle : d ≤ a + b := by
        rcases Multiset.mem_add.1 hθ with h | h
        · have := a4 θ h d hd1; omega
        · have := b4 θ h d hd1; omega
      exact hψ ((j - i) * d) (Nat.mul_pos (by omega) hd)
        (by rw [sq]; exact Nat.mul_le_mul (by omega) hdle) hd2
    obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (a + b + 1)) (t := (MA + MB).toFinset) (f := fun k => twist ψ k θ) (by
        rw [Finset.card_range]
        have := Multiset.toFinset_card_le (MA + MB)
        rw [Multiset.card_add] at this
        omega) (fun k _ => hmem k)
    rw [Finset.mem_range] at hi hj
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h (by omega) heq
    · exact key j i h (by omega) heq.symm
  have hM : MA = MB := by
    ext θ
    exact hzero θ
  intro g
  have := congrFun (a2.symm.trans (hM ▸ b2)) g
  simpa [WeilDeligneTheory.trc] using this

end TwistStabiliserDivision
end WeightedShifting
end
end
section
open Finset
open scoped Classical
namespace WeightedShifting
namespace MultisetPowerSums

theorem van {K : Type} [Field K] (u : Finset K) (c : K → K)
    (h : ∀ j : ℕ, j < u.card → ∑ z ∈ u, c z * z ^ j = 0) : ∀ z ∈ u, c z = 0 := by
  classical
  let e := u.equivFin
  let f : Fin u.card → K := fun i => (e.symm i).1
  have hf : Function.Injective f := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hv : (fun i => c (f i)) = 0 := by
    apply Matrix.eq_zero_of_vecMul_eq_zero (M := Matrix.vandermonde f)
    · exact Matrix.det_vandermonde_ne_zero_iff.mpr hf
    · funext j
      simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
      rw [← h j j.2, ← Finset.sum_coe_sort u]
      exact Fintype.sum_equiv e.symm _ _ (fun i => rfl)
  intro z hz
  have := congrFun hv (e ⟨z, hz⟩)
  simpa [f] using this

theorem multiset_map_sum_eq_sum_count_mul {K : Type} [Field K] (s : Multiset K) (u : Finset K) (hu : s.toFinset ⊆ u) (g : K → K) :
    (s.map g).sum = ∑ z ∈ u, (s.count z : K) * g z := by
  classical
  rw [Finset.sum_multiset_map_count]
  simp_rw [nsmul_eq_mul]
  apply Finset.sum_subset hu
  intro z _ hz
  rw [Multiset.count_eq_zero.2 (by simpa using hz)]; simp

theorem multiset_eq_of_power_sums_eq₂ (K : Type) [Field K] [CharZero K] (s t : Multiset K) (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ s.card + t.card → (s.map (· ^ m)).sum = (t.map (· ^ m)).sum) :
    s = t := by
  classical
  set u := s.toFinset ∪ t.toFinset with hu
  have hcard : u.card ≤ s.card + t.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (Multiset.toFinset_card_le _)
      (Multiset.toFinset_card_le _))
  have key := van u (fun z => ((s.count z : K) - (t.count z : K)) * z) fun j hj => by
    have e1 := multiset_map_sum_eq_sum_count_mul s u Finset.subset_union_left (· ^ (j + 1))
    have e2 := multiset_map_sum_eq_sum_count_mul t u Finset.subset_union_right (· ^ (j + 1))
    have e3 := h (j + 1) (by omega) (by omega)
    rw [e1, e2, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e3
    rw [← e3]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  ext z
  by_cases hz : z ∈ u
  · have h0 : z ≠ 0 := by
      rintro rfl
      rcases Finset.mem_union.1 hz with h1 | h1
      · exact hs (Multiset.mem_toFinset.1 h1)
      · exact ht (Multiset.mem_toFinset.1 h1)
    have := key z hz
    rcases mul_eq_zero.1 this with h1 | h1
    · exact_mod_cast sub_eq_zero.1 h1
    · exact absurd h1 h0
  · rw [hu, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset, not_or] at hz
    rw [Multiset.count_eq_zero.2 hz.1, Multiset.count_eq_zero.2 hz.2]

end MultisetPowerSums
end WeightedShifting
end
section
namespace WeightedShifting

theorem traceEqOfEqOffCharacterKernel_holds : TraceEqOfEqOffCharacterKernel := TwistStabiliserDivision.div0

theorem multisetEqOfPowerSumsEq_holds : MultisetEqOfPowerSumsEq := fun K _ _ s t hs ht h => MultisetPowerSums.multiset_eq_of_power_sums_eq₂ K s t hs ht h

end WeightedShifting
end
