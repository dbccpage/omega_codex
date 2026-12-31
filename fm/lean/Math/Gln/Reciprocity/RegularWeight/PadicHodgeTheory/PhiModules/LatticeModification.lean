import Mathlib
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.PositiveSlopeEigenvectors
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
section

open scoped Matrix

namespace PhiModuleTheory.C
namespace LatticeModification₂

section
variable {R D : Type} [CommRing R] [CommRing D] {n : ℕ}

def modifiedLattice (ι : R →+* D) (G : Matrix (Fin n) (Fin n) D) : Submodule R (Fin n → R) where
  carrier := {x | ∃ y : Fin n → D, (fun i => ι (x i)) = G *ᵥ y}
  add_mem' := by
    rintro a b ⟨y, hy⟩ ⟨y', hy'⟩
    refine ⟨y + y', ?_⟩
    rw [Matrix.mulVec_add, ← hy, ← hy']
    funext i; simp
  zero_mem' := ⟨0, by funext i; simp⟩
  smul_mem' := by
    rintro c a ⟨y, hy⟩
    refine ⟨ι c • y, ?_⟩
    rw [Matrix.mulVec_smul, ← hy]
    funext i; simp

theorem mem_modifiedLattice {ι : R →+* D} {G : Matrix (Fin n) (Fin n) D} {x : Fin n → R} :
    x ∈ modifiedLattice ι G ↔ ∃ y : Fin n → D, (fun i => ι (x i)) = G *ᵥ y := Iff.rfl

theorem pow_smul_mem_modifiedLattice {ι : R →+* D} {G G' : Matrix (Fin n) (Fin n) D} {ξ v : D} {τ : R} {h : ℕ}
    (hτ : ι τ = v * ξ) (hG : G * G' = ξ ^ h • (1 : Matrix (Fin n) (Fin n) D)) (x : Fin n → R) :
    τ ^ h • x ∈ modifiedLattice ι G := by
  refine ⟨v ^ h • (G' *ᵥ fun i => ι (x i)), ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hG, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  simp [hτ, mul_pow, mul_assoc]

theorem cancel_left [IsDomain D] {G X Y : Matrix (Fin n) (Fin n) D} (hd : G.det ≠ 0)
    (h : G * X = G * Y) : X = Y := by
  have h1 : G.adjugate * (G * X) = G.adjugate * (G * Y) := by rw [h]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at h1
  ext i j
  have := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hd this
end

section
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : ℕ}

theorem basis_of_le (M : Submodule R (Fin n → R)) (c : R) (hc : c ≠ 0)
    (hM : ∀ x : Fin n → R, c • x ∈ M) : Nonempty (Module.Basis (Fin n) R M) := by
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin n)) M
  have h1 : Module.finrank R M = m := by
    simpa using Module.finrank_eq_card_basis b
  have h2 : Module.finrank R M ≤ n := by
    simpa using Submodule.finrank_le M
  let f : (Fin n → R) →ₗ[R] M := LinearMap.codRestrict M (c • LinearMap.id) fun x => hM x
  have hf : Function.Injective f := by
    intro x y hxy
    have := congrArg Subtype.val hxy
    exact smul_right_injective _ hc this
  have h3 : n ≤ Module.finrank R M := by
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  have : m = n := by omega
  subst this
  exact ⟨b⟩

theorem col_eq (M : Submodule R (Fin n → R)) (b : Module.Basis (Fin n) R M) (x : M) :
    (x : Fin n → R) = (Matrix.of fun i j => (b j : Fin n → R) i) *ᵥ (b.repr x) := by
  have h : (x : Fin n → R) = ∑ j, (b.repr x j) • (b j : Fin n → R) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  funext i
  refine (congrFun h i).trans ?_
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

variable {D L : Type} [CommRing D] [IsDomain D] [Field L]

theorem modif (ι : R →+* D) (th : D →+* L) (hth : ∀ y, th y ≠ 0 → IsUnit y) (ξ v : D)
    (hξ0 : ξ ≠ 0) (hξ : th ξ = 0) (τ : R) (hτ0 : τ ≠ 0) (hτ : ι τ = v * ξ) (h : ℕ)
    (G G' : Matrix (Fin n) (Fin n) D) (hG : G * G' = ξ ^ h • (1 : Matrix (Fin n) (Fin n) D))
    (happ : ∀ g : D, ∃ b d, g = ι b + ξ ^ (h + 1) * d) :
    ∃ (S S' : Matrix (Fin n) (Fin n) R) (γ : GL (Fin n) D),
      S * S' = τ ^ h • (1 : Matrix (Fin n) (Fin n) R) ∧ S.map ι = G * γ.val := by
  have hle := pow_smul_mem_modifiedLattice (ι := ι) hτ hG
  obtain ⟨b⟩ := basis_of_le (modifiedLattice ι G) (τ ^ h) (pow_ne_zero _ hτ0) hle
  set S : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => (b j : Fin n → R) i with hS
  have hcol := col_eq (modifiedLattice ι G) b
  let S' : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
    b.repr ⟨τ ^ h • Pi.single j 1, hle _⟩ i
  have hSS : S * S' = τ ^ h • (1 : Matrix (Fin n) (Fin n) R) := by
    ext i j
    have := congrFun (hcol ⟨τ ^ h • Pi.single j 1, hle _⟩) i
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.mulVec, dotProduct] at this
    refine this.symm.trans ?_
    simp [Pi.single_apply]
  choose y hy using fun j => (b j).2
  let γ0 : Matrix (Fin n) (Fin n) D := Matrix.of fun i j => y j i
  have hSγ : S.map ι = G * γ0 := by
    ext i j
    have := congrFun (hy j) i
    simp only [Matrix.mulVec, dotProduct] at this
    simpa [Matrix.mul_apply, hS, γ0] using this
  choose Yf Zf hYZ using happ
  let Y : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => Yf (G i j)
  let Z : Matrix (Fin n) (Fin n) D := Matrix.of fun i j => Zf (G i j)
  have hGYZ : G = Y.map ι + ξ ^ (h + 1) • Z := by
    ext i j
    simpa [Y, Z] using hYZ (G i j)
  let X : Matrix (Fin n) (Fin n) D := 1 - ξ • (G' * Z)
  have hGX : G * X = Y.map ι := by
    have : G * (ξ • (G' * Z)) = ξ ^ (h + 1) • Z := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hG, Matrix.smul_mul, Matrix.one_mul, smul_smul,
        pow_succ']
    simp only [X]
    rw [Matrix.mul_sub, Matrix.mul_one, this]
    nth_rw 1 [hGYZ]
    simp
  have hYm : ∀ j, (fun i => Y i j) ∈ modifiedLattice ι G := fun j => ⟨fun i => X i j, by
    funext i
    have := congrFun (congrFun hGX i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this.symm⟩
  let W : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => b.repr ⟨_, hYm j⟩ i
  have hYW : Y = S * W := by
    ext i j
    have := congrFun (hcol ⟨_, hYm j⟩) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, W, hS] using this
  have hdet : G.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hG
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ (pow_ne_zero _ hξ0) this.symm
  have hX : X = γ0 * W.map ι := by
    refine cancel_left hdet ?_
    rw [hGX, hYW, Matrix.map_mul, hSγ, Matrix.mul_assoc]
  have hXu : IsUnit X.det := by
    refine hth _ ?_
    have e : X.map th = 1 := by
      ext i j
      simp [X, hξ, Matrix.one_apply, apply_ite th]
    have e2 : th X.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, e, Matrix.det_one]
    rw [e2]
    exact one_ne_zero
  have hγ : IsUnit γ0.det := by
    rw [hX, Matrix.det_mul] at hXu
    exact isUnit_of_mul_isUnit_left hXu
  exact ⟨S, S', Matrix.nonsingInvUnit γ0 hγ, hSS, hSγ⟩
end
end LatticeModification₂
end PhiModuleTheory.C
end
section

open scoped Matrix

namespace PhiModuleTheory.C
namespace DeRhamXiAdicApproximation
open PadicHodge XiDivisibilityLimit

theorem rho_bd {ρ q : ℝ} {n : ℕ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hq0 : 0 < q) (h : ρ ^ 3 = q ^ 2)
    (hn : 2 ≤ n) : ρ ^ n < q ∧ q < ρ := by
  have hq1 : q < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have a1 : 1 ≤ q ^ 2 := one_le_pow₀ hc
    have a2 : ρ ^ 3 < 1 := pow_lt_one₀ hρ0.le hρ1 (by norm_num)
    linarith
  have h2 : q < ρ := by
    by_contra hc
    rw [not_lt] at hc
    have a1 : ρ ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ hρ0.le hc 3
    have a2 : q ^ 3 < q ^ 2 := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by norm_num)
    linarith
  have h3 : ρ ^ 2 < q := by
    have a1 : (ρ ^ 2) ^ 3 < q ^ 3 := by
      have e : (ρ ^ 2) ^ 3 = q ^ 4 := by
        calc (ρ ^ 2) ^ 3 = (ρ ^ 3) ^ 2 := by ring
          _ = q ^ 4 := by rw [h]; ring
      rw [e]
      exact pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 3 hq0.le a1
  exact ⟨(pow_le_pow_of_le_one hρ0.le hρ1.le hn).trans_lt h3, h2⟩

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F]

theorem pi_eq {al : Fl p →+* F} {A : AnnulusRings p F} {j : Ainf p →+* A.B} (hb : IsBase al A j) :
    (A.π : A.B) = p := by
  rw [A.hp, hb.e, pow_one]

theorem approx {A : AnnulusRings p F} {j : Ainf p →+* A.B} {ι : A.B →+* BdRPlus p}
    (hπ : (A.π : A.B) = p) (hι : ∀ a, ι (j a) = aD p a) (g : BdRPlus p) (κ : ℕ) :
    ∃ b d, g = ι b + aD p (xi p) ^ κ * d := by
  obtain ⟨c, r, d, e⟩ := PadicHodge.G.D_bdd g κ
  have h1 : ι ((A.π⁻¹ : A.Bˣ) : A.B) * (p : BdRPlus p) = 1 := by
    rw [← map_natCast ι, ← hπ, ← map_mul]; simp
  have h2 : ι ((A.π⁻¹ : A.Bˣ) : A.B) ^ c * (p : BdRPlus p) ^ c = 1 := by
    rw [← mul_pow, h1, one_pow]
  refine ⟨((A.π⁻¹ : A.Bˣ) : A.B) ^ c * j r, ι ((A.π⁻¹ : A.Bˣ) : A.B) ^ c * d, ?_⟩
  calc g = (ι ((A.π⁻¹ : A.Bˣ) : A.B) ^ c * (p : BdRPlus p) ^ c) * g := by rw [h2, one_mul]
    _ = ι ((A.π⁻¹ : A.Bˣ) : A.B) ^ c * ((p : BdRPlus p) ^ c * g) := by ring
    _ = _ := by
      rw [e, map_mul, map_pow, hι]
      change _ * (_ + aD p (xi p) ^ κ * d) = _
      ring

end DeRhamXiAdicApproximation

open PadicHodge in
theorem tMod (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [IsAlgClosed F] [CharP F p] (h1 : T.AnnulusIndexTheory p F) (h2 : T.AnnulusPrincipalIdeal p F) (h3 : T.AbstractPeriodExists p F) :
    T.ModificationAtXi p F := by
  intro al A j ι hal hb hι
  obtain ⟨hd, _, hirr⟩ := (XiDivisibilityLimit.bd (p := p)).dom
  have := (h1 A).dom
  have := (h1 A).dom1
  have := h2 A
  have hπ := DeRhamXiAdicApproximation.pi_eq hb
  have hq0 : 0 < ‖(p : ℂ_[p])‖ := lt_of_le_of_ne (norm_nonneg _) (XiDivisibilityLimit.norm_prime_ne_zero (p := p)).symm
  obtain ⟨b1, b2⟩ := DeRhamXiAdicApproximation.rho_bd A.ρ0 A.ρ1 hq0 hb.ρ (Fact.out : p.Prime).two_le
  have hx : ‖al (pb p)‖ = ‖(p : ℂ_[p])‖ := (hal.1 _).trans XiDivisibilityLimit.tiltNorm_pFlat₂
  obtain ⟨hu1, u, hu⟩ := h3 A (al (pb p)) (hx ▸ b1) (hx ▸ b2)
  have hj : j (xi p) = (A.π : A.B) - A.tm (al (pb p)) := by
    rw [xi, map_sub, map_natCast, hb.tm, hπ]
  have ht : ι ((u : A.B) * ((A.π : A.B) - A.tm (al (pb p)))) = ι u * aD p (xi p) := by
    rw [map_mul, ← hj, hι.1]
  have hun : IsUnit (A.a1 ((u : A.B) * ((A.π : A.B) - A.tm (al (pb p))))) := by
    rw [map_mul]
    exact (u.isUnit.map A.a1).mul hu1
  refine ⟨(u : A.B) * ((A.π : A.B) - A.tm (al (pb p))), hu, hun, ?_, ?_⟩
  · rw [ht]
    exact (associated_isUnit_mul_left_iff (u.isUnit.map ι)).2 (Associated.refl _)
  · intro n h G G' hG
    refine LatticeModification₂.modif ι (thD p) XiDivisibilityLimit.unit_of_th (aD p (xi p)) (ι u) hirr.ne_zero XiDivisibilityLimit.th_xi
      _ (fun h0 => ?_) ht h G G' hG fun g => DeRhamXiAdicApproximation.approx hπ hι.1 g (h + 1)
    rw [h0, map_zero] at hun
    exact not_isUnit_zero hun

end PhiModuleTheory.C
end
section

open scoped BigOperators Topology
open UniformSpace Filter

namespace PhiModuleTheory.C
noncomputable section
namespace RingNormSynonym

def Syn {R : Type} [CommRing R] (_ν : RingNorm R) : Type := R

variable {R : Type} [CommRing R]

instance instSyn (ν : RingNorm R) : NormedCommRing (Syn ν) :=
  { (ν.toNormedRing : NormedRing R) with mul_comm := mul_comm (G := R) }

def toS (ν : RingNorm R) : R →+* Syn ν := RingHom.id R

theorem norm_toS (ν : RingNorm R) (a : R) : ‖toS ν a‖ = ν a := rfl

def ringNormCompletionHom (ν : RingNorm R) : R →+* Completion (Syn ν) := Completion.coeRingHom.comp (toS ν)

theorem cpl_eq_coe_toS (ν : RingNorm R) (a : R) :
    ringNormCompletionHom ν a = ((toS ν a : Syn ν) : Completion (Syn ν)) := rfl

theorem norm_cpl_eq_ringNorm (ν : RingNorm R) (a : R) : ‖ringNormCompletionHom ν a‖ = ν a := by
  rw [cpl_eq_coe_toS, Completion.norm_coe]
  rfl

theorem exists_norm_sub_cpl_lt (ν : RingNorm R) (f : Completion (Syn ν)) {ε : ℝ} (h : 0 < ε) :
    ∃ r : R, ‖f - ringNormCompletionHom ν r‖ < ε := by
  obtain ⟨r, hr⟩ := Completion.denseRange_coe.exists_dist_lt f h
  exact ⟨r, by rw [dist_eq_norm] at hr; exact hr⟩

theorem isUltrametricDist_completion₂ (ν : RingNorm R) (h : ∀ a b, ν (a + b) ≤ max (ν a) (ν b)) :
    IsUltrametricDist (Completion (Syn ν)) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
    exact h a b

def idm (ν μ : RingNorm R) : Syn ν →+* Syn μ := RingHom.id R

theorem continuous_id_of_ringNorm_le (ν μ : RingNorm R) (h : ∀ a, μ a ≤ ν a) : Continuous (idm ν μ) := by
  apply AddMonoidHomClass.continuous_of_bound (idm ν μ) 1
  intro a
  rw [one_mul]
  exact h a

theorem cont_pow {A B : Type} [NormedCommRing A] [NormedCommRing B] (f : A →+* B) (n : ℕ)
    (hn : 0 < n) (h : ∀ a, ‖f a‖ = ‖a‖ ^ n) : Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 ε, lt_min one_pos hε, fun x hx => ?_⟩
  rw [map_zero, dist_zero_right] at *
  rw [h]
  have h1 : ‖x‖ < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  exact lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg _) h1.le hn.ne') (lt_of_lt_of_le hx (min_le_right _ _))

theorem cont_root {A B : Type} [NormedCommRing A] [NormedCommRing B] (f : A →+* B) (n : ℕ)
    (h : ∀ a, ‖f a‖ ^ n = ‖a‖) : Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε ^ n, pow_pos hε n, fun x hx => ?_⟩
  rw [map_zero, dist_zero_right] at *
  rw [← h x] at hx
  exact lt_of_pow_lt_pow_left₀ n hε.le hx

structure Pre (p : ℕ) (F : Type) [NormedField F] (R : Type) [CommRing R] where
  n1 : RingNorm R
  n2 : RingNorm R
  u1 : ∀ a b, n1 (a + b) ≤ max (n1 a) (n1 b)
  u2 : ∀ a b, n2 (a + b) ≤ max (n2 a) (n2 b)
  ρ : ℝ
  ρ0 : 0 < ρ
  ρ1 : ρ < 1
  hp0 : 0 < p
  φ : R ≃+* R
  tm : F →*₀ R
  π : Rˣ
  hp : (p : R) = π
  nφ : ∀ f, n1 (φ f) = n2 f ^ p
  φtm : ∀ x, φ (tm x) = tm (x ^ p)
  φπ : φ π = π
  term1 : ∀ (c : F) (i : ℤ), n1 (tm c * ((π ^ i : Rˣ) : R)) = ‖c‖ * (ρ ^ p) ^ i
  term2 : ∀ (c : F) (i : ℤ), n2 (tm c * ((π ^ i : Rˣ) : R)) = ‖c‖ * ρ ^ i
  orth1 : ∀ (x : ℤ →₀ F) (i : ℤ), ‖x i‖ * (ρ ^ p) ^ i ≤ n1 (teichmullerDigitSum tm π x)
  orth2 : ∀ (x : ℤ →₀ F) (i : ℤ), ‖x i‖ * ρ ^ i ≤ n2 (teichmullerDigitSum tm π x)
  dense : ∀ (f : R) (ε : ℝ), 0 < ε → ∃ x, n1 (f - teichmullerDigitSum tm π x) < ε ∧ n2 (f - teichmullerDigitSum tm π x) < ε
  carry : ∀ (n : ℕ) (c : Fin n → F) (s : Fin n → ℤ) (C : ℝ), 0 ≤ C → (∀ j, ‖c j‖ ≤ C) →
    ∃ d : ℕ → F, (∀ k, ‖d k‖ ≤ C) ∧ ∀ L : ℕ,
      n1 (∑ j, (s j : R) * tm (c j) - tm (∑ j, (s j : F) * c j) -
        ∑ k ∈ Finset.range L, tm (d k) * (π : R) ^ (k + 1)) ≤ C * (ρ ^ p) ^ (L + 1) ∧
      n2 (∑ j, (s j : R) * tm (c j) - tm (∑ j, (s j : F) * c j) -
        ∑ k ∈ Finset.range L, tm (d k) * (π : R) ^ (k + 1)) ≤ C * ρ ^ (L + 1)

variable {p : ℕ} {F : Type} [NormedField F] (P : Pre p F R)

namespace Pre

def nmax : RingNorm R where
  toFun a := max (P.n1 a) (P.n2 a)
  map_zero' := by simp
  add_le' a b := by
    apply max_le
    · exact (map_add_le_add P.n1 a b).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (map_add_le_add P.n2 a b).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  neg' a := by simp
  mul_le' a b := by
    have h1 := apply_nonneg P.n1 a
    have h2 := apply_nonneg P.n1 b
    have h3 := apply_nonneg P.n2 a
    have h4 := apply_nonneg P.n2 b
    apply max_le
    · exact (map_mul_le_mul P.n1 a b).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) h2 (h1.trans (le_max_left _ _)))
    · exact (map_mul_le_mul P.n2 a b).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) h4 (h3.trans (le_max_right _ _)))
  eq_zero_of_map_eq_zero' a h := by
    have h1 := apply_nonneg P.n1 a
    have h2 : P.n1 a ≤ 0 := (le_max_left (P.n1 a) (P.n2 a)).trans h.le
    exact (map_eq_zero_iff_eq_zero P.n1).1 (le_antisymm h2 h1)

theorem maxNorm_apply (a : R) : P.nmax a = max (P.n1 a) (P.n2 a) := rfl

theorem nmax_add_le_max (a b : R) : P.nmax (a + b) ≤ max (P.nmax a) (P.nmax b) := by
  simp only [maxNorm_apply]
  apply max_le
  · exact (P.u1 a b).trans (max_le_max (le_max_left _ _) (le_max_left _ _))
  · exact (P.u2 a b).trans (max_le_max (le_max_right _ _) (le_max_right _ _))

def outerRadiusRestriction : Completion (Syn P.nmax) →+* Completion (Syn P.n1) :=
  Completion.mapRingHom (idm P.nmax P.n1) (continuous_id_of_ringNorm_le _ _ fun _ => le_max_left _ _)
def innerRadiusRestriction : Completion (Syn P.nmax) →+* Completion (Syn P.n2) :=
  Completion.mapRingHom (idm P.nmax P.n2) (continuous_id_of_ringNorm_le _ _ fun _ => le_max_right _ _)

theorem outerRadiusRestriction_cpl (r : R) : P.outerRadiusRestriction (ringNormCompletionHom P.nmax r) = ringNormCompletionHom P.n1 r := Completion.mapRingHom_coe _ _
theorem innerRadiusRestriction_cpl (r : R) : P.innerRadiusRestriction (ringNormCompletionHom P.nmax r) = ringNormCompletionHom P.n2 r := Completion.mapRingHom_coe _ _
theorem continuous_outerRadiusRestriction : Continuous P.outerRadiusRestriction := Completion.continuous_map
theorem continuous_innerRadiusRestriction : Continuous P.innerRadiusRestriction := Completion.continuous_map

def φS : Syn P.n2 ≃+* Syn P.n1 := P.φ

theorem norm_φS (a : Syn P.n2) : ‖P.φS a‖ = ‖a‖ ^ p := P.nφ a

theorem continuous_frobeniusEquiv : Continuous P.φS.toRingHom := cont_pow _ p P.hp0 P.norm_φS
theorem continuous_frobeniusEquiv_symm : Continuous P.φS.symm.toRingHom := by
  refine cont_root _ p fun a => ?_
  have := P.norm_φS (P.φS.symm a)
  rw [P.φS.apply_symm_apply] at this
  exact this.symm

end Pre

end RingNormSynonym
end
end PhiModuleTheory.C
end
section

open scoped BigOperators Topology
open UniformSpace Filter

namespace PhiModuleTheory.C
noncomputable section
namespace CompletedFrobeniusMap
open RingNormSynonym

variable {R : Type} [CommRing R] {p : ℕ} {F : Type} [NormedField F] (P : Pre p F R)

theorem teichmullerDigitSum_map {S : Type} [CommRing S] (g : R →+* S) (t : F →*₀ R) (t' : F →*₀ S) (π : Rˣ)
    (π' : Sˣ) (h1 : ∀ c, t' c = g (t c)) (h2 : π' = Units.map (g : R →* S) π) (x : ℤ →₀ F) :
    teichmullerDigitSum t' π' x = g (teichmullerDigitSum t π x) := by
  simp only [teichmullerDigitSum, Finsupp.sum, map_sum, map_mul, h1, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_zpow]
  rfl

def φh : Completion (Syn P.n2) ≃+* Completion (Syn P.n1) :=
  Completion.mapRingEquiv P.φS P.continuous_frobeniusEquiv P.continuous_frobeniusEquiv_symm

theorem phi_completion_cpl (r : R) : φh P (ringNormCompletionHom P.n2 r) = ringNormCompletionHom P.n1 (P.φ r) :=
  Completion.mapRingHom_coe P.continuous_frobeniusEquiv r

theorem φh_cont : Continuous (φh P) := Completion.continuous_map

theorem norm_φh (f : Completion (Syn P.n2)) : ‖φh P f‖ = ‖f‖ ^ p := by
  induction f using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (φh_cont P)) (continuous_norm.pow p)
  | ih a =>
    have key : ∀ r : R, ‖φh P (ringNormCompletionHom P.n2 r)‖ = ‖ringNormCompletionHom P.n2 r‖ ^ p := fun r => by
      rw [phi_completion_cpl, norm_cpl_eq_ringNorm, norm_cpl_eq_ringNorm]
      exact P.nφ r
    exact key a

def tmB : F →*₀ Completion (Syn P.nmax) :=
  { toFun := fun c => ringNormCompletionHom P.nmax (P.tm c)
    map_zero' := by simp
    map_one' := by simp
    map_mul' := fun a b => by simp }
def πB : (Completion (Syn P.nmax))ˣ := Units.map (ringNormCompletionHom P.nmax : R →* Completion (Syn P.nmax)) P.π

theorem completedTeichmuller_apply (c : F) : tmB P c = ringNormCompletionHom P.nmax (P.tm c) := rfl
theorem πB_val : (πB P : Completion (Syn P.nmax)) = ringNormCompletionHom P.nmax P.π := rfl

theorem πB_zpow (i : ℤ) :
    ((πB P ^ i : (Completion (Syn P.nmax))ˣ) : Completion (Syn P.nmax)) =
      ringNormCompletionHom P.nmax ((P.π ^ i : Rˣ) : R) := by
  rw [πB, ← map_zpow]
  rfl

theorem dsB (x : ℤ →₀ F) : teichmullerDigitSum (tmB P) (πB P) x = ringNormCompletionHom P.nmax (teichmullerDigitSum P.tm P.π x) :=
  teichmullerDigitSum_map _ _ _ _ _ (fun _ => rfl) rfl x

theorem nm (f : Completion (Syn P.nmax)) : ‖f‖ = max ‖P.outerRadiusRestriction f‖ ‖P.innerRadiusRestriction f‖ := by
  induction f using Completion.induction_on with
  | hp => exact isClosed_eq continuous_norm
            ((continuous_norm.comp P.continuous_outerRadiusRestriction).max (continuous_norm.comp P.continuous_innerRadiusRestriction))
  | ih a =>
    have key : ∀ r : R, ‖ringNormCompletionHom P.nmax r‖ = max ‖P.outerRadiusRestriction (ringNormCompletionHom P.nmax r)‖ ‖P.innerRadiusRestriction (ringNormCompletionHom P.nmax r)‖ :=
      fun r => by
        rw [P.outerRadiusRestriction_cpl, P.innerRadiusRestriction_cpl, norm_cpl_eq_ringNorm, norm_cpl_eq_ringNorm, norm_cpl_eq_ringNorm]
        rfl
    exact key a

theorem hpB : (p : Completion (Syn P.nmax)) = (πB P : Completion (Syn P.nmax)) ^ 1 := by
  rw [pow_one, πB_val, ← P.hp, map_natCast]

theorem frobenius_teichmuller_completed (x : F) : φh P (P.innerRadiusRestriction (tmB P x)) = P.outerRadiusRestriction (tmB P (x ^ p)) := by
  rw [completedTeichmuller_apply, completedTeichmuller_apply, P.innerRadiusRestriction_cpl, P.outerRadiusRestriction_cpl, phi_completion_cpl, P.φtm]

theorem φπB : φh P (P.innerRadiusRestriction (πB P)) = P.outerRadiusRestriction (πB P) := by
  rw [πB_val, P.innerRadiusRestriction_cpl, P.outerRadiusRestriction_cpl, phi_completion_cpl, P.φπ]

theorem term1B (c : F) (i : ℤ) : ‖P.outerRadiusRestriction (tmB P c * ((πB P ^ i : (Completion (Syn P.nmax))ˣ) :
    Completion (Syn P.nmax)))‖ = ‖c‖ * (P.ρ ^ p) ^ i := by
  rw [πB_zpow, completedTeichmuller_apply, ← map_mul, P.outerRadiusRestriction_cpl, norm_cpl_eq_ringNorm, P.term1]

theorem term2B (c : F) (i : ℤ) : ‖P.innerRadiusRestriction (tmB P c * ((πB P ^ i : (Completion (Syn P.nmax))ˣ) :
    Completion (Syn P.nmax)))‖ = ‖c‖ * P.ρ ^ i := by
  rw [πB_zpow, completedTeichmuller_apply, ← map_mul, P.innerRadiusRestriction_cpl, norm_cpl_eq_ringNorm, P.term2]

theorem orth1B (x : ℤ →₀ F) (i : ℤ) :
    ‖x i‖ * (P.ρ ^ p) ^ i ≤ ‖P.outerRadiusRestriction (teichmullerDigitSum (tmB P) (πB P) x)‖ := by
  rw [dsB, P.outerRadiusRestriction_cpl, norm_cpl_eq_ringNorm]
  exact P.orth1 x i

theorem orth2B (x : ℤ →₀ F) (i : ℤ) :
    ‖x i‖ * P.ρ ^ i ≤ ‖P.innerRadiusRestriction (teichmullerDigitSum (tmB P) (πB P) x)‖ := by
  rw [dsB, P.innerRadiusRestriction_cpl, norm_cpl_eq_ringNorm]
  exact P.orth2 x i

theorem denseB (f : Completion (Syn P.nmax)) (ε : ℝ) (h : 0 < ε) :
    ∃ x, ‖f - teichmullerDigitSum (tmB P) (πB P) x‖ < ε := by
  obtain ⟨r, hr⟩ := exists_norm_sub_cpl_lt P.nmax f (half_pos h)
  obtain ⟨x, h1, h2⟩ := P.dense r (ε / 2) (half_pos h)
  refine ⟨x, ?_⟩
  have e : f - teichmullerDigitSum (tmB P) (πB P) x = (f - ringNormCompletionHom P.nmax r) + ringNormCompletionHom P.nmax (r - teichmullerDigitSum P.tm P.π x) := by
    rw [dsB, map_sub]; ring
  rw [e]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_cpl_eq_ringNorm, P.maxNorm_apply]
  linarith [max_lt h1 h2]

theorem dense1B (f : Completion (Syn P.n1)) (ε : ℝ) (h : 0 < ε) :
    ∃ x, ‖f - P.outerRadiusRestriction (teichmullerDigitSum (tmB P) (πB P) x)‖ < ε := by
  obtain ⟨r, hr⟩ := exists_norm_sub_cpl_lt P.n1 f (half_pos h)
  obtain ⟨x, h1, h2⟩ := P.dense r (ε / 2) (half_pos h)
  refine ⟨x, ?_⟩
  have e : f - P.outerRadiusRestriction (teichmullerDigitSum (tmB P) (πB P) x) =
      (f - ringNormCompletionHom P.n1 r) + ringNormCompletionHom P.n1 (r - teichmullerDigitSum P.tm P.π x) := by
    rw [dsB, P.outerRadiusRestriction_cpl, map_sub]; ring
  rw [e]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_cpl_eq_ringNorm]
  linarith

theorem dense2B (f : Completion (Syn P.n2)) (ε : ℝ) (h : 0 < ε) :
    ∃ x, ‖f - P.innerRadiusRestriction (teichmullerDigitSum (tmB P) (πB P) x)‖ < ε := by
  obtain ⟨r, hr⟩ := exists_norm_sub_cpl_lt P.n2 f (half_pos h)
  obtain ⟨x, h1, h2⟩ := P.dense r (ε / 2) (half_pos h)
  refine ⟨x, ?_⟩
  have e : f - P.innerRadiusRestriction (teichmullerDigitSum (tmB P) (πB P) x) =
      (f - ringNormCompletionHom P.n2 r) + ringNormCompletionHom P.n2 (r - teichmullerDigitSum P.tm P.π x) := by
    rw [dsB, P.innerRadiusRestriction_cpl, map_sub]; ring
  rw [e]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_cpl_eq_ringNorm]
  linarith

def rm : ℝ := max (P.ρ ^ p) P.ρ

theorem zero_lt_rm : 0 < rm P := lt_of_lt_of_le P.ρ0 (le_max_right _ _)
theorem rm_lt_one : rm P < 1 :=
  max_lt (pow_lt_one₀ P.ρ0.le P.ρ1 P.hp0.ne') P.ρ1

theorem term_le (c : F) (C : ℝ) (hc : ‖c‖ ≤ C) (k : ℕ) :
    P.nmax (P.tm c * (P.π : R) ^ (k + 1)) ≤ C * rm P ^ (k + 1) := by
  have e : (P.π : R) ^ (k + 1) = ((P.π ^ ((k + 1 : ℕ) : ℤ) : Rˣ) : R) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  have hC : 0 ≤ C := (norm_nonneg c).trans hc
  have hr := (zero_lt_rm P).le
  rw [P.maxNorm_apply, e, P.term1, P.term2, zpow_natCast, zpow_natCast]
  apply max_le
  · exact mul_le_mul hc (pow_le_pow_left₀ (pow_nonneg P.ρ0.le _) (le_max_left _ _) _)
      (pow_nonneg (pow_nonneg P.ρ0.le _) _) hC
  · exact mul_le_mul hc (pow_le_pow_left₀ P.ρ0.le (le_max_right _ _) _)
      (pow_nonneg P.ρ0.le _) hC

theorem tendsto_const_mul_radius_pow (C : ℝ) : Tendsto (fun k : ℕ => C * rm P ^ (k + 1)) atTop (𝓝 0) := by
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (zero_lt_rm P).le (rm_lt_one P)).comp
    (tendsto_add_atTop_nat 1)).const_mul C
  simpa using this

theorem carryB (n : ℕ) (c : Fin n → F) (s : Fin n → ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ j, ‖c j‖ ≤ C) : ∃ d : ℕ → F, (∀ k, ‖d k‖ ≤ C) ∧
    HasSum (fun k => tmB P (d k) * (πB P : Completion (Syn P.nmax)) ^ (1 * (k + 1)))
      (∑ j, (s j : Completion (Syn P.nmax)) * tmB P (c j) - tmB P (∑ j, (s j : F) * c j)) := by
  have : IsUltrametricDist (Completion (Syn P.nmax)) := isUltrametricDist_completion₂ _ P.nmax_add_le_max
  obtain ⟨d, hd, ht⟩ := P.carry n c s C hC hc
  refine ⟨d, hd, ?_⟩
  have eg : ∀ k, tmB P (d k) * (πB P : Completion (Syn P.nmax)) ^ (1 * (k + 1)) =
      ringNormCompletionHom P.nmax (P.tm (d k) * (P.π : R) ^ (k + 1)) := by
    intro k
    rw [one_mul, map_mul, map_pow]
    rfl
  have eT : ∑ j, (s j : Completion (Syn P.nmax)) * tmB P (c j) - tmB P (∑ j, (s j : F) * c j) =
      ringNormCompletionHom P.nmax (∑ j, (s j : R) * P.tm (c j) - P.tm (∑ j, (s j : F) * c j)) := by
    simp only [map_sub, map_sum, map_mul, map_intCast, completedTeichmuller_apply]
  simp only [eg, eT]
  have hs : Summable fun k => ringNormCompletionHom P.nmax (P.tm (d k) * (P.π : R) ^ (k + 1)) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (fun k => ?_) (tendsto_const_mul_radius_pow P C)
    rw [norm_cpl_eq_ringNorm]
    exact term_le P _ _ (hd k) k
  refine (hs.hasSum_iff_tendsto_nat).2 ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) (tendsto_const_mul_radius_pow P C)
  rw [← map_sum, ← map_sub, norm_cpl_eq_ringNorm, ← map_neg_eq_map P.nmax, neg_sub, P.maxNorm_apply]
  obtain ⟨h1, h2⟩ := ht L
  apply max_le
  · exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg P.ρ0.le _) (le_max_left _ _) _) hC)
  · exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.ρ0.le (le_max_right _ _) _) hC)

def toAnnulusRings : AnnulusRings p F where
  B := Completion (Syn P.nmax)
  B1 := Completion (Syn P.n1)
  B2 := Completion (Syn P.n2)
  nB := inferInstance
  nB1 := inferInstance
  nB2 := inferInstance
  cB := inferInstance
  cB1 := inferInstance
  cB2 := inferInstance
  uB := isUltrametricDist_completion₂ _ P.nmax_add_le_max
  uB1 := isUltrametricDist_completion₂ _ P.u1
  uB2 := isUltrametricDist_completion₂ _ P.u2
  e := 1
  he := one_pos
  ρ := P.ρ
  ρ0 := P.ρ0
  ρ1 := P.ρ1
  a1 := P.outerRadiusRestriction
  a2 := P.innerRadiusRestriction
  φ := φh P
  tm := tmB P
  π := πB P
  hp := hpB P
  nm := nm P
  nφ := norm_φh P
  φtm := frobenius_teichmuller_completed P
  φπ := φπB P
  term1 := term1B P
  term2 := term2B P
  orth1 := orth1B P
  orth2 := orth2B P
  dense := denseB P
  dense1 := dense1B P
  dense2 := dense2B P
  carry := carryB P

theorem toAnnulusRings_e : (toAnnulusRings P).e = 1 := rfl
theorem toAnnulusRings_ρ : (toAnnulusRings P).ρ = P.ρ := rfl

def toAnnulusRingHom : R →+* (toAnnulusRings P).B := ringNormCompletionHom P.nmax

theorem norm_jB_eq_max (r : R) : ‖toAnnulusRingHom P r‖ = max (P.n1 r) (P.n2 r) := norm_cpl_eq_ringNorm P.nmax r
theorem jB_teichmuller (c : F) : toAnnulusRingHom P (P.tm c) = (toAnnulusRings P).tm c := rfl

end CompletedFrobeniusMap
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace LocalizedAinfNorm
open PadicHodge

variable (p : ℕ) [Fact p.Prime]

def TeichmullerPrimePowSubmonoid : Submonoid (Ainf p) where
  carrier := {m | ∃ (x : Fl p) (n : ℕ), x ≠ 0 ∧ m = PadicHodge.tm x * (p : Ainf p) ^ n}
  one_mem' := ⟨1, 0, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨x, n, hx, rfl⟩ ⟨y, m, hy, rfl⟩
    exact ⟨x * y, n + m, mul_ne_zero hx hy, by
      have e : PadicHodge.tm (x * y) = PadicHodge.tm x * PadicHodge.tm y := map_mul (WittVector.teichmuller p) x y
      rw [e, pow_add]; ring⟩

abbrev Rg : Type := Localization (TeichmullerPrimePowSubmonoid p)

variable {p}
variable {N : ℝ → Ainf p → ℝ} (hN : AinfGaussNorms N) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
include hN h0 h1

theorem N_m {m : Ainf p} (hm : m ∈ TeichmullerPrimePowSubmonoid p) : ∀ a, N r (m * a) = N r m * N r a := by
  obtain ⟨x, n, hx, rfl⟩ := hm
  intro a
  have e := hN.trm r x n 1 h0 h1
  rw [mul_one, hN.one r h0 h1, mul_one] at e
  rw [hN.trm r x n a h0 h1, e]

theorem N_pos {m : Ainf p} (hm : m ∈ TeichmullerPrimePowSubmonoid p) : 0 < N r m := by
  obtain ⟨x, n, hx, rfl⟩ := hm
  have e := hN.trm r x n 1 h0 h1
  rw [mul_one, hN.one r h0 h1, mul_one] at e
  rw [e]
  exact mul_pos (tiltNorm_pos hx) (pow_pos h0 n)

theorem N_nn (a : Ainf p) : 0 ≤ N r a := (hN.nonneg r a h0 h1).1

def nu (f : Rg p) : ℝ :=
  Localization.liftOn f (fun a m => N r a / N r (m : Ainf p)) (by
    intro a c b d h
    obtain ⟨k, hk⟩ := (Localization.r_iff_exists).1 h
    have e := congrArg (N r) hk
    simp only at e
    rw [N_m hN h0 h1 k.2, N_m hN h0 h1 k.2, N_m hN h0 h1 d.2, N_m hN h0 h1 b.2] at e
    have e' := mul_left_cancel₀ (N_pos hN h0 h1 k.2).ne' e
    have hb := (N_pos hN h0 h1 b.2).ne'
    have hd := (N_pos hN h0 h1 d.2).ne'
    rw [div_eq_div_iff hb hd]
    linarith)

theorem nu_mk (a : Ainf p) (m : TeichmullerPrimePowSubmonoid p) :
    nu hN h0 h1 (Localization.mk a m) = N r a / N r (m : Ainf p) :=
  Localization.liftOn_mk _ _ _ _

theorem nu_nn (f : Rg p) : 0 ≤ nu hN h0 h1 f := by
  induction f using Localization.induction_on with
  | H x =>
    rw [nu_mk]
    exact div_nonneg (N_nn hN h0 h1 _) (N_pos hN h0 h1 x.2.2).le

theorem nu_add (f g : Rg p) :
    nu hN h0 h1 (f + g) ≤ max (nu hN h0 h1 f) (nu hN h0 h1 g) := by
  induction f using Localization.induction_on with
  | H x =>
  induction g using Localization.induction_on with
  | H y =>
    obtain ⟨a, m⟩ := x
    obtain ⟨b, k⟩ := y
    have hm := N_pos hN h0 h1 m.2
    have hk := N_pos hN h0 h1 k.2
    simp only
    rw [Localization.add_mk, nu_mk, nu_mk, nu_mk, Submonoid.coe_mul, N_m hN h0 h1 m.2,
      div_le_iff₀ (mul_pos hm hk)]
    refine (hN.add r _ _ h0 h1).trans ?_
    rw [N_m hN h0 h1 m.2, N_m hN h0 h1 k.2, max_mul_of_nonneg _ _ (mul_pos hm hk).le]
    apply max_le
    · apply le_max_of_le_right
      apply le_of_eq
      field_simp
    · apply le_max_of_le_left
      apply le_of_eq
      field_simp

theorem nu_mul (f g : Rg p) : nu hN h0 h1 (f * g) ≤ nu hN h0 h1 f * nu hN h0 h1 g := by
  induction f using Localization.induction_on with
  | H x =>
  induction g using Localization.induction_on with
  | H y =>
    obtain ⟨a, m⟩ := x
    obtain ⟨b, k⟩ := y
    have hm := N_pos hN h0 h1 m.2
    have hk := N_pos hN h0 h1 k.2
    simp only
    rw [Localization.mk_mul, nu_mk, nu_mk, nu_mk, Submonoid.coe_mul, N_m hN h0 h1 m.2,
      div_mul_div_comm]
    exact div_le_div_of_nonneg_right (hN.mul r a b h0 h1) (mul_pos hm hk).le

theorem nu_neg (f : Rg p) : nu hN h0 h1 (-f) = nu hN h0 h1 f := by
  induction f using Localization.induction_on with
  | H x =>
    rw [Localization.neg_mk, nu_mk, nu_mk, hN.neg r _ h0 h1]

theorem nu_zero : nu hN h0 h1 (0 : Rg p) = 0 := by
  rw [← Localization.mk_zero (1 : TeichmullerPrimePowSubmonoid p), nu_mk, (hN.zero r 0 h0 h1).2 rfl, zero_div]

theorem nu_eq (f : Rg p) (h : nu hN h0 h1 f = 0) : f = 0 := by
  induction f using Localization.induction_on with
  | H x =>
    obtain ⟨a, m⟩ := x
    have hm := N_pos hN h0 h1 m.2
    simp only at h ⊢
    rw [nu_mk, div_eq_zero_iff] at h
    rcases h with h | h
    · rw [(hN.zero r a h0 h1).1 h, Localization.mk_zero]
    · exact absurd h hm.ne'

def nR : RingNorm (Rg p) where
  toFun := nu hN h0 h1
  map_zero' := nu_zero hN h0 h1
  add_le' f g := (nu_add hN h0 h1 f g).trans (max_le_add_of_nonneg (nu_nn hN h0 h1 f) (nu_nn hN h0 h1 g))
  neg' := nu_neg hN h0 h1
  mul_le' := nu_mul hN h0 h1
  eq_zero_of_map_eq_zero' := nu_eq hN h0 h1

theorem nR_apply (f : Rg p) : nR hN h0 h1 f = nu hN h0 h1 f := rfl

theorem nu_alg (a : Ainf p) : nu hN h0 h1 (algebraMap (Ainf p) (Rg p) a) = N r a := by
  rw [← Localization.mk_one_eq_algebraMap, nu_mk, Submonoid.coe_one, hN.one r h0 h1, div_one]

theorem nu_m_mul {m : Ainf p} (hm : m ∈ TeichmullerPrimePowSubmonoid p) (f : Rg p) :
    nu hN h0 h1 (algebraMap (Ainf p) (Rg p) m * f) = N r m * nu hN h0 h1 f := by
  induction f using Localization.induction_on with
  | H x =>
    obtain ⟨a, k⟩ := x
    simp only
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, nu_mk, nu_mk,
      N_m hN h0 h1 hm, mul_div_assoc]

end LocalizedAinfNorm
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace LocalizedAinfFrobenius
open PadicHodge LocalizedAinfNorm

variable {p : ℕ} [Fact p.Prime]

abbrev jA : Ainf p →+* Rg p := algebraMap (Ainf p) (Rg p)

theorem teichmuller_mul_tilt (x y : Fl p) : PadicHodge.tm (x * y) = PadicHodge.tm x * PadicHodge.tm y :=
  map_mul (WittVector.teichmuller p) x y
theorem teichmuller_one_eq_one : PadicHodge.tm (1 : Fl p) = 1 := map_one (WittVector.teichmuller p)
theorem teichmuller_zero_eq_zero : PadicHodge.tm (0 : Fl p) = 0 := by simp
theorem teichmuller_pow_tilt (x : Fl p) (n : ℕ) : PadicHodge.tm (x ^ n) = PadicHodge.tm x ^ n :=
  map_pow (WittVector.teichmuller p) x n

theorem teichmuller_mem_submonoid {x : Fl p} (hx : x ≠ 0) : PadicHodge.tm x ∈ TeichmullerPrimePowSubmonoid p := ⟨x, 0, hx, by simp⟩
theorem p_mem : (p : Ainf p) ∈ TeichmullerPrimePowSubmonoid p := ⟨1, 1, one_ne_zero, by simp [teichmuller_one_eq_one]⟩

theorem unit_of_mem {m : Ainf p} (hm : m ∈ TeichmullerPrimePowSubmonoid p) : IsUnit (jA m) :=
  IsLocalization.map_units (Rg p) (⟨m, hm⟩ : TeichmullerPrimePowSubmonoid p)

theorem mk_spec (a : Ainf p) (m : TeichmullerPrimePowSubmonoid p) : jA (m : Ainf p) * Localization.mk a m = jA a := by
  rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp⟩

section tilt
variable {F : Type} [NontriviallyNormedField F] {al : Fl p →+* F} (ha : IsTilt al)
include ha

theorem tiltEmbedding_injective : Function.Injective al := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have := ha.1 x
  rw [hx, norm_zero] at this
  exact (tiltNorm_eq_zero_iff x).1 this.symm

theorem rep (y : F) : ∃ u v : Fl p, v ≠ 0 ∧ al u = y * al v := by
  by_cases h : ‖y‖ ≤ 1
  · obtain ⟨u, hu⟩ := ha.2 y h
    exact ⟨u, 1, one_ne_zero, by simp [hu]⟩
  · have hy : y ≠ 0 := by
      rintro rfl
      simp at h
    have h' : ‖y⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.1 h).le
    obtain ⟨v, hv⟩ := ha.2 _ h'
    refine ⟨1, v, ?_, by simp [hv, hy]⟩
    rintro rfl
    simp at hv
    exact hy hv.symm

def tmF (y : F) : Rg p :=
  Localization.mk (PadicHodge.tm (rep ha y).choose)
    ⟨PadicHodge.tm (rep ha y).choose_spec.choose, teichmuller_mem_submonoid (rep ha y).choose_spec.choose_spec.1⟩

theorem teichmuller_mul_fractionTeichmuller (y : F) {u v : Fl p} (h : al u = y * al v) :
    jA (PadicHodge.tm v) * tmF ha y = jA (PadicHodge.tm u) := by
  obtain ⟨hv0, hu0⟩ := (rep ha y).choose_spec.choose_spec
  set u0 := (rep ha y).choose
  set v0 := (rep ha y).choose_spec.choose
  have e : v * u0 = u * v0 := by
    apply tiltEmbedding_injective ha
    rw [map_mul, map_mul, h, hu0]
    ring
  have e2 := mk_spec (PadicHodge.tm u0) ⟨PadicHodge.tm v0, teichmuller_mem_submonoid hv0⟩
  have hu : IsUnit (jA (PadicHodge.tm v0)) := unit_of_mem (teichmuller_mem_submonoid hv0)
  apply hu.mul_left_cancel
  change _ * (_ * Localization.mk (PadicHodge.tm u0) ⟨PadicHodge.tm v0, teichmuller_mem_submonoid hv0⟩) = _
  have e3 : PadicHodge.tm v * PadicHodge.tm u0 = PadicHodge.tm v0 * PadicHodge.tm u := by
    rw [← teichmuller_mul_tilt, ← teichmuller_mul_tilt, e, mul_comm]
  have e4 := congrArg (jA (p := p)) e3
  rw [map_mul, map_mul] at e4
  rw [mul_left_comm, e2]
  exact e4

theorem fractionTeichmuller_unique (y : F) {u v : Fl p} {t : Rg p} (hv : v ≠ 0) (h : al u = y * al v)
    (ht : jA (PadicHodge.tm v) * t = jA (PadicHodge.tm u)) : tmF ha y = t :=
  (unit_of_mem (teichmuller_mem_submonoid hv)).mul_left_cancel ((teichmuller_mul_fractionTeichmuller ha y h).trans ht.symm)

def tmR : F →*₀ Rg p where
  toFun := tmF ha
  map_zero' := fractionTeichmuller_unique ha 0 (u := 0) (v := 1) one_ne_zero (by simp) (by simp)
  map_one' := fractionTeichmuller_unique ha 1 (u := 1) (v := 1) one_ne_zero (by simp) (by simp)
  map_mul' y z := by
    obtain ⟨u, v, hv, h⟩ := rep ha y
    obtain ⟨u', v', hv', h'⟩ := rep ha z
    refine fractionTeichmuller_unique ha _ (u := u * u') (v := v * v') (mul_ne_zero hv hv')
      (by rw [map_mul, map_mul, h, h']; ring) ?_
    have e1 := teichmuller_mul_fractionTeichmuller ha y h
    have e2 := teichmuller_mul_fractionTeichmuller ha z h'
    rw [teichmuller_mul_tilt, teichmuller_mul_tilt, map_mul, map_mul, ← e1, ← e2]
    ring

theorem teichmuller_mul_localizedTeichmuller (y : F) {u v : Fl p} (h : al u = y * al v) :
    jA (PadicHodge.tm v) * tmR ha y = jA (PadicHodge.tm u) := teichmuller_mul_fractionTeichmuller ha y h

theorem localizedTeichmuller_tiltEmbedding (x : Fl p) : tmR ha (al x) = jA (PadicHodge.tm x) :=
  fractionTeichmuller_unique ha _ (u := x) (v := 1) one_ne_zero (by simp) (by simp [teichmuller_one_eq_one])

variable {N : ℝ → Ainf p → ℝ} (hN : AinfGaussNorms N) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
include hN h0 h1

omit ha in
theorem gaussNorm_teichmuller₂ (x : Fl p) : N r (PadicHodge.tm x) = nF x := by
  have e := hN.trm r x 0 1 h0 h1
  rwa [pow_zero, mul_one, mul_one, pow_zero, mul_one, hN.one r h0 h1, mul_one] at e

theorem localizedNorm_teichmuller_mul (y : F) (f : Rg p) : nu hN h0 h1 (tmR ha y * f) = ‖y‖ * nu hN h0 h1 f := by
  obtain ⟨u, v, hv, h⟩ := rep ha y
  have e : jA (PadicHodge.tm v) * (tmR ha y * f) = jA (PadicHodge.tm u) * f := by
    rw [← mul_assoc, teichmuller_mul_localizedTeichmuller ha y h]
  by_cases hu : u = 0
  · have hy : y = 0 := by
      rw [hu, map_zero] at h
      have : al v ≠ 0 := fun e => hv (tiltEmbedding_injective ha (by simpa using e))
      exact (mul_eq_zero.1 h.symm).resolve_right this
    rw [hy]
    simp [nu_zero hN h0 h1]
  have e2 := congrArg (nu hN h0 h1) e
  rw [nu_m_mul hN h0 h1 (teichmuller_mem_submonoid hv), nu_m_mul hN h0 h1 (teichmuller_mem_submonoid hu), gaussNorm_teichmuller₂ hN h0 h1,
    gaussNorm_teichmuller₂ hN h0 h1] at e2
  have e3 : nF u = ‖y‖ * nF v := by
    rw [← ha.1, ← ha.1, h, norm_mul]
  rw [e3, mul_assoc] at e2
  have hv' := (tiltNorm_pos hv).ne'
  have : nF v * nu hN h0 h1 (tmR ha y * f) = nF v * (‖y‖ * nu hN h0 h1 f) := by
    rw [e2]; ring
  exact mul_left_cancel₀ hv' this

end tilt

def piR : (Rg p)ˣ := (unit_of_mem (p_mem (p := p))).unit

theorem primeUnit_val : ((piR : (Rg p)ˣ) : Rg p) = jA (p : Ainf p) := IsUnit.unit_spec _

section pi
variable {N : ℝ → Ainf p → ℝ} (hN : AinfGaussNorms N) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
include hN h0 h1

theorem N_p : N r (p : Ainf p) = r := by
  have e := hN.trm r 1 1 1 h0 h1
  rw [teichmuller_one_eq_one, one_mul, pow_one, mul_one, tiltNorm_one₃, one_mul, pow_one, hN.one r h0 h1, mul_one] at e
  exact e

theorem nu_pi_mul (f : Rg p) : nu hN h0 h1 ((piR : (Rg p)ˣ) * f) = r * nu hN h0 h1 f := by
  rw [primeUnit_val, nu_m_mul hN h0 h1 p_mem, N_p hN h0 h1]

theorem nu_zpow_mul (i : ℤ) (f : Rg p) :
    nu hN h0 h1 (((piR ^ i : (Rg p)ˣ) : Rg p) * f) = r ^ i * nu hN h0 h1 f := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, zpow_add_one₀ h0.ne', mul_comm (piR ^ (i : ℤ)), Units.val_mul, mul_assoc,
      nu_pi_mul hN h0 h1, ih]
    ring
  | pred i ih =>
    have e := nu_pi_mul hN h0 h1 (((piR ^ (-(i : ℤ) - 1) : (Rg p)ˣ) : Rg p) * f)
    rw [← mul_assoc, ← Units.val_mul, ← zpow_one_add, show 1 + (-(i : ℤ) - 1) = -(i : ℤ) by ring,
      ih] at e
    rw [zpow_sub_one₀ h0.ne']
    field_simp
    linarith

theorem nu_one : nu hN h0 h1 (1 : Rg p) = 1 := by
  rw [← map_one (jA (p := p)), nu_alg hN h0 h1, hN.one r h0 h1]

end pi

def φE : Ainf p ≃+* Ainf p :=
  RingEquiv.ofBijective (φA : Ainf p →ₐ[ℤ_[p]] Ainf p).toRingHom
    ⟨WittVector.map_injective _ (bijective_frobenius (Fl p) p).1,
     WittVector.map_surjective _ (bijective_frobenius (Fl p) p).2⟩

theorem φE_apply (a : Ainf p) : φE a = φA a := rfl

theorem frobenius_teichmuller₃ (x : Fl p) : φE (PadicHodge.tm x) = PadicHodge.tm (x ^ p) := by
  simp [φE_apply, φA, WittVector.map_teichmuller, frobenius_def]

theorem φE_p : φE (p : Ainf p) = p := map_natCast _ _

theorem φE_mem {m : Ainf p} : m ∈ TeichmullerPrimePowSubmonoid p → φE m ∈ TeichmullerPrimePowSubmonoid p := by
  rintro ⟨x, n, hx, rfl⟩
  exact ⟨x ^ p, n, pow_ne_zero _ hx, by rw [map_mul, map_pow, frobenius_teichmuller₃, φE_p]⟩

theorem φE_map : (TeichmullerPrimePowSubmonoid p).map (φE (p := p)).toMonoidHom = TeichmullerPrimePowSubmonoid p := by
  apply le_antisymm
  · rintro _ ⟨m, hm, rfl⟩
    exact φE_mem hm
  · rintro _ ⟨x, n, hx, rfl⟩
    obtain ⟨z, rfl⟩ := (bijective_frobenius (Fl p) p).2 x
    refine ⟨PadicHodge.tm z * (p : Ainf p) ^ n, ⟨z, n, ?_, rfl⟩, ?_⟩
    · rintro rfl
      exact hx (map_zero _)
    · change φE _ = _
      rw [map_mul, map_pow, frobenius_teichmuller₃, φE_p, frobenius_def]

def φR : Rg p ≃+* Rg p := 
  IsLocalization.ringEquivOfRingEquiv (Rg p) (Rg p) (φE (p := p)) (φE_map (p := p))

theorem φR_alg (a : Ainf p) : φR (jA a) = jA (φE a) :=
  IsLocalization.ringEquivOfRingEquiv_eq (φE_map (p := p)) a

section phi
variable {N : ℝ → Ainf p → ℝ} (hN : AinfGaussNorms N) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
  (h0' : 0 < r ^ p) (h1' : r ^ p < 1)
include hN

theorem nu_φR (f : Rg p) : nu hN h0' h1' (φR f) = nu hN h0 h1 f ^ p := by
  induction f using Localization.induction_on with
  | H x =>
    obtain ⟨a, m⟩ := x
    have e := congrArg φR (mk_spec a m)
    rw [map_mul, φR_alg, φR_alg] at e
    have e2 := congrArg (nu hN h0' h1') e
    rw [nu_m_mul hN h0' h1' (φE_mem m.2), nu_alg hN h0' h1', φE_apply, φE_apply,
      hN.phi r _ h0 h1, hN.phi r _ h0 h1] at e2
    simp only
    rw [nu_mk hN h0 h1, div_pow, eq_div_iff (pow_pos (N_pos hN h0 h1 m.2) p).ne', mul_comm]
    exact e2

end phi

theorem φR_pi : φR ((piR : (Rg p)ˣ) : Rg p) = ((piR : (Rg p)ˣ) : Rg p) := by
  rw [primeUnit_val, φR_alg, φE_p]

theorem frobenius_localizedTeichmuller {F : Type} [NontriviallyNormedField F] {al : Fl p →+* F} (ha : IsTilt al) (y : F) :
    φR (tmR ha y) = tmR ha (y ^ p) := by
  obtain ⟨u, v, hv, h⟩ := rep ha y
  have e := congrArg φR (teichmuller_mul_localizedTeichmuller ha y h)
  rw [map_mul, φR_alg, φR_alg, frobenius_teichmuller₃, frobenius_teichmuller₃] at e
  have e2 : al (u ^ p) = y ^ p * al (v ^ p) := by
    rw [map_pow, map_pow, h, mul_pow]
  exact ((fractionTeichmuller_unique ha _ (pow_ne_zero p hv) e2 e)).symm

end LocalizedAinfFrobenius
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace LocalizedAinfDigitSums
open PadicHodge LocalizedAinfNorm LocalizedAinfFrobenius

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] {al : Fl p →+* F}
  (ha : IsTilt al)

def dsR (x : ℤ →₀ F) : Rg p := teichmullerDigitSum (tmR ha) piR x

theorem dsR_range (x : ℤ →₀ F) (K L : ℕ) (hs : ∀ i, x i ≠ 0 → ∃ k < L, i = (k : ℤ) - K) :
    dsR ha x = ∑ k ∈ Finset.range L,
      tmR ha (x ((k : ℤ) - K)) * ((piR ^ ((k : ℤ) - K) : (Rg p)ˣ) : Rg p) := by
  have hsub : x.support ⊆ (Finset.range L).image fun k : ℕ => (k : ℤ) - K := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := hs i (Finsupp.mem_support_iff.1 hi)
    exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
  rw [dsR, teichmullerDigitSum, Finsupp.sum_of_support_subset x hsub _ (by simp), Finset.sum_image]
  intro a _ b _ h
  simpa using h

def fz (g : ℕ → F) (K L : ℕ) : ℤ →₀ F :=
  Finsupp.onFinset ((Finset.range L).image fun k : ℕ => (k : ℤ) - K)
    (fun i => if 0 ≤ i + K ∧ (i + K).toNat < L then g (i + K).toNat else 0) (by
      intro i hi
      by_cases h : 0 ≤ i + K ∧ (i + K).toNat < L
      · refine Finset.mem_image.2 ⟨(i + K).toNat, Finset.mem_range.2 h.2, ?_⟩
        rw [Int.toNat_of_nonneg h.1]
        ring
      · simp [h] at hi)

omit [Fact p.Prime] in
theorem fz_apply (g : ℕ → F) (K L k : ℕ) (hk : k < L) : fz g K L ((k : ℤ) - K) = g k := by
  simp [fz, hk]

theorem fz_supp (g : ℕ → F) (K L : ℕ) (i : ℤ) (h : fz g K L i ≠ 0) :
    ∃ k < L, i = (k : ℤ) - K := by
  have : i ∈ (fz g K L).support := Finsupp.mem_support_iff.2 h
  have h2 := Finsupp.support_onFinset_subset this
  obtain ⟨k, hk, e⟩ := Finset.mem_image.1 h2
  exact ⟨k, Finset.mem_range.1 hk, e.symm⟩

theorem pi_clear (k K : ℕ) : jA ((p : Ainf p) ^ K) * ((piR ^ ((k : ℤ) - K) : (Rg p)ˣ) : Rg p) =
    jA ((p : Ainf p) ^ k) := by
  have e : ∀ n : ℕ, jA ((p : Ainf p) ^ n) = ((piR ^ (n : ℤ) : (Rg p)ˣ) : Rg p) := by
    intro n
    rw [map_pow, ← primeUnit_val, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [e, e, ← Units.val_mul, ← zpow_add]
  simp

theorem jA_teichmuller_mul_pow_mul_eq (c u : Fl p) (y : F) (h : al u = y * al c) (k K : ℕ) :
    jA (PadicHodge.tm c * (p : Ainf p) ^ K) * (tmR ha y * ((piR ^ ((k : ℤ) - K) : (Rg p)ˣ) : Rg p)) =
      jA (PadicHodge.tm u * (p : Ainf p) ^ k) := by
  rw [map_mul, map_mul (jA (p := p)) (PadicHodge.tm u), ← teichmuller_mul_localizedTeichmuller ha y h, ← pi_clear k K]
  ring

theorem clear_sum (c : Fl p) (K L : ℕ) (x : ℤ →₀ F) (y : ℕ → Fl p)
    (hs : ∀ i, x i ≠ 0 → ∃ k < L, i = (k : ℤ) - K)
    (hy : ∀ k < L, al (y k) = x ((k : ℤ) - K) * al c) :
    jA (PadicHodge.tm c * (p : Ainf p) ^ K) * dsR ha x =
      jA (∑ k ∈ Finset.range L, PadicHodge.tm (y k) * (p : Ainf p) ^ k) := by
  rw [dsR_range ha x K L hs, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun k hk => jA_teichmuller_mul_pow_mul_eq ha c (y k) _ (hy k (Finset.mem_range.1 hk)) k K

include ha in
theorem common (S : Finset ℤ) (x : ℤ → F) :
    ∃ w : Fl p, w ≠ 0 ∧ ∀ j ∈ S, ∃ y, al y = x j * al w := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert j S _ ih =>
    obtain ⟨w, hw, h⟩ := ih
    obtain ⟨u, v, hv, e⟩ := rep ha (x j)
    refine ⟨w * v, mul_ne_zero hw hv, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨u * w, by rw [map_mul, map_mul, e]; ring⟩
    · obtain ⟨y, hy⟩ := h i hi
      exact ⟨y * v, by rw [map_mul, map_mul, hy]; ring⟩

theorem teichmuller_mul_pow_mem_submonoid (c : Fl p) (hc : c ≠ 0) (K : ℕ) : PadicHodge.tm c * (p : Ainf p) ^ K ∈ TeichmullerPrimePowSubmonoid p :=
  ⟨c, K, hc, rfl⟩

variable {N : ℝ → Ainf p → ℝ} (hN : AinfGaussNorms N) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
include hN h0 h1

omit ha in
theorem N_M (c : Fl p) (K : ℕ) : N r (PadicHodge.tm c * (p : Ainf p) ^ K) = nF c * r ^ K := by
  have e := hN.trm r c K 1 h0 h1
  rwa [mul_one, hN.one r h0 h1, mul_one] at e

theorem norm_digit_mul_le_norm_digitSum (x : ℤ →₀ F) (i : ℤ) : ‖x i‖ * r ^ i ≤ nu hN h0 h1 (dsR ha x) := by
  classical
  by_cases hi : x i = 0
  · rw [hi, norm_zero, zero_mul]
    exact nu_nn hN h0 h1 _
  obtain ⟨w, hw, hc⟩ := common ha x.support x
  have hall : ∀ j, ∃ y, al y = x j * al w := by
    intro j
    by_cases hj : j ∈ x.support
    · exact hc j hj
    · exact ⟨0, by rw [Finsupp.notMem_support_iff.1 hj]; simp⟩
  choose y hy using hall
  set K := x.support.sup Int.natAbs + 1 with hK
  have hb : ∀ j, x j ≠ 0 → j.natAbs < K := by
    intro j hj
    have := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 hj)
    omega
  have hs : ∀ j, x j ≠ 0 → ∃ k < 2 * K, j = (k : ℤ) - K := by
    intro j hj
    have := hb j hj
    refine ⟨(j + K).toNat, by omega, by omega⟩
  have e := clear_sum ha w K (2 * K) x (fun k => y ((k : ℤ) - K)) hs (fun k _ => hy _)
  have e2 := congrArg (nu hN h0 h1) e
  rw [nu_m_mul hN h0 h1 (teichmuller_mul_pow_mem_submonoid w hw K), nu_alg hN h0 h1, N_M hN h0 h1] at e2
  obtain ⟨k, hk, rfl⟩ := hs i hi
  have ho := hN.orth r (2 * K) (fun k => y ((k : ℤ) - K)) 0 k h0 h1 hk
  rw [mul_zero, add_zero, ← e2] at ho
  have hn : nF (y ((k : ℤ) - K)) = ‖x ((k : ℤ) - K)‖ * nF w := by
    rw [← ha.1, hy, norm_mul, ha.1]
  rw [hn] at ho
  have hp : r ^ k = r ^ ((k : ℤ) - K) * r ^ K := by
    rw [← zpow_natCast r K, ← zpow_add₀ h0.ne', sub_add_cancel, zpow_natCast]
  rw [hp] at ho
  have hpos : 0 < nF w * r ^ K := mul_pos (tiltNorm_pos hw) (pow_pos h0 K)
  refine le_of_mul_le_mul_left ?_ hpos
  calc nF w * r ^ K * (‖x ((k : ℤ) - K)‖ * r ^ ((k : ℤ) - K))
      = ‖x ((k : ℤ) - K)‖ * nF w * (r ^ ((k : ℤ) - K) * r ^ K) := by ring
    _ ≤ _ := ho

theorem tail_le (a : Ainf p) (c : Fl p) (hc : c ≠ 0) (K L : ℕ) (x : ℕ → Fl p) (b : Ainf p)
    (f : Rg p) (hf : jA (PadicHodge.tm c * (p : Ainf p) ^ K) * f = jA a)
    (hb : a = ∑ k ∈ Finset.range L, PadicHodge.tm (x k) * (p : Ainf p) ^ k + (p : Ainf p) ^ L * b) :
    nu hN h0 h1 (f - dsR ha (fz (fun k => al (x k) / al c) K L)) ≤
      r ^ L / (nF c * r ^ K) := by
  have hac : al c ≠ 0 := fun e => hc (tiltEmbedding_injective ha (by simpa using e))
  have e := clear_sum ha c K L (fz (fun k => al (x k) / al c) K L) x (fz_supp _ K L)
    (fun k hk => by rw [fz_apply _ K L k hk, div_mul_cancel₀ _ hac])
  have e2 : jA (PadicHodge.tm c * (p : Ainf p) ^ K) * (f - dsR ha (fz (fun k => al (x k) / al c) K L)) =
      jA ((PadicHodge.tm 1 * (p : Ainf p) ^ L) * b) := by
    rw [mul_sub, hf, e, ← map_sub, hb, teichmuller_one_eq_one, one_mul, add_sub_cancel_left]
  have e3 := congrArg (nu hN h0 h1) e2
  rw [nu_m_mul hN h0 h1 (teichmuller_mul_pow_mem_submonoid c hc K), nu_alg hN h0 h1, N_M hN h0 h1, hN.trm r 1 L b h0 h1,
    tiltNorm_one₃, one_mul] at e3
  have hpos : 0 < nF c * r ^ K := mul_pos (tiltNorm_pos hc) (pow_pos h0 K)
  rw [le_div_iff₀ hpos, mul_comm, e3]
  exact mul_le_of_le_one_right (pow_nonneg h0.le L) (hN.nonneg r b h0 h1).2

end LocalizedAinfDigitSums
end
end PhiModuleTheory.C
end
section

open scoped BigOperators
open Filter Topology

namespace PhiModuleTheory.C
noncomputable section
namespace AnnulusConstruction
open PadicHodge RingNormSynonym CompletedFrobeniusMap LocalizedAinfNorm LocalizedAinfFrobenius LocalizedAinfDigitSums

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] {al : Fl p →+* F}
  (ha : IsTilt al)

omit [Fact p.Prime] in
theorem alg_tail {S A : Type} [CommRing S] [CommRing A] (j : A →+* S) (t : S) (P w b q : A)
    (n L : ℕ) (u : Fin n → A) (g : ℕ → A) (hb : ∑ i, u i - w = P * b)
    (hq : b = ∑ k ∈ Finset.range L, g k + P ^ L * q) :
    ∑ i, t * j (u i) - t * j w - ∑ k ∈ Finset.range L, t * j (P * g k) =
      t * j (P ^ (L + 1) * q) := by
  have e : P ^ (L + 1) * q = ∑ i, u i - w - ∑ k ∈ Finset.range L, P * g k := by
    rw [hb, ← Finset.mul_sum, hq]
    ring
  rw [e, map_sub, map_sub, map_sum, map_sum, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]

include ha in
theorem carryR {N : ℝ → Ainf p → ℝ} (hN : AinfGaussNorms N) (n : ℕ) (c : Fin n → F) (s : Fin n → ℤ) (C : ℝ)
    (hC : 0 ≤ C) (hc : ∀ j, ‖c j‖ ≤ C) :
    ∃ (c0 : F) (d : ℕ → F), ‖c0‖ ≤ C ∧ (∀ k, ‖d k‖ ≤ C) ∧ ∀ L : ℕ, ∃ q : Ainf p,
      ∑ j, (s j : Rg p) * tmR ha (c j) - tmR ha (∑ j, (s j : F) * c j) -
        ∑ k ∈ Finset.range L, tmR ha (d k) * ((piR : (Rg p)ˣ) : Rg p) ^ (k + 1) =
      tmR ha c0 * jA ((p : Ainf p) ^ (L + 1) * q) := by
  classical
  by_cases hz : ∀ j, c j = 0
  · refine ⟨0, fun _ => 0, by simpa using hC, fun _ => by simpa using hC, fun L => ⟨0, ?_⟩⟩
    simp [hz]
  push Not at hz
  obtain ⟨j1, hj1⟩ := hz
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => ‖c j‖) ⟨j1, Finset.mem_univ _⟩
  have hc0 : c j0 ≠ 0 := by
    intro e
    have := hj0 j1 (Finset.mem_univ _)
    rw [e, norm_zero] at this
    exact hj1 (norm_le_zero_iff.1 this)
  have hv : ∀ j, ∃ v : Fl p, al v = c j / c j0 := fun j =>
    ha.2 _ (by
      rw [norm_div]
      exact div_le_one_of_le₀ (hj0 j (Finset.mem_univ _)) (norm_nonneg _))
  choose v hv using hv
  have hcv : ∀ j, c j = c j0 * al (v j) := fun j => by
    rw [hv, mul_div_cancel₀ _ hc0]
  obtain ⟨b, hb⟩ := hN.existsDigitZero n v s
  obtain ⟨y, hy⟩ := hN.dig b
  refine ⟨c j0, fun k => c j0 * al (y k), hc j0, fun k => ?_, fun L => ?_⟩
  · rw [norm_mul, ha.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (tiltNorm_le_one₃ _)).trans (hc j0)
  obtain ⟨q, hq⟩ := hy L
  refine ⟨q, ?_⟩
  have e1 : ∀ j, (s j : Rg p) * tmR ha (c j) =
      tmR ha (c j0) * jA ((s j : Ainf p) * PadicHodge.tm (v j)) := fun j => by
    rw [map_mul jA, map_intCast, ← localizedTeichmuller_tiltEmbedding ha, mul_left_comm, ← map_mul (tmR ha), ← hcv]
  have e2 : tmR ha (∑ j, (s j : F) * c j) =
      tmR ha (c j0) * jA (PadicHodge.tm (∑ j, (s j : Fl p) * v j)) := by
    have e0 : ∑ j, (s j : F) * c j = c j0 * al (∑ j, (s j : Fl p) * v j) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_intCast, mul_left_comm, ← hcv]
    rw [e0, map_mul (tmR ha), localizedTeichmuller_tiltEmbedding ha]
  have e3 : ∀ k, tmR ha (c j0 * al (y k)) * ((piR : (Rg p)ˣ) : Rg p) ^ (k + 1) =
      tmR ha (c j0) * jA ((p : Ainf p) * (PadicHodge.tm (y k) * (p : Ainf p) ^ k)) := fun k => by
    rw [map_mul (tmR ha), localizedTeichmuller_tiltEmbedding ha, primeUnit_val, map_mul jA, map_mul jA, map_pow jA, pow_succ]
    ring
  simp only [e1, e2, e3]
  exact alg_tail (jA (p := p)) (tmR ha (c j0)) (p : Ainf p) _ b q n L
    (fun j => (s j : Ainf p) * PadicHodge.tm (v j)) (fun k => PadicHodge.tm (y k) * (p : Ainf p) ^ k) hb hq

variable {N : ℝ → Ainf p → ℝ} (hN : AinfGaussNorms N)

section
variable {r : ℝ} (h0 : 0 < r) (h1 : r < 1)

theorem nu_carry (c0 : F) (C : ℝ) (h : ‖c0‖ ≤ C) (L : ℕ) (q : Ainf p) :
    nu hN h0 h1 (tmR ha c0 * jA ((p : Ainf p) ^ (L + 1) * q)) ≤ C * r ^ (L + 1) := by
  have e := hN.trm r 1 (L + 1) q h0 h1
  rw [teichmuller_one_eq_one, one_mul, tiltNorm_one₃, one_mul] at e
  rw [localizedNorm_teichmuller_mul ha hN h0 h1, nu_alg hN h0 h1, e]
  have hq := hN.nonneg r q h0 h1
  have hr : 0 ≤ r ^ (L + 1) := pow_nonneg h0.le _
  calc ‖c0‖ * (r ^ (L + 1) * N r q) ≤ ‖c0‖ * (r ^ (L + 1) * 1) := by gcongr; exact hq.2
    _ ≤ C * r ^ (L + 1) := by rw [mul_one]; gcongr

omit hN in
theorem exists_digits (f : Rg p) : ∃ (a : Ainf p) (c : Fl p) (K : ℕ), c ≠ 0 ∧
    jA (PadicHodge.tm c * (p : Ainf p) ^ K) * f = jA a := by
  induction f using Localization.induction_on with
  | H x =>
    obtain ⟨a, m⟩ := x
    obtain ⟨c, K, hc, e⟩ := m.2
    exact ⟨a, c, K, hc, by rw [← e]; exact mk_spec a m⟩

include h0 h1 in
theorem small (c : Fl p) (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, r ^ L / (nF c * r ^ K) < ε := by
  have : Tendsto (fun L : ℕ => r ^ L / (nF c * r ^ K)) atTop (𝓝 (0 / (nF c * r ^ K))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).div_const _
  rw [zero_div] at this
  exact this.eventually (gt_mem_nhds hε)

end

def ρ0 (p : ℕ) [Fact p.Prime] : ℝ := ‖(p : ℂ_[p])‖ ^ ((2 : ℝ) / 3)

theorem ρ0_pos (p : ℕ) [Fact p.Prime] : 0 < ρ0 p := by
  have : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  exact Real.rpow_pos_of_pos this _

theorem ρ0_lt (p : ℕ) [Fact p.Prime] : ρ0 p < 1 := by
  have : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  exact Real.rpow_lt_one this.le norm_p_lt (by norm_num)

theorem ρ0_cube (p : ℕ) [Fact p.Prime] : ρ0 p ^ 3 = ‖(p : ℂ_[p])‖ ^ 2 := by
  have : 0 ≤ ‖(p : ℂ_[p])‖ := norm_nonneg _
  rw [ρ0, ← Real.rpow_natCast, ← Real.rpow_mul this, ← Real.rpow_natCast]
  norm_num

theorem hp0 (p : ℕ) [Fact p.Prime] : 0 < ρ0 p ^ p := pow_pos (ρ0_pos p) p
theorem hp1 (p : ℕ) [Fact p.Prime] : ρ0 p ^ p < 1 :=
  pow_lt_one₀ (ρ0_pos p).le (ρ0_lt p) (Fact.out : p.Prime).ne_zero

def prB : Pre p F (Rg p) where
  n1 := nR hN (hp0 p) (hp1 p)
  n2 := nR hN (ρ0_pos p) (ρ0_lt p)
  u1 := nu_add hN (hp0 p) (hp1 p)
  u2 := nu_add hN (ρ0_pos p) (ρ0_lt p)
  ρ := ρ0 p
  ρ0 := ρ0_pos p
  ρ1 := ρ0_lt p
  hp0 := (Fact.out : p.Prime).pos
  φ := φR
  tm := tmR ha
  π := piR
  hp := by rw [primeUnit_val, map_natCast]
  nφ := nu_φR hN (ρ0_pos p) (ρ0_lt p) (hp0 p) (hp1 p)
  φtm := frobenius_localizedTeichmuller ha
  φπ := φR_pi
  term1 c i := by
    have := localizedNorm_teichmuller_mul ha hN (hp0 p) (hp1 p) c (((piR ^ i : (Rg p)ˣ) : Rg p))
    rw [nR_apply, this, ← mul_one (((piR ^ i : (Rg p)ˣ) : Rg p)), nu_zpow_mul hN (hp0 p) (hp1 p),
      nu_one hN (hp0 p) (hp1 p), mul_one]
  term2 c i := by
    have := localizedNorm_teichmuller_mul ha hN (ρ0_pos p) (ρ0_lt p) c (((piR ^ i : (Rg p)ˣ) : Rg p))
    rw [nR_apply, this, ← mul_one (((piR ^ i : (Rg p)ˣ) : Rg p)), nu_zpow_mul hN (ρ0_pos p) (ρ0_lt p),
      nu_one hN (ρ0_pos p) (ρ0_lt p), mul_one]
  orth1 := norm_digit_mul_le_norm_digitSum ha hN (hp0 p) (hp1 p)
  orth2 := norm_digit_mul_le_norm_digitSum ha hN (ρ0_pos p) (ρ0_lt p)
  dense f ε hε := by
    obtain ⟨a, c, K, hc, hf⟩ := exists_digits f
    obtain ⟨x, hx⟩ := hN.dig a
    obtain ⟨L, g1, g2⟩ := ((small (hp0 p) (hp1 p) c K ε hε).and
      (small (ρ0_pos p) (ρ0_lt p) c K ε hε)).exists
    obtain ⟨b, hb⟩ := hx L
    exact ⟨fz (fun k => al (x k) / al c) K L,
      lt_of_le_of_lt (tail_le ha hN (hp0 p) (hp1 p) a c hc K L x b f hf hb) g1,
      lt_of_le_of_lt (tail_le ha hN (ρ0_pos p) (ρ0_lt p) a c hc K L x b f hf hb) g2⟩
  carry n c s C hC hc := by
    obtain ⟨c0, d, g0, hd, ht⟩ := carryR ha hN n c s C hC hc
    refine ⟨d, hd, fun L => ?_⟩
    obtain ⟨q, hq⟩ := ht L
    rw [hq]
    exact ⟨nu_carry ha hN (hp0 p) (hp1 p) c0 C g0 L q, nu_carry ha hN (ρ0_pos p) (ρ0_lt p) c0 C g0 L q⟩

end AnnulusConstruction

open RingNormSynonym CompletedFrobeniusMap LocalizedAinfNorm LocalizedAinfFrobenius LocalizedAinfDigitSums AnnulusConstruction in
theorem tBase (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [IsAlgClosed F] [CharP F p] (h : T.AinfGaussNormTheorem p) : T.TBase p F := by
  obtain ⟨N, hN⟩ := h
  intro al ha
  refine ⟨toAnnulusRings (prB ha hN), (toAnnulusRingHom (prB ha hN)).comp (jA (p := p)), ?_⟩
  refine ⟨rfl, ρ0_cube p, fun x => ?_, fun a => ?_⟩
  · rw [RingHom.comp_apply, ← localizedTeichmuller_tiltEmbedding ha]
    exact jB_teichmuller (prB ha hN) (al x)
  · rw [RingHom.comp_apply, norm_jB_eq_max]
    apply max_le
    · change nu hN (hp0 p) (hp1 p) (jA a) ≤ 1
      rw [nu_alg]
      exact (hN.nonneg _ a (hp0 p) (hp1 p)).2
    · change nu hN (ρ0_pos p) (ρ0_lt p) (jA a) ≤ 1
      rw [nu_alg]
      exact (hN.nonneg _ a (ρ0_pos p) (ρ0_lt p)).2

end
end PhiModuleTheory.C
end
