import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData FramedDeformation.CrystallineBox FramedDeformation.CrystallineBox.AdmissibleRankRepresentation
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.AdmissibleLatticeOperators
variable {p : ℕ} [Fact p.Prime]

theorem fB_aB_padicInt (a : ℤ_[p]) : BreuilKisin.fB (p := p) ℤ_[p] (BreuilKisin.aB ℤ_[p] a) = BreuilKisin.aB ℤ_[p] a := by
  simp only [BreuilKisin.fB, BreuilKisin.aB, RingHom.comp_apply, PadicHodge.Mor.morphism_map_toBmax, PadicHodge.Mor.morphism_map_coeff]; rfl

theorem fBi_aB (n : ℕ) (a : ℤ_[p]) : (BreuilKisin.fB (p := p) ℤ_[p])^[n] (BreuilKisin.aB ℤ_[p] a) = BreuilKisin.aB ℤ_[p] a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, fB_aB_padicInt]

theorem fBi_mul {a b c : Type} [Fintype b] (n : ℕ) (M : Matrix a b ℤ_[p]) (X : Matrix b c (BmaxPlusWithCoefficients p ℤ_[p])) :
    (((M.map (BreuilKisin.aB ℤ_[p]) : Matrix a b (BmaxPlusWithCoefficients p ℤ_[p])) * X : Matrix a c (BmaxPlusWithCoefficients p ℤ_[p]))).map
      (BreuilKisin.fB (p := p) ℤ_[p])^[n] =
      (M.map (BreuilKisin.aB ℤ_[p]) : Matrix a b (BmaxPlusWithCoefficients p ℤ_[p])) * X.map (BreuilKisin.fB (p := p) ℤ_[p])^[n] := by
  have e : (⇑(BreuilKisin.fB (p := p) ℤ_[p] ^ n)) = (BreuilKisin.fB (p := p) ℤ_[p])^[n] := RingHom.coe_pow _ n
  rw [← e]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  simp only [e, fBi_aB]

theorem map_gB_map_aB_mul {a b c : Type} [Fintype b] (g : Γ p) (M : Matrix a b ℤ_[p]) (X : Matrix b c (BmaxPlusWithCoefficients p ℤ_[p])) :
    (((M.map (BreuilKisin.aB ℤ_[p]) : Matrix a b (BmaxPlusWithCoefficients p ℤ_[p])) * X : Matrix a c (BmaxPlusWithCoefficients p ℤ_[p]))).map (BreuilKisin.gB ℤ_[p] g) =
      (M.map (BreuilKisin.aB ℤ_[p]) : Matrix a b (BmaxPlusWithCoefficients p ℤ_[p])) * X.map (BreuilKisin.gB ℤ_[p] g) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, g_aB]

theorem inv_push {n n' : ℕ} {H : Subgroup (Γ p)} {σ : Γ p → GL (Fin n) ℤ_[p]}
    {σ' : Γ p → GL (Fin n') ℤ_[p]} (R : Matrix (Fin n') (Fin n) ℤ_[p])
    (hR : ∀ g ∈ H, R * (σ g).val = (σ' g).val * R) {x : Matrix (Fin n) (Fin 1) (BmaxPlusWithCoefficients p ℤ_[p])}
    (hx : BreuilKisin.Inv H σ x) :
    BreuilKisin.Inv H σ' ((R.map (BreuilKisin.aB ℤ_[p]) : Matrix (Fin n') (Fin n) (BmaxPlusWithCoefficients p ℤ_[p])) * x) := fun g hg => by
  rw [map_gB_map_aB_mul, ← Matrix.mul_assoc, ← Matrix.map_mul, ← hR g hg, Matrix.map_mul, Matrix.mul_assoc]
  congr 1; exact hx g hg

def IntegralKilledMatrix {n : ℕ} (H : Subgroup (Γ p)) (σ : Γ p → GL (Fin n) ℤ_[p]) (f E : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℤ_[p]) :
    Prop :=
  ∀ x : Matrix (Fin n) (Fin 1) (BmaxPlusWithCoefficients p ℤ_[p]), BreuilKisin.Inv H σ x →
    ∑ e ∈ Finset.range E, (((T e).map (BreuilKisin.aB ℤ_[p]) : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p ℤ_[p])) *
      x.map (BreuilKisin.fB (p := p) ℤ_[p])^[f * e] : Matrix (Fin n) (Fin 1) (BmaxPlusWithCoefficients p ℤ_[p])) = 0

theorem kilZ_iff_integralKilledMatrix {n : ℕ} {H : Subgroup (Γ p)} {σ : Γ p → GL (Fin n) ℤ_[p]} {f E : ℕ}
    {T : ℕ → Matrix (Fin n) (Fin n) ℤ_[p]} : IntegralFrobeniusSumKills H σ f E T ↔ IntegralKilledMatrix H σ f E T := Iff.rfl

theorem integralKilledMatrix_directSum {n0 n1 s : ℕ} {H : Subgroup (Γ p)} {f E : ℕ} {τ : Γ p → GL (Fin s) ℤ_[p]}
    {σ0 : Γ p → GL (Fin n0) ℤ_[p]} {σ1 : Γ p → GL (Fin n1) ℤ_[p]}
    {I0 : Matrix (Fin s) (Fin n0) ℤ_[p]} {I1 : Matrix (Fin s) (Fin n1) ℤ_[p]}
    {R0 : Matrix (Fin n0) (Fin s) ℤ_[p]} {R1 : Matrix (Fin n1) (Fin s) ℤ_[p]}
    (r0 : ∀ g, R0 * (τ g).val = (σ0 g).val * R0) (r1 : ∀ g, R1 * (τ g).val = (σ1 g).val * R1)
    {T0 : ℕ → Matrix (Fin n0) (Fin n0) ℤ_[p]} {T1 : ℕ → Matrix (Fin n1) (Fin n1) ℤ_[p]}
    (k0 : IntegralKilledMatrix H σ0 f E T0) (k1 : IntegralKilledMatrix H σ1 f E T1) :
    IntegralKilledMatrix H τ f E (fun e => I0 * T0 e * R0 + I1 * T1 e * R1) := fun x hx => by
  have a0 := k0 _ (inv_push R0 (fun g _ => r0 g) hx)
  have a1 := k1 _ (inv_push R1 (fun g _ => r1 g) hx)
  simp only [fBi_mul] at a0 a1
  have he : ∀ e, (((I0 * T0 e * R0 + I1 * T1 e * R1).map (BreuilKisin.aB (p := p) ℤ_[p]) : Matrix (Fin s) (Fin s) (BmaxPlusWithCoefficients p ℤ_[p])) *
      x.map (BreuilKisin.fB (p := p) ℤ_[p])^[f * e] : Matrix (Fin s) (Fin 1) (BmaxPlusWithCoefficients p ℤ_[p])) =
      (I0.map (BreuilKisin.aB ℤ_[p]) : Matrix (Fin s) (Fin n0) (BmaxPlusWithCoefficients p ℤ_[p])) * (((T0 e).map (BreuilKisin.aB (p := p) ℤ_[p]) :
        Matrix (Fin n0) (Fin n0) (BmaxPlusWithCoefficients p ℤ_[p])) *
        ((R0.map (BreuilKisin.aB ℤ_[p]) : Matrix (Fin n0) (Fin s) (BmaxPlusWithCoefficients p ℤ_[p])) * x.map (BreuilKisin.fB (p := p) ℤ_[p])^[f * e])) +
      (I1.map (BreuilKisin.aB ℤ_[p]) : Matrix (Fin s) (Fin n1) (BmaxPlusWithCoefficients p ℤ_[p])) * (((T1 e).map (BreuilKisin.aB (p := p) ℤ_[p]) :
        Matrix (Fin n1) (Fin n1) (BmaxPlusWithCoefficients p ℤ_[p])) *
        ((R1.map (BreuilKisin.aB ℤ_[p]) : Matrix (Fin n1) (Fin s) (BmaxPlusWithCoefficients p ℤ_[p])) * x.map (BreuilKisin.fB (p := p) ℤ_[p])^[f * e])) := by
    intro e
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun e _ => he e, Finset.sum_add_distrib, ← Matrix.mul_sum, ← Matrix.mul_sum, a0, a1,
    Matrix.mul_zero, Matrix.mul_zero, add_zero]

theorem integralKilledMatrix_of_intertwining {s s' k : ℕ} {H : Subgroup (Γ p)} {f E : ℕ} {τ : Γ p → GL (Fin s) ℤ_[p]}
    {σ : Γ p → GL (Fin s') ℤ_[p]} {X : Matrix (Fin s) (Fin s') ℤ_[p]} {Y : Matrix (Fin s') (Fin s) ℤ_[p]}
    (hX : ∀ g ∈ H, (τ g).val * X = X * (σ g).val) (hY : Y * X = (p : ℤ_[p]) ^ k • (1 : Matrix _ _ _))
    {T : ℕ → Matrix (Fin s) (Fin s) ℤ_[p]} {T' : ℕ → Matrix (Fin s') (Fin s') ℤ_[p]}
    (hT : ∀ e < E, T e * X = X * T' e) (kT : IntegralKilledMatrix H τ f E T) : IntegralKilledMatrix H σ f E T' := fun x hx => by
  have a := kT _ (inv_push X (fun g hg => (hX g hg).symm) hx)
  simp only [fBi_mul] at a
  have he : ∀ e ∈ Finset.range E, (((T e).map (BreuilKisin.aB (p := p) ℤ_[p]) : Matrix (Fin s) (Fin s) (BmaxPlusWithCoefficients p ℤ_[p])) *
      ((X.map (BreuilKisin.aB ℤ_[p]) : Matrix (Fin s) (Fin s') (BmaxPlusWithCoefficients p ℤ_[p])) * x.map (BreuilKisin.fB (p := p) ℤ_[p])^[f * e]) :
        Matrix (Fin s) (Fin 1) (BmaxPlusWithCoefficients p ℤ_[p])) =
      (X.map (BreuilKisin.aB ℤ_[p]) : Matrix (Fin s) (Fin s') (BmaxPlusWithCoefficients p ℤ_[p])) * (((T' e).map (BreuilKisin.aB (p := p) ℤ_[p]) :
        Matrix (Fin s') (Fin s') (BmaxPlusWithCoefficients p ℤ_[p])) * x.map (BreuilKisin.fB (p := p) ℤ_[p])^[f * e]) := by
    intro e he
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, hT e (Finset.mem_range.1 he), Matrix.map_mul, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl he, ← Matrix.mul_sum] at a
  have b := congrArg (fun Z => (Y.map (BreuilKisin.aB ℤ_[p]) : Matrix (Fin s') (Fin s) (BmaxPlusWithCoefficients p ℤ_[p])) * Z) a
  simp only [Matrix.mul_zero] at b
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, hY, map_smul', Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.smul_mul, Matrix.one_mul] at b
  ext i j
  have c := congrFun (congrFun b i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, map_pow, map_natCast] at c
  exact ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow k).mul_right_eq_zero.1 c

end EichlerShimuraIwahori.AdmissibleLatticeOperators
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData FramedDeformation.CrystallineBox FramedDeformation.CrystallineBox.AdmissibleRankRepresentation EichlerShimuraIwahori.AdmissibleLatticeOperators
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.LatticeLevelStep
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

structure LevelE (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]) (f E : ℕ)
    (A : ℕ → Matrix (Fin N) (Fin N) ℤ_[p]) (h k : ℕ) where
  rk : ℕ
  rep : Γ p → GL (Fin rk) ℤ_[p]
  Tm : ℕ → Matrix (Fin rk) (Fin rk) ℤ_[p]
  Gm : Matrix (Fin N) (Fin rk) ℤ_[p]
  Um : Matrix (Fin rk) (Fin N) ℤ_[p]
  adm : IsCrystallineWithBasis H rep h
  integralKilledMatrix₂ : IntegralKilledMatrix H rep f E Tm
  eqv : ∀ g ∈ H, DvdMatrix ((p : ℤ_[p]) ^ k) ((ρ g).val * Gm - Gm * (rep g).val)
  ops : ∀ e < E, DvdMatrix ((p : ℤ_[p]) ^ k) (A e * Gm - Gm * Tm e)
  uni : DvdMatrix ((p : ℤ_[p]) ^ k) (Gm * Um - 1)

theorem mul_mul_cancel_of_mul_eq_one {a b o : Type} [Fintype a] [Fintype b] [DecidableEq a] {R : Matrix a b ℤ_[p]} {I : Matrix b a ℤ_[p]}
    (h : R * I = 1) (X : Matrix a o ℤ_[p]) : R * (I * X) = X := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

theorem mul_mul_eq_zero_of_mul_eq_zero {a b c o : Type} [Fintype a] [Fintype b] [Fintype c] {R : Matrix a b ℤ_[p]} {I : Matrix b c ℤ_[p]}
    (h : R * I = 0) (X : Matrix c o ℤ_[p]) : R * (I * X) = 0 := by
  rw [← Matrix.mul_assoc, h, Matrix.zero_mul]

variable {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin N) ℤ_[p]} {f E : ℕ} {A : ℕ → Matrix (Fin N) (Fin N) ℤ_[p]}
  {h k : ℕ}

theorem exists_intertwiner_congr_mod_pow (hL : SubLat p) (hS : AdmissibleLatticeSum p) (a : LevelE H ρ f E A h k) (b : LevelE H ρ f E A h (k + 1)) :
    ∃ (c : LevelE H ρ f E A h (k + 1)) (T : Matrix (Fin a.rk) (Fin c.rk) ℤ_[p]),
      (∀ g ∈ H, T * (c.rep g).val = (a.rep g).val * T) ∧ T * c.Um = a.Um ∧
      DvdMatrix ((p : ℤ_[p]) ^ k) (c.Gm - a.Gm * T) := by
  obtain ⟨s, τ, I0, I1, R0, R1, ad, r0, r1, e0, e1, z01, z10⟩ := two hS a.adm b.adm
  let Am : Matrix (Fin N) (Fin s) ℤ_[p] := a.Gm * R0 - b.Gm * R1
  let Tp : ℕ → Matrix (Fin s) (Fin s) ℤ_[p] := fun e => I0 * a.Tm e * R0 + I1 * b.Tm e * R1
  have kτ : IntegralKilledMatrix H τ f E Tp := integralKilledMatrix_directSum r0 r1 a.integralKilledMatrix₂ b.integralKilledMatrix₂
  have hA : ∀ g ∈ H, DvdMatrix ((p : ℤ_[p]) ^ k) ((ρ g).val * Am - Am * (τ g).val) := fun g hg => by
    have e : (ρ g).val * Am - Am * (τ g).val = ((ρ g).val * a.Gm - a.Gm * (a.rep g).val) * R0 -
        ((ρ g).val * b.Gm - b.Gm * (b.rep g).val) * R1 := by
      simp only [Am, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, r0 g, r1 g]
      abel
    rw [e]
    exact ((a.eqv g hg).mul_r _).sub ((matrix_pow_dvd_of_succ (b.eqv g hg)).mul_r _)
  have hAT : ∀ e < E, DvdMatrix ((p : ℤ_[p]) ^ k) (A e * Am - Am * Tp e) := fun e he => by
    have eq : A e * Am - Am * Tp e =
        (A e * a.Gm - a.Gm * a.Tm e) * R0 - (A e * b.Gm - b.Gm * b.Tm e) * R1 := by
      simp only [Am, Tp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        mul_mul_cancel_of_mul_eq_one e0, mul_mul_cancel_of_mul_eq_one e1, mul_mul_eq_zero_of_mul_eq_zero z01, mul_mul_eq_zero_of_mul_eq_zero z10, Matrix.mul_zero, add_zero, zero_add]
      abel
    rw [eq]
    exact ((a.ops e he).mul_r _).sub ((matrix_pow_dvd_of_succ (b.ops e he)).mul_r _)
  obtain ⟨X, Y, σ', ad', c1, c2, c3, c4⟩ := hL s h k H τ (lat ((p : ℤ_[p]) ^ k) Am) ad
    (top_mem k Am) fun g hg x hx => ⟨stab (hA g hg) hx, stab (matrix_dvd_inv_intertwine _ _ (hA g hg)) hx⟩
  have hAX := matrix_dvd_mul_of_mem_lattice_iff c4
  have colX : ∀ j, (fun i => X i j) ∈ lat ((p : ℤ_[p]) ^ k) Am := fun j =>
    (c4 _).2 ⟨Pi.single j 1, by ext i; simp⟩
  have ex : ∀ e, ∃ Z : Matrix (Fin s) (Fin s) ℤ_[p], e < E → Tp e * X = X * Z := fun e => by
    by_cases he : e < E
    · obtain ⟨Z, hZ⟩ := lift c4 (M := Tp e * X) fun j => by
        have : (fun i => (Tp e * X) i j) = Tp e *ᵥ (fun i => X i j) := by
          ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [this]; exact stab (hAT e he) (colX j)
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h' => absurd h' he⟩
  choose Tz hTz using ex
  have kc : IntegralKilledMatrix H σ' f E Tz := integralKilledMatrix_of_intertwining c1 c3 hTz kτ
  let Mc : Matrix (Fin s) (Fin N) ℤ_[p] := I0 * a.Um + I1 * b.Um
  have m0 : R0 * Mc = a.Um := by
    simp only [Mc, Matrix.mul_add, ← Matrix.mul_assoc, e0, z01, Matrix.one_mul, Matrix.zero_mul,
      add_zero]
  have m1 : R1 * Mc = b.Um := by
    simp only [Mc, Matrix.mul_add, ← Matrix.mul_assoc, e1, z10, Matrix.one_mul, Matrix.zero_mul,
      zero_add]
  have hM : DvdMatrix ((p : ℤ_[p]) ^ k) (Am * Mc) := by
    have e : Am * Mc = (a.Gm * a.Um - 1) - (b.Gm * b.Um - 1) := by
      simp only [Am, Matrix.sub_mul, Matrix.mul_assoc, m0, m1]
      abel
    rw [e]
    exact a.uni.sub (matrix_pow_dvd_of_succ b.uni)
  obtain ⟨Z, hZ⟩ := lift c4 (col_mem hM)
  refine ⟨⟨s, σ', Tz, b.Gm * R1 * X, Z, ad', kc, fun g hg => ?_, fun e he => ?_, ?_⟩, R0 * X,
    fun g hg => ?_, ?_, ?_⟩
  · have q : R1 * ((τ g).val * X) = (b.rep g).val * (R1 * X) := by
      rw [← Matrix.mul_assoc, r1, Matrix.mul_assoc]
    have e : (ρ g).val * (b.Gm * R1 * X) - b.Gm * R1 * X * (σ' g).val =
        ((ρ g).val * b.Gm - b.Gm * (b.rep g).val) * (R1 * X) := by
      rw [Matrix.sub_mul]
      simp only [Matrix.mul_assoc, ← c1 g hg, q]
    rw [e]
    exact (b.eqv g hg).mul_r _
  · have q : R1 * (Tp e * X) = b.Tm e * (R1 * X) := by
      simp only [Tp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, mul_mul_eq_zero_of_mul_eq_zero z10, mul_mul_cancel_of_mul_eq_one e1, zero_add]
    have eq : A e * (b.Gm * R1 * X) - b.Gm * R1 * X * Tz e =
        (A e * b.Gm - b.Gm * b.Tm e) * (R1 * X) := by
      rw [Matrix.mul_assoc (b.Gm * R1) X, ← hTz e he, Matrix.sub_mul]
      simp only [Matrix.mul_assoc, q]
    rw [eq]
    exact (b.ops e he).mul_r _
  · have e : b.Gm * R1 * X * Z = b.Gm * b.Um := by
      rw [Matrix.mul_assoc, ← hZ, Matrix.mul_assoc, m1]
    show DvdMatrix _ (b.Gm * R1 * X * Z - 1)
    rw [e]
    exact b.uni
  · show R0 * X * (σ' g).val = (a.rep g).val * (R0 * X)
    rw [Matrix.mul_assoc, ← c1 g hg, ← Matrix.mul_assoc, r0, Matrix.mul_assoc]
  · show R0 * X * Z = a.Um
    rw [Matrix.mul_assoc, ← hZ, m0]
  · show DvdMatrix _ (b.Gm * R1 * X - a.Gm * (R0 * X))
    have e : b.Gm * R1 * X - a.Gm * (R0 * X) = -(Am * X) := by
      simp only [Am, Matrix.sub_mul, Matrix.mul_assoc, neg_sub]
    rw [e]
    exact matrix_dvd_neg hAX

end EichlerShimuraIwahori.LatticeLevelStep
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData EichlerShimuraIwahori.AdmissibleLatticeOperators
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusIterateKilledModule
variable {p : ℕ} [Fact p.Prime]

def amaxFrobeniusIterate (n : ℕ) : M0' p →+* M0' p := (mφ p ℤ_[p]).M ^ n

theorem mB_frobeniusIterate (n : ℕ) (m : M0' p) : mB p ℤ_[p] (amaxFrobeniusIterate n m) = (BreuilKisin.fB (p := p) ℤ_[p])^[n] (mB p ℤ_[p] m) := by
  rw [amaxFrobeniusIterate, RingHom.coe_pow]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact (PadicHodge.Mor.B_alg _ _).symm

theorem frobeniusIterate_zM (n : ℕ) (a : ℤ_[p]) : amaxFrobeniusIterate n (zM a) = zM a := amax_to_bmaxPlus_injective (by
  rw [mB_frobeniusIterate, periodMap_padicInt_eq, fBi_aB])

theorem frobeniusIterate_prime_pow_mul (n k : ℕ) (x : M0' p) : amaxFrobeniusIterate n ((p : M0' p) ^ k * x) = (p : M0' p) ^ k * amaxFrobeniusIterate n x := by
  rw [map_mul, map_pow, map_natCast]

variable {N : ℕ}

def frobeniusSumVec (A : ℕ → Matrix (Fin N) (Fin N) ℤ_[p]) (f E : ℕ) (x : Fin N → M0' p) : Fin N → M0' p :=
  ∑ e ∈ Finset.range E, ((A e).map zM : Matrix (Fin N) (Fin N) (M0' p)) *ᵥ fun l => amaxFrobeniusIterate (f * e) (x l)

def frobeniusSumMatrix (A : ℕ → Matrix (Fin N) (Fin N) ℤ_[p]) (f E : ℕ) {n : ℕ} (X : Matrix (Fin N) (Fin n) (M0' p)) :
    Matrix (Fin N) (Fin n) (M0' p) :=
  ∑ e ∈ Finset.range E, (((A e).map zM : Matrix (Fin N) (Fin N) (M0' p)) * X.map (amaxFrobeniusIterate (f * e)) :
    Matrix (Fin N) (Fin n) (M0' p))

variable {A : ℕ → Matrix (Fin N) (Fin N) ℤ_[p]} {f E : ℕ}

theorem frobeniusSumMatrix_apply {n : ℕ} (X : Matrix (Fin N) (Fin n) (M0' p)) (i : Fin N) (j : Fin n) :
    frobeniusSumMatrix A f E X i j = frobeniusSumVec A f E (fun l => X l j) i := by
  simp [frobeniusSumMatrix, frobeniusSumVec, Matrix.sum_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_apply]

theorem frobeniusSumVec_add (x y : Fin N → M0' p) : frobeniusSumVec A f E (x + y) = frobeniusSumVec A f E x + frobeniusSumVec A f E y := by
  simp only [frobeniusSumVec, ← Finset.sum_add_distrib, ← Matrix.mulVec_add]
  refine Finset.sum_congr rfl fun e _ => congrArg _ (funext fun l => ?_)
  simp

theorem frobeniusSumVec_smul (c : ℤ_[p]) (x : Fin N → M0' p) : frobeniusSumVec A f E (zM c • x) = zM c • frobeniusSumVec A f E x := by
  simp only [frobeniusSumVec, Finset.smul_sum, ← Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun e _ => congrArg _ (funext fun l => ?_)
  simp [frobeniusIterate_zM]

theorem frobeniusSumVec_zero : frobeniusSumVec A f E (0 : Fin N → M0' p) = 0 := by
  simpa using frobeniusSumVec_smul (A := A) (f := f) (E := E) 0 0

theorem frobeniusSumMatrix_prime_pow_smul {n k : ℕ} (Z : Matrix (Fin N) (Fin n) (M0' p)) :
    frobeniusSumMatrix A f E ((p : M0' p) ^ k • Z) = (p : M0' p) ^ k • frobeniusSumMatrix A f E Z := by
  simp only [frobeniusSumMatrix, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul', map_pow, map_natCast, Matrix.mul_smul]

theorem killed_fg (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (ρ : Γ p → Matrix (Fin N) (Fin N) ℤ_[p]) :
    ∃ (d : ℕ) (P : Matrix (Fin N) (Fin d) (M0' p)),
      (∀ g ∈ K.fixingSubgroup, (ρ g).map zM * P.map (gM g) = P) ∧ frobeniusSumMatrix A f E P = 0 ∧
      ∀ x : Fin N → M0' p, (∀ g ∈ K.fixingSubgroup, (ρ g).map zM *ᵥ (gM g ∘ x) = x) → frobeniusSumVec A f E x = 0 →
        ∃ a : Fin d → ℤ_[p], x = P *ᵥ (zM ∘ a) := by
  obtain ⟨d, P, hP, hg⟩ := inv_fg K N ρ
  have comb : ∀ a : Fin d → ℤ_[p], ∀ g ∈ K.fixingSubgroup,
      (ρ g).map zM *ᵥ (gM g ∘ (P *ᵥ (zM ∘ a))) = P *ᵥ (zM ∘ a) := fun a g hg' => by
    have e : gM g ∘ (P *ᵥ (zM ∘ a)) = P.map (gM g) *ᵥ (zM ∘ a) := by
      ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul, galois_zM]
    rw [e, Matrix.mulVec_mulVec, hP g hg']
  let S : Submodule ℤ_[p] (Fin d → ℤ_[p]) :=
    { carrier := {a | frobeniusSumVec A f E (P *ᵥ (zM ∘ a)) = 0}
      zero_mem' := by
        show frobeniusSumVec A f E (P *ᵥ (zM ∘ 0)) = 0
        have : (zM ∘ (0 : Fin d → ℤ_[p])) = 0 := by ext; simp
        rw [this, Matrix.mulVec_zero, frobeniusSumVec_zero]
      add_mem' := fun {a b} ha hb => by
        show frobeniusSumVec A f E (P *ᵥ (zM ∘ (a + b))) = 0
        have : (zM ∘ (a + b)) = zM ∘ a + zM ∘ b := by ext; simp
        rw [this, Matrix.mulVec_add, frobeniusSumVec_add, ha, hb, add_zero]
      smul_mem' := fun c a ha => by
        show frobeniusSumVec A f E (P *ᵥ (zM ∘ (c • a))) = 0
        have : (zM ∘ (c • a)) = zM c • (zM ∘ a) := by ext; simp
        rw [this, Matrix.mulVec_smul, frobeniusSumVec_smul, ha, smul_zero] }
  obtain ⟨r, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian S)
  have sS : ∀ m, s m ∈ S := fun m => hs ▸ Submodule.subset_span ⟨m, rfl⟩
  let P' : Matrix (Fin N) (Fin r) (M0' p) := Matrix.of fun i m => (P *ᵥ (zM ∘ s m)) i
  refine ⟨r, P', fun g hg' => ?_, ?_, fun x hx hk => ?_⟩
  · ext i m
    have := congrFun (comb (s m) g hg') i
    simpa [P', Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  · ext i m
    rw [frobeniusSumMatrix_apply, Matrix.zero_apply]
    have : frobeniusSumVec A f E (P *ᵥ (zM ∘ s m)) = 0 := sS m
    exact congrFun this i
  · obtain ⟨a, rfl⟩ := hg x hx
    have ha : a ∈ S := hk
    rw [← hs] at ha
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 ha
    refine ⟨c, ?_⟩
    subst hc
    ext i
    simp only [P', Matrix.mulVec, dotProduct, Function.comp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end EichlerShimuraIwahori.FrobeniusIterateKilledModule
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData EichlerShimuraIwahori.FrobeniusIterateKilledModule
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.FiniteKilledFactorisation
variable {p : ℕ} [Fact p.Prime]

theorem exists_invariant_killed_factorisation (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {N n : ℕ} (ρ : Γ p → Matrix (Fin N) (Fin N) ℤ_[p])
    (A : ℕ → Matrix (Fin N) (Fin N) ℤ_[p]) (f E : ℕ)
    {I : Type} (e : I → M0' p) (D : I → Matrix (Fin N) (Fin n) (M0' p)) (X : Matrix (Fin N) (Fin n) (M0' p))
    (h1 : ∀ j, ∀ g ∈ K.fixingSubgroup, (ρ g).map zM * (D j).map (gM g) = D j)
    (h1' : ∀ j, frobeniusSumMatrix A f E (D j) = 0)
    (h2 : ∀ k, ∃ F : Finset I, (∀ j ∉ F, DvdMatrix ((p : M0' p) ^ k) (D j)) ∧
      ∀ F' ⊇ F, DvdMatrix ((p : M0' p) ^ k) (X - ∑ j ∈ F', e j • D j)) :
    ∃ (d : ℕ) (P : Matrix (Fin N) (Fin d) (M0' p)) (Q : Matrix (Fin d) (Fin n) (M0' p)),
      (∀ g ∈ K.fixingSubgroup, (ρ g).map zM * P.map (gM g) = P) ∧ frobeniusSumMatrix A f E P = 0 ∧ P * Q = X := by
  classical
  have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
  obtain ⟨d, P, hP, hK, hg⟩ := killed_fg (A := A) (f := f) (E := E) K ρ
  have key : ∀ k j, DvdMatrix ((p : M0' p) ^ k) (D j) → ∃ q : Matrix (Fin d) (Fin n) (M0' p),
      D j = (p : M0' p) ^ k • (P * q) := fun k j hj => by
    obtain ⟨Z, hZ⟩ := hj.ex
    have hi : ∀ g ∈ K.fixingSubgroup, (ρ g).map zM * Z.map (gM g) = Z := fun g hg => by
      have := h1 j g hg
      rw [hZ, map_smul', map_pow, map_natCast, Matrix.mul_smul] at this
      ext a b; exact amax_p_pow_mul_cancel (congrFun (congrFun this a) b)
    have hk : frobeniusSumMatrix A f E Z = 0 := by
      have := h1' j
      rw [hZ, frobeniusSumMatrix_prime_pow_smul] at this
      ext a b
      have c : (p : M0' p) ^ k * frobeniusSumMatrix A f E Z a b = (p : M0' p) ^ k * 0 := by
        simpa using congrFun (congrFun this a) b
      exact amax_p_pow_mul_cancel c
    choose a ha using fun b => hg (fun i => Z i b)
      (fun g hg' => funext fun i => congrFun (congrFun (hi g hg') i) b)
      (funext fun i => by rw [← frobeniusSumMatrix_apply]; exact congrFun (congrFun hk i) b)
    refine ⟨Matrix.of fun i b => zM (a b i), hZ.trans (congrArg _ ?_)⟩
    ext i b; exact congrFun (ha b) i
  choose F h3 h4 using h2
  have step : ∀ k (F' F'' : Finset I), F k ⊆ F' → F' ⊆ F'' → ∃ q : Matrix (Fin d) (Fin n) (M0' p), ∑ j ∈ F'', e j • D j =
      ∑ j ∈ F', e j • D j + (p : M0' p) ^ k • (P * q) := fun k F' F'' a b => by
    choose! q hq using fun j (hj : j ∉ F k) => key k j (h3 k j hj)
    refine ⟨∑ j ∈ F'' \ F', e j • q j, ?_⟩
    rw [← Finset.sum_sdiff b, add_comm, Matrix.mul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hq j fun h => (Finset.mem_sdiff.1 hj).2 (a h), Matrix.mul_smul, smul_comm]
  let G : ℕ → Finset I := fun k => (Finset.range (k + 1)).biUnion F
  have hG : ∀ k, F k ⊆ G k := fun k => Finset.subset_biUnion_of_mem F (by simp)
  choose q hq using fun k => step k (G k) (G (k + 1)) (hG k)
    (Finset.biUnion_subset_biUnion_of_subset_left _ (by simp))
  choose q0 hq0 using fun j => key 0 j (fun _ _ => by simp)
  let Y : ℕ → Matrix (Fin d) (Fin n) (M0' p) := fun k =>
    ∑ j ∈ G 0, e j • q0 j + ∑ i ∈ Finset.range k, (p : M0' p) ^ i • q i
  have hY : ∀ k, P * Y k = ∑ j ∈ G k, e j • D j := fun k => by
    induction k with
    | zero => simp [Y, Matrix.mul_sum, hq0]
    | succ k ih => rw [hq, ← ih]; simp [Y, Finset.sum_range_succ, Matrix.mul_add, add_assoc]
  obtain ⟨Q, hQ⟩ := mat_lim (p := p) Y fun k => by
    simpa [Y, Finset.sum_range_succ] using DvdMatrix.of_smul (q k)
  refine ⟨d, P, Q, hP, hK, mat_sep (p := p) fun k => ?_⟩
  have := ((hQ k).mul_l P).sub (h4 k _ (hG k))
  rw [Matrix.mul_sub, hY] at this
  convert this using 1; abel

end EichlerShimuraIwahori.FiniteKilledFactorisation
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData EichlerShimuraIwahori.AdmissibleLatticeOperators EichlerShimuraIwahori.FrobeniusIterateKilledModule
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.KilledModuleClosure
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {A : ℕ → Matrix (Fin N) (Fin N) ℤ_[p]} {f E : ℕ}

theorem killM_map_mB {n : ℕ} (X : Matrix (Fin N) (Fin n) (M0' p)) :
    (frobeniusSumMatrix A f E X).map (mB p ℤ_[p]) = ∑ e ∈ Finset.range E, (((A e).map (BreuilKisin.aB ℤ_[p]) :
      Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p ℤ_[p])) * (X.map (mB p ℤ_[p])).map (BreuilKisin.fB (p := p) ℤ_[p])^[f * e] :
        Matrix (Fin N) (Fin n) (BmaxPlusWithCoefficients p ℤ_[p])) := by
  ext i j
  simp only [frobeniusSumMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, map_sum, map_mul, mB_frobeniusIterate, periodMap_padicInt_eq]

theorem frobeniusSumMatrix_eq_zero_of_invariant {H : Subgroup (Γ p)} {M n : ℕ} {σ : Γ p → GL (Fin M) ℤ_[p]} {T : ℕ → Matrix (Fin M) (Fin M) ℤ_[p]}
    (k : IntegralKilledMatrix H σ f E T) {X : Matrix (Fin M) (Fin n) (M0' p)}
    (hX : ∀ g ∈ H, ((σ g).val.map zM : Matrix (Fin M) (Fin M) (M0' p)) * X.map (gM g) = X) :
    frobeniusSumMatrix T f E X = 0 := by
  ext i j
  let x : Matrix (Fin M) (Fin 1) (BmaxPlusWithCoefficients p ℤ_[p]) := Matrix.of fun l _ => mB p ℤ_[p] (X l j)
  have hx : BreuilKisin.Inv H σ x := fun g hg => by
    ext l o
    have := congrArg (mB p ℤ_[p]) (congrFun (congrFun (hX g hg) l) j)
    simpa [x, Matrix.mul_apply, map_sum, map_mul, periodMap_padicInt_eq, galois_mB] using this
  have h0 := congrFun (congrFun (k x hx) i) 0
  have e2 := congrFun (congrFun (killM_map_mB (A := T) (f := f) (E := E) X) i) j
  rw [Matrix.map_apply] at e2
  apply amax_to_bmaxPlus_injective
  rw [e2, Matrix.zero_apply, map_zero]
  simpa [x, Matrix.sum_apply, Matrix.mul_apply] using h0

theorem frobeniusSumMatrix_sub {n : ℕ} (X Y : Matrix (Fin N) (Fin n) (M0' p)) :
    frobeniusSumMatrix A f E (X - Y) = frobeniusSumMatrix A f E X - frobeniusSumMatrix A f E Y := by
  simp only [frobeniusSumMatrix, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.map_sub _ (map_sub _), Matrix.mul_sub]

theorem dv_killM_of_dv {n k : ℕ} {X : Matrix (Fin N) (Fin n) (M0' p)} (h : DvdMatrix ((p : M0' p) ^ k) X) :
    DvdMatrix ((p : M0' p) ^ k) (frobeniusSumMatrix A f E X) :=
  DvdMatrix.sum fun e _ => (h.map (amaxFrobeniusIterate (f * e))).mul_l _

theorem killM_intertwining_defect_sum {M n : ℕ} (G : Matrix (Fin N) (Fin M) ℤ_[p]) (T : ℕ → Matrix (Fin M) (Fin M) ℤ_[p])
    (D : Matrix (Fin M) (Fin n) (M0' p)) :
    frobeniusSumMatrix A f E ((G.map zM : Matrix (Fin N) (Fin M) (M0' p)) * D) =
      (G.map zM : Matrix (Fin N) (Fin M) (M0' p)) * frobeniusSumMatrix T f E D + ∑ e ∈ Finset.range E,
        (((A e * G - G * T e).map zM : Matrix (Fin N) (Fin M) (M0' p)) * D.map (amaxFrobeniusIterate (f * e)) :
          Matrix (Fin N) (Fin n) (M0' p)) := by
  simp only [frobeniusSumMatrix, Matrix.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hG : (G.map zM : Matrix (Fin N) (Fin M) (M0' p)).map (amaxFrobeniusIterate (f * e)) = G.map zM := by
    ext; simp [frobeniusIterate_zM]
  have h1 : ((G.map zM : Matrix (Fin N) (Fin M) (M0' p)) * D).map (amaxFrobeniusIterate (f * e)) =
      (G.map zM : Matrix (Fin N) (Fin M) (M0' p)) * D.map (amaxFrobeniusIterate (f * e)) := by
    rw [Matrix.map_mul, hG]
  have h2 : ((A e * G - G * T e).map zM : Matrix (Fin N) (Fin M) (M0' p)) =
      ((A e).map zM : Matrix (Fin N) (Fin N) (M0' p)) * G.map zM -
        (G.map zM : Matrix (Fin N) (Fin M) (M0' p)) * (T e).map zM := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
  rw [h1, h2, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  abel

end EichlerShimuraIwahori.KilledModuleClosure
end
end
section
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal BreuilKisin BreuilKisin.LimitsOfData EichlerShimuraIwahori.AdmissibleLatticeOperators EichlerShimuraIwahori.FrobeniusIterateKilledModule EichlerShimuraIwahori.FiniteKilledFactorisation EichlerShimuraIwahori.KilledModuleClosure
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.AdmissibleLatticeLimit
variable {p : ℕ} [Fact p.Prime]

theorem limE (hI : T.PeriodRingInvariantsAll p) (hU : T.CrystallineUniformBound p) (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (h : ℕ) {N n : ℕ}
    (ρ : Γ p → Matrix (Fin N) (Fin N) ℤ_[p]) (U : Matrix (Fin N) (Fin n) ℤ_[p])
    (A : ℕ → Matrix (Fin N) (Fin N) ℤ_[p]) (f E : ℕ) (Nk : ℕ → ℕ)
    (ρk : ∀ k, Γ p → GL (Fin (Nk k)) ℤ_[p]) (Tk : ∀ k, ℕ → Matrix (Fin (Nk k)) (Fin (Nk k)) ℤ_[p]) (Uk : ∀ k, Matrix (Fin (Nk k)) (Fin n) ℤ_[p])
    (G : ∀ k, Matrix (Fin N) (Fin (Nk k)) ℤ_[p]) (T : ∀ k, Matrix (Fin (Nk k)) (Fin (Nk (k + 1))) ℤ_[p])
    (adm : ∀ k, IsCrystallineWithBasis K.fixingSubgroup (ρk k) h) (kil : ∀ k, IntegralKilledMatrix K.fixingSubgroup (ρk k) f E (Tk k))
    (t1 : ∀ k, ∀ g ∈ K.fixingSubgroup, T k * (ρk (k + 1) g).val = (ρk k g).val * T k)
    (t2 : ∀ k, T k * Uk (k + 1) = Uk k) (g1 : ∀ k, DvdMatrix ((p : ℤ_[p]) ^ k) (G (k + 1) - G k * T k))
    (g2 : ∀ k, ∀ g ∈ K.fixingSubgroup, DvdMatrix ((p : ℤ_[p]) ^ k) (ρ g * G k - G k * (ρk k g).val))
    (g3 : ∀ k, DvdMatrix ((p : ℤ_[p]) ^ k) (U - G k * Uk k))
    (g4 : ∀ k, ∀ e < E, DvdMatrix ((p : ℤ_[p]) ^ k) (A e * G k - G k * Tk k e)) :
    ∃ (d : ℕ) (P : Matrix (Fin N) (Fin d) (B0 p)) (Q : Matrix (Fin d) (Fin n) (B0 p)),
      (∀ g ∈ K.fixingSubgroup, (ρ g).map (aB (p := p) ℤ_[p]) * P.map (gB ℤ_[p] g) = P) ∧
      P * Q = tB p ℤ_[p] ^ h • U.map (aB (p := p) ℤ_[p]) ∧
      ∑ e ∈ Finset.range E, (((A e).map (BreuilKisin.aB ℤ_[p]) : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p ℤ_[p])) *
        P.map (BreuilKisin.fB (p := p) ℤ_[p])^[f * e] : Matrix (Fin N) (Fin d) (BmaxPlusWithCoefficients p ℤ_[p])) = 0 := by
  classical
  have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
  obtain ⟨c, hc⟩ := hU K h inferInstance
  obtain ⟨c', I, e, μ, ν, m1, m2, m3, m4⟩ := funs K
  choose P Q p1 p2 p3 using fun k => hc _ _ (adm k)
  choose P₀ hP using fun k i j => (p3 k i j).1
  choose Q₀ hQ using fun k i j => (p3 k i j).2
  have eP : ∀ k, (Matrix.of (P₀ k)).map (mB p ℤ_[p]) = P k := fun k => by ext i j; simp [hP]
  have eQ : ∀ k, (Matrix.of (Q₀ k)).map (mB p ℤ_[p]) = Q k := fun k => by ext i j; simp [hQ]
  have eQ' : ∀ k j, ((Matrix.of (Q₀ k)).map (ν j)).map (mB p ℤ_[p]) = (Q k).map (μ j) := fun k j => by
    ext a b; simp [hQ, m3]
  let D : ∀ k, I → Matrix (Fin (Nk k)) (Fin n) (M0' p) := fun k j =>
    Matrix.of (P₀ k) * (Matrix.of (Q₀ k)).map (ν j) * (Uk k).map zM
  have eD : ∀ k j, (D k j).map (mB p ℤ_[p]) = P k * (Q k).map (μ j) * (Uk k).map (aB (p := p) ℤ_[p]) := fun k j => by
    simp only [D, Matrix.map_mul, eP, eQ', matrix_map_zM_map_mB]
  have d1 : ∀ k j, D k j = (T k).map zM * D (k + 1) j := fun k j => matrix_map_mB_injective (by
    rw [eD, Matrix.map_mul, eD, matrix_map_zM_map_mB, ← t2, Matrix.map_mul, ← Matrix.mul_assoc,
      canon hI (T k) (t1 k) (p1 k) (p2 k) (p1 (k + 1)) (p2 (k + 1)) (m1 j), Matrix.mul_assoc])
  have d2 : ∀ k j, ∀ g ∈ K.fixingSubgroup, (ρk k g).val.map zM * (D k j).map (gM g) = D k j :=
    fun k j g hg => matrix_map_mB_injective (by
      have : ((Q k).map (μ j)).map (gB ℤ_[p] g) = (Q k).map (μ j) := by ext; exact m2 _ _ g hg
      rw [eD, Matrix.map_mul, matrix_map_galois_map_mB, eD, matrix_map_zM_map_mB, Matrix.map_mul, Matrix.map_mul, map_g, this,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, p1 k g hg])
  choose L hL using fun j => mat_lim (p := p) (fun k => (G k).map zM * D k j) fun k => by
    have := ((g1 k).map zM).mul_r (D (k + 1) j)
    rwa [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, Matrix.map_mul, Matrix.mul_assoc, ← d1] at this
  have Lk : ∀ j, frobeniusSumMatrix A f E (L j) = 0 := fun j => mat_sep (p := p) fun k => by
    have d0 : frobeniusSumMatrix (Tk k) f E (D k j) = 0 := frobeniusSumMatrix_eq_zero_of_invariant (kil k) (fun g hg => d2 k j g hg)
    have e1 : frobeniusSumMatrix A f E (L j) = frobeniusSumMatrix A f E (L j - ((G k).map zM : Matrix (Fin N) (Fin (Nk k)) (M0' p)) * D k j) +
        frobeniusSumMatrix A f E (((G k).map zM : Matrix (Fin N) (Fin (Nk k)) (M0' p)) * D k j) := by
      rw [frobeniusSumMatrix_sub]; abel
    rw [sub_zero, e1, killM_intertwining_defect_sum (G k) (Tk k) (D k j), d0, Matrix.mul_zero, zero_add]
    exact (dv_killM_of_dv (hL j k)).add (DvdMatrix.sum fun e he => ((g4 k e (Finset.mem_range.1 he)).map zM).mul_r _)
  let τ : M0' p := (p : M0' p) ^ c * cM p ℤ_[p] (tC p) ^ h
  have hτ : ∀ k, Matrix.of (P₀ k) * Matrix.of (Q₀ k) = τ • (1 : Matrix _ _ _) := fun k => matrix_map_mB_injective (by
    rw [Matrix.map_mul, eP, eQ, p2, map_smul', Matrix.map_one _ (map_zero _) (map_one _)]
    simp [τ, tB])
  obtain ⟨d, P', Q', q1, qK, q2⟩ := exists_invariant_killed_factorisation K ρ A f E e L (((p : M0' p) ^ c' * τ) • U.map zM) (fun j g hg => mat_sep (p := p) fun k => by
      have := ((((hL j k).map (gM g)).mul_l ((ρ g).map zM)).add
        (((g2 k g hg).map zM).mul_r ((D k j).map (gM g)))).sub (hL j k)
      have e : ((G k).map zM).map (gM g) = (G k).map zM := by ext; exact galois_zM _ _
      simp only [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        d2 k j g hg, e] at this
      convert this using 1; abel) Lk fun k => by
    choose F f1 f2 using fun z : Fin (Nk k) × Fin (Nk k) => m4 (Q₀ k z.1 z.2) k
    have hF : ∀ z, F z ⊆ Finset.univ.biUnion F := fun z => Finset.subset_biUnion_of_mem F (Finset.mem_univ z)
    refine ⟨Finset.univ.biUnion F, fun j hj => ?_, fun F' hF' => ?_⟩
    · have h0 : DvdMatrix ((p : M0' p) ^ k) ((Matrix.of (Q₀ k)).map (ν j)) := fun a b => f1 (a, b) j fun h => hj (hF _ h)
      simpa [D] using (hL j k).add (((h0.mul_l (Matrix.of (P₀ k))).mul_r ((Uk k).map zM)).mul_l ((G k).map zM))
    · have h0 : DvdMatrix ((p : M0' p) ^ k) ((p : M0' p) ^ c' • Matrix.of (Q₀ k) -
          ∑ j ∈ F', e j • (Matrix.of (Q₀ k)).map (ν j)) := fun a b => by
        simpa [Matrix.sum_apply, mul_comm] using f2 (a, b) F' ((hF _).trans hF')
      have := ((((h0.mul_l (Matrix.of (P₀ k))).mul_r ((Uk k).map zM)).mul_l ((G k).map zM)).add
        (((g3 k).map zM).smul ((p : M0' p) ^ c' * τ))).sub (DvdMatrix.sum fun j (_ : j ∈ F') => (hL j k).smul (e j))
      simp only [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, hτ, Matrix.one_mul, Matrix.mul_sum, Matrix.sum_mul, smul_sub, Finset.sum_sub_distrib,
        smul_smul, D] at this
      convert this using 1; abel
  obtain ⟨u, hu⟩ := ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow (c' + c)).exists_right_inv
  refine ⟨d, P'.map (mB p ℤ_[p]), u • Q'.map (mB p ℤ_[p]), fun g hg => ?_, ?_, ?_⟩
  · rw [← matrix_map_galois_map_mB, ← matrix_map_zM_map_mB, ← Matrix.map_mul, q1 g hg]
  · rw [Matrix.mul_smul, ← Matrix.map_mul, q2, map_smul', matrix_map_zM_map_mB, smul_smul]
    congr 1
    simp only [τ, map_mul, map_pow, map_natCast]
    change _ * (_ * (_ * tB p ℤ_[p] ^ h)) = _
    linear_combination tB p ℤ_[p] ^ h * hu
  · rw [← killM_map_mB, qK]
    ext; simp

end EichlerShimuraIwahori.AdmissibleLatticeLimit
end
end
