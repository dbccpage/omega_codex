import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Devissage
import Gln.PadicHodgeTheory.PeriodRings.PeriodRingProperties

noncomputable section

open Polynomial PeriodRingTheory

namespace FontaineMazurTheory.DeRham.Kummer

local notation "Mat" d:max B:max => Matrix (Fin d) (Fin d) B

theorem inverse_eigen {S : Type} [CommRing S] [IsDomain S] {d : ℕ} (F : S →+* S) {A A' : Mat d S}
    {c r : S} {e : Fin d → S} (hc : c ≠ 0) (h : A' * A = c • (1 : Mat d S)) (hF : F c = r * c)
    (hA : ∀ i k, F (A i k) = e k * A i k) (k j : Fin d) : e k * F (A' k j) = r * A' k j := by
  have h' : A * A' = c • (1 : Mat d S) := mul_eq_smul_comm hc h
  have h1 : A * Matrix.of (fun k j => e k * F (A' k j)) = (r * c) • (1 : Mat d S) := by
    ext i j
    have := congrArg F (congrFun₂ h' i j)
    simp only [Matrix.mul_apply, map_sum, map_mul, hA, Matrix.smul_apply, smul_eq_mul, hF,
      Matrix.one_apply, apply_ite F, map_one, map_zero, Matrix.of_apply] at this ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 := congrArg (A' * ·) h1
  simp only [← mul_assoc, h, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at h2
  have := congrFun₂ h2 k j
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hc (by linear_combination this)

theorem map_smul_one {S T n : Type} [CommRing S] [CommRing T] [DecidableEq n] (f : S →+* T) (c : S) :
    (c • (1 : Matrix n n S)).map f = f c • (1 : Matrix n n T) := by
  ext i j; simp [Matrix.one_apply, apply_ite f]

theorem iterate_of_eigen {S : Type} [CommRing S] {F : S →+* S} {x : S} {p : ℕ} (h : F x = p * x) (i : ℕ) :
    (F ^ i) x = p ^ i * x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih]; simp [h]; ring

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "𝒪" => AlgClosureIntegers O K

variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsDomain B]
  (P : Plus p O K B) {d w : ℕ} {M N : Mat d (DeRhamPeriodRingPlus₂ p (AlgClosureIntegers O K))}

theorem t_ne_zero : P.t ≠ 0 := fun e => P.isT.ne_zero (CompletedAlgebraicClosure O K) (by rw [e, map_zero])

theorem exists_inverse {h : ℕ} {s : Fin d → ℕ} {E : Mat d B} (hE : P.IsEigen M h s E)
    (hMN : M * N = P.j P.t ^ w • (1 : Mat d (DeRhamPeriodRingPlus₂ p 𝒪))) :
    ∃ E' : Mat d B, E' * E = P.t ^ w • (1 : Mat d B) := by
  obtain ⟨n, E', hE'⟩ := hE.inv
  have φt := iterate_of_eigen P.φ_t
  have eig := inverse_eigen (P.φ ^ h) (pow_ne_zero n (t_ne_zero P)) hE' (r := (p ^ h) ^ n)
    (by rw [map_pow, φt, mul_pow]) hE.eigen
  have dvd (k j) : P.t ^ n ∣ P.t ^ w * E' k j := by
    refine P.dvd h (h * n + h * w) (s k) n _ hE.pos ?_ fun i hi => ?_
    · rw [← RingHom.coe_pow, map_mul, map_pow, φt]
      linear_combination (p ^ h * P.t) ^ w * eig k j
    · obtain ⟨W, -, hW⟩ := hE.lattice i hi
      let σ := P.j.comp (P.φ ^ i)
      have σt : σ P.t = p ^ i * P.j P.t := by simp only [σ, RingHom.comp_apply, φt]; simp
      have e : E'.map σ * (M * N) = σ (P.t ^ n) • (W * N) := by
        rw [← hW]
        change _ * (E.map σ * _ * _) = _
        rw [mul_assoc, ← mul_assoc, ← Matrix.map_mul, hE', map_smul_one, smul_mul_assoc, one_mul]
      rw [hMN, mul_smul_comm, mul_one] at e
      have e' := congrFun₂ e k j
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_pow, σt] at e'
      change σ _ ∈ _
      rw [fil_eq_pow (CompletedAlgebraicClosure O K), P.fil_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_mul,
        map_pow, σt]
      exact ⟨(p ^ i) ^ (w + n) * (W * N) k j, by linear_combination ((p : DeRhamPeriodRingPlus₂ p 𝒪) ^ i) ^ w * e'⟩
  choose E₁ hE₁ using dvd
  refine ⟨.of E₁, smul_mat_cancel (pow_ne_zero n (t_ne_zero P)) ?_⟩
  rw [← smul_mul_assoc, ← show P.t ^ w • E' = P.t ^ n • Matrix.of E₁ from Matrix.ext hE₁, smul_mul_assoc,
    hE', smul_comm]

structure IsPeriodMatrix (ρ : GalK K →* GL (Fin d) ℚ_[p]) (J : Subgroup (GalK K)) (w h : ℕ) (s : Fin d → ℕ)
    (A A' : Mat d B[X]) : Prop where
  pos : 0 < h
  inv : A' * A = (C (P.t ^ w) : B[X]) • (1 : Mat d B[X])
  eigen : ∀ i k, P.fr h (A i k) = p ^ s k * A i k
  act : ∀ g ∈ J, ((ρ g : Mat d ℚ_[p]).map P.q).map C * A.map (P.act g) = A

theorem exists_periods (split : ∀ M : Mat d (DeRhamPeriodRingPlus₂ p 𝒪), M.det ≠ 0 → ∃ h s E, P.IsEigen M h s E)
    (ext : ∀ (H : Subgroup (GalK K)) h, IsOpen (H : Set (GalK K)) →
      (∀ g ∈ H, ∀ ζ : CompletedAlgebraicClosure O K, ζ ^ p ^ 2 = 1 → g • ζ = ζ) → 0 < h → P.Ext (H ⊓ inertia O K) h)
    (ρ : GalK K →* GL (Fin d) ℚ_[p]) (hρ : Continuous ρ)
    (hMN : M * N = P.j P.t ^ w • (1 : Mat d (DeRhamPeriodRingPlus₂ p 𝒪)))
    (hM : ∀ g, (ρ g : Mat d ℚ_[p]).map (qp p 𝒪) * M.map (deRhamPlusAction p 𝒪 g) = M) :
    ∃ H : Subgroup (GalK K), IsOpen (H : Set (GalK K)) ∧
      ∃ h s A A', IsPeriodMatrix P ρ (H ⊓ inertia O K) w h s A A' := by
  obtain ⟨h, s, E, hE⟩ := split M fun e => by
    have := congrArg Matrix.det hMN
    rw [Matrix.det_mul, e, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ (pow_ne_zero _ (P.isT.ne_zero (CompletedAlgebraicClosure O K))) this.symm
  obtain ⟨U, hU, hc, h1, hmul, htri, hφ, hW⟩ := P.exists_cocycle ρ hρ hM hE
  obtain ⟨bc, b1, bmul, bφ, bW⟩ := P.blocks_cocycle hc h1 hmul htri hφ hW
  obtain ⟨H₁, hH₁, hI₁⟩ := P.sen hE.pos bc b1 bmul bφ bW
  obtain ⟨H₂, hH₂, hμ⟩ := exists_fix_roots p O K
  have hH : IsOpen ((H₁ ⊓ H₂ : Subgroup (GalK K)) : Set (GalK K)) := hH₁.inter hH₂
  let _ : Algebra ℚ B := (P.q.comp (algebraMap ℚ ℚ_[p])).toAlgebra
  obtain ⟨Y, hY, eig, hUY⟩ := devissage_eigen P.toPer _ h (Fact.out : p.Prime).ne_zero hE.pos
    (ext _ h hH (fun g hg => hμ g hg.2) hE.pos) s U hc hmul htri hφ (fun g hg => hI₁ g ⟨hg.1.1, hg.2⟩) hW
  obtain ⟨E', hE'⟩ := exists_inverse P hE hMN
  refine ⟨_, hH, h, s, E.map C * Y, Y⁻¹ * E'.map C, hE.pos, ?_, fun i k => ?_, fun g hg => ?_⟩
  · rw [mul_assoc, ← mul_assoc _ _ Y, ← Matrix.map_mul, hE', map_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, Matrix.nonsing_inv_mul _ hY]
  · simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show P.fr h (C (E i l)) = p ^ s l * C (E i l) by simp [Per.fr, hE.eigen]]
    linear_combination C (E i l) * eig l k
  · have hC : (E.map C).map (P.act g) = (E.map (P.a g)).map C := by
      ext i j : 2
      simp [Per.act]
    rw [Matrix.map_mul, hC, ← mul_assoc, ← Matrix.map_mul, hU, Matrix.map_mul, mul_assoc, hUY g hg]

theorem pow_eval₂ {ψ : B →+* B} {l : B} (comm : ∀ b, ψ (P.φ b) = P.φ (ψ b)) (eig : P.φ l = p * l) (i : ℕ)
    (f : B[X]) : (P.φ ^ i) (f.eval₂ ψ l) = (P.fr i f).eval₂ ψ l := by
  refine DFunLike.congr_fun (?_ : (P.φ ^ i).comp (eval₂RingHom ψ l) = (eval₂RingHom ψ l).comp (P.fr i)) f
  refine Polynomial.ringHom_ext (fun b => ?_) ?_
  · simpa [Per.fr] using (Function.Commute.iterate_right (f := ψ) comm i b).symm
  · simpa [Per.fr, eval₂_pow] using iterate_of_eigen eig i

theorem IsPeriodMatrix.exists_expression {ρ : GalK K →* GL (Fin d) ℚ_[p]} {J : Subgroup (GalK K)} {h : ℕ}
    {s : Fin d → ℕ} {A A' : Mat d B[X]} (hA : IsPeriodMatrix P ρ J w h s A A') (i j : Fin d) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → B[X]) (b : ι → B),
      (∀ (ψ : B →+* B) (l : B), (∀ b, ψ (P.φ b) = P.φ (ψ b)) → P.φ l = p * l →
        P.φ (∑ k, (a k).eval₂ ψ l * b k) = p ^ w * ∑ k, (a k).eval₂ ψ l * b k) ∧
      ∀ g ∈ J, ∑ k, (a k).eval₂ (P.a g) (P.τ g) * b k = P.q (ρ g⁻¹ i j) * P.t ^ w := by
  have ne : (C (P.t ^ w) : B[X]) ≠ 0 := C_ne_zero.2 (pow_ne_zero _ (t_ne_zero P))
  have φt := iterate_of_eigen P.φ_t
  have eig' (k) : p ^ s k * (P.φ ^ h) ((A' k j).coeff 0) = (p ^ h) ^ w * (A' k j).coeff 0 := by
    have := congrArg constantCoeff (inverse_eigen (P.fr h) ne hA.inv (r := (p ^ h) ^ w)
      (by rw [Per.fr, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, map_pow, φt]; simp [mul_pow])
      hA.eigen k j)
    simp only [map_mul, map_pow, map_natCast] at this
    simpa [Per.coeff_fr] using this
  let Φ (ψ : B →+* B) (l : B) := ∑ k, (A i k).eval₂ ψ l * (A' k j).coeff 0
  let r := P.q ((p : ℚ_[p]) ^ w)⁻¹
  have hr : r * p ^ w = 1 := by
    rw [← map_natCast P.q, ← map_pow, ← map_mul, inv_mul_cancel₀ (by simp [(Fact.out : p.Prime).ne_zero]),
      map_one]
  have hr' (m : ℕ) : r ^ m * (p ^ m) ^ w = 1 := by rw [pow_right_comm, ← mul_pow, hr, one_pow]
  let a (k : Fin h × Fin d) := P.fr k.1 (A i k.2)
  let b (k : Fin h × Fin d) := P.q (h : ℚ_[p])⁻¹ * r ^ k.1.1 * (P.φ ^ k.1.1) ((A' k.2 j).coeff 0)
  have key (ψ : B →+* B) (l : B) (comm : ∀ b, ψ (P.φ b) = P.φ (ψ b)) (eig : P.φ l = p * l) :
      ∑ k, (a k).eval₂ ψ l * b k =
        P.q (h : ℚ_[p])⁻¹ * ∑ m ∈ Finset.range h, r ^ m * (P.φ ^ m) (Φ ψ l) := by
    simp only [Fintype.sum_prod_type, Finset.sum_range, Φ, map_sum, map_mul, Finset.mul_sum, a, b,
      pow_eval₂ P comm eig]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨_, inferInstance, a, b, fun ψ l comm eig => ?_, fun g hg => ?_⟩
  · have e : (P.φ ^ h) (Φ ψ l) = (p ^ h) ^ w * Φ ψ l := by
      simp only [Φ, map_sum, map_mul, pow_eval₂ P comm eig, hA.eigen, Finset.mul_sum, eval₂_mul, eval₂_pow,
        eval₂_natCast]
      exact Finset.sum_congr rfl fun k _ => by linear_combination (A i k).eval₂ ψ l * eig' k
    have tel := Finset.sum_range_sub (fun m => r ^ m * (P.φ ^ m) (Φ ψ l)) h
    rw [e, ← mul_assoc, hr', Finset.sum_sub_distrib] at tel
    rw [key ψ l comm eig, map_mul, P.φ_q, mul_left_comm]
    congr 1
    conv_rhs => rw [← sub_eq_zero.1 (tel.trans (by simp))]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_pow, show P.φ r = r from P.φ_q _, pow_succ' P.φ, RingHom.coe_mul, Function.comp_apply]
    linear_combination -(r ^ m * P.φ ((P.φ ^ m) (Φ ψ l))) * hr
  · have e : Φ (P.a g) (P.τ g) = P.q (ρ g⁻¹ i j) * P.t ^ w := by
      have h1 : A.map (P.act g) = ((ρ g⁻¹ : Mat d ℚ_[p]).map P.q).map C * A := by
        conv_rhs => rw [← hA.act g hg, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← Units.val_mul,
          ← map_mul, inv_mul_cancel]
        simp
      have h2 := congrArg (· * A') h1
      simp only [mul_assoc, mul_eq_smul_comm ne hA.inv, mul_smul_comm, mul_one] at h2
      have h3 := congrArg constantCoeff (congrFun₂ h2 i j)
      have h4 (f : B[X]) : (P.act g f).coeff 0 = f.eval₂ (P.a g) (P.τ g) :=
        DFunLike.congr_fun (show constantCoeff.comp (P.act g) = eval₂RingHom (P.a g) (P.τ g) by
          ext <;> simp [Per.act]) f
      simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h3
      simp only [constantCoeff_apply, h4, coeff_C_zero] at h3
      exact h3.trans (mul_comm _ _)
    have e' (m : ℕ) : r ^ m * (P.φ ^ m) (Φ (P.a g) (P.τ g)) = P.q (ρ g⁻¹ i j) * P.t ^ w := by
      rw [e, map_mul, map_pow, φt, RingHom.coe_pow, Function.iterate_fixed (P.φ_q _)]
      linear_combination P.q (ρ g⁻¹ i j) * P.t ^ w * hr' m
    rw [key _ _ (fun b => (P.φ_a g b).symm) (P.φ_τ g)]
    simp only [e', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, ← map_natCast P.q h, ← map_mul, inv_mul_cancel₀ (by simp [hA.pos.ne']), map_one, one_mul]

end FontaineMazurTheory.DeRham.Kummer
