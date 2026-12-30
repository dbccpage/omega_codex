import Gln.GaussianModel.Ramanujan.Tube.HasseInvariants.SemilinearReturn
import Gln.GaussianModel.Ramanujan.Tube.Display.Defs

noncomputable section
namespace RamanujanBound.Tube.Hasse
open Matrix Setup Setup.Gauge RamanujanBound.Witt
variable {𝔖 : Setup} {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S']

variable (𝔖 S) in
abbrev ρ₀ : S →+* S := frob (𝔖.ι₀ S) 1
variable (𝔖 S) in
abbrev ρ₁ : S →+* S := frob (𝔖.ι₀ S) (𝔖.F.f - 2 + 1)

theorem ρ_comm : (ρ₁ 𝔖 S).comp (ρ₀ 𝔖 S) = (ρ₀ 𝔖 S).comp (ρ₁ 𝔖 S) := RingHom.ext fun _ => pow_right_comm ..

theorem ρ_iterate (n : ℕ) (c : S) : ((ρ₀ 𝔖 S).comp (ρ₁ 𝔖 S))^[n] c = c ^ 𝔖.F.q ^ n := by
  have : ⇑((ρ₀ 𝔖 S).comp (ρ₁ 𝔖 S)) = (· ^ 𝔖.F.q) := by
    have := 𝔖.two_le
    ext; rw [RingHom.comp_apply, frob_apply, frob_apply, 𝔖.F.q_eq, ← pow_mul, ← pow_add]; congr 2; omega
  rw [this, pow_iterate]

def bar {ι : 𝔖.F.𝔽 →+* S} : GL 𝔖.N (Witt ι) →* Mat 𝔖.m S := (res (ι := ι)).mapMatrix.toMonoidHom.comp (Units.coeHom _)

theorem bar_apply {ι : 𝔖.F.𝔽 →+* S} (U : GL 𝔖.N (Witt ι)) (i j) : bar U i j = res (U i j) := rfl
@[simp] theorem bar_inv_mul {ι : 𝔖.F.𝔽 →+* S} (U : GL 𝔖.N (Witt ι)) : bar U⁻¹ * bar U = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

variable (x : 𝔖.Display S) (h : 𝔖.Gauge S) (c : S →ₐ[𝔖.k] S') {a : ℕ}

def least (a : ℕ) : S := hasse (ρ₀ 𝔖 S) (ρ₁ 𝔖 S) (bar x.U) (bar x.V) a

def most (a : ℕ) : S := hasse (ρ₁ 𝔖 S) (ρ₀ 𝔖 S) (bar x.V⁻¹)ᵀ (bar x.U⁻¹)ᵀ a

@[simp] theorem least_map : least (x.map c) a = c (least x a) :=
  (map_hasse (ρ₀ 𝔖 S) (ρ₁ 𝔖 S) (bar x.U) (bar x.V) (τ := ρ₀ 𝔖 S') (τ' := ρ₁ 𝔖 S') c.toRingHom (by simp) (by simp) a).symm

@[simp] theorem most_map : most (x.map c) a = c (most x a) :=
  (map_hasse (ρ₁ 𝔖 S) (ρ₀ 𝔖 S) (bar x.V⁻¹)ᵀ (bar x.U⁻¹)ᵀ (τ := ρ₁ 𝔖 S') (τ' := ρ₀ 𝔖 S') c.toRingHom (by simp) (by simp) a).symm

theorem Φ₀_off : bar (Φ₀ h) * off = off * (bar (lin₀ h)).map (ρ₀ 𝔖 S) := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [off, bar_apply, coe_Φ₀, Step.conj_apply]

theorem off_Φ₁ : off * bar (Φ₁ h) = (bar (lin₁ h)).map (ρ₁ 𝔖 S) * off := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [off, bar_apply, coe_Φ₁, Step.conj_apply]

theorem corner₀ : bar (lin₀ h⁻¹) 0 0 * bar (lin₀ h) 0 0 = 1 := by
  simpa [-map_inv, mul_apply, Fin.sum_univ_succ, bar_apply] using congr($(show bar (lin₀ h⁻¹) * bar (lin₀ h) = 1 by simp) 0 0)

theorem corner₁ : bar (lin₁ h) 0 0 * bar (lin₁ h⁻¹) 0 0 = 1 := by
  rw [mul_comm]
  simpa [-map_inv, mul_apply, Fin.sum_univ_succ, bar_apply] using congr($(show bar (lin₁ h⁻¹) * bar (lin₁ h) = 1 by simp) 0 0)

theorem mul_pow_q {u v : S} (e : u * v = 1) (n : ℕ) : u * v ^ 𝔖.F.q ^ n = v ^ (𝔖.F.q ^ n - 1) := by
  rw [← mul_pow_sub_one (pow_ne_zero n 𝔖.F.one_lt_q.ne_bot), ← mul_assoc, e, one_mul]

theorem least_smul (z : ∀ i < a, least x i = 0) : least (h • x) a = bar (lin₁ h⁻¹) 0 0 ^ (𝔖.F.q ^ (a + 1) - 1) * least x a := by
  rw [← mul_pow_q (corner₁ h), ← ρ_iterate]
  simp only [least, Display.smul_U, Display.smul_V, map_mul]
  refine hasse_conj _ _ _ _ (by simp) (res_lin₁ h) (off_Φ₁ _) (by simp [-map_inv, bar_apply, coe_Φ₁, Step.conj_apply]) ?_ z
  rw [Φ₀_off, mul_assoc, ← Matrix.map_mul]; simp

theorem most_smul (z : ∀ i < a, most x i = 0) : most (h • x) a = bar (lin₀ h) 0 0 ^ (𝔖.F.q ^ (a + 1) - 1) * most x a := by
  rw [← mul_pow_q (corner₀ h), ← ρ_iterate, ← ρ_comm]
  refine .trans ?_ (hasse_conj _ _ _ _ (P := (bar (lin₀ h⁻¹))ᵀ) (P' := (bar (lin₀ h))ᵀ) (Q := (bar (Φ₀ h))ᵀ) (R := (bar (Φ₁ h))ᵀ)
    (T := (bar (lin₁ h⁻¹))ᵀ) (by simp [← transpose_mul]) (res_lin₀ _) ?_ (by simp [bar_apply, coe_Φ₀, Step.conj_apply]) ?_ z)
  · simp [most, Display.smul_U, Display.smul_V, mul_assoc]
  · simpa [transpose_map] using congr($(Φ₀_off h)ᵀ)
  · have : (bar (lin₁ h⁻¹)).map (ρ₁ 𝔖 S) * (off * bar (Φ₁ h)) = off := by rw [off_Φ₁, ← mul_assoc, ← Matrix.map_mul]; simp
    simpa [transpose_map] using congr($thisᵀ)

theorem det_of_column {m : ℕ} {M : Mat m S} (z : ∀ i : Fin m, M i.succ 0 = 0) : M.det = M 0 0 * (M.submatrix .succ .succ).det := by
  simp [det_succ_column_zero M, Fin.sum_univ_succ, z]

theorem det_of_row {m : ℕ} {M : Mat m S} (z : ∀ i : Fin m, M 0 i.succ = 0) : M.det = M 0 0 * (M.submatrix .succ .succ).det := by
  simp [det_succ_row_zero M, Fin.sum_univ_succ, z]

theorem det_Φ₀ : (bar (Φ₀ h)).det = ρ₀ 𝔖 S (bar (lin₀ h)).det := by
  rw [RingHom.map_det, det_of_row, det_of_column]
  · refine congr($(?_) * det $(?_)) <;> simp [← Matrix.ext_iff, bar_apply, coe_Φ₀, Step.conj_apply]
  all_goals simp [bar_apply, coe_Φ₀, Step.conj_apply]

theorem det_Φ₁ : (bar (Φ₁ h)).det = ρ₁ 𝔖 S (bar (lin₁ h)).det := by
  rw [RingHom.map_det, det_of_column, det_of_row]
  · congr 2
  all_goals simp [bar_apply, coe_Φ₁, Step.conj_apply]

theorem char_eq : (char h).1 = (bar (lin₁ h⁻¹) 0 0 * bar (lin₀ h) 0 0) ^ (𝔖.m + 1) * ((bar (lin₁ h)).det * (bar (lin₀ h⁻¹)).det) := by
  have : tangent h⁻¹ = fromBlocks (bar (lin₀ h) 0 0 • (bar (lin₀ h⁻¹)).submatrix .succ .succ) 0 0
      (bar (lin₁ h⁻¹) 0 0 • ((bar (lin₁ h)).submatrix .succ .succ)ᵀ) := by
    ext (i | i) (j | j)
    exacts [mul_comm (bar (lin₀ h⁻¹) i.succ j.succ) (bar (lin₀ h) 0 0), rfl, rfl, rfl]
  refine congr(det $this).trans ?_
  rw [det_fromBlocks_zero₂₁, det_smul, det_smul, det_transpose, det_of_row (M := bar (lin₁ h)) (res_lin₁ h),
    det_of_column (M := bar (lin₀ h⁻¹)) (res_lin₀ _), Fintype.card_fin]
  refine (one_mul _).symm.trans ?_
  rw [← (congrArg₂ (· * ·) (corner₀ h) (corner₁ h)).trans (one_mul 1)]; ring

def unit : S := (bar x.U).det ^ (𝔖.F.p ^ (𝔖.F.f - 2 + 1) - 1) * (bar x.V⁻¹).det ^ (𝔖.F.p - 1)

@[simp] theorem unit_map : unit (x.map c) = c (unit x) := by simp only [unit, map_mul, map_pow, AlgHom.map_det]; rfl

theorem isUnit_unit : IsUnit (unit x) :=
  (((Group.isUnit _).map (detMonoidHom.comp bar)).pow _).mul (((Group.isUnit _).map (detMonoidHom.comp bar)).pow _)

theorem unit_smul : unit (h • x) = ((bar (lin₁ h)).det * (bar (lin₀ h⁻¹)).det) ^ (𝔖.F.q - 1) * unit x := by
  have q : 𝔖.F.q = 𝔖.F.p ^ (𝔖.F.f - 2 + 1) * 𝔖.F.p := by have := 𝔖.two_le; rw [𝔖.F.q_eq, ← pow_succ]; congr 1; omega
  obtain ⟨r, e⟩ := Nat.exists_eq_add_one.2 𝔖.F.p_pos
  obtain ⟨s, e'⟩ := Nat.exists_eq_add_one.2 (pow_pos 𝔖.F.p_pos (𝔖.F.f - 2 + 1))
  simp only [unit, Display.smul_U, Display.smul_V, _root_.mul_inv_rev, ← map_inv Φ₁, ← map_inv lin₀, inv_inv, map_mul, det_mul, det_Φ₀, det_Φ₁,
    frob_apply, q, e', pow_one]
  simp only [e, Nat.add_sub_cancel, show (s + 1) * (r + 1) = s * r + s + r + 1 by ring]; ring

def Deep (j : ℕ) : Prop := ∀ a b, a + b < j → least x a * most x b = 0

open MvPolynomial in
theorem exists_most_pow (𝔖 : Setup) : ∃ n : ℕ, ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] (x : 𝔖.Display S),
    Deep x 𝔖.m → ∀ b, most x b ^ 𝔖.F.p ^ n = 0 := by
  let P := MvPolynomial (Fin 4 × 𝔖.N × 𝔖.N) 𝔖.k
  let M (l : Fin 4) : Mat 𝔖.m P := .of fun i j => X (l, i, j)
  let u := hasse (ρ₀ 𝔖 P) (ρ₁ 𝔖 P) (M 0) (M 1)
  let d := hasse (ρ₁ 𝔖 P) (ρ₀ 𝔖 P) (M 2) (M 3)
  let I : Ideal P := .span (.range (fun i : 𝔖.N × 𝔖.N => ((M 1)ᵀ * M 2) i.1 i.2 - (1 : Mat 𝔖.m P) i.1 i.2) ∪
    .range (fun i : 𝔖.N × 𝔖.N => ((M 0)ᵀ * M 3) i.1 i.2 - (1 : Mat 𝔖.m P) i.1 i.2) ∪ (fun a : ℕ × ℕ => d a.1 * u a.2) '' {a | a.1 + a.2 < 𝔖.m})
  have md {S : Type} [CommRing S] [Algebra 𝔖.k S] (f : P →+* S) (b) : f (d b) = hasse (ρ₁ 𝔖 S) (ρ₀ 𝔖 S) ((M 2).map f) ((M 3).map f) b :=
    map_hasse _ _ _ _ f (by simp) (by simp) b
  have key {S : Type} [CommRing S] [Algebra 𝔖.k S] (f : P →+* S) : I ≤ RingHom.ker f ↔
      (((M 1).map f)ᵀ * (M 2).map f = 1 ∧ ((M 0).map f)ᵀ * (M 3).map f = 1) ∧
        ∀ b a, b + a < 𝔖.m → f (d b) * hasse (ρ₀ 𝔖 S) (ρ₁ 𝔖 S) ((M 0).map f) ((M 1).map f) a = 0 := by
    simp only [I, Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff]
    simp [← map_hasse (ρ₀ 𝔖 P) (ρ₁ 𝔖 P) _ _ (τ := ρ₀ 𝔖 S) (τ' := ρ₁ 𝔖 S) f (by simp) (by simp), u, Set.subset_def, sub_eq_zero, ← Matrix.ext_iff,
      mul_apply, one_apply]
  obtain ⟨n, le⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  refine ⟨n, fun S _ _ x z b => ?_⟩
  have rad : d b ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := 𝔖.k)]
    intro v z
    obtain ⟨⟨e, e'⟩, z⟩ := (key (aeval v).toRingHom).1 z
    simp only [md] at z
    exact (md (aeval v).toRingHom b).trans
      (hasse_eq_zero (bijective_iterateFrobenius 𝔖.k 𝔖.F.p _).2 (bijective_iterateFrobenius 𝔖.k 𝔖.F.p 1).2 e e' z b)
  let f : P →+* S := eval₂Hom (algebraMap _ _) fun i => ![bar x.U, bar x.V, (bar x.V⁻¹)ᵀ, (bar x.U⁻¹)ᵀ] i.1 i.2.1 i.2.2
  have e (l) : (M l).map f = ![bar x.U, bar x.V, (bar x.V⁻¹)ᵀ, (bar x.U⁻¹)ᵀ] l := Matrix.ext fun _ _ => eval₂Hom_X' ..
  have eq (b) : f (d b) = most x b := by rw [md, e, e]; rfl
  refine pow_eq_zero_of_le (Nat.lt_pow_self 𝔖.F.p_prime.one_lt).le ?_
  rw [← eq, ← map_pow]
  refine (key f).2 ⟨by simp [e, ← transpose_mul], fun b a l => ?_⟩ (le (Ideal.pow_mem_pow rad n))
  rw [eq, e, e, mul_comm]; exact z a b (by omega)

end RamanujanBound.Tube.Hasse
