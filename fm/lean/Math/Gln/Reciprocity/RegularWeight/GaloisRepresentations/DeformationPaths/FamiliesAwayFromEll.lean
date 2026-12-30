import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace OfSt

def blk {m : ℕ} {X : Type} (β : Bool) (M : BlockMatrix₃ m X) : Matrix (Fin m) (Fin m) X :=
  if β then M.toBlocks₁₁ else M.toBlocks₂₂

def Fam : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (t : A.R) (H : Subgroup G)
    (ρ : G → Matrix (Fin m) (Fin m) (OE E)) (n e : ℕ) (u w : Matrix (Fin m) (Fin m) (Polynomial (Ql l)))
    (d : Polynomial (Ql l)), t ∈ maximalIdeal A.R → IsHom H ρ → ρ 1 = 1 →
    (∀ g ∈ H, ∀ i j, (ρ g - 1) i j ∈ Ideal.span {(l : OE E) ^ (n + 2 * e)}) →
    (∀ i j k, (u i j).coeff k ∈ OE E ∧ (w i j).coeff k ∈ OE E) → (∀ k, d.coeff k ∈ OE E) →
    u * w = (Polynomial.C ((l : Ql l) ^ (2 * e)) * d) • (1 : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) →
    w * u = (Polynomial.C ((l : Ql l) ^ (2 * e)) * d) • (1 : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) →
    d.eval 0 = 1 →
    ∃ s : G → Matrix (Fin m) (Fin m) A.R, IsHom H s ∧ s 1 = 1 ∧
      (∀ g ∈ H, ∀ k : ℕ, (∀ i j, (ρ g - 1) i j ∈ Ideal.span {(l : OE E) ^ (k + 2 * e)}) →
        ∀ i j, (s g - 1) i j ∈ Ideal.span {(l : A.R) ^ k}) ∧
      ∀ b : OPt A, ∀ g ∈ H, ((s g).map b).map ((↑) : OE E → Ql l) * u.map (Polynomial.eval (b t : Ql l)) =
        u.map (Polynomial.eval (b t : Ql l)) * (ρ g).map ((↑) : OE E → Ql l)

def qm {l : ℕ} [Fact l.Prime] {m : ℕ} (pol : Prop) (u w : Bool → Matrix (Fin m) (Fin m) (Polynomial (Ql l)))
    (y : Ql l) : BlockMatrix₃ m (Ql l) :=
  Matrix.fromBlocks ((u true).map (Polynomial.eval y)) 0 0
    (if pol then ((w true).map (Polynomial.eval y))ᵀ else (u false).map (Polynomial.eval y))

def IsBlockPathData {l : ℕ} [Fact l.Prime] {m : ℕ} (E : Cf l) (e : ℕ) (u w : Matrix (Fin m) (Fin m) (Polynomial (Ql l)))
    (d : Polynomial (Ql l)) : Prop :=
  (∀ i j k, (u i j).coeff k ∈ OE E ∧ (w i j).coeff k ∈ OE E) ∧ (∀ k, d.coeff k ∈ OE E) ∧
    u * w = (Polynomial.C ((l : Ql l) ^ (2 * e)) * d) • (1 : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) ∧
    w * u = (Polynomial.C ((l : Ql l) ^ (2 * e)) * d) • (1 : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) ∧
    d.eval 0 = 1

def Blk : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L' : Fld) (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (t : A.R)
    (H : Subgroup G) (a' : G → OE E) (r' : G → BlockMatrix₃ m (OE E)) (c e : ℕ)
    (u w : Bool → Matrix (Fin m) (Fin m) (Polynomial (Ql l))) (d : Bool → Polynomial (Ql l)),
    t ∈ maximalIdeal A.R → H ≤ Gal L' → IsBlockInducedHom pol L' H a' r' →
    (∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ∀ i j,
      ‖((r' g - 1) i j : Ql l)‖ ≤ ε) →
    (∀ g ∈ H, ∀ i j, (r' g - 1) i j ∈ Ideal.span {(l : OE E) ^ (c + 1 + 2 * e)}) →
    (∀ β : Bool, (¬ pol ∨ β = true) → IsBlockPathData E e (u β) (w β) (d β)) →
    ∃ σ : G → BlockMatrix₃ m A.R, IsContinuousLift pol L' a' r' H A σ ∧ OneMod H (Ideal.span {(l : A.R) ^ c}) σ ∧
      ∀ b : OPt A, ∀ g ∈ H, ((σ g).map b).map ((↑) : OE E → Ql l) * qm pol u w (b t : Ql l) =
        qm pol u w (b t : Ql l) * (r' g).map ((↑) : OE E → Ql l)

def Data : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
    (R R' : G → BlockMatrix₃ m (Ql l)) (x : Ql l) (c : ℕ), Pair pol L B a R R' → InertiallyConjugateAwayFromEll L B R R' → x ≠ 0 → ‖x‖ < 1 →
    (∀ g ∈ Gal (kp L), ∀ i j, ‖R g i j - R' g i j‖ ≤ ‖x‖ ^ 2) →
    ∃ (N : Fld) (E₁ : Cf l) (e : ℕ), FiniteDimensional ℚ N ∧ FiniteDimensional ℚ_[l] E₁ ∧
      (∀ g ∈ Gal (kp L), g ∈ Gal N → ∀ i j, ‖(R' g - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ (c + 1 + 2 * e)) ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → (l : Zb) ∉ P → ∀ β : Bool, (¬ pol ∨ β = true) →
        ∃ (u w : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) (d : Polynomial (Ql l)), IsBlockPathData E₁ e u w d ∧
          u.map (Polynomial.eval 0) = (l : Ql l) ^ e • (1 : Matrix (Fin m) (Fin m) (Ql l)) ∧
          ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N, blk β (R g) * u.map (Polynomial.eval x) =
            u.map (Polynomial.eval x) * blk β (R' g)

def Gen : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
    (R R' : G → BlockMatrix₃ m (Ql l)), Pair pol L B a R R' → InertiallyConjugateAwayFromEll L B R R' →
    ∀ (E : Cf l) (F' : Fld) (P : Ideal Zb) (r' : G → BlockMatrix₃ m (OE E)), FiniteDimensional ℚ F' → kp L ≤ F' →
      P.IsMaximal → ¬ Off B P → (l : Zb) ∉ P → AutomorphyLiftingStatement.loc F' P ≤ Gal L → AgreesOn₂ (Gal F') r' R' →
      BothBlocksGeneric pol (AutomorphyLiftingStatement.loc F' P) r'

def GenericBlockConjInvariant : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (E : Cf l) (H : Subgroup G)
    (σ τ : G → BlockMatrix₃ m (OE E)) (q₁ q₂ : Matrix (Fin m) (Fin m) (Ql l)), q₁.det ≠ 0 → q₂.det ≠ 0 →
    BothBlocksGeneric pol H σ → (∀ g ∈ H, (τ g).map ((↑) : OE E → Ql l) * Matrix.fromBlocks q₁ 0 0 q₂ =
      Matrix.fromBlocks q₁ 0 0 q₂ * (σ g).map ((↑) : OE E → Ql l)) → BothBlocksGeneric pol H τ

end OfSt
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace OfAsm
open OfSt

variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem mem_integers_mono₂ {E₁ E : Cf l} (h : E₁ ≤ E) {y : Ql l} (hy : y ∈ OE E₁) : y ∈ OE E :=
  mem_coefficientRing_iff.2 ⟨h (mem_coefficientRing_iff.1 hy).1, (mem_coefficientRing_iff.1 hy).2⟩

theorem isBlockPathData_mono {E₁ E : Cf l} (h : E₁ ≤ E) {e : ℕ} {u w : Matrix (Fin m) (Fin m) (Polynomial (Ql l))}
    {d : Polynomial (Ql l)} (hB : IsBlockPathData E₁ e u w d) : IsBlockPathData E e u w d :=
  ⟨fun i j k => ⟨mem_integers_mono₂ h (hB.1 i j k).1, mem_integers_mono₂ h (hB.1 i j k).2⟩, fun k => mem_integers_mono₂ h (hB.2.1 k),
    hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2⟩

theorem span_of_norm {E : Cf l} (o : OE E) (k : ℕ) (h : ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k) :
    o ∈ Ideal.span {(l : OE E) ^ k} := by
  refine Ideal.mem_span_singleton.2 (dvd_of_norm ?_ ?_)
  · push_cast; exact pow_ne_zero _ l_ne
  · simpa [norm_pow] using h

theorem cm {E : Cf l} {ι : Type} [Fintype ι] [DecidableEq ι] (o : Matrix ι ι (OE E)) (i j : ι) :
    (((o - 1) i j : OE E) : Ql l) = (o.map ((↑) : OE E → Ql l) - 1) i j := by
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem eval_ne {E : Cf l} {d : Polynomial (Ql l)} (hd : ∀ k, d.coeff k ∈ OE E) (h0 : d.eval 0 = 1)
    {y : Ql l} (hy : ‖y‖ < 1) : d.eval y ≠ 0 := by
  have hc : ∀ k, d.divX.coeff k ∈ (Ol l).toSubring := fun k => by
    rw [Polynomial.coeff_divX]; exact (hd _).2
  have hyO : y ∈ (Ol l).toSubring := mem_padicClosureIntegers_iff_norm_le_one₂.2 hy.le
  have hc' : (d.divX.coeffs : Set (Ql l)) ⊆ (Ol l).toSubring := fun z hz => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hz; exact hc n
  have hq : d.divX = (d.divX.toSubring _ hc').map (Ol l).toSubring.subtype := by
    rw [Polynomial.map_toSubring]
  have hev : d.divX.eval y ∈ (Ol l).toSubring := by
    rw [hq, Polynomial.eval_map]
    have : y = (Ol l).toSubring.subtype ⟨y, hyO⟩ := rfl
    rw [this, Polynomial.eval₂_hom]; exact Subtype.property _
  have hn : ‖d.divX.eval y‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 hev
  have hsplit : d.eval y = y * d.divX.eval y + 1 := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add d]
    simp [Polynomial.coeff_zero_eq_eval_zero, h0]
  intro h0'
  rw [h0'] at hsplit
  have : ‖y * d.divX.eval y‖ = 1 := by
    rw [show y * d.divX.eval y = -1 by linear_combination -hsplit]; simp
  rw [norm_mul] at this
  nlinarith [norm_nonneg y, norm_nonneg (d.divX.eval y)]

theorem map_ev {ι : Type} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι (Polynomial (Ql l))) (y : Ql l) :
    (M * N).map (Polynomial.eval y) = M.map (Polynomial.eval y) * N.map (Polynomial.eval y) :=
  Matrix.map_mul (f := Polynomial.evalRingHom y)

theorem map_sc {ι : Type} [Fintype ι] [DecidableEq ι] (p : Polynomial (Ql l)) (y : Ql l) :
    (p • (1 : Matrix ι ι (Polynomial (Ql l)))).map (Polynomial.eval y) = p.eval y • (1 : Matrix ι ι (Ql l)) := by
  ext i j; simp [Matrix.one_apply]; split_ifs <;> simp

theorem det_ne {E : Cf l} {e : ℕ} {u w : Matrix (Fin m) (Fin m) (Polynomial (Ql l))} {d : Polynomial (Ql l)}
    (hB : IsBlockPathData E e u w d) {y : Ql l} (hy : ‖y‖ < 1) :
    (u.map (Polynomial.eval y)).det ≠ 0 ∧ (w.map (Polynomial.eval y)).det ≠ 0 := by
  have h := congrArg (fun M => (M.map (Polynomial.eval y)).det) hB.2.2.1
  simp only [map_ev, map_sc, Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h
  have hne : (Polynomial.C ((l : Ql l) ^ (2 * e)) * d).eval y ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (pow_ne_zero _ l_ne) (eval_ne hB.2.1 hB.2.2.2.2 hy)
  have h2 : (u.map (Polynomial.eval y)).det * (w.map (Polynomial.eval y)).det ≠ 0 := by
    rw [h]; exact pow_ne_zero _ hne
  exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩

theorem ev0 {E : Cf l} {e : ℕ} {u w : Matrix (Fin m) (Fin m) (Polynomial (Ql l))} {d : Polynomial (Ql l)}
    (hB : IsBlockPathData E e u w d) (hu : u.map (Polynomial.eval 0) = (l : Ql l) ^ e • (1 : Matrix (Fin m) (Fin m) (Ql l))) :
    w.map (Polynomial.eval 0) = (l : Ql l) ^ e • (1 : Matrix (Fin m) (Fin m) (Ql l)) := by
  have h := congrArg (fun M => M.map (Polynomial.eval 0)) hB.2.2.1
  simp only [map_ev, map_sc, hu, Polynomial.eval_mul, Polynomial.eval_C, hB.2.2.2.2, mul_one] at h
  have hl : (l : Ql l) ^ e ≠ 0 := pow_ne_zero _ l_ne
  rw [smul_mul_assoc, one_mul, pow_mul', sq, mul_smul] at h
  exact smul_right_injective _ hl h

theorem generic_of_intertwining (H : Subgroup G) (S T : G → Matrix (Fin m) (Fin m) (Ql l)) (q : Matrix (Fin m) (Fin m) (Ql l))
    (hq0 : q.det ≠ 0) (hrel : ∀ g ∈ H, T g * q = q * S g) (hS : GenM H S) : GenM H T := by
  have hq : IsUnit q.det := isUnit_iff_ne_zero.2 hq0
  intro X hX
  have hY := hS (q⁻¹ * X * q) (fun g hg => by
    have hT : S g = q⁻¹ * T g * q := by
      rw [Matrix.mul_assoc, hrel g hg, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hq, Matrix.one_mul]
    rw [hT]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hq]
    rw [← Matrix.mul_assoc X, hX g hg]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc])
  have : X = q * (q⁻¹ * X * q) * q⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hq, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hq, Matrix.mul_one]
  rw [this, hY]; simp

theorem blk_rel (M N : BlockMatrix₃ m (Ql l)) (q₁ q₂ : Matrix (Fin m) (Fin m) (Ql l))
    (h : M * Matrix.fromBlocks q₁ 0 0 q₂ = Matrix.fromBlocks q₁ 0 0 q₂ * N) :
    M.toBlocks₁₁ * q₁ = q₁ * N.toBlocks₁₁ ∧ M.toBlocks₂₂ * q₂ = q₂ * N.toBlocks₂₂ := by
  rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks N, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at h
  have h1 := congrArg Matrix.toBlocks₁₁ h
  have h2 := congrArg Matrix.toBlocks₂₂ h
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

theorem genCj_holds : GenericBlockConjInvariant := by
  intro l _ m pol E H σ τ q₁ q₂ h₁ h₂ hg hrel
  have hr := fun g hg => blk_rel _ _ q₁ q₂ (hrel g hg)
  refine ⟨generic_of_intertwining H _ _ q₁ h₁ (fun g hg => (hr g hg).1) hg.1, fun hp => ?_⟩
  exact generic_of_intertwining H _ _ q₂ h₂ (fun g hg => (hr g hg).2) (hg.2 hp)

theorem mapInj {E : Cf l} {ι : Type} {M N : Matrix ι ι (OE E)}
    (h : M.map ((↑) : OE E → Ql l) = N.map ((↑) : OE E → Ql l)) : M = N :=
  Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)

theorem map_coe_matrix_mul₂ {E : Cf l} {ι : Type} [Fintype ι] (M N : Matrix ι ι (OE E)) :
    (M * N).map ((↑) : OE E → Ql l) = M.map ((↑) : OE E → Ql l) * N.map ((↑) : OE E → Ql l) :=
  Matrix.map_mul (f := (OE E).subtype)

theorem splitSymmetricForm_map_coe {E : Cf l} : (SplitSymmetricForm m (OE E)).map ((↑) : OE E → Ql l) = SplitSymmetricForm m (Ql l) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [SplitSymmetricForm, Matrix.one_apply] <;> split_ifs <;> simp

theorem isBlockInducedHom_of_agreesOn {E : Cf l} {pol : Prop} {L L' F' : Fld} {a : G → Ql l} {a' : G → OE E}
    {R' : G → BlockMatrix₃ m (Ql l)} {r' : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    (hg : IsBlockInducedHom pol L (Gal (kp L)) a R') (hF : Gal F' ≤ Gal (kp L)) (hH : H ≤ Gal F') (hHL : H ≤ Gal L')
    (hLL : Gal L' ≤ Gal L) (ha : ∀ g ∈ Gal F', (a' g : Ql l) = a g) (hr : AgreesOn₂ (Gal F') r' R') :
    IsBlockInducedHom pol L' H a' r' where
  hom g hgH h hhH := mapInj (by
    rw [map_coe_matrix_mul₂, hr _ (hH (H.mul_mem hgH hhH)), hr _ (hH hgH), hr _ (hH hhH)]
    exact hg.hom g (hF (hH hgH)) h (hF (hH hhH)))
  one := mapInj (by rw [hr 1 (one_mem _), hg.one]; simp)
  ev g hgH hgL := by
    have h := hg.ev g (hF (hH hgH)) (hLL hgL)
    rw [← hr g (hH hgH)] at h
    constructor
    · ext i j; exact congrFun (congrFun h.1 i) j
    · ext i j; exact congrFun (congrFun h.2 i) j
  od g hgH hgL := absurd (hHL hgH) hgL
  orth hp g hgH := mapInj (by
    rw [map_coe_matrix_mul₂, map_coe_matrix_mul₂, Matrix.transpose_map, splitSymmetricForm_map_coe, hr g (hH hgH), hg.orth hp g (hF (hH hgH))]
    rw [show (a' g • SplitSymmetricForm m (OE E)).map ((↑) : OE E → Ql l) = (a' g : Ql l) • SplitSymmetricForm m (Ql l) from by
      rw [← splitSymmetricForm_map_coe (E := E)]; ext i j; simp, ha g (hH hgH)])

theorem jmap' {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) : (SplitSymmetricForm m S).map f = SplitSymmetricForm m T := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [SplitSymmetricForm, Matrix.one_apply] <;> split_ifs <;> simp

theorem orth_map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (M : BlockMatrix₃ m S) (s : S)
    (h : M * SplitSymmetricForm m S * Mᵀ = s • SplitSymmetricForm m S) : M.map f * SplitSymmetricForm m T * (M.map f)ᵀ = f s • SplitSymmetricForm m T := by
  have h2 := congrArg (fun X => X.map f) h
  simp only [Matrix.map_mul, jmap'] at h2
  rw [← Matrix.transpose_map, h2, ← jmap' (m := m) f]; ext i j; simp

theorem orth_blk {K : Type} [CommRing K] (X Y : Matrix (Fin m) (Fin m) K) (s : K)
    (h : Matrix.fromBlocks X 0 0 Y * SplitSymmetricForm m K * (Matrix.fromBlocks X 0 0 Y)ᵀ = s • SplitSymmetricForm m K) :
    X * Yᵀ = s • 1 := by
  have h1 := congrArg Matrix.toBlocks₁₂ h
  simp [SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] at h1
  exact h1

theorem diag_eq {K : Type} (M : BlockMatrix₃ m K) [Zero K] (h : M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0) :
    M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [h.1, h.2]

theorem cancel_r {K : Type} [Field K] {X Y q : Matrix (Fin m) (Fin m) K} (hq : q.det ≠ 0) (h : X * q = Y * q) :
    X = Y := by
  have := congrArg (· * q⁻¹) h
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hq)] using this

theorem cancel_sc {K : Type} [Field K] {X Y : BlockMatrix₃ m K} {s : K} (hs : s ≠ 0) (h : X * (s • 1) = (s • 1) * Y) :
    X = Y := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at h
  exact smul_right_injective _ hs h

theorem inv_blk {pol : Prop} {L : Fld} {K : Subgroup G} {a : G → Ql l} {R : G → BlockMatrix₃ m (Ql l)}
    (hg : IsBlockInducedHom pol L K a R) {g : G} (hgK : g ∈ K) (hgL : g ∈ Gal L) :
    (R g⁻¹).toBlocks₁₁ * (R g).toBlocks₁₁ = 1 := by
  have h := hg.hom g⁻¹ (K.inv_mem hgK) g hgK
  rw [inv_mul_cancel, hg.one, diag_eq (R g⁻¹) (hg.ev _ (K.inv_mem hgK) ((Gal L).inv_mem hgL)),
    diag_eq (R g) (hg.ev _ hgK hgL), Matrix.fromBlocks_multiply] at h
  have := congrArg Matrix.toBlocks₁₁ h
  have h1 : (1 : BlockMatrix₃ m (Ql l)).toBlocks₁₁ = 1 := by rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁]
  rw [h1] at this
  simpa using this.symm

theorem qm0 {E : Cf l} {pol : Prop} {e : ℕ} {u w : Bool → Matrix (Fin m) (Fin m) (Polynomial (Ql l))}
    {d : Bool → Polynomial (Ql l)}
    (h : ∀ β : Bool, (¬ pol ∨ β = true) → IsBlockPathData E e (u β) (w β) (d β) ∧
      (u β).map (Polynomial.eval 0) = (l : Ql l) ^ e • (1 : Matrix (Fin m) (Fin m) (Ql l))) :
    qm pol u w 0 = (l : Ql l) ^ e • (1 : BlockMatrix₃ m (Ql l)) := by
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  unfold qm
  rw [(h true (Or.inr rfl)).2]
  split_ifs with hp
  · rw [ev0 (h true (Or.inr rfl)).1 (h true (Or.inr rfl)).2, Matrix.transpose_smul, Matrix.transpose_one]
  · rw [(h false (Or.inl hp)).2]

theorem blk_t {K : Type} (M : BlockMatrix₃ m K) : blk true M = M.toBlocks₁₁ := rfl
theorem blk_f {K : Type} (M : BlockMatrix₃ m K) : blk false M = M.toBlocks₂₂ := rfl

theorem diag_map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (M : BlockMatrix₃ m S)
    (h : M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0) : (M.map f).toBlocks₁₂ = 0 ∧ (M.map f).toBlocks₂₁ = 0 := by
  constructor
  · rw [show (M.map f).toBlocks₁₂ = M.toBlocks₁₂.map f from rfl, h.1]; simp
  · rw [show (M.map f).toBlocks₂₁ = M.toBlocks₂₁.map f from rfl, h.2]; simp

theorem offFam_of (hD : OfSt.Data) (hB : OfSt.Blk) (hG : OfSt.Gen) (hC : OfSt.GenericBlockConjInvariant) : T.OffFam := by
  intro l _ m pol L B a R R' x c hP hO hx hx1 hRR
  obtain ⟨N, E₁, e, hN, hE₁, hNl, hpath⟩ := hD l m pol L B a R R' x c hP hO hx hx1 hRR
  refine ⟨N, E₁, hN, hE₁, ?_⟩
  intro E hEE _ F' L' P x' a' r r' A t hF' hkF hLL hPm hOff hlP hloc hx' ha' hr hr' ht
  have hF : Gal F' ≤ Gal (kp L) := Gal_anti hkF
  have hHF : AutomorphyLiftingStatement.loc F' P ≤ Gal F' := inf_le_right
  have hHL' : AutomorphyLiftingStatement.loc F' P ≤ Gal L' := hloc.trans inf_le_left
  have hHN : AutomorphyLiftingStatement.loc F' P ≤ Gal N := hloc.trans inf_le_right
  have hL'L : Gal L' ≤ Gal L := Gal_anti hLL
  have hp' : ∀ β : Bool, ∃ (u w : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) (d : Polynomial (Ql l)),
      (¬ pol ∨ β = true) → IsBlockPathData E e u w d ∧
        u.map (Polynomial.eval 0) = (l : Ql l) ^ e • (1 : Matrix (Fin m) (Fin m) (Ql l)) ∧
        ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N, blk β (R g) * u.map (Polynomial.eval x) =
          u.map (Polynomial.eval x) * blk β (R' g) := by
    intro β
    by_cases hβ : ¬ pol ∨ β = true
    · obtain ⟨u, w, d, h1, h2, h3⟩ := hpath P hPm hOff hlP β hβ
      exact ⟨u, w, d, fun _ => ⟨isBlockPathData_mono hEE h1, h2, h3⟩⟩
    · exact ⟨1, 1, 1, fun h => absurd h hβ⟩
  choose u w d hud using hp'
  have hGH : IsBlockInducedHom pol L' (AutomorphyLiftingStatement.loc F' P) a' r' := isBlockInducedHom_of_agreesOn hP.gh' hF hHF hHL' hL'L ha' hr'
  have hcont : ∀ ε > (0 : ℝ), ∃ N' : Fld, FiniteDimensional ℚ N' ∧ ∀ g ∈ AutomorphyLiftingStatement.loc F' P, g ∈ Gal N' →
      ∀ i j, ‖((r' g - 1) i j : Ql l)‖ ≤ ε := by
    intro ε hε
    obtain ⟨N', h1, h2⟩ := hP.cont ε hε
    exact ⟨N', h1, fun g hg hgN i j => by rw [cm, hr' g (hHF hg)]; exact (h2 g (hF (hHF hg)) hgN i j).2⟩
  have hcong : ∀ g ∈ AutomorphyLiftingStatement.loc F' P, ∀ i j, (r' g - 1) i j ∈ Ideal.span {(l : OE E) ^ (c + 1 + 2 * e)} := by
    intro g hg i j
    apply span_of_norm
    rw [cm, hr' g (hHF hg)]; exact hNl g (hF (hHF hg)) (hHN hg) i j
  obtain ⟨σ, hL, hone, hval⟩ := hB l m pol L' E A t (AutomorphyLiftingStatement.loc F' P) a' r' c e u w d ht hHL' hGH hcont hcong
    (fun β hβ => (hud β hβ).1)
  have hgen : BothBlocksGeneric pol (AutomorphyLiftingStatement.loc F' P) r' :=
    hG l m pol L B a R R' hP hO E F' P r' hF' hkF hPm hOff hlP (hHL'.trans hL'L) hr'
  refine ⟨hgen, σ, hL, hone, fun b => ⟨fun hb0 g hg => ?_, fun hbx => ?_⟩⟩
  · apply mapInj
    have h := hval b g hg
    have h0 : ((b t : OE E) : Ql l) = 0 := by rw [hb0]; rfl
    rw [h0, qm0 (fun β hβ => ⟨(hud β hβ).1, (hud β hβ).2.1⟩)] at h
    exact cancel_sc (pow_ne_zero _ l_ne) h
  · have hy : ((b t : OE E) : Ql l) = x := by rw [hbx, hx']
    have hB1 := (hud true (Or.inr rfl)).1
    have hd1 := det_ne hB1 hx1
    let q₂ : Matrix (Fin m) (Fin m) (Ql l) :=
      if pol then ((w true).map (Polynomial.eval x))ᵀ else (u false).map (Polynomial.eval x)
    have hq₂ : q₂.det ≠ 0 := by
      by_cases hp : pol
      · simp only [q₂, if_pos hp, Matrix.det_transpose]; exact hd1.2
      · simp only [q₂, if_neg hp]; exact (det_ne (hud false (Or.inl hp)).1 hx1).1
    have hrel : ∀ g ∈ AutomorphyLiftingStatement.loc F' P, ((σ g).map b).map ((↑) : OE E → Ql l) *
        Matrix.fromBlocks ((u true).map (Polynomial.eval x)) 0 0 q₂ =
        Matrix.fromBlocks ((u true).map (Polynomial.eval x)) 0 0 q₂ * (r' g).map ((↑) : OE E → Ql l) := by
      intro g hg; have := hval b g hg; rw [hy] at this; exact this
    refine ⟨hC l m pol E _ r' (fun g => (σ g).map b) _ q₂ hd1.1 hq₂ hgen hrel, fun g hg => ?_⟩
    have hgH : g ∈ AutomorphyLiftingStatement.loc F' P := ⟨Ine_le_Dec P hg.1, hg.2⟩
    have hgL : g ∈ Gal L := hL'L (hHL' hgH)
    have hgLN : g ∈ Ine P ⊓ Gal L ⊓ Gal N := ⟨⟨hg.1, hgL⟩, hHN hgH⟩
    apply mapInj
    rw [hr g hg.2]
    have hRd := hP.gh.ev g (hF hg.2) hgL
    have hMd : (((σ g).map b).map ((↑) : OE E → Ql l)).toBlocks₁₂ = 0 ∧
        (((σ g).map b).map ((↑) : OE E → Ql l)).toBlocks₂₁ = 0 :=
      diag_map (OE E).subtype _ (diag_map b.toRingHom _ (hL.gh.ev g hgH (hHL' hgH)))
    have hbl := blk_rel _ _ _ _ (hrel g hgH)
    rw [hr' g hg.2] at hbl
    have h11 : (((σ g).map b).map ((↑) : OE E → Ql l)).toBlocks₁₁ = (R g).toBlocks₁₁ := by
      have := (hud true (Or.inr rfl)).2.2 g hgLN
      rw [blk_t, blk_t] at this
      exact cancel_r hd1.1 (hbl.1.trans this.symm)
    have h22 : (((σ g).map b).map ((↑) : OE E → Ql l)).toBlocks₂₂ = (R g).toBlocks₂₂ := by
      by_cases hp : pol
      · have hM : ((σ g).map b).map ((↑) : OE E → Ql l) * SplitSymmetricForm m (Ql l) *
            (((σ g).map b).map ((↑) : OE E → Ql l))ᵀ = ((a' g : OE E) : Ql l) • SplitSymmetricForm m (Ql l) := by
          have h1 := orth_map b.toRingHom _ _ (hL.gh.orth hp g hgH)
          have h2 := orth_map (OE E).subtype _ _ h1
          simpa using h2
        rw [diag_eq _ hMd] at hM
        have hR := hP.gh.orth hp g (hF hg.2)
        rw [diag_eq _ hRd] at hR
        have e1 := orth_blk _ _ _ hM
        have e2 := orth_blk _ _ _ hR
        rw [ha' g hg.2, h11, ← e2] at e1
        have e3 := congrArg (fun X => (R g⁻¹).toBlocks₁₁ * X) e1
        simp only [← Matrix.mul_assoc, inv_blk hP.gh (hF hg.2) hgL, Matrix.one_mul] at e3
        exact Matrix.transpose_injective e3
      · have := (hud false (Or.inl hp)).2.2 g hgLN
        rw [blk_f, blk_f] at this
        have hb2 := hbl.2
        simp only [q₂, if_neg hp] at hb2
        exact cancel_r (det_ne (hud false (Or.inl hp)).1 hx1).1 (hb2.trans this.symm)
    rw [diag_eq _ hMd, diag_eq (R g) hRd, h11, h22]

end OfAsm
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.TangentBoundStatements₂
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

structure IsDerivativeCocycle (pol : Prop) (L : Fld) (H : Subgroup G) (σ z : G → BlockMatrix₃ m (Ql l)) : Prop where
  off : ∀ g, g ∉ H → z g = 0
  derivationMul : ∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g * σ h + σ g * z h
  ev : ∀ g ∈ H, g ∈ Gal L → (z g).toBlocks₁₂ = 0 ∧ (z g).toBlocks₂₁ = 0
  od : ∀ g ∈ H, g ∉ Gal L → (z g).toBlocks₁₁ = 0 ∧ (z g).toBlocks₂₂ = 0
  orth : pol → ∀ g ∈ H, z g * SplitSymmetricForm m (Ql l) * (σ g)ᵀ + σ g * SplitSymmetricForm m (Ql l) * (z g)ᵀ = 0
  cont : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ∀ i j, ‖z g i j‖ ≤ ε

def qm (σ : G → BlockMatrix₃ m (OE E)) : G → BlockMatrix₃ m (Ql l) := fun g => (σ g).map ((↑) : OE E → Ql l)

def zc {A : CompleteNoetherianLocalAlgebra E} (H : Subgroup G) (r : G → BlockMatrix₃ m A.R) (δ : A.R →ₗ[OE E] Ql l) : G → BlockMatrix₃ m (Ql l) :=
  fun g => if g ∈ H then (r g).map δ else 0

def Det : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (L : Fld) (a : G → OE E)
  (r₀ : G → BlockMatrix₃ m (OE E)) (ι : Type) (D : ι → Subgroup G) (R₀ : CompleteNoetherianLocalAlgebra E) (ρ : ι → G → BlockMatrix₃ m R₀.R)
  (y : OPt R₀) (δ : R₀.R →ₗ[OE E] Ql l), FiniteDimensional ℚ_[l] E → IsLoc pol L a r₀ D R₀ ρ →
  δ ∈ Tan R₀ ⊥ y.pt → (∀ v, ∀ g ∈ D v, ∀ i j, δ (ρ v g i j) = 0) → δ = 0

def PointOfLiftIsLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (L : Fld) (a : G → OE E)
  (r₀ : G → BlockMatrix₃ m (OE E)) (H : Subgroup G) (A : CompleteNoetherianLocalAlgebra E) (r : G → BlockMatrix₃ m A.R) (y : OPt A),
  FiniteDimensional ℚ_[l] E → IsContinuousLift pol L a r₀ H A r → IsIntegralLift pol L a r₀ H fun g => (r g).map y

def Cocyc : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (L : Fld) (a : G → OE E)
  (r₀ : G → BlockMatrix₃ m (OE E)) (H : Subgroup G) (A : CompleteNoetherianLocalAlgebra E) (r : G → BlockMatrix₃ m A.R) (y : OPt A)
  (δ : A.R →ₗ[OE E] Ql l), FiniteDimensional ℚ_[l] E → IsContinuousLift pol L a r₀ H A r → δ ∈ Tan A ⊥ y.pt →
  IsDerivativeCocycle pol L H (qm fun g => (r g).map y) (zc H r δ)

def LocOff : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (F L : Fld) (a : G → OE E)
  (r₀ σ : G → BlockMatrix₃ m (OE E)) (P : Ideal Zb) (S : Submodule (Ql l) (G → BlockMatrix₃ m (Ql l))),
  FiniteDimensional ℚ_[l] E → FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∉ P →
  AutomorphyLiftingStatement.loc F P ≤ Gal L → IsIntegralLift pol L a r₀ (AutomorphyLiftingStatement.loc F P) σ → OneMod (AutomorphyLiftingStatement.loc F P) (maximalIdealExtension E (OE E)) σ →
  BothBlocksGeneric pol (AutomorphyLiftingStatement.loc F P) σ → (∀ z ∈ S, IsDerivativeCocycle pol L (AutomorphyLiftingStatement.loc F P) (qm σ) z) →
  FiniteDimensional (Ql l) S ∧ Module.finrank (Ql l) S ≤ Nat.card (Omg m pol)

def LocReal : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (L : Fld) (a : G → OE E)
  (σ : G → BlockMatrix₃ m (OE E)) (c : G) (S : Submodule (Ql l) (G → BlockMatrix₃ m (Ql l))),
  c * c = 1 → c ∉ Gal L → IsBlockInducedHom pol L (Subgroup.zpowers c) a σ → (pol → a c = 1) →
  (∀ z ∈ S, IsDerivativeCocycle pol L (Subgroup.zpowers c) (qm σ) z) →
  FiniteDimensional (Ql l) S ∧ Module.finrank (Ql l) S ≤ omR m pol

end FramedDeformation.TangentBoundStatements₂
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DerivationExistenceScaling
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

theorem map_mul' {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (M N : BlockMatrix₃ m R) :
    (M * N).map f = M.map f * N.map f := Matrix.map_mul

theorem splitSymmetricForm_map₅ {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) :
    (SplitSymmetricForm m R).map f = SplitSymmetricForm m A := by
  ext (i | i) (j | j) <;> simp [SplitSymmetricForm, Matrix.one_apply]

theorem toBlocks12_map_eq_zero {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (M : BlockMatrix₃ m R)
    (h : M.toBlocks₁₂ = 0) : (M.map f).toBlocks₁₂ = 0 := by
  ext i j; have := congrFun (congrFun h i) j; simp [Matrix.toBlocks₁₂] at this ⊢; simp [this]
theorem toBlocks21_map_eq_zero {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (M : BlockMatrix₃ m R)
    (h : M.toBlocks₂₁ = 0) : (M.map f).toBlocks₂₁ = 0 := by
  ext i j; have := congrFun (congrFun h i) j; simp [Matrix.toBlocks₂₁] at this ⊢; simp [this]
theorem toBlocks11_map_eq_zero {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (M : BlockMatrix₃ m R)
    (h : M.toBlocks₁₁ = 0) : (M.map f).toBlocks₁₁ = 0 := by
  ext i j; have := congrFun (congrFun h i) j; simp [Matrix.toBlocks₁₁] at this ⊢; simp [this]
theorem toBlocks22_map_eq_zero {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (M : BlockMatrix₃ m R)
    (h : M.toBlocks₂₂ = 0) : (M.map f).toBlocks₂₂ = 0 := by
  ext i j; have := congrFun (congrFun h i) j; simp [Matrix.toBlocks₂₂] at this ⊢; simp [this]

theorem isContinuousLift_map₃ {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    {R A : CompleteNoetherianLocalAlgebra E} {ρ : G → BlockMatrix₃ m R.R} (h : IsContinuousLift pol L a r₀ H R ρ) (f : R.R →ₐ[OE E] A.R) :
    IsContinuousLift pol L a r₀ H A (fun g => (ρ g).map f) := by
  have fr : ∀ M : BlockMatrix₃ m R.R, M.map f = M.map (f : R.R →+* A.R) := fun _ => rfl
  refine ⟨⟨fun x hx y hy => ?_, ?_, fun g hg hL => ?_, fun g hg hL => ?_, fun hp g hg => ?_⟩,
    fun K => ?_, fun g hg i j => ?_⟩
  · simp only [fr]; rw [h.gh.hom x hx y hy, map_mul']
  · simp [h.gh.one]
  · obtain ⟨h1, h2⟩ := h.gh.ev g hg hL
    exact ⟨toBlocks12_map_eq_zero (f : R.R →+* A.R) _ h1, toBlocks21_map_eq_zero (f : R.R →+* A.R) _ h2⟩
  · obtain ⟨h1, h2⟩ := h.gh.od g hg hL
    exact ⟨toBlocks11_map_eq_zero (f : R.R →+* A.R) _ h1, toBlocks22_map_eq_zero (f : R.R →+* A.R) _ h2⟩
  · have e := congrArg (fun M => M.map (f : R.R →+* A.R)) (h.gh.orth hp g hg)
    simp only [map_mul', splitSymmetricForm_map₅] at e
    rw [fr, ← Matrix.transpose_map, e]
    ext i j
    rw [← splitSymmetricForm_map₅ (m := m) (f : R.R →+* A.R)]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, RingHom.coe_coe, map_mul,
      AlgHom.commutes]
  · obtain ⟨N, fd, hN⟩ := h.cont K
    refine ⟨N, fd, fun g hg hg' i j => ?_⟩
    have h1 := Ideal.mem_map_of_mem (f : R.R →+* A.R) (hN g hg hg' i j)
    rw [Ideal.map_pow] at h1
    refine Ideal.pow_right_mono ((Ideal.map_le_iff_le_comap (f := (f : R.R →+* A.R))).2 fun r hr =>
      Ideal.mem_comap.2 (LocalLiftingRing.A.map_max f hr)) K ?_
    convert h1 using 1
    simp [Matrix.sub_apply, Matrix.one_apply]
  · have := LocalLiftingRing.A.map_max f (h.red g hg i j)
    simpa using this

end FramedDeformation.DerivationExistenceScaling
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DerivationExistenceScaling
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

abbrev PSu (E : Cf l) : Type := MvPowerSeries Unit (OE E)
def sqI (E : Cf l) : Ideal (PSu E) := Ideal.span {MvPowerSeries.X () ^ 2}

theorem sq_le (fd : FiniteDimensional ℚ_[l] E) :
    (sqI E : Ideal (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd Unit).R) ≤ maximalIdeal (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd Unit).R := by
  intro x hx
  have hx' : x ∈ sqI E := hx
  rw [sqI, Ideal.mem_span_singleton] at hx'
  obtain ⟨c, rfl⟩ := hx'
  exact LocalLiftingRing.A.mem_max.2 (by simp)

def dualNumbersCompleteLocal₂ (fd : FiniteDimensional ℚ_[l] E) : CompleteNoetherianLocalAlgebra E :=
  LocalLiftingRing.A.quotientCompleteLocal (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd Unit) (sqI E) (sq_le fd)

section
variable {R : Type} [CommRing R] [Algebra (OE E) R]

theorem d_one (y : R →ₐ[OE E] OE E) (d : R →ₗ[OE E] OE E)
    (hd : ∀ a b, d (a * b) = y a * d b + y b * d a) : d 1 = 0 := by
  have := hd 1 1; simpa using this

def dualNumberAlgHom (y : R →ₐ[OE E] OE E) (d : R →ₗ[OE E] OE E)
    (hd : ∀ a b, d (a * b) = y a * d b + y b * d a) : R →ₐ[OE E] PSu E ⧸ sqI E where
  toFun r := Ideal.Quotient.mk (sqI E) (MvPowerSeries.C (y r) + MvPowerSeries.C (d r) * MvPowerSeries.X ())
  map_one' := by simp [d_one y d hd]
  map_mul' a b := by
    rw [← map_mul (Ideal.Quotient.mk _)]
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨-MvPowerSeries.C (d a * d b), ?_⟩)
    rw [map_mul y, hd]; simp only [map_mul, map_add]; ring
  map_zero' := by simp
  map_add' a b := by
    rw [← map_add (Ideal.Quotient.mk _)]; congr 1; simp only [map_add]; ring
  commutes' o := by
    have h1 : d (algebraMap (OE E) R o) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, d_one y d hd, smul_zero]
    simp only [h1, AlgHom.commutes, map_zero, zero_mul, add_zero]
    rfl

def dmap (fd : FiniteDimensional ℚ_[l] E) (y : R →ₐ[OE E] OE E) (d : R →ₗ[OE E] OE E)
    (hd : ∀ a b, d (a * b) = y a * d b + y b * d a) : R →ₐ[OE E] (dualNumbersCompleteLocal₂ fd).R := dualNumberAlgHom y d hd

theorem dualNumberAlgHom_apply (y : R →ₐ[OE E] OE E) (d : R →ₗ[OE E] OE E)
    (hd : ∀ a b, d (a * b) = y a * d b + y b * d a) (r : R) :
    dualNumberAlgHom y d hd r = Ideal.Quotient.mk (sqI E)
      (MvPowerSeries.C (y r) + MvPowerSeries.C (d r) * MvPowerSeries.X ()) := rfl

theorem eq_of_dmap_eq (fd : FiniteDimensional ℚ_[l] E) (y : R →ₐ[OE E] OE E) (d d' : R →ₗ[OE E] OE E)
    (hd : ∀ a b, d (a * b) = y a * d b + y b * d a) (hd' : ∀ a b, d' (a * b) = y a * d' b + y b * d' a)
    (r : R) (h : dmap fd y d hd r = dmap fd y d' hd' r) : d r = d' r := by
  replace h : dualNumberAlgHom y d hd r = dualNumberAlgHom y d' hd' r := h
  rw [dualNumberAlgHom_apply, dualNumberAlgHom_apply, Ideal.Quotient.eq, sqI, Ideal.mem_span_singleton,
    MvPowerSeries.X_pow_dvd_iff] at h
  have := h (Finsupp.single () 1) (by simp)
  classical
  simp only [map_sub, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_true,
    mul_one] at this
  simpa [sub_eq_zero] using this
end

end FramedDeformation.DerivationExistenceScaling
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter

noncomputable section
namespace FramedDeformation.DerivationExistenceScaling
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {R : Type} [CommRing R] [Algebra (OE E) R]

section
variable (y : R →ₐ[OE E] OE E) (δ : R →ₗ[OE E] Ql l)
  (hL : ∀ a b, δ (a * b) = (y a : Ql l) * δ b + (y b : Ql l) * δ a)
include hL

theorem del_one : δ 1 = 0 := by have := hL 1 1; simpa using this

theorem del_alg (o : OE E) : δ (algebraMap (OE E) R o) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, del_one y δ hL, smul_zero]

theorem del_span (s : Set R) (hs : Ideal.span s = RingHom.ker (y : R →+* OE E)) :
    ∀ r, δ r ∈ Submodule.span (OE E) (δ '' s) := by
  have key : ∀ r ∈ Ideal.span s, δ r ∈ Submodule.span (OE E) (δ '' s) := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul a x hx h1 =>
      have h0 : y x = 0 := by
        have hx' : x ∈ Ideal.span s := hx
        rw [hs, RingHom.mem_ker] at hx'; simpa using hx'
      rw [smul_eq_mul, hL, h0]
      simp only [ZeroMemClass.coe_zero, zero_mul, add_zero]
      exact Submodule.smul_mem _ (y a) h1
  intro r
  have h1 : r - algebraMap (OE E) R (y r) ∈ Ideal.span s := by
    rw [hs, RingHom.mem_ker]; simp
  have := key _ h1
  rwa [map_sub, del_alg y δ hL, sub_zero] at this
end

end FramedDeformation.DerivationExistenceScaling
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter

noncomputable section
namespace FramedDeformation.DerivationExistenceScaling
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {R : Type} [CommRing R] [Algebra (OE E) R]

theorem mu_mul (μ : Module.Dual E (Ql l)) (o : OE E) (v : Ql l) :
    ((μ ((o : Ql l) * v) : E) : Ql l) = (o : Ql l) * μ v := by
  have : (o : Ql l) * v = (⟨o, (mem_coefficientRing_iff.1 o.2).1⟩ : E) • v := rfl
  rw [this, map_smul, smul_eq_mul, IntermediateField.coe_mul]

theorem exists_scale (t : Finset (Ql l)) : ∃ N : ℕ, ∀ v ∈ t, ‖(l : Ql l) ^ N * v‖ ≤ 1 := by
  have h : ∀ v ∈ t, ∀ᶠ N in atTop, ‖(l : Ql l) ^ N * v‖ ≤ 1 := by
    intro v _
    have h1 : Tendsto (fun N : ℕ => ‖(l : Ql l)‖ ^ N * ‖v‖) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_l).mul_const ‖v‖
    filter_upwards [h1.eventually_lt_const one_pos] with N hN
    rw [norm_mul, norm_pow]; exact hN.le
  exact ((eventually_all_finset t).2 h).exists

theorem exists_d [IsNoetherianRing R] (y : R →ₐ[OE E] OE E) (δ : R →ₗ[OE E] Ql l)
    (hL : ∀ a b, δ (a * b) = (y a : Ql l) * δ b + (y b : Ql l) * δ a) (x : R) (hx : δ x ≠ 0) :
    ∃ d : R →ₗ[OE E] OE E, (∀ a b, d (a * b) = y a * d b + y b * d a) ∧ d x ≠ 0 ∧
      ∀ r, δ r = 0 → d r = 0 := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (RingHom.ker (y : R →+* OE E)) :)
  have hsp := del_span y δ hL (s : Set R) hs
  obtain ⟨μ, hμ⟩ : ∃ μ : Module.Dual E (Ql l), μ (δ x) ≠ 0 := by
    by_contra h
    exact hx ((Module.forall_dual_apply_eq_zero_iff E (δ x)).1 fun μ => not_not.1 fun h' => h ⟨μ, h'⟩)
  obtain ⟨N, hN⟩ := exists_scale (s.image fun g => ((μ (δ g) : E) : Ql l))
  have hmem : ∀ v ∈ Submodule.span (OE E) (δ '' s), (l : Ql l) ^ N * (μ v : Ql l) ∈ OE E := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g, hg, rfl⟩ := hv
      refine mem_coefficientRing_iff.2 ⟨?_, hN _ (Finset.mem_image_of_mem _ hg)⟩
      exact mul_mem (pow_mem (natCast_mem E l) N) (μ (δ g)).2
    | zero => simp [zero_mem]
    | add v w _ _ h1 h2 => rw [map_add, IntermediateField.coe_add, mul_add]; exact add_mem h1 h2
    | smul o v _ h1 =>
      rw [show o • v = (o : Ql l) * v from rfl, mu_mul, mul_left_comm]; exact mul_mem o.2 h1
  let d : R →ₗ[OE E] OE E :=
    { toFun := fun r => ⟨_, hmem _ (hsp r)⟩
      map_add' := fun a b => Subtype.ext (by
        show (l : Ql l) ^ N * (μ (δ (a + b)) : Ql l) =
          (l : Ql l) ^ N * (μ (δ a) : Ql l) + (l : Ql l) ^ N * (μ (δ b) : Ql l)
        rw [map_add, map_add, IntermediateField.coe_add, mul_add])
      map_smul' := fun o r => Subtype.ext (by
        show (l : Ql l) ^ N * (μ (δ (o • r)) : Ql l) = (o : Ql l) * ((l : Ql l) ^ N * (μ (δ r) : Ql l))
        rw [map_smul, show o • δ r = (o : Ql l) * δ r from rfl, mu_mul, mul_left_comm]) }
  have hd : ∀ r, ((d r : OE E) : Ql l) = (l : Ql l) ^ N * (μ (δ r) : Ql l) := fun _ => rfl
  refine ⟨d, fun a b => Subtype.ext ?_, fun h => ?_, fun r hr => Subtype.ext ?_⟩
  · simp only [Subring.coe_add, Subring.coe_mul, hd, hL, map_add, IntermediateField.coe_add, mu_mul]
    ring
  · have h1 := hd x
    rw [h, Subring.coe_zero] at h1
    exact hμ (by exact_mod_cast (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ l_ne))
  · rw [hd, hr]; simp

end FramedDeformation.DerivationExistenceScaling
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section

theorem FramedDeformation.TangentBoundStatements₂.det_holds : FramedDeformation.TangentBoundStatements₂.Det := by
  intro l _ E m pol L a r₀ ι D R₀ ρ y δ fd hloc hT hk
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, δ x ≠ 0 := by
    by_contra h
    exact hne (LinearMap.ext fun x => not_not.1 fun h' => h ⟨x, h'⟩)
  have hL : ∀ a b, δ (a * b) = (y a : Ql l) * δ b + (y b : Ql l) * δ a := hT.1
  obtain ⟨d, hd, hdx, hdk⟩ := FramedDeformation.DerivationExistenceScaling.exists_d y δ hL x hx
  have h0 : ∀ a b, (0 : R₀.R →ₗ[OE E] OE E) (a * b) =
      y a * (0 : R₀.R →ₗ[OE E] OE E) b + y b * (0 : R₀.R →ₗ[OE E] OE E) a := by simp
  let f₀ := FramedDeformation.DerivationExistenceScaling.dmap fd y 0 h0
  let f₁ := FramedDeformation.DerivationExistenceScaling.dmap fd y d hd
  have hs : ∀ v, IsContinuousLift pol L a r₀ (D v) (FramedDeformation.DerivationExistenceScaling.dualNumbersCompleteLocal₂ fd) (fun g => (ρ v g).map f₀) :=
    fun v => FramedDeformation.DerivationExistenceScaling.isContinuousLift_map₃ (hloc.1 v) f₀
  obtain ⟨f, -, hu⟩ := hloc.2 _ _ hs
  have e0 := hu f₀ (fun v g _ => rfl)
  have e1 := hu f₁ (fun v g hg => by
    ext i j
    show FramedDeformation.DerivationExistenceScaling.dualNumberAlgHom y d hd (ρ v g i j) = FramedDeformation.DerivationExistenceScaling.dualNumberAlgHom y 0 h0 (ρ v g i j)
    rw [FramedDeformation.DerivationExistenceScaling.dualNumberAlgHom_apply, FramedDeformation.DerivationExistenceScaling.dualNumberAlgHom_apply, hdk _ (hk v g hg i j), LinearMap.zero_apply])
  have := congrArg (fun φ => φ x) (e1.trans e0.symm)
  exact hdx (FramedDeformation.DerivationExistenceScaling.eq_of_dmap_eq fd y d 0 hd h0 x this)

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace OfFamA

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem prime_pow_ne_zero_integers (k : ℕ) : ((l : OE E) ^ k) ≠ 0 := by
  apply pow_ne_zero
  intro h
  have h2 : ((l : OE E) : Ql l) = 0 := by rw [h]; rfl
  have h3 : ((l : OE E) : Ql l) = (l : Ql l) := by norm_cast
  rw [h3] at h2
  exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast h2)

theorem lift_poly (p : Polynomial (Ql l)) (hp : ∀ k, p.coeff k ∈ OE E) :
    ∃ q : Polynomial (OE E), q.map (OE E).subtype = p := by
  have : p ∈ Polynomial.lifts (OE E).subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k; exact ⟨⟨_, hp k⟩, rfl⟩
  exact (Polynomial.mem_lifts p).mp this

section gen
variable {R : Type} [CommRing R] {m : ℕ}

theorem hom_gen (P Q X Y : Matrix (Fin m) (Fin m) R) (z c a : R) (hQP : Q * P = z • 1)
    (hc : c * z = a) :
    (1 + c • (P * X * Q)) * (1 + c • (P * Y * Q)) = 1 + c • (P * (X + Y + a • (X * Y)) * Q) := by
  have h1 : (c • (P * X * Q)) * (c • (P * Y * Q)) = c • (P * (a • (X * Y)) * Q) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have : P * X * Q * (P * Y * Q) = z • (P * (X * Y) * Q) := by
      calc P * X * Q * (P * Y * Q) = P * X * (Q * P) * Y * Q := by simp only [Matrix.mul_assoc]
        _ = z • (P * (X * Y) * Q) := by
          rw [hQP]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [this, smul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← hc, mul_assoc]
  rw [add_mul, mul_add, mul_add, h1]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, smul_add]
  abel

theorem conj_gen (P Q X : Matrix (Fin m) (Fin m) R) (z c a : R) (hQP : Q * P = z • 1)
    (hc : c * z = a) : (1 + c • (P * X * Q)) * P = P * (1 + a • X) := by
  have : c • (P * X * Q) * P = a • (P * X) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, hQP, Matrix.mul_smul, Matrix.mul_one, smul_smul, hc]
  rw [add_mul, this, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]

theorem ent_mul {I : Ideal R} (P M Q : Matrix (Fin m) (Fin m) R) (hM : ∀ i j, M i j ∈ I) :
    ∀ i j, (P * M * Q) i j ∈ I := by
  intro i j
  simp only [Matrix.mul_apply]
  exact I.sum_mem fun x _ => I.mul_mem_right _ (I.sum_mem fun y _ => I.mul_mem_left _ (hM y x))

end gen

end OfFamA
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace OfFamB
open OfFamA

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def quo (N : ℕ) (M : Matrix (Fin m) (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (OE E) :=
  Matrix.of fun i j => if h : ∃ c, c * (l : OE E) ^ N = (M - 1) i j then Classical.choose h else 0

theorem quo_spec (N : ℕ) (M : Matrix (Fin m) (Fin m) (OE E))
    (hM : ∀ i j, (M - 1) i j ∈ Ideal.span {(l : OE E) ^ N}) :
    M = 1 + ((l : OE E) ^ N) • quo N M := by
  refine Matrix.ext fun i j => ?_
  have h : ∃ c, c * (l : OE E) ^ N = (M - 1) i j := Ideal.mem_span_singleton'.mp (hM i j)
  have := Classical.choose_spec h
  simp only [quo, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, dif_pos h, smul_eq_mul]
  rw [mul_comm, this, Matrix.sub_apply]; ring

theorem smul_cancel (N : ℕ) (X Y : Matrix (Fin m) (Fin m) (OE E))
    (h : ((l : OE E) ^ N) • X = ((l : OE E) ^ N) • Y) : X = Y := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (prime_pow_ne_zero_integers N) this

theorem quo_one (N : ℕ) : quo N (1 : Matrix (Fin m) (Fin m) (OE E)) = 0 := by
  apply smul_cancel N
  have := quo_spec N (1 : Matrix (Fin m) (Fin m) (OE E)) (fun i j => by simp)
  rw [smul_zero]
  have h2 := congrArg (fun M => M - 1) this
  simp only [sub_self, add_sub_cancel_left] at h2
  exact h2.symm

theorem quo_mul (N : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin m) (OE E))
    (h₁ : ∀ i j, (M₁ - 1) i j ∈ Ideal.span {(l : OE E) ^ N})
    (h₂ : ∀ i j, (M₂ - 1) i j ∈ Ideal.span {(l : OE E) ^ N})
    (h₃ : ∀ i j, (M₁ * M₂ - 1) i j ∈ Ideal.span {(l : OE E) ^ N}) :
    quo N (M₁ * M₂) = quo N M₁ + quo N M₂ + ((l : OE E) ^ N) • (quo N M₁ * quo N M₂) := by
  apply smul_cancel N
  have e₁ := quo_spec N M₁ h₁
  have e₂ := quo_spec N M₂ h₂
  have e₃ := quo_spec N (M₁ * M₂) h₃
  rw [← add_right_inj (1 : Matrix (Fin m) (Fin m) (OE E)), ← e₃]
  conv_lhs => rw [e₁, e₂]
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul]
  abel

theorem quo_dvd (N k : ℕ) (M : Matrix (Fin m) (Fin m) (OE E)) (n : ℕ) (hN : N = n + (N - n))
    (hM : ∀ i j, (M - 1) i j ∈ Ideal.span {(l : OE E) ^ N})
    (hk : ∀ i j, (M - 1) i j ∈ Ideal.span {(l : OE E) ^ (k + (N - n))}) :
    ∀ i j, quo N M i j ∈ Ideal.span {(l : OE E) ^ (k - n)} := by
  intro i j
  rcases le_or_gt k n with hkn | hkn
  · rw [Nat.sub_eq_zero_of_le hkn, pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hk i j)
  have e := quo_spec N M hM
  have h2 : (M - 1) i j = (l : OE E) ^ N * quo N M i j := by
    conv_lhs => rw [e]
    simp
  rw [h2] at hy
  apply Ideal.mem_span_singleton'.mpr
  refine ⟨y, mul_left_cancel₀ (prime_pow_ne_zero_integers N) ?_⟩
  rw [← hy]
  have : k + (N - n) = N + (k - n) := by omega
  rw [this, pow_add]; ring

theorem point_eval2_eq_eval_map (A : CompleteNoetherianLocalAlgebra E) (t : A.R) (b : OPt A) (q : Polynomial (OE E)) :
    (((b (Polynomial.eval₂ (algebraMap (OE E) A.R) t q) : OE E)) : Ql l) =
      (q.map (OE E).subtype).eval ((b t : OE E) : Ql l) := by
  have : (OE E).subtype.comp ((b : A.R →+* OE E).comp
      (Polynomial.eval₂RingHom (algebraMap (OE E) A.R) t)) =
      (Polynomial.evalRingHom ((b t : OE E) : Ql l)).comp (Polynomial.mapRingHom (OE E).subtype) := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp
  exact RingHom.congr_fun this q

end OfFamB
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace OfFamC
open OfFamA OfFamB

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem map_smul_alg {R : Type} [CommRing R] [Algebra (OE E) R] (a : OE E)
    (M : Matrix (Fin m) (Fin m) (OE E)) :
    (algebraMap (OE E) R).mapMatrix (a • M) = algebraMap (OE E) R a • (algebraMap (OE E) R).mapMatrix M := by
  refine Matrix.ext fun i j => ?_; simp

theorem lift_mat (u : Matrix (Fin m) (Fin m) (Polynomial (Ql l)))
    (hu : ∀ i j k, (u i j).coeff k ∈ OE E) :
    ∃ U : Matrix (Fin m) (Fin m) (Polynomial (OE E)), (Polynomial.mapRingHom (OE E).subtype).mapMatrix U = u := by
  choose U hU using fun i j => lift_poly (u i j) (hu i j)
  exact ⟨Matrix.of U, Matrix.ext fun i j => hU i j⟩

theorem map_inj : Function.Injective
    ((Polynomial.mapRingHom (OE E).subtype).mapMatrix : Matrix (Fin m) (Fin m) (Polynomial (OE E)) → _) := by
  intro X Y h
  refine Matrix.ext fun i j => ?_
  exact Polynomial.map_injective _ Subtype.val_injective (congrFun (congrFun h i) j)

theorem fam_holds : OfSt.Fam := by
  intro l _ m E A t H ρ n e u w d ht hH h1 hρ huw hd hUW hWU hd0
  obtain ⟨U, hU⟩ := lift_mat (E := E) u (fun i j k => (huw i j k).1)
  obtain ⟨W, hW⟩ := lift_mat (E := E) w (fun i j k => (huw i j k).2)
  obtain ⟨D, hD⟩ := lift_poly (E := E) d hd
  have hWUO : W * U = (Polynomial.C ((l : OE E) ^ (2 * e)) * D) • (1 : Matrix (Fin m) (Fin m) _) := by
    apply map_inj
    rw [map_mul, hU, hW, hWU]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j <;> simp [hij, ← hD]
  set ψ := Polynomial.eval₂RingHom (algebraMap (OE E) A.R) t with hψ
  set P := ψ.mapMatrix U with hP
  set Q := ψ.mapMatrix W with hQ
  set δ := ψ D with hδd
  have hQP : Q * P = (algebraMap (OE E) A.R ((l : OE E) ^ (2 * e)) * δ) • (1 : Matrix (Fin m) (Fin m) A.R) := by
    rw [hP, hQ, ← map_mul, hWUO]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j <;> simp [hij, hψ, hδd]
  have hD0 : D.coeff 0 = 1 := by
    apply Subtype.val_injective
    have := hd0
    rw [← hD, Polynomial.eval_map, Polynomial.eval₂_at_zero] at this
    simpa using this
  have hm : δ - 1 ∈ maximalIdeal A.R := by
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := D)
    have h2 := congrArg ψ hq
    rw [hD0, map_sub, map_mul, map_one, map_one, ← hδd] at h2
    rw [h2]
    exact Ideal.mul_mem_right _ _ (by simpa [hψ] using ht)
  have hδ : IsUnit δ := by
    by_contra hn
    have h3 : δ ∈ maximalIdeal A.R := hn
    have h4 : (1 : A.R) ∈ maximalIdeal A.R := by simpa using Ideal.sub_mem _ h3 hm
    exact (IsLocalRing.maximalIdeal.isMaximal A.R).ne_top ((Ideal.eq_top_iff_one _).mpr h4)
  obtain ⟨c, hc0⟩ : ∃ c : A.R, c = algebraMap (OE E) A.R ((l : OE E) ^ n) * ↑hδ.unit⁻¹ := ⟨_, rfl⟩
  have hc : c * (algebraMap (OE E) A.R ((l : OE E) ^ (2 * e)) * δ) =
      algebraMap (OE E) A.R ((l : OE E) ^ (n + 2 * e)) := by
    have h5 : (↑hδ.unit⁻¹ : A.R) * δ = 1 := hδ.val_inv_mul
    rw [pow_add, map_mul, hc0]
    calc _ = algebraMap (OE E) A.R ((l : OE E) ^ n) * algebraMap (OE E) A.R ((l : OE E) ^ (2 * e)) *
          ((↑hδ.unit⁻¹ : A.R) * δ) := by ring
      _ = _ := by rw [h5, mul_one]
  refine ⟨fun g => 1 + c • (P * (algebraMap (OE E) A.R).mapMatrix (quo (n + 2 * e) (ρ g)) * Q), ?_, ?_, ?_, ?_⟩
  · intro g hg h hh
    simp only
    rw [hH g hg h hh, quo_mul _ _ _ (hρ g hg) (hρ h hh) (by rw [← hH g hg h hh]; exact hρ _ (H.mul_mem hg hh)),
      hom_gen P Q _ _ _ c _ hQP hc, map_add, map_add, map_smul_alg, map_mul]
  · simp [h1, quo_one]
  · intro g hg k hk i j
    have hq := quo_dvd (n + 2 * e) k (ρ g) n (by omega) (hρ g hg)
      (by rw [show k + (n + 2 * e - n) = k + 2 * e by omega]; exact hk)
    have hx : (P * (algebraMap (OE E) A.R).mapMatrix (quo (n + 2 * e) (ρ g)) * Q) i j ∈
        Ideal.span {algebraMap (OE E) A.R ((l : OE E) ^ (k - n))} := by
      refine ent_mul _ _ _ (fun x y => ?_) i j
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (hq x y)
      exact Ideal.mem_span_singleton'.mpr ⟨algebraMap (OE E) A.R z, by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← map_mul, hz]⟩
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hx
    rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, ← hz]
    apply Ideal.mem_span_singleton.mpr
    have e1 : c * (z * algebraMap (OE E) A.R ((l : OE E) ^ (k - n))) =
        ((l : A.R) ^ n * (l : A.R) ^ (k - n)) * ((↑hδ.unit⁻¹ : A.R) * z) := by
      rw [hc0]; simp only [map_pow, map_natCast]; ring
    rw [e1, ← pow_add]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  · intro b g hg
    have hconj : (1 + c • (P * (algebraMap (OE E) A.R).mapMatrix (quo (n + 2 * e) (ρ g)) * Q)) * P =
        P * (algebraMap (OE E) A.R).mapMatrix (ρ g) := by
      rw [conj_gen P Q _ _ c _ hQP hc]
      conv_rhs => rw [quo_spec _ (ρ g) (hρ g hg)]
      rw [map_add, map_one, map_smul_alg]
    set β : A.R →+* Ql l := (OE E).subtype.comp (b : A.R →+* OE E) with hβ
    have hPb : β.mapMatrix P = u.map (Polynomial.eval ((b t : OE E) : Ql l)) := by
      rw [← hU]; refine Matrix.ext fun i j => ?_
      simpa [hP, hβ, hψ] using point_eval2_eq_eval_map A t b (U i j)
    have hR : β.mapMatrix ((algebraMap (OE E) A.R).mapMatrix (ρ g)) = (ρ g).map ((↑) : OE E → Ql l) := by
      refine Matrix.ext fun i j => ?_; simp [hβ]
    have h6 := congrArg β.mapMatrix hconj
    rw [map_mul, map_mul, hPb, hR] at h6
    rw [← h6]
    rfl

end OfFamC
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace OfFamD
open OfFamA OfFamB

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem norm_span (j : ℕ) (x : OE E) (h : ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ j) :
    x ∈ Ideal.span {(l : OE E) ^ j} := by
  have hl : (l : Ql l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hlj : ((l : Ql l) ^ j) ≠ 0 := pow_ne_zero _ hl
  have hE : (x : Ql l) / (l : Ql l) ^ j ∈ E :=
    div_mem (LocalLiftingRing.mem_coefficientRing_iff.1 x.2).1 (pow_mem (by simpa using natCast_mem E l) _)
  have hn : ‖(x : Ql l) / (l : Ql l) ^ j‖ ≤ 1 := by
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ h (by positivity)
  refine Ideal.mem_span_singleton'.mpr ⟨⟨_, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE, hn⟩⟩, ?_⟩
  apply Subtype.val_injective
  simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
  field_simp

section gen
variable {R : Type} [CommRing R]

theorem diag_mul (A B C D : Matrix (Fin m) (Fin m) R) :
    Matrix.fromBlocks A 0 0 B * Matrix.fromBlocks C 0 0 D = Matrix.fromBlocks (A * C) 0 0 (B * D) := by
  simp [Matrix.fromBlocks_multiply]

theorem blockDiagonal_mul_splitSymmetricForm_mul_transpose (A B : Matrix (Fin m) (Fin m) R) :
    Matrix.fromBlocks A 0 0 B * SplitSymmetricForm m R * (Matrix.fromBlocks A 0 0 B)ᵀ =
      Matrix.fromBlocks 0 (A * Bᵀ) (B * Aᵀ) 0 := by
  simp [SplitSymmetricForm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose]

theorem smul_splitSymmetricForm (a : R) : a • SplitSymmetricForm m R = Matrix.fromBlocks 0 (a • 1) (a • 1) 0 := by
  simp [SplitSymmetricForm, Matrix.fromBlocks_smul]

theorem diag_sub (I : Ideal R) (A B : Matrix (Fin m) (Fin m) R) (hA : ∀ i j, (A - 1) i j ∈ I)
    (hB : ∀ i j, (B - 1) i j ∈ I) : ∀ s t, (Matrix.fromBlocks A 0 0 B - 1) s t ∈ I := by
  rintro (i | i) (j | j)
  · simpa [Matrix.one_apply] using hA i j
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · simpa [Matrix.one_apply] using hB i j

theorem ent_sub_mul (I : Ideal R) (X Y : Matrix (Fin m) (Fin m) R) (hX : ∀ i j, (X - 1) i j ∈ I)
    (hY : ∀ i j, (Y - 1) i j ∈ I) : ∀ i j, (X * Y - 1) i j ∈ I := by
  have e : X * Y - 1 = (X - 1) * Y + (Y - 1) := by noncomm_ring
  intro i j
  rw [e, Matrix.add_apply, Matrix.mul_apply]
  exact I.add_mem (I.sum_mem fun x _ => I.mul_mem_right _ (hX i x)) (hY i j)

theorem ent_transpose (I : Ideal R) (X : Matrix (Fin m) (Fin m) R) (hX : ∀ i j, (X - 1) i j ∈ I) :
    ∀ i j, (Xᵀ - 1) i j ∈ I := by
  intro i j
  have := hX j i
  simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply] at this ⊢
  by_cases h : i = j
  · subst h; simpa using this
  · simpa [h, Ne.symm h] using this

theorem ent_smul (I : Ideal R) (a : R) (X : Matrix (Fin m) (Fin m) R) (ha : a - 1 ∈ I)
    (hX : ∀ i j, (X - 1) i j ∈ I) : ∀ i j, (a • X - 1) i j ∈ I := by
  intro i j
  have e : (a • X - 1) i j = a * (X - 1) i j + (a - 1) * (1 : Matrix (Fin m) (Fin m) R) i j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact I.add_mem (I.mul_mem_left _ (hX i j)) (I.mul_mem_right _ ha)

end gen

end OfFamD
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace OfFamE
open OfFamA OfFamB OfFamD

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem l_mem (A : CompleteNoetherianLocalAlgebra E) : (l : A.R) ∈ maximalIdeal A.R := by
  have := A.lam (l : OE E) (by simpa using (LocalLiftingRing.norm_l (l := l)))
  simpa using this

theorem span_le_pow (A : CompleteNoetherianLocalAlgebra E) (K : ℕ) : Ideal.span {(l : A.R) ^ K} ≤ maximalIdeal A.R ^ K :=
  (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow (l_mem A) K)

theorem span_mono {R : Type} [CommRing R] (x : R) {a b : ℕ} (h : b ≤ a) :
    Ideal.span {x ^ a} ≤ Ideal.span {x ^ b} :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h)

theorem blocks_of (pol : Prop) (L' : Fld) (H : Subgroup G) (a' : G → OE E) (r' : G → BlockMatrix₃ m (OE E))
    (hHL : H ≤ Gal L') (hG : IsBlockInducedHom pol L' H a' r') :
    ∀ g ∈ H, r' g = Matrix.fromBlocks (r' g).toBlocks₁₁ 0 0 (r' g).toBlocks₂₂ := by
  intro g hg
  obtain ⟨h12, h21⟩ := hG.ev g hg (hHL hg)
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (r' g), h12, h21]

theorem assemble (pol : Prop) (L' : Fld) (A : CompleteNoetherianLocalAlgebra E) (H : Subgroup G) (a' : G → OE E)
    (r' : G → BlockMatrix₃ m (OE E)) (c e : ℕ) (t : A.R) (X₁ X₂ : Ql l → Matrix (Fin m) (Fin m) (Ql l))
    (hHL : H ≤ Gal L') (hG : IsBlockInducedHom pol L' H a' r')
    (hcont : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ∀ i j,
      ‖((r' g - 1) i j : Ql l)‖ ≤ ε)
    (hr : ∀ g ∈ H, ∀ i j, (r' g - 1) i j ∈ Ideal.span {(l : OE E) ^ (c + 1 + 2 * e)})
    (s₁ s₂ : G → Matrix (Fin m) (Fin m) A.R) (h₁ : IsHom H s₁) (h₁' : s₁ 1 = 1)
    (h₂ : IsHom H s₂) (h₂' : s₂ 1 = 1)
    (hmod : ∀ k : ℕ, ∀ g ∈ H, (∀ i j, (r' g - 1) i j ∈ Ideal.span {(l : OE E) ^ (k + 2 * e)}) →
      (∀ i j, (r' g⁻¹ - 1) i j ∈ Ideal.span {(l : OE E) ^ (k + 2 * e)}) →
      (∀ i j, (s₁ g - 1) i j ∈ Ideal.span {(l : A.R) ^ k}) ∧ ∀ i j, (s₂ g - 1) i j ∈ Ideal.span {(l : A.R) ^ k})
    (horth : pol → ∀ g ∈ H, s₁ g * (s₂ g)ᵀ = algebraMap (OE E) A.R (a' g) • 1)
    (hp₁ : ∀ b : OPt A, ∀ g ∈ H, ((s₁ g).map b).map ((↑) : OE E → Ql l) * X₁ (b t : Ql l) =
      X₁ (b t : Ql l) * ((r' g).toBlocks₁₁).map ((↑) : OE E → Ql l))
    (hp₂ : ∀ b : OPt A, ∀ g ∈ H, ((s₂ g).map b).map ((↑) : OE E → Ql l) * X₂ (b t : Ql l) =
      X₂ (b t : Ql l) * ((r' g).toBlocks₂₂).map ((↑) : OE E → Ql l)) :
    ∃ σ : G → BlockMatrix₃ m A.R, IsContinuousLift pol L' a' r' H A σ ∧ OneMod H (Ideal.span {(l : A.R) ^ c}) σ ∧
      ∀ b : OPt A, ∀ g ∈ H, ((σ g).map b).map ((↑) : OE E → Ql l) *
        Matrix.fromBlocks (X₁ (b t : Ql l)) 0 0 (X₂ (b t : Ql l)) =
        Matrix.fromBlocks (X₁ (b t : Ql l)) 0 0 (X₂ (b t : Ql l)) * (r' g).map ((↑) : OE E → Ql l) := by
  have hev := blocks_of pol L' H a' r' hHL hG
  have hmn : ∀ k, k ≤ c + 1 → ∀ g ∈ H,
      (∀ i j, (s₁ g - 1) i j ∈ Ideal.span {(l : A.R) ^ k}) ∧ ∀ i j, (s₂ g - 1) i j ∈ Ideal.span {(l : A.R) ^ k} :=
    fun k hk g hg => hmod k g hg (fun i j => span_mono _ (by omega) (hr g hg i j))
      (fun i j => span_mono _ (by omega) (hr g⁻¹ (H.inv_mem hg) i j))
  refine ⟨fun g => Matrix.fromBlocks (s₁ g) 0 0 (s₂ g), ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro g hg h hh
    simp only
    rw [diag_mul, h₁ g hg h hh, h₂ g hg h hh]
  · simp [h₁', h₂', Matrix.fromBlocks_one]
  · intro g _ _; exact ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _, Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩
  · intro g hg hn; exact absurd (hHL hg) hn
  · intro hp g hg
    have h3 := horth hp g hg
    have h4 : s₂ g * (s₁ g)ᵀ = algebraMap (OE E) A.R (a' g) • 1 := by
      have := congrArg Matrix.transpose h3
      simpa [Matrix.transpose_mul] using this
    rw [blockDiagonal_mul_splitSymmetricForm_mul_transpose, smul_splitSymmetricForm, h3, h4]
  · intro K
    have hl : (0 : ℝ) < ‖(l : Ql l)‖ ^ (K + 2 * e) :=
      pow_pos (norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)) _
    obtain ⟨N, hN, hNg⟩ := hcont _ hl
    refine ⟨N, hN, fun g hg hgN => ?_⟩
    have hm := hmod K g hg (fun i j => norm_span _ _ (hNg g hg hgN i j))
      (fun i j => norm_span _ _ (hNg g⁻¹ (H.inv_mem hg) ((Gal N).inv_mem hgN) i j))
    exact fun s u => span_le_pow A K (diag_sub _ _ _ hm.1 hm.2 s u)
  · intro g hg s u
    have h5 := diag_sub _ _ _ (hmn 1 (by omega) g hg).1 (hmn 1 (by omega) g hg).2 s u
    have h6 : (r' g - 1) s u ∈ Ideal.span {(l : OE E) ^ 1} := span_mono _ (by omega) (hr g hg s u)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h6
    have e1 : Matrix.fromBlocks (s₁ g) 0 0 (s₂ g) s u - algebraMap (OE E) A.R (r' g s u) =
        (Matrix.fromBlocks (s₁ g) 0 0 (s₂ g) - 1) s u - algebraMap (OE E) A.R z * (l : A.R) := by
      have e2 : r' g s u = (r' g - 1) s u + (1 : BlockMatrix₃ m (OE E)) s u := by simp
      rw [e2, ← hz, map_add, map_mul, pow_one, map_natCast, Matrix.sub_apply]
      have e3 : algebraMap (OE E) A.R ((1 : BlockMatrix₃ m (OE E)) s u) = (1 : BlockMatrix₃ m A.R) s u := by
        rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [e3]; ring
    rw [e1]
    refine Ideal.sub_mem _ ?_ (Ideal.mul_mem_left _ _ (l_mem A))
    have h7 : Ideal.span {(l : A.R) ^ 1} ≤ maximalIdeal A.R := by simpa using span_le_pow A 1
    exact h7 h5
  · intro g hg s u
    exact diag_sub _ _ _ (hmn c (by omega) g hg).1 (hmn c (by omega) g hg).2 s u
  · intro b g hg
    rw [hev g hg]
    simp only [Matrix.fromBlocks_map, Matrix.map_zero, map_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hp₁ hp₂ ⊢
    rw [hp₁ b g hg, hp₂ b g hg]
    simp

end OfFamE
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace OfFamF
open OfFamA OfFamB OfFamD

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem mul_transpose_eq_of_intertwining {K : Type} [Field K] (W U B₁ R₁ B₂ R₂ : Matrix (Fin m) (Fin m) K) (κ a : K) (hκ : κ ≠ 0)
    (hWU : W * U = κ • 1) (hUW : U * W = κ • 1) (h₁ : B₁ * U = U * R₁) (hB₂ : B₂ = a • B₁ᵀ)
    (hR₂ : R₂ = a • R₁ᵀ) : B₂ * Wᵀ = Wᵀ * R₂ := by
  have h2 : W * B₁ = R₁ * W := by
    apply smul_right_injective _ hκ
    simp only
    calc κ • (W * B₁) = W * B₁ * (U * W) := by rw [hUW, Matrix.mul_smul, Matrix.mul_one]
      _ = W * (B₁ * U) * W := by simp only [Matrix.mul_assoc]
      _ = (W * U) * R₁ * W := by rw [h₁]; simp only [Matrix.mul_assoc]
      _ = κ • (R₁ * W) := by rw [hWU, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [hB₂, hR₂, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.transpose_mul, h2, Matrix.transpose_mul]

theorem eval_id (y : Ql l) (u w : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) (d : Polynomial (Ql l)) (e : ℕ)
    (h : u * w = (Polynomial.C ((l : Ql l) ^ (2 * e)) * d) • (1 : Matrix (Fin m) (Fin m) (Polynomial (Ql l)))) :
    u.map (Polynomial.eval y) * w.map (Polynomial.eval y) =
      ((l : Ql l) ^ (2 * e) * d.eval y) • (1 : Matrix (Fin m) (Fin m) (Ql l)) := by
  have := congrArg (Polynomial.evalRingHom y).mapMatrix h
  rw [map_mul] at this
  refine (this.trans ?_)
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j <;> simp [hij]

theorem eval_ne_zero_of_mem_maximalIdeal (A : CompleteNoetherianLocalAlgebra E) (t : A.R) (ht : t ∈ maximalIdeal A.R) (d : Polynomial (Ql l))
    (hd : ∀ k, d.coeff k ∈ OE E) (hd0 : d.eval 0 = 1) (b : OPt A) : d.eval ((b t : OE E) : Ql l) ≠ 0 := by
  obtain ⟨D, hD⟩ := lift_poly (E := E) d hd
  have hD0 : D.coeff 0 = 1 := by
    apply Subtype.val_injective
    have := hd0
    rw [← hD, Polynomial.eval_map, Polynomial.eval₂_at_zero] at this
    simpa using this
  set ψ := Polynomial.eval₂RingHom (algebraMap (OE E) A.R) t with hψ
  have hm : ψ D - 1 ∈ maximalIdeal A.R := by
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := D)
    have h2 := congrArg ψ hq
    rw [hD0, map_sub, map_mul, map_one, map_one] at h2
    rw [h2]
    exact Ideal.mul_mem_right _ _ (by simpa [hψ] using ht)
  have hδ : IsUnit (ψ D) := by
    by_contra hn
    have h3 : ψ D ∈ maximalIdeal A.R := hn
    have h4 : (1 : A.R) ∈ maximalIdeal A.R := by simpa using Ideal.sub_mem _ h3 hm
    exact (IsLocalRing.maximalIdeal.isMaximal A.R).ne_top ((Ideal.eq_top_iff_one _).mpr h4)
  have h5 : b (ψ D) ≠ 0 := (hδ.map b).ne_zero
  have h6 := point_eval2_eq_eval_map A t b D
  rw [hD] at h6
  rw [← h6]
  intro h7
  exact h5 (by exact_mod_cast h7)

end OfFamF
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace OfFamG
open OfFamA OfFamB OfFamD OfFamE

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {pol : Prop} {L' : Fld} {H : Subgroup G}
  {a' : G → OE E} {r' : G → BlockMatrix₃ m (OE E)}

theorem hom₁ (hHL : H ≤ Gal L') (hG : IsBlockInducedHom pol L' H a' r') : IsHom H (fun g => (r' g).toBlocks₁₁) := by
  have hev := blocks_of pol L' H a' r' hHL hG
  intro g hg h hh
  show (r' (g * h)).toBlocks₁₁ = (r' g).toBlocks₁₁ * (r' h).toBlocks₁₁
  rw [hG.hom g hg h hh]
  conv_lhs => rw [hev g hg, hev h hh]
  rw [diag_mul, Matrix.toBlocks_fromBlocks₁₁]

theorem hom₂ (hHL : H ≤ Gal L') (hG : IsBlockInducedHom pol L' H a' r') : IsHom H (fun g => (r' g).toBlocks₂₂) := by
  have hev := blocks_of pol L' H a' r' hHL hG
  intro g hg h hh
  show (r' (g * h)).toBlocks₂₂ = (r' g).toBlocks₂₂ * (r' h).toBlocks₂₂
  rw [hG.hom g hg h hh]
  conv_lhs => rw [hev g hg, hev h hh]
  rw [diag_mul, Matrix.toBlocks_fromBlocks₂₂]

theorem one₁ (hG : IsBlockInducedHom pol L' H a' r') : (r' 1).toBlocks₁₁ = 1 := by
  rw [hG.one, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁]

theorem one₂ (hG : IsBlockInducedHom pol L' H a' r') : (r' 1).toBlocks₂₂ = 1 := by
  rw [hG.one, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₂]

theorem ent₁ {I : Ideal (OE E)} (M : BlockMatrix₃ m (OE E)) (h : ∀ s t, (M - 1) s t ∈ I) :
    ∀ i j, (M.toBlocks₁₁ - 1) i j ∈ I := by
  intro i j; simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using h (Sum.inl i) (Sum.inl j)

theorem ent₂ {I : Ideal (OE E)} (M : BlockMatrix₃ m (OE E)) (h : ∀ s t, (M - 1) s t ∈ I) :
    ∀ i j, (M.toBlocks₂₂ - 1) i j ∈ I := by
  intro i j; simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using h (Sum.inr i) (Sum.inr j)

theorem hA (hHL : H ≤ Gal L') (hG : IsBlockInducedHom pol L' H a' r') (hp : pol) :
    ∀ g ∈ H, a' g • (1 : Matrix (Fin m) (Fin m) (OE E)) = (r' g).toBlocks₁₁ * ((r' g).toBlocks₂₂)ᵀ := by
  intro g hg
  have h1 := hG.orth hp g hg
  rw [blocks_of pol L' H a' r' hHL hG g hg, blockDiagonal_mul_splitSymmetricForm_mul_transpose, smul_splitSymmetricForm] at h1
  have h2 := congrArg Matrix.toBlocks₁₂ h1
  rw [Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₁₂] at h2
  exact h2.symm

theorem a_mul (hHL : H ≤ Gal L') (hG : IsBlockInducedHom pol L' H a' r') (hp : pol) (g : G) (hg : g ∈ H) (h : G)
    (hh : h ∈ H) (i : Fin m) : a' (g * h) = a' g * a' h := by
  have e2 : (r' (g * h)).toBlocks₁₁ * ((r' (g * h)).toBlocks₂₂)ᵀ =
      (a' h * a' g) • (1 : Matrix (Fin m) (Fin m) (OE E)) := by
    have m1 : (r' (g * h)).toBlocks₁₁ = (r' g).toBlocks₁₁ * (r' h).toBlocks₁₁ := hom₁ hHL hG g hg h hh
    have m2 : (r' (g * h)).toBlocks₂₂ = (r' g).toBlocks₂₂ * (r' h).toBlocks₂₂ := hom₂ hHL hG g hg h hh
    rw [m1, m2, Matrix.transpose_mul]
    calc _ = (r' g).toBlocks₁₁ * ((r' h).toBlocks₁₁ * ((r' h).toBlocks₂₂)ᵀ) * ((r' g).toBlocks₂₂)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← hA hHL hG hp h hh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
            ← hA hHL hG hp g hg, smul_smul]
  have e3 := congrFun (congrFun ((hA hHL hG hp _ (H.mul_mem hg hh)).trans e2) i) i
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e3
  rw [e3, mul_comm]

theorem a_one (hG : IsBlockInducedHom pol L' H a' r') (hHL : H ≤ Gal L') (hp : pol) (i : Fin m) : a' 1 = 1 := by
  have e := congrFun (congrFun (hA hHL hG hp 1 H.one_mem) i) i
  rw [one₁ hG, one₂ hG, Matrix.transpose_one, Matrix.mul_one] at e
  simpa using e

theorem a_mod (hHL : H ≤ Gal L') (hG : IsBlockInducedHom pol L' H a' r') (hp : pol) (g : G) (hg : g ∈ H) (N : ℕ)
    (h : ∀ s t, (r' g - 1) s t ∈ Ideal.span {(l : OE E) ^ N}) (i : Fin m) :
    a' g - 1 ∈ Ideal.span {(l : OE E) ^ N} := by
  have h1 := ent_sub_mul _ _ _ (ent₁ _ h) (ent_transpose _ _ (ent₂ _ h)) i i
  rw [← hA hHL hG hp g hg] at h1
  simpa using h1

theorem toBlocks22_eq_smul_transpose_inv (hHL : H ≤ Gal L') (hG : IsBlockInducedHom pol L' H a' r') (hp : pol) (g : G) (hg : g ∈ H) :
    (r' g).toBlocks₂₂ = a' g • ((r' g⁻¹).toBlocks₁₁)ᵀ := by
  have hi : (r' g⁻¹).toBlocks₁₁ * (r' g).toBlocks₁₁ = 1 := by
    have m1 : (r' (g⁻¹ * g)).toBlocks₁₁ = (r' g⁻¹).toBlocks₁₁ * (r' g).toBlocks₁₁ :=
      hom₁ hHL hG g⁻¹ (H.inv_mem hg) g hg
    rw [← m1, inv_mul_cancel, one₁ hG]
  have e : ((r' g).toBlocks₂₂)ᵀ = a' g • (r' g⁻¹).toBlocks₁₁ := by
    calc _ = (r' g⁻¹).toBlocks₁₁ * (r' g).toBlocks₁₁ * ((r' g).toBlocks₂₂)ᵀ := by rw [hi, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, ← hA hHL hG hp g hg, Matrix.mul_smul, Matrix.mul_one]
  have := congrArg Matrix.transpose e
  simpa using this

end OfFamG
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace OfFamH
open OfFamA OfFamB OfFamD OfFamE OfFamF OfFamG

theorem blk_holds : OfSt.Blk := by
  intro l _ m pol L' E A t H a' r' c e u w d ht hHL hG hcont hr hB
  obtain ⟨B1, B2, B3, B4, B5⟩ := hB true (Or.inr rfl)
  obtain ⟨s₁, hs₁, hs₁', hs₁m, hs₁p⟩ := OfFamC.fam_holds l m E A t H (fun g => (r' g).toBlocks₁₁) (c + 1) e
    (u true) (w true) (d true) ht (hom₁ hHL hG) (one₁ hG) (fun g hg => ent₁ _ (hr g hg)) B1 B2 B3 B4 B5
  have hm₁ : ∀ k, ∀ g ∈ H, (∀ s t, (r' g - 1) s t ∈ Ideal.span {(l : OE E) ^ (k + 2 * e)}) →
      ∀ i j, (s₁ g - 1) i j ∈ Ideal.span {(l : A.R) ^ k} :=
    fun k g hg h => hs₁m g hg k (ent₁ _ h)
  by_cases hp : pol
  · have hom : IsHom H (fun g => algebraMap (OE E) A.R (a' g) • (s₁ g⁻¹)ᵀ) := by
      intro g hg h hh
      refine Matrix.ext fun i j => ?_
      have hs : s₁ (g * h)⁻¹ = s₁ h⁻¹ * s₁ g⁻¹ := by
        rw [mul_inv_rev]; exact hs₁ _ (H.inv_mem hh) _ (H.inv_mem hg)
      simp only
      rw [hs, a_mul hHL hG hp g hg h hh i, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, map_mul]
    have one : (fun g => algebraMap (OE E) A.R (a' g) • (s₁ g⁻¹)ᵀ) 1 = 1 := by
      refine Matrix.ext fun i j => ?_
      simp only
      rw [a_one hG hHL hp i, inv_one, hs₁', Matrix.transpose_one, map_one, one_smul]
    have hmod : ∀ k : ℕ, ∀ g ∈ H, (∀ i j, (r' g - 1) i j ∈ Ideal.span {(l : OE E) ^ (k + 2 * e)}) →
        (∀ i j, (r' g⁻¹ - 1) i j ∈ Ideal.span {(l : OE E) ^ (k + 2 * e)}) →
        (∀ i j, (s₁ g - 1) i j ∈ Ideal.span {(l : A.R) ^ k}) ∧
          ∀ i j, ((fun g => algebraMap (OE E) A.R (a' g) • (s₁ g⁻¹)ᵀ) g - 1) i j ∈
            Ideal.span {(l : A.R) ^ k} := by
      intro k g hg hg1 hg2
      refine ⟨hm₁ k g hg hg1, fun i j => ?_⟩
      have hsi := hm₁ k g⁻¹ (H.inv_mem hg) hg2
      have ha := a_mod hHL hG hp g hg k (fun s t => span_mono _ (by omega) (hg1 s t)) i
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp ha
      have haA : algebraMap (OE E) A.R (a' g) - 1 ∈ Ideal.span {(l : A.R) ^ k} :=
        Ideal.mem_span_singleton'.mpr ⟨algebraMap (OE E) A.R z, by
          rw [← map_natCast (algebraMap (OE E) A.R), ← map_pow, ← map_mul, hz, map_sub, map_one]⟩
      exact ent_smul _ _ _ haA (ent_transpose _ _ hsi) i j
    have orth : pol → ∀ g ∈ H, s₁ g * ((fun g => algebraMap (OE E) A.R (a' g) • (s₁ g⁻¹)ᵀ) g)ᵀ =
        algebraMap (OE E) A.R (a' g) • 1 := by
      intro _ g hg
      simp only
      rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mul_smul,
        ← hs₁ g hg g⁻¹ (H.inv_mem hg), mul_inv_cancel, hs₁']
    have pt : ∀ b : OPt A, ∀ g ∈ H,
        (((fun g => algebraMap (OE E) A.R (a' g) • (s₁ g⁻¹)ᵀ) g).map b).map ((↑) : OE E → Ql l) *
          ((w true).map (Polynomial.eval ((b t : OE E) : Ql l)))ᵀ =
        ((w true).map (Polynomial.eval ((b t : OE E) : Ql l)))ᵀ * ((r' g).toBlocks₂₂).map ((↑) : OE E → Ql l) := by
      intro b g hg
      have hl : ((l : Ql l)) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
      apply mul_transpose_eq_of_intertwining (U := (u true).map (Polynomial.eval ((b t : OE E) : Ql l)))
        (B₁ := ((s₁ g⁻¹).map b).map ((↑) : OE E → Ql l))
        (R₁ := ((r' g⁻¹).toBlocks₁₁).map ((↑) : OE E → Ql l))
        (κ := (l : Ql l) ^ (2 * e) * (d true).eval ((b t : OE E) : Ql l)) (a := ((a' g : OE E) : Ql l))
      · exact mul_ne_zero (pow_ne_zero _ hl) (eval_ne_zero_of_mem_maximalIdeal A t ht (d true) B2 B5 b)
      · exact eval_id _ (w true) (u true) (d true) e B4
      · exact eval_id _ (u true) (w true) (d true) e B3
      · exact hs₁p b g⁻¹ (H.inv_mem hg)
      · refine Matrix.ext fun i j => ?_; simp
      · rw [toBlocks22_eq_smul_transpose_inv hHL hG hp g hg]; refine Matrix.ext fun i j => ?_; simp
    obtain ⟨σ, h1, h2, h3⟩ := assemble pol L' A H a' r' c e t (fun y => (u true).map (Polynomial.eval y))
      (fun y => ((w true).map (Polynomial.eval y))ᵀ) hHL hG hcont hr s₁ _ hs₁ hs₁' hom one hmod orth hs₁p pt
    refine ⟨σ, h1, h2, fun b g hg => ?_⟩
    simp only [OfSt.qm, if_pos hp]
    exact h3 b g hg
  · obtain ⟨C1, C2, C3, C4, C5⟩ := hB false (Or.inl hp)
    obtain ⟨s₂, hs₂, hs₂', hs₂m, hs₂p⟩ := OfFamC.fam_holds l m E A t H (fun g => (r' g).toBlocks₂₂) (c + 1) e
      (u false) (w false) (d false) ht (hom₂ hHL hG) (one₂ hG) (fun g hg => ent₂ _ (hr g hg)) C1 C2 C3 C4 C5
    obtain ⟨σ, h1, h2, h3⟩ := assemble pol L' A H a' r' c e t (fun y => (u true).map (Polynomial.eval y))
      (fun y => (u false).map (Polynomial.eval y)) hHL hG hcont hr s₁ s₂ hs₁ hs₁' hs₂ hs₂'
      (fun k g hg h1 _ => ⟨hm₁ k g hg h1, hs₂m g hg k (ent₂ _ h1)⟩) (fun h => absurd h hp) hs₁p hs₂p
    refine ⟨σ, h1, h2, fun b g hg => ?_⟩
    simp only [OfSt.qm, if_neg hp]
    exact h3 b g hg

end OfFamH
end FramedDeformation
end
end
section

namespace FramedDeformation
namespace OfSt

theorem fam_holds : OfSt.Fam := OfFamC.fam_holds

theorem blk_holds : OfSt.Blk := OfFamH.blk_holds

end OfSt
end FramedDeformation

end
