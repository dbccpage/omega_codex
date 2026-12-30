import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Coordinates
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Cycle

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations Maass Filter Topology Finset 𝔸 Matrix NumberField
open Far hiding res

variable {n : ℕ} {p : Nat.Primes} {R : Type} [CommRing R] {S : Matrix (Fin n) (Fin n) ℤ}

variable (R) in
def inRing : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) R := (Int.castRingHom R).mapMatrix

@[simp] theorem over_apply (i j) : inRing R S i j = S i j := rfl
theorem map_over {R' : Type} [CommRing R'] (f : R →+* R') : f.mapMatrix (inRing R S) = inRing R' S := by ext; simp
theorem map_smul_over {R' : Type} [CommRing R'] (f : R →+* R') (x : R) : f.mapMatrix (x • inRing R S) = f x • inRing R' S := by ext; simp

def unip (z : S * S = 0) (x : R) : GL (Fin n) R :=
  ⟨1 + x • inRing R S, 1 + (-x) • inRing R S, by simp [mul_add, add_mul, ← map_mul, z], by simp [mul_add, add_mul, ← map_mul, z]⟩

def intGL : GL (Fin n) ℤ →* GL (Fin n) ℚ := GeneralLinearGroup.map (Int.castRingHom ℚ)

theorem coe_ratGL_intGL (γ : GL (Fin n) ℤ) : (ratGL (intGL γ)).1 = inRing 𝔸 γ.1 := map_over (algebraMap ℚ 𝔸)

theorem integral_intGL (γ : GL (Fin n) ℤ) : finiteGL (ratGL (intGL γ)) ∈ integralGL _ := ⟨GeneralLinearGroup.map (Int.castRingHom Zhat) γ,
  Units.ext (ext fun i j => (map_intCast ((RingHom.snd ℝ 𝔸f).comp (algebraMap ℚ 𝔸)) (γ.1 i j)).symm)⟩

theorem integral_unip (z : S * S = 0) : finiteGL (unip z (pole p).1) ∈ integralGL _ := ⟨unip z ⟨_, pole_mem (p := p)⟩, Units.ext <| by
  change Zhat.subtype.mapMatrix _ = (RingHom.snd ℝ 𝔸f).mapMatrix _
  simp only [unip, map_add, map_one, map_smul_over]; rfl⟩

theorem exists_shear (c : Crossing n p) (z : S * S = 0) (left : c.α ᵥ* S = 0) (ker : ∀ v, c.α ⬝ᵥ v = 0 → ∀ i, ((S *ᵥ v) i : ZMod p) = 0) :
    ∃ (c' : Crossing n p) (γ : GL (Fin n) ℤ), c'.h = c.h ∧ c'.α = c.α ∧ c'.π = c.π + S *ᵥ c.π ∧ c.α ᵥ* γ.1 = c.α ∧
      Agree p c'.g (c.g * unip z (pole p).1 * ratGL (intGL γ)) := by
  have d : c.α ⬝ᵥ S *ᵥ c.π = 0 := by rw [dotProduct_mulVec, left, zero_dotProduct]
  obtain ⟨E, hE⟩ : ∃ E, E = vecMulVec (S *ᵥ c.π) c.α := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix _ _ ℤ, (p : ℤ) • Y = E - S - (p : ℤ) • E := by
    choose Y e using fun j i => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (ker (c.α j • c.π - Pi.single j 1) (by rw [dotProduct_sub, dotProduct_smul, c.dot]; simp) i)
    refine ⟨.of (fun i j => Y j i) - E, ext fun i j => ?_⟩
    have := e j i
    rw [mulVec_sub, mulVec_smul, mulVec_single_one] at this
    simp only [Matrix.smul_apply, Matrix.sub_apply, of_apply, smul_eq_mul, mul_sub, ← this, hE, vecMulVec_apply]; simp [mul_comm]
  have p0 : (p : ℤ) ≠ 0 := mod_cast p.2.ne_zero
  have αY : c.α ᵥ* Y = 0 := (smul_eq_zero_iff_right p0).1 (by rw [← vecMul_smul, hY, vecMul_sub, vecMul_smul]; simp [vecMul_sub, left, hE, vecMul_vecMulVec, d])
  have SY : S * Y = 0 := (smul_eq_zero_iff_right p0).1 (by rw [← mul_smul_comm, hY, mul_sub, mul_smul_comm]; simp [mul_sub, z, hE, mul_vecMulVec])
  have YY : Y * Y = 0 := (smul_eq_zero_iff_right p0).1 (by rw [← smul_mul_assoc, hY, sub_mul, smul_mul_assoc]; simp [sub_mul, SY, hE, vecMulVec_mul, αY])
  refine ⟨c.shear d 1, unip YY 1, rfl, rfl, show c.π + _ • _ = _ by rw [ZMod.val_one, Nat.cast_one, one_smul], by simp [unip, vecMul_add, show inRing ℤ Y = Y from rfl, αY],
    Crossing.integral_g _, by rw [map_mul, map_mul]; exact mul_mem (mul_mem c.integral_g (integral_unip z)) (integral_intGL _), Units.ext ?_⟩
  have : (c.shear d 1).g.1 = c.g.1 * (1 + ((pole p).1 - 1) • inRing 𝔸 E) := ext_of_mulVec_single fun j => by
    have s : rat (Pi.single j 1) = (Pi.single j 1 : Fin n → 𝔸) := by funext i; by_cases e : i = j <;> simp [e]
    rw [← s, ← address_apply, c.address_shear, Crossing.row, address_apply, address_apply, ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, smul_comm,
      ← mulVec_smul, ← mulVec_smul, smul_mulVec, s, mulVec_single_one, ZMod.val_one]
    congr 3; funext i; generalize S *ᵥ c.π = e at hE; simp [hE, vecMulVec_apply, Algebra.smul_def, mul_comm]
  change (forget p).mapMatrix _ = (forget p).mapMatrix _
  simp only [Units.val_mul, this, coe_ratGL_intGL, unip, one_smul, show inRing ℤ Y = Y from rfl, map_mul, map_add, map_one, map_smul_over, map_over, map_sub, mul_assoc]
  have one : forget p (pole p) * (p : ℕ) = 1 := by
    rw [forget_pole, ← map_natCast ((forget p).comp (algebraMap ℚ 𝔸)), ← RingHom.comp_apply, ← map_mul, inv_mul_cancel₀ (mod_cast p0), map_one]
  suffices ∀ {R : Type} [CommRing R] (q : R), q * (p : ℕ) = 1 → 1 + (q - 1) • inRing R E = (1 + q • inRing R S) * (1 + inRing R Y) from congrArg _ (this _ one)
  intro R _ q one
  have := congrArg (q • inRing R ·) hY
  simp only [natCast_zsmul, map_sub, map_nsmul, ← Nat.cast_smul_eq_nsmul R, smul_sub, smul_smul, one, one_smul] at this
  rw [add_mul, one_mul, mul_add _ 1 (inRing _ Y), mul_one, smul_mul_assoc, ← map_mul, SY, map_zero, smul_zero, this, sub_smul, one_smul]
  abel

def re (A : GL (Fin n) ℚ) : GL (Fin n) 𝔸 := joinGL (GeneralLinearGroup.map (Rat.castHom ℝ) A) 1

theorem re_inv (A : GL (Fin n) ℚ) : re A⁻¹ = (re A)⁻¹ := rfl

theorem det_re {A : GL (Fin n) ℚ} (h : A.1.det = 1) : (re A).1.det = 1 :=
  Prod.ext (((RingHom.fst ℝ 𝔸f).map_det _).trans (((Rat.castHom ℝ).map_det A.1).symm.trans (by simp [h]))) (((RingHom.snd ℝ 𝔸f).map_det _).trans det_one)

theorem absDet_of_det {g : GL (Fin n) 𝔸} (h : g.1.det = 1) : absDet g = 1 := by
  rw [absDet, MonoidHom.comp_apply, show GeneralLinearGroup.det g = 1 from Units.ext h, map_one]

theorem exists_label_mem {β : Set (GL (Fin n) 𝔸)} (m : β ∈ 𝓝 1) : ∃ r > (0 : ℝ), ∃ N > 0, ∀ (p) {B D : GL (Fin n) ℚ} {G : GL (Fin n) ℤ} {Y Z S : Matrix (Fin n) (Fin n) ℤ} (z : S * S = 0),
    B.1.det = 1 → D.1.det = 1 → G.1.det = 1 → G.1 = 1 + (N : ℕ) • Y → S = N • Z →
    (∀ i j, |((B.1 * inRing ℚ G.1 * (1 - (p.1 : ℚ)⁻¹ • inRing ℚ S) * D.1 - 1 : Matrix _ _ ℚ) i j : ℝ)| ≤ r) →
    re B * ratGL (intGL G) * (unip z (pole p).1)⁻¹ * re D ∈ {g ∈ β | absDet g = 1} := by
  obtain ⟨r, r0, N, N0, h⟩ := exists_level m
  refine ⟨r, r0, N, N0, fun p B D G Y Z S z b d g hG hS near => ?_⟩
  have val : (re B * ratGL (intGL G) * (unip z (pole p).1)⁻¹ * re D).1 = (re B).1 * inRing 𝔸 G.1 * (1 + (-(pole p).1) • inRing 𝔸 S) * (re D).1 := by rw [← coe_ratGL_intGL]; rfl
  have det : (re B * ratGL (intGL G) * (unip z (pole p).1)⁻¹ * re D).1.det = 1 := by
    rw [val, det_mul, det_mul, det_mul, det_re b, det_re d, show (1 + (-(pole p).1) • inRing 𝔸 S).det = 1 from det_one_add_smul z _, inRing, ← RingHom.map_det, g]; simp
  have entry {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (A : Matrix _ _ R) (i j : Fin n) : f (A i j) = f.mapMatrix A i j := rfl
  refine ⟨h _ det fun i j => ⟨le_of_eq_of_le (congrArg abs ?_) (near i j), ?_⟩, absDet_of_det det⟩
  · refine (entry (.fst ℝ 𝔸f) (_ - 1) i j).trans (.trans ?_ (entry (Rat.castHom ℝ) (_ - 1) i j).symm)
    simp only [val, map_sub, map_mul, map_one, map_over, map_smul_over, neg_smul, ← sub_eq_add_neg]
    rw [show RingHom.fst ℝ 𝔸f (pole p) = Rat.castHom ℝ (p.1 : ℚ)⁻¹ by simp]; rfl
  refine Set.mem_of_eq_of_mem (entry (.snd ℝ 𝔸f) (_ - 1) i j) ?_
  have one (A : GL (Fin n) ℚ) : (RingHom.snd ℝ 𝔸f).mapMatrix (re A).1 = 1 := rfl
  let q : Zhat := -⟨_, pole_mem (p := p)⟩
  refine ⟨Zhat.subtype.mapMatrix (inRing _ Y + inRing _ G.1 * q • inRing _ Z) i j, Subtype.prop _, ?_⟩
  refine (Nat.cast_smul_eq_nsmul ..).trans (congrFun₂ (show N • Zhat.subtype.mapMatrix _ = _ from ?_) i j)
  simp only [val, map_sub, map_mul, map_add, map_one, map_over, map_smul_over, one, one_mul, mul_one]
  rw [show RingHom.snd ℝ 𝔸f (-(pole p).1) = Zhat.subtype q from rfl, hS, map_nsmul, smul_comm _ N, mul_add, mul_one, mul_smul_comm N, smul_add, add_sub_right_comm]
  simp [hG]

variable [HasField n]

theorem linear_of_commute {A : GL (Fin n) ℚ} (h : ∀ c, Commute A.1 (mult n c)) : A ∈ linearIn n ℚ := mem_linearIn.2 fun c => by
  rw [show multIn n ℚ c = mult n c by ext; simp [multIn]]; exact h c

theorem re_mem {A : GL (Fin n) ℚ} (h : ∀ c, Commute A.1 (mult n c)) : re A ∈ linearGL n :=
  joinGL_mem_linearGL.2 ⟨map_mem_linearIn _ (linear_of_commute h), one_mem _⟩

theorem unip_mem (z : S * S = 0) (h : ∀ c, Commute (inRing ℚ S) (mult n c)) (x : 𝔸) : unip z x ∈ linearGL n := mem_linearIn.2 fun c =>
  (Commute.one_left _).add_left (.smul_left (by convert (h c).map (algebraMap ℚ 𝔸).mapMatrix <;> ext : 1 <;> simp [multIn]) x)

structure Link (g h : GL (Fin n) 𝔸) (a b : Fin n → ZMod p) (label : GL (Fin n) 𝔸) (c : Crossing n p) : Prop where
  linear : label ∈ linearGL n
  det : absDet label = 1
  first : ∃ γ, Agree p c.g (label⁻¹ * g * ratGL (intGL γ)) ∧ ∃ u ≠ 0, ∀ v, a ⬝ᵥ ((γ.1 *ᵥ v) ·) = u * (c.α ⬝ᵥ v : ℤ)
  second : Agree p (twist n * c.h) h
  dir : (c.π · : _ → ZMod p) = b

end FormsAsCovers.Blur.Gauss
