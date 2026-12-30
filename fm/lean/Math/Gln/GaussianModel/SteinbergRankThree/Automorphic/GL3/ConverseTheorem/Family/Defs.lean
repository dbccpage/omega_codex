import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.Adeles
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Defs

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField IsDedekindDomain MeasureTheory
export AutomorphicGLn.Converse (Poly)

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

def IsInt (x : Adele k) : Prop := ∀ v, Valued.v (x.2 v) ≤ 1

def IsMul (q : ℕ) (x : Adele k) : Prop := ∀ v, Valued.v (x.2 v) ≤ Valued.v ((q : Adele k).2 v)

instance instMeasurableSpaceFiniteAdeleRingRingOfIntegers : MeasurableSpace (FiniteAdeleRing (𝓞 k) k) := borel _
instance instBorelSpaceFiniteAdeleRingRingOfIntegers : BorelSpace (FiniteAdeleRing (𝓞 k) k) := ⟨rfl⟩
instance : BorelSpace (G k n) := ⟨rfl⟩

instance instMeasureSpaceFiniteAdeleRingRingOfIntegers : MeasureSpace (FiniteAdeleRing (𝓞 k) k) :=
  ⟨Classical.epsilon fun μ => μ.IsAddHaarMeasure ∧ μ {x | ∀ v, Valued.v (x v) ≤ 1} = 1⟩

structure IsChar (p₀ : ℕ) (ψ : AddChar (Adele k) Circle) : Prop where
  prime : p₀.Prime
  continuous : Continuous ψ
  global (x : k) : ψ (principal k x) = 1
  real : ∀ x ∈ realAdeles k, ψ x = 1
  infinite : ∃ c : ℝ, c ≠ 0 ∧ ∀ z : ℂ, ψ (z, 0) = Circle.exp (c * z.im)
  conductor (x : Adele k) : x.1 = 0 → (IsMul p₀ x ↔ ∀ y, IsInt y → ψ (x * y) = 1)

variable (k) in
def Splits (p : ℕ) : Prop := ∃ v : Place k, below v = p ∧ bar v ≠ v

variable (k) in
def realUnit (x : ℝ) (d : {d : ℚ // 0 < d}) : (Adele k)ˣ :=
  MulEquiv.prodUnits.symm (Units.mk0 (Real.exp x : ℂ) (by simp),
    Units.map (algebraMap k (FiniteAdeleRing (𝓞 k) k)) (Units.mk0 (d.1 : k) (by simpa using d.2.ne')))

def infPart : G k n →* GL (Fin n) ℂ := Matrix.GeneralLinearGroup.map (RingHom.fst _ _)

private theorem unipotent_iff {g : G k n} : g ∈ unipotent k n ↔ g.1.BlockTriangular id ∧ ∀ i, g i i = 1 := by
  refine ⟨fun h => ⟨fun i j l => ?_, fun i => by simpa using h i i le_rfl⟩, fun h i j l => ?_⟩
  · simpa [Matrix.one_apply_ne (ne_of_gt l : i ≠ j)] using h i j l.le
  · rcases l.eq_or_lt with rfl | l
    · simpa using h.2 j
    · simpa [Matrix.one_apply_ne l.ne'] using h.1 l

private theorem triangular_mul {a b : Matrix (Fin n) (Fin n) (Adele k)} (ha : a.BlockTriangular id)
    (hb : b.BlockTriangular id) (i) : (a * b) i i = a i i * b i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun j _ h => ?_) (by simp)
  rcases h.lt_or_gt with h | h
  · rw [ha h, zero_mul]
  · rw [hb h, mul_zero]

private theorem valued_mul_le {a b : Matrix (Fin n) (Fin n) (Adele k)} {v : Place k} {c}
    (ha : ∀ i j, Divides v 0 (a i j)) (hb : ∀ i j, Valued.v ((b i j).2 v) ≤ c) (i j) : Valued.v (((a * b) i j).2 v) ≤ c := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x : Adele k => Valued.v (x.2 v) ≤ c) (fun x y hx hy => Valued.v.map_add_le hx hy) ?_
    fun l _ => ?_
  · exact (map_zero Valued.v).trans_le (by simp)
  · exact (map_mul Valued.v ((a i l).2 v) ((b l j).2 v)).trans_le
      ((mul_le_mul' (ha i l) (hb l j)).trans_eq (by simp))

private theorem order_one (v : Place k) : HasOrder (1 : G k n) v 0 := by
  have h0 : (0 : FiniteAdeleRing (𝓞 k) k) v = 0 := rfl
  have h1 : (1 : FiniteAdeleRing (𝓞 k) k) v = 1 := rfl
  exact ⟨fun i j => by by_cases h : i = j <;> simp [Divides, h, h0, h1], by simp [h1]⟩

private theorem valued_det_mul (a b : G k n) (v : Place k) :
    Valued.v ((a * b).1.det.2 v) = Valued.v (a.1.det.2 v) * Valued.v (b.1.det.2 v) := by
  rw [Units.val_mul, Matrix.det_mul]
  exact map_mul Valued.v (a.1.det.2 v) (b.1.det.2 v)

private theorem order_mul {a b : G k n} {v : Place k} (ha : HasOrder a v 0) (hb : HasOrder b v 0) : HasOrder (a * b) v 0 :=
  ⟨valued_mul_le ha.1 hb.1, by rw [valued_det_mul, ha.2, hb.2]; simp⟩

private theorem order_inv {a : G k n} {v : Place k} (ha : HasOrder a v 0) : HasOrder a⁻¹ v 0 := by
  have hd : Valued.v (a⁻¹.1.det.2 v) = 1 := by
    have := valued_det_mul a a⁻¹ v
    rw [mul_inv_cancel, (order_one v).2, ha.2] at this
    simpa using this.symm
  let O : Subring (Adele k) := (Valued.v (R := v.adicCompletion k)).integer.comap
    { toFun x := x.2 v, map_one' := rfl, map_mul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl }
  have mem (x) : x ∈ O ↔ Divides v 0 x := by simp [Divides]; rfl
  let b : Matrix (Fin n) (Fin n) O := .of fun i j => ⟨a i j, (mem _).2 (ha.1 i j)⟩
  have e : a⁻¹.1 = a⁻¹.1.det • O.subtype.mapMatrix b.adjugate := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [RingHom.map_adjugate, show O.subtype.mapMatrix b = a.1 from rfl, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, one_smul]
  refine ⟨fun i j => (mem _).1 ?_, hd.trans (by simp)⟩
  rw [e]
  exact O.mul_mem hd.le (b.adjugate i j).2

section
variable (k n)

def Uni : Subgroup (G k n) where
  carrier := unipotent k n
  one_mem' _ _ _ := rfl
  mul_mem' {a b} ha hb := by
    rw [unipotent_iff] at *
    exact ⟨ha.1.mul hb.1, fun i => by rw [Units.val_mul, triangular_mul ha.1 hb.1, ha.2, hb.2, one_mul]⟩
  inv_mem' {a} ha := by
    obtain ⟨h, d⟩ := unipotent_iff.1 ha
    have := a.invertible
    have h' : a⁻¹.1.BlockTriangular id := by
      rw [Matrix.coe_units_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular h
    refine unipotent_iff.2 ⟨h', fun i => ?_⟩
    have := triangular_mul h h' i
    rwa [Units.mul_inv, d, one_mul, Matrix.one_apply_eq, eq_comm] at this

def MirabolicSubgroup₄ : Subgroup (G k n) where
  carrier := {g | ∀ i j : Fin n, i.1 + 1 = n → g i j = (1 : G k n) i j}
  one_mem' _ _ _ := rfl
  mul_mem' {a b} ha hb i j h := by
    rw [← hb i j h]
    simp [Matrix.mul_apply, ha i _ h, Matrix.one_apply]
  inv_mem' {a} ha i j h := by
    rw [← mul_inv_cancel a, Units.val_mul, Matrix.mul_apply]
    simp [ha i _ h, Matrix.one_apply]

def Kmax : Subgroup (G k n) where
  carrier := {g | (infPart g).1 ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ ∀ v, HasOrder g v 0}
  one_mem' := ⟨by simp, order_one⟩
  mul_mem' ha hb := ⟨by rw [map_mul]; exact mul_mem ha.1 hb.1, fun v => order_mul (ha.2 v) (hb.2 v)⟩
  inv_mem' {a} ha := ⟨by rw [map_inv, Units.inv_eq_of_mul_eq_one_right ha.1.2]; exact Unitary.star_mem ha.1,
    fun v => order_inv (ha.2 v)⟩

def PrincipalCongruenceAdelic (q : ℕ) : Subgroup (G k n) where
  carrier := {g | infPart g = 1 ∧ (∀ v, HasOrder g v 0) ∧ ∀ i j, IsMul q ((g.1 - 1) i j)}
  one_mem' := ⟨map_one _, order_one, fun i j v => by
    rw [Units.val_one, sub_self]
    exact (map_zero Valued.v).trans_le (by simp)⟩
  mul_mem' {a b} ha hb := ⟨by rw [map_mul, ha.1, hb.1, one_mul], fun v => order_mul (ha.2.1 v) (hb.2.1 v), fun i j v => by
    rw [show (a * b).1 - 1 = a.1 * (b.1 - 1) + (a.1 - 1) by rw [Units.val_mul]; noncomm_ring]
    exact Valued.v.map_add_le (valued_mul_le (ha.2.1 v).1 (hb.2.2 · · v) i j) (ha.2.2 i j v)⟩
  inv_mem' {a} ha := ⟨by rw [map_inv, ha.1, inv_one], fun v => order_inv (ha.2.1 v), fun i j v => by
    rw [show a⁻¹.1 - 1 = -(a⁻¹.1 * (a.1 - 1)) by rw [mul_sub, Units.inv_mul, mul_one, neg_sub]]
    exact (Valued.v.map_neg _).trans_le (valued_mul_le (order_inv (ha.2.1 v)).1 (ha.2.2 · · v) i j)⟩

end

def torus : (Fin n → (Adele k)ˣ) →* G k n :=
  (Units.map (Matrix.diagonalRingHom (Fin n) (Adele k)).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

def split (e : r + s = n) : Fin r ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr e)

def block (e : r + s = n) (h : G k r) (x : Matrix (Fin s) (Fin r) (Adele k)) (g : G k s) : G k n :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.reindex (split e) (split e) (Matrix.fromBlocks h.1 0 x g.1)) (by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
    exact (Matrix.isUnits_det_units h).mul (Matrix.isUnits_det_units g))

def shear (e : r + (m + 1) = n) (y : Fin m → Fin r → Adele k) : G k n := block e 1 (.of (Fin.snoc y 0)) 1

def frame (e : r + (m + 1) = n) (h : G k r) (z : Fin r → Adele k) (g : G k (m + 1)) : G k n :=
  block e h (.of (Fin.snoc 0 z)) g

def IsWhittaker (ψ : AddChar (Adele k) Circle) (F : G k n → ℂ) : Prop :=
  ∀ u ∈ Uni k n, ∀ g, F (u * g) = generic ψ u * F g

def CompactMod (H : Subgroup (G k n)) (F : G k n → ℂ) : Prop := ∃ C, IsCompact C ∧ ∀ g, F g ≠ 0 → ∃ u ∈ H, u * g ∈ C

variable (k n) in
def supp (y : ℝ) : Set (G k n) := {g | ∃ u ∈ Uni k n, ∃ t, ∃ κ ∈ Kmax k n, g = u * torus t * κ ∧
  (∀ i, IsInt (t i).1 ∧ ‖(t i).1.1‖ ∈ Set.Icc 1 2) ∧ Real.exp (-y) ≤ ∏ i, ‖(t i).1.2‖}

def Tame (d : ℕ) (A : ℝ) (F : G k n → ℂ) : Prop := ∀ L ∈ words n d, ∀ g, ‖derivs L F g‖ ≤ A

structure IsTest (p₀ : ℕ) (ψ : AddChar (Adele k) Circle) (y : ℝ) (F : G k n → ℂ) : Prop where
  whittaker : IsWhittaker ψ F
  smooth : IsSmooth F
  level : Fixed (PrincipalCongruenceAdelic k n (p₀ ^ 2)) F
  real : Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) F
  support : Function.support F ⊆ supp k n y

abbrev Cosets (H : Subgroup (G k n)) := Quotient (QuotientGroup.rightRel ((Uni k n).subgroupOf (global k n ⊓ H)))

def orbitSum {E : Type} [AddCommMonoid E] [TopologicalSpace E] (H : Subgroup (G k n)) (F : G k n → E) (g : G k n) : E :=
  ∑' c : Cosets H, F (c.out.1 * g)

def poincare (F : G k n → ℂ) (g : G k n) : ℂ := ∫ x : ℝ, orbitSum ⊤ F (torus (fun _ => realUnit k x 1) * g)

def IsRealMod (q : ℕ) (g : G k n) : Prop := ∀ i j : Fin n, i.1 + 1 = n → ∃ x ∈ realAdeles k, ∀ v : Place k,
  below v ∣ q → Valued.v ((g i j - x).2 v) ≤ Valued.v ((q : Adele k).2 v)

def cut (q : ℕ) (F : G k n → ℂ) : G k n → ℂ := {g | IsRealMod q g}.indicator F

def flickerIntegral₂ (F : G k n → ℂ) : ℂ := ∑' d : Fin n → {d : ℚ // 0 < d}, ∫ x : Fin n → ℝ,
  F (torus fun i => realUnit k (x i) (d i)) * (∏ i, (Real.exp (x i) / (d i).1) ^ (2 * i.1 + 1 - n : ℤ) : ℝ)

def sharp (e : r + (m + 1) = n) (F : G k n → ℂ) (g : G k n) : ℂ :=
  ∑' c : Cosets (⊤ : Subgroup (G k r)), ∫ y, F (block e c.out.1 0 1 * shear e y * g)

def reduced (e : r + (m + 1) = n) (F : G k n → ℂ) (z : Fin r → Adele k) (h : G k r) (g : G k (m + 1)) : ℂ :=
  sharp e F (frame e h z g) * (absDet g ^ (-(r / 2) : ℝ) : ℝ)

def heckeT (v : Place k) (j : ℕ) (F : G k n → ℂ) : G k n → ℂ :=
  (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)))⁻¹ • cosetSum v {a | a⁻¹ ∈ atPlaces n {some v} ∧ HasOrder a⁻¹ v j} F

def heckeX (v : Place k) (j : ℕ) (F : G k n → ℂ) : G k n → ℂ :=
  (j : ℂ) • heckeT v j F - ∑ i : Fin j, heckeX v i (heckeT v (j - i) F)
termination_by j

def act (B : Poly k) (F : G k n → ℂ) : G k n → ℂ :=
  ∑ a ∈ B.support, B.coeff a • a.toMultiset.toList.foldr (fun x => heckeX x.1 x.2) F

def mass (B : Poly k) : ℝ := ∑ a ∈ B.support, ‖B.coeff a‖

def HasDegreeLE (y : ℝ) (B : Poly k) : Prop := ∀ a ∈ B.support, monomialDegree a ≤ y

def bigQ (K N : ℕ) (D : ℝ) : ℝ := Real.exp (2 * K * D / N)

end AutomorphicGLn.Family
