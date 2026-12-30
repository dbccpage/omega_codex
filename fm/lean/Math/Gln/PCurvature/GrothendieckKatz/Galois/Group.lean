import Gln.PCurvature.GrothendieckKatz.Basic.Construction

noncomputable section

open Module
open scoped Matrix

namespace GrothendieckKatz

namespace GaloisGroup

open Construction

variable {L S T ι : Type} [Field L] [CommRing S] [CommRing T] [Algebra L S] {n : ℕ}

theorem act_one (c : Construction) : c.act (1 : GL (Fin n) S) = 1 := by
  induction c with
  | unit => ext; simp [act]
  | self => ext; simp [act, Matrix.one_apply]
  | dual c ih => rw [act, inv_one, ih, Matrix.transpose_one]
  | sum c c' ih ih' => rw [act, ih, ih', Matrix.fromBlocks_one]; congr!
  | tensor c c' ih ih' => rw [act, ih, ih', Matrix.one_kronecker_one]; congr!

theorem act_mul (c : Construction) (g h : GL (Fin n) S) : c.act (g * h) = c.act g * c.act h := by
  induction c generalizing g h with
  | unit => exact (Matrix.one_mul _).symm
  | self => rfl
  | dual c ih => rw [act, mul_inv_rev, ih]; exact Matrix.transpose_mul ..
  | sum c c' ih ih' =>
    refine .trans ?_
      (Matrix.fromBlocks_multiply (c.act g) 0 0 (c'.act g) (c.act h) 0 0 (c'.act h)).symm
    simp [act, ih, ih']
  | tensor c c' ih ih' => rw [act, ih, ih']; exact Matrix.mul_kronecker_mul ..

theorem act_map (c : Construction) (f : S →+* T) (g : GL (Fin n) S) :
    c.act (Matrix.GeneralLinearGroup.map f g) = (c.act g).map f := by
  induction c generalizing g with
  | unit => simp [act]
  | self => rfl
  | dual c ih => rw [act, ← map_inv, ih, act, Matrix.transpose_map]
  | sum c c' ih ih' => simp [act, ih, ih', Matrix.fromBlocks_map]
  | tensor c c' ih ih' => ext; simp [act, ih, ih']

def infinitesimal (ε : S) (hε : ε * ε = 0) (N : Matrix (Fin n) (Fin n) S) : GL (Fin n) S where
  val := 1 + ε • N
  inv := 1 + (-ε) • N
  val_inv := by simp [mul_add, add_mul, smul_smul, hε]
  inv_val := by simp [mul_add, add_mul, smul_smul, hε]

theorem act_infinitesimal (c : Construction) (ε : S) (hε : ε * ε = 0)
    (N : Matrix (Fin n) (Fin n) S) : c.act (infinitesimal ε hε N) = 1 + ε • c.lieAct N := by
  rw [← act_one c]
  induction c generalizing ε with
  | unit => simp [act, lieAct]
  | self => rfl
  | dual c ih =>
    have : (infinitesimal ε hε N)⁻¹ = infinitesimal (-ε) (by simpa using hε) N := Units.ext rfl
    simp [act, lieAct, this, ih]
  | sum c c' ih ih' => simp [act, lieAct, ih, ih', Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  | tensor c c' ih ih' =>
    rw [act, act, lieAct, ih, ih', act_one, act_one]
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination c.lieAct N i.1 j.1 * c'.lieAct N i.2 j.2 * hε

theorem comp_mulVec [Fintype ι] (f : S →+* T) (M : Matrix ι ι S) (v : ι → S) :
    f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) :=
  funext (f.map_mulVec M v)

theorem mem_of_mulVec_mem [Fintype ι] [DecidableEq ι] {M : Matrix ι ι S} (hM : IsUnit M.det)
    {U : Submodule S (ι → S)} (hU : ∀ x ∈ U, M *ᵥ x ∈ U) {y : ι → S} (hy : M *ᵥ y ∈ U) :
    y ∈ U := by
  have hpow (m : ℕ) : M ^ (m + 1) *ᵥ y ∈ U := by
    induction m with
    | zero => simpa using hy
    | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hU _ ih
  have h : Polynomial.aeval M M.charpoly *ᵥ y ∈ U := by simp [Matrix.aeval_self_charpoly]
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec, Finset.sum_range_succ'] at h
  simp only [Matrix.smul_mulVec, pow_zero, Matrix.one_mulVec] at h
  rw [Matrix.det_eq_sign_charpoly_coeff] at hM
  exact (U.smul_mem_iff_of_isUnit (isUnit_of_mul_isUnit_right hM)).1
    ((U.add_mem_iff_right (U.sum_mem fun m _ => U.smul_mem _ (hpow m))).1 h)

variable (S) in
def baseChange (W : Submodule L (ι → L)) : Submodule S (ι → S) :=
  Submodule.span S {algebraMap L S ∘ v | v ∈ W}

theorem comp_mem_baseChange {W : Submodule L (ι → L)} {w : ι → L} (hw : w ∈ W) :
    algebraMap L S ∘ w ∈ baseChange S W :=
  Submodule.subset_span ⟨w, hw, rfl⟩

section Projection

variable [Fintype ι] {W : Submodule L (ι → L)}

theorem mulVec_mem_baseChange {M : Matrix ι ι S}
    (hM : ∀ w ∈ W, M *ᵥ (algebraMap L S ∘ w) ∈ baseChange S W) :
    ∀ x ∈ baseChange S W, M *ᵥ x ∈ baseChange S W := by
  have : baseChange S W ≤ (baseChange S W).comap M.mulVecLin :=
    Submodule.span_le.2 (Set.forall_mem_image.2 hM)
  exact fun x hx => this hx

theorem exists_projection (W : Submodule L (ι → L)) :
    ∃ P : Matrix ι ι L, (∀ v, P *ᵥ v ∈ W) ∧ ∀ w ∈ W, P *ᵥ w = w := by
  classical
  obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  refine ⟨LinearMap.toMatrix' (W.subtype ∘ₗ π), ?_⟩
  simp only [LinearMap.toMatrix'_mulVec]
  exact ⟨fun v => (π v).2, fun w hw => congrArg Subtype.val (LinearMap.congr_fun hπ ⟨w, hw⟩)⟩

theorem mem_baseChange_iff {P : Matrix ι ι L} (hP : ∀ v, P *ᵥ v ∈ W) (hW : ∀ w ∈ W, P *ᵥ w = w)
    (x : ι → S) : x ∈ baseChange S W ↔ P.map (algebraMap L S) *ᵥ x = x := by
  classical
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · refine LinearMap.eqOn_span (f := (P.map (algebraMap L S)).mulVecLin) (g := .id) ?_ hx
    rintro _ ⟨w, hw, rfl⟩
    rw [Matrix.mulVecLin_apply, ← comp_mulVec, hW w hw, LinearMap.id_apply]
  · have h : x ∈ LinearMap.range (P.map (algebraMap L S)).mulVecLin := ⟨x, hx⟩
    rw [Matrix.range_mulVecLin] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨j, rfl⟩
    exact ⟨P.col j, by simpa using hP (Pi.single j 1), rfl⟩

theorem eps_smul_mem_baseChange_iff (v : ι → L) :
    (DualNumber.eps : DualNumber L) • (algebraMap L (DualNumber L) ∘ v) ∈
      baseChange (DualNumber L) W ↔ v ∈ W := by
  refine ⟨fun h => ?_, fun h => Submodule.smul_mem _ _ (comp_mem_baseChange h)⟩
  obtain ⟨P, hP, hW⟩ := exists_projection W
  rw [mem_baseChange_iff hP hW, Matrix.mulVec_smul, ← comp_mulVec] at h
  have hv : P *ᵥ v = v := funext fun i => by
    simpa [TrivSqZeroExt.algebraMap_eq_inl] using congrArg TrivSqZeroExt.snd (congrFun h i)
  exact hv ▸ hP v

end Projection

variable (L n) in
abbrev CoordinateRing : Type := Localization.Away (Matrix.mvPolynomialX (Fin n) (Fin n) L).det

variable (L n) in
def universal : GL (Fin n) (CoordinateRing L n) :=
  Matrix.GeneralLinearGroup.mk''
    ((algebraMap _ (CoordinateRing L n)).mapMatrix (Matrix.mvPolynomialX (Fin n) (Fin n) L))
    (by rw [← RingHom.map_det]; exact IsLocalization.Away.algebraMap_isUnit _)

theorem isUnit_aeval_det (g : GL (Fin n) S) :
    IsUnit (MvPolynomial.aeval (fun ij : Fin n × Fin n => g.val ij.1 ij.2)
      (Matrix.mvPolynomialX (Fin n) (Fin n) L).det) := by
  rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval]
  exact Matrix.isUnits_det_units g

variable (L) in
def evalAt (g : GL (Fin n) S) : CoordinateRing L n →+* S :=
  IsLocalization.Away.lift (Matrix.mvPolynomialX (Fin n) (Fin n) L).det
    (g := (MvPolynomial.aeval fun ij : Fin n × Fin n => g.val ij.1 ij.2).toRingHom)
    (isUnit_aeval_det g)

theorem evalAt_polynomial (g : GL (Fin n) S) (f : MvPolynomial (Fin n × Fin n) L) :
    evalAt L g (algebraMap _ _ f) = MvPolynomial.aeval (fun ij => g.val ij.1 ij.2) f :=
  IsLocalization.Away.lift_eq ..

theorem evalAt_comp_algebraMap (g : GL (Fin n) S) :
    evalAt L g ∘ algebraMap L (CoordinateRing L n) = algebraMap L S := by
  ext a
  rw [Function.comp_apply,
    IsScalarTower.algebraMap_apply L (MvPolynomial (Fin n × Fin n) L) (CoordinateRing L n),
    evalAt_polynomial, AlgHom.commutes]

theorem map_evalAt_universal (g : GL (Fin n) S) :
    Matrix.GeneralLinearGroup.map (evalAt L g) (universal L n) = g := by
  ext i j
  exact (evalAt_polynomial g (MvPolynomial.X (i, j))).trans (MvPolynomial.aeval_X _ _)

theorem exists_numerator (r : CoordinateRing L n) :
    ∃ f : MvPolynomial (Fin n × Fin n) L, ∀ (S : Type) [CommRing S] [Algebra L S]
      (g : GL (Fin n) S),
      MvPolynomial.aeval (fun ij => g.val ij.1 ij.2) f = 0 ↔ evalAt L g r = 0 := by
  obtain ⟨m, f, h⟩ := IsLocalization.Away.surj (Matrix.mvPolynomialX (Fin n) (Fin n) L).det r
  refine ⟨f, fun S _ _ g => ?_⟩
  rw [← evalAt_polynomial, ← h, map_mul, map_pow, evalAt_polynomial]
  exact ((isUnit_aeval_det g).pow m).mul_left_eq_zero

variable (S) in
def stabilizer (c : Construction) (W : Submodule L (c.Index n → L)) : Subgroup (GL (Fin n) S) where
  carrier := {g | ∀ w ∈ W, c.act g *ᵥ (algebraMap L S ∘ w) ∈ baseChange S W}
  one_mem' w hw := by
    rw [act_one, Matrix.one_mulVec]
    exact comp_mem_baseChange hw
  mul_mem' {g h} hg hh w hw := by
    rw [act_mul, ← Matrix.mulVec_mulVec]
    exact mulVec_mem_baseChange hg _ (hh w hw)
  inv_mem' {g} hg w hw := by
    have h : c.act g * c.act g⁻¹ = 1 := by rw [← act_mul, mul_inv_cancel, act_one]
    refine mem_of_mulVec_mem (Matrix.isUnit_det_of_right_inverse h) (mulVec_mem_baseChange hg) ?_
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
    exact comp_mem_baseChange hw

theorem exists_equations (c : Construction) (W : Submodule L (c.Index n → L)) (w : c.Index n → L) :
    ∃ f : c.Index n → MvPolynomial (Fin n × Fin n) L, ∀ (S : Type) [CommRing S] [Algebra L S]
      (g : GL (Fin n) S), c.act g *ᵥ (algebraMap L S ∘ w) ∈ baseChange S W ↔
        ∀ i, MvPolynomial.aeval (fun ij => g.val ij.1 ij.2) (f i) = 0 := by
  obtain ⟨P, hP, hW⟩ := exists_projection W
  let x := c.act (universal L n) *ᵥ (algebraMap L (CoordinateRing L n) ∘ w)
  choose f hf using fun i =>
    exists_numerator ((P.map (algebraMap L (CoordinateRing L n)) *ᵥ x) i - x i)
  refine ⟨f, fun S _ _ g => ?_⟩
  have hx : evalAt L g ∘ x = c.act g *ᵥ (algebraMap L S ∘ w) := by
    rw [comp_mulVec, ← act_map, map_evalAt_universal, ← Function.comp_assoc, evalAt_comp_algebraMap]
  rw [mem_baseChange_iff hP hW, ← hx, funext_iff]
  refine forall_congr' fun i => ?_
  rw [hf, map_sub, sub_eq_zero, RingHom.map_mulVec, Matrix.map_map, evalAt_comp_algebraMap,
    Function.comp_apply]

def tangentPoint (N : Matrix (Fin n) (Fin n) L) : GL (Fin n) (DualNumber L) :=
  infinitesimal DualNumber.eps DualNumber.eps_mul_eps (N.map (algebraMap L (DualNumber L)))

theorem mem_lieAlgebra_iff (G : AlgebraicGroup L n) (N : Matrix (Fin n) (Fin n) L) :
    N ∈ G.lieAlgebra ↔ tangentPoint N ∈ G.points (DualNumber L) := by
  have h : (tangentPoint N).val = 1 + N.map fun a => a • (DualNumber.eps : DualNumber L) :=
    congrArg (1 + ·) (Matrix.ext fun i j =>
      (mul_comm _ _).trans (Algebra.smul_def (N i j) (DualNumber.eps : DualNumber L)).symm)
  exact ⟨fun ⟨g, hg, hN⟩ => Units.ext (hN.trans h.symm) ▸ hg, fun hN => ⟨_, hN, h⟩⟩

theorem tangentPoint_mem_stabilizer_iff (c : Construction) (W : Submodule L (c.Index n → L))
    (N : Matrix (Fin n) (Fin n) L) :
    tangentPoint N ∈ stabilizer (DualNumber L) c W ↔ ∀ w ∈ W, c.lieAct N *ᵥ w ∈ W := by
  refine forall₂_congr fun w hw => ?_
  rw [tangentPoint, act_infinitesimal, lieAct_map, Matrix.add_mulVec, Matrix.one_mulVec,
    Submodule.add_mem_iff_right _ (comp_mem_baseChange hw), Matrix.smul_mulVec, ← comp_mulVec,
    eps_smul_mem_baseChange_iff]

theorem exists_stabilizer (𝓦 : ∀ c : Construction, Submodule L (c.Index n → L) → Prop) :
    ∃ G : AlgebraicGroup L n, ∀ (S : Type) [CommRing S] [Algebra L S] (g : GL (Fin n) S),
      g ∈ G.points S ↔ ∀ c W, 𝓦 c W → g ∈ stabilizer S c W := by
  choose f hf using exists_equations (L := L) (n := n)
  refine ⟨⟨fun S _ _ => ⨅ (c) (W) (_ : 𝓦 c W), stabilizer S c W,
    {q | ∃ c W, 𝓦 c W ∧ ∃ w ∈ W, ∃ i, f c W w i = q}, fun S _ _ g => ?_⟩,
    fun S _ _ g => by simp only [Subgroup.mem_iInf]⟩
  simp only [Subgroup.mem_iInf]
  refine ⟨?_, fun h c W hW w hw => (hf c W w S g).2 fun i => h _ ⟨c, W, hW, w, hw, i, rfl⟩⟩
  rintro h _ ⟨c, W, hW, w, hw, i, rfl⟩
  exact (hf c W w S g).1 (h c W hW w hw) i

end GaloisGroup

theorem Connection.exists_genericGaloisGroup {k L V : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module L V] {n : ℕ} (C : Connection k L V) (e : Basis (Fin n) L V) :
    ∃ G : AlgebraicGroup L n, C.IsGenericGaloisGroup e G ∧
      G.lieAlgebra = galoisLie (C.matrix e) := by
  obtain ⟨G, hG⟩ := GaloisGroup.exists_stabilizer (C.IsHorizontal e)
  refine ⟨G, hG, Set.ext fun N => ?_⟩
  rw [GaloisGroup.mem_lieAlgebra_iff, hG]
  exact forall₃_congr fun c W _ => GaloisGroup.tangentPoint_mem_stabilizer_iff c W N

end GrothendieckKatz
