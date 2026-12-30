import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Trace
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UltrametricPerturbation
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltAndAinf
section

open scoped Matrix
open Module.End

namespace SemistableCompatibility.GradedLefschetzSplitting
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] {n : ℕ}
variable {V : ℤ → Submodule K (Fin n → K)} {N : Matrix (Fin n) (Fin n) K}

structure GradedLefschetzData (V : ℤ → Submodule K (Fin n → K)) (N : Matrix (Fin n) (Fin n) K) : Prop where
  ind : iSupIndep V
  top : iSup V = ⊤
  sh : ∀ j, ∀ x ∈ V j, N *ᵥ x ∈ V (j - 2)
  lefschetzBijOn : ∀ k : ℕ, Set.BijOn (fun x => N ^ k *ᵥ x) (V k) (V (-k))

theorem bound (hV : iSupIndep V) : ∃ B : ℕ, ∀ j : ℤ, B < j.natAbs → V j = ⊥ := by
  classical
  let := hV.fintypeNeBotOfFiniteDimensional
  refine ⟨Finset.univ.sup (fun i : {i // V i ≠ ⊥} => i.1.natAbs), fun j hj => ?_⟩
  by_contra h
  exact absurd (Finset.le_sup (f := fun i : {i // V i ≠ ⊥} => i.1.natAbs) (Finset.mem_univ ⟨j, h⟩))
    (not_le.2 hj)

theorem pow_mulVec_mem_graded_sub (h : GradedLefschetzData V N) {j : ℤ} {x : Fin n → K} (hx : x ∈ V j) :
    ∀ s : ℕ, ∀ b : ℤ, b = j - 2 * s → N ^ s *ᵥ x ∈ V b := by
  intro s
  induction s with
  | zero => intro b hb; simp only [Nat.cast_zero, mul_zero, sub_zero] at hb; subst hb; simpa using hx
  | succ s ih =>
    intro b hb
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have := h.sh _ _ (ih (j - 2 * s) rfl)
    convert this using 2; rw [hb]; push_cast; ring

noncomputable def ext (h : GradedLefschetzData V N) {M : Type*} [AddCommGroup M] [Module K M] (f : ∀ j, V j →ₗ[K] M) :
    (Fin n → K) →ₗ[K] M :=
  DirectSum.toModule K ℤ M f ∘ₗ (LinearEquiv.ofBijective (DirectSum.coeLinearMap V)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.ind h.top)).symm.toLinearMap

theorem ext_apply (h : GradedLefschetzData V N) {M : Type*} [AddCommGroup M] [Module K M] (f : ∀ j, V j →ₗ[K] M)
    {j : ℤ} {x : Fin n → K} (hx : x ∈ V j) : ext h f x = f j ⟨x, hx⟩ := by
  have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap V)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.ind h.top)).symm x =
      DirectSum.lof K ℤ (fun i => V i) j ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    change x = DirectSum.coeLinearMap V (DirectSum.lof K ℤ (fun i => V i) j ⟨x, hx⟩)
    rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  simp only [ext, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, e, DirectSum.toModule_lof]

theorem ext_unique (h : GradedLefschetzData V N) {M : Type*} [AddCommGroup M] [Module K M] {f g : (Fin n → K) →ₗ[K] M}
    (hfg : ∀ j, ∀ x ∈ V j, f x = g x) : f = g := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ j, V j := by rw [h.top]; trivial
  refine Submodule.iSup_induction V (motive := fun x => f x = g x) hx (fun j x hx => hfg j x hx) (by simp) ?_
  intro x y hx hy; rw [map_add, map_add, hx, hy]

noncomputable def LefschetzIso (h : GradedLefschetzData V N) (k : ℕ) (a b : ℤ) (ha : a = k) (hb : b = -k) : V a ≃ₗ[K] V b :=
  LinearEquiv.ofBijective (((Matrix.toLin' (N ^ k)).domRestrict (V a)).codRestrict (V b)
    (fun x => by
      simp only [LinearMap.domRestrict_apply, Matrix.toLin'_apply]
      subst ha hb; exact (h.lefschetzBijOn k).mapsTo x.2))
    ⟨fun x y hxy => by
      have := congrArg Subtype.val hxy
      simp only [LinearMap.codRestrict_apply, LinearMap.domRestrict_apply, Matrix.toLin'_apply] at this
      subst ha hb; exact Subtype.ext ((h.lefschetzBijOn k).injOn x.2 y.2 this),
     fun y => by
      subst ha hb
      obtain ⟨x, hx, e⟩ := (h.lefschetzBijOn k).surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext (by change Matrix.toLin' (N ^ k) x = y.1; rw [Matrix.toLin'_apply]; exact e)⟩⟩

theorem pow_mulVec_lefschetzEquiv_symm (h : GradedLefschetzData V N) (k : ℕ) (a b : ℤ) (ha : a = k) (hb : b = -k) (y : V b) :
    N ^ k *ᵥ ((LefschetzIso h k a b ha hb).symm y).1 = y.1 := by
  have := congrArg Subtype.val ((LefschetzIso h k a b ha hb).apply_symm_apply y)
  change Matrix.toLin' (N ^ k) ((LefschetzIso h k a b ha hb).symm y).1 = y.1 at this
  rwa [Matrix.toLin'_apply] at this

theorem lefschetzEquiv_symm_mem (h : GradedLefschetzData V N) (k : ℕ) (a b : ℤ) (ha : a = k) (hb : b = -k) (y : V b) :
    ((LefschetzIso h k a b ha hb).symm y).1 ∈ V a := ((LefschetzIso h k a b ha hb).symm y).2

noncomputable def InverseLefschetzShift (h : GradedLefschetzData V N) (j : ℤ) : V j →ₗ[K] (Fin n → K) :=
  if hj : -1 ≤ j then
    (V (j + 2)).subtype ∘ₗ (LefschetzIso h (j + 2).toNat (j + 2) (-(j + 2)) (by omega) (by omega)).symm.toLinearMap ∘ₗ
      (((Matrix.toLin' (N ^ (j + 1).toNat)).domRestrict (V j)).codRestrict (V (-(j + 2)))
        (fun x => by
          simp only [LinearMap.domRestrict_apply, Matrix.toLin'_apply]
          exact pow_mulVec_mem_graded_sub h x.2 _ _ (by omega)))
  else
    Matrix.toLin' (N ^ (-j - 1).toNat) ∘ₗ (V (-j)).subtype ∘ₗ
      (LefschetzIso h (-j).toNat (-j) j (by omega) (by omega)).symm.toLinearMap

noncomputable def G (h : GradedLefschetzData V N) : (Fin n → K) →ₗ[K] (Fin n → K) := ext h (InverseLefschetzShift h)

theorem Gj_eq_of_neg_one_le (h : GradedLefschetzData V N) {j : ℤ} (hj : -1 ≤ j) (x : V j) :
    InverseLefschetzShift h j x = ((LefschetzIso h (j + 2).toNat (j + 2) (-(j + 2)) (by omega) (by omega)).symm
      ⟨N ^ (j + 1).toNat *ᵥ x.1, pow_mulVec_mem_graded_sub h x.2 _ _ (by omega)⟩).1 := by
  rw [InverseLefschetzShift, dif_pos hj]; rfl

theorem Gj_eq_of_not_neg_one_le (h : GradedLefschetzData V N) {j : ℤ} (hj : ¬ -1 ≤ j) (x : V j) :
    InverseLefschetzShift h j x = N ^ (-j - 1).toNat *ᵥ ((LefschetzIso h (-j).toNat (-j) j (by omega) (by omega)).symm x).1 := by
  rw [InverseLefschetzShift, dif_neg hj]; rfl

theorem G_pos (h : GradedLefschetzData V N) (a : ℕ) (ha : 1 ≤ a) {j : ℤ} (hja : j + 2 = a) {x : Fin n → K} (hx : x ∈ V j) :
    G h x ∈ V a ∧ N ^ a *ᵥ G h x = N ^ (a - 1) *ᵥ x := by
  rw [G, ext_apply h _ hx, Gj_eq_of_neg_one_le h (j := j) (by omega)]
  have p1 : j + 2 = (((j + 2).toNat : ℕ) : ℤ) := by omega
  have p2 : -(j + 2) = -(((j + 2).toNat : ℕ) : ℤ) := by omega
  have q : N ^ (j + 1).toNat *ᵥ x ∈ V (-(j + 2)) := pow_mulVec_mem_graded_sub h hx _ _ (by omega)
  have m := lefschetzEquiv_symm_mem h (j + 2).toNat (j + 2) (-(j + 2)) p1 p2 ⟨_, q⟩
  have s := pow_mulVec_lefschetzEquiv_symm h (j + 2).toNat (j + 2) (-(j + 2)) p1 p2 ⟨_, q⟩
  generalize ((LefschetzIso h (j + 2).toNat (j + 2) (-(j + 2)) p1 p2).symm ⟨_, q⟩).1 = z at m s ⊢
  rw [show (j + 2).toNat = a by omega] at s
  rw [show a - 1 = (j + 1).toNat by omega]
  rw [hja] at m
  exact ⟨m, s⟩

theorem G_neg (h : GradedLefschetzData V N) (b : ℕ) (hb : 2 ≤ b) {j : ℤ} (hjb : j = -b) {x : Fin n → K} (hx : x ∈ V j) :
    ∃ z ∈ V b, N ^ b *ᵥ z = x ∧ G h x = N ^ (b - 1) *ᵥ z := by
  rw [G, ext_apply h _ hx, Gj_eq_of_not_neg_one_le h (j := j) (by omega)]
  have p1 : -j = (((-j).toNat : ℕ) : ℤ) := by omega
  have p2 : j = -(((-j).toNat : ℕ) : ℤ) := by omega
  have m := lefschetzEquiv_symm_mem h (-j).toNat (-j) j p1 p2 ⟨x, hx⟩
  have s := pow_mulVec_lefschetzEquiv_symm h (-j).toNat (-j) j p1 p2 ⟨x, hx⟩
  generalize ((LefschetzIso h (-j).toNat (-j) j p1 p2).symm ⟨x, hx⟩).1 = z at m s ⊢
  rw [show (-j).toNat = b by omega] at s
  rw [show (-j - 1).toNat = b - 1 by omega]
  rw [show -j = (b : ℤ) by omega] at m
  exact ⟨z, m, s, rfl⟩

theorem G_mem (h : GradedLefschetzData V N) {j : ℤ} {x : Fin n → K} (hx : x ∈ V j) : G h x ∈ V (j + 2) := by
  by_cases hj : -1 ≤ j
  · have := (G_pos h (j + 2).toNat (by omega) (by omega) hx).1
    rwa [show (((j + 2).toNat : ℕ) : ℤ) = j + 2 by omega] at this
  · obtain ⟨z, hz, -, e⟩ := G_neg h (-j).toNat (by omega) (by omega) hx
    rw [e]; exact pow_mulVec_mem_graded_sub h hz _ _ (by omega)

theorem G_eq_pos (h : GradedLefschetzData V N) (a : ℕ) (ha : 1 ≤ a) {j : ℤ} (hja : j + 2 = a) {x y : Fin n → K} (hx : x ∈ V j)
    (hy : y ∈ V a) (e : N ^ a *ᵥ y = N ^ (a - 1) *ᵥ x) : G h x = y := by
  obtain ⟨h1, h2⟩ := G_pos h a ha hja hx
  exact (h.lefschetzBijOn a).injOn h1 hy (h2.trans e.symm)

theorem G_eq_neg (h : GradedLefschetzData V N) (b : ℕ) (hb : 2 ≤ b) {j : ℤ} (hjb : j = -b) {x z : Fin n → K} (hx : x ∈ V j)
    (hz : z ∈ V b) (e : N ^ b *ᵥ z = x) : G h x = N ^ (b - 1) *ᵥ z := by
  obtain ⟨z', hz', e', g⟩ := G_neg h b hb hjb hx
  rw [g, (h.lefschetzBijOn b).injOn hz' hz (e'.trans e.symm)]

theorem pow_mv (s t : ℕ) (x : Fin n → K) : N ^ s *ᵥ (N ^ t *ᵥ x) = N ^ (s + t) *ᵥ x := by
  rw [Matrix.mulVec_mulVec, pow_add]

theorem G_prim (h : GradedLefschetzData V N) (i : ℕ) {e : Fin n → K} (he : e ∈ V i) (h0 : N ^ (i + 1) *ᵥ e = 0) :
    G h e = 0 :=
  G_eq_pos h (i + 2) (by omega) (by push_cast; ring) he (Submodule.zero_mem _)
    (by rw [Matrix.mulVec_zero, show i + 2 - 1 = i + 1 by omega, h0])

theorem G_str (h : GradedLefschetzData V N) (i s : ℕ) (hs : s + 1 ≤ i) {e : Fin n → K} (he : e ∈ V i) :
    G h (N ^ (s + 1) *ᵥ e) = N ^ s *ᵥ e := by
  have hx : N ^ (s + 1) *ᵥ e ∈ V ((i : ℤ) - 2 * s - 2) := pow_mulVec_mem_graded_sub h he _ _ (by push_cast; ring)
  by_cases hj : (2 * s + 1 : ℤ) ≤ i
  · refine G_eq_pos h (i - 2 * s) (by omega) (by omega) hx (pow_mulVec_mem_graded_sub h he _ _ (by omega)) ?_
    rw [pow_mv, pow_mv]; congr 2; omega
  · rw [G_eq_neg h (2 * s + 2 - i) (by omega) (by omega) hx (z := N ^ (i - s - 1) *ᵥ e)
      (pow_mulVec_mem_graded_sub h he _ _ (by omega)) (by rw [pow_mv]; congr 2; omega), pow_mv]
    congr 2; omega

theorem split_pos (h : GradedLefschetzData V N) (i : ℕ) {x : Fin n → K} (hx : x ∈ V i) :
    N ^ (i + 1) *ᵥ (x - N *ᵥ G h x) = 0 := by
  have := (G_pos h (i + 2) (by omega) (by push_cast; ring) hx).2
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ, this, show i + 2 - 1 = i + 1 by omega, sub_self]

theorem split_neg (h : GradedLefschetzData V N) {j : ℤ} (hj : j ≤ -1) {x : Fin n → K} (hx : x ∈ V j) :
    N *ᵥ G h x = x := by
  by_cases h1 : j = -1
  · have := (G_pos h 1 le_rfl (by omega) hx).2
    simpa using this
  · obtain ⟨z, -, e1, e2⟩ := G_neg h (-j).toNat (by omega) (by omega) hx
    rw [e2, Matrix.mulVec_mulVec, ← pow_succ', show (-j).toNat - 1 + 1 = (-j).toNat by omega, e1]

end SemistableCompatibility.GradedLefschetzSplitting
end
section

open scoped Matrix
open Module.End SemistableCompatibility.GradedLefschetzSplitting

namespace SemistableCompatibility.LefschetzRaisingRelations
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] {n : ℕ}
variable {V : ℤ → Submodule K (Fin n → K)} {N : Matrix (Fin n) (Fin n) K}

noncomputable def Bd (h : GradedLefschetzData V N) : ℕ := Classical.choose (bound h.ind)

theorem Bd_spec (h : GradedLefschetzData V N) {j : ℤ} (hj : Bd h < j.natAbs) : V j = ⊥ :=
  Classical.choose_spec (bound h.ind) j hj

theorem zero_of (h : GradedLefschetzData V N) {j : ℤ} (hj : Bd h < j.natAbs) {x : Fin n → K} (hx : x ∈ V j) : x = 0 := by
  rw [Bd_spec h hj] at hx; exact (Submodule.mem_bot K).1 hx

noncomputable def RaisingOperatorOnPiece (h : GradedLefschetzData V N) (j : ℤ) : V j →ₗ[K] (Fin n → K) :=
  ∑ t ∈ Finset.range (Bd h + 1), ((j : K) + 2 * t + 2) •
    (Matrix.toLin' (N ^ t) ∘ₗ ((G h) ^ (t + 1)) ∘ₗ (V j).subtype)

noncomputable def E (h : GradedLefschetzData V N) : (Fin n → K) →ₗ[K] (Fin n → K) := ext h (RaisingOperatorOnPiece h)

theorem E_apply (h : GradedLefschetzData V N) {j : ℤ} {x : Fin n → K} (hx : x ∈ V j) :
    E h x = ∑ t ∈ Finset.range (Bd h + 1), ((j : K) + 2 * t + 2) • (N ^ t *ᵥ ((G h) ^ (t + 1)) x) := by
  rw [E, ext_apply h _ hx, RaisingOperatorOnPiece]
  simp [-Matrix.toLin'_pow, Matrix.toLin'_apply]

theorem raising_pow_mem_graded (h : GradedLefschetzData V N) {j : ℤ} {x : Fin n → K} (hx : x ∈ V j) (t : ℕ) :
    ((G h) ^ t) x ∈ V (j + 2 * t) := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := G_mem h ih
    convert this using 2; push_cast; ring

theorem E_mem (h : GradedLefschetzData V N) {j : ℤ} {x : Fin n → K} (hx : x ∈ V j) : E h x ∈ V (j + 2) := by
  rw [E_apply h hx]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  exact pow_mulVec_mem_graded_sub h (raising_pow_mem_graded h hx (t + 1)) _ _ (by push_cast; ring)

theorem raising_pow_apply_string (h : GradedLefschetzData V N) (i : ℕ) {e : Fin n → K} (he : e ∈ V i) (h0 : N ^ (i + 1) *ᵥ e = 0)
    (s : ℕ) (hs : s ≤ i) (t : ℕ) : ((G h) ^ t) (N ^ s *ᵥ e) = if t ≤ s then N ^ (s - t) *ᵥ e else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    by_cases h1 : t + 1 ≤ s
    · rw [if_pos (by omega), if_pos h1, show s - t = (s - (t + 1)) + 1 by omega]
      exact G_str h i _ (by omega) he
    · rw [if_neg h1]
      by_cases h2 : t ≤ s
      · rw [if_pos h2, show s - t = 0 by omega, pow_zero, Matrix.one_mulVec]; exact G_prim h i he h0
      · rw [if_neg h2, map_zero]

theorem sum_coef (c : K) (s : ℕ) :
    ∑ t ∈ Finset.range s, (c + 2 * (t : K) + 2) = s * (c + s + 1) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem E_str (h : GradedLefschetzData V N) (i : ℕ) {e : Fin n → K} (he : e ∈ V i) (h0 : N ^ (i + 1) *ᵥ e = 0)
    (s : ℕ) (hs : s ≤ i) : E h (N ^ s *ᵥ e) = ((s : K) * ((i : K) - s + 1)) • (N ^ (s - 1) *ᵥ e) := by
  by_cases hB : Bd h < i
  · have : e = 0 := zero_of h (j := i) (by simpa using hB) he
    simp [this]
  have hx : N ^ s *ᵥ e ∈ V ((i : ℤ) - 2 * s) := pow_mulVec_mem_graded_sub h he _ _ rfl
  rw [E_apply h hx]
  have hterm : ∀ t ∈ Finset.range (Bd h + 1), (((i - 2 * s : ℤ) : K) + 2 * t + 2) •
      (N ^ t *ᵥ ((G h) ^ (t + 1)) (N ^ s *ᵥ e)) =
      if t < s then (((i - 2 * s : ℤ) : K) + 2 * t + 2) • (N ^ (s - 1) *ᵥ e) else 0 := by
    intro t _
    rw [raising_pow_apply_string h i he h0 s hs]
    by_cases ht : t < s
    · rw [if_pos (by omega), if_pos ht, pow_mv, show t + (s - (t + 1)) = s - 1 by omega]
    · rw [if_neg (by omega), if_neg ht, Matrix.mulVec_zero, smul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_add_sum_Ico _ (show s ≤ Bd h + 1 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico s (Bd h + 1)) (fun t ht => if_neg (by
    simp only [Finset.mem_Ico] at ht; omega)), add_zero]
  rw [Finset.sum_congr rfl (fun t ht => if_pos (Finset.mem_range.1 ht)), ← Finset.sum_smul, sum_coef]
  congr 1; push_cast; ring

def gen (V : ℤ → Submodule K (Fin n → K)) (N : Matrix (Fin n) (Fin n) K) (j : ℤ) : Set (Fin n → K) :=
  {y | ∃ (i s : ℕ) (e : Fin n → K), s ≤ i ∧ e ∈ V i ∧ N ^ (i + 1) *ᵥ e = 0 ∧ (i : ℤ) - 2 * s = j ∧
    y = N ^ s *ᵥ e}

theorem span_N (j : ℤ) :
    Submodule.span K (gen V N (j + 2)) ≤ (Submodule.span K (gen V N j)).comap (Matrix.toLin' N) := by
  rw [Submodule.span_le]
  rintro y ⟨i, s, e, hs, he, h0, hj, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply]
  rw [Matrix.mulVec_mulVec, ← pow_succ']
  by_cases h1 : s + 1 ≤ i
  · exact Submodule.subset_span ⟨i, s + 1, e, h1, he, h0, by push_cast; omega, rfl⟩
  · rw [show s + 1 = i + 1 by omega, h0]; exact Submodule.zero_mem _

theorem span_all (h : GradedLefschetzData V N) : ∀ m : ℕ, ∀ j : ℤ, (Bd h : ℤ) < j + m → V j ≤ Submodule.span K (gen V N j) := by
  intro m
  induction m with
  | zero =>
    intro j hj x hx
    rw [zero_of h (j := j) (by omega) hx]; exact Submodule.zero_mem _
  | succ m ih =>
    intro j hj x hx
    have hG := ih (j + 2) (by push_cast at hj; omega) (G_mem h hx)
    have h1 : N *ᵥ G h x ∈ Submodule.span K (gen V N j) := by
      have := span_N j hG
      simpa [Matrix.toLin'_apply] using this
    rw [show x = (x - N *ᵥ G h x) + N *ᵥ G h x by abel]
    refine Submodule.add_mem _ ?_ h1
    by_cases hj0 : 0 ≤ j
    · refine Submodule.subset_span ⟨j.toNat, 0, x - N *ᵥ G h x, Nat.zero_le _, ?_, ?_, by push_cast; omega,
        by simp⟩
      · rw [show ((j.toNat : ℕ) : ℤ) = j by omega]
        exact Submodule.sub_mem _ hx (by have := h.sh _ _ (G_mem h hx); simpa using this)
      · exact split_pos h j.toNat (by rw [show ((j.toNat : ℕ) : ℤ) = j by omega]; exact hx)
    · rw [split_neg h (by omega) hx, sub_self]; exact Submodule.zero_mem _

theorem span_V (h : GradedLefschetzData V N) (j : ℤ) : V j ≤ Submodule.span K (gen V N j) :=
  span_all h ((Bd h : ℤ) - j).toNat.succ j (by omega)

theorem rel_gen (h : GradedLefschetzData V N) {j : ℤ} {y : Fin n → K} (hy : y ∈ gen V N j) :
    E h (N *ᵥ y) - N *ᵥ E h y = (j : K) • y := by
  obtain ⟨i, s, e, hs, he, h0, hj, rfl⟩ := hy
  have a1 : E h (N *ᵥ (N ^ s *ᵥ e)) = (((s : K) + 1) * ((i : K) - s)) • (N ^ s *ᵥ e) := by
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    by_cases h1 : s + 1 ≤ i
    · rw [E_str h i he h0 (s + 1) h1]; push_cast; congr 1; ring
    · have : s = i := by omega
      subst this; rw [h0, map_zero, sub_self, mul_zero, zero_smul]
  have a2 : N *ᵥ E h (N ^ s *ᵥ e) = ((s : K) * ((i : K) - s + 1)) • (N ^ s *ᵥ e) := by
    rw [E_str h i he h0 s hs, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
    rcases Nat.eq_zero_or_pos s with h2 | h2
    · subst h2; simp
    · rw [show s - 1 + 1 = s by omega]
  rw [a1, a2, ← sub_smul, ← hj]; congr 1; push_cast; ring

theorem rel_V (h : GradedLefschetzData V N) {j : ℤ} {x : Fin n → K} (hx : x ∈ V j) :
    E h (N *ᵥ x) - N *ᵥ E h x = (j : K) • x := by
  let Ψ : (Fin n → K) →ₗ[K] (Fin n → K) :=
    E h ∘ₗ Matrix.toLin' N - Matrix.toLin' N ∘ₗ E h - (j : K) • LinearMap.id
  have hle : Submodule.span K (gen V N j) ≤ LinearMap.ker Ψ := by
    rw [Submodule.span_le]
    intro y hy
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Ψ, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, Matrix.toLin'_apply]
    rw [rel_gen h hy, sub_self]
  have := hle (span_V h j hx)
  simp only [LinearMap.mem_ker, Ψ, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, Matrix.toLin'_apply] at this
  exact sub_eq_zero.1 this

end SemistableCompatibility.LefschetzRaisingRelations
end
section

open scoped Matrix
open Module.End SemistableCompatibility.GradedLefschetzSplitting SemistableCompatibility.LefschetzRaisingRelations

namespace SemistableCompatibility.NilpotentSlTwoTriple
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] {n : ℕ}
variable {V : ℤ → Submodule K (Fin n → K)} {N : Matrix (Fin n) (Fin n) K}

theorem mat_ext (h : GradedLefschetzData V N) {A B : Matrix (Fin n) (Fin n) K}
    (hAB : ∀ j, ∀ x ∈ V j, A *ᵥ x = B *ᵥ x) : A = B := by
  apply Matrix.toLin'.injective
  exact ext_unique h (fun j x hx => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply]; exact hAB j x hx)

theorem Em_apply (h : GradedLefschetzData V N) (x : Fin n → K) : LinearMap.toMatrix' (E h) *ᵥ x = E h x :=
  LinearMap.toMatrix'_mulVec _ _

theorem pow_mem_E (h : GradedLefschetzData V N) {j : ℤ} {x : Fin n → K} (hx : x ∈ V j) (m : ℕ) :
    LinearMap.toMatrix' (E h) ^ m *ᵥ x ∈ V (j + 2 * m) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Em_apply]
    have := E_mem h ih
    convert this using 2; push_cast; ring

theorem nil_E (h : GradedLefschetzData V N) : IsNilpotent (LinearMap.toMatrix' (E h)) := by
  refine ⟨2 * Bd h + 1, mat_ext h fun j x hx => ?_⟩
  rw [Matrix.zero_mulVec]
  by_cases hB : Bd h < j.natAbs
  · rw [zero_of h hB hx, Matrix.mulVec_zero]
  · exact zero_of h (by push_cast; omega) (pow_mem_E h hx _)

theorem nil_N (h : GradedLefschetzData V N) : IsNilpotent N := by
  refine ⟨2 * Bd h + 1, mat_ext h fun j x hx => ?_⟩
  rw [Matrix.zero_mulVec]
  by_cases hB : Bd h < j.natAbs
  · rw [zero_of h hB hx, Matrix.mulVec_zero]
  · exact zero_of h (j := j - 2 * ((2 * Bd h + 1 : ℕ) : ℤ)) (by push_cast; omega) (pow_mulVec_mem_graded_sub h hx _ _ rfl)

theorem sl2 (h : GradedLefschetzData V N) : ∃ Em Hm : Matrix (Fin n) (Fin n) K, Em * N - N * Em = Hm ∧
    Hm * Em - Em * Hm = (2 : K) • Em ∧ Hm * N - N * Hm = -((2 : K) • N) ∧ IsNilpotent Em ∧
    IsNilpotent N ∧ ∀ j, ∀ x ∈ V j, Hm *ᵥ x = (j : K) • x := by
  set Em := LinearMap.toMatrix' (E h) with hEm
  have hH : ∀ j, ∀ x ∈ V j, (Em * N - N * Em) *ᵥ x = (j : K) • x := by
    intro j x hx
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Em_apply, Em_apply]
    exact rel_V h hx
  refine ⟨Em, Em * N - N * Em, rfl, ?_, ?_, nil_E h, nil_N h, hH⟩
  · refine mat_ext h fun j x hx => ?_
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hH j x hx, Em_apply,
      hH _ _ (E_mem h hx), Matrix.mulVec_smul, Em_apply, Matrix.smul_mulVec, ← sub_smul, Em_apply]
    congr 1; push_cast; ring
  · refine mat_ext h fun j x hx => ?_
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hH j x hx,
      hH _ _ (h.sh j x hx), Matrix.mulVec_smul, Matrix.neg_mulVec, Matrix.smul_mulVec, ← sub_smul]
    rw [← neg_smul]; congr 1; push_cast; ring

end SemistableCompatibility.NilpotentSlTwoTriple
end
section

open Submodule Set

namespace SemistableCompatibility.AppendedVectorIndependence
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem append_eq {α : Type*} {s t : ℕ} (a : Fin s → α) (b : Fin t → α) :
    Fin.append a b = Sum.elim a b ∘ finSumFinEquiv.symm := by
  funext i
  refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;> simp

theorem linearIndependent_append_of_disjoint {s t : ℕ} {a : Fin s → V} {b : Fin t → V} (ha : LinearIndependent K a)
    (hb : LinearIndependent K b) (hd : Disjoint (span K (range a)) (span K (range b))) :
    LinearIndependent K (Fin.append a b) := by
  rw [append_eq]
  exact (ha.sum_type hb hd).comp _ finSumFinEquiv.symm.injective

theorem span_append {s t : ℕ} (a : Fin s → V) (b : Fin t → V) :
    span K (range (Fin.append a b)) = span K (range a) ⊔ span K (range b) := by
  rw [append_eq, range_comp, Equiv.range_eq_univ, image_univ, Sum.elim_range, span_union]

theorem repr_zero {ι : Type*} (e : Module.Basis ι K V) {s : Set ι} {x : V} (hx : x ∈ span K (e '' s)) {t : ι}
    (ht : t ∉ s) : e.repr x t = 0 := by
  rw [e.mem_span_image] at hx
  by_contra h
  exact ht (hx (Finsupp.mem_support_iff.2 h))

theorem mem_span_sum {ι : Type*} [Fintype ι] {v : ι → V} {x : V} (hx : x ∈ span K (range v)) :
    ∃ a : ι → K, ∑ i, a i • v i = x :=
  (mem_span_range_iff_exists_fun K).1 hx

section
variable {U : Type*} [AddCommGroup U] [Module K U]

theorem linearIndependent_append_ker_basis {W : Submodule K V} (f : W →ₗ[K] U) {k q : ℕ} (bK : Module.Basis (Fin k) K (LinearMap.ker f))
    (c : Fin q → W) (hli : LinearIndependent K (f ∘ c)) :
    LinearIndependent K (Fin.append (fun a => ((bK a : LinearMap.ker f) : W)) c) := by
  have h1 : LinearIndependent K (fun a => ((bK a : LinearMap.ker f) : W)) :=
    bK.linearIndependent.map' (LinearMap.ker f).subtype (LinearMap.ker f).ker_subtype
  have h2 : LinearIndependent K c := LinearIndependent.of_comp f hli
  refine linearIndependent_append_of_disjoint h1 h2 ?_
  rw [Submodule.disjoint_def]
  intro x hx hx2
  have hk : x ∈ LinearMap.ker f := span_le.2 (range_subset_iff.2 fun a => (bK a).2) hx
  obtain ⟨a, rfl⟩ := mem_span_sum hx2
  have h0 : ∑ i, a i • (f ∘ c) i = 0 := by
    rw [LinearMap.mem_ker, map_sum] at hk
    simpa using hk
  have := Fintype.linearIndependent_iff.1 hli a h0
  simp [this]

theorem w_span {W : Submodule K V} (f : W →ₗ[K] U) {k q : ℕ} (bK : Module.Basis (Fin k) K (LinearMap.ker f))
    (c : Fin q → W) (hr : ∀ w, f w ∈ span K (range (f ∘ c))) :
    ⊤ ≤ span K (range (Fin.append (fun a => ((bK a : LinearMap.ker f) : W)) c)) := by
  intro w _
  rw [span_append]
  obtain ⟨a, ha⟩ := mem_span_sum (hr w)
  have hk : w - ∑ i, a i • c i ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_sum, ← ha]
    simp
  have h1 : ((⟨_, hk⟩ : LinearMap.ker f) : W) ∈ span K (range fun a => ((bK a : LinearMap.ker f) : W)) := by
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.ker f).subtype (bK.mem_span ⟨_, hk⟩)
    rwa [← range_comp] at this
  have h2 : ∑ i, a i • c i ∈ span K (range c) := sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have := add_mem_sup h1 h2
  simpa using this
end

section
variable {U : Type*} [AddCommGroup U] [Module K U]

theorem sub_mem_span {W : Submodule K V} {s : ℕ} (u : Fin s → W) (h : ⊤ ≤ span K (range u)) {y : V}
    (hy : y ∈ W) : y ∈ span K (range fun j => (u j : V)) := by
  have := Submodule.apply_mem_span_image_of_mem_span W.subtype (h (mem_top : (⟨y, hy⟩ : W) ∈ ⊤))
  rwa [← range_comp] at this

theorem v_basis [FiniteDimensional K V] {W : Submodule K V} (f : W →ₗ[K] U) {q : ℕ} (c : Fin q → W)
    (hli : LinearIndependent K (f ∘ c)) (hr : ∀ w, f w ∈ span K (range (f ∘ c))) :
    ∃ (k r : ℕ) (e : Module.Basis (Fin (k + q + r)) K V),
      (∀ j, e (Fin.castAdd r (Fin.natAdd k j)) = (c j : V)) ∧ (∀ j : Fin (k + q), e (Fin.castAdd r j) ∈ W) ∧
      (∀ j : Fin k, ∃ w : W, (w : V) = e (Fin.castAdd r (Fin.castAdd q j)) ∧ f w = 0) ∧
      (∀ x ∈ W, ∀ t : Fin r, e.repr x (Fin.natAdd (k + q) t) = 0) ∧
      (∀ x : W, f x = 0 → ∀ i : Fin q, e.repr x (Fin.castAdd r (Fin.natAdd k i)) = 0) := by
  classical
  set bK := Module.finBasis K (LinearMap.ker f)
  obtain ⟨C, hC⟩ := W.exists_isCompl
  set bC := Module.finBasis K C
  set k := Module.finrank K (LinearMap.ker f)
  set r := Module.finrank K C
  set u : Fin (k + q) → W := Fin.append (fun a => ((bK a : LinearMap.ker f) : W)) c
  have hu := linearIndependent_append_ker_basis f bK c hli
  have hsu := w_span f bK c hr
  set v : Fin (k + q + r) → V := Fin.append (fun j => (u j : V)) (fun t => (bC t : V))
  have hliV : LinearIndependent K v := by
    have a1 : LinearIndependent K (fun j => (u j : V)) := hu.map' W.subtype W.ker_subtype
    have a2 : LinearIndependent K (fun t => (bC t : V)) := bC.linearIndependent.map' C.subtype C.ker_subtype
    exact linearIndependent_append_of_disjoint a1 a2 (hC.disjoint.mono (span_le.2 (range_subset_iff.2 fun j => (u j).2))
      (span_le.2 (range_subset_iff.2 fun t => (bC t).2)))
  have hsp : ⊤ ≤ span K (range v) := by
    intro x _
    rw [span_append]
    have hx : x ∈ W ⊔ C := hC.sup_eq_top ▸ mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hx
    exact add_mem_sup (sub_mem_span u hsu hy) (sub_mem_span (W := C) bC (le_of_eq bC.span_eq.symm) hz)
  set e := Module.Basis.mk hliV hsp
  have he : ∀ i, e i = v i := fun i => Module.Basis.mk_apply _ _ _
  have hL : ∀ j : Fin (k + q), e (Fin.castAdd r j) = (u j : V) := fun j => by
    rw [he]; simp [v]
  refine ⟨k, r, e, fun j => by rw [hL]; simp [u], fun j => by rw [hL]; exact (u j).2,
    fun j => ⟨_, by rw [hL]; simp [u], (bK j).2⟩, fun x hx t => ?_, fun x hx i => ?_⟩
  · refine repr_zero e (s := range (Fin.castAdd r)) ?_ ?_
    · rw [← range_comp]
      have : (e ∘ Fin.castAdd r) = fun j => (u j : V) := funext hL
      rw [this]
      exact sub_mem_span u hsu hx
    · rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this
      omega
  · refine repr_zero e (s := range fun a : Fin k => Fin.castAdd r (Fin.castAdd q a)) ?_ ?_
    · rw [← range_comp]
      have : (e ∘ fun a : Fin k => Fin.castAdd r (Fin.castAdd q a)) =
          fun a => (((bK a : LinearMap.ker f) : W) : V) := funext fun a => by
        simp only [Function.comp_apply]; rw [hL]; simp [u]
      rw [this]
      have h1 := Submodule.apply_mem_span_image_of_mem_span ((LinearMap.ker f).subtype)
        (bK.mem_span (⟨x, hx⟩ : LinearMap.ker f))
      have h2 := Submodule.apply_mem_span_image_of_mem_span W.subtype h1
      rw [Submodule.span_image, Submodule.map_span] at h2
      rw [← Set.image_comp, ← range_comp] at h2
      exact h2
    · rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this
      omega
end

theorem sl_basis {m q : ℕ} (hm : (m : K) ≠ 0) (b : Fin q → Matrix (Fin m) (Fin m) K) (hli : LinearIndependent K b)
    (hsp : ∀ X : Matrix (Fin m) (Fin m) K, X.trace = 0 ↔ X ∈ span K (range b)) :
    ∃ d : Module.Basis (Fin (q + 1)) K (Matrix (Fin m) (Fin m) K),
      (∀ j, d (Fin.castAdd 1 j) = b j) ∧ d (Fin.natAdd q 0) = 1 ∧
      ∀ Y : Matrix (Fin m) (Fin m) K, Y.trace = 0 → d.repr Y (Fin.natAdd q 0) = 0 := by
  classical
  have htr : ∀ a : K, (a • (1 : Matrix (Fin m) (Fin m) K)).trace = a * m := fun a => by
    rw [Matrix.trace_smul, Matrix.trace_one]; simp
  have h1 : LinearIndependent K (fun _ : Fin 1 => (1 : Matrix (Fin m) (Fin m) K)) := by
    rw [linearIndependent_unique_iff]
    intro h
    have := htr 1
    rw [one_smul, h, Matrix.trace_zero, one_mul] at this
    exact hm this.symm
  set v := Fin.append b (fun _ : Fin 1 => (1 : Matrix (Fin m) (Fin m) K))
  have hv : LinearIndependent K v := by
    refine linearIndependent_append_of_disjoint hli h1 ?_
    rw [Submodule.disjoint_def]
    intro x hx hx2
    obtain ⟨a, rfl⟩ := mem_span_sum hx2
    have h0 := (hsp _).2 hx
    rw [Fin.sum_univ_one, htr] at h0
    have : a 0 = 0 := (mul_eq_zero.1 h0).resolve_right hm
    simp [this]
  have hs : ⊤ ≤ span K (range v) := by
    intro X _
    rw [span_append]
    have e1 : X = (X - (X.trace / m) • 1) + (X.trace / m) • 1 := by abel
    rw [e1]
    refine add_mem_sup ((hsp _).1 ?_) (smul_mem _ _ (subset_span ⟨0, rfl⟩))
    rw [Matrix.trace_sub, htr, div_mul_cancel₀ _ hm, sub_self]
  set d := Module.Basis.mk hv hs
  have hd : ∀ i, d i = v i := fun i => Module.Basis.mk_apply _ _ _
  have hL : ∀ j, d (Fin.castAdd 1 j) = b j := fun j => by rw [hd]; simp [v]
  refine ⟨d, hL, by rw [hd]; simp [v], fun Y hY => repr_zero d (s := range (Fin.castAdd 1)) ?_ ?_⟩
  · rw [← range_comp]
    have : (d ∘ Fin.castAdd 1) = b := funext hL
    rw [this]
    exact (hsp Y).1 hY
  · rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp at this
    omega

theorem mid_coord {U : Type*} [AddCommGroup U] [Module K U] {W : Submodule K V} {f : W →ₗ[K] U} {k q r : ℕ}
    {c : Fin q → W} (e : Module.Basis (Fin (k + q + r)) K V) (he1 : ∀ j, e (Fin.castAdd r (Fin.natAdd k j)) = (c j : V))
    (he5 : ∀ x : W, f x = 0 → ∀ i : Fin q, e.repr x (Fin.castAdd r (Fin.natAdd k i)) = 0)
    (y : W) (z : Fin q → K) (hz : f y = ∑ i, z i • f (c i)) (i : Fin q) :
    e.repr y (Fin.castAdd r (Fin.natAdd k i)) = z i := by
  classical
  have h := he5 (y - ∑ i', z i' • c i') (by simp [map_sub, map_sum, hz]) i
  simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, map_sub, map_sum, map_smul, ← he1,
    Module.Basis.repr_self, Finsupp.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Finsupp.single_apply] at h
  have inj : ∀ a b : Fin q, Fin.castAdd r (Fin.natAdd k a) = Fin.castAdd r (Fin.natAdd k b) ↔ a = b := fun a b =>
    ⟨fun h => by simpa [Fin.ext_iff] using h, fun h => h ▸ rfl⟩
  simp only [inj, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact sub_eq_zero.1 h

theorem d_expand {m q : ℕ} (b : Fin q → Matrix (Fin m) (Fin m) K) (d : Module.Basis (Fin (q + 1)) K (Matrix (Fin m) (Fin m) K))
    (hd1 : ∀ j, d (Fin.castAdd 1 j) = b j) (hd3 : ∀ Y : Matrix (Fin m) (Fin m) K, Y.trace = 0 → d.repr Y (Fin.natAdd q 0) = 0)
    (Z : Matrix (Fin m) (Fin m) K) (hZ : Z.trace = 0) : Z = ∑ i, d.repr Z (Fin.castAdd 1 i) • b i := by
  conv_lhs => rw [← d.sum_repr Z]
  rw [Fin.sum_univ_add, Fin.sum_univ_one, hd3 Z hZ, zero_smul, add_zero]
  simp only [hd1]

end SemistableCompatibility.AppendedVectorIndependence
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace GenericMinorPerturbation
variable {K : Type} [Field K] {m i j : ℕ}

theorem inv_minor (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M.det) (r c : Fin i → Fin m) (r' c' : Fin j → Fin m)
    (hc : Function.Injective c) (hr' : Function.Injective r')
    (hr : ∀ a, (∃ x, r x = a) ∨ (∃ y, r' y = a)) (hcc : ∀ x y, c x ≠ c' y)
    (h : (M.submatrix c' r').det ≠ 0) : (M⁻¹.submatrix r c).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set V : Fin m → K := fun a => ∑ x, if c x = a then v x else 0
  have hVc : ∀ x, V (c x) = v x := fun x => by
    simp only [V]; rw [Finset.sum_eq_single x (fun y _ hy => if_neg fun e => hy (hc e)) (by simp)]; simp
  have hVc' : ∀ y, V (c' y) = 0 := fun y => Finset.sum_eq_zero fun x _ => if_neg (hcc x y)
  set W := M⁻¹ *ᵥ V
  have hWr : ∀ x, W (r x) = 0 := fun x => by
    have h1 := congrFun hv0 x
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at h1
    refine Eq.trans ?_ h1
    simp only [W, Matrix.mulVec, dotProduct, V, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (c y) (fun b _ hb => by rw [if_neg (Ne.symm hb), mul_zero]) (by simp)]
    simp
  set w : Fin j → K := fun z => W (r' z)
  have hW : ∀ a, W a = ∑ z, if r' z = a then w z else 0 := fun a => by
    rcases hr a with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hWr]; refine (Finset.sum_eq_zero fun z _ => ?_).symm
      split_ifs with e
      · simp only [w]; rw [e, hWr]
      · rfl
    · rw [Finset.sum_eq_single y (fun z _ hz => if_neg fun e => hz (hr' e)) (by simp)]; simp [w]
  have hMW : M *ᵥ W = V := by
    simp only [W, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  have hw0 : (M.submatrix c' r') *ᵥ w = 0 := by
    funext y
    have := congrFun hMW (c' y)
    rw [hVc'] at this
    rw [Pi.zero_apply]
    refine Eq.trans ?_ this
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    conv_rhs => arg 2; ext a; rw [hW a, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (r' z) (fun b _ hb => by rw [if_neg (Ne.symm hb), mul_zero]) (by simp)]
    simp
  have hwne : w ≠ 0 := by
    intro hw
    apply hv
    funext x
    rw [← hVc x, ← hMW]
    have : W = 0 := funext fun a => by rw [hW a]; simp [hw]
    rw [this, Matrix.mulVec_zero]; rfl
  exact h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hwne, hw0⟩)
end GenericMinorPerturbation
end SemistableCompatibility

namespace SemistableCompatibility
namespace GenericMinorPerturbation
open Polynomial
variable {K : Type} [Field K] {m : ℕ}

def partialIncidenceMatrix {k : ℕ} (f g : Fin k → Fin m) : Matrix (Fin m) (Fin m) ℕ :=
  fun a b => if ∃ r, f r = a ∧ g r = b then 1 else 0

theorem pmat_submatrix_eq_one {k : ℕ} (f g : Fin k → Fin m) (hf : Function.Injective f) (hg : Function.Injective g) :
    (partialIncidenceMatrix f g).submatrix f g = 1 := by
  ext r r'
  simp only [partialIncidenceMatrix, Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : r = r'
  · subst h; rw [if_pos ⟨r, rfl, rfl⟩, if_pos rfl]
  · rw [if_neg, if_neg h]
    rintro ⟨r'', e1, e2⟩
    obtain rfl := hf e1
    exact h (hg e2)

theorem eval_det_X_smul_add {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n K) (x : K) :
    ((X : K[X]) • A.map C + B.map C).det.eval x = (x • A + B).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1; ext a b
  rw [RingHom.mapMatrix_apply]
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_add,
    eval_mul, eval_X, eval_C]

theorem gen_pert [CharZero K] {ι : Type} [DecidableEq ι] (T : Finset ι) (k : ι → ℕ)
    (Y : ι → Matrix (Fin m) (Fin m) K) (f g : ∀ t, Fin (k t) → Fin m) (hf : ∀ t, Function.Injective (f t))
    (hg : ∀ t, Function.Injective (g t)) (c : K) (hc : c ≠ 0) :
    ∃ C : Matrix (Fin m) (Fin m) ℕ, ∀ t ∈ T, ((Y t + c • C.map (Nat.cast : ℕ → K)).submatrix (f t) (g t)).det ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert t0 T ht0 ih =>
    obtain ⟨C0, hC0⟩ := ih
    set S := partialIncidenceMatrix (f t0) (g t0)
    let P : ι → K[X] := fun t => ((X : K[X]) • ((c • S.map (Nat.cast : ℕ → K)).submatrix (f t) (g t)).map Polynomial.C +
      ((Y t + c • C0.map (Nat.cast : ℕ → K)).submatrix (f t) (g t)).map Polynomial.C).det
    have hP : ∀ t ∈ insert t0 T, P t ≠ 0 := by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · intro h0
        have hp : ∀ a b, S (f t a) (g t b) = (1 : Matrix (Fin (k t)) (Fin (k t)) ℕ) a b := fun a b =>
          congrFun (congrFun (pmat_submatrix_eq_one (f t) (g t) (hf t) (hg t)) a) b
        have e : (c • S.map (Nat.cast : ℕ → K)).submatrix (f t) (g t) = c • (1 : Matrix (Fin (k t)) (Fin (k t)) K) := by
          ext a b
          simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.map_apply, hp, Matrix.one_apply]
          split_ifs <;> simp
        simp only [P] at h0
        have h1 := congrArg (fun q : K[X] => q.coeff (Fintype.card (Fin (k t)))) h0
        rw [coeff_det_X_add_C_card, e, Matrix.det_smul, Matrix.det_one, mul_one, coeff_zero] at h1
        exact pow_ne_zero _ hc h1
      · intro h0
        have := coeff_det_X_add_C_zero ((c • S.map (Nat.cast : ℕ → K)).submatrix (f t) (g t))
          ((Y t + c • C0.map (Nat.cast : ℕ → K)).submatrix (f t) (g t))
        simp only [P] at h0
        rw [h0, coeff_zero] at this
        exact hC0 t ht this.symm
    set B : Finset K := (insert t0 T).biUnion fun t => (P t).roots.toFinset
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (B.preimage (Nat.cast : ℕ → K) Nat.cast_injective.injOn)
    refine ⟨C0 + n • S, fun t ht h0 => hn (Finset.mem_preimage.2 (Finset.mem_biUnion.2 ⟨t, ht, ?_⟩))⟩
    rw [Multiset.mem_toFinset, mem_roots (hP t ht), IsRoot, eval_det_X_smul_add]
    refine Eq.trans ?_ h0
    congr 1; ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.map_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_mul]
    ring
end GenericMinorPerturbation
end SemistableCompatibility
end
section

open IsDedekindDomain

namespace SemistableCompatibility.IdealCongruenceSelection

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

theorem exists_ne_zero_mem (S : Finset (HeightOneSpectrum R)) :
    ∃ e : R, e ≠ 0 ∧ ∀ v ∈ S, e ∈ v.asIdeal := by
  classical
  have hx : ∀ v : HeightOneSpectrum R, ∃ x : R, x ∈ v.asIdeal ∧ x ≠ 0 := fun v =>
    Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  choose x hx0 hx1 using hx
  refine ⟨∏ v ∈ S, x v, Finset.prod_ne_zero_iff.2 fun v _ => hx1 v, fun v hv => ?_⟩
  rw [← Finset.mul_prod_erase S x hv]
  exact Ideal.mul_mem_right _ _ (hx0 v)

theorem exists_congruent_mul_eq_mul (S₁ S₂ : Finset (HeightOneSpectrum R)) (hd : ∀ v ∈ S₁, v ∉ S₂)
    (c : HeightOneSpectrum R → R) :
    ∃ y N t s : R, N ≠ 0 ∧ (∀ v ∈ S₁, N ∈ v.asIdeal ∧ y ∉ v.asIdeal) ∧
      (∀ v ∈ S₂, N - 1 ∈ v.asIdeal ∧ y - c v ∈ v.asIdeal) ∧
      (∀ v, v ∉ S₁ → N ∈ v.asIdeal → s ∉ v.asIdeal) ∧ s * y = N * t := by
  classical
  have hcop : ∀ (A : Finset (HeightOneSpectrum R)), ∀ v ∈ A, ∀ w ∈ A, v ≠ w → v.asIdeal ≠ w.asIdeal :=
    fun _ v _ w _ h e => h (HeightOneSpectrum.ext e)
  obtain ⟨N₀, hN₀⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S₁ ∪ S₂)
    (fun v : HeightOneSpectrum R => v.asIdeal) (fun _ => 1) (fun v _ => v.prime) (hcop _)
    (fun v => if v.1 ∈ S₁ then 0 else 1)
  obtain ⟨e, he0, he⟩ := exists_ne_zero_mem (S₁ ∪ S₂)
  obtain ⟨N, hN0, hNN⟩ : ∃ N : R, N ≠ 0 ∧ ∀ v ∈ S₁ ∪ S₂, N - N₀ ∈ v.asIdeal := by
    by_cases h : N₀ + e = 0
    · refine ⟨N₀ + e + e, by rwa [h, zero_add], fun v hv => ?_⟩
      rw [show N₀ + e + e - N₀ = e + e by ring]
      exact Ideal.add_mem _ (he v hv) (he v hv)
    · refine ⟨N₀ + e, h, fun v hv => ?_⟩
      rw [show N₀ + e - N₀ = e by ring]
      exact he v hv
  have h1 : ∀ v ∈ S₁, N ∈ v.asIdeal := fun v hv => by
    have a := hN₀ v (Finset.mem_union_left _ hv)
    simp only [hv, if_true, sub_zero, pow_one] at a
    simpa using Ideal.add_mem _ (hNN v (Finset.mem_union_left _ hv)) a
  have h2 : ∀ v ∈ S₂, N - 1 ∈ v.asIdeal := fun v hv => by
    have hv1 : v ∉ S₁ := fun h => hd v h hv
    have a := hN₀ v (Finset.mem_union_right _ hv)
    simp only [hv1, if_false, pow_one] at a
    have := Ideal.add_mem _ (hNN v (Finset.mem_union_right _ hv)) a
    rwa [show N - N₀ + (N₀ - 1) = N - 1 by ring] at this
  obtain ⟨c₀, hc₀⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S₂)
    (fun v : HeightOneSpectrum R => v.asIdeal) (fun _ => 1) (fun v _ => v.prime) (hcop _) (fun v => c v.1)
  obtain ⟨y, s, t, hy, hs, hst, hyc⟩ := DeRhamReciprocity.N.CurveWithPrescribedPoles.PrimePowerChineseRemainder.exists_chineseRemainder_element N c₀ hN0 (· ∈ S₁) S₂
    (fun v hv hN => DeRhamReciprocity.N.CurveWithPrescribedPoles.PrimePowerChineseRemainder.not_mem_of (h2 v hv) hN)
  refine ⟨y, N, t, s, hN0, fun v hv => ⟨h1 v hv, hy v (h1 v hv) hv⟩, fun v hv => ⟨h2 v hv, ?_⟩,
    fun v hv hN => hs v hN hv, hst⟩
  have a := hc₀ v hv
  simp only [pow_one] at a
  have := Ideal.add_mem _ (hyc v hv) a
  rwa [show y - c₀ + (c₀ - c v) = y - c v by ring] at this

end SemistableCompatibility.IdealCongruenceSelection
end
section

open WeierstrassCurve

namespace SemistableCompatibility.OrdinaryWeierstrassCurve

def curveOfJInvariantRatio {R : Type*} [CommRing R] (t s : R) : WeierstrassCurve R :=
  ⟨t - 1728 * s, 0, 0, -36 * (t - 1728 * s) ^ 3 * s, -(t - 1728 * s) ^ 5 * s⟩

variable {R : Type*} [CommRing R]

theorem crvV_c4_eq (t s : R) : (curveOfJInvariantRatio t s).c₄ = (t - 1728 * s) ^ 3 * t := by
  simp only [curveOfJInvariantRatio, c₄, b₂, b₄]; ring

theorem crvV_discriminant_eq (t s : R) : (curveOfJInvariantRatio t s).Δ = s * t ^ 2 * (t - 1728 * s) ^ 9 := by
  simp only [curveOfJInvariantRatio, Δ, b₂, b₄, b₆, b₈]; ring

theorem crvV_map_ringHom {S : Type*} [CommRing S] (f : R →+* S) (t s : R) : (curveOfJInvariantRatio t s).map f = curveOfJInvariantRatio (f t) (f s) := by
  ext <;> simp [curveOfJInvariantRatio, map_ofNat]

theorem crvV_one_eq_ofJNe0Or1728 (j : R) : curveOfJInvariantRatio j 1 = ofJNe0Or1728 j := by
  ext <;> simp [curveOfJInvariantRatio, ofJNe0Or1728]

def ExistsOrdinaryJInvariant : Prop := ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [CharP K p], p.Prime →
  ∃ j₀ : K, j₀ ≠ 0 ∧ j₀ ≠ 1728 ∧ ¬ (p : ℤ) ∣ ((Nat.card K : ℤ) + 1 - Nat.card (EllipticTateModule.Pt (ofJNe0Or1728 j₀)))

end SemistableCompatibility.OrdinaryWeierstrassCurve
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain

noncomputable section
namespace SemistableCompatibility.PowerCongruenceSelection

theorem rho_bound (p : ℕ) [Fact p.Prime] (x : Qb) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ j : Qb →+* Ql p, ‖j x‖ < 1 → ‖j x‖ ≤ ρ := by
  have hi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let R := (((minpoly ℚ x).aroots (Ql p)).toFinset).filter (fun r => ‖r‖ < 1)
  have hroot : ∀ j : Qb →+* Ql p, j x ∈ (minpoly ℚ x).aroots (Ql p) := fun j => by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hi, ?_⟩
    have := Polynomial.aeval_algHom_apply j.toRatAlgHom x (minpoly ℚ x)
    rw [minpoly.aeval, map_zero] at this
    exact this
  by_cases hR : R.Nonempty
  · obtain ⟨r₀, hr₀, hmax⟩ := R.exists_max_image (fun r => ‖r‖) hR
    refine ⟨‖r₀‖, norm_nonneg _, (Finset.mem_filter.1 hr₀).2, fun j hj => hmax _ ?_⟩
    exact Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 (hroot j), hj⟩
  · refine ⟨0, le_refl _, zero_lt_one, fun j hj => absurd ⟨j x, ?_⟩ hR⟩
    exact Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 (hroot j), hj⟩

theorem pow_sub_one {S : Type*} [CommRing S] {I : Ideal S} {N : S} (h : N - 1 ∈ I) (n : ℕ) : N ^ n - 1 ∈ I := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow N 1 n
  rw [one_pow] at hc
  rw [hc]; exact Ideal.mul_mem_right _ _ h

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

theorem exists_congruent_mul_eq_mul_of_given (S₁ S₂ : Finset (HeightOneSpectrum R)) (c : HeightOneSpectrum R → R) (N : R) (hN0 : N ≠ 0)
    (h1 : ∀ v ∈ S₁, N ∈ v.asIdeal) (h2 : ∀ v ∈ S₂, N - 1 ∈ v.asIdeal) :
    ∃ y t s : R, (∀ v ∈ S₁, N ∈ v.asIdeal ∧ y ∉ v.asIdeal) ∧
      (∀ v ∈ S₂, N - 1 ∈ v.asIdeal ∧ y - c v ∈ v.asIdeal) ∧
      (∀ v, v ∉ S₁ → N ∈ v.asIdeal → s ∉ v.asIdeal) ∧ s * y = N * t := by
  have hcop : ∀ (A : Finset (HeightOneSpectrum R)), ∀ v ∈ A, ∀ w ∈ A, v ≠ w → v.asIdeal ≠ w.asIdeal :=
    fun _ v _ w _ h e => h (HeightOneSpectrum.ext e)
  obtain ⟨c₀, hc₀⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S₂)
    (fun v : HeightOneSpectrum R => v.asIdeal) (fun _ => 1) (fun v _ => v.prime) (hcop _) (fun v => c v.1)
  obtain ⟨y, s, t, hy, hs, hst, hyc⟩ := DeRhamReciprocity.N.CurveWithPrescribedPoles.PrimePowerChineseRemainder.exists_chineseRemainder_element N c₀ hN0 (· ∈ S₁) S₂
    (fun v hv hN => DeRhamReciprocity.N.CurveWithPrescribedPoles.PrimePowerChineseRemainder.not_mem_of (h2 v hv) hN)
  refine ⟨y, t, s, fun v hv => ⟨h1 v hv, hy v (h1 v hv) hv⟩, fun v hv => ⟨h2 v hv, ?_⟩,
    fun v hv hN => hs v hN hv, hst⟩
  have a := hc₀ v hv
  simp only [pow_one] at a
  have := Ideal.add_mem _ (hyc v hv) a
  rwa [show y - c₀ + (c₀ - c v) = y - c v by ring] at this

end SemistableCompatibility.PowerCongruenceSelection

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility
namespace PadicTraceDetConjugation

variable {p : ℕ} [Fact p.Prime]

abbrev padicIntToClosure (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Ql p := (algebraMap (Ol p) (Ql p)).comp (EllipticTateModule.zO p)

theorem gen_dual_val (ρ : Rep 2 ℤ_[p]) (g : G) : (gen (EllipticTateModule.du ρ) g).val = ((ρ g)⁻¹.val)ᵀ.map (padicIntToClosure p) := rfl

theorem tr_det_conj {ρ : Rep 2 ℤ_[p]} {g : G} {X : GL (Fin 2) ℤ_[p]} {a c : ℤ_[p]}
    (hB : (X * ρ g * X⁻¹).val = !![a, c; 0, 1]) :
    (ρ g).val 0 0 + (ρ g).val 1 1 = a + 1 ∧ (ρ g).val 0 0 * (ρ g).val 1 1 - (ρ g).val 0 1 * (ρ g).val 1 0 = a := by
  have ht := congrArg Matrix.trace hB
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul] at ht
  have hd := congrArg Matrix.det hB
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul] at hd
  have hX : (X.val).det * (X⁻¹.val).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two_of] at hd
  refine ⟨by simpa using ht, ?_⟩
  rw [← Matrix.det_fin_two]
  linear_combination hd - (ρ g).val.det * hX

theorem root_tri {ρ : Rep 2 ℤ_[p]} {g : G} {X : GL (Fin 2) ℤ_[p]} {a c : ℤ_[p]}
    (hB : (X * ρ g * X⁻¹).val = !![a, c; 0, 1]) {v : Fin 2 → Ql p} (hv : v ≠ 0) {x : Ql p}
    (h : (gen (EllipticTateModule.du ρ) g).val *ᵥ v = x • v) : x = 1 ∨ x * padicIntToClosure p a = 1 := by
  obtain ⟨ht, hd⟩ := tr_det_conj hB
  have ht' := congrArg (padicIntToClosure p) ht
  have hd' := congrArg (padicIntToClosure p) hd
  simp only [map_add, map_mul, map_sub, map_one] at ht' hd'
  have hA : ((ρ g).val)ᵀ.map (padicIntToClosure p) * (gen (EllipticTateModule.du ρ) g).val = 1 := by
    rw [gen_dual_val, Matrix.transpose_map, Matrix.transpose_map, ← Matrix.transpose_mul, ← Matrix.map_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
  have hv' : x • (((ρ g).val)ᵀ.map (padicIntToClosure p) *ᵥ v) = v := by
    rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have h0 := congrFun hv' 0
  have h1 := congrFun hv' 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.transpose_apply] at h0 h1
  set n00 := padicIntToClosure p ((ρ g).val 0 0)
  set n01 := padicIntToClosure p ((ρ g).val 0 1)
  set n10 := padicIntToClosure p ((ρ g).val 1 0)
  set n11 := padicIntToClosure p ((ρ g).val 1 1)
  have hE : ∀ i, ((x - 1) * (x * padicIntToClosure p a - 1)) * v i = 0 := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta]
      linear_combination (x * n11 - 1) * h0 - x * n10 * h1 - x ^ 2 * v 0 * hd' + x * v 0 * ht'
    · simp only [Fin.mk_one]
      linear_combination (x * n00 - 1) * h1 - x * n01 * h0 - x ^ 2 * v 1 * hd' + x * v 1 * ht'
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext hc)
  rcases mul_eq_zero.1 ((mul_eq_zero.1 (hE i)).resolve_right hi) with e | e
  · exact Or.inl (sub_eq_zero.1 e)
  · exact Or.inr (sub_eq_zero.1 e)

end PadicTraceDetConjugation
end SemistableCompatibility
end
end
section

open Classical
open scoped Matrix

namespace SemistableCompatibility.FlagColumnPermutation
variable {K : Type*} [Field K] {n : ℕ}

def firstColumnsSpan (Z : Matrix (Fin n) (Fin n) K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K {v | ∃ i : Fin n, i.val < k ∧ v = fun x => Z x i}

theorem col_mem (Z : Matrix (Fin n) (Fin n) K) {i : Fin n} {k : ℕ} (h : i.val < k) :
    (fun x => Z x i) ∈ firstColumnsSpan Z k := Submodule.subset_span ⟨i, h, rfl⟩

theorem firstColumnsSpan_mono (Z : Matrix (Fin n) (Fin n) K) {k l : ℕ} (h : k ≤ l) : firstColumnsSpan Z k ≤ firstColumnsSpan Z l :=
  Submodule.span_mono fun _ ⟨i, hi, e⟩ => ⟨i, lt_of_lt_of_le hi h, e⟩

theorem firstColumnsSpan_succ (Z : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    firstColumnsSpan Z (k.val + 1) = firstColumnsSpan Z k.val ⊔ Submodule.span K {fun x => Z x k} := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro v ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact Submodule.mem_sup_left (col_mem Z h)
    · have : i = k := Fin.ext h
      subst this; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact sup_le (firstColumnsSpan_mono Z (Nat.le_succ _))
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 (col_mem Z (Nat.lt_succ_self _))))

theorem mulVec_col (Z B A : Matrix (Fin n) (Fin n) K) (h : B * Z = Z * A) (k : Fin n) :
    B *ᵥ (fun x => Z x k) = ∑ i, A i k • fun x => Z x i := by
  funext x
  have := congrFun (congrFun h x) k
  simp only [Matrix.mul_apply] at this
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem tri_mem (Z B A : Matrix (Fin n) (Fin n) K) (h : B * Z = Z * A) (hA : A.BlockTriangular id)
    (k : Fin n) : B *ᵥ (fun x => Z x k) - A k k • (fun x => Z x k) ∈ firstColumnsSpan Z k.val := by
  rw [mulVec_col Z B A h k, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun i hi => ?_
  rcases lt_trichotomy i k with hl | he | hg
  · exact Submodule.smul_mem _ _ (col_mem Z hl)
  · exact absurd he (Finset.ne_of_mem_erase hi)
  · rw [hA (show id k < id i from hg), zero_smul]; exact Submodule.zero_mem _

theorem stab (Z B A : Matrix (Fin n) (Fin n) K) (h : B * Z = Z * A) (hA : A.BlockTriangular id)
    (k : ℕ) : ∀ v ∈ firstColumnsSpan Z k, B *ᵥ v ∈ firstColumnsSpan Z k := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    have h1 := firstColumnsSpan_mono Z hi.le (tri_mem Z B A h hA i)
    have h2 : A i i • (fun x => Z x i) ∈ firstColumnsSpan Z k := Submodule.smul_mem _ _ (col_mem Z hi)
    simpa using Submodule.add_mem _ h1 h2
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx

theorem strict (Z B A : Matrix (Fin n) (Fin n) K) (h : B * Z = Z * A) (hA : A.BlockTriangular id)
    (hd : ∀ j, A j j = 0) (k : Fin n) : ∀ v ∈ firstColumnsSpan Z (k.val + 1), B *ᵥ v ∈ firstColumnsSpan Z k.val := by
  intro v hv
  rw [firstColumnsSpan_succ] at hv
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  refine Submodule.add_mem _ (stab Z B A h hA _ u hu) (Submodule.smul_mem _ _ ?_)
  simpa [hd k] using tri_mem Z B A h hA k

theorem proj (lam : Fin n → K) (hlam : Function.Injective lam) (W : Submodule K (Fin n → K))
    (hW : ∀ v ∈ W, Matrix.diagonal lam *ᵥ v ∈ W) {v : Fin n → K} (hv : v ∈ W) (x : Fin n) :
    Pi.single x (v x) ∈ W := by
  have key : ∀ F : Finset (Fin n), (fun y => (∏ t ∈ F, (lam y - lam t)) * v y) ∈ W := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa using hv
    | insert t F ht ih =>
      have := Submodule.sub_mem _ (hW _ ih) (Submodule.smul_mem _ (lam t) ih)
      convert this using 1
      funext y
      simp only [Matrix.mulVec_diagonal, Finset.prod_insert ht, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have := Submodule.smul_mem _ (∏ t ∈ Finset.univ.erase x, (lam x - lam t))⁻¹ (key (Finset.univ.erase x))
  convert this using 1
  funext y
  by_cases hy : y = x
  · subst hy
    have hne : (∏ t ∈ Finset.univ.erase y, (lam y - lam t)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase ht) (hlam e).symm
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
    rw [inv_mul_cancel_left₀ hne]
  · have h0 : (∏ t ∈ Finset.univ.erase x, (lam y - lam t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hy, Finset.mem_univ _⟩) (sub_self _)
    simp [hy, h0]

end SemistableCompatibility.FlagColumnPermutation

namespace SemistableCompatibility.FlagColumnPermutation
variable {K : Type*} [Field K] {n : ℕ}
open scoped Matrix

theorem col_notin (Z : GL (Fin n) K) (k : Fin n) : (fun x => Z.val x k) ∉ firstColumnsSpan Z.val k.val := by
  have hc : ∀ i : Fin n, (Z⁻¹.val *ᵥ fun x => Z.val x i) k = if k = i then 1 else 0 := fun i => by
    have e : (Z⁻¹.val * Z.val) k i = (1 : Matrix (Fin n) (Fin n) K) k i := by rw [Units.inv_mul]
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    simpa [Matrix.mulVec, dotProduct] using e
  have hle : firstColumnsSpan Z.val k.val ≤ LinearMap.ker ((LinearMap.proj k).comp (Matrix.mulVecLin Z⁻¹.val)) := by
    apply Submodule.span_le.2
    rintro v ⟨i, hi, rfl⟩
    have hik : k ≠ i := fun e => by rw [e] at hi; exact lt_irrefl _ hi
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Matrix.mulVecLin_apply, LinearMap.coe_proj, Function.eval]
    rw [hc i, if_neg hik]
  intro hm
  have := hle hm
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply,
    LinearMap.coe_proj, Function.eval] at this
  rw [hc k, if_pos rfl] at this
  exact one_ne_zero this

theorem flag_perm (lam : Fin n → K) (hlam : Function.Injective lam) (M : Matrix (Fin n) (Fin n) K)
    (Z : GL (Fin n) K) (d : Fin n → K)
    (hT : (Z⁻¹.val * Matrix.diagonal lam * Z.val).BlockTriangular id)
    (hd : ∀ j, (Z⁻¹.val * Matrix.diagonal lam * Z.val) j j = d j)
    (hM : (Z⁻¹.val * M * Z.val).BlockTriangular id) (hMd : ∀ j, (Z⁻¹.val * M * Z.val) j j = 0) :
    ∃ s : Equiv.Perm (Fin n), d = lam ∘ s ∧ ∀ i j, M (s i) (s j) ≠ 0 → i < j := by
  have conj : ∀ B : Matrix (Fin n) (Fin n) K, B * Z.val = Z.val * (Z⁻¹.val * B * Z.val) := fun B => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  set D := Matrix.diagonal lam
  set V := firstColumnsSpan Z.val
  set z : Fin n → Fin n → K := fun k x => Z.val x k
  have stD : ∀ k, ∀ v ∈ V k, D *ᵥ v ∈ V k := stab Z.val D _ (conj D) hT
  have hpr : ∀ k, ∀ v ∈ V k, ∀ x, v x ≠ 0 → Pi.single x (1 : K) ∈ V k := fun k v hv x hx => by
    have := Submodule.smul_mem _ (v x)⁻¹ (proj lam hlam (V k) (stD k) hv x)
    rwa [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hx] at this
  have hzero : ∀ k, ∀ v ∈ V k, ∀ x, Pi.single x (1 : K) ∉ V k → v x = 0 := fun k v hv x hx =>
    by_contra fun h => hx (hpr k v hv x h)
  have hsum : ∀ v : Fin n → K, v = ∑ x, v x • Pi.single x (1 : K) := fun v => by
    funext y; simp [Finset.sum_apply, Pi.single_apply]
  have hnew : ∀ k : Fin n, ∃ x, Pi.single x (1 : K) ∈ V (k.val + 1) ∧ Pi.single x (1 : K) ∉ V k.val := by
    intro k
    by_contra hne
    push Not at hne
    apply col_notin Z k
    have hz : z k ∈ V (k.val + 1) := col_mem Z.val (Nat.lt_succ_self _)
    change z k ∈ V k.val
    rw [hsum (z k)]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases hx : z k x = 0
    · rw [hx, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hne x (hpr _ _ hz x hx))
  have hdec : ∀ (k : Fin n) x, Pi.single x (1 : K) ∈ V (k.val + 1) → Pi.single x (1 : K) ∉ V k.val →
      ∃ u ∈ V k.val, ∃ a : K, a ≠ 0 ∧ u + a • z k = Pi.single x 1 := by
    intro k x h1 h2
    rw [show V (k.val + 1) = _ from firstColumnsSpan_succ Z.val k] at h1
    obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 h1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    refine ⟨u, hu, a, fun ha => h2 ?_, e⟩
    rw [← e, ha, zero_smul, add_zero]; exact hu
  have hzx : ∀ (k : Fin n) x, Pi.single x (1 : K) ∈ V (k.val + 1) → Pi.single x (1 : K) ∉ V k.val → z k x ≠ 0 := by
    intro k x h1 h2 h0
    obtain ⟨u, hu, a, -, e⟩ := hdec k x h1 h2
    have := congrFun e x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, add_zero, Pi.single_eq_same] at this
    rw [hzero _ u hu x h2] at this
    exact zero_ne_one this
  have huniq : ∀ (k : Fin n) x y, Pi.single x (1 : K) ∈ V (k.val + 1) → Pi.single x (1 : K) ∉ V k.val →
      Pi.single y (1 : K) ∈ V (k.val + 1) → Pi.single y (1 : K) ∉ V k.val → x = y := by
    intro k x y hx1 hx2 hy1 hy2
    by_contra hxy
    obtain ⟨u, hu, a, ha, e⟩ := hdec k x hx1 hx2
    obtain ⟨u', hu', a', ha', e'⟩ := hdec k y hy1 hy2
    have hw : a' • u - a • u' ∈ V k.val := Submodule.sub_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hu')
    apply hx2
    refine hpr _ _ hw x ?_
    have e1 := congrFun e x
    have e2 := congrFun e' x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at e1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hxy] at e2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : a' * u x - a * u' x = a' := by linear_combination a' * e1 - a * e2
    rw [this]; exact ha'
  choose s0 hs0 hs0' using hnew
  have hinj : Function.Injective s0 := by
    suffices h : ∀ i j : Fin n, i < j → s0 i ≠ s0 j by
      intro i j e
      rcases lt_trichotomy i j with hl | he | hg
      · exact absurd e (h i j hl)
      · exact he
      · exact absurd e.symm (h j i hg)
    intro i j hij e
    exact hs0' j (e ▸ firstColumnsSpan_mono Z.val (Nat.succ_le_of_lt hij) (hs0 i))
  let s : Equiv.Perm (Fin n) := Equiv.ofBijective s0 (Finite.injective_iff_bijective.1 hinj)
  refine ⟨s, funext fun k => ?_, fun i j hij => ?_⟩
  · have hm := tri_mem Z.val D _ (conj D) hT k
    rw [hd k] at hm
    have h0 := hzero _ _ hm (s0 k) (hs0' k)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D, Matrix.mulVec_diagonal] at h0
    have hz := hzx k (s0 k) (hs0 k) (hs0' k)
    have : (lam (s0 k) - d k) * z k (s0 k) = 0 := by rw [sub_mul]; exact h0
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hz)).symm
  · change M (s0 i) (s0 j) ≠ 0 at hij
    have hm := strict Z.val M _ (conj M) hM hMd j _ (hs0 j)
    have hc : (M *ᵥ Pi.single (s0 j) (1 : K)) (s0 i) ≠ 0 := by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij
    have hin := hpr _ _ hm _ hc
    by_contra hji
    push Not at hji
    exact hs0' i (firstColumnsSpan_mono Z.val hji hin)

end SemistableCompatibility.FlagColumnPermutation
end
section

open MvPolynomial PadicHodge PadicHodge.G

namespace SemistableCompatibility.TwistedActionTateHomogeneity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {σ : Type*}

def twAct (s : Γ p) (κ : (σ →₀ ℕ) → ℤ) (P : MvPolynomial σ ℂ_[p]) : MvPolynomial σ ℂ_[p] :=
  ∑ m ∈ P.support, monomial m (eC s ^ κ m * σC s (coeff m P))

theorem coeff_twAct (s : Γ p) (κ : (σ →₀ ℕ) → ℤ) (P : MvPolynomial σ ℂ_[p]) (m : σ →₀ ℕ) :
    coeff m (twAct s κ P) = eC s ^ κ m * σC s (coeff m P) := by
  classical
  unfold twAct
  (first | (unfold MvPolynomial.coeff at *; (rw [coeff_sum])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [coeff_sum])) | ((first | rewrite [coeff_sum] | (unfold MvPolynomial.coeff; rewrite [coeff_sum]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_sum]) | (have hh_ := coeff_sum; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_sum; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_sum] | simp only [coeff_sum] | skip); (try with_reducible rfl)))
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero, mul_zero]

theorem tate_hom (U' : Subgroup (Γ p)) (hU : IsOpen (U' : Set (Γ p))) (κ : (σ →₀ ℕ) → ℤ)
    (P : MvPolynomial σ ℂ_[p]) (m0 : σ →₀ ℕ) (h0 : coeff m0 P ≠ 0)
    (hall : ∀ s ∈ U', coeff m0 P • eC s ^ (-κ m0) • twAct s κ P = σC s (coeff m0 P) • P) :
    ∀ m ∈ P.support, κ m = κ m0 := by
  intro m hm
  by_contra hk
  set c0 := coeff m0 P
  set a := coeff m P
  have ha : a ≠ 0 := mem_support_iff.1 hm
  have key : ∀ s ∈ U', σC s (a / c0) = (((epsL s ^ (κ m0 - κ m) : (Qp p)ˣ) : Qp p) : ℂ_[p]) * (a / c0) := by
    intro s hs
    have e1 := congrArg (coeff m) (hall s hs)
    simp only [coeff_smul, smul_eq_mul, coeff_twAct] at e1
    have he : eC s ≠ 0 := cyclotomicCharacter_padicComplex_ne_zero s
    have hs0 : σC s c0 ≠ 0 := by rw [map_ne_zero]; exact h0
    rw [coe_epsL_zpow_eq_eC_zpow, map_div₀, zpow_sub₀ he]
    rw [zpow_neg] at e1
    have hx : eC s ^ κ m0 ≠ 0 := zpow_ne_zero _ he
    have hy : eC s ^ κ m ≠ 0 := zpow_ne_zero _ he
    rw [div_eq_iff hs0]
    field_simp
    have e2 := congrArg (· * eC s ^ κ m0) e1
    rw [show c0 * ((eC s ^ κ m0)⁻¹ * (eC s ^ κ m * (σC s) (coeff m P))) * eC s ^ κ m0 =
      c0 * (eC s ^ κ m * (σC s) (coeff m P)) by field_simp] at e2
    linear_combination e2
  have := (PadicHodge.tate U' hU (a / c0)).2 (κ m0 - κ m) (sub_ne_zero.2 (Ne.symm hk)) key
  exact ha (by simpa [h0] using this)

theorem grad_zero (U' : Subgroup (Γ p)) (hU : IsOpen (U' : Set (Γ p))) (κ : (σ →₀ ℕ) → ℤ)
    (W : Submodule ℂ_[p] (MvPolynomial σ ℂ_[p])) (hW : ∀ s ∈ U', ∀ P ∈ W, twAct s κ P ∈ W)
    (E : MvPolynomial σ ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p])
    (hE : ∀ P ∈ W, ∀ k, (∀ m ∈ P.support, κ m = k) → E P = 0) : ∀ P ∈ W, E P = 0 := by
  classical
  suffices ∀ n, ∀ P ∈ W, P.support.card = n → E P = 0 from fun P hP => this _ P hP rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hP hn
  by_cases hP0 : P = 0
  · rw [hP0, map_zero]
  obtain ⟨m0, hm0⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by simpa using hP0)
  have h0 : coeff m0 P ≠ 0 := mem_support_iff.1 hm0
  by_cases hall : ∀ s ∈ U', coeff m0 P • eC s ^ (-κ m0) • twAct s κ P = σC s (coeff m0 P) • P
  · exact hE P hP _ (tate_hom U' hU κ P m0 h0 hall)
  push Not at hall
  obtain ⟨s, hs, hne⟩ := hall
  set d := coeff m0 P • eC s ^ (-κ m0) • twAct s κ P - σC s (coeff m0 P) • P with hd
  have dW : d ∈ W := W.sub_mem (W.smul_mem _ (W.smul_mem _ (hW s hs P hP))) (W.smul_mem _ hP)
  have cd : ∀ m, coeff m d = coeff m0 P * (eC s ^ (-κ m0) * (eC s ^ κ m * σC s (coeff m P))) -
      σC s (coeff m0 P) * coeff m P := fun m => by
    simp only [hd, coeff_sub, coeff_smul, smul_eq_mul, coeff_twAct]
  have sd : d.support ⊆ P.support.erase m0 := by
    intro m hm
    have hm' := mem_support_iff.1 hm
    (first | (unfold MvPolynomial.coeff at *; (rw [cd] at hm')) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [cd] at hm')) | ((first | rewrite [cd] at hm' | (unfold MvPolynomial.coeff at hm'; rewrite [cd] at hm') | ((repeat rewrite [← MvPolynomial.coeff] at hm'); rewrite [cd] at hm') | (have hh_ := cd; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at hm'); rewrite [hh_] at hm'; clear hh_) | (have hh_ := @cd; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at hm'); rewrite [hh_] at hm'; clear hh_) | erw [cd] at hm' | simp only [cd] at hm' | skip); (try with_reducible rfl)))
    refine Finset.mem_erase.2 ⟨fun e => hm' ?_, mem_support_iff.2 fun e => hm' ?_⟩
    · subst e
      have := zpow_ne_zero (κ m) (cyclotomicCharacter_padicComplex_ne_zero s)
      rw [zpow_neg]
      field_simp
      ring
    · rw [e]; simp
  have hcard : d.support.card < n := by
    rw [← hn]
    exact (Finset.card_le_card sd).trans_lt (Finset.card_erase_lt_of_mem hm0)
  have Ed := ih _ hcard d dW rfl
  have dne : d ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨m1, hm1⟩ : d.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by simpa using dne)
  have d1 : coeff m1 d ≠ 0 := mem_support_iff.1 hm1
  have hm1P : m1 ∈ P.support := Finset.mem_of_mem_erase (sd hm1)
  set P' := coeff m1 d • P - coeff m1 P • d with hP'
  have P'W : P' ∈ W := W.sub_mem (W.smul_mem _ hP) (W.smul_mem _ dW)
  have sP' : P'.support ⊆ P.support.erase m1 := by
    intro m hm
    have hm' := mem_support_iff.1 hm
    simp only [hP', coeff_sub, coeff_smul, smul_eq_mul] at hm'
    refine Finset.mem_erase.2 ⟨fun e => hm' ?_, mem_support_iff.2 fun e => hm' ?_⟩
    · subst e; ring
    · have : coeff m d = 0 := by (first | (unfold MvPolynomial.coeff at *; (rw [cd, e])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [cd, e])) | ((first | rewrite [cd] | (unfold MvPolynomial.coeff; rewrite [cd]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [cd]) | (have hh_ := cd; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @cd; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [cd] | simp only [cd] | skip); (first | rewrite [e] | (unfold MvPolynomial.coeff; rewrite [e]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [e]) | (have hh_ := e; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @e; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [e] | simp only [e] | skip); (try with_reducible rfl))); simp
      (first | (unfold MvPolynomial.coeff at *; (rw [e, this])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [e, this])) | ((first | rewrite [e] | (unfold MvPolynomial.coeff; rewrite [e]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [e]) | (have hh_ := e; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @e; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [e] | simp only [e] | skip); (first | rewrite [this] | (unfold MvPolynomial.coeff; rewrite [this]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [this]) | (have hh_ := this; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @this; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [this] | simp only [this] | skip); (try with_reducible rfl))); ring
  have EP' := ih _ ((Finset.card_le_card sP').trans_lt (hn ▸ Finset.card_erase_lt_of_mem hm1P)) P' P'W rfl
  rw [hP', map_sub, map_smul, map_smul, Ed, smul_zero, sub_zero, smul_eq_mul] at EP'
  exact (mul_eq_zero.1 EP').resolve_left d1

end
end SemistableCompatibility.TwistedActionTateHomogeneity
end
section

open MvPolynomial PadicHodge PadicHodge.G Matrix SemistableCompatibility.TwistedActionTateHomogeneity

namespace SemistableCompatibility.HodgeTateCocharacterVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {σ : Type*}

def monomialWeightedDegree (w : σ → ℤ) (m : σ →₀ ℕ) : ℤ := ∑ v ∈ m.support, (m v : ℤ) * w v

theorem prod_wt (c : ℂ_[p]) (hc : c ≠ 0) (w : σ → ℤ) (x : σ → ℂ_[p]) (m : σ →₀ ℕ) (s : Finset σ) :
    ∏ v ∈ s, (c ^ w v * x v) ^ m v = c ^ (∑ v ∈ s, (m v : ℤ) * w v) * ∏ v ∈ s, x v ^ m v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc, mul_pow,
      ← zpow_natCast, ← _root_.zpow_mul, mul_comm (w a)]
    ring

theorem eval_twAct_monomialWeightedDegree (s : Γ p) (w : σ → ℤ) (P : MvPolynomial σ ℂ_[p]) (x y : σ → ℂ_[p])
    (hy : ∀ v, σC s (y v) = eC s ^ w v * x v) : eval x (twAct s (monomialWeightedDegree w) P) = σC s (eval y P) := by
  unfold twAct
  rw [map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, map_mul, map_prod]
  simp only [map_pow, hy]
  rw [prod_wt _ (cyclotomicCharacter_padicComplex_ne_zero s), Finsupp.prod, monomialWeightedDegree]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def wtVar (a : ι → ℤ) : Option (ι × ι) → ℤ := fun o => o.elim 1 fun q => -a q.2

def ptVal (e : ℂ_[p]) (M : Matrix ι ι ℂ_[p]) : Option (ι × ι) → ℂ_[p] := fun o => o.elim e fun q => M q.1 q.2

def substRightMul (A' : Matrix ι ι ℂ_[p]) (f : MvPolynomial (Option (ι × ι)) ℂ_[p]) :
    MvPolynomial (Option (ι × ι)) ℂ_[p] :=
  bind₁ (fun o => o.elim (X none) fun q => ∑ l, X (some (q.1, l)) * C (A' l q.2)) f

omit [DecidableEq ι] in
theorem eval_substRightMul (A' M : Matrix ι ι ℂ_[p]) (e : ℂ_[p]) (f : MvPolynomial (Option (ι × ι)) ℂ_[p]) :
    eval (ptVal e M) (substRightMul A' f) = eval (ptVal e (M * A')) f := by
  unfold substRightMul
  change eval₂Hom (RingHom.id _) _ _ = eval₂Hom (RingHom.id _) _ _
  rw [eval₂Hom_bind₁]
  congr 2
  funext o
  rcases o with _ | ⟨i, j⟩ <;> simp [ptVal, Matrix.mul_apply]

def VanishingPolynomialsOnSubgroup (U' : Subgroup (Γ p)) (pt : Γ p → Option (ι × ι) → ℂ_[p]) :
    Submodule ℂ_[p] (MvPolynomial (Option (ι × ι)) ℂ_[p]) where
  carrier := {P | ∀ g ∈ U', eval (pt g) P = 0}
  add_mem' := by intro P Q hP hQ g hg; simp [hP g hg, hQ g hg]
  zero_mem' := by intro g _; simp
  smul_mem' := by intro c P hP g hg; simp [smul_eval, hP g hg]

def evLin (x : Option (ι × ι) → ℂ_[p]) : MvPolynomial (Option (ι × ι)) ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p] where
  toFun := eval x
  map_add' := by simp
  map_smul' := by intro c P; simp [smul_eval]

theorem eC_map_one : eC (1 : Γ p) = 1 := by
  have h := eC_map_mul (1 : Γ p) 1
  rw [one_mul] at h
  have := cyclotomicCharacter_padicComplex_ne_zero (1 : Γ p)
  field_simp at h
  exact h.symm

theorem eval_cocharacter_point_eq_zero (R : Γ p → Matrix ι ι ℂ_[p]) (U' : Subgroup (Γ p)) (hU : IsOpen (U' : Set (Γ p)))
    (hmul : ∀ g ∈ U', ∀ h ∈ U', R (g * h) = R g * R h) (h1 : R 1 = 1)
    (hfix : ∀ s ∈ U', ∀ g ∈ U', (R g).map (σC s) = R g)
    (A A' : Matrix ι ι ℂ_[p]) (hAA : A * A' = 1) (a : ι → ℤ)
    (hA : ∀ s ∈ U', R s * A.map (σC s) * diagonal (fun l => eC s ^ a l) = A)
    (f : MvPolynomial (Option (ι × ι)) ℂ_[p])
    (hf : ∀ g ∈ U', eval (ptVal (eC g) (R g)) f = 0) (z : ℂ_[p]) (hz : z ≠ 0) :
    eval (ptVal z (A * diagonal (fun l => z ^ (-a l)) * A')) f = 0 := by
  set W := VanishingPolynomialsOnSubgroup U' (fun g => ptVal (eC g) (R g * A))
  have hPW : substRightMul A' f ∈ W := fun g hg => by
    show eval _ _ = 0
    rw [eval_substRightMul, mul_assoc, hAA, mul_one]; exact hf g hg
  have hstab : ∀ s ∈ U', ∀ P ∈ W, twAct s (monomialWeightedDegree (wtVar a)) P ∈ W := by
    intro s hs P hP g hg
    show eval _ _ = 0
    rw [eval_twAct_monomialWeightedDegree s (wtVar a) P _ (ptVal (eC (g * s)) (R (g * s) * A))]
    · rw [hP (g * s) (U'.mul_mem hg hs), map_zero]
    · intro v
      rcases v with _ | ⟨i, l⟩
      · simp [ptVal, wtVar, galois_cyclotomicCharacter_padicComplex, eC_map_mul, mul_comm]
      · have e1 : R s * A.map (σC s) = A * diagonal (fun l => eC s ^ (-a l)) := by
          have : (fun l => eC s ^ a l * eC s ^ (-a l)) = fun _ => (1 : ℂ_[p]) := funext fun l => by
            rw [← zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero s), add_neg_cancel, zpow_zero]
          conv_rhs => rw [← hA s hs, mul_assoc _ (diagonal _), diagonal_mul_diagonal, this, diagonal_one,
            mul_one]
        have e2 : (R (g * s) * A).map (σC s) = R g * A * diagonal (fun l => eC s ^ (-a l)) := by
          rw [Matrix.map_mul, hfix s hs _ (U'.mul_mem hg hs), hmul g hg s hs, mul_assoc, e1, mul_assoc]
        have := congrFun (congrFun e2 i) l
        simp only [Matrix.map_apply, mul_diagonal] at this
        simp only [ptVal, wtVar, Option.elim]
        rw [this, mul_comm]
  have hE : ∀ P ∈ W, ∀ k, (∀ m ∈ P.support, monomialWeightedDegree (wtVar a) m = k) →
      evLin (fun v => z ^ wtVar a v * ptVal (eC 1) (R 1 * A) v) P = 0 := by
    intro P hP k hk
    have h0 : eval (ptVal (eC 1) (R 1 * A)) P = 0 := hP 1 U'.one_mem
    show eval _ P = 0
    rw [eval_eq] at h0 ⊢
    have : ∀ m ∈ P.support, coeff m P * ∏ v ∈ m.support, (z ^ wtVar a v * ptVal (eC 1) (R 1 * A) v) ^ m v =
        z ^ k * (coeff m P * ∏ v ∈ m.support, ptVal (eC 1) (R 1 * A) v ^ m v) := fun m hm => by
      have hk' := hk m hm
      unfold monomialWeightedDegree at hk'
      rw [prod_wt z hz, hk']
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h0, mul_zero]
  have key := grad_zero U' hU _ W hstab _ hE _ hPW
  change eval _ (substRightMul A' f) = 0 at key
  rw [← eval_substRightMul]
  convert key using 2
  congr 1
  funext v
  rcases v with _ | ⟨i, l⟩
  · simp [ptVal, wtVar, eC_map_one]
  · simp [ptVal, wtVar, h1, mul_diagonal, mul_comm]

end
end SemistableCompatibility.HodgeTateCocharacterVanishing
end
section

open Matrix

namespace SemistableCompatibility.NonarchimedeanGershgorin
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_add_of_lt {a b : ℂ_[p]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

omit [Fintype ι] [DecidableEq ι] in
theorem norm_sum_lt {s : Finset ι} {f : ι → ℂ_[p]} {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) :
    ‖∑ i ∈ s, f i‖ < c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  obtain ⟨i, hi, le⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
  exact le.trans_lt (h i hi)

theorem norm_det_one (M : Matrix ι ι ℂ_[p]) (h1 : ∀ k, ‖M k k‖ = 1) (h2 : ∀ k l, k ≠ l → ‖M k l‖ < 1) :
    ‖M.det‖ = 1 := by
  rw [det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  have e1 : ‖Equiv.Perm.sign (1 : Equiv.Perm ι) • ∏ i, M ((1 : Equiv.Perm ι) i) i‖ = 1 := by
    simp [norm_prod, h1]
  rw [norm_add_of_lt, e1]
  rw [e1]
  refine norm_sum_lt one_pos fun σ hσ => ?_
  have hne : σ ≠ 1 := Finset.ne_of_mem_erase hσ
  obtain ⟨i0, hi0⟩ : ∃ i, σ i ≠ i := by
    by_contra hc
    push Not at hc
    exact hne (Equiv.ext hc)
  have hs : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ‖∏ i, M (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  rw [hs, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hle : ∏ i ∈ Finset.univ.erase i0, ‖M (σ i) i‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => by
      by_cases e : σ i = i
      · rw [e, h1]
      · exact (h2 _ _ e).le
  calc ‖M (σ i0) i0‖ * ∏ i ∈ Finset.univ.erase i0, ‖M (σ i) i‖ ≤ ‖M (σ i0) i0‖ * 1 :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact h2 _ _ hi0

omit [DecidableEq ι] in
theorem norm_row (B : Matrix ι ι ℂ_[p]) (hB1 : ∀ k, ‖B k k‖ = 1) (hB2 : ∀ k l, k ≠ l → ‖B k l‖ < 1)
    (u : ι → ℂ_[p]) (k : ι) (hk : ∀ l, ‖u l‖ ≤ ‖u k‖) (hu : u k ≠ 0) : ‖∑ l, B k l * u l‖ = ‖u k‖ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), norm_add_of_lt] <;> rw [norm_mul, hB1, one_mul]
  refine norm_sum_lt (norm_pos_iff.2 hu) fun l hl => ?_
  rw [norm_mul]
  calc ‖B k l‖ * ‖u l‖ ≤ ‖B k l‖ * ‖u k‖ := mul_le_mul_of_nonneg_left (hk l) (norm_nonneg _)
    _ < 1 * ‖u k‖ := mul_lt_mul_of_pos_right (hB2 k l (Finset.ne_of_mem_erase hl).symm) (norm_pos_iff.2 hu)
    _ = ‖u k‖ := one_mul _

theorem gershgorin_exists_norm_root_eq_norm_diagonal (B : Matrix ι ι ℂ_[p]) (hB1 : ∀ k, ‖B k k‖ = 1) (hB2 : ∀ k l, k ≠ l → ‖B k l‖ < 1)
    (t : ι → ℂ_[p]) (ht : ∀ l, t l ≠ 0) (ν : ℂ_[p]) (hν : (B * diagonal t).charpoly.IsRoot ν) :
    ∃ l, ‖ν‖ = ‖t l‖ := by
  have hdet : (scalar ι ν - B * diagonal t).det = 0 := by rw [← eval_charpoly]; exact hν
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨l0, hl0⟩ : ∃ l, v l ≠ 0 := by
    by_contra hc; push Not at hc; exact hv0 (funext hc)
  have : Nonempty ι := ⟨l0⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun l => ‖t l * v l‖) Finset.univ_nonempty
  have hk' : ∀ l, ‖t l * v l‖ ≤ ‖t k * v k‖ := fun l => hk l (Finset.mem_univ _)
  have huk : t k * v k ≠ 0 := by
    intro e
    have := hk' l0
    rw [e, norm_zero] at this
    exact mul_ne_zero (ht l0) hl0 (norm_le_zero_iff.1 this)
  have row := congrFun hv k
  simp only [sub_mulVec, Pi.sub_apply, Pi.zero_apply, scalar_apply, mulVec_diagonal, sub_eq_zero] at row
  have e2 : ((B * diagonal t) *ᵥ v) k = ∑ l, B k l * (t l * v l) := by
    simp only [mulVec, dotProduct, mul_diagonal, mul_assoc]
  rw [e2] at row
  have n1 := norm_row B hB1 hB2 (fun l => t l * v l) k hk' huk
  rw [← row, norm_mul, norm_mul] at n1
  have hvk : ‖v k‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact right_ne_zero_of_mul huk
  exact ⟨k, mul_right_cancel₀ hvk n1⟩

theorem norm_det_sub (B : Matrix ι ι ℂ_[p]) (hB1 : ∀ k, ‖B k k‖ = 1) (hB2 : ∀ k l, k ≠ l → ‖B k l‖ < 1)
    (t : ι → ℂ_[p]) (x : ℂ_[p]) (hx : x ≠ 0) (hxt : ∀ l, ‖x‖ ≠ ‖t l‖) :
    ‖(scalar ι x - B * diagonal t).det‖ = ∏ l, max ‖x‖ ‖t l‖ := by
  let d : ι → ℂ_[p] := fun l => if ‖x‖ < ‖t l‖ then t l else x
  have hd : ∀ l, ‖d l‖ = max ‖x‖ ‖t l‖ := fun l => by
    simp only [d]; split_ifs with h
    · exact (max_eq_right h.le).symm
    · exact (max_eq_left (not_lt.1 h)).symm
  have hd0 : ∀ l, d l ≠ 0 := fun l => by
    rw [← norm_pos_iff, hd]; exact lt_max_of_lt_left (norm_pos_iff.2 hx)
  set M' := (scalar ι x - B * diagonal t) * diagonal (fun l => (d l)⁻¹) with hM'
  have e : scalar ι x - B * diagonal t = M' * diagonal d := by
    rw [hM', mul_assoc, diagonal_mul_diagonal]
    have : (fun l => (d l)⁻¹ * d l) = fun _ => (1 : ℂ_[p]) := funext fun l => inv_mul_cancel₀ (hd0 l)
    rw [this, diagonal_one, mul_one]
  have hM : ∀ k l, M' k l = ((if k = l then x else 0) - B k l * t l) * (d l)⁻¹ := fun k l => by
    simp [hM', mul_diagonal, scalar_apply, diagonal_apply, Matrix.sub_apply]
  have n1 : ‖M'.det‖ = 1 := by
    refine norm_det_one M' (fun k => ?_) fun k l hkl => ?_
    · rw [hM, if_pos rfl]
      simp only [d]
      split_ifs with h
      · rw [sub_mul, mul_assoc, mul_inv_cancel₀ (norm_pos_iff.1 ((norm_nonneg x).trans_lt h)), mul_one, sub_eq_add_neg, add_comm,
          norm_add_of_lt] <;> rw [norm_neg, hB1]
        rw [norm_mul, norm_inv, mul_inv_lt_iff₀ ((norm_nonneg x).trans_lt h)]; simpa using h
      · rw [sub_mul, mul_inv_cancel₀ hx, sub_eq_add_neg, norm_add_of_lt] <;> rw [norm_one]
        rw [norm_neg, norm_mul, norm_mul, hB1, one_mul, norm_inv, mul_inv_lt_iff₀ (norm_pos_iff.2 hx), one_mul]
        exact lt_of_le_of_ne (not_lt.1 h) (hxt k).symm
    · rw [hM, if_neg hkl, zero_sub, neg_mul, norm_neg, norm_mul, norm_mul, norm_inv, hd]
      rcases le_or_gt ‖x‖ ‖t l‖ with h | h
      · rw [max_eq_right h]
        have : 0 < ‖t l‖ := (norm_pos_iff.2 hx).trans_le h
        rw [mul_assoc, mul_inv_cancel₀ this.ne', mul_one]; exact hB2 k l hkl
      · rw [max_eq_left h.le, mul_assoc]
        calc ‖B k l‖ * (‖t l‖ * ‖x‖⁻¹) ≤ 1 * (‖t l‖ * ‖x‖⁻¹) :=
              mul_le_mul_of_nonneg_right (hB2 k l hkl).le (by positivity)
          _ < 1 := by rw [one_mul, mul_inv_lt_iff₀ (norm_pos_iff.2 hx), one_mul]; exact h
  rw [e, det_mul, det_diagonal, norm_mul, n1, one_mul, norm_prod]
  exact Finset.prod_congr rfl fun l _ => hd l

end
end SemistableCompatibility.NonarchimedeanGershgorin
end
section

open Matrix Polynomial

namespace SemistableCompatibility.PadicNormRootCount
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_prime_padicComplex₁₆ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem norm_prime_zpow_neg (j : ℤ) : ‖(p : ℂ_[p]) ^ (-j)‖ = (p : ℝ) ^ j := by
  rw [norm_zpow, norm_prime_padicComplex₁₆, _root_.inv_zpow', neg_neg]

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem eval_roots (P : ℂ_[p][X]) (hP : P.Monic) (x : ℂ_[p]) :
    P.eval x = (P.roots.map fun ν => x - ν).prod := by
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP IsAlgClosed.card_roots_eq_natDegree]
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun ν _ => by simp

theorem prod_zpow_p {α : Type*} (R : Multiset α) (f : α → ℤ) :
    (R.map fun a => (p : ℝ) ^ f a).prod = (p : ℝ) ^ (R.map f).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.sum_cons,
      zpow_add₀ (by have := one_lt_p (p := p); positivity)]

theorem max_zpow_p (a b : ℤ) : max ((p : ℝ) ^ a) ((p : ℝ) ^ b) = (p : ℝ) ^ max a b :=
  ((zpow_right_strictMono₀ (one_lt_p (p := p))).monotone.map_max).symm

theorem h_comb (s a : ℤ) :
    max (s + 2) a - max (s + 1) a - max (s - 1) a + max (s - 2) a = if |a - s| ≤ 1 then 1 else 0 := by
  simp only [max_def, abs_le]
  split_ifs <;> omega

theorem sum_ite_countP {α : Type*} (R : Multiset α) (P : α → Prop) [DecidablePred P] :
    (R.map fun a => if P a then (1 : ℤ) else 0).sum = R.countP P := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.countP_cons]
    split_ifs <;> simp [add_comm]

def eClass (t : ι → ℂ_[p]) (T : ι → ℤ) (ν : ℂ_[p]) : ℤ :=
  if h : ∃ l, ‖ν‖ = ‖t l‖ then T h.choose else 0

theorem sum_max (B : Matrix ι ι ℂ_[p]) (hB1 : ∀ k, ‖B k k‖ = 1) (hB2 : ∀ k l, k ≠ l → ‖B k l‖ < 1)
    (t : ι → ℂ_[p]) (ht : ∀ l, t l ≠ 0) (T : ι → ℤ) (hT : ∀ l, ‖t l‖ = (p : ℝ) ^ T l)
    (j : ℤ) (hj : ∀ l, j ≠ T l) :
    ((B * diagonal t).charpoly.roots.map fun ν => max j (eClass t T ν)).sum = ∑ l, max j (T l) := by
  set R := (B * diagonal t).charpoly.roots
  have hm : (B * diagonal t).charpoly.Monic := charpoly_monic _
  have hR : ∀ ν ∈ R, ‖ν‖ = (p : ℝ) ^ eClass t T ν ∧ ∃ l, eClass t T ν = T l := fun ν hν => by
    have h : ∃ l, ‖ν‖ = ‖t l‖ :=
      SemistableCompatibility.NonarchimedeanGershgorin.gershgorin_exists_norm_root_eq_norm_diagonal B hB1 hB2 t ht ν ((mem_roots hm.ne_zero).1 hν)
    simp only [eClass, dif_pos h]
    exact ⟨h.choose_spec.trans (hT _), _, rfl⟩
  set x : ℂ_[p] := (p : ℂ_[p]) ^ (-j)
  have hx : ‖x‖ = (p : ℝ) ^ j := norm_prime_zpow_neg j
  have hx0 : x ≠ 0 := by rw [← norm_ne_zero_iff, hx]; have := one_lt_p (p := p); positivity
  have e1 := congrArg norm (eval_roots _ hm x)
  rw [eval_charpoly, SemistableCompatibility.NonarchimedeanGershgorin.norm_det_sub B hB1 hB2 t x hx0 (fun l => by
    rw [hx, hT]; exact fun e => hj l (zpow_right_injective₀ (by have := one_lt_p (p := p); positivity)
      (one_lt_p (p := p)).ne' e))] at e1
  rw [show ‖(R.map fun ν => x - ν).prod‖ = ((R.map fun ν => x - ν).map (normHom : ℂ_[p] →*₀ ℝ)).prod from
    map_multiset_prod (normHom : ℂ_[p] →*₀ ℝ) _, Multiset.map_map] at e1
  have e2 : (R.map (normHom ∘ fun ν => x - ν)) = R.map fun ν => (p : ℝ) ^ max j (eClass t T ν) :=
    Multiset.map_congr rfl fun ν hν => by
      obtain ⟨h1, l, h2⟩ := hR ν hν
      simp only [Function.comp, normHom_apply]
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_neg, hx, h1, max_zpow_p]
      rw [norm_neg, hx, h1, h2]
      exact fun e => hj l (zpow_right_injective₀ (by have := one_lt_p (p := p); positivity)
        (one_lt_p (p := p)).ne' e)
  rw [e2, prod_zpow_p] at e1
  have e3 : ∏ l, max ‖x‖ ‖t l‖ = (p : ℝ) ^ ∑ l, max j (T l) := by
    rw [show (∏ l, max ‖x‖ ‖t l‖) = ∏ l, (p : ℝ) ^ max j (T l) from
      Finset.prod_congr rfl fun l _ => by rw [hx, hT, max_zpow_p]]
    exact prod_zpow_p Finset.univ.val _
  rw [e3] at e1
  exact (zpow_right_injective₀ (by have := one_lt_p (p := p); positivity) (one_lt_p (p := p)).ne' e1).symm

theorem root_count (B : Matrix ι ι ℂ_[p]) (hB1 : ∀ k, ‖B k k‖ = 1) (hB2 : ∀ k l, k ≠ l → ‖B k l‖ < 1)
    (t : ι → ℂ_[p]) (ht : ∀ l, t l ≠ 0) (T : ι → ℤ) (hT : ∀ l, ‖t l‖ = (p : ℝ) ^ T l)
    (hgap : ∀ l l', l ≠ l' → 3 ≤ |T l - T l'|) (l0 : ι) :
    (B * diagonal t).charpoly.roots.countP (fun ν => ‖ν‖ = ‖t l0‖) = 1 := by
  set R := (B * diagonal t).charpoly.roots
  set s := T l0
  have hj : ∀ d : ℤ, d ≠ 0 → |d| ≤ 2 → ∀ l, s + d ≠ T l := fun d hd hd2 l e => by
    by_cases hl : l = l0
    · subst hl; exact hd (by omega)
    · have := hgap l l0 hl
      rw [← e, show s + d - T l0 = d by simp [s]] at this
      omega
  have S := fun d hd hd2 => sum_max B hB1 hB2 t ht T hT (s + d) (hj d hd hd2)
  have key : (R.map fun ν => if |eClass t T ν - s| ≤ 1 then (1 : ℤ) else 0).sum =
      ∑ l, if |T l - s| ≤ 1 then (1 : ℤ) else 0 := by
    simp only [← h_comb s]
    rw [Multiset.sum_map_add, Multiset.sum_map_sub, Multiset.sum_map_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, S 2 (by norm_num) (by norm_num), S 1 (by norm_num) (by norm_num),
      show s - 1 = s + (-1) by ring, show s - 2 = s + (-2) by ring, S (-1) (by norm_num) (by norm_num),
      S (-2) (by norm_num) (by norm_num)]
  rw [sum_ite_countP, Finset.sum_eq_single l0 (fun l _ hl => by
      rw [if_neg]; have := hgap l l0 hl; simp only [s]; omega) (by simp), if_pos (by simp [s])] at key
  have hm : (B * diagonal t).charpoly.Monic := charpoly_monic _
  have hinj : ∀ l, ‖t l‖ = ‖t l0‖ → l = l0 := fun l e => by
    by_contra hl
    have h3 := hgap l l0 hl
    rw [hT, hT] at e
    have e' := zpow_right_injective₀ (by have := one_lt_p (p := p); positivity) (one_lt_p (p := p)).ne' e
    rw [e', sub_self, abs_zero] at h3
    omega
  have : R.countP (fun ν => |eClass t T ν - s| ≤ 1) = R.countP (fun ν => ‖ν‖ = ‖t l0‖) := by
    refine Multiset.countP_congr rfl fun ν hν => propext ?_
    have h : ∃ l, ‖ν‖ = ‖t l‖ := SemistableCompatibility.NonarchimedeanGershgorin.gershgorin_exists_norm_root_eq_norm_diagonal B hB1 hB2 t ht ν ((mem_roots hm.ne_zero).1 hν)
    simp only [eClass, dif_pos h]
    have hc := h.choose_spec
    constructor
    · intro hle
      by_cases e : h.choose = l0
      · rw [hc, e]
      · have := hgap _ _ e; simp only [s] at hle; omega
    · intro e
      rw [hinj _ (hc.symm.trans e)]
      simp [s]
  rw [← this]
  exact_mod_cast key

end
end SemistableCompatibility.PadicNormRootCount
end
section

open Matrix Polynomial SemistableCompatibility.PadicNormRootCount

namespace SemistableCompatibility.NearIdentityEigenvalueSeparation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

def Near (B : Matrix ι ι ℂ_[p]) : Prop := (∀ k, ‖B k k‖ = 1) ∧ ∀ k l, k ≠ l → ‖B k l‖ < 1

theorem uniq (B : Matrix ι ι ℂ_[p]) (hB : Near B) (t : ι → ℂ_[p]) (ht : ∀ l, t l ≠ 0) (T : ι → ℤ)
    (hT : ∀ l, ‖t l‖ = (p : ℝ) ^ T l) (hgap : ∀ l l', l ≠ l' → 3 ≤ |T l - T l'|) (ν ν' : ℂ_[p])
    (h : (B * diagonal t).charpoly.IsRoot ν) (h' : (B * diagonal t).charpoly.IsRoot ν') (e : ‖ν‖ = ‖ν'‖) :
    ν = ν' := by
  classical
  obtain ⟨l, hl⟩ := SemistableCompatibility.NonarchimedeanGershgorin.gershgorin_exists_norm_root_eq_norm_diagonal B hB.1 hB.2 t ht ν h
  have hc := root_count B hB.1 hB.2 t ht T hT hgap l
  rw [Multiset.countP_eq_card_filter, Multiset.card_eq_one] at hc
  obtain ⟨a, ha⟩ := hc
  have hm := (charpoly_monic (B * diagonal t)).ne_zero
  have m1 : ν ∈ (B * diagonal t).charpoly.roots.filter (fun ν => ‖ν‖ = ‖t l‖) :=
    Multiset.mem_filter.2 ⟨(mem_roots hm).2 h, hl⟩
  have m2 : ν' ∈ (B * diagonal t).charpoly.roots.filter (fun ν => ‖ν‖ = ‖t l‖) :=
    Multiset.mem_filter.2 ⟨(mem_roots hm).2 h', e ▸ hl⟩
  rw [ha, Multiset.mem_singleton] at m1 m2
  rw [m1, m2]

theorem mult_le (B : Matrix ι ι ℂ_[p]) (hB : Near B) (t : ι → ℂ_[p]) (ht : ∀ l, t l ≠ 0) (T : ι → ℤ)
    (hT : ∀ l, ‖t l‖ = (p : ℝ) ^ T l) (hgap : ∀ l l', l ≠ l' → 3 ≤ |T l - T l'|) (ν : ℂ_[p]) :
    (B * diagonal t).charpoly.rootMultiplicity ν ≤ 1 := by
  classical
  by_cases h : (B * diagonal t).charpoly.IsRoot ν
  · obtain ⟨l, hl⟩ := SemistableCompatibility.NonarchimedeanGershgorin.gershgorin_exists_norm_root_eq_norm_diagonal B hB.1 hB.2 t ht ν h
    have hc := root_count B hB.1 hB.2 t ht T hT hgap l
    rw [← count_roots, Multiset.count_eq_card_filter_eq, ← hc, Multiset.countP_eq_card_filter]
    exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun a ha => by rw [← ha, hl])
  · rw [rootMultiplicity_eq_zero h]; exact zero_le_one

theorem p_pos : (0 : ℝ) < p := by
  have := (Fact.out : p.Prime).pos
  exact_mod_cast this

theorem norm_prime_pow_zpow (N : ℕ) (j : ℤ) : ‖((p : ℂ_[p]) ^ N) ^ j‖ = (p : ℝ) ^ (-(N : ℤ) * j) := by
  rw [norm_zpow, norm_pow, norm_prime_padicComplex₁₆, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, ← _root_.zpow_mul]

theorem res_ok (B : Matrix ι ι ℂ_[p]) (hB : Near B) (w : ι → ℤ) (hw : Function.Injective w) (N : ℕ)
    (hN : 3 ≤ N) (c : ℂ_[p]) (k : ℤ) (hpair : ∀ l l', l ≠ l' → w l + k ≠ w l')
    (hcN : ‖c‖ < (p : ℝ) ^ (N : ℤ) ∧ (p : ℝ) ^ (-(N : ℤ)) < ‖c‖) (hc1 : c ≠ 1) (ν ν' : ℂ_[p])
    (h : (B * diagonal fun l => ((p : ℂ_[p]) ^ N) ^ (-w l)).charpoly.IsRoot ν)
    (h' : (B * diagonal fun l => ((p : ℂ_[p]) ^ N) ^ (-w l)).charpoly.IsRoot ν') :
    ν ≠ c * ((p : ℂ_[p]) ^ N) ^ k * ν' := by
  set z : ℂ_[p] := (p : ℂ_[p]) ^ N
  have hP := one_lt_p (p := p)
  have hP0 : (0 : ℝ) < p := p_pos
  have hz : z ≠ 0 := pow_ne_zero _ (by rw [← norm_ne_zero_iff, norm_prime_padicComplex₁₆]; positivity)
  have ht : ∀ l, z ^ (-w l) ≠ 0 := fun l => zpow_ne_zero _ hz
  have hT : ∀ l, ‖z ^ (-w l)‖ = (p : ℝ) ^ ((N : ℤ) * w l) := fun l => by rw [norm_prime_pow_zpow]; ring_nf
  have hgap : ∀ l l', l ≠ l' → 3 ≤ |(N : ℤ) * w l - (N : ℤ) * w l'| := fun l l' hl => by
    have h1 : w l ≠ w l' := fun e => hl (hw e)
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    have : (1 : ℤ) ≤ |w l - w l'| := Int.one_le_abs (sub_ne_zero.2 h1)
    nlinarith
  obtain ⟨l, hl⟩ := SemistableCompatibility.NonarchimedeanGershgorin.gershgorin_exists_norm_root_eq_norm_diagonal B hB.1 hB.2 _ ht ν h
  obtain ⟨l', hl'⟩ := SemistableCompatibility.NonarchimedeanGershgorin.gershgorin_exists_norm_root_eq_norm_diagonal B hB.1 hB.2 _ ht ν' h'
  intro e
  have hn := congrArg norm e
  rw [norm_mul, norm_mul, norm_prime_pow_zpow, hl, hl', hT, hT] at hn
  have hc : ‖c‖ = (p : ℝ) ^ ((N : ℤ) * (w l + k - w l')) := by
    rw [show (N : ℤ) * (w l + k - w l') = (N : ℤ) * w l - (-(N : ℤ) * k) - (N : ℤ) * w l' by ring,
      zpow_sub₀ hP0.ne', zpow_sub₀ hP0.ne', hn]
    field_simp
  by_cases hd : w l + k - w l' = 0
  · have hll : l = l' := by
      by_contra hne; exact hpair l l' hne (by omega)
    subst hll
    have hk : k = 0 := by omega
    have hνν := SemistableCompatibility.NearIdentityEigenvalueSeparation.uniq B hB _ ht (fun l => (N : ℤ) * w l) hT hgap ν ν' h h' (by rw [hl, hl'])
    subst hνν hk
    have hν0 : ν ≠ 0 := by rw [← norm_ne_zero_iff, hl, hT]; positivity
    rw [zpow_zero, mul_one] at e
    exact hc1 (by
      have := congrArg (· * ν⁻¹) e
      simp only [mul_assoc, mul_inv_cancel₀ hν0, mul_one] at this
      exact this.symm)
  · rcases lt_or_gt_of_ne hd with hlt | hgt
    · have : (p : ℝ) ^ ((N : ℤ) * (w l + k - w l')) ≤ (p : ℝ) ^ (-(N : ℤ)) :=
        zpow_le_zpow_right₀ hP.le (by nlinarith)
      linarith [hcN.2]
    · have : (p : ℝ) ^ (N : ℤ) ≤ (p : ℝ) ^ ((N : ℤ) * (w l + k - w l')) :=
        zpow_le_zpow_right₀ hP.le (by nlinarith)
      linarith [hcN.1]

end
end SemistableCompatibility.NearIdentityEigenvalueSeparation
end
section

open Matrix Polynomial

namespace SemistableCompatibility.ResultantDiscriminantPolynomials
noncomputable section
variable {m : Type*} [Fintype m] [DecidableEq m]

def resP {R : Type*} [CommRing R] (α β : R) (M : Matrix m m R) : R := (aeval (α • M) (β • M).charpoly).det
def charpolyDerivativeDet {R : Type*} [CommRing R] (M : Matrix m m R) : R := (aeval M (derivative M.charpoly)).det

theorem map_aeval_mat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix m m R) (q : R[X]) :
    (aeval M q).map φ = aeval (M.map φ) (q.map φ) := by
  change φ.mapMatrix _ = _
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext a i j
  simp [algebraMap_matrix_apply, apply_ite φ]

theorem map_resP {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (α β : R) (M : Matrix m m R) :
    φ (resP α β M) = resP (φ α) (φ β) (M.map φ) := by
  unfold resP
  have hsm : ∀ c, (c • M).map φ = φ c • M.map φ := fun c => by ext i j; simp
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_aeval_mat, ← charpoly_map, hsm, hsm]

theorem map_charpolyDerivativeDet {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix m m R) :
    φ (charpolyDerivativeDet M) = charpolyDerivativeDet (M.map φ) := by
  unfold charpolyDerivativeDet
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_aeval_mat, charpoly_map, derivative_map]

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem det_aeval_eq_zero (N : Matrix m m K) (q : K[X]) :
    (aeval N q).det = 0 ↔ ∃ ν, N.charpoly.IsRoot ν ∧ q.IsRoot ν := by
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [IsRoot.def]
  · have hne := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K N
    rw [← not_iff_not, ← Ne, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← not_not (a := IsUnit _),
      ← spectrum.zero_mem_iff K, spectrum.map_polynomial_aeval_of_nonempty N q hne]
    simp only [Set.mem_image, not_exists, not_and, mem_spectrum_iff_isRoot_charpoly, IsRoot.def]

omit [IsAlgClosed K] in
theorem root_smul (c : K) (hc : c ≠ 0) (M : Matrix m m K) (μ : K) :
    (c • M).charpoly.IsRoot μ ↔ M.charpoly.IsRoot (c⁻¹ * μ) := by
  rw [IsRoot.def, IsRoot.def, eval_charpoly, eval_charpoly]
  have : scalar m μ - c • M = c • (scalar m (c⁻¹ * μ) - M) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, scalar_apply, diagonal_apply, smul_eq_mul]
    split_ifs
    · field_simp
    · ring
  rw [this, det_smul, mul_eq_zero]
  simp [hc]

theorem resP_eq_zero_iff (α β : K) (hα : α ≠ 0) (hβ : β ≠ 0) (M : Matrix m m K) :
    resP α β M = 0 ↔ ∃ ν ν', M.charpoly.IsRoot ν ∧ M.charpoly.IsRoot ν' ∧ α * ν = β * ν' := by
  unfold resP
  rw [det_aeval_eq_zero]
  constructor
  · rintro ⟨μ, h1, h2⟩
    rw [root_smul α hα] at h1
    rw [root_smul β hβ] at h2
    exact ⟨_, _, h1, h2, by field_simp⟩
  · rintro ⟨ν, ν', h1, h2, e⟩
    refine ⟨α * ν, ?_, ?_⟩
    · rw [root_smul α hα, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]; exact h1
    · rw [root_smul β hβ, e, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]; exact h2

theorem charpolyDerivativeDet_eq_zero_iff (M : Matrix m m K) :
    charpolyDerivativeDet M = 0 ↔ ∃ ν, 1 < M.charpoly.rootMultiplicity ν := by
  unfold charpolyDerivativeDet
  rw [det_aeval_eq_zero]
  simp only [one_lt_rootMultiplicity_iff_isRoot (charpoly_monic M).ne_zero]

end
end SemistableCompatibility.ResultantDiscriminantPolynomials
end
section

open Matrix MvPolynomial SemistableCompatibility.ResultantDiscriminantPolynomials SemistableCompatibility.HodgeTateCocharacterVanishing

namespace SemistableCompatibility.BlockResultantEvaluation
noncomputable section

def scalarBlockSum {R : Type*} [Zero R] {m : ℕ} (x : R) (M : Matrix (Fin m) (Fin m) R) : Matrix (Option (Fin m)) (Option (Fin m)) R :=
  fun a b => a.elim (b.elim x fun _ => 0) fun k => b.elim 0 fun l => M k l

section
variable {R : Type*} [CommRing R] {m : ℕ}

theorem blk_mul (x y : R) (M N : Matrix (Fin m) (Fin m) R) : scalarBlockSum x M * scalarBlockSum y N = scalarBlockSum (x * y) (M * N) := by
  ext a b
  rcases a with _ | k <;> rcases b with _ | l <;> simp [scalarBlockSum, Matrix.mul_apply, Fintype.sum_option]

theorem blk_one : scalarBlockSum (1 : R) (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext a b
  rcases a with _ | k <;> rcases b with _ | l <;> simp [scalarBlockSum, one_apply]

theorem blk_map {S : Type*} [CommRing S] (f : R →+* S) (x : R) (M : Matrix (Fin m) (Fin m) R) :
    (scalarBlockSum x M).map f = scalarBlockSum (f x) (M.map f) := by
  ext a b
  rcases a with _ | k <;> rcases b with _ | l <;> simp [scalarBlockSum]

theorem blk_diag (d : Option (Fin m) → R) : diagonal d = scalarBlockSum (d none) (diagonal fun l => d (some l)) := by
  ext a b
  rcases a with _ | k <;> rcases b with _ | l <;> simp [scalarBlockSum, diagonal_apply]

end

section
variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]

def ptGen (e : K) (M : Matrix ι ι K) : Option (ι × ι) → K := fun o => o.elim e fun q => M q.1 q.2

omit [Fintype ι] in
theorem ptVal_eq_ptGen {p : ℕ} [Fact p.Prime] (e : ℂ_[p]) (M : Matrix ι ι ℂ_[p]) : ptVal e M = ptGen e M := rfl

def substScaleLeftMul (c : K) (M0 : Matrix ι ι K) (f : MvPolynomial (Option (ι × ι)) K) : MvPolynomial (Option (ι × ι)) K :=
  bind₁ (fun o => o.elim (C c * X none) fun q => ∑ l, C (M0 q.1 l) * X (some (l, q.2))) f

theorem eval_substScaleLeftMul (c : K) (M0 M : Matrix ι ι K) (e : K) (f : MvPolynomial (Option (ι × ι)) K) :
    eval (ptGen e M) (substScaleLeftMul c M0 f) = eval (ptGen (c * e) (M0 * M)) f := by
  unfold substScaleLeftMul
  change eval₂Hom (RingHom.id _) _ _ = eval₂Hom (RingHom.id _) _ _
  rw [eval₂Hom_bind₁]
  congr 2
  funext o
  rcases o with _ | ⟨i, j⟩ <;> simp [ptGen, Matrix.mul_apply]

end

section
variable (K : Type*) [CommRing K] (m : ℕ)

def lowerBlockVariables : Matrix (Fin m) (Fin m) (MvPolynomial (Option (Option (Fin m) × Option (Fin m))) K) :=
  fun k l => X (some (some k, some l))
def genericResultantPolynomial (e₁ e₂ : ℕ) : MvPolynomial (Option (Option (Fin m) × Option (Fin m))) K :=
  resP (X none ^ e₁) (X none ^ e₂ * X (some (none, none))) (lowerBlockVariables K m)
def genericDiscriminantPolynomial : MvPolynomial (Option (Fin m × Fin m)) K := charpolyDerivativeDet (Matrix.of fun k l => X (some (k, l)))

variable {K m}

theorem eval_genericResultantPolynomial {L : Type*} [CommRing L] (φ : K →+* L) (e₁ e₂ : ℕ) (e x : L) (M : Matrix (Fin m) (Fin m) L) :
    eval₂Hom φ (ptGen e (scalarBlockSum x M)) (genericResultantPolynomial K m e₁ e₂) = resP (e ^ e₁) (e ^ e₂ * x) M := by
  unfold genericResultantPolynomial
  rw [map_resP]
  congr 1
  · simp [ptGen]
  · simp [ptGen, scalarBlockSum]
  · ext k l; simp [lowerBlockVariables, ptGen, scalarBlockSum]

theorem eval_genericDiscriminantPolynomial {L : Type*} [CommRing L] (φ : K →+* L) (e : L) (M : Matrix (Fin m) (Fin m) L) :
    eval₂Hom φ (ptGen e M) (genericDiscriminantPolynomial K m) = charpolyDerivativeDet M := by
  unfold genericDiscriminantPolynomial
  rw [map_charpolyDerivativeDet]
  congr 1
  ext k l; simp [ptGen]

end

end
end SemistableCompatibility.BlockResultantEvaluation
end
section

open Matrix MvPolynomial PadicHodge PadicHodge.G SemistableCompatibility.ResultantDiscriminantPolynomials SemistableCompatibility.HodgeTateCocharacterVanishing SemistableCompatibility.BlockResultantEvaluation SemistableCompatibility.NearIdentityEigenvalueSeparation

namespace SemistableCompatibility.DiscriminantConjugationCase
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem norm_prime_pow_zpow_neg_and_gap (w : Fin m → ℤ) (hw : Function.Injective w) (N : ℕ) (hN : 3 ≤ N) :
    (∀ l, ((p : ℂ_[p]) ^ N) ^ (-w l) ≠ 0) ∧
    (∀ l, ‖((p : ℂ_[p]) ^ N) ^ (-w l)‖ = (p : ℝ) ^ ((N : ℤ) * w l)) ∧
    ∀ l l', l ≠ l' → 3 ≤ |(N : ℤ) * w l - (N : ℤ) * w l'| := by
  have hP0 : (0 : ℝ) < p := p_pos
  have hz : (p : ℂ_[p]) ^ N ≠ 0 := pow_ne_zero _ (by rw [← norm_ne_zero_iff, SemistableCompatibility.PadicNormRootCount.norm_prime_padicComplex₁₆]; positivity)
  refine ⟨fun l => zpow_ne_zero _ hz, fun l => by rw [norm_prime_pow_zpow]; ring_nf, fun l l' hl => ?_⟩
  have h1 : w l ≠ w l' := fun e => hl (hw e)
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  have : (1 : ℤ) ≤ |w l - w l'| := Int.one_le_abs (sub_ne_zero.2 h1)
  nlinarith

theorem charpoly_conj (A A' M : Matrix (Fin m) (Fin m) ℂ_[p]) (hAA : A * A' = 1) :
    (A * M * A').charpoly = M.charpoly := by
  have h2 : A' * A = 1 := mul_eq_one_comm.1 hAA
  let Uu : (Matrix (Fin m) (Fin m) ℂ_[p])ˣ := ⟨A, A', hAA, h2⟩
  have := charpoly_units_conj Uu M
  rwa [show ((Uu : Matrix (Fin m) (Fin m) ℂ_[p]))⁻¹ = A' from Matrix.inv_eq_right_inv hAA] at this

theorem conj_form (A A' R0 D : Matrix (Fin m) (Fin m) ℂ_[p]) (hAA : A * A' = 1) :
    R0 * (A * D * A') = A * ((A' * R0 * A) * D) * A' := by
  simp only [← mul_assoc, hAA, one_mul]

theorem disc_case (R : Γ p → Matrix (Fin m) (Fin m) ℂ_[p]) (U' : Subgroup (Γ p)) (hU : IsOpen (U' : Set (Γ p)))
    (hmul : ∀ g ∈ U', ∀ h ∈ U', R (g * h) = R g * R h) (h1 : R 1 = 1)
    (hfix : ∀ s ∈ U', ∀ g ∈ U', (R g).map (σC s) = R g)
    (A A' : Matrix (Fin m) (Fin m) ℂ_[p]) (hAA : A * A' = 1) (w : Fin m → ℤ) (hw : Function.Injective w)
    (hA : ∀ s ∈ U', R s * A.map (σC s) * diagonal (fun l => eC s ^ w l) = A)
    (g₀ : Γ p) (hmul0 : ∀ u ∈ U', R (g₀ * u) = R g₀ * R u) (hB : Near (A' * R g₀ * A))
    (hbad : ∀ u ∈ U', charpolyDerivativeDet (R (g₀ * u)) = 0) : False := by
  set f := substScaleLeftMul (eC g₀) (R g₀) (genericDiscriminantPolynomial ℂ_[p] m)
  have hf : ∀ g ∈ U', eval (ptVal (eC g) (R g)) f = 0 := fun g hg => by
    rw [ptVal_eq_ptGen, eval_substScaleLeftMul, ← hmul0 g hg]
    change eval₂Hom (RingHom.id _) _ _ = 0
    rw [eval_genericDiscriminantPolynomial]
    exact hbad g hg
  obtain ⟨ht, hT, hgap⟩ := norm_prime_pow_zpow_neg_and_gap (p := p) w hw 3 le_rfl
  have hz : ((p : ℂ_[p]) ^ 3) ≠ 0 := pow_ne_zero _ (by rw [← norm_ne_zero_iff, SemistableCompatibility.PadicNormRootCount.norm_prime_padicComplex₁₆]; have := p_pos (p := p); positivity)
  have key := eval_cocharacter_point_eq_zero R U' hU hmul h1 hfix A A' hAA w hA f hf _ hz
  rw [ptVal_eq_ptGen, eval_substScaleLeftMul] at key
  change eval₂Hom (RingHom.id _) _ _ = 0 at key
  rw [eval_genericDiscriminantPolynomial, conj_form A A' _ _ hAA, charpolyDerivativeDet_eq_zero_iff, charpoly_conj A A' _ hAA] at key
  obtain ⟨ν, hν⟩ := key
  have := mult_le _ hB _ ht _ hT hgap ν
  omega

end
end SemistableCompatibility.DiscriminantConjugationCase
end
section

open Matrix MvPolynomial PadicHodge PadicHodge.G SemistableCompatibility.ResultantDiscriminantPolynomials SemistableCompatibility.HodgeTateCocharacterVanishing SemistableCompatibility.BlockResultantEvaluation SemistableCompatibility.NearIdentityEigenvalueSeparation SemistableCompatibility.DiscriminantConjugationCase

namespace SemistableCompatibility.ResultantAlgebraicCase
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem exists_N (c : ℂ_[p]) (hc : c ≠ 0) :
    ∃ N : ℕ, 3 ≤ N ∧ ‖c‖ < (p : ℝ) ^ (N : ℤ) ∧ (p : ℝ) ^ (-(N : ℤ)) < ‖c‖ := by
  have hP := SemistableCompatibility.PadicNormRootCount.one_lt_p (p := p)
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨n1, h1⟩ := pow_unbounded_of_one_lt ‖c‖ hP
  obtain ⟨n2, h2⟩ := pow_unbounded_of_one_lt ‖c‖⁻¹ hP
  refine ⟨max (max n1 n2) 3, le_max_right _ _, ?_, ?_⟩
  · rw [zpow_natCast]
    exact h1.trans_le (pow_le_pow_right₀ hP.le (le_max_of_le_left (le_max_left n1 n2)))
  · rw [_root_.zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) hc']
    exact h2.trans_le (pow_le_pow_right₀ hP.le (le_max_of_le_left (le_max_right n1 n2)))

theorem res_alg (e₀ z ψ₀ α α' : ℂ_[p]) (he0 : e₀ ≠ 0) (hz : z ≠ 0) (hαα : α * α' = 1) (e₁ e₂ : ℕ) (aψ : ℤ) :
    (e₀ * z) ^ e₁ * (e₀ ^ ((e₂ : ℤ) - e₁) * ψ₀ * z ^ ((e₂ : ℤ) - e₁ - aψ)) =
      (e₀ * z) ^ e₂ * (ψ₀ * (α * z ^ (-aψ) * α')) := by
  rw [show α * z ^ (-aψ) * α' = z ^ (-aψ) by rw [mul_comm α, mul_assoc, hαα, mul_one],
    zpow_sub₀ he0, zpow_sub₀ hz, zpow_sub₀ hz, _root_.zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast,
    zpow_natCast, mul_pow, mul_pow]
  field_simp

theorem res_case (ψ : Γ p → ℂ_[p]) (Cm : Γ p → Matrix (Fin m) (Fin m) ℂ_[p]) (U' : Subgroup (Γ p))
    (hU : IsOpen (U' : Set (Γ p)))
    (hψm : ∀ g ∈ U', ∀ h ∈ U', ψ (g * h) = ψ g * ψ h) (hCm : ∀ g ∈ U', ∀ h ∈ U', Cm (g * h) = Cm g * Cm h)
    (hψ1 : ψ 1 = 1) (hC1 : Cm 1 = 1)
    (hψf : ∀ s ∈ U', ∀ g ∈ U', σC s (ψ g) = ψ g) (hCf : ∀ s ∈ U', ∀ g ∈ U', (Cm g).map (σC s) = Cm g)
    (α α' : ℂ_[p]) (hαα : α * α' = 1) (A A' : Matrix (Fin m) (Fin m) ℂ_[p]) (hAA : A * A' = 1)
    (aψ : ℤ) (w : Fin m → ℤ)
    (hψA : ∀ s ∈ U', ψ s * σC s α * eC s ^ aψ = α)
    (hCA : ∀ s ∈ U', Cm s * A.map (σC s) * diagonal (fun l => eC s ^ w l) = A)
    (hw : Function.Injective w) (g₀ : Γ p) (hψ0 : ψ g₀ ≠ 0)
    (hψm0 : ∀ u ∈ U', ψ (g₀ * u) = ψ g₀ * ψ u) (hCm0 : ∀ u ∈ U', Cm (g₀ * u) = Cm g₀ * Cm u)
    (hB : Near (A' * Cm g₀ * A)) (e₁ e₂ : ℕ)
    (hpair : ∀ l l', l ≠ l' → w l + ((e₂ : ℤ) - e₁ - aψ) ≠ w l')
    (hc1 : eC g₀ ^ ((e₂ : ℤ) - e₁) * ψ g₀ ≠ 1)
    (hbad : ∀ u ∈ U', resP (eC (g₀ * u) ^ e₁) (eC (g₀ * u) ^ e₂ * ψ (g₀ * u)) (Cm (g₀ * u)) = 0) : False := by
  let R : Γ p → Matrix (Option (Fin m)) (Option (Fin m)) ℂ_[p] := fun g => scalarBlockSum (ψ g) (Cm g)
  let aR : Option (Fin m) → ℤ := fun o => o.elim aψ w
  have hmul : ∀ g ∈ U', ∀ h ∈ U', R (g * h) = R g * R h := fun g hg h hh => by
    simp only [R, blk_mul, hψm g hg h hh, hCm g hg h hh]
  have h1 : R 1 = 1 := by simp only [R, hψ1, hC1, blk_one]
  have hfix : ∀ s ∈ U', ∀ g ∈ U', (R g).map (σC s) = R g := fun s hs g hg => by
    simp only [R, blk_map, hψf s hs g hg, hCf s hs g hg]
  have hAA' : scalarBlockSum α A * scalarBlockSum α' A' = 1 := by rw [blk_mul, hαα, hAA, blk_one]
  have hA : ∀ s ∈ U', R s * (scalarBlockSum α A).map (σC s) * diagonal (fun o => eC s ^ aR o) = scalarBlockSum α A :=
    fun s hs => by
      rw [blk_map, blk_diag, blk_mul, blk_mul]
      simp only [aR, Option.elim]
      rw [hψA s hs, hCA s hs]
  set c := eC g₀ ^ ((e₂ : ℤ) - e₁) * ψ g₀ with hc
  have hc0 : c ≠ 0 := mul_ne_zero (zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g₀)) hψ0
  obtain ⟨N, hN3, hN⟩ := exists_N c hc0
  obtain ⟨ht, hT, hgap⟩ := norm_prime_pow_zpow_neg_and_gap (p := p) w hw N hN3
  set z : ℂ_[p] := (p : ℂ_[p]) ^ N
  have hz : z ≠ 0 := pow_ne_zero _ (by rw [← norm_ne_zero_iff, SemistableCompatibility.PadicNormRootCount.norm_prime_padicComplex₁₆]; have := p_pos (p := p); positivity)
  set f := substScaleLeftMul (eC g₀) (R g₀) (genericResultantPolynomial ℂ_[p] m e₁ e₂)
  have hf : ∀ g ∈ U', eval (ptVal (eC g) (R g)) f = 0 := fun g hg => by
    rw [ptVal_eq_ptGen, eval_substScaleLeftMul, ← eC_map_mul]
    change eval₂Hom (RingHom.id _) (ptGen _ (scalarBlockSum (ψ g₀) (Cm g₀) * scalarBlockSum (ψ g) (Cm g))) _ = 0
    rw [blk_mul, ← hψm0 g hg, ← hCm0 g hg, eval_genericResultantPolynomial]
    exact hbad g hg
  have key := eval_cocharacter_point_eq_zero R U' hU hmul h1 hfix (scalarBlockSum α A) (scalarBlockSum α' A') hAA' aR hA f hf z hz
  rw [ptVal_eq_ptGen, eval_substScaleLeftMul] at key
  change eval₂Hom (RingHom.id _) (ptGen _ (scalarBlockSum (ψ g₀) (Cm g₀) * _)) _ = 0 at key
  rw [blk_diag, blk_mul, blk_mul, blk_mul, eval_genericResultantPolynomial] at key
  simp only [aR, Option.elim] at key
  have he0 := cyclotomicCharacter_padicComplex_ne_zero g₀
  rw [resP_eq_zero_iff _ _ (pow_ne_zero _ (mul_ne_zero he0 hz))
      (mul_ne_zero (pow_ne_zero _ (mul_ne_zero he0 hz)) (mul_ne_zero hψ0 (by
        rw [mul_comm α, mul_assoc, hαα, mul_one]; exact zpow_ne_zero _ hz))),
    conj_form A A' _ _ hAA, charpoly_conj A A' _ hAA] at key
  obtain ⟨ν, ν', h, h', e⟩ := key
  refine res_ok _ hB w hw N hN3 c _ hpair hN hc1 ν ν' h h' ?_
  refine mul_left_cancel₀ (pow_ne_zero e₁ (mul_ne_zero he0 hz)) ?_
  show _ = _ * (c * z ^ ((e₂ : ℤ) - e₁ - aψ) * ν')
  rw [e, hc]
  linear_combination (-ν') * res_alg _ _ (ψ g₀) α α' he0 hz hαα e₁ e₂ aψ

end
end SemistableCompatibility.ResultantAlgebraicCase
end
section

open Topology

namespace SemistableCompatibility.CosetInClosedCover
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nbhd_sub (O : Set (PadicHodge.Γ p)) (hO : IsOpen O) (g₀ : PadicHodge.Γ p) (hg : g₀ ∈ O) :
    ∃ U' : Subgroup (PadicHodge.Γ p), IsOpen (U' : Set (PadicHodge.Γ p)) ∧ ∀ u ∈ U', g₀ * u ∈ O := by
  have h : (fun u => g₀ * u) ⁻¹' O ∈ 𝓝 (1 : PadicHodge.Γ p) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds hg)
  rw [krullTopology_mem_nhds_one_iff] at h
  obtain ⟨E, hE, hsub⟩ := h
  exact ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun u hu => hsub hu⟩

theorem cover {X κ : Type*} [TopologicalSpace X] (s : Finset κ) (Z : κ → Set X) (hZ : ∀ k, IsClosed (Z k)) :
    ∀ O : Set X, IsOpen O → O.Nonempty → O ⊆ ⋃ k ∈ s, Z k → ∃ k ∈ s, (O ∩ interior (Z k)).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => intro O _ hne hcov; obtain ⟨x, hx⟩ := hne; simpa using hcov hx
  | insert a s ha ih =>
    intro O hO hne hcov
    by_cases hsub : O ⊆ Z a
    · exact ⟨a, Finset.mem_insert_self _ _, hne.mono fun x hx => ⟨hx, interior_maximal hsub hO hx⟩⟩
    · obtain ⟨x, hxO, hxZ⟩ := Set.not_subset.1 hsub
      obtain ⟨k, hk, y, hy⟩ := ih (O ∩ (Z a)ᶜ) (hO.inter (hZ a).isOpen_compl) ⟨x, hxO, hxZ⟩ fun y hy => by
        have := hcov hy.1
        simp only [Finset.set_biUnion_insert, Set.mem_union] at this
        exact this.resolve_left hy.2
      exact ⟨k, Finset.mem_insert_of_mem hk, y, hy.1.1, hy.2⟩

theorem coset_of_cover {κ : Type*} (s : Finset κ) (Z : κ → Set (PadicHodge.Γ p)) (hZ : ∀ k, IsClosed (Z k))
    (U : Subgroup (PadicHodge.Γ p)) (hU : IsOpen (U : Set (PadicHodge.Γ p))) (hcov : (U : Set (PadicHodge.Γ p)) ⊆ ⋃ k ∈ s, Z k) :
    ∃ k ∈ s, ∃ g₀ ∈ U, ∃ U' : Subgroup (PadicHodge.Γ p), IsOpen (U' : Set (PadicHodge.Γ p)) ∧ U' ≤ U ∧
      ∀ u ∈ U', g₀ * u ∈ Z k := by
  obtain ⟨k, hk, g₀, hg₀, hint⟩ := cover s Z hZ _ hU ⟨1, U.one_mem⟩ hcov
  obtain ⟨U', o', h'⟩ := nbhd_sub (U ∩ interior (Z k)) (hU.inter isOpen_interior) g₀ ⟨hg₀, hint⟩
  refine ⟨k, hk, g₀, hg₀, U' ⊓ U, o'.inter hU, inf_le_right, fun u hu => interior_subset (h' u hu.1).2⟩

end
end SemistableCompatibility.CosetInClosedCover
end
section

open PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace PadicRootOfUnityTorsion
variable {p : ℕ} [Fact p.Prime]

theorem nrm_p_lt : ‖(p : Qp p)‖ < 1 := by
  have e : ((p : ℚ_[p]) : Qp p) = (p : Qp p) := map_natCast _ _
  rw [← e, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

theorem nrm_p_pos : 0 < ‖(p : Qp p)‖ :=
  norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem nrm_nat (n : ℕ) : ‖(n : Qp p)‖ = ‖(n : ℚ_[p])‖ := by
  have e : ((n : ℚ_[p]) : Qp p) = (n : Qp p) := map_natCast _ _
  rw [← e, PadicAlgCl.norm_extends]

theorem nrm_le_one {a : Qp p} {ε : ℝ} (hε : ε ≤ 1) (h : ‖a - 1‖ ≤ ε) : ‖a‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (a - 1) (1 : Qp p)
  rw [sub_add_cancel, norm_one] at this
  exact this.trans (max_le (h.trans hε) le_rfl)

theorem nrm_eq_one {a : Qp p} {ε : ℝ} (hε : ε < 1) (h : ‖a - 1‖ ≤ ε) : ‖a‖ = 1 := by
  refine le_antisymm (nrm_le_one hε.le h) ?_
  have := IsUltrametricDist.norm_add_le_max a (-(a - 1))
  rw [show a + -(a - 1) = 1 by ring, norm_one, norm_neg] at this
  rcases le_max_iff.1 this with h1 | h1
  · exact h1
  · exact absurd (h1.trans (h.trans hε.le)) (by linarith [h1, h.trans_lt hε])

theorem mul_close {a b : Qp p} {ε : ℝ} (hε : ε ≤ 1) (ha : ‖a - 1‖ ≤ ε) (hb : ‖b - 1‖ ≤ ε) : ‖a * b - 1‖ ≤ ε := by
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ha)
  rw [norm_mul]
  calc ‖a‖ * ‖b - 1‖ ≤ 1 * ε := mul_le_mul (nrm_le_one hε ha) hb (norm_nonneg _) zero_le_one
    _ = ε := one_mul ε

theorem pow_close {a : Qp p} {ε : ℝ} (hε : ε ≤ 1) (h0 : 0 ≤ ε) (ha : ‖a - 1‖ ≤ ε) (n : ℕ) : ‖a ^ n - 1‖ ≤ ε := by
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [pow_succ]; exact mul_close hε ih ha

theorem inv_close {a : Qp p} {ε : ℝ} (hε : ε < 1) (ha : ‖a - 1‖ ≤ ε) : ‖a⁻¹ - 1‖ ≤ ε := by
  have h1 := nrm_eq_one hε ha
  have a0 : a ≠ 0 := fun e => by rw [e, norm_zero] at h1; exact zero_ne_one h1
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv, h1, inv_one, mul_one]; exact ha
end PadicRootOfUnityTorsion
end SemistableCompatibility

namespace SemistableCompatibility
namespace PadicRootOfUnityTorsion
variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_sq_le_one : ‖(p : Qp p)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) nrm_p_lt.le

theorem norm_prime_sq_lt_norm_prime : ‖(p : Qp p)‖ ^ 2 < ‖(p : Qp p)‖ := by
  have h1 := nrm_p_lt (p := p); have h2 := nrm_p_pos (p := p); nlinarith

theorem geom_ne {z : Qp p} (hz : ‖z - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) {k : ℕ} (hk : ‖(p : Qp p)‖ ^ 2 < ‖(k : Qp p)‖) :
    ∑ i ∈ Finset.range k, z ^ i ≠ 0 := by
  intro h0
  have hs : ‖∑ i ∈ Finset.range k, (z ^ i - 1)‖ ≤ ‖(p : Qp p)‖ ^ 2 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun i _ => pow_close norm_prime_sq_le_one (by positivity) hz i
  rw [Finset.sum_sub_distrib, h0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub,
    norm_neg] at hs
  linarith

theorem root_one {z : Qp p} (hz : ‖z - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) {k : ℕ} (hk : ‖(p : Qp p)‖ ^ 2 < ‖(k : Qp p)‖)
    (h : z ^ k = 1) : z = 1 := by
  have := geom_sum_mul z k
  rw [h, sub_self] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (geom_ne hz hk))

theorem tors {z : Qp p} (hz : ‖z - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) : ∀ n, 0 < n → z ^ n = 1 → z = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn hzn
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have hp1 := (Fact.out : p.Prime).one_lt
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    refine ih m (by nlinarith) hm ?_
    have hy := pow_close norm_prime_sq_le_one (by positivity) hz m
    exact root_one hy norm_prime_sq_lt_norm_prime (by rw [← pow_mul, mul_comm]; exact hzn)
  · have hk : ‖(n : Qp p)‖ = 1 := by
      rw [nrm_nat, Padic.norm_natCast_eq_one_iff]; exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hd
    exact root_one hz (by rw [hk]; exact norm_prime_sq_lt_norm_prime.trans nrm_p_lt) hzn
end PadicRootOfUnityTorsion
end SemistableCompatibility
end
end
section

open PadicHodge Polynomial IntermediateField

noncomputable section
namespace SemistableCompatibility
namespace IrreducibleRadicalDegree
variable {p : ℕ} [Fact p.Prime]

theorem not_pow {r : ℕ} (hr : r.Prime) (b : ℚ_[p]) : b ^ r ≠ (p : ℚ_[p]) := by
  intro h
  have h1 := congrArg Padic.valuation h
  rw [Padic.valuation_pow, Padic.valuation_p] at h1
  have h2 : (r : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg r) h1
  exact hr.one_lt.ne' (by exact_mod_cast h2)

theorem irr {r : ℕ} (hr : r.Prime) : Irreducible (X ^ r - C (p : ℚ_[p])) :=
  X_pow_sub_C_irreducible_of_prime hr (not_pow hr)

theorem minpoly_eq {r : ℕ} (hr : r.Prime) {π : Qp p} (hπ : π ^ r = p) :
    minpoly ℚ_[p] π = X ^ r - C (p : ℚ_[p]) := by
  refine (minpoly.eq_of_irreducible_of_monic (irr hr) ?_ (monic_X_pow_sub_C _ hr.ne_zero)).symm
  simp [hπ]

theorem isInt (x : Qp p) : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x

theorem finrank_eq {r : ℕ} (hr : r.Prime) {π : Qp p} (hπ : π ^ r = p) :
    Module.finrank ℚ_[p] ℚ_[p]⟮π⟯ = r := by
  rw [adjoin.finrank (isInt π), minpoly_eq hr hπ, natDegree_X_pow_sub_C]

theorem deg_eq {r : ℕ} (hr : r.Prime) {π : Qp p} (hπ : π ^ r = p) {x : Qp p} (hx : x ∈ ℚ_[p]⟮π⟯)
    (hq : x ∉ Set.range (algebraMap ℚ_[p] (Qp p))) : (minpoly ℚ_[p] x).natDegree = r := by
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮π⟯ := adjoin.finiteDimensional (isInt π)
  have hle : ℚ_[p]⟮x⟯ ≤ ℚ_[p]⟮π⟯ := adjoin_simple_le_iff.2 hx
  have hd := finrank_dvd_of_le_right hle
  rw [finrank_eq hr hπ, adjoin.finrank (isInt x)] at hd
  rcases (Nat.dvd_prime hr).1 hd with h | h
  · exfalso; apply hq
    rw [← adjoin.finrank (isInt x), IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff, mem_bot] at h
    exact h
  · exact h

theorem closed_E (π : Qp p) : IsClosed ((ℚ_[p]⟮π⟯ : IntermediateField ℚ_[p] (Qp p)) : Set (Qp p)) := by
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮π⟯ := adjoin.finiteDimensional (isInt π)
  have : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule (ℚ_[p]⟮π⟯).toSubalgebra) := this
  exact Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule (ℚ_[p]⟮π⟯).toSubalgebra)
end IrreducibleRadicalDegree
end SemistableCompatibility
end
end
section

open PadicHodge Polynomial IntermediateField

noncomputable section
namespace SemistableCompatibility
namespace NormOneUnitNearOne
variable {p : ℕ} [Fact p.Prime]

theorem ex_tau {r : ℕ} (hr : r.Prime) {π : Qp p} (hπ : π ^ r = p) {μ : Qp p} (hμ : μ ^ r = 1) :
    ∃ σ : Γ p, σ π = μ * π := by
  refine minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic π) ?_
  rw [IrreducibleRadicalDegree.minpoly_eq hr hπ]
  simp [mul_pow, hμ, hπ]

theorem ex_zeta (r : ℕ) [NeZero r] : ∃ ζ : Qp p, IsPrimitiveRoot ζ r :=
  HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) r

theorem nrm_root {μ : Qp p} {r : ℕ} (hr : r ≠ 0) (h : μ ^ r = 1) : ‖μ‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hr).1 this

theorem nrm_pi {π : Qp p} {r : ℕ} (hr : r ≠ 0) (h : π ^ r = p) : ‖π‖ ≤ 1 := by
  have := congrArg norm h
  rw [norm_pow] at this
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hr).1 (this ▸ PadicRootOfUnityTorsion.nrm_p_lt.le)
end NormOneUnitNearOne
end SemistableCompatibility

namespace SemistableCompatibility
namespace NormOneUnitNearOne
variable {p : ℕ} [Fact p.Prime]

theorem p3_le : ‖(p : Qp p)‖ ^ 3 ≤ ‖(p : Qp p)‖ ^ 2 :=
  pow_le_pow_of_le_one (norm_nonneg _) PadicRootOfUnityTorsion.nrm_p_lt.le (by norm_num)

theorem p3_lt : ‖(p : Qp p)‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg _) PadicRootOfUnityTorsion.nrm_p_lt (by norm_num)

theorem near_mu {r : ℕ} (hr : r ≠ 0) {π μ : Qp p} (hπ : π ^ r = p) (hμ : μ ^ r = 1) :
    ‖(1 + (p : Qp p) ^ 3 * (μ * π)) - 1‖ ≤ ‖(p : Qp p)‖ ^ 3 := by
  rw [add_sub_cancel_left, norm_mul, norm_mul, norm_pow, nrm_root hr hμ, one_mul]
  calc ‖(p : Qp p)‖ ^ 3 * ‖π‖ ≤ ‖(p : Qp p)‖ ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left (nrm_pi hr hπ) (by positivity)
    _ = _ := mul_one _

theorem prod_u {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) {π ζ : Qp p} (hπ : π ^ r = p) (hζ : IsPrimitiveRoot ζ r) :
    ∏ μ ∈ nthRootsFinset r (1 : Qp p), (1 + (p : Qp p) ^ 3 * (μ * π)) = 1 + (p : Qp p) ^ (3 * r + 1) := by
  have h := hζ.pow_sub_pow_eq_prod_sub_mul (1 : Qp p) (-((p : Qp p) ^ 3 * π)) hr.pos
  have hodd : Odd r := hr.odd_of_ne_two (by omega)
  rw [hodd.neg_pow, mul_pow, hπ, one_pow, ← pow_mul, sub_neg_eq_add] at h
  rw [pow_succ (p : Qp p) (3 * r), h]
  exact Finset.prod_congr rfl fun μ _ => by ring
end NormOneUnitNearOne
end SemistableCompatibility

namespace SemistableCompatibility
namespace NormOneUnitNearOne
variable {p : ℕ} [Fact p.Prime]

theorem ex_w {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) {π : Qp p} (hπ : π ^ r = p) :
    ∃ (w : Qp p) (N : Qp p → Qp p), w ∈ ℚ_[p]⟮π⟯ ∧ w ≠ 1 ∧ ‖w - 1‖ ≤ ‖(p : Qp p)‖ ^ 3 ∧ Continuous N ∧
      (∀ a b, N (a * b) = N a * N b) ∧ N w = 1 ∧
      ∀ c : ℚ_[p], N (algebraMap ℚ_[p] (Qp p) c) = algebraMap ℚ_[p] (Qp p) c ^ r := by
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := ex_zeta (p := p) r
  have hS : ∀ μ ∈ nthRootsFinset r (1 : Qp p), μ ^ r = 1 := fun μ hμ =>
    (Polynomial.mem_nthRootsFinset hr.pos (1 : Qp p)).1 hμ
  choose! τ hτ using fun μ (hμ : μ ∈ nthRootsFinset r (1 : Qp p)) => ex_tau hr hπ (hS μ hμ)
  set u : Qp p := 1 + (p : Qp p) ^ 3 * π with hu_def
  set c : Qp p := 1 + (p : Qp p) ^ (3 * r + 1) with hc_def
  have hcq : c = algebraMap ℚ_[p] (Qp p) (1 + (p : ℚ_[p]) ^ (3 * r + 1)) := by simp [c]
  have hpi0 : π ≠ 0 := fun h => by
    rw [h, zero_pow hr.ne_zero] at hπ; exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hπ.symm
  have hu : ‖u - 1‖ ≤ ‖(p : Qp p)‖ ^ 3 := by
    have := near_mu hr.ne_zero hπ (one_pow r); rwa [one_mul] at this
  have hc1 : ‖c - 1‖ ≤ ‖(p : Qp p)‖ ^ 3 := by
    rw [hc_def, add_sub_cancel_left, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) PadicRootOfUnityTorsion.nrm_p_lt.le (by omega)
  have hc0 : c ≠ 0 := fun h => by
    have := PadicRootOfUnityTorsion.nrm_eq_one p3_lt hc1; rw [h, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ μ, τ μ c = c := fun μ => by rw [hcq]; exact AlgEquiv.commutes _ _
  have hτu : ∀ μ ∈ nthRootsFinset r (1 : Qp p), τ μ u = 1 + (p : Qp p) ^ 3 * (μ * π) := fun μ hμ => by
    rw [hu_def, map_add, map_one, map_mul, map_pow, map_natCast, hτ μ hμ]
  refine ⟨u ^ r * c⁻¹, fun z => ∏ μ ∈ nthRootsFinset r (1 : Qp p), τ μ z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpE : (p : Qp p) ∈ ℚ_[p]⟮π⟯ := IntermediateField.natCast_mem _ p
    have huE : u ∈ ℚ_[p]⟮π⟯ := add_mem (one_mem _) (mul_mem (pow_mem hpE 3) (mem_adjoin_simple_self ℚ_[p] π))
    exact mul_mem (pow_mem huE r) (inv_mem (add_mem (one_mem _) (pow_mem hpE _)))
  · intro hw
    have hur : u ^ r = c := (mul_inv_eq_one₀ hc0).1 hw
    have hz := hζ.mem_nthRootsFinset hr.pos
    have hur' : (τ ζ u) ^ r = c := by rw [← map_pow, hur, hfix]
    rw [hτu ζ hz] at hur'
    have hu0 : u ≠ 0 := fun h => by rw [h, zero_pow hr.ne_zero] at hur; exact hc0 hur.symm
    set v := (1 + (p : Qp p) ^ 3 * (ζ * π)) * u⁻¹
    have hv : ‖v - 1‖ ≤ ‖(p : Qp p)‖ ^ 2 :=
      (PadicRootOfUnityTorsion.mul_close p3_lt.le (near_mu hr.ne_zero hπ (hS ζ hz)) (PadicRootOfUnityTorsion.inv_close p3_lt hu)).trans p3_le
    have hvr : v ^ r = 1 := by rw [mul_pow, hur', inv_pow, hur, mul_inv_cancel₀ hc0]
    have hv1 := PadicRootOfUnityTorsion.tors hv r hr.pos hvr
    rw [mul_inv_eq_one₀ hu0, hu_def] at hv1
    have hp3 : (p : Qp p) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have : ζ * π = 1 * π := by
      rw [one_mul]; exact mul_left_cancel₀ hp3 (add_left_cancel hv1)
    exact hζ.ne_one hr.one_lt (mul_right_cancel₀ hpi0 this)
  · exact PadicRootOfUnityTorsion.mul_close p3_lt.le (PadicRootOfUnityTorsion.pow_close p3_lt.le (by positivity) hu r) (PadicRootOfUnityTorsion.inv_close p3_lt hc1)
  · exact continuous_finsetProd _ fun μ _ => (isometry_gal (τ μ)).continuous
  · intro a b; simp only [map_mul, Finset.prod_mul_distrib]
  · simp only [map_mul, map_pow, map_inv₀, hfix, Finset.prod_mul_distrib, Finset.prod_pow]
    rw [Finset.prod_congr rfl hτu, prod_u hr hr2 hπ hζ, ← hc_def, Finset.prod_const, hζ.card_nthRootsFinset,
      ← mul_pow, mul_inv_cancel₀ hc0, one_pow]
  · intro c'
    simp only [AlgEquiv.commutes, Finset.prod_const, hζ.card_nthRootsFinset]
end NormOneUnitNearOne
end SemistableCompatibility
end
end
section

open Polynomial PadicHodge Module

noncomputable section
namespace SemistableCompatibility.EigenvalueProductDegreeBound
variable {p : ℕ} [Fact p.Prime]

theorem deg_one (F : IntermediateField ℚ_[p] (Qp p)) {N : ℕ} (A : Matrix (Fin N) (Fin N) (Qp p))
    (hA : ∀ i j, A i j ∈ F) {x : Qp p} (hx : A.charpoly.IsRoot x) :
    IsIntegral F x ∧ (minpoly F x).natDegree ≤ N := by
  let A' : Matrix (Fin N) (Fin N) F := fun i j => ⟨A i j, hA i j⟩
  have e : A = A'.map (algebraMap F (Qp p)) := by ext; rfl
  have hr : aeval x A'.charpoly = 0 := by
    rw [aeval_def, ← eval_map, ← Matrix.charpoly_map, ← e]; exact hx
  have hm := Matrix.charpoly_monic A'
  have hi : IsIntegral F x := ⟨A'.charpoly, hm, by rwa [aeval_def] at hr⟩
  refine ⟨hi, ?_⟩
  have := minpoly.min F x hm hr
  rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin] at this
  exact natDegree_le_of_degree_le this

theorem step (F : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] F] {y : Qp p} (hy : IsIntegral F y)
    {N : ℕ} (hd : (minpoly F y).natDegree ≤ N) :
    ∃ K : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] K ∧ finrank ℚ_[p] K ≤ finrank ℚ_[p] F * N ∧
      (∀ z ∈ F, z ∈ K) ∧ y ∈ K := by
  let K0 := IntermediateField.adjoin F {y}
  have f1 : FiniteDimensional F K0 := IntermediateField.adjoin.finiteDimensional hy
  have f2 : FiniteDimensional ℚ_[p] K0 := Module.Finite.trans F K0
  have r1 : finrank F K0 = (minpoly F y).natDegree := IntermediateField.adjoin.finrank hy
  have r2 := Module.finrank_mul_finrank ℚ_[p] F K0
  refine ⟨K0.restrictScalars ℚ_[p], f2, ?_, fun z hz => ?_, IntermediateField.mem_adjoin_simple_self F y⟩
  · change finrank ℚ_[p] K0 ≤ _
    rw [← r2, r1]
    exact Nat.mul_le_mul_left _ hd
  · exact IntermediateField.algebraMap_mem K0 (⟨z, hz⟩ : F)

theorem deg_mul (E₁ : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E₁] {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) (Qp p)) (hA : ∀ i j, A i j ∈ E₁) (hB : ∀ i j, B i j ∈ E₁) {x y : Qp p}
    (hx : A.charpoly.IsRoot x) (hy : B.charpoly.IsRoot y) :
    (minpoly ℚ_[p] (x * y)).natDegree ≤ N ^ 2 * finrank ℚ_[p] E₁ := by
  obtain ⟨i1, d1⟩ := deg_one E₁ A hA hx
  obtain ⟨K1, f1, k1, s1, x1⟩ := step E₁ i1 d1
  obtain ⟨i2, d2⟩ := deg_one K1 B (fun i j => s1 _ (hB i j)) hy
  obtain ⟨K2, f2, k2, s2, y2⟩ := step K1 i2 d2
  have hm : x * y ∈ K2 := K2.mul_mem (s2 _ x1) y2
  have := minpoly.natDegree_le (A := ℚ_[p]) (⟨x * y, hm⟩ : K2)
  rw [IntermediateField.minpoly_eq] at this
  refine this.trans (k2.trans ?_)
  calc finrank ℚ_[p] K1 * N ≤ finrank ℚ_[p] E₁ * N * N := Nat.mul_le_mul_right _ k1
    _ = N ^ 2 * finrank ℚ_[p] E₁ := by ring

end SemistableCompatibility.EigenvalueProductDegreeBound

end
end
section

open PadicHodge

namespace SemistableCompatibility
namespace GaloisActionNearOne
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_lt_one : ‖(p : Qp p)‖ < 1 := by
  rw [norm_natCast_padicAlgClosure, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem norm_p_pos : 0 < ‖(p : Qp p)‖ := by
  rw [norm_natCast_padicAlgClosure, Padic.norm_p]
  have := (Fact.out : p.Prime).pos
  positivity

theorem norm_p_sq_lt : ‖(p : Qp p)‖ ^ 2 < ‖(p : Qp p)‖ := by
  rw [sq]; exact mul_lt_of_lt_one_left norm_p_pos norm_p_lt_one

theorem norm_p_sq_le_one : ‖(p : Qp p)‖ ^ 2 ≤ 1 :=
  pow_le_one₀ norm_p_pos.le norm_p_lt_one.le

theorem norm_prime_ge {r : ℕ} (hr : r.Prime) : ‖(p : Qp p)‖ ≤ ‖(r : Qp p)‖ := by
  by_cases h : p ∣ r
  · have e : r = p := ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hr).1 h).symm
    subst e; exact le_rfl
  · have h1 : 1 ≤ ‖(r : ℚ_[p])‖ := not_lt.1 (mt Padic.norm_natCast_lt_one_iff.1 h)
    rw [← norm_natCast_padicAlgClosure] at h1
    exact norm_p_lt_one.le.trans h1

theorem norm_le_one_of {x : Qp p} (hx : ‖x - 1‖ ≤ 1) : ‖x‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (x - 1) 1
  rw [sub_add_cancel, norm_one] at this
  exact this.trans (max_le hx le_rfl)

theorem norm_eq_one_of {x : Qp p} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  refine le_antisymm (norm_le_one_of hx.le) ?_
  have := IsUltrametricDist.norm_add_le_max (1 - x) x
  rw [sub_add_cancel, norm_one, norm_sub_rev] at this
  rcases le_max_iff.1 this with h | h
  · exact absurd h (not_le.2 hx)
  · exact h

theorem pow_near {x : Qp p} (hx : ‖x - 1‖ ≤ 1) (k : ℕ) : ‖x ^ k - 1‖ ≤ ‖x - 1‖ := by
  rw [norm_sub_rev, norm_sub_rev x]; exact norm_pow_sub_le (norm_le_one_of hx) k

theorem prime_root {ζ : Qp p} {r : ℕ} (hr : r.Prime) (h1 : ζ ^ r = 1) (hne : ζ ≠ 1)
    (hz : ‖ζ - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) : False := by
  have hle : ‖ζ - 1‖ ≤ 1 := hz.trans norm_p_sq_le_one
  have hs : ∑ i ∈ Finset.range r, ζ ^ i = 0 := by
    have := geom_sum_mul ζ r
    rw [h1, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have hr' : (r : Qp p) = ∑ i ∈ Finset.range r, (1 - ζ ^ i) := by
    rw [Finset.sum_sub_distrib, hs, sub_zero]; simp
  have : ‖(r : Qp p)‖ ≤ ‖ζ - 1‖ := by
    rw [hr']
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [norm_sub_rev]; exact pow_near hle i
  exact absurd ((norm_prime_ge hr).trans (this.trans hz)) (not_le.2 norm_p_sq_lt)

theorem eq_one_of_pow {x : Qp p} {n : ℕ} (hn : 0 < n) (hx : ‖x - 1‖ ≤ ‖(p : Qp p)‖ ^ 2)
    (h : x ^ n = 1) : x = 1 := by
  by_contra hne
  have hle : ‖x - 1‖ ≤ 1 := hx.trans norm_p_sq_le_one
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩
  have ho : orderOf x ≠ 1 := fun h' => hne (orderOf_eq_one_iff.1 h')
  obtain ⟨r, hr, m, hm⟩ := Nat.exists_prime_and_dvd ho
  have hpos := hfin.orderOf_pos
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm; omega
    · exact h0
  refine prime_root hr (ζ := x ^ m) ?_ ?_ ((pow_near hle m).trans hx)
  · rw [← pow_mul, mul_comm, ← hm, pow_orderOf_eq_one]
  · intro h1
    have h2 := orderOf_le_of_pow_eq_one hm0 h1
    have := hr.two_le
    rw [hm] at h2
    nlinarith

theorem fixed_all {y : Qp p} (h : ∀ g : Γ p, g y = y) :
    y ∈ Set.range (algebraMap ℚ_[p] (Qp p)) :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed y).2 h

theorem gal_near (g : Γ p) {x : Qp p} : ‖g x - x‖ ≤ ‖x - 1‖ := by
  have e : g x - x = g (x - 1) - (x - 1) := by rw [map_sub, map_one]; ring
  rw [e, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_gal]
  · rw [norm_neg]

end GaloisActionNearOne

open GaloisActionNearOne in
theorem powSt (p : ℕ) [Fact p.Prime] (x : PadicHodge.Qp p) (n : ℕ) (hn : 0 < n)
    (hx : ‖x - 1‖ ≤ ‖(p : PadicHodge.Qp p)‖ ^ 2) :
    (x ^ n = 1 → x = 1) ∧ (x ^ n ∈ Set.range (algebraMap ℚ_[p] (PadicHodge.Qp p)) →
      x ∈ Set.range (algebraMap ℚ_[p] (PadicHodge.Qp p))) := by
  refine ⟨eq_one_of_pow hn hx, fun ⟨a, ha⟩ => fixed_all fun g => ?_⟩
  have hlt : ‖x - 1‖ < 1 := hx.trans_lt (norm_p_sq_lt.trans norm_p_lt_one)
  have h1 : ‖x‖ = 1 := norm_eq_one_of hlt
  have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hxn : x ^ n ≠ 0 := pow_ne_zero _ hx0
  have hy : (g x * x⁻¹) ^ n = 1 := by
    rw [mul_pow, ← map_pow, ← ha, AlgEquiv.commutes, ha, inv_pow, mul_inv_cancel₀ hxn]
  have hyn : ‖g x * x⁻¹ - 1‖ ≤ ‖(p : Qp p)‖ ^ 2 := by
    have e : g x * x⁻¹ - 1 = (g x - x) * x⁻¹ := by field_simp
    rw [e, norm_mul, norm_inv, h1, inv_one, mul_one]
    exact (gal_near g).trans hx
  exact (mul_inv_eq_one₀ hx0).1 (eq_one_of_pow hn hyn hy)

theorem eig_near (p : ℕ) [Fact p.Prime] {N : ℕ} (M : Matrix (Fin N) (Fin N) (PadicHodge.Qp p)) {r : ℝ}
    (_hr : r < 1) (hM : ∀ i j, ‖(M - 1) i j‖ ≤ r) (μ : PadicHodge.Qp p) (hμ : M.charpoly.IsRoot μ) :
    ‖μ - 1‖ ≤ r := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨v, hv0, hv⟩ := hμ
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hv0
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) ⟨j0, Finset.mem_univ _⟩
  have hvi : 0 < ‖v i‖ := by
    refine lt_of_lt_of_le ?_ (hi j0 (Finset.mem_univ _))
    exact norm_pos_iff.2 hj0
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hM i i)
  have e : Matrix.mulVec (M - 1) v = (μ - 1) • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_smul, one_smul, ← hv]
    ext k
    simp [Matrix.scalar_apply]
  have key : ‖μ - 1‖ * ‖v i‖ ≤ r * ‖v i‖ := by
    have := congrFun e i
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← norm_mul, ← this, Matrix.mulVec, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hM i j) (hi j (Finset.mem_univ _)) (norm_nonneg _) hr0
  exact le_of_mul_le_mul_right key hvi
end SemistableCompatibility
end
