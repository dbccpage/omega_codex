import Mathlib
import Gln.ZilberPink.ModularEffective.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective

namespace PwP

open MvPolynomial KhovanskiiBound Filter Topology

noncomputable section

variable {ι : Type}

structure IsGradedFunctionFamily (V : ℕ → Submodule ℝ (Fn ι)) : Prop where
  one : ∀ d, (1 : Fn ι) ∈ V d
  mono : ∀ {d e : ℕ}, d ≤ e → V d ≤ V e
  mul : ∀ {d e : ℕ} {f g : Fn ι}, f ∈ V d → g ∈ V e → f * g ∈ V (d + e)

variable {V : ℕ → Submodule ℝ (Fn ι)}

theorem IsGradedFunctionFamily.const (hV : IsGradedFunctionFamily V) (d : ℕ) (c : ℝ) : (fun _ : ι → ℝ => c) ∈ V d := by
  convert (V d).smul_mem c (hV.one d) using 1
  funext x; simp

def HasReImIn (V : ℕ → Submodule ℝ (Fn ι)) (d : ℕ) (F : (ι → ℝ) → ℂ) : Prop :=
  (fun x => (F x).re) ∈ V d ∧ (fun x => (F x).im) ∈ V d

theorem HasReImIn.const (hV : IsGradedFunctionFamily V) (d : ℕ) (c : ℂ) : HasReImIn V d (fun _ => c) := ⟨hV.const d c.re, hV.const d c.im⟩

theorem HasReImIn.mono (hV : IsGradedFunctionFamily V) {d e : ℕ} (h : d ≤ e) {F : (ι → ℝ) → ℂ} (hF : HasReImIn V d F) : HasReImIn V e F :=
  ⟨hV.mono h hF.1, hV.mono h hF.2⟩

theorem HasReImIn.ofReal (hV : IsGradedFunctionFamily V) {d : ℕ} {f : Fn ι} (hf : f ∈ V d) : HasReImIn V d (fun x => (f x : ℂ)) := by
  refine ⟨?_, ?_⟩
  · exact hf
  · exact hV.const d 0

theorem HasReImIn.add {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : HasReImIn V d F) (hG : HasReImIn V d G) :
    HasReImIn V d (fun x => F x + G x) :=
  ⟨by convert (V d).add_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).add_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem HasReImIn.sub {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : HasReImIn V d F) (hG : HasReImIn V d G) :
    HasReImIn V d (fun x => F x - G x) :=
  ⟨by convert (V d).sub_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).sub_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem HasReImIn.mul (hV : IsGradedFunctionFamily V) {d e : ℕ} {F G : (ι → ℝ) → ℂ} (hF : HasReImIn V d F) (hG : HasReImIn V e G) :
    HasReImIn V (d + e) (fun x => F x * G x) :=
  ⟨by convert (V (d + e)).sub_mem (hV.mul hF.1 hG.1) (hV.mul hF.2 hG.2) using 1 <;> funext x <;> simp,
   by convert (V (d + e)).add_mem (hV.mul hF.1 hG.2) (hV.mul hF.2 hG.1) using 1 <;> funext x <;> simp⟩

theorem HasReImIn.sum {α : Type} (s : Finset α) {d : ℕ} (F : α → (ι → ℝ) → ℂ) (h : ∀ a ∈ s, HasReImIn V d (F a)) :
    HasReImIn V d (fun x => ∑ a ∈ s, F a x) :=
  ⟨by convert (V d).sum_mem (fun a ha => (h a ha).1) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.re_sum],
   by convert (V d).sum_mem (fun a ha => (h a ha).2) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.im_sum]⟩

theorem HasReImIn.prod (hV : IsGradedFunctionFamily V) {α : Type} [DecidableEq α] (s : Finset α) (dg : α → ℕ) (F : α → (ι → ℝ) → ℂ)
    (h : ∀ a ∈ s, HasReImIn V (dg a) (F a)) : HasReImIn V (∑ a ∈ s, dg a) (fun x => ∏ a ∈ s, F a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using HasReImIn.const hV 0 1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [Finset.prod_insert ha]
    exact HasReImIn.mul hV (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem HasReImIn.pow (hV : IsGradedFunctionFamily V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : HasReImIn V d F) (m : ℕ) :
    HasReImIn V (d * m) (fun x => F x ^ m) := by
  induction m with
  | zero => simpa using HasReImIn.const hV 0 1
  | succ m ih =>
    simp only [pow_succ]
    rw [Nat.mul_succ]
    exact HasReImIn.mul hV ih hF

theorem HasReImIn.nsq (hV : IsGradedFunctionFamily V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : HasReImIn V d F) :
    (fun x => Complex.normSq (F x)) ∈ V (2 * d) := by
  rw [two_mul]
  convert (V (d + d)).add_mem (hV.mul hF.1 hF.1) (hV.mul hF.2 hF.2) using 1
  funext x; simp [Complex.normSq_apply]

theorem HasReImIn.eval (hV : IsGradedFunctionFamily V) {n : ℕ} (J : (ι → ℝ) → Fin n → ℂ) (hJ : ∀ k, HasReImIn V 4 (fun x => J x k))
    (G : MvPolynomial (Fin n) ℂ) {δ : ℕ} (hG : G.totalDegree ≤ δ) :
    HasReImIn V (4 * δ) (fun x => MvPolynomial.eval (J x) G) := by
  have e : (fun x => MvPolynomial.eval (J x) G) = fun x => ∑ m ∈ G.support, G.coeff m * ∏ i, J x i ^ m i := by
    funext x; exact MvPolynomial.eval_eq' (J x) G
  rw [e]
  refine HasReImIn.sum _ _ fun m hm => ?_
  have h1 : HasReImIn V (0 + ∑ i, 4 * m i) (fun x => G.coeff m * ∏ i, J x i ^ m i) :=
    HasReImIn.mul hV (HasReImIn.const hV 0 _) (HasReImIn.prod hV Finset.univ (fun i => 4 * m i) (fun i x => J x i ^ m i)
      (fun i _ => HasReImIn.pow hV (hJ i) (m i)))
  refine HasReImIn.mono hV ?_ h1
  rw [zero_add, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left 4 (le_trans ?_ hG)
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

def moebiusRelationCoord {n : ℕ} (a : Fin n → Fin n) (z : Fin n → ℂ) (e : Fin n → Fin 2 → Fin 2 → ℝ) (i : Fin n) : ℂ :=
  (e i 0 0 : ℂ) * z (a i) + (e i 0 1 : ℂ) - z i * ((e i 1 0 : ℂ) * z (a i) + (e i 1 1 : ℂ))

def definingSumOfSquares {n : ℕ} (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ G ∈ Gs, Complex.normSq (MvPolynomial.eval j G) + ∑ i, Complex.normSq (moebiusRelationCoord a z e i)

theorem g_mem (hV : IsGradedFunctionFamily V) {n δ : ℕ} (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (hG : ∀ G ∈ Gs, G.totalDegree ≤ δ) (J Z : (ι → ℝ) → Fin n → ℂ) (E : (ι → ℝ) → Fin n → Fin 2 → Fin 2 → ℝ)
    (hJ : ∀ k, HasReImIn V 4 (fun x => J x k)) (hZ : ∀ k, HasReImIn V 1 (fun x => Z x k))
    (hE : ∀ i r s, (fun x => E x i r s) ∈ V 1) :
    (fun x => definingSumOfSquares Gs a (J x) (Z x) (E x)) ∈ V (8 * δ + 6) := by
  have h1 : ∀ G ∈ Gs, (fun x => Complex.normSq (MvPolynomial.eval (J x) G)) ∈ V (8 * δ + 6) := fun G hG' =>
    hV.mono (by omega) (HasReImIn.nsq hV (HasReImIn.eval hV J hJ G (hG G hG')))
  have h2 : ∀ i, (fun x => Complex.normSq (moebiusRelationCoord a (Z x) (E x) i)) ∈ V (8 * δ + 6) := fun i => by
    have c : ∀ r s, HasReImIn V 1 (fun x => (E x i r s : ℂ)) := fun r s => HasReImIn.ofReal hV (hE i r s)
    have t1 : HasReImIn V 3 (fun x => (E x i 0 0 : ℂ) * Z x (a i) + (E x i 0 1 : ℂ)) :=
      HasReImIn.mono hV (by norm_num) (HasReImIn.add (HasReImIn.mul hV (c 0 0) (hZ (a i))) (HasReImIn.mono hV (by norm_num) (c 0 1)))
    have t2 : HasReImIn V 3 (fun x => Z x i * ((E x i 1 0 : ℂ) * Z x (a i) + (E x i 1 1 : ℂ))) :=
      HasReImIn.mul hV (hZ i) (HasReImIn.add (HasReImIn.mul hV (c 1 0) (hZ (a i))) (HasReImIn.mono hV (by norm_num) (c 1 1)))
    exact hV.mono (by omega) (HasReImIn.nsq hV (HasReImIn.sub t1 t2))
  have h3 := (V (8 * δ + 6)).add_mem ((V (8 * δ + 6)).sum_mem h1) ((V (8 * δ + 6)).sum_mem (t := Finset.univ) fun i _ => h2 i)
  convert h3 using 1
  funext x; simp [definingSumOfSquares, Finset.sum_apply]


def PolynomialFunctionsLe (ι : Type) (d : ℕ) : Submodule ℝ (Fn ι) where
  carrier := {f | ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x F = f x}
  add_mem' := by
    rintro f g ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F + G, (totalDegree_add F G).trans (max_le hF hG), fun x => by simp [hF', hG']⟩
  zero_mem' := ⟨0, by simp, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hF'⟩
    refine ⟨C c * F, (totalDegree_mul _ _).trans (by simpa using hF), fun x => ?_⟩
    simp [hF']

theorem PolynomialFunctionsLe.gr : IsGradedFunctionFamily (PolynomialFunctionsLe ι) where
  one d := ⟨1, by simp, fun x => by simp⟩
  mono {d e} h := by
    rintro f ⟨F, hF, hF'⟩
    exact ⟨F, hF.trans h, hF'⟩
  mul {d e f g} := by
    rintro ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F * G, (totalDegree_mul F G).trans (add_le_add hF hG), fun x => by simp [hF', hG']⟩

theorem coord_mem [Fintype ι] [DecidableEq ι] (L : List (Fn ι)) (i : ι) : (fun x : ι → ℝ => x i) ∈ W L :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem W.gr [Fintype ι] [DecidableEq ι] (al : PfaffianCalculusFacts) (L : List (Fn ι)) : IsGradedFunctionFamily (fun d => W L ^ d) where
  one d := by
    have h1 : (1 : Fn ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))
    simpa using Submodule.pow_mem_pow (W L) h1 d
  mono {d e} h := (al.1 ι L 0 d).1 e h
  mul {d e f g} hf hg := by
    show f * g ∈ W L ^ (d + e)
    rw [pow_add]
    exact Submodule.mul_mem_mul hf hg

theorem tw_eq : ∀ k x : ℕ, ModularCurvesEffective.exponentialTower k x = KhovanskiiBound.tw k x
  | 0, x => rfl
  | k + 1, x => by simp only [ModularCurvesEffective.exponentialTower, KhovanskiiBound.tw, tw_eq k x]

abbrev PilaWilkieIndex (n : ℕ) : Type := (Fin n × Fin 2 × Fin 2) ⊕ (Fin n × Fin 2)

def c₁ {n : ℕ} (i : Fin n) : PilaWilkieIndex n := Sum.inr (i, 0)
def c₂ {n : ℕ} (i : Fin n) : PilaWilkieIndex n := Sum.inr (i, 1)

def Lam (n : ℕ) : Finset (PilaWilkieIndex n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

def complexCoordinates {n : ℕ} (x : PilaWilkieIndex n → ℝ) : Fin n → ℂ := fun i => ModularCurvesEffective.K.zOf c₁ c₂ x i

def MatrixEntries {n : ℕ} (x : PilaWilkieIndex n → ℝ) : Fin n → Fin 2 → Fin 2 → ℝ := fun i r s => x (Sum.inl (i, r, s))

def gF {n : ℕ} (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) : Fn (PilaWilkieIndex n) :=
  fun x => definingSumOfSquares Gs a (ZilberPinkModular.modularJTuple (complexCoordinates x)) (complexCoordinates x) (MatrixEntries x)

def pt {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) : PilaWilkieIndex n → ℝ :=
  Sum.elim (fun e => G e.1 e.2.1 e.2.2) (fun e => if e.2 = 0 then (w e.1).1 else (w e.1).2)

theorem c_inj (n : ℕ) : Function.Injective (Sum.elim (c₁ (n := n)) c₂) := by
  rintro (i | i) (j | j) h <;> simp [c₁, c₂, Fin.ext_iff] at h ⊢ <;> exact h

theorem mem_Lam {n : ℕ} (e : Fin n × Fin 2 × Fin 2) : (Sum.inl e : PilaWilkieIndex n) ∈ Lam n := by simp [Lam]

theorem not_mem_Lam {n : ℕ} (e : Fin n × Fin 2) : (Sum.inr e : PilaWilkieIndex n) ∉ Lam n := by simp [Lam]

theorem card_Lam (n : ℕ) : (Lam n).card = 4 * n := by
  rw [Lam, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

theorem card_pilaWilkieIndex (n : ℕ) : Fintype.card (PilaWilkieIndex n) = 6 * n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

theorem zz_eq_of_eq_off_Lam {n : ℕ} {x y : PilaWilkieIndex n → ℝ} (h : ∀ i, i ∉ Lam n → x i = y i) : complexCoordinates x = complexCoordinates y := by
  funext k
  simp only [complexCoordinates, ModularCurvesEffective.K.zOf]
  rw [h (c₁ k) (not_mem_Lam (k, 0)), h (c₂ k) (not_mem_Lam (k, 1))]

theorem zz_piecewise {n : ℕ} (x p : PilaWilkieIndex n → ℝ) : complexCoordinates ((Lam n).piecewise x p) = complexCoordinates p :=
  zz_eq_of_eq_off_Lam fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi

theorem EE_piecewise {n : ℕ} (x p : PilaWilkieIndex n → ℝ) : MatrixEntries ((Lam n).piecewise x p) = MatrixEntries x := by
  funext i r s
  exact Finset.piecewise_eq_of_mem _ _ _ (mem_Lam _)

theorem zz_pt_eq_zT {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) :
    complexCoordinates (pt G w) = fun i => ModularCurvesEffective.K.zT (w i).1 (w i).2 := by
  funext i
  simp [complexCoordinates, ModularCurvesEffective.K.zOf, pt, c₁, c₂]

theorem abs_re_zT_lt_one_and_lt_im_of (j5 : ModularCurvesEffective.K.J5) (t u : ℝ) : |(ModularCurvesEffective.K.zT t u).re| < 1 ∧ 3 / 4 < (ModularCurvesEffective.K.zT t u).im := by
  have h : ModularCurvesEffective.K.zT t u ∈ Set.range (fun p : ℝ × ℝ => ModularCurvesEffective.K.zT p.1 p.2) := ⟨(t, u), rfl⟩
  rw [j5.2.2.2] at h
  exact h

theorem jC_eq_modularCurves_jC₂ {w : ℂ} (hw : 0 < w.im) : ZilberPinkModular.modularJComplex w = ZilberPinkModularCurves.modularJComplex₂ w := by
  rw [ZilberPinkModular.modularJComplex, dif_pos hw, ZilberPinkModularCurves.modularJComplex₂, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem box_of {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : |z.re| < 1 ∧ 3 / 4 < z.im := by
  refine ⟨by linarith, ?_⟩
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h4 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  have h5 : z.re * z.re ≤ 1 / 4 := by
    have := abs_le.mp h1
    nlinarith [this.1, this.2]
  nlinarith

theorem zz_ne_of_notMem_Lam (j5 : ModularCurvesEffective.K.J5) {n : ℕ} {x y : PilaWilkieIndex n → ℝ} {i : PilaWilkieIndex n} (hi : i ∉ Lam n) (h : x i ≠ y i) :
    complexCoordinates x ≠ complexCoordinates y := by
  intro he
  rcases i with e | ⟨k, b⟩
  · exact hi (mem_Lam e)
  · have hk := congrFun he k
    simp only [complexCoordinates, ModularCurvesEffective.K.zOf] at hk
    have := @j5.2.2.1 (x (c₁ k), x (c₂ k)) (y (c₁ k), y (c₂ k)) hk
    simp only [Prod.mk.injEq] at this
    fin_cases b
    · exact h this.1
    · exact h this.2

theorem gG_eq_zero_iff {n : ℕ} (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) :
    definingSumOfSquares Gs a j z e = 0 ↔ (∀ G ∈ Gs, MvPolynomial.eval j G = 0) ∧ ∀ i, moebiusRelationCoord a z e i = 0 := by
  have hA : 0 ≤ ∑ G ∈ Gs, Complex.normSq (MvPolynomial.eval j G) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hB : 0 ≤ ∑ i, Complex.normSq (moebiusRelationCoord a z e i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [definingSumOfSquares, add_eq_zero_iff_of_nonneg hA hB, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp

theorem evalEval_map_ofRealHom (Hh : Polynomial (Polynomial ℝ)) (t y : ℝ) :
    (Hh.map (Polynomial.mapRingHom Complex.ofRealHom)).evalEval (t : ℂ) (y : ℂ) = ((Hh.evalEval t y : ℝ) : ℂ) := by
  simp only [Polynomial.evalEval]
  have h1 : (Polynomial.C (y : ℂ)) = Polynomial.mapRingHom Complex.ofRealHom (Polynomial.C y) := by simp
  rw [h1, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem map_ofRealHom_map_evalRingHom (Hh : Polynomial (Polynomial ℝ)) (t : ℝ) :
    (Hh.map (Polynomial.mapRingHom Complex.ofRealHom)).map (Polynomial.evalRingHom (t : ℂ)) =
      (Hh.map (Polynomial.evalRingHom t)).map Complex.ofRealHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem acc_of {n : ℕ} (j5 : ModularCurvesEffective.K.J5) (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (Cm : Finset (Fin n)) (q : PilaWilkieIndex n → ℝ)
    (hdet : ∀ i, 0 < MatrixEntries q i 0 0 * MatrixEntries q i 1 1 - MatrixEntries q i 0 1 * MatrixEntries q i 1 0)
    (hCm : ∀ i ∈ Cm, MatrixEntries q i 1 0 ≠ 0) (hw : ¬ IsConstantOverAlgebraicCurves (gF Gs a) (Lam n) q) : Acc Gs a Cm (complexCoordinates q) := by
  simp only [IsConstantOverAlgebraicCurves, not_forall, Filter.not_eventually] at hw
  obtain ⟨H, hH⟩ := hw
  have hev : ∀ᶠ x in 𝓝 q, ∀ i, 0 < MatrixEntries x i 0 0 * MatrixEntries x i 1 1 - MatrixEntries x i 0 1 * MatrixEntries x i 1 0 ∧
      (i ∈ Cm → MatrixEntries x i 1 0 ≠ 0) := by
    rw [Filter.eventually_all]
    intro i
    have hc1 : Continuous fun x : PilaWilkieIndex n → ℝ => MatrixEntries x i 0 0 * MatrixEntries x i 1 1 - MatrixEntries x i 0 1 * MatrixEntries x i 1 0 := by
      simp only [MatrixEntries]; fun_prop
    have hc2 : Continuous fun x : PilaWilkieIndex n → ℝ => MatrixEntries x i 1 0 := by
      simp only [MatrixEntries]; fun_prop
    refine (continuousAt_const.eventually_lt hc1.continuousAt (hdet i)).and ?_
    by_cases hi : i ∈ Cm
    · exact (hc2.continuousAt.eventually_ne (hCm i hi)).mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hi
  have hcont : Continuous (complexCoordinates : (PilaWilkieIndex n → ℝ) → Fin n → ℂ) := by
    refine continuous_pi fun k => ?_
    have h1 := j5.2.1
    have h2 : Continuous fun x : PilaWilkieIndex n → ℝ => (x (c₁ k), x (c₂ k)) := by fun_prop
    exact h1.comp h2
  have ht : Tendsto complexCoordinates (𝓝[{x | complexCoordinates x ≠ complexCoordinates q}] q) (𝓝[≠] complexCoordinates q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.tendsto q).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx => hx)
  refine ⟨fun i r s => (H (Sum.inl (i, r, s))).map (Polynomial.mapRingHom Complex.ofRealHom),
    ht.frequently (frequently_nhdsWithin_iff.mpr ((hH.and_eventually hev).mono ?_))⟩
  rintro x ⟨⟨hg0, ⟨t, ht'⟩, i, hi, hxi⟩, hx⟩
  obtain ⟨hG0, hR0⟩ := (gG_eq_zero_iff Gs a _ _ _).mp hg0
  refine ⟨⟨fun G hG => hG0 G hG, fun i => Matrix.of fun r s => ((MatrixEntries x i r s : ℝ) : ℂ), (t : ℂ), fun k => ?_⟩,
    zz_ne_of_notMem_Lam j5 hi hxi⟩
  refine ⟨?_, ?_, ?_, fun r s => ?_⟩
  · have hd : (Matrix.of fun r s => ((MatrixEntries x k r s : ℝ) : ℂ)).det =
        ((MatrixEntries x k 0 0 * MatrixEntries x k 1 1 - MatrixEntries x k 0 1 * MatrixEntries x k 1 0 : ℝ) : ℂ) := by
      simp [Matrix.det_fin_two]
    rw [hd]
    exact_mod_cast (hx k).1.ne'
  · have := hR0 k
    simp only [moebiusRelationCoord, sub_eq_zero] at this
    simpa [Matrix.of_apply] using this
  · intro hk
    simp only [Matrix.of_apply]
    exact_mod_cast (hx k).2 hk
  · obtain ⟨h1, h2⟩ := ht' (Sum.inl (k, r, s)) (mem_Lam _)
    refine ⟨?_, ?_⟩
    · rw [map_ofRealHom_map_evalRingHom]
      exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr h1
    · simp only [Matrix.of_apply, MatrixEntries]
      rw [evalEval_map_ofRealHom, h2, Complex.ofReal_zero]

theorem pw_of (al : KhovanskiiBound.PfaffianCalculusFacts) (j5 : ModularCurvesEffective.K.J5) (cw : EffectivePointCount) : PW := by
  intro n₀ h hh n hn δ Gs a Cm T Sg hGs hT hSg hcard
  by_contra hno
  push_neg at hno
  obtain ⟨K, hK⟩ := j5.1
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 8 * δ + h + 6 * n + 16 := ⟨_, rfl⟩
  have hS16 : 16 ≤ S := by omega
  have hSι : Fintype.card (PilaWilkieIndex n) ≤ S := by rw [card_pilaWilkieIndex]; omega
  obtain ⟨L, hok, hL⟩ := hK (PilaWilkieIndex n) (Fin n) c₁ c₂ S (c_inj n) hS16 hSι
  have hg : ∀ z : Fin n → ℂ, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ, z ∈ Sg →
      ((∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ ZilberPinkModular.MemModularRelationSet Gs a Cm g z) := by
    intro z
    by_cases hz : z ∈ Sg
    · obtain ⟨g, hg⟩ := hSg z hz
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose gm hgm using hg
  have hc : ∀ w : ℂ, ∃ tu : ℝ × ℝ, |w.re| < 1 → 3 / 4 < w.im → ModularCurvesEffective.K.zT tu.1 tu.2 = w := by
    intro w
    by_cases hw : |w.re| < 1 ∧ 3 / 4 < w.im
    · have hr : w ∈ Set.range (fun p : ℝ × ℝ => ModularCurvesEffective.K.zT p.1 p.2) := by rw [j5.2.2.2]; exact hw
      obtain ⟨tu, htu⟩ := hr
      exact ⟨tu, fun _ _ => htu⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose cz hcz using hc
  have hzz : ∀ z ∈ Sg, complexCoordinates (pt (gm z) fun i => cz (z i)) = z := by
    intro z hz
    rw [zz_pt_eq_zT]
    funext i
    have hb := (hgm z hz).2.2 i
    have bx := box_of hb.1 hb.2.1 hb.2.2.1
    exact hcz (z i) bx.1 bx.2
  set P : Finset (PilaWilkieIndex n → ℝ) := Sg.image fun z => pt (gm z) fun i => cz (z i) with hPdef
  have hinj : Set.InjOn (fun z => pt (gm z) fun i => cz (z i)) Sg := by
    intro z hz z' hz' he
    have := congrArg complexCoordinates he
    simp only at this
    rw [hzz z hz, hzz z' hz'] at this
    exact this
  have hP : P.card = Sg.card := Finset.card_image_of_injOn hinj
  have hgW : gF Gs a ∈ W L ^ S := by
    have hV := W.gr al L
    have hJ : ∀ k, HasReImIn (fun d => W L ^ d) 4 (fun x => ZilberPinkModular.modularJTuple (complexCoordinates x) k) := fun k => by
      have e : (fun x => ZilberPinkModular.modularJTuple (complexCoordinates x) k) = fun x => ZilberPinkModularCurves.modularJComplex₂ (ModularCurvesEffective.K.zOf c₁ c₂ x k) :=
        funext fun x => jC_eq_modularCurves_jC₂ (w := complexCoordinates x k) (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) (abs_re_zT_lt_one_and_lt_im_of j5 (x (c₁ k)) (x (c₂ k))).2)
      rw [e]
      exact ⟨(hL k).2.2.1, (hL k).2.2.2⟩
    have hZ : ∀ k, HasReImIn (fun d => W L ^ d) 1 (fun x => complexCoordinates x k) := fun k =>
      ⟨by show (fun x => (complexCoordinates x k).re) ∈ W L ^ 1; rw [pow_one]; exact (hL k).1,
       by show (fun x => (complexCoordinates x k).im) ∈ W L ^ 1; rw [pow_one]; exact (hL k).2.1⟩
    have hE : ∀ i r s, (fun x => MatrixEntries x i r s) ∈ (fun d => W L ^ d) 1 := fun i r s => by
      show (fun x => MatrixEntries x i r s) ∈ W L ^ 1
      rw [pow_one]
      exact coord_mem L (Sum.inl (i, r, s))
    exact hV.mono (by omega) (g_mem hV Gs a hGs (fun x => ZilberPinkModular.modularJTuple (complexCoordinates x)) complexCoordinates MatrixEntries hJ hZ hE)
  have hpoly : ∀ p : PilaWilkieIndex n → ℝ, ∃ F : MvPolynomial (PilaWilkieIndex n) ℝ, F.totalDegree ≤ S ∧
      ∀ x, MvPolynomial.eval x F = gF Gs a ((Lam n).piecewise x p) := by
    intro p
    have hV := PolynomialFunctionsLe.gr (ι := PilaWilkieIndex n)
    have hJ : ∀ k, HasReImIn (PolynomialFunctionsLe (PilaWilkieIndex n)) 4 (fun x => ZilberPinkModular.modularJTuple (complexCoordinates ((Lam n).piecewise x p)) k) := fun k => by
      simp only [zz_piecewise]
      exact HasReImIn.const hV 4 _
    have hZ : ∀ k, HasReImIn (PolynomialFunctionsLe (PilaWilkieIndex n)) 1 (fun x => complexCoordinates ((Lam n).piecewise x p) k) := fun k => by
      simp only [zz_piecewise]
      exact HasReImIn.const hV 1 _
    have hE : ∀ i r s, (fun x => MatrixEntries ((Lam n).piecewise x p) i r s) ∈ PolynomialFunctionsLe (PilaWilkieIndex n) 1 := fun i r s => by
      simp only [EE_piecewise]
      exact ⟨X (Sum.inl (i, r, s)), by simp, fun x => by simp [MatrixEntries]⟩
    obtain ⟨F, hF, hF'⟩ := g_mem hV Gs a hGs _ _ _ hJ hZ hE
    exact ⟨F, hF.trans (by omega), hF'⟩
  have hDat : Dat K S L (gF Gs a) (Lam n) T P := by
    refine ⟨hok, hgW, hT, hpoly, ?_⟩
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hz1 := hzz z hz
    refine ⟨?_, ?_, ?_⟩
    · show definingSumOfSquares Gs a _ _ _ = 0
      rw [gG_eq_zero_iff, hz1]
      refine ⟨(hgm z hz).2.1, fun i => ?_⟩
      have hr := (hgm z hz).2.2 i
      simp only [moebiusRelationCoord, MatrixEntries, pt, Sum.elim_inl, sub_eq_zero]
      exact hr.2.2.2.2.1
    · intro l hl
      rcases Finset.mem_map.mp hl with ⟨⟨i, r, s⟩, -, rfl⟩
      obtain ⟨⟨m, hm⟩, hle⟩ := (hgm z hz).1 i r s
      exact ⟨hle, m, hm⟩
    · intro p' hp'
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hp'
      refine ⟨fun _ => ?_, fun hoff => ?_⟩
      · by_contra hw
        refine hno z hz ?_
        have hd : ∀ i, 0 < MatrixEntries ((Lam n).piecewise (pt (gm z') fun i => cz (z' i)) (pt (gm z) fun i => cz (z i))) i 0 0 *
            MatrixEntries ((Lam n).piecewise (pt (gm z') fun i => cz (z' i)) (pt (gm z) fun i => cz (z i))) i 1 1 -
            MatrixEntries ((Lam n).piecewise (pt (gm z') fun i => cz (z' i)) (pt (gm z) fun i => cz (z i))) i 0 1 *
            MatrixEntries ((Lam n).piecewise (pt (gm z') fun i => cz (z' i)) (pt (gm z) fun i => cz (z i))) i 1 0 := by
          intro i
          rw [EE_piecewise]
          have hr := (hgm z' hz').2.2 i
          have := hr.2.2.2.1
          rw [Matrix.det_fin_two] at this
          exact this
        have hc : ∀ i ∈ Cm, MatrixEntries ((Lam n).piecewise (pt (gm z') fun i => cz (z' i)) (pt (gm z) fun i => cz (z i))) i 1 0 ≠ 0 := by
          intro i hi
          rw [EE_piecewise]
          exact ((hgm z' hz').2.2 i).2.2.2.2.2 hi |>.2
        have := acc_of j5 Gs a Cm _ hd hc hw
        rwa [zz_piecewise, hz1] at this
      · have e : z = z' := hz1.symm.trans ((zz_eq_of_eq_off_Lam hoff).trans (hzz z' hz'))
        subst e
        rfl
  have hcnt := cw 8 K (PilaWilkieIndex n) S L (gF Gs a) (Lam n) T P hDat
  rw [hP, card_Lam] at hcnt
  have htw' : KhovanskiiBound.tw (4 * n + 8 + 11) S ≤ nu n₀ h δ := by
    have e : nu n₀ h δ = KhovanskiiBound.tw (4 * n₀ + 19) (8 * δ + h + 6 * n₀ + 16) := by rw [nu, tw_eq]
    rw [e]
    exact (al.2.2 (4 * n + 8 + 11) (4 * n₀ + 19) S (8 * δ + h + 6 * n₀ + 16)).2.1 (by omega) (by omega)
  have htw : ((KhovanskiiBound.tw (4 * n + 8 + 11) S : ℕ) : ℝ) ≤ ((nu n₀ h δ : ℕ) : ℝ) := Nat.cast_le.mpr htw'
  have hTp : T ^ (1 / (S : ℝ)) ≤ T ^ ((1 : ℝ) / h) := by
    apply Real.rpow_le_rpow_of_exponent_le hT
    apply one_div_le_one_div_of_le (by exact_mod_cast hh)
    exact Nat.cast_le.mpr (by omega)
  have h0 : (0 : ℝ) ≤ T ^ (1 / (S : ℝ)) := Real.rpow_nonneg (by linarith) _
  have h0' : (0 : ℝ) ≤ ((nu n₀ h δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul htw hTp h0 h0'
  exact absurd (lt_of_le_of_lt (le_trans hcnt hm) hcard) (lt_irrefl _)
end

end PwP

theorem pw_of (al : KhovanskiiBound.PfaffianCalculusFacts) (j5 : ModularCurvesEffective.K.J5) (cw : EffectivePointCount) : PW := PwP.pw_of al j5 cw

end ModularEffective
