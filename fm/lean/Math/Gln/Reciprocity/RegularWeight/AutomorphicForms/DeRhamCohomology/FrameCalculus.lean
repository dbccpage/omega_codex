import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FlatFrameDerivative
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

open DualCoefficientSmoothness TwistedDerivativePairing
variable {M Mi : G → Matrix δ δ ℂ} {c : Frm G Gf ι δ}
variable (S) in
structure Fr (M Mi : G → Matrix δ δ ℂ) : Prop where
  sm : ∀ a b, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => M x a b
  smoothInverse : ∀ a b, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => Mi x a b
  l : ∀ x, Mi x * M x = 1
  r : ∀ x, M x * Mi x = 1
theorem isSmoothForm_iff_frame (h : Fr S M Mi) (c : Frm G Gf ι δ) : IsSmoothForm S c ↔ ∀ a, LocallySymmetricDeRham.IsSmoothForm₂ S (tw M c a) := by
  constructor
  · intro hc a y
    exact UnitaryBaseChange.IsLocallySmoothRestriction.pi fun P => UnitaryBaseChange.IsLocallySmoothRestriction.sum _ fun b => (h.sm a b).mul ((hc y).app (P, b))
  · intro hc y
    refine UnitaryBaseChange.IsLocallySmoothRestriction.pi fun p => ?_
    have e : (fun x => c (x, y) p) = fun x => ∑ a, Mi x p.2 a * tw M c a (x, y) p.1 :=
      funext fun x => (congrFun (untwist_twistVec (h.l x) (c (x, y))) p).symm
    rw [e]
    exact UnitaryBaseChange.IsLocallySmoothRestriction.sum _ fun a => (h.smoothInverse _ _).mul ((hc a y).app p.1)
theorem ex_uniq (h : Fr S M Mi) (F : δ → LocallySymmetricDeRham.Frm G Gf ι) : ∃! c : Frm G Gf ι δ, tw M c = F := by
  refine ⟨fun x => untwist₃ (Mi x.1) fun a => F a x, ?_, fun c' e => ?_⟩
  · funext a x
    exact twistVec_untwist (h.r x.1) _ a
  · funext x
    exact eq_of_twv_eq (h.l x.1) fun a => (congrFun (congrFun e a) x).trans (twistVec_untwist (h.r x.1) (fun a => F a x) a).symm
theorem key_K {k : G} (hk : ∀ x, M (x * k) = M x * w.W k) (a : δ) (x : G × Gf) :
    complexify₂ (Lam (S.adp k)) *ᵥ tw M c a (x.1 * k, x.2) =
      twistVec (M x.1) ((complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ c (x.1 * k, x.2)) a := by
  rw [twv_kronecker_mulVec, ← hk]; rfl
theorem eqv_iff (h : Fr S M Mi) (hk : ∀ k ∈ S.K, ∀ x, M (x * k) = M x * w.W k) (L : ArithmeticGroupCohomology.Level ℂ Gf) (c : Frm G Gf ι δ) :
    IsEquivariantForm w ⊥ L c ↔ ∀ a, LocallySymmetricDeRham.IsEquivariantForm₃ S ⊥ L (tw M c a) := by
  constructor
  · intro e a
    refine ⟨fun k hq x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩
    · rw [key_K w (hk k hq), e.eqK k hq x]; rfl
    · obtain rfl := Subgroup.mem_bot.1 hγ
      simp
    · show twistVec _ (c (x.1, x.2 * u)) a = _
      rw [e.lev, twistVec_smul]; rfl
  · intro e
    refine ⟨fun k hq x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩
    · refine eq_of_twv_eq (h.l x.1) fun a => ?_
      rw [← key_K w (hk k hq)]
      exact (e a).eqK k hq x
    · obtain rfl := Subgroup.mem_bot.1 hγ
      simp
    · refine eq_of_twv_eq (h.l x.1) fun a => ?_
      rw [twistVec_smul]
      exact (e a).lev u x
theorem dRight_tw {Z : S.g} {x : G × Gf} {D : Matrix δ δ ℂ} {v : Finset ι × δ → ℂ}
    (hD : ∀ a b, HasDerivAt (fun t => M (x.1 * S.ex Z t) a b) (D a b) 0)
    (hc : HasDerivAt (fun t => c (x.1 * S.ex Z t, x.2)) v 0) (a : δ) :
    LocallySymmetricDeRham.dRight S Z (tw M c a) x = twistVec D (c x) a + twistVec (M x.1) v a := by
  have : HasDerivAt (fun t => tw M c a (x.1 * S.ex Z t, x.2)) (twistVec D (c x) a + twistVec (M x.1) v a) 0 :=
    hasDerivAt_pi.2 fun P => by
      have e : ∀ b, HasDerivAt (fun t => M (x.1 * S.ex Z t) a b * c (x.1 * S.ex Z t, x.2) (P, b))
          (D a b * c x (P, b) + M x.1 a b * v (P, b)) 0 := fun b => by
        have h2 := hasDerivAt_pi.1 hc (P, b)
        have := (hD a b).fun_mul h2
        rw [S.toLG.ex_zero, mul_one] at this
        exact this
      have := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => e b
      simpa [twistVec, tw, Finset.sum_add_distrib] using this
  exact this.deriv
theorem hasDerivAt_weightMatrix (Z : S.g) (x : G) (a b : δ) : HasDerivAt (fun t => w.W (x * S.ex Z t) a b) ((w.W x * w.dW Z) a b) 0 := by
  have e : (fun t => w.W (x * S.ex Z t) a b) = fun t => ∑ e, w.W x a e * w.W (S.ex Z t) e b :=
    funext fun t => by rw [map_mul, Matrix.mul_apply]
  rw [e, Matrix.mul_apply]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun e _ => (w.hasDerivAtCoefficient Z e b).const_mul _
theorem hasDerivAt_weightMatrix_inv_conjTranspose (Z : S.g) (x : G) (a b : δ) :
    HasDerivAt (fun t => (w.W (x * S.ex Z t)⁻¹)ᴴ a b) (((w.W x⁻¹)ᴴ * -(w.dW Z)ᴴ) a b) 0 := by
  have e : (fun t => (w.W (x * S.ex Z t)⁻¹)ᴴ a b) = fun t => ∑ e, (w.W x⁻¹)ᴴ a e * star (w.W (S.ex Z (-t)) b e) :=
    funext fun t => by
      rw [mul_inv_rev, ex_inv, map_mul, Matrix.conjTranspose_mul, Matrix.mul_apply]
      rfl
  rw [e, Matrix.mul_apply]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun e _ => ?_
  have := ((hasDerivAt_W_ex_neg w Z b e).star).const_mul ((w.W x⁻¹)ᴴ a e)
  simpa [Matrix.conjTranspose_apply] using this
theorem hc_of (hc : IsSmoothForm S c) (Z : S.g) (x : G × Gf) : HasDerivAt (fun t => c (x.1 * S.ex Z t, x.2)) (rightDerivative S Z c x) 0 :=
  (hc x.2).hR Z x.1
theorem frW : Fr S w.W fun x => w.W x⁻¹ := ⟨smooth_W_apply w, smooth_W_inv_entry w, W_im w, W_mul_W_inv w⟩
theorem frH : Fr S (fun x => (w.W x⁻¹)ᴴ) fun x => (w.W x)ᴴ where
  sm a b := (smooth_W_inv_entry w b a).comp (f := fun z : ℂ => star z) Complex.conjCLE.contDiff
  smoothInverse a b := (smooth_W_apply w b a).comp (f := fun z : ℂ => star z) Complex.conjCLE.contDiff
  l x := by rw [← Matrix.conjTranspose_mul, W_im, Matrix.conjTranspose_one]
  r x := by rw [← Matrix.conjTranspose_mul, W_mul_W_inv, Matrix.conjTranspose_one]
theorem conjTranspose_W_mul_inv {k : G} (hk : k ∈ S.K) (x : G) : (w.W (x * k)⁻¹)ᴴ = (w.W x⁻¹)ᴴ * w.W k := by
  have e : w.W k⁻¹ = (w.W k)ᴴ := (left_inv_eq_right_inv (w.unit k hk) (W_mul_W_inv w k)).symm
  rw [mul_inv_rev, map_mul, Matrix.conjTranspose_mul, e, Matrix.conjTranspose_conjTranspose]
theorem flt_eq (c : Frm G Gf ι δ) (a : δ) : flt w c a = tw w.W c a := rfl
theorem dualFlatFrame_eq (c : Frm G Gf ι δ) (a : δ) : dualFlatFrameComponent w c a = tw (fun x => (w.W x⁻¹)ᴴ) c a := rfl
theorem flt_d (hc : IsSmoothForm S c) (a : δ) : flt w (dExt w c) a = LocallySymmetricDeRham.dExt S (flt w c a) := by
  funext x
  show twistVec (w.W x.1) (dExt w c x) a = ∑ i, eps ℂ i *ᵥ LocallySymmetricDeRham.dRight S (S.Y i) (flt w c a) x
  simp only [dExt, twistVec_sum, twistVec_add, twv_kronecker_mulVec, mul_one, flt_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dRight_tw (hasDerivAt_weightMatrix w (S.Y i) x.1 · ·) (hc_of hc (S.Y i) x), Matrix.mulVec_add, add_comm]
theorem dualFlatFrame_codifferential (hc : IsSmoothForm S c) (a : δ) : dualFlatFrameComponent w (dCod w c) a = LocallySymmetricDeRham.dCod S (dualFlatFrameComponent w c a) := by
  funext x
  show twistVec (w.W x.1⁻¹)ᴴ (dCod w c x) a = -∑ i, (eps ℂ i)ᵀ *ᵥ LocallySymmetricDeRham.dRight S (S.Y i) (dualFlatFrameComponent w c a) x
  simp only [dCod, twistVec_sum, twistVec_add, twistVec_neg, twv_kronecker_mulVec, mul_one, dualFlatFrame_eq]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dRight_tw (hasDerivAt_weightMatrix_inv_conjTranspose w (S.Y i) x.1 · ·) (hc_of hc (S.Y i) x), w.herm, mul_neg, twistVec_matrix_neg, Matrix.mulVec_add,
    Matrix.mulVec_neg]
  abel
end FlatFrameDerivative
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IntertwiningFrame
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

open DualCoefficientSmoothness TwistedDerivativePairing FlatFrameDerivative
variable {M Mi : G → Matrix δ δ ℂ} {c c' : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
  {D : Frm G Gf ι δ → Frm G Gf ι δ} {V : LocallySymmetricDeRham.Frm G Gf ι → LocallySymmetricDeRham.Frm G Gf ι}
structure IsIntertwiningFrame (w : S.CoefficientSystem δ) (M Mi : G → Matrix δ δ ℂ) (D : Frm G Gf ι δ → Frm G Gf ι δ)
    (V : LocallySymmetricDeRham.Frm G Gf ι → LocallySymmetricDeRham.Frm G Gf ι) : Prop where
  fr : Fr S M Mi
  hk : ∀ k ∈ S.K, ∀ x, M (x * k) = M x * w.W k
  cm : ∀ c, IsSmoothForm S c → ∀ a, tw M (D c) a = V (tw M c a)
theorem iE : IsIntertwiningFrame w w.W (fun x => w.W x⁻¹) (dExt (Gf := Gf) w) (LocallySymmetricDeRham.dExt S) :=
  ⟨frW w, fun k _ x => map_mul _ _ _, fun c hc a => flt_d w hc a⟩
theorem iC : IsIntertwiningFrame w (fun x => (w.W x⁻¹)ᴴ) (fun x => (w.W x)ᴴ) (dCod (Gf := Gf) w) (LocallySymmetricDeRham.dCod S) :=
  ⟨frH w, fun k hk x => conjTranspose_W_mul_inv w hk x, fun c hc a => dualFlatFrame_codifferential w hc a⟩
theorem tw_inj (h : Fr S M Mi) (e : ∀ a, tw M c a = tw M c' a) : c = c' :=
  funext fun x => eq_of_twv_eq (h.l x.1) fun a => congrFun (e a) x
theorem tw_zero (a : δ) : tw M (0 : Frm G Gf ι δ) a = 0 := by
  funext x P; simp [tw, twistVec]
theorem tw_lin (s : ℂ) (a : δ) : tw M (s • c + c') a = s • tw M c a + tw M c' a := by
  funext x
  show twistVec _ (s • c x + c' x) a = _
  rw [twistVec_add, twistVec_smul]; rfl
theorem bot_of (h : IsEquivariantForm w Γ L c) : IsEquivariantForm w ⊥ L c :=
  ⟨h.eqK, fun γ hγ x => by obtain rfl := Subgroup.mem_bot.1 hγ; simp, h.lev⟩
variable {w}
theorem form_tw (I : IsIntertwiningFrame w M Mi D V) (hc : Form w Γ L c) (a : δ) : LocallySymmetricDeRham.Form S ⊥ L (tw M c a) :=
  ⟨(eqv_iff w I.fr I.hk L c).1 (bot_of w hc.1) a, (isSmoothForm_iff_frame I.fr c).1 hc.2 a⟩
theorem form_of (I : IsIntertwiningFrame w M Mi D V) (h : ∀ a, LocallySymmetricDeRham.Form S ⊥ L (tw M c a)) (hi : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) : Form w Γ L c :=
  let e := (eqv_iff w I.fr I.hk L c).2 fun a => (h a).1
  ⟨⟨e.eqK, hi, e.lev⟩, (isSmoothForm_iff_frame I.fr c).2 fun a => (h a).2⟩
theorem I_form (I : IsIntertwiningFrame w M Mi D V) (hV : ∀ u, LocallySymmetricDeRham.Form S ⊥ L u → LocallySymmetricDeRham.Form S ⊥ L (V u))
    (hi : ∀ γ ∈ Γ, ∀ x, D c (γ * x) = D c x) (hc : Form w Γ L c) : Form w Γ L (D c) :=
  form_of I (fun a => by rw [I.cm c hc.2 a]; exact hV _ (form_tw I hc a)) hi
theorem I_sq (I : IsIntertwiningFrame w M Mi D V) (hV : ∀ u, LocallySymmetricDeRham.Form S ⊥ L u → V (V u) = 0) (hF : IsSmoothForm S (D c)) (hc : Form w Γ L c) :
    D (D c) = 0 :=
  tw_inj I.fr fun a => by rw [I.cm _ hF, I.cm _ hc.2, hV _ (form_tw I hc a), tw_zero]
theorem I_lin (I : IsIntertwiningFrame w M Mi D V) {s : ℂ}
    (hV : ∀ u u', LocallySymmetricDeRham.Form S ⊥ L u → LocallySymmetricDeRham.Form S ⊥ L u' → V (s • u + u') = s • V u + V u')
    (hs : IsSmoothForm S (s • c + c')) (hc : Form w Γ L c) (hc' : Form w Γ L c') : D (s • c + c') = s • D c + D c' :=
  tw_inj I.fr fun a => by
    rw [I.cm _ hs, tw_lin, hV _ _ (form_tw I hc a) (form_tw I hc' a), tw_lin, I.cm _ hc.2, I.cm _ hc'.2]
theorem phiModuleDegree_iff (h : Fr S M Mi) (k : ℕ) : HasFormDegree k c ↔ ∀ a, LocallySymmetricDeRham.HasDegree₂ k (tw M c a) := by
  constructor
  · intro e a x P hP
    exact Finset.sum_eq_zero fun b _ => by rw [e x (P, b) hP, mul_zero]
  · intro e x p hp
    have := congrFun (untwist_twistVec (h.l x.1) (c x)) p
    rw [← this]
    refine Finset.sum_eq_zero fun a _ => ?_
    have e0 : twistVec (M x.1) (c x) a p.1 = 0 := e a x p.1 hp
    show Mi x.1 p.2 a * twistVec (M x.1) (c x) a p.1 = 0
    rw [e0, mul_zero]
theorem I_deg (I : IsIntertwiningFrame w M Mi D V) {k j : ℕ} (hV : ∀ u, LocallySymmetricDeRham.Form S ⊥ L u → LocallySymmetricDeRham.HasDegree₂ k u → LocallySymmetricDeRham.HasDegree₂ j (V u))
    (hc : Form w Γ L c) (hk : HasFormDegree k c) : HasFormDegree j (D c) :=
  (phiModuleDegree_iff I.fr j).2 fun a => by
    rw [I.cm c hc.2 a]
    exact hV _ (form_tw I hc a) ((phiModuleDegree_iff I.fr k).1 hk a)
theorem I_van (I : IsIntertwiningFrame w M Mi D V) {k : ℕ} (hV : ∀ u, LocallySymmetricDeRham.Form S ⊥ L u → LocallySymmetricDeRham.HasDegree₂ k u → V u = 0)
    (hc : Form w Γ L c) (hk : HasFormDegree k c) : D c = 0 :=
  tw_inj I.fr fun a => by
    rw [I.cm c hc.2 a, hV _ (form_tw I hc a) ((phiModuleDegree_iff I.fr k).1 hk a), tw_zero]
theorem tr_eq {N : Type} [AddCommGroup N] [Module ℂ N] (t : MonoidAlgebra ℂ Gf) (f : Gf → N) (y : Gf) :
    ArithmeticGroupCohomology.transl N t f y = ∑ h ∈ t.coeff.support, t.coeff h • f (y * h) := by
  rw [ArithmeticGroupCohomology.transl, MonoidAlgebra.lift_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply]
  rfl
theorem heckeActionForm_eq_sum (t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι δ) (x : G × Gf) :
    heckeActionForm t c x = ∑ h ∈ t.coeff.support, t.coeff h • c (x.1, x.2 * h) := tr_eq t _ _
theorem tw_hecke (t : MonoidAlgebra ℂ Gf) (a : δ) : tw M (heckeActionForm t c) a = LocallySymmetricDeRham.heckeAction₂ t (tw M c a) := by
  funext x
  show twistVec (M x.1) (heckeActionForm t c x) a = LocallySymmetricDeRham.heckeAction₂ t (tw M c a) x
  rw [heckeActionForm_eq_sum, twistVec_sum, LocallySymmetricDeRham.RightDerivativeContinuity.heckeAction_eq_sum]
  exact Finset.sum_congr rfl fun h _ => by rw [twistVec_smul]; rfl
theorem hecke_comm_of_scalar_comm (I : IsIntertwiningFrame w M Mi D V) {t : MonoidAlgebra ℂ Gf} (hV : ∀ u, LocallySymmetricDeRham.Form S ⊥ L u → V (LocallySymmetricDeRham.heckeAction₂ t u) = LocallySymmetricDeRham.heckeAction₂ t (V u))
    (hs : IsSmoothForm S (heckeActionForm t c)) (hc : Form w Γ L c) : D (heckeActionForm t c) = heckeActionForm t (D c) :=
  tw_inj I.fr fun a => by
    rw [I.cm _ hs, tw_hecke, hV _ (form_tw I hc a), tw_hecke, I.cm _ hc.2]
theorem I_ideal (I : IsIntertwiningFrame w M Mi D V) {t : MonoidAlgebra ℂ Gf} (hV : ∀ u, LocallySymmetricDeRham.Form S ⊥ L u → LocallySymmetricDeRham.heckeAction₂ t u = 0)
    (hc : Form w Γ L c) : heckeActionForm t c = 0 :=
  tw_inj I.fr fun a => by rw [tw_hecke, hV _ (form_tw I hc a), tw_zero]
def prj (k : ℕ) (u : LocallySymmetricDeRham.Frm G Gf ι) : LocallySymmetricDeRham.Frm G Gf ι := fun x P => if P.card = k then u x P else 0
theorem tw_dp (k : ℕ) (a : δ) : tw M (degreePart₂ k c) a = prj k (tw M c a) := by
  funext x P
  by_cases h : P.card = k <;> simp [tw, twistVec, degreePart₂, prj, h]
theorem rightDerivative_degreeProjection {u : LocallySymmetricDeRham.Frm G Gf ι} (hu : LocallySymmetricDeRham.IsSmoothForm₂ S u) (k : ℕ) (Z : S.g) (x : G × Gf) (Q : Finset ι) :
    LocallySymmetricDeRham.dRight S Z (prj k u) x Q = if Q.card = k then LocallySymmetricDeRham.dRight S Z u x Q else 0 := by
  have H : HasDerivAt (fun t => prj k u (x.1 * S.ex Z t, x.2)) (fun Q => if Q.card = k then LocallySymmetricDeRham.dRight S Z u x Q else 0) 0 :=
    hasDerivAt_pi.2 fun Q => by
      by_cases hq : Q.card = k
      · simpa [prj, hq] using hasDerivAt_pi.1 (LocallySymmetricDeRham.FirstOrderOperators.hd hu Z x) Q
      · simpa [prj, hq] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  exact congrFun H.deriv Q
theorem dExt_prj {u : LocallySymmetricDeRham.Frm G Gf ι} (hu : LocallySymmetricDeRham.IsSmoothForm₂ S u) (k : ℕ) : LocallySymmetricDeRham.dExt S (prj k u) = prj (k + 1) (LocallySymmetricDeRham.dExt S u) := by
  funext x P
  simp only [prj, LocallySymmetricDeRham.dExt, Finset.sum_apply, Matrix.mulVec, dotProduct]
  by_cases hP : P.card = k + 1
  · rw [if_pos hP]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Q _ => ?_
    by_cases e : eps ℂ i P Q = 0
    · simp [e]
    · have := eps_deg i P Q e
      rw [rightDerivative_degreeProjection hu k (S.Y i) x Q,
        if_pos (by omega)]
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun Q _ => ?_
    by_cases e : eps ℂ i P Q = 0
    · simp [e]
    · have := eps_deg i P Q e
      rw [rightDerivative_degreeProjection hu k (S.Y i) x Q,
        if_neg (by omega), mul_zero]
theorem dCod_prj {u : LocallySymmetricDeRham.Frm G Gf ι} (hu : LocallySymmetricDeRham.IsSmoothForm₂ S u) (k : ℕ) : LocallySymmetricDeRham.dCod S (prj (k + 1) u) = prj k (LocallySymmetricDeRham.dCod S u) := by
  funext x P
  simp only [prj, LocallySymmetricDeRham.dCod, Pi.neg_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  by_cases hP : P.card = k
  · rw [if_pos hP]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Q _ => ?_
    by_cases e : eps ℂ i Q P = 0
    · simp [e]
    · have := eps_deg i Q P e
      rw [rightDerivative_degreeProjection hu (k + 1) (S.Y i) x Q,
        if_pos (by omega)]
  · rw [if_neg hP, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun Q _ => ?_
    by_cases e : eps ℂ i Q P = 0
    · simp [e]
    · have := eps_deg i Q P e
      rw [rightDerivative_degreeProjection hu (k + 1) (S.Y i) x Q,
        if_neg (by omega), mul_zero]
theorem I_prj (I : IsIntertwiningFrame w M Mi D V) {k j : ℕ} (hV : ∀ u, LocallySymmetricDeRham.IsSmoothForm₂ S u → V (prj k u) = prj j (V u))
    (hs : IsSmoothForm S (degreePart₂ k c)) (hc : IsSmoothForm S c) : D (degreePart₂ k c) = degreePart₂ j (D c) :=
  tw_inj I.fr fun a => by
    rw [I.cm _ hs, tw_dp, hV _ ((isSmoothForm_iff_frame I.fr c).1 hc a), tw_dp, I.cm _ hc]
end IntertwiningFrame
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FormSmoothnessContinuity
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

open DualCoefficientSmoothness TwistedDerivativePairing FlatFrameDerivative IntertwiningFrame
variable {c c' : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem mvs {J : Type} (B : Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (s : Finset J) (f : J → Finset ι × δ → ℂ) :
    B *ᵥ ∑ i ∈ s, f i = ∑ i ∈ s, B *ᵥ f i := map_sum (Matrix.mulVecLin B) f s
theorem isSmoothForm_heckeActionForm (t : MonoidAlgebra ℂ Gf) (h : IsSmoothForm S c) : IsSmoothForm S (heckeActionForm t c) := fun y => by
  simp only [heckeActionForm_eq_sum]
  exact UnitaryBaseChange.IsLocallySmoothRestriction.sum _ fun u => UnitaryBaseChange.IsLocallySmoothRestriction.pi fun p => (UnitaryBaseChange.smooth_const_lieGroup (t.coeff u)).mul ((h _).app p)
theorem hecke_K_equivariant (t : MonoidAlgebra ℂ Gf) (h : IsEquivariantForm w Γ L c) : ∀ k ∈ S.K, ∀ x : G × Gf,
    (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ heckeActionForm t c (x.1 * k, x.2) = heckeActionForm t c x := fun k hk x => by
  simp only [heckeActionForm_eq_sum, mvs, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  exact h.eqK k hk (x.1, x.2 * u)
theorem hecke_left_invariant (t : MonoidAlgebra ℂ Gf) (h : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) : ∀ γ ∈ Γ, ∀ x, heckeActionForm t c (γ * x) = heckeActionForm t c x :=
  fun γ hγ x => by
  simp only [heckeActionForm_eq_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  rw [← h γ hγ (x.1, x.2 * u)]
  congr 1
  simp [Prod.ext_iff, mul_assoc]
theorem form_heckeActionForm {t : MonoidAlgebra ℂ Gf} (ht : t ∈ L.hecke) (h : Form w Γ L c) : Form w Γ L (heckeActionForm t c) :=
  ⟨⟨hecke_K_equivariant w t h.1, hecke_left_invariant t h.1.inv, fun u x => L.transl_mem ht (N := Finset ι × δ → ℂ)
    (f := fun y => c (x.1, y)) (fun u y => h.1.lev u (x.1, y)) u x.2⟩, isSmoothForm_heckeActionForm t h.2⟩
theorem compactSupport_heckeActionForm (t : MonoidAlgebra ℂ Gf) (h : HasCompactSupportModLattice Γ c) : HasCompactSupportModLattice Γ (heckeActionForm t c) := by
  obtain ⟨Q, hQ, hs⟩ := h
  refine ⟨⋃ u ∈ t.coeff.support, (fun q : G × Gf => q * (1, u⁻¹)) '' Q,
    t.coeff.support.isCompact_biUnion fun u _ => hQ.image (by fun_prop), fun x hx => ?_⟩
  rw [heckeActionForm_eq_sum] at hx
  obtain ⟨u, hu, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨γ, hγ, q, hq, e⟩ := hs _ (right_ne_zero_of_smul hn)
  refine ⟨γ, hγ, q * (1, u⁻¹), Set.mem_biUnion hu ⟨q, hq, rfl⟩, ?_⟩
  rw [← mul_assoc, ← e]
  ext <;> simp
def Van (S : Sym G A ι κ) (c : Frm G Gf ι δ) (x : G × Gf) : Prop := c x = 0 ∧ ∀ i, rightDerivative S (S.Y i) c x = 0
theorem ex_small {Z : S.g} {x : G × Gf} (h : rightDerivative S Z c x ≠ 0) : ∃ t ∈ Set.Icc (-1 : ℝ) 1, c (x.1 * S.ex Z t, x.2) ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h ?_
  have : (fun t => c (x.1 * S.ex Z t, x.2)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with t ht using hn t ht
  simpa [rightDerivative] using this.deriv_eq
theorem cpt_van (h : HasCompactSupportModLattice Γ c) : ∃ Q, IsCompact Q ∧ ∀ x, ¬Van S c x → ∃ γ ∈ Γ, ∃ q ∈ Q, x = γ * q := by
  obtain ⟨Q, hQ, hs⟩ := h
  let f : ι → (G × Gf) × ℝ → G × Gf := fun i p => p.1 * (S.ex (S.Y i) (-p.2), 1)
  have hf : ∀ i, Continuous (f i) := fun i => by
    have := S.toLG.ex_cont (S.Y i)
    fun_prop
  refine ⟨Q ∪ ⋃ i, f i '' (Q ×ˢ Set.Icc (-1 : ℝ) 1), hQ.union (isCompact_iUnion fun i =>
    (hQ.prod isCompact_Icc).image (hf i)), fun x hx => ?_⟩
  by_cases h0 : c x = 0
  · have : ∃ i, rightDerivative S (S.Y i) c x ≠ 0 := by
      by_contra hn; push Not at hn; exact hx ⟨h0, hn⟩
    obtain ⟨i, hi⟩ := this
    obtain ⟨t, ht, hc⟩ := ex_small hi
    obtain ⟨γ, hγ, q, hq, e⟩ := hs _ hc
    refine ⟨γ, hγ, f i (q, t), Or.inr (Set.mem_iUnion.2 ⟨i, ⟨_, ⟨hq, ht⟩, rfl⟩⟩), ?_⟩
    simp only [f]
    rw [← mul_assoc, ← e]
    have : S.ex (S.Y i) t * S.ex (S.Y i) (-t) = 1 := by rw [← S.toLG.ex_add]; simp [S.toLG.ex_zero]
    ext <;> simp [mul_assoc, this]
  · obtain ⟨γ, hγ, q, hq, e⟩ := hs _ h0
    exact ⟨γ, hγ, q, Or.inl hq, e⟩
theorem van_dExt {x : G × Gf} (h : Van S c x) : dExt w c x = 0 := by simp [dExt, h.1, h.2]
theorem van_dCod {x : G × Gf} (h : Van S c x) : dCod w c x = 0 := by simp [dCod, h.1, h.2]
theorem cpt_dExt (h : HasCompactSupportModLattice Γ c) : HasCompactSupportModLattice Γ (dExt w c) := by
  obtain ⟨Q, hQ, hs⟩ := cpt_van (S := S) h
  exact ⟨Q, hQ, fun x hx => hs x fun hv => hx (van_dExt w hv)⟩
theorem cpt_dCod (h : HasCompactSupportModLattice Γ c) : HasCompactSupportModLattice Γ (dCod w c) := by
  obtain ⟨Q, hQ, hs⟩ := cpt_van (S := S) h
  exact ⟨Q, hQ, fun x hx => hs x fun hv => hx (van_dCod w hv)⟩
theorem dRt_inv (h : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) (Z : S.g) {γ : G × Gf} (hγ : γ ∈ Γ) (x : G × Gf) :
    rightDerivative S Z c (γ * x) = rightDerivative S Z c x := by
  have : (fun t => c ((γ * x).1 * S.ex Z t, (γ * x).2)) = fun t => c (x.1 * S.ex Z t, x.2) := by
    funext t
    rw [← h γ hγ (x.1 * S.ex Z t, x.2)]
    congr 1
    simp [Prod.ext_iff, mul_assoc]
  simp only [rightDerivative, this]
theorem dExt_inv (h : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) : ∀ γ ∈ Γ, ∀ x, dExt w c (γ * x) = dExt w c x := fun γ hγ x => by
  simp only [dExt, h γ hγ, dRt_inv h _ hγ]
theorem dCod_inv (h : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) : ∀ γ ∈ Γ, ∀ x, dCod w c (γ * x) = dCod w c x := fun γ hγ x => by
  simp only [dCod, h γ hγ, dRt_inv h _ hγ]
theorem cont_lev {J : Subgroup Gf} (hJ : IsOpen (J : Set Gf)) (h : ∀ y, Continuous fun x => c (x, y))
    (hu : ∀ u ∈ J, ∀ x y, c (x, y * u) = c (x, y)) : Continuous c := by
  refine continuous_iff_continuousAt.2 fun ⟨x0, y0⟩ => ?_
  have hW : {y | y0⁻¹ * y ∈ J} ∈ 𝓝 y0 :=
    (hJ.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp [J.one_mem])
  have ev : ∀ᶠ p : G × Gf in 𝓝 (x0, y0), c (p.1, y0) = c p := by
    filter_upwards [continuous_snd.continuousAt.eventually hW] with p hp
    have := hu _ hp p.1 y0
    simpa using this.symm
  exact ((h y0).comp continuous_fst).continuousAt.congr ev
theorem inv_lev (ho : OpenLev L) : ∃ J : Subgroup Gf, IsOpen (J : Set Gf) ∧ ∀ {c : Frm G Gf ι δ}, IsEquivariantForm w Γ L c →
    (∀ u ∈ J, ∀ x y, c (x, y * u) = c (x, y)) := by
  obtain ⟨-, J, hJo, -, hK, hχ⟩ := ho
  refine ⟨J, hJo, fun hc u hu x y => ?_⟩
  have := hc.lev ⟨u, hK hu⟩ (x, y)
  rw [hχ u hu] at this
  simpa using this
theorem cont0 (ho : OpenLev L) (h : IsContinuousEquivariantForm w Γ L c) : Continuous c := by
  obtain ⟨J, hJ, hl⟩ := inv_lev w (ι := ι) (Γ := Γ) ho
  exact cont_lev hJ h.2 (hl h.1)
theorem continuous_rightDerivative (ho : OpenLev L) (h : Form w Γ L c) (Z : S.g) : Continuous (rightDerivative S Z c) := by
  obtain ⟨J, hJ, hl⟩ := inv_lev w (ι := ι) (Γ := Γ) ho
  refine cont_lev hJ (fun y => ((h.2 y).smooth_rightLieDerivative Z).cont) fun u hu x y => ?_
  simp only [rightDerivative, hl h.1 u hu]
end FormSmoothnessContinuity
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientIntegrationByParts
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

open DualCoefficientSmoothness TwistedDerivativePairing FlatFrameDerivative IntertwiningFrame FormSmoothnessContinuity
variable {c c' : Frm G Gf ι δ} {L : ArithmeticGroupCohomology.Level ℂ Gf} {g : Glob G Gf}
abbrev FormFibre (ι δ : Type) := Finset ι × δ → ℂ
abbrev Mw (ι δ : Type) := Matrix (Finset ι × δ) (Finset ι × δ) ℂ
def pr (a b : FormFibre ι δ) : ℂ := ∑ p, a p * conj (b p)
theorem fibrePairing_mulVec_adjoint (B : Mw ι δ) (a b : FormFibre ι δ) : pr (B *ᵥ a) b = pr a (Bᴴ *ᵥ b) := by
  simp only [pr, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  simp only [RCLike.star_def, Complex.conj_conj]
  ring
theorem fibrePairing_sum_left (s : Finset ι) (a : ι → FormFibre ι δ) (b : FormFibre ι δ) : pr (∑ i ∈ s, a i) b = ∑ i ∈ s, pr (a i) b := by
  simp only [pr, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm
theorem fibrePairing_sum_right (s : Finset ι) (a : FormFibre ι δ) (b : ι → FormFibre ι δ) : pr a (∑ i ∈ s, b i) = ∑ i ∈ s, pr a (b i) := by
  simp only [pr, Finset.sum_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_comm
theorem fibrePairing_add_left (a a' b : FormFibre ι δ) : pr (a + a') b = pr a b + pr a' b := by
  simp [pr, add_mul, Finset.sum_add_distrib]
theorem fibrePairing_add_right (a b b' : FormFibre ι δ) : pr a (b + b') = pr a b + pr a b' := by
  simp [pr, mul_add, Finset.sum_add_distrib]
theorem pr_neg_right (a b : FormFibre ι δ) : pr a (-b) = -pr a b := by simp [pr]
theorem fibrePairing_zero_left (a : FormFibre ι δ) : pr 0 a = 0 := by simp [pr]
theorem fibrePairing_zero_right (a : FormFibre ι δ) : pr a 0 = 0 := by simp [pr]
theorem hasDerivAt_fibrePairing {a b : ℝ → FormFibre ι δ} {a' b' : FormFibre ι δ} {t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => pr (a t) (b t)) (pr a' (b t) + pr (a t) b') t := by
  have : ∀ P, HasDerivAt (fun t => a t P * conj (b t P)) (a' P * conj (b t P) + a t P * conj (b' P)) t := fun P =>
    (hasDerivAt_pi.1 ha P).mul (hasDerivAt_pi.1 hb P).star
  simpa only [pr, Finset.sum_add_distrib] using HasDerivAt.fun_sum (u := Finset.univ) fun P _ => this P
theorem continuous_auxiliary {X : Type} [TopologicalSpace X] {a b : X → FormFibre ι δ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => pr (a x) (b x) :=
  continuous_finsetSum _ fun P _ => ((continuous_apply P).comp ha).mul
    (Complex.continuous_conj.comp ((continuous_apply P).comp hb))
def mvL (B : Mw ι δ) : FormFibre ι δ →L[ℝ] FormFibre ι δ := LinearMap.toContinuousLinearMap ((Matrix.mulVecLin B).restrictScalars ℝ)
theorem cont_mv {X : Type} [TopologicalSpace X] {a : X → FormFibre ι δ} (B : Mw ι δ) (ha : Continuous a) :
    Continuous fun x => B *ᵥ a x := (mvL B).continuous.comp ha
theorem eps_adj (i : ι) (C : Matrix δ δ ℂ) : (eps ℂ i ⊗ₖ C)ᴴ = (eps ℂ i)ᵀ ⊗ₖ Cᴴ := by
  have hr : ∀ P Q, star (eps ℂ i P Q) = eps ℂ i P Q := fun P Q => by
    rw [← LocallySymmetricDeRham.DifferentialSquareZero.Cx_eps_eq]; simp [LocallySymmetricDeRham.DifferentialSquareZero.Cx]
  ext ⟨P, b⟩ ⟨Q, e⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hr, mul_comm]
structure Good (S : Sym G A ι κ) (g : Glob G Gf) (c c' : Frm G Gf ι δ) (u : G × Gf → ℂ) : Prop where
  cont : Continuous u
  inv : ∀ γ ∈ latticeImage g, ∀ x, u (γ * x) = u x
  van : ∀ x, Van S c x ∨ Van S c' x → u x = 0
theorem Good.bdd {u : G × Gf → ℂ} (h : Good S g c c' u) (hs : HasCompactSupportModLattice (latticeImage g) c ∨ HasCompactSupportModLattice (latticeImage g) c') : ∃ B, ∀ x, ‖u x‖ ≤ B := by
  rcases hs with hs | hs
  · obtain ⟨Q, hQ, e⟩ := cpt_van (S := S) hs
    exact LocallySymmetricDeRham.RightDerivativeIntegral.bdd_of h.cont h.inv hQ fun x hx => e x fun hv => hx (h.van x (Or.inl hv))
  · obtain ⟨Q, hQ, e⟩ := cpt_van (S := S) hs
    exact LocallySymmetricDeRham.RightDerivativeIntegral.bdd_of h.cont h.inv hQ fun x hx => e x fun hv => hx (h.van x (Or.inr hv))
theorem Good.int {u : G × Gf → ℂ} (h : Good S g c c' u) (hs : HasCompactSupportModLattice (latticeImage g) c ∨ HasCompactSupportModLattice (latticeImage g) c') :
    Integrable (fun x => u (g.e x)) (g.μ.restrict g.D) := by
  have fin : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  obtain ⟨B, hB⟩ := h.bdd hs
  exact Integrable.of_bound (h.cont.comp g.e.continuous).aestronglyMeasurable B (.of_forall fun x => hB _)
structure PiecesContinuousInvariant (S : Sym G A ι κ) (g : Glob G Gf) (c : Frm G Gf ι δ) : Prop where
  c0 : Continuous c
  c1 : ∀ i, Continuous (rightDerivative S (S.Y i) c)
  i0 : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x
  i1 : ∀ i, ∀ γ ∈ latticeImage g, ∀ x, rightDerivative S (S.Y i) c (γ * x) = rightDerivative S (S.Y i) c x
theorem pc (ho : OpenLev L) (hc : Form w (latticeImage g) L c) : PiecesContinuousInvariant S g c :=
  ⟨cont0 w ho ⟨hc.1, fun y => (hc.2 y).cont⟩, fun i => continuous_rightDerivative w ho hc (S.Y i), hc.1.inv,
    fun i γ hγ x => dRt_inv hc.1.inv (S.Y i) hγ x⟩
abbrev InteriorProductMatrix (ι δ : Type) [Fintype ι] [LinearOrder ι] [Fintype δ] [DecidableEq δ] (i : ι) : Mw ι δ :=
  (eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)
def ContractionPairing (c c' : Frm G Gf ι δ) (i : ι) (x : G × Gf) : ℂ := pr (c x) (InteriorProductMatrix ι δ i *ᵥ c' x)
def ContractionPairingDeriv (S : Sym G A ι κ) (c c' : Frm G Gf ι δ) (i : ι) (x : G × Gf) : ℂ :=
  pr (rightDerivative S (S.Y i) c x) (InteriorProductMatrix ι δ i *ᵥ c' x) + pr (c x) (InteriorProductMatrix ι δ i *ᵥ rightDerivative S (S.Y i) c' x)
theorem good_contractionPairing (p : PiecesContinuousInvariant S g c) (p' : PiecesContinuousInvariant S g c') (i : ι) : Good S g c c' (ContractionPairing c c' i) := by
  refine ⟨continuous_auxiliary p.c0 (cont_mv _ p'.c0), fun γ hγ x => ?_, fun x h => ?_⟩
  · simp only [ContractionPairing, p.i0 γ hγ, p'.i0 γ hγ]
  · rcases h with h | h
    · simp only [ContractionPairing, h.1, fibrePairing_zero_left]
    · simp only [ContractionPairing, h.1, Matrix.mulVec_zero, fibrePairing_zero_right]
theorem good_Fd (p : PiecesContinuousInvariant S g c) (p' : PiecesContinuousInvariant S g c') (i : ι) : Good S g c c' (ContractionPairingDeriv S c c' i) := by
  refine ⟨(continuous_auxiliary (p.c1 i) (cont_mv _ p'.c0)).add (continuous_auxiliary p.c0 (cont_mv _ (p'.c1 i))), fun γ hγ x => ?_, fun x h => ?_⟩
  · simp only [ContractionPairingDeriv, p.i0 γ hγ, p'.i0 γ hγ, p.i1 i γ hγ, p'.i1 i γ hγ]
  · rcases h with h | h
    · simp only [ContractionPairingDeriv, h.1, h.2 i, fibrePairing_zero_left, add_zero]
    · simp only [ContractionPairingDeriv, h.1, h.2 i, Matrix.mulVec_zero, fibrePairing_zero_right, add_zero]
theorem good_A (p : PiecesContinuousInvariant S g c) (p' : PiecesContinuousInvariant S g c') : Good S g c c' fun x => pr (dExt w c x) (c' x) := by
  refine ⟨continuous_auxiliary (continuous_finsetSum _ fun i _ => (cont_mv _ (p.c1 i)).add (cont_mv _ p.c0)) p'.c0, fun γ hγ x => ?_, fun x h => ?_⟩
  · simp only [p'.i0 γ hγ, dExt_inv w p.i0 γ hγ]
  · rcases h with h | h
    · rw [van_dExt w h, fibrePairing_zero_left]
    · rw [h.1, fibrePairing_zero_right]
theorem good_B (p : PiecesContinuousInvariant S g c) (p' : PiecesContinuousInvariant S g c') : Good S g c c' fun x => pr (c x) (dCod w c' x) := by
  refine ⟨continuous_auxiliary p.c0 (continuous_finsetSum _ fun i _ => (cont_mv _ (p'.c1 i)).neg.add (cont_mv _ p'.c0)), fun γ hγ x => ?_, fun x h => ?_⟩
  · simp only [p.i0 γ hγ, dCod_inv w p'.i0 γ hγ]
  · rcases h with h | h
    · rw [h.1, fibrePairing_zero_left]
    · rw [van_dCod w h, fibrePairing_zero_right]
theorem pairing_exteriorDeriv_sub_codifferential_eq_sum (x : G × Gf) : pr (dExt w c x) (c' x) - pr (c x) (dCod w c' x) = ∑ i, ContractionPairingDeriv S c c' i x := by
  simp only [dExt, dCod, fibrePairing_sum_left, fibrePairing_sum_right]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContractionPairingDeriv, fibrePairing_add_left, fibrePairing_add_right, pr_neg_right, fibrePairing_mulVec_adjoint, eps_adj, Matrix.conjTranspose_one, w.herm]
  ring
theorem hasDerivAt_contractionPairing (hc : IsSmoothForm S c) (hc' : IsSmoothForm S c') (i : ι) (x : G × Gf) :
    HasDerivAt (fun t => ContractionPairing c c' i (x.1 * S.ex (S.Y i) t, x.2)) (ContractionPairingDeriv S c c' i x) 0 := by
  have h3 : HasDerivAt (fun t => InteriorProductMatrix ι δ i *ᵥ c' (x.1 * S.ex (S.Y i) t, x.2)) (InteriorProductMatrix ι δ i *ᵥ rightDerivative S (S.Y i) c' x) 0 :=
    (mvL (InteriorProductMatrix ι δ i)).hasFDerivAt.comp_hasDerivAt 0 (hc_of hc' (S.Y i) x)
  have h4 := hasDerivAt_fibrePairing (hc_of hc (S.Y i) x) h3
  simp only [S.toLG.ex_zero, mul_one, Prod.mk.eta] at h4
  exact h4
theorem formInnerProduct_eq_integral (c c' : Frm G Gf ι δ) : formInnerProduct g c c' = ∫ x in g.D, pr (c (g.e x)) (c' (g.e x)) ∂g.μ := rfl
variable (g)
theorem ibp (ho : OpenLev L) (hc : Form w (latticeImage g) L c) (hc' : Form w (latticeImage g) L c')
    (hs : HasCompactSupportModLattice (latticeImage g) c ∨ HasCompactSupportModLattice (latticeImage g) c') : formInnerProduct g (dExt w c) c' = formInnerProduct g c (dCod w c') := by
  have p := pc w ho hc
  have p' := pc w ho hc'
  have zero : ∀ i, ∫ x in g.D, ContractionPairingDeriv S c c' i (g.e x) ∂g.μ = 0 := fun i =>
    LocallySymmetricDeRham.RightDerivativeIntegral.int_zero g S (S.Y i) (good_contractionPairing p p' i).cont (good_Fd p p' i).cont (hasDerivAt_contractionPairing hc.2 hc'.2 i) (good_contractionPairing p p' i).inv
      ((good_contractionPairing p p' i).bdd hs) ((good_Fd p p' i).bdd hs)
  have h1 := integral_sub ((good_A w p p').int hs) ((good_B w p p').int hs)
  simp only [pairing_exteriorDeriv_sub_codifferential_eq_sum] at h1
  rw [integral_finsetSum _ fun i _ => (good_Fd p p' i).int hs] at h1
  simp only [zero, Finset.sum_const_zero] at h1
  exact sub_eq_zero.1 h1.symm
theorem pos (ho : OpenLev L) (hc : IsContinuousEquivariantForm w (latticeImage g) L c) (hb : SqI g c) (h0 : formInnerProduct g c c = 0) : c = 0 := by
  have C := cont0 w ho hc
  let u : g.H → ℝ := fun x => ∑ P, Complex.normSq (c (g.e x) P)
  have cu : Continuous u := continuous_finsetSum _ fun P _ =>
    Complex.continuous_normSq.comp ((continuous_apply P).comp (C.comp g.e.continuous))
  have hu : ∀ x, 0 ≤ u x := fun x => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have e1 : formInnerProduct g c c = ((∫ x in g.D, u x ∂g.μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [u, Complex.mul_conj]
  have e2 : ∫ x in g.D, u x ∂g.μ = 0 := by exact_mod_cast e1.symm.trans h0
  have i2 : Integrable (fun x => ‖c (g.e x)‖ ^ 2) (g.μ.restrict g.D) :=
    (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb
  have iu : Integrable u (g.μ.restrict g.D) := by
    refine (i2.const_mul (Fintype.card (Finset ι × δ) : ℝ)).mono' cu.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hu x)]
    have : ∀ P ∈ (Finset.univ : Finset (Finset ι × δ)), Complex.normSq (c (g.e x) P) ≤ ‖c (g.e x)‖ ^ 2 := fun P _ => by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ P) 2
    simpa [Finset.card_univ] using Finset.sum_le_sum this
  have ae := (integral_eq_zero_iff_of_nonneg hu iu).1 e2
  have ot : IsOpen {x | u x ≠ 0} := isOpen_ne_fun cu continuous_const
  have ht : g.μ ({x | u x ≠ 0} ∩ g.D) = 0 := by
    have : (g.μ.restrict g.D) {x | u x ≠ 0} = 0 := ae_iff.1 ae
    rwa [Measure.restrict_apply ot.measurableSet] at this
  have iu' : ∀ (γ : g.Γ) x, u (γ • x) = u x := fun γ x => by
    have e : g.e (γ • x) = g.e (γ : g.H) * g.e x := map_mul g.e _ _
    simp only [u, e, hc.1.inv _ (show g.e (γ : g.H) ∈ latticeImage g from ⟨γ, γ.2, rfl⟩)]
  have h3 : g.μ {x | u x ≠ 0} = 0 := g.hD.measure_zero_of_invariant _ (fun γ => by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem, iu']) ht
  have h4 : {x | u x ≠ 0} = ∅ := (ot.measure_eq_zero_iff g.μ).1 h3
  funext x
  funext P
  have h5 : u (g.e.symm x) = 0 := by
    by_contra hn
    exact (Set.eq_empty_iff_forall_notMem.1 h4 _) hn
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ => Complex.normSq_nonneg _).1 h5 P (Finset.mem_univ P)
  simpa using h6
end CoefficientIntegrationByParts
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LevelChangeExactness
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

open DualCoefficientSmoothness TwistedDerivativePairing FlatFrameDerivative IntertwiningFrame FormSmoothnessContinuity
variable {c : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)}
theorem dExt_hecke_comm {L : ArithmeticGroupCohomology.Level ℂ Gf} (t : MonoidAlgebra ℂ Gf) (hc : Form w Γ L c) : dExt w (heckeActionForm t c) = heckeActionForm t (dExt w c) :=
  hecke_comm_of_scalar_comm (iE w) (L := L) (fun u hu => LocallySymmetricDeRham.RightDerivativeContinuity.dir_hecke t hu.2) (isSmoothForm_heckeActionForm t hc.2) hc
theorem fin_Q (L L' : ArithmeticGroupCohomology.Level ℂ Gf) (hc : IsCompact (L.K : Set Gf)) (ho : IsOpen (L'.K : Set Gf)) :
    Finite (L.K ⧸ L'.K.subgroupOf L.K) := by
  have : CompactSpace L.K := isCompact_iff_compactSpace.1 hc
  exact Subgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)
section avg
variable (L L' : ArithmeticGroupCohomology.Level ℂ Gf) [Fintype (L.K ⧸ L'.K.subgroupOf L.K)]
def coef (r : L.K) : ℂ := (Fintype.card (L.K ⧸ L'.K.subgroupOf L.K) : ℂ)⁻¹ * (((L.χ r)⁻¹ : ℂˣ) : ℂ)
def tt : MonoidAlgebra ℂ Gf := ∑ q : L.K ⧸ L'.K.subgroupOf L.K, MonoidAlgebra.single ((q.out : L.K) : Gf) (coef L L' q.out)
theorem hecke_tt_eq_sum (β : Frm G Gf ι δ) (x : G × Gf) :
    heckeActionForm (tt L L') β x = ∑ q : L.K ⧸ L'.K.subgroupOf L.K, coef L L' q.out • β (x.1, x.2 * (q.out : L.K)) := by
  simp only [heckeActionForm, tt, map_sum, LinearMap.sum_apply, Finset.sum_apply, ArithmeticGroupCohomology.transl_single]
theorem coef_mul (u r : L.K) : (L.χ u : ℂ) * coef L L' (u * r) = coef L L' r := by
  have e : (L.χ u : ℂ) * (((L.χ (u * r))⁻¹ : ℂˣ) : ℂ) = (((L.χ r)⁻¹ : ℂˣ) : ℂ) := by
    rw [← Units.val_mul, map_mul, mul_inv, mul_inv_cancel_left]
  simp only [coef]
  rw [mul_left_comm, e]
theorem sum_sh {X : Type} [AddCommMonoid X] (u : L.K) (f : L.K ⧸ L'.K.subgroupOf L.K → X) :
    ∑ q : L.K ⧸ L'.K.subgroupOf L.K, f (u • q) = ∑ q : L.K ⧸ L'.K.subgroupOf L.K, f q :=
  Fintype.sum_equiv (MulAction.toPerm u) _ _ fun q => rfl
theorem lev_tt (h : L'.K ≤ L.K) (hχ : ∀ u : L'.K, L'.χ u = L.χ ⟨u, h u.2⟩) {β : Frm G Gf ι δ}
    (hl : ∀ (u : L'.K) (x : G × Gf), β (x.1, x.2 * u) = (L'.χ u : ℂ) • β x) (u : L.K) (x : G × Gf) :
    heckeActionForm (tt L L') β (x.1, x.2 * u) = (L.χ u : ℂ) • heckeActionForm (tt L L') β x := by
  let φ : L.K → Finset ι × δ → ℂ := fun r => coef L L' r • β (x.1, x.2 * (r : Gf))
  have inv : ∀ (r : L.K) (v : L'.K.subgroupOf L.K), φ (r * v) = φ r := fun r v => by
    let v' : L'.K := ⟨v.1.1, v.2⟩
    have hv : L.χ v.1 = L'.χ v' := (hχ v').symm
    have e1 := hl v' (x.1, x.2 * r)
    have e2 : β (x.1, x.2 * ((r * v.1 : L.K) : Gf)) = (L.χ v.1 : ℂ) • β (x.1, x.2 * r) := by
      rw [hv, ← e1]
      simp [v', mul_assoc]
    have e3 : coef L L' (r * v.1) * (L.χ v.1 : ℂ) = coef L L' r := by
      have e4 : (L.χ v.1 : ℂ) * (((L.χ (r * v.1))⁻¹ : ℂˣ) : ℂ) = (((L.χ r)⁻¹ : ℂˣ) : ℂ) := by
        rw [← Units.val_mul, map_mul, mul_comm (L.χ r), mul_inv, mul_inv_cancel_left]
      simp only [coef]
      rw [mul_assoc, mul_comm _ (L.χ v.1 : ℂ), e4]
    simp only [φ]
    rw [e2, smul_smul, e3]
  have bar : ∀ r : L.K, φ ((QuotientGroup.mk r : L.K ⧸ L'.K.subgroupOf L.K).out) = φ r := fun r => by
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (L'.K.subgroupOf L.K) r
    rw [hv]
    exact inv r v
  have sh : ∀ q : L.K ⧸ L'.K.subgroupOf L.K, φ (u * q.out) = φ (u • q).out := fun q => by
    have e : u • q = QuotientGroup.mk (u * q.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [e, bar]
  have key : ∑ q : L.K ⧸ L'.K.subgroupOf L.K, φ (u * q.out) = ∑ q : L.K ⧸ L'.K.subgroupOf L.K, φ q.out := by
    simp only [sh]
    exact sum_sh L L' u fun q => φ q.out
  have t : ∀ q : L.K ⧸ L'.K.subgroupOf L.K, coef L L' q.out • β (x.1, x.2 * u * (q.out : L.K)) = (L.χ u : ℂ) • φ (u * q.out) := fun q => by
    simp only [φ]
    rw [smul_smul, coef_mul]
    simp [mul_assoc]
  rw [hecke_tt_eq_sum, hecke_tt_eq_sum]
  simp only [t]
  rw [← Finset.smul_sum, key]
theorem tt_fix {c : Frm G Gf ι δ} (hl : ∀ (u : L.K) (x : G × Gf), c (x.1, x.2 * u) = (L.χ u : ℂ) • c x) :
    heckeActionForm (tt L L') c = c := by
  funext x
  have n0 : (Fintype.card (L.K ⧸ L'.K.subgroupOf L.K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∀ q : L.K ⧸ L'.K.subgroupOf L.K, coef L L' q.out • c (x.1, x.2 * (q.out : L.K)) =
      (Fintype.card (L.K ⧸ L'.K.subgroupOf L.K) : ℂ)⁻¹ • c x := fun q => by
    rw [hl, smul_smul]
    congr 1
    simp [coef]
  rw [hecke_tt_eq_sum]
  simp only [e]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ n0, one_smul]
end avg
theorem form_down {L L' : ArithmeticGroupCohomology.Level ℂ Gf} (h : L'.K ≤ L.K) (hχ : ∀ u : L'.K, L'.χ u = L.χ ⟨u, h u.2⟩) (hc : Form w Γ L c) :
    Form w Γ L' c :=
  ⟨⟨hc.1.eqK, hc.1.inv, fun u x => by rw [hχ u]; exact hc.1.lev ⟨u, h u.2⟩ x⟩, hc.2⟩
theorem exact_of_exact_sublevel {L L' : ArithmeticGroupCohomology.Level ℂ Gf} (ho : OpenLev L') (hK : IsCompact (L.K : Set Gf)) (h : L'.K ≤ L.K)
    (hχ : ∀ u : L'.K, L'.χ u = L.χ ⟨u, h u.2⟩) (hc : Form w Γ L c) (he : IsExactForm w Γ L' c) : IsExactForm w Γ L c := by
  obtain ⟨β, hβ, e⟩ := he
  obtain ⟨-, J, hJ, -, hJK, -⟩ := ho
  have hO : IsOpen (L'.K : Set Gf) := Subgroup.isOpen_mono hJK hJ
  have := fin_Q L L' hK hO
  let _ := Fintype.ofFinite (L.K ⧸ L'.K.subgroupOf L.K)
  refine ⟨heckeActionForm (tt L L') β, ⟨⟨hecke_K_equivariant w _ hβ.1, hecke_left_invariant _ hβ.1.inv, lev_tt L L' h hχ hβ.1.lev⟩, isSmoothForm_heckeActionForm _ hβ.2⟩, ?_⟩
  rw [dExt_hecke_comm w _ hβ, e]
  exact tt_fix L L' hc.1.lev
end LevelChangeExactness
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientFormLeibniz
open DualCoefficientSmoothness TwistedDerivativePairing FlatFrameDerivative IntertwiningFrame FormSmoothnessContinuity CoefficientIntegrationByParts LevelChangeExactness
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
variable {c c' : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem form_add (h : Form w Γ L c) (h' : Form w Γ L c') (s : ℂ) : Form w Γ L (s • c + c') :=
  ⟨⟨fun k hk x => by simp [Matrix.mulVec_add, Matrix.mulVec_smul, h.1.eqK k hk x, h'.1.eqK k hk x],
    fun γ hγ x => by simp [h.1.inv γ hγ x, h'.1.inv γ hγ x],
    fun u x => by simp [h.1.lev u x, h'.1.lev u x, smul_add, smul_comm s]⟩,
    fun y => UnitaryBaseChange.IsLocallySmoothRestriction.pi fun p => ((UnitaryBaseChange.smooth_const_lieGroup s).mul ((h.2 y).app p)).add ((h'.2 y).app p)⟩
theorem form_dp {k : ℕ} (hV : ∀ u, LocallySymmetricDeRham.Form S ⊥ L u → LocallySymmetricDeRham.Form S ⊥ L (prj k u)) (h : Form w Γ L c) : Form w Γ L (degreePart₂ k c) :=
  form_of (iE w) (fun a => by rw [tw_dp]; exact hV _ (form_tw (iE w) h a))
    fun γ hγ x => by funext p; simp only [degreePart₂, h.1.inv γ hγ x]
theorem isSmoothForm_smul {f : G × Gf → ℝ} (hf : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) (hc : IsSmoothForm S c) :
    IsSmoothForm S fun x => (f x : ℂ) • c x := fun y =>
  UnitaryBaseChange.IsLocallySmoothRestriction.pi fun p => ((hf y).comp (f := Complex.ofReal) Complex.ofRealCLM.contDiff).mul ((hc y).app p)
theorem leib (h : Form w Γ L c) {f : G × Gf → ℝ} (hf : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y))
    (hV : ∀ u, LocallySymmetricDeRham.Form S ⊥ L u → LocallySymmetricDeRham.dExt S (fun x => (f x : ℂ) • u x) = fun x => (f x : ℂ) • LocallySymmetricDeRham.dExt S u x +
        ∑ i, ((deriv (fun t => f (x.1 * S.ex (S.Y i) t, x.2)) 0 : ℝ) : ℂ) • eps ℂ i *ᵥ u x) :
    dExt w (fun x => (f x : ℂ) • c x) = fun x => (f x : ℂ) • dExt w c x +
      ∑ i, ((deriv (fun t => f (x.1 * S.ex (S.Y i) t, x.2)) 0 : ℝ) : ℂ) • (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ c x := by
  refine tw_inj (iE (Gf := Gf) w).fr fun a => ?_
  have e : tw w.W (fun x => (f x : ℂ) • c x) a = fun x => (f x : ℂ) • tw w.W c a x := by
    funext x
    exact twistVec_smul _ _ _ _
  rw [(iE w).cm _ (isSmoothForm_smul hf h.2), e, hV _ (form_tw (iE w) h a), ← (iE w).cm c h.2 a]
  funext x
  show _ = twistVec (w.W x.1) _ a
  simp only [twistVec_add, twistVec_smul, twistVec_sum, twistVec_kronecker_one_mulVec]
  rfl
end CoefficientFormLeibniz
open DualCoefficientSmoothness TwistedDerivativePairing FlatFrameDerivative IntertwiningFrame FormSmoothnessContinuity CoefficientIntegrationByParts LevelChangeExactness CoefficientFormLeibniz in
theorem calc_holds : Calc := by
  intro G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hG Γ L
  have vc := LocallySymmetricDeRham.calc_holds G A ι κ Gf S hG ⊥ L
  have vB := vc.2.1
  refine ⟨fun c c' s h h' => ⟨form_add w h h' s,
      I_lin (iE w) (fun u u' a b => (vc.1 u u' s a b).2.1) (form_add w h h' s).2 h h',
      I_lin (iC w) (fun u u' a b => (vc.1 u u' s a b).2.2) (form_add w h h' s).2 h h'⟩,
    fun c h => ?_, fun ho c h => cont0 w ho h, fun L' ho ho' hK hl hχ c h => ⟨form_down w hl hχ h, exact_of_exact_sublevel w ho' hK hl hχ h⟩,
    fun g hg ho => ?_⟩
  · have fd : Form w Γ L (dExt w c) := I_form (iE w) (fun u hu => (vB u hu).1) (dExt_inv w h.1.inv) h
    have fc : Form w Γ L (dCod w c) := I_form (iC w) (fun u hu => (vB u hu).2.1) (dCod_inv w h.1.inv) h
    refine ⟨fd, fc, I_sq (iE w) (fun u hu => (vB u hu).2.2.1) fd.2 h, I_sq (iC w) (fun u hu => (vB u hu).2.2.2.1) fc.2 h,
      fun hc => ⟨cpt_dExt w hc, cpt_dCod w hc⟩, fun k hk => ⟨I_deg (iE w) (fun u hu => ((vB u hu).2.2.2.2.2.1 k · |>.1)) h hk,
        I_deg (iC w) (fun u hu => ((vB u hu).2.2.2.2.2.1 k · |>.2.1)) h hk,
        fun k0 => I_van (iC w) (fun u hu hk' => (vB u hu).2.2.2.2.2.1 k hk' |>.2.2 k0) h hk⟩, fun k => ?_, fun t ht => ?_,
      fun t ht => I_ideal (iE w) (fun u hu => (vB u hu).2.2.2.2.2.2.2.2.1 t ht) h,
      fun f hf _ => leib w h hf fun u hu => (vB u hu).2.2.2.2.2.2.2.2.2 f hf ‹_›⟩
    · have fp : Form w Γ L (degreePart₂ k c) := form_dp w (fun u hu => (vB u hu).2.2.2.2.2.2.1 k) h
      have fp1 : Form w Γ L (degreePart₂ (k + 1) c) := form_dp w (fun u hu => (vB u hu).2.2.2.2.2.2.1 (k + 1)) h
      exact ⟨fp, I_prj (iE w) (fun u hu => dExt_prj hu k) fp.2 h.2, I_prj (iC w) (fun u hu => dCod_prj hu k) fp1.2 h.2⟩
    · have fh := form_heckeActionForm w ht h
      exact ⟨fh, hecke_comm_of_scalar_comm (iE w) (fun u hu => ((vB u hu).2.2.2.2.2.2.2.1 t ht).2.1) fh.2 h,
        hecke_comm_of_scalar_comm (iC w) (fun u hu => ((vB u hu).2.2.2.2.2.2.2.1 t ht).2.2.1) fh.2 h, compactSupport_heckeActionForm t⟩
  · subst hg
    exact ⟨fun c c' h h' hs => ibp w g ho h h' hs, fun c h hs => pos w g ho h hs⟩
end AutomorphicCohomology
end
end
