import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Values
import Gln.GaussianModel.QuaternionForms.Threefold.Curve.Defs

noncomputable section
namespace QuaternionForms
open Walls Circles Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal Quaternion

variable {B B' B'' R R' R'' ι ι' ι'' : Type} [NRing B] [NRing R] [Fintype ι] [NRing B'] [NRing R'] [Fintype ι'] [NRing B''] [NRing R''] [Fintype ι'']

@[irreducible] def Variety.Ω (Z : Variety B R ι) (y : Pt B) (c : Multiset (Form (Z.space y))) (φ f g : Z.space y → ℝ) : ℍ := value y (circ ⟨Z⟩ c φ f g)

@[irreducible] def Pt.algebra (y : Pt B) : Subalgebra ℝ ℍ := Algebra.adjoin ℝ (range fun a : Symbol y => value y a.circ)

variable {y : Pt B} {y' : Pt B'} {y'' : Pt B''} [y.IsAnchored] [y'.IsAnchored] [y''.IsAnchored]

namespace Walls.Circles

abbrev Var.Ω (V : Var y) := V.Z.Ω y

omit [y.IsAnchored] in
theorem Ω_eq (Z : Variety B R ι) (c φ f g) : Z.Ω y c φ f g = value y (circ ⟨Z⟩ c φ f g) := by rw [Variety.Ω]

theorem isValue : IsValue (value y) := value_spec.1

def symbol (Z : Variety B R ι) {c φ f g} (t : Tests (Z.coords y) φ (.mul f g ::ₘ c)) : Symbol y :=
  ⟨⟨Z⟩, c, φ, f, g, (tests_cons_iff.1 t).2, fun x m => ((tests_cons_iff.1 t).1 x m).1, fun x m => ((tests_cons_iff.1 t).1 x m).2⟩

theorem Symbol.green (a : Symbol y) (k : Carries a.V.H a.φ a.f) (e : AreHessians a.V.H a.c (tsupport a.φ)) : (a * star a).Γ = -a.Γ ^ 2 / 2 := by
  obtain ⟨P, p, q, h, -⟩ := exists_pair a.V a.V
  rw [Γ_mul a (star a) h]
  obtain ⟨V, c, φ, f, g, t, a, b⟩ := a
  change P.I (φ ∘ p * φ ∘ q) (.mul (g ∘ p) (g ∘ q) ::ₘ .mul (f ∘ p) (f ∘ q) ::ₘ (c.map (.comap p) + c.map (.comap q))) = -V.I φ (.mul f g ::ₘ c) ^ 2 / 2
  dsimp only at k e p q h
  have sm (p q : Map V P) {f} (a : SmoothOn V.H f (tsupport φ)) : SmoothOn P.H (f ∘ p * f ∘ q) (tsupport (φ ∘ p * φ ∘ q)) :=
    fun x m => (p.left a x m).mul (q.right a x m)
  have z {p q : Map V P} (h : IsPair p q) {f g} (a : SmoothOn V.H f (tsupport φ)) (b : SmoothOn V.H g (tsupport φ)) :
      P.I (φ ∘ p * φ ∘ q * f ∘ q) (.mul (g ∘ p) (g ∘ q) ::ₘ .hess (f ∘ p) ::ₘ (c.map (.comap p) + c.map (.comap q))) = 0 := by
    by_cases n : c.card + 1 = V.dim
    · exact p.legs {(g, g ∘ q)} (c.map (.comap q)) ((tmul (p.left b) (q.right b) (tests_hessian_cons (p.left a) (h.tests_mul_comp t t))).mul_smoothOn (q.right a)) (tests_hessian_cons a t)
        (fun m => p.mem_left (tsupport_mul_subset_left m)) (by simp [b]) (by simp [-Multiset.add_cons]) (by simp; omega)
    · exact P.card (by simp [h.dim]; omega)
  have side {p q : Map V P} (h : IsPair p q) : P.I (φ ∘ p * φ ∘ q * f ∘ q) (.hess (f ∘ p) ::ₘ .hess (g ∘ p * g ∘ q) ::ₘ
      (c.map (.comap p) + c.map (.comap q))) = V.I φ (.mul f g ::ₘ c) ^ 2 := by
    have u : φ * f = f := funext fun x => by by_cases n : φ x = 1; simp [n]; simp [((k.zero n).filter_mono nhds_le_boxes).eq_of_nhds]
    have i := h.inter ((tests_hessian_cons a t).mul_smoothOn b) ((tests_hessian_cons b t).mul_smoothOn a)
    have j := h.inter (tests_hessian_cons b (tests_hessian_cons a t)) (t.mul_smoothOn (f := f * g) fun x m => (a x m).mul (b x m))
    have n : V.I φ (.hess g ::ₘ .hess f ::ₘ c) * V.I (φ * (f * g)) c = 0 := by
      by_cases n : c.card = V.dim
      exacts [mul_eq_zero_of_left (V.card (by simp; omega)) _, mul_eq_zero_of_right _ (V.card n)]
    rw [Multiset.cons_swap, P.rules.hess_mul ((tests_hessian_cons (p.left a) (h.tests_mul_comp t t)).mul_smoothOn (q.right a)) (fun x m => p.left b x (tsupport_mul_subset_left m))
      fun x m => q.right b x (tsupport_mul_subset_left m), z h a b, V.rules.green k b e, neg_sq, sq, mul_zero, add_zero]
    conv_rhs at i => rw [u, ← V.rules.parts k b e]
    rw [← i, ← add_zero (P.I ((φ * g) ∘ p * _) _), ← j.trans n]
    congr 2 <;> simp [Pi.mul_comp] <;> ring
  have K : Carries P.H (φ ∘ p * φ ∘ q) (f ∘ p * f ∘ q) := by
    refine ⟨(h.tests_mul_comp t t).1, sm p q a, fun {x} n => ?_⟩
    by_cases i : φ (p x) = 1
    · exact ((q.pulls.tendsto x).eventually (k.zero (by simpa [i] using n))).mono fun _ => mul_eq_zero_of_right _
    · exact ((p.pulls.tendsto x).eventually (k.zero i)).mono fun _ e => mul_eq_zero_of_left e _
  have T := tests_hessian_cons (sm p q b) (h.tests_mul_comp t t)
  have := P.rules.parts (g := 1) (c := .hess (g ∘ p * g ∘ q) ::ₘ (c.map (.comap p) + c.map (.comap q))) K (fun _ _ => smoothAt_const) <| by
    simp only [AreHessians, Multiset.forall_mem_cons, Multiset.mem_add, or_imp, forall_and, Multiset.forall_mem_map_iff]
    exact ⟨sm p q b, fun a i x m => (e a i _ (p.mem_left m)).comap p.pulls, fun a i x m => (e a i _ (q.mem_right m)).comap q.pulls⟩
  have s := side h.symm
  have z' := z h.symm b a
  rw [P.rules.mul_comm ((tmul (q.left a) (p.right a) (tests_hessian_cons (q.left b) (h.symm.tests_mul_comp t t))).mul_smoothOn (p.right b))] at z'
  rw [mul_comm (φ ∘ q), add_comm] at s z'
  rw [mul_comm (g ∘ q)] at s
  rw [P.rules.hess_affine (h := 1) ⟨K.isTest_right, fun a i x m => T.smooth a i x (K.tsupport_subset m)⟩ fun _ _ => affineAt_const, mul_one,
    P.rules.hess_mul T (p.left a) (q.right a), s, side h, Multiset.cons_swap,
    P.rules.hess_mul (tmul (p.left a) (q.right a) (h.tests_mul_comp t t)) (p.left b) (q.right b), Multiset.cons_swap, z', Multiset.cons_swap, z h b a] at this
  linarith

end Walls.Circles

namespace Variety
variable (Z : Variety B R ι) {c : Multiset (Form (Z.space y))} {φ f g : Z.space y → ℝ} {U : Set (Z.space y)}

theorem Ω_mem : Z.Ω y c φ f g ∈ y.algebra := by
  rw [Ω_eq, Pt.algebra]
  exact Algebra.span_le_adjoin ℝ _ (value_spec.2.2.2 _)

theorem re_Ω (t : Tests (Z.coords y) φ (.mul f g ::ₘ c)) : (Z.Ω y c φ f g).re = Z.inter y φ (.mul f g ::ₘ c) := by
  rw [Ω_eq]
  exact isValue.trace (symbol Z t)

theorem star_Ω (t : Tests (Z.coords y) φ (.mul f g ::ₘ c)) : star (Z.Ω y c φ f g) = Z.Ω y c φ g f := by
  simp only [Ω_eq]
  exact isValue.star (symbol Z t)

theorem Ω_of_card (t : Tests (Z.coords y) φ (.mul f g ::ₘ c)) (n : c.card + 1 ≠ Fintype.card ι) : Z.Ω y c φ f g = 0 :=
  (Ω_eq ..).trans ((congrArg _ ((symbol Z t).circ_eq_zero n)).trans (map_zero _))

theorem measure_Ω : IsMeasureOn (Z.Ω y c · f g) {x | ∀ q ∈ Form.mul f g ::ₘ c, q.SmoothAt (Z.coords y) x} := by
  intro K s k
  obtain ⟨S, e, h⟩ := (value_spec (y := y)).2.1
  have m : tsupport (K.indicator (1 : Z.space y → ℝ)) ⊆ K := closure_minimal support_indicator_subset k.isClosed
  replace s (x) (m : x ∈ K) := Multiset.forall_mem_cons.1 (s m)
  have (T : Finset S) : IsMeasureOn (fun ψ => ∑ u ∈ T, circ ⟨Z⟩ c (K.indicator 1 * ψ) f g u.1 • e u) K := by
    induction T using Finset.cons_induction with
    | empty => exact .zero
    | cons u T _ i =>
      simp only [Finset.sum_cons]
      exact ((((isCurrent_circ (V := ⟨Z⟩) (isTest_indicator k.measurableSet subset_rfl k) (fun x n => (s x (m n)).1.1) (fun x n => (s x (m n)).1.2)
        u.1).measure c).mono fun x n => (s x n).2).clm (.toSpanSingleton ℝ (e u))).add i
  obtain ⟨μ, p, a, b, i, j⟩ := this .univ K subset_rfl k
  refine ⟨μ, p, a, b, i, fun φ t n => .trans ?_ (j φ t n)⟩
  have : K.indicator 1 * φ = φ := funext fun x => by by_cases m : x ∈ K; simp [m]; simp [image_eq_zero_of_notMem_tsupport (mt (@n x) m)]
  simp only [this, Ω_eq, h]

theorem isCurrent_Ω (a : ℍ) (t : Tests (Z.coords y) φ {.mul f g}) : IsCurrent (Z.coords y) fun ψ c => (a * Z.Ω y c (φ * ψ) f g).re := by
  simp only [Ω_eq]
  exact ((value_spec (y := y)).2.1.comp (τ ∘ₗ .mulLeft ℝ a)).isCurrent (V := ⟨Z⟩) (isCurrent_circ t.1 (symbol Z (c := 0) t).left (symbol Z (c := 0) t).right)

theorem _root_.QuaternionForms.Walls.Circles.tests_of_isCut_of_testOn {Z : Variety B R ι} {c φ U} (p : IsCut (Z.coords y) c U) (t : TestOn φ U) : Tests (Z.coords y) φ c :=
  ⟨t.1, fun q n x m => (p q n x (t.2 m)).smoothAt⟩

theorem exists_cut (o : IsRegion (Z.coords y) U) (p : IsCut (Z.coords y) c U) :
    ∃ Y : Cut (Z.coords y) U, Y.Ω = Z.Ω y c ∧ Y.Δ = fun φ f => Z.inter y φ (.hess f ::ₘ c) := by
  have C := Z.rules y
  refine ⟨⟨Z.Ω y c, fun φ f => Z.inter y φ (.hess f ::ₘ c), o, fun f g => Z.measure_Ω.mono ?_, fun f => (C.measure _).mono ?_,
    fun t a b => Z.star_Ω (tmul a b (tests_of_isCut_of_testOn p t)), fun {κ _ φ f} x t q a => ?_, fun t => C.hess_affine (tests_of_isCut_of_testOn p t),
    fun {κ _ _ φ f h Φ} t a d e => ⟨fun g b => ?_, ?_⟩, fun {φ K} t k => ?_⟩, rfl, rfl⟩
  iterate 2 exact fun x m => Multiset.forall_mem_cons.2 ⟨m.2, fun q n => (p q n x m.1).smoothAt⟩
  · by_cases n : c.card + 1 = Fintype.card ι
    · simp only [Ω_eq]
      exact (value_spec (y := y)).2.2.1 κ _ x ⟨⟨Z⟩, c, φ, f, n, tests_of_isCut_of_testOn p t, q, fun q n x m => p q n x (t.2 m), a, rfl⟩ fun _ => trivial
    · simp [Z.Ω_of_card (tmul (a _) (a _) (tests_of_isCut_of_testOn p t)) n]
  · simp only [Ω_eq, circ_chain (V := ⟨Z⟩) (tests_of_isCut_of_testOn p t) a d e b, map_sum]
  · rw [(C.chain (tests_of_isCut_of_testOn p t) a d e).2]
    have D (i) {Φ : (κ → ℝ) → ℝ} (d : ContDiff ℝ (⊤ : ℕ∞) Φ) : ContDiff ℝ (⊤ : ℕ∞) (pd i Φ) := (d.fderiv_right (by simp)).clm_apply contDiff_const
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Z.re_Ω ((tmul (a i) (a j) (tests_of_isCut_of_testOn p t)).mul_smoothOn
      fun x m => ((smoothAt_pi (u := fun x i => h i x)).2 (a · x m)).comp (D i (D j d)))).symm)
  refine (C.energy_le (tests_of_isCut_of_testOn p t) k).imp fun _ l h ε a b => .trans (le_of_eq ?_) (l h ε a b)
  have s : SmoothOn (Z.coords y) h (tsupport φ) := fun x m => AffineAt.smoothAt ⟨K, k x m, a⟩
  rw [eq_real (Z.star_Ω (tmul s s (tests_of_isCut_of_testOn p t))), τ_eq, Z.re_Ω (tmul s s (tests_of_isCut_of_testOn p t))]
  simp [norm_smul]

def cut (o : IsRegion (Z.coords y) U) (p : IsCut (Z.coords y) c U) : Cut (Z.coords y) U := (Z.exists_cut o p).choose

variable (o : IsRegion (Z.coords y) U) (p : IsCut (Z.coords y) c U)

@[simp] theorem cut_Ω : (Z.cut o p).Ω = Z.Ω y c := (Z.exists_cut o p).choose_spec.1
@[simp] theorem cut_Δ : (Z.cut o p).Δ φ f = Z.inter y φ (.hess f ::ₘ c) := congr($((Z.exists_cut o p).choose_spec.2) φ f)

theorem isCurve_cut (h : AreHessians (Z.coords y) c U) : (Z.cut o p).IsCurve := by
  intro φ f g k s b
  have t := tmul k.smooth b (tests_of_isCut_of_testOn p ⟨k.1, s⟩)
  have e : AreHessians (Z.coords y) c (tsupport φ) := fun q n x m => h q n x (s m)
  have := isValue.trace (symbol Z t * star (symbol Z t))
  rw [(symbol Z t).green k e, isValue.mul, ← isValue.star, ← isValue.trace, show value y (symbol Z t).circ = _ from (Ω_eq Z c φ f g).symm] at this
  rw [cut_Ω, cut_Δ, ← (Z.rules y).green k b e, ← Z.re_Ω t]
  generalize Z.Ω y c φ f g = x at this
  refine sub_eq_zero.1 (Quaternion.normSq_eq_zero.1 ?_)
  rw [Quaternion.normSq_def']
  simp at this ⊢
  linarith

end Variety
end QuaternionForms
