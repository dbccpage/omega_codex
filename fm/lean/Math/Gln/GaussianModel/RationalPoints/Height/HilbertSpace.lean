import Gln.GaussianModel.RationalPoints.Height.Pairing
import Gln.GaussianModel.RationalPoints.Height.GramMatrix

noncomputable section
namespace GaussianFoundations.Points
open Point ComplexConjugate
open scoped InnerProductSpace

namespace Height
variable (k : Type) [Field k] [Ground k] (L : Lin) [World L] [Module k L.M] [Scalars k L]

theorem exists_space : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (v : {A : L.Sub (Fin 4) // Bdl (ofLine k A line)} → H),
    (∀ A B, ⟪v A, v B⟫_ℂ = (ofLine k A.1).pairing (ofLine k B.1)) ∧ Dense (Submodule.span ℂ (Set.range v) : Set H) :=
  exists_gram _ (fun A B => conj_pairing A.2 B.2) fun s => pairing_nonneg (P := fun j : s => ofLine k j.1.1) (·.1.2)

irreducible_def Space : Type := (exists_space k L).choose

private theorem spec : ∃ (_ : NormedAddCommGroup (Space k L)) (_ : InnerProductSpace ℂ (Space k L)) (v : Point k L → Space k L), CompleteSpace (Space k L) ∧
    (∀ P Q : Point k L, Bdl (P line) → Bdl (Q line) → ⟪v P, v Q⟫_ℂ = P.pairing Q) ∧ Dense (Submodule.span ℂ (v '' {P | Bdl (P line)}) : Set (Space k L)) := by
  classical
  rw [Space_def]
  obtain ⟨a, b, c, v, e, d⟩ := (exists_space k L).choose_spec
  refine ⟨a, b, fun P => if h : Bdl (P line) then v ⟨P line, by simpa⟩ else 0, c, fun P Q p q => by simp [p, q, e], d.mono (Submodule.span_mono ?_)⟩
  rintro _ ⟨A, rfl⟩
  exact ⟨_, A.2, sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℂ).1 (by simp only [A.2, dite_true, inner_sub_left, inner_sub_right, e, ofLine_line, sub_self]))⟩

instance : NormedAddCommGroup (Space k L) := (spec k L).choose
instance : InnerProductSpace ℂ (Space k L) := (spec k L).choose_spec.choose
instance : CompleteSpace (Space k L) := (spec k L).choose_spec.choose_spec.choose_spec.1

end Height

namespace Point
variable {k : Type} [Field k] [Ground k] {σ : Type} [Fintype σ] {L : Lin} [World L] [Module k L.M] [Scalars k L] {P Q : Point k L}

def cls : Point k L → Height.Space k L := (Height.spec k L).choose_spec.choose_spec.choose

theorem inner_cls (p : Bdl (P line)) (q : Bdl (Q line)) : ⟪P.cls, Q.cls⟫_ℂ = P.pairing Q := (Height.spec k L).choose_spec.choose_spec.choose_spec.2.1 P Q p q

theorem dense_cls : Dense (Submodule.span ℂ (cls '' {P : Point k L | Bdl (P line)}) : Set (Height.Space k L)) :=
  (Height.spec k L).choose_spec.choose_spec.choose_spec.2.2

theorem _root_.GaussianFoundations.Points.Height.Space.ext {u v : Height.Space k L} (h : ∀ P : Point k L, Bdl (P line) → ⟪P.cls, u⟫_ℂ = ⟪P.cls, v⟫_ℂ) : u = v := by
  have := ContinuousLinearMap.ext_on (f := innerSL ℂ u) (g := innerSL ℂ v) dense_cls (by rintro _ ⟨P, p, rfl⟩; simpa using congrArg conj (h P p))
  exact ext_inner_right ℂ (DFunLike.congr_fun this)

theorem norm_cls_sq (p : Bdl (P line)) : ‖P.cls‖ ^ 2 = (P.pairing P).re := by rw [← inner_cls p p]; exact norm_sq_eq_re_inner (𝕜 := ℂ) _

theorem variance_eq (p : Bdl (P line)) : P.variance = P.canonical - ‖P.cls‖ ^ 2 := by rw [norm_cls_sq p, variance]

theorem norm_cls_le (p : Bdl (P line)) : ‖P.cls‖ ^ 2 ≤ P.canonical := sub_nonneg.1 (variance_eq p ▸ variance_nonneg p)

theorem cls_of_neutral (h : Neutral (P line)) : P.cls = 0 := by simpa [canonical_of_neutral h] using norm_cls_le h.1

@[simp] theorem cls_zero : (0 : Point k L).cls = 0 := cls_of_neutral zero_mem

theorem cls_copy (p : Bdl (P line)) (g) : (P.copy g).cls = P.cls :=
  Height.Space.ext fun _ q => by rw [inner_cls q p, inner_cls q (bundle_copy_line p g), pairing_copy_right q p]

theorem cls_comb {P : σ → Point k L} (h : ∀ j, Bdl (P j line)) (d : OnDistinctSites P) (a) : (comb a P).cls = ∑ j, (a j : ℂ) • (P j).cls :=
  Height.Space.ext fun _ q => by simp only [inner_cls q (d.joint.comb_mem h a), pairing_comb h d q, inner_sum, inner_smul_right, inner_cls q (h _)]

theorem cls_smul (p : Bdl (P line)) (a : GaussianInt) : (a • P).cls = (a : ℂ) • P.cls := by
  rw [← comb_unit, cls_comb (fun _ => p) Subsingleton.pairwise]; simp

theorem cls_nsmul (p : Bdl (P line)) (n : ℕ) : (n • P).cls = (n : ℂ) • P.cls := by simp [← natCast_smul, cls_smul p]

theorem cls_neg (p : Bdl (P line)) : (-P).cls = -P.cls := by simp [← Point.neg_one_smul, cls_smul p]

theorem cls_add (p : Bdl (P line)) (q : Bdl (Q line)) (i : Indep (P line) (Q line)) : (P + Q).cls = P.cls + Q.cls := by
  simpa [(joint_of_indep i).comb_pair] using cls_comb (P := ![P, Q]) (by simp [p, q]) (on_distinct_sites_pair.2 i) ![1, 1]

theorem cls_sub (p : Bdl (P line)) (q : Bdl (Q line)) (i : Indep (P line) (Q line)) : (P - Q).cls = P.cls - Q.cls := by
  rw [sub_def, cls_add p (neg_mem q) (Indep.symm (neg_mem (K := Apart _) i.symm)), cls_neg q, sub_eq_add_neg]

theorem canonical_comb_eq {P : σ → Point k L} (h : ∀ j, Bdl (P j line)) (d : OnDistinctSites P) (a) :
    (comb a P).canonical = ‖∑ j, (a j : ℂ) • (P j).cls‖ ^ 2 + ∑ j, ‖(a j : ℂ)‖ ^ 2 * (P j).variance := by
  rw [canonical_comb h d, degree_eq, norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]; congr 1
  · simp only [inner_sum, inner_smul_left, inner_smul_right, inner_cls (h _) (h _), Herm.sq_apply, map_mul, GaussianInt.toComplex_star, mul_assoc,
      mul_left_comm, RCLike.re_to_complex]
  · simp [Complex.sq_norm, Complex.normSq_apply]

end Point
end GaussianFoundations.Points
