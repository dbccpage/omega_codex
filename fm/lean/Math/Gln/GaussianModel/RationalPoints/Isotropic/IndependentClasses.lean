import Gln.GaussianModel.RationalPoints.Isotropic.Defs
import Gln.GaussianModel.RationalPoints.Isotropic.SymmetryBreaking
import Gln.GaussianModel.RationalPoints.Isotropic.DiagonalSequence

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Galois Filter Topology Point Zeros
open scoped InnerProductSpace
variable {k k' : Type} [Field k] [Ground k] [Field k'] [Ground k'] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k' L.M] [Scalars k' L]

theorem window_copy {P : Point k L} {u : Label L Prop} (i : u.Inv (P line)) (g) : (P.copy g).window (u.image (perm g)) = (P.window u).copy g :=
  Point.ext (by rw [window_apply (by simpa), hom_apply, hom_apply, window_apply i]; simp [← hom_apply (perm g).toHom (P := (0 : Point k L))])

theorem pairing_congr (i : ∀ v : L.M, (Ground.i : k) • v = (Ground.i : k') • v) {P Q : Point k L} {P' Q' : Point k' L} (p : P line = P' line)
    (q : Q line = Q' line) (b : Bdl (P line)) (b' : Bdl (Q line)) : P.pairing Q = P'.pairing Q' := by
  have add {Q : Point k L} {Q' : Point k' L} (d : Indep (P line) (Q line)) (q : Q line = Q' line) : (P + Q).canonical = (P' + Q').canonical :=
    canonical_congr (by rw [← (isSum_iff.1 ((isSum_add d).change p q (change_line (k' := k') _).symm)).2, change_line])
  obtain ⟨g, d⟩ := exists_indep (P line) (Q line)
  rw [← hom_apply] at d
  have e : Q.copy g line = Q'.copy g line := by simp [q]
  have a : Bdl (P' line) := p ▸ b; have a' : Bdl (Q' line) := q ▸ b'
  rw [← pairing_copy_right b b' g, ← pairing_copy_right a a' g, ← polar_eq b (bundle_copy_line b' g) d,
    ← polar_eq a (bundle_copy_line a' g) (p ▸ e ▸ d), polar, polar, add d e, canonical_congr p, canonical_congr e,
    add (smul_mem (K := Apart _) _ d.symm).symm]
  rw [← isTurn_iff.1 ((isTurn_smul _).change i e (change_line (k' := k') _).symm), change_line]

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [Module k L'.M] [Scalars k L'] [c.C.toClass.HasScalars k] (Γ : Flat c L') [Γ.KeepsScalars k]

theorem continuous_of_pairing {P : Point k L'} (o : P.Over Γ.K) {φ : Z → ℂ} (cont : Continuous φ) (h : ∀ z, (Γ.move z P).pairing P = φ z.lim) :
    Γ.Continuous P := by
  have e z : dist (Γ.move z P).cls P.cls = √(Z.exp z.lim * ‖P.cls‖ ^ 2 - 2 * (φ z.lim).re + ‖P.cls‖ ^ 2) := by
    rw [← h, ← inner_cls (Γ.over_move z o).2 o.2, ← (Γ.dilates z).norm_sq o, ← RCLike.re_to_complex, ← norm_sub_sq, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  refine ⟨o, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  simp only [e]
  exact (Continuous.tendsto' (f := fun z => √(Z.exp z * ‖P.cls‖ ^ 2 - 2 * (φ z).re + ‖P.cls‖ ^ 2)) (by fun_prop) 1 0
    ((e 1).symm.trans (by rw [Γ.move_one o, dist_self]))).comp tendsto_comap

variable (sw : c.C.HasSwaps) (closed : c.C.SolvesCocycles) {n : Type} [Fintype n] {d : ℕ} {π : Z → Matrix n n ℂ} (cont : Continuous π)
include sw closed cont

theorem HasIsotropic.exists_points (h : HasIsotropic k c d π) : ∃ (R : Fin d → Point k L') (f : Fin d → Fin d → Matrix n n ℂ →ₗ[ℝ] ℂ),
    (Matrix.of fun j l => f j l (π 1)).det ≠ 0 ∧ (∀ j, (R j).Over Γ.K) ∧ ∀ j l z, (Γ.move z (R j)).pairing (R l) = √(Z.exp z.lim) * f j l (π z.lim) := by
  obtain ⟨I, 𝒰, _, K, _, _, _, Λ, _, P, G, h⟩ := h
  have co := Λ.copious c.C.ample.1
  obtain ⟨B, B', p, u, disj, t, w, det⟩ := G.exists_windows co (Λ.solvesCocycles sw closed) h.strict
  choose f one all using fun j l => h.pairing disj t (w j).1 (w l).2
  have i j := (w j).1.inv h.preserves (On.compl h.on (G.disjoint_sites (Set.disjoint_singleton_right.2 fun m => nomatch (w j).1.frozen _ m)))
  have m j := (w j).1.mem ((Λ.copious (copious_alg c)).1.inf closed_neutral) (fun _ _ => h.neutral _ _) (inf_le_left.trans (Λ.C_le c))
  have r j := window_mem (i j) h.rational fun V => ⟨(m j V).1, (m j V).2.1⟩
  obtain ⟨R, k⟩ := exists_sample Γ r (fun j => h.taut.window (i j) fun V => (m j V).2) (φ := fun j l z => √(Z.exp z) * f j l (π z))
    (fun j l => by have := (f j l).continuous_of_finiteDimensional; fun_prop) fun j l z ζ t => by
      rw [← all j l t, window_copy (i l), pairing_copy_right ((CopyLimit.dilates t).bundle_push_line (r j) (r j).2) (r l).2]
  exact ⟨R, f, by simpa only [one, Label.image_apply], k⟩

variable [Module k' L'.M] [Scalars k' L'] [c.C.toClass.HasScalars k'] [Γ.KeepsScalars k']

theorem HasIsotropic.exists_classes (h : HasIsotropic k' c d π) (i : ∀ v : L.M, (Ground.i : k') • v = (Ground.i : k) • v) :
    ∃ v : Fin d → Γ.H k, LinearIndependent ℂ v ∧ ∀ j, ∃ f : Matrix n n ℂ →ₗ[ℝ] ℂ, ∀ z, ⟪(Γ.rep k).U z (v j), v j⟫_ℂ = f (π z) := by
  obtain ⟨R, f, det, o, e⟩ := h.exists_points Γ sw closed cont
  have : scalar L (Ground.i : k') = scalar L (Ground.i : k) := by ext; simp [i]
  have := (Γ.to_scalar (Ground.i : k')).unique (this ▸ Γ.to_scalar (Ground.i : k))
  have i (v : L'.M) : (Ground.i : k') • v = (Ground.i : k) • v := mem_scalar.1 (this.le (x := Sum.elim (fun _ => v) fun _ => _) (mem_scalar.2 rfl))
  have o' j : ((R j).change k).Over Γ.K := over_iff.2 (by simpa using over_iff.1 (o j))
  replace e j l z := (pairing_congr i (P' := Γ.move z ((R j).change k)) (by rw [Γ.move_apply (o j), Γ.move_apply (o' j), change_line]) (change_line _).symm
    (Γ.over_move z (o j)).2 (o l).2).symm.trans (e j l z)
  have cR j := continuous_of_pairing Γ (o' j) (φ := fun z => √(Z.exp z) * f j j (π z)) (by have := (f j j).continuous_of_finiteDimensional; fun_prop) (e j j)
  have q j l z : ⟪(Γ.rep k).U z (Γ.cls ((R j).change k)), Γ.cls ((R l).change k)⟫_ℂ = f j l (π z) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (sqrt_exp_pos z).ne') ((Γ.pairing_move (.const z) (o' j) (cR l)).symm.trans (e j l _))
  refine ⟨fun j => Γ.cls ((R j).change k), Matrix.linearIndependent_of_det_gram_ne_zero ?_, fun j => ⟨_, q j j⟩⟩
  have one v : (Γ.rep k).U 1 v = v := ((Γ.rep k).U 1).injective (by simpa using ((Γ.rep k).U_mul 1 1 v).symm)
  simpa [← q, Matrix.gram, one] using det

end GaussianFoundations.Points.Isotropic
