import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.PointIdeal
import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.LinearSystems

noncomputable section
namespace GaussianFoundations.Points.Construction.Modules
open Filter LineBundle Module
variable {k : Type} [Field k] [Ground k] [CharZero k]

def dualHom : M k →+ Pic (M k) := .mk' (fun p => (dual p).cls) dual_add

theorem dual_two (q : M k) : (dual (2 • q)).cls = (two k).cls - (ofMap (· - q)).cls := by
  classical
  obtain ⟨⟨o, _⟩, y : coord o 3 ≠ 0⟩ := (eventually_coord (k := k)).exists
  have n : o ≠ -o := fun e => y (CharZero.eq_neg_self_iff.1 ((congrArg (coord · 3) e).trans (coord_neg' _)))
  have key (q : M k) : (ofMap (· - q)).cls = (ofPoint (q + o)).cls + (ofPoint (q + -o)).cls := by
    have d : (ofMap (· - q)).deg = 2 := by
      rw [← pull_ofMap (ψ := (· - q)) (by fun_prop) .id]
      simpa using deg_pull (ξ := two k) (φ := (· - q)) (by fun_prop) (-q) 1 (by simp [neg_add_eq_sub])
    have s : divOf {q + o, q + -o} = divOf {q + o} + divOf {q + -o} := by simp [divOf, n]
    obtain ⟨g, m, e⟩ := mem_scaled.1 ((LineBundle.vanishing_sec _ {q + o, q + -o}).le (mem_vanishing.2
      ⟨sub_mem (pencil_comp_mem (· - q) 1) (Submodule.smul_mem _ (pen o 1) (pencil_comp_mem (· - q) 0)), by simp [pencil_neg_eq, pencil_zero_eq_one_of_coord_ne_zero y]⟩))
    rw [← cls_mul, ← ofDiv_add, ← s]
    refine cls_eq_iff.2 ⟨g, m, fun p z => ?_⟩
    obtain rfl := (isSystem _).determined (S := {p}) (by simp [d, n]) g m (by simpa)
    simpa [show pen (0 : M k) = ![0, 1] from rfl] using congrFun e q
  have a := key 0; have b := dual_add q o; have c := dual_add q (-o)
  simp only [sub_zero, zero_add] at a
  rw [two_smul, dual_add, key, a]
  simp only [dual, cls_div] at b c ⊢; linear_combination (norm := abel) -b - c

theorem cover_dual (n : ℕ) (p : M k) : (cover n (dual p)).cls = (dual (n • p)).cls := by
  obtain ⟨q, rfl⟩ := nsmul_onto two_ne_zero p
  refine Eq.trans ?_ (map_nsmul dualHom n _).symm
  change _ = n • (dual (2 • q)).cls
  rw [cls_pull, dual_two, map_sub, ← cls_pull, ← cls_pull, pull_ofMap _ (by fun_prop), pull_ofMap _ (by fun_prop)]
  have c (q : M k) : (ofMap fun _ : M k => q).cls = 0 := by rw [← pull_ofMap (.const q) .id, cls_pull, Pic.pull_const]
  induction n with
  | zero => simp [c]
  | succ n h =>
    have := ofMap_cube (φ := fun s : M k => n • s) (by fun_prop) .id (.const (-q))
    simp only [succ_nsmul, ← sub_eq_add_neg, c] at this ⊢
    linear_combination (norm := abel) h + this

omit [CharZero k] in
theorem conic {s : M k} {X Y h} (e : 2 • s = M.mk X Y h) : s ≠ 0 ∧
    (3 * X ^ 2 - 1) * pen s 1 ^ 2 - 4 * X * pen s 1 - (X ^ 2 + 1) - 2 * Y * coord s 3 * (pen s 1 - X) = 0 := by
  classical
  rw [two_smul] at e
  obtain _ | ⟨x, y, c⟩ := s
  · cases e
  refine ⟨nofun, ?_⟩
  have n : y ≠ (curve k).negY x y := fun n => nomatch (WeierstrassCurve.Affine.Point.add_self_of_Y_eq (h₁ := c) n).symm.trans e
  obtain ⟨a, b⟩ := WeierstrassCurve.Affine.Point.some.inj ((WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := c) n).symm.trans e)
  have l := (eq_div_iff (sub_ne_zero.2 n)).1 (WeierstrassCurve.Affine.slope_of_Y_ne rfl n)
  generalize (curve k).slope x x y y = m at a b l
  have q := curve_equation.1 c.1
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, a] at b
  simp [curve] at a b l
  change (3 * X ^ 2 - 1) * x ^ 2 - 4 * X * x - (X ^ 2 + 1) - 2 * Y * y * (x - X) = 0
  linear_combination (2 * y * m + 3 * x ^ 2 - 1 - (X - x) ^ 2) * l + (2 * (x - X) - 4 * m ^ 2) * q - 4 * (x ^ 3 - x) * a + 2 * y * (x - X) * b

variable (k) in
theorem exists_thetas : ∃ (ξ : LineBundle (M k)) (A : Matrix (Fin 4) (Fin 4) k), ξ.deg = 1 ∧ Function.Injective A.mulVec ∧
    ∀ q ≠ 0, ∀ f ∈ (ξ * cover 2 (dual q)).sec, (fun i => f (half i)) ∈ k ∙ A.mulVec (coord q) := by
  obtain ⟨s, ms, es⟩ := mem_scaled.1 ((LineBundle.vanishing_sec _ {0}).le (mem_vanishing.2 ⟨pencil_mem_two_sec (k := k) 0, by simp⟩))
  obtain ⟨y, my, ey⟩ := mem_scaled.1 ((LineBundle.vanishing_sec _ {0}).le (mem_vanishing.2 ⟨coord_mem_two (k := k) 3, by simp⟩))
  replace es {p} (n : p ≠ 0) : s p = 1 := by simpa [theta, n, pencil_zero_eq_one n] using congrFun es p
  replace ey {p} (n : p ≠ 0) : y p = coord p 3 := by simpa [theta, n] using congrFun ey p
  have j : Function.Injective (half (k := k)) := Subtype.val_injective.comp halves_injective
  have ne {i} (n : i ≠ 0) : half (k := k) i ≠ 0 := j.ne n
  have y0 : y 0 ≠ 0 := fun z => by
    obtain ⟨o, n⟩ := (eventually_coord (k := k)).exists
    obtain rfl := (isSystem _).determined (S := Finset.univ.map ⟨_, j⟩) (by simp) y my (Finset.forall_mem_map.2 fun i _ => by
      obtain rfl | n := eq_or_ne i 0
      exacts [z, (ey (ne n)).trans (coord_halves i)])
    exact n (ey fun e => n (by rw [e]; rfl)).symm
  let A : Matrix (Fin 4) (Fin 4) k := !![-s 0, 0, 3 * s 0, -2 * y 0; -1, 0, -1, 0; -2, -4, 2, 0; -2, 4, 2, 0]
  have inj : Function.Injective A.mulVec := fun u v => by
    simp [A, funext_iff, Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; clear * - y0; have := Ground.two_ne (k := k); grind
  refine ⟨two k ^ 3 / ofPoint 0 / cover 2 (ofPoint 0), A, by simp [deg_pull_nsmul], inj, fun q n f m => ?_⟩
  obtain ⟨X, Y, h, rfl⟩ : ∃ X Y h, q = M.mk X Y h := by obtain _ | ⟨X, Y, h⟩ := q; exacts [(n rfl).elim, ⟨X, Y, curve_equation.1 h.1, rfl⟩]
  let G (p : M k) := s p * (pen p 1 * ((3 * X ^ 2 - 1) * pen p 1 - 4 * X * pen p 0) - pen p 0 * ((X ^ 2 + 1) * pen p 0)) -
    y p * (2 * Y * (pen p 1 - X * pen p 0))
  have S := pencil_mem_two_sec (k := k) 0; have T := pencil_mem_two_sec (k := k) 1
  have mG : G ∈ (two k ^ 3 / ofPoint 0).sec := sub_mem
    (mem_cast (LineBundle.mul_mem ms (sub_mem (LineBundle.mul_mem T (sub_mem (Submodule.smul_mem _ (3 * X ^ 2 - 1) T) (Submodule.smul_mem _ (4 * X) S)))
      (LineBundle.mul_mem S (Submodule.smul_mem _ (X ^ 2 + 1) S)))) (by rw [div_mul_eq_mul_div, pow_three]))
    (mem_cast (LineBundle.mul_mem my (Submodule.smul_mem _ (2 * Y) (sub_mem T (Submodule.smul_mem _ X S)))) (by rw [div_mul_eq_mul_div, ← pow_succ]))
  have val : (fun i => G (half i)) = A.mulVec (coord (.mk X Y h)) := funext fun i => by
    have p : pen (half (k := k) i) = _ := pencil_halves i
    have c : coord (half (k := k) i) 3 = 0 := coord_halves i
    simp only [G, p, show coord (.mk X Y h) = ![1, X, X ^ 2, Y] from rfl]
    obtain rfl | n := eq_or_ne i 0
    · simp [A, half]; ring
    rw [es (ne n), ey (ne n), c]; fin_cases i <;> first | exact (n rfl).elim | (simp [A]; try ring)
  obtain ⟨o, e : 2 • o = _⟩ := nsmul_onto two_ne_zero (M.mk X Y h)
  have t i : 2 • (o + half i) = M.mk X Y h := by rw [smul_add, two_smul_half, add_zero, e]
  obtain ⟨W, w, v⟩ := (two k ^ 3 / ofPoint 0).isSystem.vanishing (Finset.univ.map ⟨_, (add_right_injective o).comp j⟩)
  obtain ⟨g, a, b⟩ := mem_scaled.1 (v.le (mem_vanishing.2 ⟨mG, Finset.forall_mem_map.2 fun i _ => show G (o + half i) = 0 by
    obtain ⟨n, c⟩ := conic (t i)
    simp only [G, es n, ey n, pencil_zero_eq_one n]; linear_combination c⟩))
  obtain ⟨g', a', b'⟩ := mem_scaled.1 (v.le (mem_vanishing.2 ⟨mem_cast (g := fun p => f p * theta {M.mk X Y h} (2 • p))
    (LineBundle.mul_mem m (comp_mem ((DegreeZeroBundleFamily.standard k).mem (.mk X Y h)) fun p : M k => 2 • p)) (by simp [mul_assoc]),
    Finset.forall_mem_map.2 fun i _ => mul_eq_zero_of_right _ (theta_eq_zero.2 (Finset.mem_singleton.2 (t i)))⟩))
  obtain ⟨c, r⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (⟨g, a⟩ : W) fun z => coord_ne_zero (M.mk X Y h) (inj (by
    obtain rfl : g = 0 := congrArg Subtype.val z
    rw [← val, ← b]; ext; simp))).1 (by simpa using w.finrank_eq (by simp)) ⟨g', a'⟩
  obtain rfl : c • g = g' := congrArg Subtype.val r
  rw [mul_smul_comm, b] at b'
  exact Submodule.mem_span_singleton.2 ⟨c, funext fun i => by rw [← val]; simpa [two_smul_half, theta, n.symm] using congrFun b' (half i)⟩

end GaussianFoundations.Points.Construction.Modules
