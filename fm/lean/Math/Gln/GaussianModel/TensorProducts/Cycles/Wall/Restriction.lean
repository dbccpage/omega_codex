import Gln.GaussianModel.TensorProducts.Cycles.LabelTest

open Grand.Limit GaussianTensorProducts.Cycle
namespace GaussianTensorProducts.Theory

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R : ι → ℝ} {𝒯 : Theory R P} {j : ℕ} {x A E E' V : ι → P → ℝ} {w θ : ι → P → ℂ}

theorem Slim.weigh (s : 𝒯.Slim E) (w θ : ι → P → ℂ) {X Y Z} (tx : 𝒯.Tame X) (ty : 𝒯.Tame Y) (h : 𝒯.Null Z)
    (e : ∀ i, Z i = cut (E i) * (lab (w i) * X i - lab (θ i) * Y i))
    (a : ∀ i, ∃ η, X i = poly η := by exact fun _ => ⟨_, rfl⟩) (b : ∀ i, ∃ η, Y i = poly η := by exact fun _ => ⟨_, rfl⟩) :
    𝒯.Null fun i => divisorCondition (fun p => w i p * E i p) * X i - divisorCondition (fun p => θ i p * E i p) * Y i := by
  have z (w : ι → P → ℂ) := Null.null_dvc_sub_dvc (𝒯 := 𝒯) (w := fun i p => w i p * max (E i p) 0) (w' := fun i p => w i p * E i p) fun i p m => by simp [s.nonneg i p m]
  refine (((h.congr e).integ s).sub (((z w).mul tx).sub ((z θ).mul ty))).congr fun i => ?_
  obtain ⟨_, a⟩ := a i
  obtain ⟨_, b⟩ := b i
  rw [a, b, mul_sub, ← mul_assoc, ← mul_assoc, map_sub, integ_mul_poly _ _ (by tame), integ_mul_poly _ _ (by tame), integral_cut_mul_label, integral_cut_mul_label]; ring

theorem _root_.GaussianTensorProducts.Cycle.rest_succ {A : Type} [CommRing A] (x y y' : A) :
    ∀ j, rest x y (j + 1) = (x + y - y') * rest x y' j + theta x y' j + y * (rest x y j - rest x y' j)
  | 0 => by simp [rest, theta]
  | j + 1 => by rw [rest]; linear_combination theta_add_rest x y j - theta_add_rest x y' j

theorem Label.restrict (l : 𝒯.Label E' w) (k : 𝒯.Label E θ) (le : ∀ i, ∀ p ∈ 𝒯.good i, E i p ≤ E' i p) (g : 𝒯.Good x) (a : 𝒯.Good A) (s : 𝒯.Slim V)
    (inner : 𝒯.Null fun i => cut (E i) * (dv (A i) - lab (θ i) * dv (x i)))
    (outer : 𝒯.Null fun i => cut (fun p => E' i p - E i p) * (dv (A i) - divisorCondition fun p => θ i p * E i p))
    (stop : 𝒯.Null fun i => cut (E' i) * dv (x i) ^ j)
    (wall : 𝒯.Null fun i => cut (E' i) * lab (w i) * cut (fun p => min (E' i p) (max (2 * V i p - E' i p) 0)) * theta (dv (x i)) (dv (x i) - dv (E' i)) j) :
    𝒯.Null fun i => cut (V i) * (test (j + 1) (fun p => w i p * θ i p) (x i) (E i) - dv (A i) * test j (w i) (x i) (E' i)) := by
  have sE := k.isTest.slim
  have sE' := l.isTest.slim
  have se := sE'.sub sE le
  have le' (i : ι) (p : P) (m : p ∈ 𝒯.good i) := sub_le_self (E' i p) (sE.nonneg i p m)
  have lE := l.of_le sE le
  have tA := Tame.dv a
  have tt := Tame.divisorCondition k.goodComplex_label_mul
  have td := Tame.divisorCondition (lE.mul k).goodComplex_label_mul
  have ty := (Tame.dv g).sub (.dv sE.good)
  have ty' := (Tame.dv g).sub (.dv sE'.good)
  have up {U w} {X : ι → Loc P} (l : 𝒯.Label U w) (h : 𝒯.Null fun i => cut (U i) * X i) := l.mul_null h fun i p _ t z => by simp [cut, z.not_gt]
  have h := up lE (inner.add k.exchange_self |>.congr fun _ => (mul_add ..).symm)
  have G0 := se.weigh (fun _ _ => 1) (fun _ _ => 1) tA tt outer (by simp)
  have G1 := sE.weigh w (fun i p => w i p * θ i p) tA (.dv g) (up lE inner) fun i => by rw [label_mul₃]; ring
  have G2 := se.weigh w w tA tt (up (l.of_le se le') outer) fun i => by ring
  obtain ⟨Q, q, bound⟩ := k.exists_le
  have ex := l.null_cut_mul_lab_mul_dvc_sub k.goodComplex_label_mul q.abs fun i p m => (bound i p m).trans (mul_le_mul (le_abs_self _) (le i p m) (sE.nonneg i p m) (abs_nonneg _))
  simp only [← mul_assoc] at ex
  have G3 := se.weigh w (fun _ _ => 1) tt td (ex.lower se (by tame) le') (by simp)
  have G4 := sE.weigh w (fun i p => w i p * θ i p) (tA.sub tt) ty h (fun i => by rw [label_mul₃]; ring) (fun _ => ⟨_ - _, rfl⟩) fun _ => ⟨_ - _, rfl⟩
  simp only [one_mul, Complex.ofReal_sub, mul_sub (w _ _), complexDivisor_sub, complexDivisor_ofReal] at G0 G2 G3
  have c1 := (Cong.refl (.dv g)).rest (⟨ty, ty', ((G0.mul (.divisorCondition lE.goodComplex_label_mul)).sub (G4.mul (ty.sub ty'))).congr fun i => by ring⟩ :
    𝒯.Cong (fun i => divisorCondition (fun p => w i p * θ i p * E i p) * (dv (x i) - dv (E i))) _ _) j
  have c2 := (Cong.refl (.dv g)).theta (⟨ty, ty', ((G0.mul lE.lives.tame).sub (h.mul (ty.sub ty'))).congr fun i => by ring⟩ :
    𝒯.Cong (fun i => cut (E i) * lab (w i) * lab (θ i) * (dv (x i) - dv (E i))) _ _) j
  have low := up (lE.mul k) (stop.lower sE (by tame) le)
  have middle := l.mul_null (((IsTest.dv sE' a).sub (.divisorCondition sE' k.goodComplex_label_mul)).null_layer sE le outer) fun i p m t z => by
    simp [cut, z.not_gt, ((le i p m).trans z).not_gt]
  have sW : 𝒯.Slim fun i p => min (E i p) (min (E' i p) (min (E' i p) (max (2 * V i p - E' i p) 0))) := by tame
  have high := sW.weigh (fun i p => w i p * θ i p) w ((Tame.dv g).theta ty' j) .zero (wall.mul k.lives.tame) (fun i => by simp only [cut_min, label_mul₃]; ring)
    (fun i => ⟨_, (map_theta poly (Poly.of (x i ·)) (Poly.of (x i ·) - Poly.of (E' i ·)) j).symm⟩) fun _ => ⟨0, rfl⟩
  have apart := ((Lives.above s sE').mul ((lE.mul k).lives_sub ((lE.mul k).of_le sW fun _ _ _ => min_le_left ..))).null fun i p m z => z.2 <| by
    have a : E' i p < V i p := z.1; have b := le i p m
    congr 2; clear * - a b; grind
  refine (((((c1.null.add c2.null).add low).sub ((((ex.add middle).add h).mul ((Tame.dv g).theta ty' j)).add
    (((G1.add G2).add G3).mul ((Tame.dv g).rest ty' j)))).mul (.cut s)).add ((high.mul (Lives.above s sE').tame).add (apart.mul ((Tame.dv g).theta ty' j)))).congr
    fun i => ?_
  simp only [test, label_mul₃, theta_succ, rest_succ (dv (x i)) (dv (x i) - dv (E i)) (dv (x i) - dv (E' i))]; ring

end GaussianTensorProducts.Theory
