import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Homogeneous
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Lemmas
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.CommutingPoints

noncomputable section
namespace SteinbergRankThree.Isogeny.Leading
open GaussianFoundations Maass RankTwoForms Half Lam Bundles World MeasureTheory Filter Topology
open scoped NNReal

variable {B J P Γ H : Type}

theorem tendsto_hilbert [Fintype B] [DecidableEq B] (c : Fintype.card B = 4) {p : Fin 4 → Pencil B} {w : B → ℂ} (n : w ≠ 0)
    (h : ∀ j, w (p j).a = .I ^ (p j).n * w (p j).b) : Tendsto (fun k : ℕ => hilbert (fun j : Fin ((k - 1) * 4) => p j.modNat) 0 / k ^ 4) atTop (𝓝 0) := by
  let Q := ∑ j, (p j).form
  have z : Q.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, n, by simp [Q, Matrix.sum_mulVec, Pencil.form, Matrix.vecMulVec_mulVec, h]⟩
  have : Continuous fun t : ℝ => (t • 1 + (1 - t) • Q).det.re := by fun_prop
  refine ((this.tendsto' 0 0 (by simp [z])).comp tendsto_inv_atTop_nhds_zero_nat).congr' ((eventually_gt_atTop 0).mono fun k l => ?_)
  have s : ∑ j : Fin ((k - 1) * 4), (p j.modNat).form = (k - 1 : ℝ) • Q := by
    refine (finProdFinEquiv.symm.sum_comp fun j => (p j.2).form).trans ?_
    rw [Fintype.sum_prod_type, ← Nat.cast_pred l, Nat.cast_smul_eq_nsmul]; simp only [Fin.sum_const, Q]
  have e : (k : ℝ)⁻¹ • 1 + (1 - (k : ℝ)⁻¹) • Q = (k : ℝ)⁻¹ • (1 + (k - 1 : ℝ) • Q) := by match_scalars <;> field_simp
  simp only [Function.comp, hilbert, s, e, Matrix.det_smul_of_tower, c, Complex.smul_re]; simp [div_eq_inv_mul]

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P]
  [MulAction Γ H] [Tate] (u v : Character P Γ)

abbrev theta : LatticeDegree σ P Γ H := .mk (u.isFair_character 1)

theorem theta_mul_div : (theta (u * v) + theta (u / v) : LatticeDegree σ P Γ H) = 2 • (theta u + theta v) := by
  have {a b : LatticeDegree σ P Γ H} (h : a.cocycle = b.cocycle) (k : a.weight = b.weight) : a = b := Subtype.ext (Prod.ext h k)
  apply this <;>
    simp only [two_nsmul, LatticeDegree.cocycle_add, LatticeDegree.cocycle_mk, LatticeDegree.weight_add, LatticeDegree.weight_mk, div_eq_mul_inv]
  · ext γ i z
    simp only [Cocycle.mul_apply, Character.cocycle_apply, ← Units.val_mul, Character.hom_mul, Character.hom_inv, MonoidHom.mul_apply, MonoidHom.inv_apply,
      Period.int_mul, Period.int_inv, Character.mul_apply, Character.inv_apply]
    refine congrArg _ (Additive.ofMul.injective ?_)
    simp only [ofMul_mul, ofMul_zpow, ofMul_pow, ofMul_inv]; module
  · funext i g z
    simp only [Pi.mul_apply, Character.weight, ← NNReal.rpow_add Torus.ell_ne, Character.mul_apply, Character.inv_apply, Torus.val_mul, Torus.val_inv]
    ring_nf

theorem finePoint_laws (L : Jets K P) : finePoint L ⇑u⁻¹ = (finePoint L u).turn (-1) ∧
    ∀ r c, (finePoint L u).segre (finePoint L v) r c = (finePoint L ⇑(u * v)).x r * (finePoint L ⇑(u / v)).x c := by
  let f := L.fineHom (isFn_pi fun b => (![u, v] b).isFn)
  let G (φ : (Fin 2 → Clˣ) →* Clˣ) (h : IsFn ⊥ φ) : Pt (gaussians (Fin 2 → Clˣ)) :=
    ⟨⟨_, (Tate.isSystem.theta 0).isGaussian.comp h⟩, ⟨_, (Tate.isSystem.theta 1).isGaussian.comp h⟩, ⟨_, Tate.isTheta.isGaussian.comp h⟩⟩
  have g {φ : (Fin 2 → Clˣ) →* Clˣ} (h) (w : Character P Γ) (e : ∀ z, w z = φ (![u, v] · z)) : finePoint L w = (G φ h).map f := by
    rw [funext e]; simp only [finePoint, ← Jets.fine_comp φ]; rfl
  let π := Pi.evalMonoidHom fun _ : Fin 2 => Clˣ
  have p (b) : IsFn ⊥ (π b) := isFn_apply b
  have i (b) : IsFn ⊥ ⇑(π b)⁻¹ := isFn_units.2 (by simpa using (isFn_units.1 (p b)).symm)
  have m {φ : (Fin 2 → Clˣ) →* Clˣ} (h : IsFn ⊥ φ) : IsFn ⊥ ⇑(π 0 * φ) :=
    isFn_units.2 ⟨(isFn_units.1 (p 0)).1.mul (isFn_units.1 h).1, by simpa using (isFn_units.1 h).2.mul (isFn_units.1 (p 0)).2⟩
  rw [g (p 0) u fun _ => rfl, g (p 1) v fun _ => rfl, g (i 0) u⁻¹ fun _ => rfl, g (m (p 1)) (u * v) fun _ => rfl, g (m (i 1)) (u / v) fun _ => rfl]
  refine ⟨?_, fun r c => ?_⟩
  · rw [← map_one f, ← map_neg, ← Pt.turn_map]; congr 1
    ext : 3 <;> simp [G, Pt.x, Tate.uniformises.inv]
  have x (φ h k) : ((G φ h).map f).x k = f ⟨_, (Tate.isSystem.theta k).isGaussian.comp h⟩ := by fin_cases k <;> rfl
  rw [← Pt.segre_map, x _ (m (p 1)), x _ (m (i 1)), ← map_mul]; congr 1; ext w
  exact (Pt.segre_map ((Pi.evalAlgHom Cl _ w).comp (gaussians _).val) ..).trans (Tate.uniformises.segre (w 0) (w 1) r c)

variable [IsLamination P Γ H] {L : Label K P Γ H} {D : TwistData₂ K B J} {y : B → Character P Γ}

omit [MulAction Γ H] [IsLamination P Γ H] in
theorem mem_solutions {L : Jets K P} {y s} : s ∈ D.solutions (UnitBallSubring₆ K) L y ↔ ∀ b, D.eqn L y b s = 0 := Submodule.mem_iInf _

omit [Tate] in
theorem segre_congr {L : Jets K P} {X Y : Isogeny.Pt L.End} {a b : L.End} {s} (h : Y.η s = b s) (k : X.η (Y.x₀ (Y.x₁ s)) = a (Y.x₀ (Y.x₁ s))) (r c) :
    Pt.segre ⟨X.x₀, X.x₁, a⟩ ⟨Y.x₀, Y.x₁, b⟩ r c s = X.segre Y r c s := by fin_cases r <;> fin_cases c <;> simp [Pt.segre, h, k]

variable (D L y) in
abbrev matrix := segreAt (L.left D.i) (fun b => (D.u b).map L.left) fun b => (finePoint L.toJets (y b)).x

@[simps] def sourcePencil {a b : B} (n : a ≠ b) (s : ℤ) : Pencil B := ⟨false, a, b, 2 * s.toNat, n, by simp⟩

theorem matrix_source (o : ∀ k, Disjoint (D.sites k) L.allSites) {a b} (n : a ≠ b) {e : ℤ} (h : e ∈ ({1, -1} : Finset ℤ)) {s}
    (m : ∀ b, D.eqn L.toJets (y ·) b s = 0) (r c) : matrix L D y (sourcePencil n e) r c s =
      (finePoint L.toJets ⇑(y a * y b ^ (-e))).x r ((finePoint L.toJets ⇑(y a * y b ^ e)).x c s) := by
  have t : finePoint L.toJets ⇑(y b ^ (-e)) = (finePoint L.toJets (y b)).turn (L.left D.i ^ (2 * e.toNat)) := by
    have f : L.Off D.i := .of_on D.on_i (by simp)
    have : L.left D.i ^ 2 = -1 := by ext : 2; simp [pow_two, f.left_apply, ← mul_assoc, pow_two D.i ▸ D.sq]
    obtain rfl | rfl : e = 1 ∨ e = -1 := by simpa using h
    · simpa [this] using (finePoint_laws (y b) 1 _).1
    · simp [Pt.turn]
  have k := (finePoint_laws (y a) (y b ^ (-e)) L.toJets).2 r c
  rw [show y a / y b ^ (-e) = y a * y b ^ e by simp, t] at k
  refine .trans ?_ (LinearMap.congr_fun k s)
  have f (u : P → Clˣ) (f) {s} (m : D.eqn L.toJets (y ·) a s = 0) : D.eqn L.toJets (y ·) a (L.fineMul u f s) = 0 := by
    rw [← Module.End.mul_apply, ← (TwistData₂.commutes_fine y o u f).eqn a]; simp [m]
  have x := sub_eq_zero.1 (m b)
  have z := sub_eq_zero.1 (f (y b) (fun w => (Tate.point w).x₀) (f ⇑(y b ^ (-e)) (fun w => (Tate.point w).x₁) (m a)))
  rw [show L.fineMul ⇑(y b ^ (-e)) (fun w => (Tate.point w).x₁) = _ from congrArg Pt.x₁ t] at z
  exact segre_congr (X := finePoint L.toJets (y a)) (Y := (finePoint L.toJets (y b)).turn (L.left D.i ^ (2 * e.toNat))) x z r c

end SteinbergRankThree.Isogeny.Leading
