import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LatticeReduction
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Shear
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

theorem periodic_le {X : Lie n} {g : G k n} {A : ℝ} (d : ℕ) {φ : G k n → ℂ} (sm : IsSmooth φ)
    (le : ∀ g, ‖derivs (.replicate d X) φ g‖ ≤ A) (per : Function.Periodic (fun t => φ (g * flow X t)) 1) (s t : ℝ) :
    ‖φ (g * flow X s) - φ (g * flow X t)‖ ≤ 2 * A := by
  induction d generalizing φ s t with
  | zero => exact (norm_sub_le_of_le (le _) (le _)).trans_eq (two_mul A).symm
  | succ d ih =>
    have A0 : 0 ≤ A := (norm_nonneg _).trans (le 1)
    have osc := ih (sm.derivs [X]) (by rwa [← derivs_append, ← List.replicate_succ']) fun t =>
      ((sm.hasDerivAt X g (t + 1)).comp_add_const t 1).unique (by rw [funext per]; exact sm.hasDerivAt X g t)
    have bd (u : ℝ) : ‖derivs [X] φ (g * flow X u)‖ ≤ 2 * A := by
      have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := 1) (C := 2 * A)
        (fun t _ => ((sm.hasDerivAt X g t).sub ((hasDerivAt_id t).smul_const (derivs [X] φ (g * flow X u)))).hasDerivWithinAt)
        (fun t _ => by simpa only [one_smul] using osc t u) trivial trivial
      have e := per 0
      simp only [zero_add] at e
      simpa [e] using this
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (x := Int.fract t) (y := Int.fract s)
      (fun t _ => (sm.hasDerivAt X g t).hasDerivWithinAt) (fun t _ => bd t) trivial trivial
    have fr (t : ℝ) : φ (g * flow X (Int.fract t)) = φ (g * flow X t) := by simpa using per.sub_int_mul_eq (x := t) ⌊t⌋
    rw [fr, fr] at this
    refine this.trans (mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨?_, ?_⟩)) <;>
      linarith [Int.fract_nonneg s, Int.fract_nonneg t, Int.fract_lt_one s, Int.fract_lt_one t]

section
variable {Z : Matrix (Fin n) (Fin n) (Adele k)} (hZ : Z * Z = 0)

theorem mul_aux (hZ : Z * Z = 0) (a b : Adele k) : (1 + a • Z) * (1 + b • Z) = 1 + (a + b) • Z := by
  simp [mul_add, add_mul, hZ, add_smul, add_assoc]

def slide (a : Adele k) : G k n :=
  ⟨1 + a • Z, 1 + (-a) • Z, by rw [mul_aux hZ]; simp, by rw [mul_aux hZ]; simp⟩

theorem coe_slide (a : Adele k) : (slide hZ a).1 = 1 + a • Z := rfl

theorem slide_add (a b : Adele k) : slide hZ (a + b) = slide hZ a * slide hZ b := Units.ext (mul_aux hZ a b).symm

theorem slide_mem {q : ℕ} (int : ∀ i j, IsInt (Z i j)) {a : Adele k} (h0 : a.1 = 0) (h : IsMul q a) :
    slide hZ a ∈ PrincipalCongruenceAdelic k n q := by
  have key {b} (hb : IsInt b) (i j) : IsInt (slide hZ b i j) :=
    IsInt.add (by rw [one_apply]; split_ifs <;> simp) (hb.mul (int i j))
  refine ⟨Units.ext (Matrix.ext fun i j => ?_), forall_hasOrder_iff.2 ⟨key h.isInt, key h.isInt.neg⟩, fun i j => ?_⟩
  · by_cases e : i = j <;> simp [coe_slide, h0, e]
  · simpa [coe_slide] using h.mul_right (int i j)

end

variable [IsImaginaryQuadratic k]

variable (k n) in
theorem slide_le {q : ℕ} (hq : q ≠ 0) : ∃ R : ℝ, 0 < R ∧ ∀ (W : G k n → ℂ) (d A), IsSmooth W → Tame d A W →
    Fixed (PrincipalCongruenceAdelic k n q) W → ∀ Z (hZ : Z * Z = 0), ∀ ε ≥ 0, (∀ i j, Small ε (Z i j)) → ∀ g,
    (∀ b u, W (g * slide hZ (principal k b) * u) = W (g * u)) → ∀ a, ‖W (g * slide hZ a) - W g‖ ≤ 4 * ((R * ε) ^ d * A) := by
  refine ⟨q * max 1 ‖emb k (intGen k)‖, by positivity, fun W d A sm tame fix Z hZ ε ε0 small g inv a => ?_⟩
  have per (a a' b) (h0 : a'.1 = a.1 + emb k b) (h : IsMul q (a' - a - principal k b)) :
      W (g * slide hZ a') = W (g * slide hZ a) := by
    rw [show a' = principal k b + a + (a' - a - principal k b) by ring, slide_add, slide_add, ← mul_assoc,
      fix _ (slide_mem hZ (fun i j => (small i j).1) (by simp [h0]) h), ← mul_assoc, inv]
  have line (θ : 𝓞 k) (hθ : ‖emb k θ‖ ≤ max 1 ‖emb k (intGen k)‖) (a) (t : ℝ) :
      ‖W (g * slide hZ (a + (t * (q * emb k θ), 0))) - W (g * slide hZ a)‖ ≤
        2 * ((q * max 1 ‖emb k (intGen k)‖ * ε) ^ d * A) := by
    let X : Lie n := .of fun i j => q * emb k θ * (Z i j).1
    have fl (t : ℝ) : g * slide hZ a * flow X t = g * slide hZ (a + (t * (q * emb k θ), 0)) := by
      rw [slide_add, mul_assoc]; congr 2
      refine Units.ext (Matrix.ext fun i j => ?_)
      rw [flow_apply_of_sq, coe_slide, Matrix.add_apply]
      · congr 1; exact Prod.ext (by simp [X, mul_assoc]) (by simp)
      · change (q * emb k θ) • Z.map (RingHom.fst _ _) * (q * emb k θ) • Z.map (RingHom.fst _ _) = 0
        rw [smul_mul_smul_comm, ← Matrix.map_mul, hZ, Matrix.map_zero _ (map_zero _), smul_zero]
    have := periodic_le (X := X) (g := g * slide hZ a) d sm
      (tame.norm_derivs_le (by simp) (M := q * max 1 ‖emb k (intGen k)‖ * ε) (by positivity) fun Y hY i j => ?_) (fun t => ?_) t 0
    · rwa [flow_zero, mul_one, fl, List.length_replicate] at this
    · rw [List.eq_of_mem_replicate hY]
      exact norm_mul_le_of_le (norm_mul_le_of_le (by simp) hθ) (small i j).2
    · simp only [fl]
      refine per _ _ (q * θ) (by simp; ring) fun v => ?_
      simpa using ((isMul_self (k := k) q).mul_right (isInt_principal_iff.2 ⟨θ, rfl⟩)) v
  obtain ⟨b, hb⟩ := exists_sub_isMul hq a
  obtain ⟨s, t, e⟩ : ∃ s t : ℝ, (a.1 - emb k b) / q = s + t * emb k (intGen k) := by
    generalize (a.1 - emb k b) / q = z
    have := (im_intGen_pos k).ne'
    exact ⟨z.re - z.im / (emb k (intGen k)).im * (emb k (intGen k)).re, z.im / (emb k (intGen k)).im,
      Complex.ext (by simp) (by simp [this])⟩
  rw [div_eq_iff (by simpa using hq)] at e
  have h0 : slide hZ 0 = 1 := Units.ext (by simp [coe_slide])
  have := norm_add_le_of_le (line (intGen k) (le_max_right _ _) (0 + (s * (q * emb k (1 : 𝓞 k)), 0)) t) (line 1 (by simp) 0 s)
  rw [sub_add_sub_cancel, h0, mul_one, ← per _ a b (by simp; linear_combination e) fun v => by simpa using hb v] at this
  linarith

variable (k n) in
theorem slides_le {q : ℕ} (hq : q ≠ 0) : ∃ R : ℝ, 0 < R ∧ ∀ (W : G k n → ℂ) (d A), IsSmooth W → Tame d A W →
    Fixed (PrincipalCongruenceAdelic k n q) W → (∀ γ ∈ global k n ⊓ MirabolicSubgroup₄ k n, ∀ g, W (γ * g) = W g) →
    ∀ (I : Type) (Z : I → Matrix (Fin n) (Fin n) (Adele k)), (∀ p p', Z p * Z p' = 0) → ∀ ε ≥ 0, (∀ p i j, Small ε (Z p i j)) →
    ∀ g : G k n, (∀ p, ∃ Y : Matrix _ _ k, (∀ i j, i.1 + 1 = n → Y i j = 0) ∧ g.1 * Z p = up Y * g.1) →
    ∀ (a : I → Adele k) (s : Finset I), ∃ u : G k n, u.1 = 1 + ∑ p ∈ s, a p • Z p ∧
      ‖W (g * u) - W g‖ ≤ s.card * (4 * ((R * ε) ^ d * A)) := by
  classical
  obtain ⟨R, R0, h⟩ := slide_le k n hq
  refine ⟨R, R0, fun W d A sm tame fix inv I Z hZ ε ε0 small g hg a s => ?_⟩
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert p s hp ih =>
    obtain ⟨u, hu, le⟩ := ih
    have uZ : u.1 * Z p = Z p := by simp [hu, add_mul, Finset.sum_mul, hZ]
    have Zu : Z p * u.1 = Z p := by simp [hu, mul_add, Finset.mul_sum, hZ]
    refine ⟨u * slide (hZ p p) (a p), ?_, ?_⟩
    · rw [Units.val_mul, coe_slide, mul_add, Matrix.mul_smul, uZ, mul_one, hu, Finset.sum_insert hp]; abel
    have := norm_add_le_of_le (h W d A sm tame fix _ (hZ p p) ε ε0 (small p) (g * u) (fun b u' => ?_) (a p)) le
    · rw [sub_add_sub_cancel, mul_assoc g] at this
      rw [Finset.card_insert_of_notMem hp]; push_cast; linarith
    obtain ⟨Y, last, hY⟩ := hg p
    have comm : u * slide (hZ p p) (principal k b) = slide (hZ p p) (principal k b) * u :=
      Units.ext (by simp [coe_slide, mul_add, add_mul, uZ, Zu])
    have e : (g * slide (hZ p p) (principal k b) * g⁻¹).1 = up (1 + b • Y) := by
      rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul]
      simp [coe_slide, up_add, up_smul, mul_add, add_mul, hY]
    rw [← inv (g * slide (hZ p p) (principal k b) * g⁻¹) ⟨mem_global_iff.2 fun i j => ⟨_, (congrFun₂ e i j).symm⟩,
      fun i j hi => (congrFun₂ e i j).trans (by simp [last i j hi, one_apply])⟩ (g * u * u'), mul_assoc g u, comm]
    congr 1; group

theorem eventually_le_exp {η : ℝ} (hη : 0 < η) (C : ℝ) : ∀ᶠ D : ℝ in atTop, C ≤ Real.exp (η * D) :=
  (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hη)).eventually_ge_atTop C

theorem orbitSum_slide_le {p₀ : ℕ} {ψ : AddChar (Adele k) Circle} (hψ : IsChar p₀ ψ) (K N : ℕ) {η : ℝ} (hη : 0 < η)
    (I J : Type) [Fintype I] [Fintype J] (c : ℝ) :
    ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ f : G k N → ℂ, IsTest p₀ ψ (K * D) f → Tame d 1 f →
      ∀ (g g' : G k N) (Λ : Matrix (Fin N) I k) (X : Matrix J (Fin N) k) (w : Matrix (Fin N) I (Adele k)) (α : Matrix I J (Adele k)),
      X * Λ = 0 → (∀ i j, i.1 + 1 = N → Λ i j = 0) → g.1 * w = up Λ →
      (∀ i j i' j', Small (Real.exp (-η * D)) (w i j * (up X * g.1) i' j')) → g'.1 = (1 + up Λ * α * up X) * g.1 →
      ‖orbitSum (MirabolicSubgroup₄ k N) f g' - orbitSum (MirabolicSubgroup₄ k N) f g‖ ≤ Real.exp (-c * D) := by
  classical
  obtain ⟨C, C0, hC⟩ := tame_orbitSum_exp k N
  obtain ⟨R, R0, hR⟩ := slides_le k N (pow_ne_zero 2 hψ.prime.ne_zero)
  obtain ⟨d, hd⟩ := exists_nat_ge ((c + C * K + 1) / η)
  rw [div_le_iff₀ hη] at hd
  refine ⟨d, ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_le_exp one_pos (Fintype.card (I × J) * 4 * R ^ d * Real.exp C)]
    with D D0 big f test tame g g' Λ X w α XΛ last gw small e
  obtain ⟨sm, tm⟩ := hC _ (by positivity) (MirabolicSubgroup₄ k N) f d 1 test.smooth test.support tame
  have Pw : up X * g.1 * w = 0 := by rw [Matrix.mul_assoc, gw, ← up_mul, XΛ, up_zero]
  obtain ⟨u, hu, le⟩ := hR _ _ _ sm tm (fun a ha g => by rw [orbitSum_right, funext (test.level a ha)])
    (fun γ hγ => orbitSum_mul (test.whittaker.isPeriodic hψ) hγ) (I × J)
    (fun p => w * single p.1 p.2 (1 : Adele k) * (up X * g.1))
    (fun p p' => by rw [Matrix.mul_assoc _ (up X * g.1), ← Matrix.mul_assoc (up X * g.1), ← Matrix.mul_assoc (up X * g.1), Pw]; simp)
    (Real.exp (-η * D)) (by positivity) (fun p i j => by
      generalize up X * g.1 = P at small
      simpa [mul_apply, single, ite_and] using small i p.1 p.2 j) g
    (fun p => ⟨Λ * single p.1 p.2 (1 : k) * X, fun i j hi => by simp [mul_apply, last i _ hi], by
      simp only [up_mul, ← Matrix.mul_assoc, gw]; simp [up]⟩) (fun p => α p.1 p.2) .univ
  have : g' = g * u := by
    refine Units.ext ?_
    have hα : ∑ p : I × J, α p.1 p.2 • single p.1 p.2 (1 : Adele k) = α := by
      simp only [Fintype.sum_prod_type, smul_single, smul_eq_mul, mul_one, ← matrix_eq_sum_single]
    replace hu : u.1 = 1 + w * α * (up X * g.1) := by
      rw [← hα, hu]; simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [e, Units.val_mul, hu, add_mul, mul_add, one_mul, mul_one, ← Matrix.mul_assoc, gw]
  rw [this]
  refine le.trans ?_
  calc _ = Fintype.card (I × J) * 4 * R ^ d * Real.exp C * Real.exp (d * (-η * D) + C * (K * D)) := by
        rw [mul_add C, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Finset.card_univ, mul_one]; ring
    _ ≤ Real.exp (1 * D) * Real.exp (d * (-η * D) + C * (K * D)) := by gcongr
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; nlinarith

end AutomorphicGLn.Family.GeometricSide₂.Shear
