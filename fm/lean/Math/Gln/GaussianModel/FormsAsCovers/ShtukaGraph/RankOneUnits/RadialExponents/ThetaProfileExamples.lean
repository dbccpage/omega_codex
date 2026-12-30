import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.InvariantThetaProfiles
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.RadialConvolution
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Main

namespace FormsAsCovers.Graph.Base
open GaussianFoundations Grand Grand.Far Grand.𝔸 Real Filter MeasureTheory FormsAsCovers.Powers.Bands
open scoped ContDiff Classical

variable {L L' : Lin} [World L] {n : ℕ} {Z : GaussianFoundations.Flow} {a b : ℝ → ℝ} {ε : ℝ}

theorem real_mem {S : Subgroup Z} (c : IsClopen (S : Set Z)) (t) : Z.real t ∈ S :=
  ((c.preimage Z.isometry_real.continuous).eq_univ ⟨0, by simp⟩).ge (Set.mem_univ t)

theorem indicator_mem_test_functions {S : Subgroup Z} (c : IsClopen (S : Set Z)) (two : ∀ {u v}, u ∉ S → v ∉ S → u * v ∈ S) (d : ContDiff ℝ ∞ a) (k : HasCompactSupport a) :
    (fun u => if u ∈ S then a (Z.pos u) else 0) ∈ Zeros.flowTestFunctions Z := by
  let σ : Zeros.URep Z :=
    { ι := Unit
      hom := ⟨⟨fun u => if u ∈ S then 1 else -1, by simp⟩, fun u v => by
        by_cases x : u ∈ S <;> by_cases y : v ∈ S <;> simp [x, y, mul_mem_cancel_left, mul_mem_cancel_right, two]⟩
      continuous := Continuous.if (p := (· ∈ S)) (fun _ m => (c.frontier_eq.le m).elim) continuous_const continuous_const
      unitary u := by by_cases x : u ∈ S <;> simp [x]
      real t := by simp [real_mem c] }
  convert Submodule.smul_mem _ (2⁻¹ : ℝ) (add_mem (Zeros.flowTestFunctions.comp_pos (Z := Z) d k) (Zeros.flowTestFunctions.mem d k (σ.entry_mem () ()))) using 1
  ext u; by_cases x : u ∈ S <;> simp [σ, x]; ring

theorem quarter_mem {J : GL (Fin 2) 𝔸} {c : ℤ} {M : Matrix _ _ ℤ} (sign : c = 1 ∨ c = -1) (x : J.1 = (!![0, -c; c, 0]).map (↑)) (y : J⁻¹.1 = M.map (↑)) :
    (realGL J).1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ finiteGL J ∈ integralGL (Fin 2) := by
  have int {J : GL (Fin 2) 𝔸} {M : Matrix _ _ ℤ} (e : J.1 = M.map (↑)) u v : (finiteGL J).1 u v ∈ Zhat := by
    show (J.1 u v).2 ∈ Zhat; rw [e, Matrix.map_apply, Prod.snd_intCast]; exact intCast_mem _ _
  refine ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, mem_integralGL.2 ⟨int x, by rw [← map_inv]; exact int y⟩⟩
  rw [show (realGL J).1 = J.1.map Prod.fst from rfl, x]
  ext u v; fin_cases u <;> fin_cases v <;> rcases sign with rfl | rfl <;> simp [Matrix.mul_apply]

variable [HasField n] [RankOne n] [Graph.IsGauss (Fld n)]

variable (n) in
theorem exists_squareFrame : ∃ h : GL (Fin n) 𝔸, IsSquareFrame h := by
  by_cases! e : ∀ i : (Fld n)ˣ, i * i ≠ -1
  · exact ⟨1, fun i k => (e i k).elim⟩
  obtain ⟨i, e⟩ := e
  have s : mult n i.1 * mult n i.1 = -1 := by rw [← map_mul, ← Units.val_mul, e]; simp
  replace s u v := congrFun₂ s u v
  obtain d | ⟨d, -⟩ := gauss_cases n <;> rw [field_degree_eq] at d <;> subst d <;> simp [Matrix.mul_apply, Fin.forall_fin_two] at s
  · nlinarith
  obtain ⟨γ, g⟩ : IsUnit !![1, mult 2 i.1 0 0; 0, mult 2 i.1 1 0] := (Matrix.isUnit_iff_isUnit_det _).2 (by simpa using fun z => by nlinarith [z ▸ s.1.1])
  have conj : γ⁻¹.1 * mult 2 i.1 * γ.1 = !![0, -1; 1, 0] := by
    rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, g]; ext u v; fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply, s]
  have val (j : (Fld 2)ˣ) (k : j * j = -1) : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ((ratGL γ)⁻¹ * multGL 2 j * ratGL γ).1 = (!![0, -c; c, 0]).map (↑) := by
    rw [show (ratGL γ)⁻¹ * multGL 2 j * ratGL γ = ratGL (γ⁻¹ * unitsMulGL 2 j * γ) by simp [multGL],
      show (ratGL (γ⁻¹ * unitsMulGL 2 j * γ)).1 = (γ⁻¹.1 * mult 2 j.1 * γ.1).map (algebraMap ℚ 𝔸) from congrArg (Matrix.map · _) (by simp [unitsMulGL, -Matrix.coe_units_inv])]
    obtain q | q := mul_self_eq_mul_self_iff.1 (congrArg Units.val (k.trans e.symm))
    · exact ⟨1, by simp, by rw [q, conj]; ext1 u v; fin_cases u <;> fin_cases v <;> simp [Prod.ext_iff]⟩
    · exact ⟨-1, by simp, by rw [q, map_neg, mul_neg, neg_mul, conj]; ext1 u v; fin_cases u <;> fin_cases v <;> simp [Prod.ext_iff]⟩
  refine ⟨ratGL γ, fun j k => ?_⟩
  obtain ⟨c, sign, x⟩ := val j k; obtain ⟨_, -, y⟩ := val j⁻¹ (by rw [← mul_inv_rev, k]; simp)
  rw [show (ratGL γ)⁻¹ * multGL 2 j⁻¹ * ratGL γ = ((ratGL γ)⁻¹ * multGL 2 j * ratGL γ)⁻¹ by rw [map_inv (multGL 2)]; group] at y
  exact quarter_mem sign x y

variable [NeZero n]

variable (n) in
theorem Fast.exists_hasProfile (h : Fast b) : ∃ φ : Exponent n, HasProfile φ fun σ => ∫ t, GraphBandOrders.profile n t * b (σ - t) := by
  obtain ⟨S, s, e⟩ := exists_seed n
  obtain ⟨F, G, k, t⟩ := h.exists_balanced s
  obtain ⟨g, square⟩ := exists_squareFrame n
  have one : absDet (shrink n (absDet g ^ (n⁻¹ : ℝ)) * g) = 1 := by
    have := density_shrink (n := n) (rpow_pos_of_pos (absDet_pos g) (n⁻¹ : ℝ))
    rw [rpow_inv_natCast_pow (absDet_pos g).le (NeZero.ne n), density, inv_eq_iff_eq_inv] at this
    rw [map_mul, this, inv_mul_cancel₀ (absDet_pos g).ne']
  refine ⟨(shrink n (absDet g ^ (n⁻¹ : ℝ)) * g) • ⟨Test.cell F 0 1, by simpa [Test.cell_apply] using k.zero, by
    simpa [Test.cell_apply, k.zero'] using congrArg (· 0) k.pair.mirror⟩, _, F, G, square.mul (shrink_mem _), k, rfl, fun σ => ?_⟩
  rw [one, log_one, add_zero, t, e]; beta_reduce; rw [← integral_sub_left_eq_self _ volume σ]
  simp [GraphBandOrders.theta_seed, mul_comm]

variable [Arith L] [World L'] [Sheaves L'] [Places L'] {N : Integers.Cover (thetaCode L) Z}

theorem exists_matched_profile (le : legField L n ≤ N.field) (R : Integers.Realisation N L') (d : ContDiff ℝ ∞ a) (k : HasCompactSupport a) (p : 0 < ε) :
    ∃ (θ θ' : Z → ℝ) (φ : Exponent n) (f : ℝ → ℝ), Matched R.curve.square θ θ' ∧ HasProfile φ f ∧ (∀ u, (θ - θ') u = if Fixes N n u then f (-Z.pos u) else 0) ∧
      ∀ σ, |f σ - ∫ t, GraphBandOrders.profile n t * a (σ - t)| ≤ ε * exp (σ / 2) := by
  have := GaussianFoundations.Zeros.riemann Main.riemann
  obtain ⟨_, G⟩ := exists_spectrum R
  obtain ⟨S, s, e⟩ := exists_seed n
  have fast : Fast (GraphBandOrders.profile n) := ⟨(GraphBandOrders.decays_profile n 0).choose_spec.continuous, by simpa only [e, GraphBandOrders.theta_seed] using s.decay⟩
  have pos t := (GraphBandOrders.profile_pos (d := n) (by have := gauss_cases n; rw [field_degree_eq] at this; omega) t).le
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p (∫ t, |GraphBandOrders.profile n t| * exp (-(1 / 2) * t))
  have real := real_mem (isClopen_fixing le)
  let V : Submodule ℝ (Z → ℝ) :=
    { carrier := {B | ∀ u, B u = if u ∈ fixing le then B (Z.real (Z.pos u)) else 0}
      zero_mem' := by simp
      add_mem' x y u := by rw [Pi.add_apply, x u, y u]; split <;> simp
      smul_mem' c _ x u := by rw [Pi.smul_apply, x u]; split <;> simp }
  obtain ⟨θ, θ', q, q', m, near, shape⟩ := exists_matched_mem (V := V)
    (fun x B h u => by simp only [slide_apply]; rw [h (u * _), h (Z.real _ * _)]; simp [mul_mem_cancel_right (real _), real])
    (show IsClosed {B : Z → ℝ | ∀ u, _} from Set.ofPred_forall _ ▸ isClosed_iInter fun u => isClosed_eq (continuous_apply u) (by split <;> fun_prop)) G
    (indicator_mem_test_functions (a := fun t => a (-t)) (isClopen_fixing le) (fun x y => by simpa using mul_mem_fixing le x (inv_mem_iff.not.2 y)) (d.comp contDiff_neg)
      (k.comp_homeomorph (.neg ℝ))) (fun u => by simp [real]) δ0
  have b : Fast fun σ => (θ - θ') (Z.real (-σ)) := ⟨by have := q.continuous; have := q'.continuous; fun_prop, fun c =>
    let ⟨A, x⟩ := q.2 (1 / 2 - c); let ⟨B, y⟩ := q'.2 (1 / 2 - c)
    ⟨A + B, fun σ => (abs_sub ..).trans ((add_le_add (x _) (y _)).trans_eq
      (by rw [Z.pos_real, show (1 / 2 - c - 1 / 2) * -σ = c * σ by ring, ← add_mul]))⟩⟩
  obtain ⟨φ, h⟩ := b.exists_hasProfile n
  refine ⟨_, _, φ, _, matched_smear pos fast.integrable q q' m, h, fun u => ?_, fun σ => ?_⟩
  · refine (integral_sub ((q.converges pos fast.integrable).1 u) ((q'.converges pos fast.integrable).1 u)).symm.trans ?_
    have e t : θ (u * Z.real t) - θ' (u * Z.real t) = _ := shape _
    simp only [← mul_sub, e, mul_mem_cancel_right (real _), mem_fixing]
    split <;> simp [add_comm]
  have i {g : ℝ → ℝ} (c : Continuous g) (l : ∃ C, ∀ t, ‖g t‖ ≤ C) : Integrable fun t => GraphBandOrders.profile n t * g (σ - t) :=
    (show Integrable (GraphBandOrders.profile n) by simpa using fast.integrable 0).mul_bdd (g := fun t => g (σ - t)) (by fun_prop) (.of_forall fun _ => l.choose_spec _)
  grw [← integral_sub (i b.1 (by simpa using b.2 0)) (i d.continuous (k.exists_bound_of_continuous d.continuous)), ← small.le, mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (G := ℝ) ((fast.integrable_exp _).mul_const _) (.of_forall fun t => ?_)
  have := near (Z.real (-(σ - t)))
  rw [Pi.sub_apply, ite_eq_left (real _), Z.pos_real, neg_neg] at this
  grw [← mul_sub, norm_eq_abs, abs_mul, this, mul_assoc, mul_left_comm (exp _), ← exp_add]; exact le_of_eq (by ring_nf)

end FormsAsCovers.Graph.Base
