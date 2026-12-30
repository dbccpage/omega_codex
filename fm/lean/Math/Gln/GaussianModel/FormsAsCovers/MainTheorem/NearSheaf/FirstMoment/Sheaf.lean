import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ExtendedSheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Quotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.ThickAlongDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Defect

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near

open QuaternionForms Grand Grand.Limit RamanujanBound Finset Model Model.Over Second

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H h : (convex P).Convex} {a b v G : Deg H} {θ : ℝ}

variable (X H) in
def volume : PolyFun (Deg H) := Classical.epsilon fun χ => ∀ g : Deg H, IsConvex g.1 → χ g = X.vol g

theorem volume_eq [NeZero d] (Y : X.Over) (big : X.IsBig H) : ∀ g : Deg H, IsConvex g.1 → volume X H g = X.vol g :=
  Classical.epsilon_spec (p := fun χ : PolyFun (Deg H) => ∀ g : Deg H, IsConvex g.1 → χ g = X.vol g) (let ⟨_, _, e⟩ := Room.exists_free Y big; ⟨_, e⟩)

theorem size_le_size (E : Y.Sheaf H) (c : IsConvex a.1) (k : IsConvex (b - a).1) : E.size a ≤ (d + 1) * E.size b := by
  obtain ⟨y, e, z⟩ := (Y.all.cox H).sections (g := b - a) k
  have : elen (E.M.obj a) ≤ ∑ _ : Fin (d + 1), Rk (⊤ : Submodule Y.Cᵐᵒᵖ (E.M.obj b)) ⊥ := by
    rw [← Rk.pi, Submodule.pi_univ_bot, Submodule.pi_top]; exact moduleLength_le_of_injective _ (injective_of_noZero (E.regular.ray c) (fun j => e j ▸ (y j).mem) z)
  replace := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => E.finite b) this
  rwa [Fin.sum_const, ENNReal.toReal_nsmul, nsmul_eq_mul, Nat.cast_succ] at this

namespace IsTorsionFree

variable {E : Y.Sheaf H} (free : IsTorsionFree E.M)
include free

theorem injective (l : a.1 ≤ b.1) : Function.Injective (mul E.M a b 1) := free (Y.all.one (sub_nonneg.2 l)) isUnit_one

theorem size_mono (l : a.1 ≤ b.1) : E.size a ≤ E.size b := ENNReal.toReal_mono (E.finite b) (moduleLength_le_of_injective _ (free.injective l))

theorem step_le (c : IsConvex a.1) (k : IsConvex G.1) (pos : 0 ≤ G.1) (o : θ ∈ Set.Ioc 0 1) : E.size (a + θ • G) - E.size a ≤ (d + 1) * θ * E.size (a + (2 : ℝ) • G) := by
  obtain ⟨Q, -, -, e⟩ := E.exists_cut (a := 0) (b := θ • G) (zero_mem (convex P).Convex) (Divisors.smul_mem o.1.le k) (smul_nonneg o.1.le pos)
    fun _ _ => free.injective (add_le_add_right (smul_nonneg o.1.le pos) _)
  have sum (n : ℕ) : n * (E.size (a + θ • G) - E.size a) ≤ (d + 1) * E.size (a + (n * θ) • G) := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
    | succ n i =>
      have m : IsConvex ((n * θ) • G).1 := Divisors.smul_mem (mul_nonneg n.cast_nonneg o.1.le) k
      have := size_le_size Q (b := a + (n * θ) • G) c (by rwa [add_sub_cancel_left])
      rw [(e a c).1, (e (a + (n * θ) • G) (Divisors.add_mem c m)).1, add_zero, add_zero, add_assoc, ← add_smul] at this
      rw [Nat.cast_succ, add_one_mul _ θ]; linarith
  have p := sub_nonneg.2 (free.size_mono (a := a) (b := a + θ • G) (le_add_of_nonneg_right (smul_nonneg o.1.le pos)))
  have x := (inv_le_iff_one_le_mul₀ o.1).1 (Nat.le_ceil θ⁻¹)
  have y := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (inv_pos.2 o.1).le).le o.1.le
  rw [add_mul, inv_mul_cancel₀ o.1.ne'] at y
  have l := sum ⌈θ⁻¹⌉₊
  grw [free.size_mono (a := a + (_ * θ) • G) (b := a + (2 : ℝ) • G) (add_le_add_right (smul_le_smul_of_nonneg_right (by linarith [o.2]) pos) _)] at l
  nlinarith [mul_le_mul_of_nonneg_left l o.1.le]

end IsTorsionFree

variable [NeZero d]

theorem norm_complex_eq_sum_size (E : Y.Sheaf H) : ‖E.cx‖ = ∑ n ∈ range (d + 1), E.size (n • (Y.all.axes H).h) := by
  have e (n : ℕ) := Axes.Large.cohomologyLength_of_good₂ (E.regular (n • (Y.all.axes H).h) (nsmul_mem H.2 n))
  rw [FinPart.norm_def, E.cx.obj.esize_eq 0 fun j l n _ => (e n j).trans (ite_eq_right (abs_pos.1 l))]
  simp only [Sheaf.cx, e, tsum_ite_eq]; exact ENNReal.toReal_sum fun _ _ => E.finite _

def cut (χ : PolyFun (Deg H)) (g R : Deg H) : PolyFun (Deg H) := .shift g χ - .shift (g - R) χ

structure IsNear (C : ℝ) (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) (h : P → ℝ) (g R : Deg H) (E : Y.Sheaf H) : Prop where
  hilbert (a : Deg H) : E.hilbert a = ν (.shift a (cut (volume X H) g R))
  kills : Kills E.M R
  size {a G : Deg H} {θ : ℝ} : IsConvex a.1 → IsConvex G.1 → h ≤ G → (a + g).1 ≤ G → θ ∈ Set.Ioc 0 1 → R.1 ≤ θ • G → E.size a ≤ C * θ * X.vol G
  kernels {a v G : Deg H} {θ : ℝ} : IsConvex a.1 → IsConvex G.1 → h ≤ G → (a + g).1 ≤ G → θ ∈ Set.Ioc 0 1 → IsConvex v.1 → v.1 ∈ Set.Icc 0 (θ • G.1) →
    Kernels E.M a v (C * θ * X.vol G)

variable (d) in
theorem exists_euler_le : ∃ C > 0, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Model P d⦄ (Y : X.Over) ⦃H h : (convex P).Convex⦄ (e : Deg h = Deg H) ⦃γ ℓ⦄ ⦃G : Deg H⦄, X.IsBig H → 0 ≤ h.1 →
    0 ≤ γ.1 → (∀ Y : X.Over, HasNorm (h := h) Y γ ℓ (slack d)) → IsConvex G.1 → h.1 ≤ G → euler Y e ℓ (.shift ((3 : ℝ) • G) (volume X H)) ≤ C * X.vol G := by
  have := liftMargin_pos d
  refine ⟨(∑ n : Fin (d + 1), (|((scale d).coef n).re| + slack d)) * (4 + d) ^ d, by positivity, fun P _ X Y H h e γ ℓ G big nonneg pos small c le => ?_⟩
  obtain ⟨𝕊, N, vol⟩ := Room.exists_free Y big
  obtain ⟨Z⟩ : Nonempty (Extension 𝕊) := inferInstance
  have cv : IsConvex (polar e + (3 : ℝ) • G).1 := Divisors.add_mem h.2 (Divisors.smul_mem zero_le_three c)
  let E : Z.model.Sheaf h := Z.model.again.push (polar e).2 ((Z.sheaf big N).twist _ cv)
  have ray (n : ℕ) : IsConvex (Submodule.inclusion e.le (n • (Y.all.axes h).h) + (polar e + (3 : ℝ) • G)).1 := Divisors.add_mem (nsmul_mem h.2 n) cv
  have size (n : Fin (d + 1)) : E.size (n.1 • (Y.all.axes h).h) ≤ (4 + d) ^ d * X.vol G := by
    rw [← X.vol_smul c (by positivity)]
    refine ((Z.size_sheaf big N (ray n)).trans (vol _ (ray n))).trans_le (Free.vol_mono X (ray n) (Divisors.smul_mem (by positivity) c) fun p => ?_)
    change n.1 • h.1 p + (h.1 p + 3 * G.1 p) ≤ (4 + d) * G.1 p
    rw [nsmul_eq_mul]; linarith [le p, mul_le_mul (Nat.cast_le.2 n.is_le) (le p) (nonneg p) d.cast_nonneg]
  have eq : PolyFun.comap (Submodule.inclusion e.le).toAddMonoidHom (polar e) (.shift ((3 : ℝ) • G) (volume X H)) = E.hilbert := polyFun_ext fun g k =>
    have m : IsConvex (Submodule.inclusion e.le g + (polar e + (3 : ℝ) • G)).1 := Divisors.add_mem k cv
    (congrArg _ (add_assoc ..)).trans ((volume_eq Y big _ m).trans ((E.hilbert_eq k).trans ((Z.size_sheaf big N m).trans (vol _ m))).symm)
  have l := (le_abs_self _).trans (small Z.model _ E.cx (IsThickComplex.along E.isThickCx pos))
  rw [norm_complex_eq_sum_size, sum_range, mul_sum] at l
  rw [euler, LinearMap.comp_apply, eq, mul_assoc, sum_mul]
  refine (add_le_add_right l (∑ n, ((scale d).coef n).re * E.hilbert (n.1 • (Y.all.axes h).h))).trans (sum_add_distrib.ge.trans (sum_le_sum fun n _ => ?_))
  rw [E.hilbert_eq (g := n.1 • (Y.all.axes h).h) (nsmul_mem h.2 n)]
  exact (add_mul ..).ge.trans (mul_le_mul (add_le_add_left (le_abs_self _) _) (size n) ENNReal.toReal_nonneg (by positivity))

variable (d) in
theorem exists_near : ∃ C > 0, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Model P d⦄ (Y : X.Over) ⦃H h : (convex P).Convex⦄ (e : Deg h = Deg H) ⦃γ ℓ⦄ ⦃g R : Deg H⦄, X.IsBig H → 0 ≤ h.1 →
    0 ≤ γ.1 → (∀ Y : X.Over, HasNorm (h := h) Y γ ℓ (slack d)) → IsConvex g.1 → IsConvex (g - R).1 → 0 ≤ R.1 →
      ∃ (Y' : X.Over) (E : Y'.Sheaf H), IsNear C ((2 * (GradedComplexes.charge (scale d)).eval 1)⁻¹ • euler Y e ℓ) h g R E := by
  obtain ⟨C, pC, bound⟩ := exists_euler_le d
  have pc := GradedComplexes.charge_pos (s := scale d) rfl
  refine ⟨2 * (d + 1) * C / (2 * (GradedComplexes.charge (scale d)).eval 1), by positivity, fun P _ X Y H h e γ ℓ g R big nonneg pos small cg cR eff => ?_⟩
  obtain ⟨𝕊, N, vol⟩ := Room.exists_free Y big
  obtain ⟨𝕋, M, chi, -⟩ := (small Y).exists_lift pos 𝕊 e
  obtain ⟨Z⟩ : Nonempty (Extension 𝕋) := inferInstance
  have pp := (small Y).point_pos pos 𝕊
  have lp : (charge h Y + ℓ) FormsAsCovers.Near.Lift.point ≤ 2 * (GradedComplexes.charge (scale d)).eval 1 := by
    rw [LinearMap.add_apply, charge_point]; linarith [le_abs_self (ℓ FormsAsCovers.Near.Lift.point), (small Y).abs_point_le pos 𝕊]
  obtain ⟨F, free, size⟩ : ∃ F : Z.model.Sheaf H, IsTorsionFree F.M ∧ ∀ a : Deg H, IsConvex a.1 →
      F.size (a + polar e) = euler Y e ℓ (.shift a (volume X H)) / (charge h Y + ℓ) FormsAsCovers.Near.Lift.point := ⟨Z.sheaf big (M N), Z.isTorsionFree _, fun a c => by
    rw [Z.size_sheaf big _ (a := a + polar e) (Divisors.add_mem c h.2), chi, polyFun_ext fun g c => (vol g c).trans (volume_eq Y big g c).symm]
    exact congrArg ((charge h Y + ℓ) · / _) (PolyFun.ext fun _ => congrArg (volume X H) (by rw [AddMonoidHom.id_apply]; abel))⟩
  generalize (charge h Y + ℓ) FormsAsCovers.Near.Lift.point = p at *
  generalize 2 * (GradedComplexes.charge (scale d)).eval 1 = q at *
  have pq := pp.trans_le lp
  have le : (g - R + polar e).1 ≤ (g + polar e).1 := add_le_add_left (sub_le_self _ eff) _
  obtain ⟨Q, kills, -, rows⟩ := F.exists_cut (a := g - R + polar e) (b := g + polar e) (Divisors.add_mem cR h.2) (Divisors.add_mem cg h.2) le fun _ _ => free.injective (add_le_add_right le _)
  obtain ⟨E, mult⟩ := Q.exists_multiple (div_pos pp pq).le (div_le_one_of_le₀ lp pq.le)
  have step {a v G : Deg H} {θ : ℝ} (c : IsConvex a.1) (k : IsConvex G.1) (x : h.1 ≤ G) (y : a.1 ≤ G) (o : θ ∈ Set.Ioc 0 1) (l : v.1 ≤ θ • G) :
      p / q * (F.size (a + polar e + v) - F.size (a + polar e)) ≤ (d + 1) * C / q * θ * X.vol G := by
    have := o.1
    grw [free.size_mono (a := a + polar e + v) (b := a + polar e + θ • G) (add_le_add_right l _), free.step_le (a := a + polar e) (Divisors.add_mem c h.2) k (nonneg.trans x) o,
      free.size_mono (b := (3 : ℝ) • G + polar e) fun p => show a.1 p + h.1 p + 2 * G.1 p ≤ 3 * G.1 p + h.1 p by linarith [y p],
      size ((3 : ℝ) • G) (Divisors.smul_mem zero_le_three k), bound Y e big nonneg pos small k x]
    exact le_of_eq (by field_simp)
  have low {a G : Deg H} (y : (a + g).1 ≤ G) : (a + (g - R)).1 ≤ G := (add_le_add_right (sub_le_self _ eff) _).trans y
  simp only [← add_assoc] at rows
  refine ⟨_, E, fun a => congr($(polyFun_ext (q := FormsAsCovers.Near.Lift.convolve (q⁻¹ • euler Y e ℓ) (cut (volume X H) g R)) fun a c => ?_) a), mult.kills E.plain (by simpa using kills),
    fun {a G θ} c k x y o l => ?_, fun {a v G θ} c k x y o cv l => ?_⟩
  · refine (E.hilbert_eq c).trans ((mult.dim a).trans ((congrArg _ (rows a c).1).trans ?_))
    change _ = q⁻¹ * euler Y e ℓ (.shift a _)
    rw [size (a + g) (Divisors.add_mem c cg), size (a + _) (Divisors.add_mem c cR),
      show PolyFun.shift a (cut (volume X H) g R) = .shift (a + g) (volume X H) - .shift (a + (g - R)) (volume X H) by ext; simp [cut, add_assoc], map_sub]
    field_simp
  · have := step (a := a + (g - R)) (Divisors.add_mem c cR) k x (low y) o l
    rw [show a + (g - R) + polar e + R = a + g + polar e by abel, ← (rows a c).1] at this
    have := Free.vol_nonneg X k; have := o.1
    exact (mult.dim a).trans_le (le_trans ‹_› (by gcongr; linarith [d.cast_nonneg (α := ℝ)]))
  have ker : Kernels Q.M a v (thin Q.M a v) := fun s m u => by
    linarith [loss_le_thin (Q.finite a) (Q.finite _) m u, loss_eq (s := s) (Q.finite a) (Q.finite (a + v)), reach_le_right (M := Q.M) (a := a) (s := s) (Q.finite (a + v))]
  have thin (a) : thin F.M a v ≤ F.size (a + v) - F.size a := ((kernels_iff (F.finite _) (F.finite _) cv).1 (free.kernels a v)).trans_eq (by simp; rfl)
  refine (mult.kernels (div_pos pp pq).le ker).mono ?_
  grw [(rows a c).2 v cv, thin, thin, mul_add, step (a := a + g) (Divisors.add_mem c cg) k x y o l.2, step (a := a + (g - R)) (Divisors.add_mem c cR) k x (low y) o l.2]
  exact le_of_eq (by ring)

end FormsAsCovers.Summit.Near
