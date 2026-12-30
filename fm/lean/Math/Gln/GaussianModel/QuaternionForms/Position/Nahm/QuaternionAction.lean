import Gln.GaussianModel.QuaternionForms.Position.Nahm.SphericalHarmonics
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.NahmPoleTheorems

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Module
open Spin (turn)

theorem exists_rep {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (J : Fin 3 → End ℝ V)
    (h : ∀ s, J (s + 1) * J (s + 2) - J (s + 2) * J (s + 1) = -J s) (v : V) : ∃ F : S3 → V, F 1 = v ∧ ∀ Λ : V →ₗ[ℝ] ℝ,
      Continuous (Λ ∘ F) ∧ ∀ s q, HasDerivAt (fun θ => Λ (F (q * turn s θ))) (Λ (J s (F q))) 0 := by
  let e := (finBasis ℝ V).equivFun
  let A (s) := LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ J s ∘ₗ e.symm.toLinearMap)
  have ap (s x) : A s x = e (J s (e.symm x)) := rfl
  clear_value A e
  obtain ⟨ρ, c, o, m, t⟩ := Spin.exists_action_of_nahm_pole A fun s => ContinuousLinearMap.ext fun x => by simpa [ap] using congr(e ($(h s) (e.symm x)))
  refine ⟨fun q => e.symm (ρ q (e v)), by simp [o], fun Λ => ?_⟩
  let L := LinearMap.toContinuousLinearMap (Λ ∘ₗ e.symm.toLinearMap)
  refine ⟨L.continuous.comp (c.clm_apply continuous_const), fun s q => ?_⟩
  have := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_exp_smul_const (A s) (0 : ℝ)).clm_apply (hasDerivAt_const _ (ρ q (e v))))
  simpa [m, t, L, comp_def, ap] using this

variable {D C : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] [Calculus C] {F G : S3 → El C}

structure IsOrbit (F : S3 → El C) : Prop where
  finite : ∃ W : Submodule ℝ (El C), W.FG ∧ ∀ q, F q ∈ W
  deriv (s q a) : HasDerivAt (fun θ => F (q * turn s θ) a) (J s (F q) a) 0

namespace IsOrbit

theorem add (f : IsOrbit F) (g : IsOrbit G) : IsOrbit fun q => F q + G q :=
  let ⟨V, v, m⟩ := f.finite; let ⟨W, w, n⟩ := g.finite
  ⟨⟨V ⊔ W, v.sup w, fun q => Submodule.add_mem_sup (m q) (n q)⟩, fun s q a => by simpa using (f.deriv s q a).fun_add (g.deriv s q a)⟩

theorem mul (f : IsOrbit F) (g : IsOrbit G) : IsOrbit fun q => F q * G q :=
  let ⟨V, v, m⟩ := f.finite; let ⟨W, w, n⟩ := g.finite
  ⟨⟨V * W, v.mul w, fun q => Submodule.mul_mem_mul (m q) (n q)⟩, fun s q a => by simpa [J_mul] using (f.deriv s q a).fun_mul (g.deriv s q a)⟩

theorem const (c : ℝ) : IsOrbit fun _ => algebraMap ℝ (El C) c := by
  have j (s) : J s (1 : El C) = 0 := by simpa using J_mul (C := C) s 1 1
  exact ⟨⟨_, Submodule.fg_span_singleton _, fun _ => Submodule.mem_span_singleton_self _⟩, by simp [Algebra.algebraMap_eq_smul_one, j, hasDerivAt_const]⟩

theorem linear (f : IsOrbit F) (Λ : El C →ₗ[ℝ] ℝ) (s q) : HasDerivAt (fun θ => Λ (F (q * turn s θ))) (Λ (J s (F q))) 0 := by
  obtain ⟨V, v, m⟩ := f.finite
  obtain ⟨W, w, m, n⟩ : ∃ W : Submodule ℝ (El C), FiniteDimensional ℝ W ∧ (∀ q, F q ∈ W) ∧ J s (F q) ∈ W :=
    ⟨_, Finite.iff_fg.2 (v.sup (v.map (J s))), fun q => Submodule.mem_sup_left (m q), Submodule.mem_sup_right ⟨_, m q, rfl⟩⟩
  suffices ∀ L : W →ₗ[ℝ] ℝ, HasDerivAt (fun θ => L ⟨_, m (q * turn s θ)⟩) (L ⟨_, n⟩) 0 from this (Λ ∘ₗ W.subtype)
  intro L
  have := (Submodule.span_eq_top_of_ne_zero (s := range fun a => (El.eval a).toLinearMap ∘ₗ W.subtype) fun z n => by
    simpa [Subtype.ext_iff, El.ext_iff, -ZeroMemClass.coe_eq_zero] using n).ge (Submodule.mem_top (x := L))
  induction this using Submodule.span_induction with
  | mem L h => obtain ⟨a, rfl⟩ := h; exact f.deriv s q a
  | zero => exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | add _ _ _ _ h k => exact h.fun_add k
  | smul c _ _ h => exact h.const_mul c

theorem mean_eq (f : IsOrbit F) (τ q) : meanLinearMap C τ (F q) = meanLinearMap C τ (F 1) := by
  have h (s q θ) : meanLinearMap C τ (F (q * turn s θ)) = meanLinearMap C τ (F q) := by
    have d (θ) : HasDerivAt (fun θ => meanLinearMap C τ (F (q * turn s θ))) 0 θ := by
      have := f.linear (meanLinearMap C τ) s (q * turn s θ)
      rw [← sub_self θ] at this
      simpa [mul_assoc, ← Spin.turn_add] using this.comp_sub_const θ θ
    simpa using is_const_of_deriv_eq_zero (fun θ => (d θ).differentiableAt) (fun θ => (d θ).deriv) θ 0
  obtain ⟨α, β, γ, rfl⟩ := Spin.exists_turns q
  rw [h, h, ← h 0 1 α, one_mul]

theorem unique (f : IsOrbit F) (g : IsOrbit G) (e : F 1 = G 1) (q) : F q = G q := by
  have d : IsOrbit fun q => F q - G q := by simpa [sub_eq_add_neg] using f.add ((const (-1)).mul g)
  refine sub_eq_zero.1 (El.ext fun a => .trans (eq_zero_of_mean (El.continuous _) (le_of_eq ?_)) (El.zero_apply a).symm)
  simpa [e, meanLinearMap_apply] using (d.mul d).mean_eq (level a) q

end IsOrbit

theorem exists_orbit (Y : harm C) : ∃ F : S3 → harm C, IsOrbit (fun q => (F q).1) ∧ F 1 = Y ∧ ∀ a, Continuous fun q => (F q).1 a := by
  obtain ⟨W, w, r, m⟩ := Y.2
  have := w.finite
  have z {f} (m : f ∈ W) : R f = 0 := r m
  obtain ⟨F, o, h⟩ := exists_rep w.op (fun s => LinearMap.ext fun f => Subtype.ext <| by
    simpa [z f.2, z (w.mem s _ f.2), eq_neg_iff_add_eq_zero, add_comm] using congr($(Calculus.nahmEquation s) f.1).symm) ⟨Y, m⟩
  exact ⟨fun q => ⟨F q, W, w, r, (F q).2⟩, ⟨⟨W, Finite.iff_fg.1 this, fun q => (F q).2⟩, fun s q a => (h ((El.eval a).toLinearMap ∘ₗ W.subtype)).2 s q⟩,
    by simp [o], fun a => (h ((El.eval a).toLinearMap ∘ₗ W.subtype)).1⟩

theorem exists_act : ∃ ρ : S3 → harm C →ₐ[ℝ] harm C, ∀ Y, IsOrbit (fun q => (ρ q Y).1) ∧ ρ 1 Y = Y ∧ ∀ a, Continuous fun q => (ρ q Y).1 a := by
  choose F h o c using exists_orbit (C := C)
  have k (c q) : F (algebraMap ℝ _ c) q = algebraMap ℝ _ c := Subtype.ext ((h _).unique (.const c) (by simp [o]) q)
  refine ⟨fun q => ⟨⟨⟨⟨(F · q), by simpa using k 1 q⟩, fun X Y => ?_⟩, by simpa using k 0 q, fun X Y => ?_⟩, (k · q)⟩, fun Y => ⟨h Y, o Y, c Y⟩⟩
  · exact Subtype.ext ((h _).unique ((h X).mul (h Y)) (by simp [o]) q)
  · exact Subtype.ext ((h _).unique ((h X).add (h Y)) (by simp [o]) q)

def act : S3 → harm C →ₐ[ℝ] harm C := exists_act.choose

variable (Y : harm C)

theorem isOrbit_act : IsOrbit fun q => (act q Y).1 := (exists_act.choose_spec Y).1
@[simp] theorem act_one : act 1 Y = Y := (exists_act.choose_spec Y).2.1

theorem act_mul (p q : S3) : act (p * q) Y = act q (act p Y) := by
  have ⟨⟨W, w, m⟩, d⟩ := isOrbit_act Y
  exact Subtype.ext (IsOrbit.unique (F := fun q => (act (p * q) Y).1) ⟨⟨W, w, fun _ => m _⟩, fun s q => by simpa [mul_assoc] using d s (p * q)⟩
    (isOrbit_act (act p Y)) (by simp) q)

def hat (a : C) : harm C →ₐ[ℝ] C(S3, ℝ) where
  toFun Y := ⟨fun q => (act q Y).1 a, (exists_act.choose_spec Y).2.2 a⟩
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp; rfl
  map_mul' _ _ := by ext; simp; rfl
  commutes' _ := by ext; simp [Algebra.algebraMap_eq_smul_one]

theorem hat_apply (a : C) (q) : hat a Y q = (act q Y).1 a := rfl

@[simps] def spinOp (s : Fin 3) (Y : harm C) : harm C := ⟨J s Y.1, J_harm Y.2 s⟩

theorem hasDerivAt_hat (a : C) (s q) : HasDerivAt (fun θ => hat a Y (turn s θ * q)) (hat a (spinOp s Y) q) 0 := by
  obtain ⟨Λ, e⟩ := LinearMap.exists_extend (p := (harm C).toSubmodule) ((El.eval a).comp ((harm C).val.comp (act q))).toLinearMap
  have e (Y : harm C) : (act q Y).1 a = Λ Y.1 := congr($e Y).symm
  simpa [hat_apply, act_mul, e] using (isOrbit_act Y).linear Λ s 1

theorem integral_hat {κ r : ℝ} (p : 2⁻¹ ≤ κ) (c : casimir J Y.1 = κ ^ 2 • Y.1) (z : 0 ≤ r) (l : r < 1) (a : C) (b : S3) :
    ∫ q, hat a Y q / ‖1 - r • (b⁻¹ * q).1‖ ^ 2 ∂haarOn ⊤ = r ^ (2 * κ - 1) * hat a Y b / (2 * κ) := by
  have : ∑ s, spinOp s (spinOp s Y) = (4⁻¹ - κ ^ 2) • Y := Subtype.ext (by simp [sub_smul, ← c, casimir_apply])
  rw [Spin.integral_harmonic (j := κ - 2⁻¹) (map_continuous _) (fun _ => map_continuous _) (fun _ => map_continuous _) (hasDerivAt_hat Y a)
    (fun s => hasDerivAt_hat (spinOp s Y) a s) (fun q => ?_) (by linarith) z l]
  · ring_nf
  have := congr(hat a $this q)
  simp only [map_sum, map_smul, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul] at this
  rw [this]; ring

variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C] [Solves D C]

theorem exists_hat_smul (σ : D) : ∃ Z : harm C, ∀ a, hat (σ • a) Y = hat a Z := by
  choose T v r j using Solves.exists_comp (C := C) σ
  let L : End ℝ (El C) := ⟨⟨T, fun _ _ => by ext; simp [v]⟩, fun _ _ => by ext; simp [v]⟩
  have c : Commutes L := fun s f => by ext; simp [L, j, v]
  obtain ⟨W, w, p, m⟩ := Y.2
  have := w.finite
  have : L Y.1 ∈ harm C := by
    refine ⟨W.map L, ⟨inferInstance, ?_⟩, ?_, _, m, rfl⟩
    · rintro s _ ⟨f, m, rfl⟩; exact ⟨_, w.mem s f m, (c s f).symm⟩
    · rintro _ ⟨f, m, rfl⟩; exact El.ext (by simp [L, r, show R f = 0 from p m])
  have ⟨⟨V, f, m⟩, d⟩ := isOrbit_act Y
  refine ⟨⟨_, this⟩, fun a => ContinuousMap.ext fun q => ?_⟩
  rw [hat_apply, hat_apply, ← v]
  exact congr($(IsOrbit.unique (F := fun q => T (act q Y).1) ⟨⟨_, f.map L, fun q => ⟨_, m q, rfl⟩⟩, by simpa [v, j] using fun s q a => d s q (σ • a)⟩
    (isOrbit_act ⟨_, this⟩) (by simp [L]) q) a)

end QuaternionForms.Position
