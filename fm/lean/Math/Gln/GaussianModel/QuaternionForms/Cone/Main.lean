import Gln.GaussianModel.QuaternionForms.Cone.LocalGroups

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Cone Spin Quaternion
open GaussianFoundations (Flow)
variable {K E ι : Type} [CField K] [VField E] {α : Translations K Flow.line} [α.Integral] {o : α.Place} {C : o.Completion} {s : Spot}

namespace Place.Completion
variable (C)

theorem exists_shape (h : o.IsOver s) : ∃ Y, C.disc.Obeys Y ∧ Y.H = s.elim pin ⊤ ∧ Y.image (inertia _) = Y.H ∧ ∀ σ, Y.rot σ ∈ Y.H := by
  obtain ⟨κ, A⟩ := α.arithmetic
  obtain ⟨Y, y, -⟩ := C.disc.exists_obeys
  obtain ⟨D, μ, S, -, e⟩ := A.exists_splits h C
  have im := (e ▸ C.local h y : Local s (μ s) _ _).image S A.full
  have eq (Y : Shape o.D) : Y.image (inertia _) = Y.H := by
    rw [show inertia o.D = ⊥ from eq_bot_iff.2 fun σ m => o.pos_injective (m.trans pos_one.symm), Y.image_bot]
  rw [eq] at im
  obtain _ | p := s
  · obtain ⟨g, im⟩ := im
    have e : (Y.conj g⁻¹).H = pin := by simp [im]
    exact ⟨_, y.conj g⁻¹, e, eq _, fun σ => e.ge (normalizer_pin.le ((eq _).trans e ▸ Shape.mem_normalizer_image _ (Shape.rot_mem _ σ)))⟩
  exact ⟨Y, y, im, eq Y, fun _ => Eq.ge im trivial⟩

set_option maxHeartbeats 600000 in
theorem coulomb (h : o.IsOver none) {c : Const C.F →ᵣ 𝒪 E} (x : ι → Point c) (z : ∀ i, (x i).depth ≠ 0) (t : ∀ i, (x i).depth ≠ ⊤) :
    ∃ r : ι → ℍ, ∀ i j, (r i).re = 0 ∧ (x i).depth = .ofReal ‖r i‖⁻¹ ∧
      (∀ σ, x i = C.S.move σ (x j) ↔ r i = (expo σ)⁻¹ • r j ∨ r i = -((expo σ)⁻¹ • r j)) ∧
      (C.disc.green (x i) (x j)).restrict {σ | x i ≠ C.S.move σ (x j)} =
        (haar o.D).withDensity fun σ => 2⁻¹ * (‖r i - (expo σ)⁻¹ • r j‖ₑ⁻¹ + ‖r i + (expo σ)⁻¹ • r j‖ₑ⁻¹) := by
  obtain ⟨Y, y, H : _ = pin, im, rot⟩ := C.exists_shape h
  obtain ⟨a, p⟩ := y x z t
  have n := (im.trans H).trans_ne pin_ne_top
  have sign (b : ℍ) (σ : o.D) : hopf (b * (Y.u σ)⁻¹) = (expo σ)⁻¹ • hopf b ∨ hopf (b * (Y.u σ)⁻¹) = -((expo σ)⁻¹ • hopf b) := by
    rw [show (expo σ)⁻¹ = Real.exp (-pos σ / 2) ^ 2 by rw [← Real.exp_nat_mul, expo, ← Real.exp_neg]; ring_nf, ← hopf_smul]
    exact hopf_eq_or_iff.2 ⟨_, inv_mem (H.le (rot σ)), by simp [Y.u_inv]⟩
  refine ⟨hopf ∘ a, fun i j => ⟨re_hopf _, by simp [p.depth], fun σ => ?_, (y.green_eq (Spot.line h) n p i j).trans
    (congrArg (haar o.D).withDensity (funext fun σ => ?_))⟩⟩
  · rw [y.pole_iff (Spot.line h) n p, H, ← hopf_eq_or_iff]; obtain e | e := sign (a j) σ <;> simp [e, or_comm]
  · rw [Shape.density, H, newton_pin]; obtain e | e := sign (a j) σ <;> simp [e, ← sub_eq_add_neg, add_comm]

end Place.Completion

namespace Largest
variable (T : Largest C)

theorem rigid : T.Y.Rigid := by
  obtain ⟨s, h⟩ := α.arithmetic.choose_spec.exists_spot o
  have im := (T.holds (eventually_image C h)).2 _ _ T.obeys
  cases s; exacts [im.elim fun g e => ⟨T.bot, e ▸ span_pin⟩, ⟨T.bot, Eq.symm im ▸ span_top⟩]

theorem unique {c : Const _ →ᵣ 𝒪 E} {x : ι → Point c} {a b} (h : T.disc.Places T.Y x a) (k : T.disc.Places T.Y x b) : ∃ g : S3, ∀ i, b i = g.1 * a i :=
  h.unique k T.rigid

theorem image_prime {p : Nat.Primes} (h : o.IsOver p) : T.Y.image (inertia _) = ⊤ := (T.holds (eventually_image C h)).2 _ _ T.obeys

theorem line (h : o.IsOver none) : Scaled.Line T.M.G := Spot.line (T.holds (eventually_image C h)).1

theorem ne_top (h : o.IsOver none) : T.Y.image (inertia _) ≠ ⊤ := ((T.holds (eventually_image C h)).2 _ _ T.obeys).elim fun g e => e ▸ conjBy_pin_ne g

theorem configurations (h : o.IsOver none) (ι : Type) : ∃ f : (ι → ℍˣ) → Pt (ConfigurationRing (Hat T.M.L) ι), Continuous f ∧
    (∀ a, T.disc.Places T.Y (fun i => (ConfigurationRing.var _ i).map (f a).hom) (a ·)) ∧ (∀ a b, f a = f b ↔ ∃ g : S3, ∀ i, b i = g.1 * a i) ∧
      ∀ p, (∀ i, (ConfigurationRing.var _ i).depthAt p ≠ 0) → (∀ i, (ConfigurationRing.var _ i).depthAt p ≠ ⊤) → p ∈ range f := by
  obtain ⟨f, c, p⟩ := T.obeys.exists_configuration_of_positions (T.line h) (T.ne_top h) T.rigid ι
  have e (q : Pt (ConfigurationRing (Hat T.M.L) ι)) : (ConfigurationRing.lift fun i => (ConfigurationRing.var _ i).map q.hom).pt = q := by rw [← ConfigurationRing.comp_lift, ConfigurationRing.lift_var_eq_id]; exact q.pt_hom
  refine ⟨f, c, p, fun a b => by simpa only [e] using T.obeys.pt_eq_iff (T.line h) (T.ne_top h) T.rigid (p a) (p b), fun q z t => ?_⟩
  obtain ⟨a, k⟩ := T.obeys (fun i => (ConfigurationRing.var _ i).map q.hom) (by simpa only [← Point.depthAt_pt, q.pt_hom]) (by simpa only [← Point.depthAt_pt, q.pt_hom])
  exact ⟨fun i => .mk0 _ (k.ne_zero i), (e _).symm.trans (((T.obeys.pt_eq_iff (T.line h) (T.ne_top h) T.rigid (p _) k).2 ⟨1, by simp⟩).trans (e q))⟩

theorem green (h : o.IsOver none) {c : Const _ →ᵣ 𝒪 E} {x : ι → Point c} {a} (p : T.disc.Places T.Y x a) (i j) :
    (T.disc.green (x i) (x j)).restrict {σ | x i ≠ T.M.T.hat.move σ (x j)} = T.Y.measure (a i) (a j) := T.obeys.green_eq (T.line h) (T.ne_top h) p i j

end Largest
end QuaternionForms.Translations
