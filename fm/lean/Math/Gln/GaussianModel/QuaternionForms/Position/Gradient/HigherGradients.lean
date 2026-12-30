import Gln.GaussianModel.QuaternionForms.Position.Gradient.PotentialGradient

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false

variable {D C X X' : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] [SecondCountableTopology C]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X] {H : Set (X → ℝ≥0∞)} [Boxed H] {V : Set X} {Y : Cut H V}
  [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] [SigmaCompactSpace X'] {H' : Set (X' → ℝ≥0∞)} [Boxed H'] {p q : X' → X}
  {W : Cut H' (p ⁻¹' V ∩ q ⁻¹' V)} (G : Y.Gradient) (π : X → C) {G' : W.Gradient}
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C] {P : Profile D} {K : Set ℝ} {φ f g : C → ℝ} {α : ℝ → ℝ}
  {S T : Set (C → ℝ)} {u : C → ℍ}

variable (D)

structure Sheaf (S : Set (C → ℝ)) : Prop where
  add {f g : C → ℝ} : f ∈ S → g ∈ S → (fun a => f a + g a) ∈ S
  mul {f g : C → ℝ} : f ∈ S → g ∈ S → (fun a => f a * g a) ∈ S
  rad {α : ℝ → ℝ} : ContDiff ℝ ∞ α → (fun a => α (level a)) ∈ S
  move {f : C → ℝ} (σ : D) : f ∈ S → (fun a => f (σ • a)) ∈ S
  glue {f : C → ℝ} : (∀ τ, ∃ g ∈ S, ∀ᶠ x in 𝓝 τ, ∀ a, level a = x → g a = f a) → f ∈ S

def up (S : Set (C → ℝ)) : Set (C → ℝ) :=
  {f ∈ S | ∃ u : C → ℍ, (∀ σ : D, Has G π (fun a => f (σ • a)) fun a => u (σ • a)) ∧ ∀ s, (fun a => part s (u a)) ∈ S}

def Sends (S T : Set (C → ℝ)) : Prop := ∀ ⦃P : Profile D⦄ ⦃α K φ⦄, ContDiff ℝ ∞ α → IsCompact K → Supp K φ → tsupport α ⊆ clear P K → φ ∈ S →
  (fun b => α (level b) * U P φ b) ∈ T

def Dens (F : X → ℝ) : Prop := ∀ τ : ℝ, ∃ ρ, Sm H V π ρ ∧ ∃ N ∈ 𝓝 τ, ∀ᵐ x ∂G.μ, level (π x) ∈ N → F x = ρ (π x) * ‖eta G π x‖ ^ 2

def base : Set (C → ℝ) := {f ∈ up D G π (up D G π {f | Continuous f}) | ∀ σ : D, Dens G π (G.Δ fun x => f (σ • π x))}

variable {D G π}

theorem sheaf_continuous : Sheaf D {f : C → ℝ | Continuous f} :=
  ⟨.add, .mul, fun a => a.continuous.comp continuous_level, fun σ c => Continuous.comp c (continuous_const_smul σ), fun h =>
    continuous_iff_continuousAt.2 fun a => let ⟨_, c, e⟩ := h (level a)
      (Continuous.continuousAt c).congr ((continuous_level.continuousAt.eventually e).mono fun b h => h b rfl)⟩

theorem Sheaf.const (h : Sheaf D S) (r : ℝ) : (fun _ => r) ∈ S := h.rad contDiff_const

theorem Sheaf.up (h : Sheaf D S) (c : Covers G π) : Sheaf D (up D G π S) where
  add := fun ⟨m, u, a, p⟩ ⟨n, w, b, q⟩ => ⟨h.add m n, fun a => u a + w a, fun σ => (a σ).add (b σ), fun s => by simpa using h.add (p s) (q s)⟩
  mul := fun {f g} ⟨m, u, a, p⟩ ⟨n, w, b, q⟩ =>
    ⟨h.mul m n, fun a => f a • w a + g a • u a, fun σ => (a σ).mul (b σ), fun s => by simpa using h.add (h.mul m (q s)) (h.mul n (p s))⟩
  rad {α} a := ⟨h.rad a, fun a => deriv α (level a) • 1, fun σ => by
    simpa [deriv_comp_const_add, ← Quaternion.coe_mul_eq_smul] using c.rad (α := fun τ => α (pos σ + τ)) (by fun_prop),
    fun s => by simpa using h.mul (h.rad (smooth_deriv a)) (h.const (part s 1))⟩
  move σ := fun ⟨m, u, a, p⟩ => ⟨h.move σ m, fun a => u (σ • a), fun τ => by simpa [mul_smul] using a (σ * τ), fun s => h.move σ (p s)⟩
  glue {f} k := by
    choose g m e using k
    choose m u a p using m
    have one (τ) : Has G π (g τ) (u τ) := by simpa using a τ 1
    have near (τ) : ∀ᶠ x in 𝓝 τ, ∀ a, level a = x → u τ a = u (level a) a := by
      filter_upwards [(e τ).eventually_nhds]; rintro _ j a rfl
      exact c.congr (one _) (one _) ((j.and (e _)).mono fun x j b l => (j.1 b l).trans (j.2 b l).symm)
    refine ⟨h.glue fun τ => ⟨_, m τ, e τ⟩, fun a => u (level a) a, fun σ => c.glue fun τ => ⟨_, _, a (pos σ + τ) σ, ?_⟩,
      fun s => h.glue fun τ => ⟨_, p τ s, (near τ).mono fun _ j a l => by rw [j a l]⟩⟩
    filter_upwards [(continuous_const_add (pos σ)).continuousAt.eventually ((e _).and (near _))] with x j a l
    exact ⟨j.1 _ (by simp [l]), j.2 _ (by simp [l])⟩

theorem Sheaf.iterate (h : Sheaf D S) (c : Covers G π) (n) : Sheaf D ((Position.up D G π)^[n] S) := by
  induction n generalizing S with
  | zero => exact h
  | succ n i => exact i (h.up c)

theorem has_of_up (m : f ∈ up D G π S) : ∃ u, Has G π f u ∧ ∀ s, (fun a => part s (u a)) ∈ S := m.2.imp fun _ h => ⟨by simpa using h.1 1, h.2⟩
theorem smooth_of_up (m : f ∈ up D G π S) : Sm H V π f := let ⟨_, h, _⟩ := has_of_up m; h.1

theorem inner_of_up (m : f ∈ up D G π (up D G π S)) (n : g ∈ up D G π (up D G π S)) :
    ∃ ρ, Sm H V π ρ ∧ ∀ᵐ x ∂G.μ, inner ℝ (G.d (fun x => f (π x)) x) (G.d (fun x => g (π x)) x) = ρ (π x) * ‖eta G π x‖ ^ 2 := by
  obtain ⟨u, a, p⟩ := has_of_up m
  obtain ⟨w, b, q⟩ := has_of_up n
  have s (i) := (smooth_of_up (p i)).mul (smooth_of_up (q i))
  refine ⟨_, (((s 0).add (s 1)).add (s 2)).add (s 3), ?_⟩
  filter_upwards [a.eq, b.eq] with x a b
  rw [a, b, ← re_herm, herm_op_smul, op_smul_herm, herm_self_smul]; simp [part_apply]; ring

theorem sheaf_base (c : Covers G π) : Sheaf D (base D G π) := by
  have h := ((sheaf_continuous (D := D)).up c).up c
  refine ⟨fun {f g} m n => ⟨h.add m.1 n.1, fun σ τ => ?_⟩, fun {f g} m n => ⟨h.mul m.1 n.1, fun σ τ => ?_⟩, fun {α} a => ⟨h.rad a, fun σ τ => ?_⟩,
    fun σ m => ⟨h.move σ m.1, fun τ => by simpa [mul_smul] using m.2 (σ * τ)⟩, fun {f} k => ⟨h.glue fun τ => (k τ).imp fun _ k => ⟨k.1.1, k.2⟩, fun σ τ => ?_⟩⟩
  · obtain ⟨ρ, a, N, u, e⟩ := m.2 σ τ
    obtain ⟨ρ', b, N', v, e'⟩ := n.2 σ τ
    refine ⟨_, a.add b, _, inter_mem u v, ?_⟩
    filter_upwards [e, e', G.ae_mem, G.add (fun x => f (σ • π x)) fun x => g (σ • π x)] with x e e' k r l
    exact (r ((smooth_of_up (h.move σ m.1)).2 x k) ((smooth_of_up (h.move σ n.1)).2 x k)).2.trans (by rw [e l.1, e' l.2, add_mul])
  · obtain ⟨ρ, a, N, u, e⟩ := m.2 σ τ
    obtain ⟨ρ', b, N', v, e'⟩ := n.2 σ τ
    obtain ⟨ρ'', d, i⟩ := inner_of_up (h.move σ m.1) (h.move σ n.1)
    have sf := smooth_of_up (h.move σ m.1)
    have sg := smooth_of_up (h.move σ n.1)
    refine ⟨_, ((sf.mul b).add (sg.mul a)).add (d.add d), _, inter_mem u v, ?_⟩
    filter_upwards [e, e', i, G.ae_mem, G.mul (fun x => f (σ • π x)) fun x => g (σ • π x)] with x e e' i k r l
    exact (r (sf.2 x k) (sg.2 x k)).2.trans (by rw [e l.1, e' l.2, i]; ring)
  · have s : ContDiff ℝ ∞ fun τ => α (pos σ + τ) := by fun_prop
    exact ⟨_, (c.rad ((smooth_deriv (smooth_deriv s)).sub (smooth_deriv s))).1, _, univ_mem,
      (d_comp_log G (fun _ => c.affine) s).mono fun x e _ => by simpa only [level_smul, eta] using e.2⟩
  · obtain ⟨g, m, j⟩ := k (pos σ + τ)
    obtain ⟨ρ, a, N, u, e⟩ := m.2 σ τ
    refine ⟨ρ, a, _, inter_mem u ((continuous_const_add (pos σ)).continuousAt.eventually j).eventually_nhds, ?_⟩
    filter_upwards [e, G.ae_mem, G.congr (fun x => f (σ • π x)) fun x => g (σ • π x)] with x e k r l
    exact (r (((c.tendsto k).eventually l.2).mono fun y j => (j _ (by simp)).symm)).2.trans (e l.1)

theorem Has.supp (h : Has G π φ u) (c : Covers G π) (k : IsCompact K) (s : Supp K φ) (i) : Supp K fun a => part i (u a) := fun a n => by
  simp [c.congr h (c.const 0) (mem_of_superset (k.isClosed.compl_mem_nhds n) fun x n b e => s b (e ▸ n))]

theorem Has.part_potential_slope (h : Has G π φ u) (c : Covers G π) (k : IsCompact K) (s : Supp K φ) (i) {b : C} (o : level b ∈ clear P K) :
    part i (pot G π P K (slope G π φ) b) = U P (fun a => part i (u a)) b := by
  have t := h.supp c k s i
  have := (((continuousOn_ker o).mul ((part i).continuous.comp h.2).continuousOn).integrableOn_compact (μ := vol C)
    (isCompact_level k)).integrable_of_forall_notMem_eq_zero fun a n => by simp [show part i (u a) = 0 from t a n]
  rw [c.map_potential_clm k (c.integrableOn_slope k h.1) o]
  refine .trans (.trans (integral_congr_ae (ae_restrict_of_ae (h.eq.mono fun x e => ?_))) (setIntegral_eq_integral_of_ae_compl_eq_zero
    (G.ae_mem.mono fun x m n => ?_))) (c.integral this.1)
  · simp [slope, e, herm_self_smul]; ring
  · simp [show part i (u (π x)) = 0 from t _ fun k => n ⟨m, k⟩]

theorem exists_shift (a : ContDiff ℝ ∞ α) (t : tsupport α ⊆ clear P K) (c : Covers G π) (k : IsCompact K) (s : Supp K φ) (σ : D) :
    ∃ β, ContDiff ℝ ∞ β ∧ tsupport β ⊆ clear (P.shift σ) K ∧ ∀ b : C, α (level (σ • b)) * U P φ (σ • b) = β (level b) * U (P.shift σ) φ b ∧
      deriv α (level (σ • b)) * U P φ (σ • b) = deriv β (level b) * U (P.shift σ) φ b ∧
      α (level (σ • b)) • pot G π P K (slope G π φ) (σ • b) = β (level b) • pot G π (P.shift σ) K (slope G π φ) b := by
  refine ⟨fun τ => α (pos σ + τ) * Real.exp (-pos σ / 2), by fun_prop, fun y m x n =>
    (t ((continuous_const_add (pos σ)).closure_preimage_subset (support α) (tsupport_mul_subset_left m)) x n).shift, fun b => ?_⟩
  simp only [deriv_mul_const_field, deriv_comp_const_add, ← level_smul]
  by_cases m : level (σ • b) ∈ tsupport α; swap; · simp only [image_eq_zero_of_notMem_tsupport m, deriv_of_notMem_tsupport m]; simp
  have : U P φ (σ • b) = Real.exp (-pos σ / 2) * U (P.shift σ) φ b := by
    rw [s.U_eq, s.U_eq, ← integral_const_mul]
    exact setIntegral_congr_fun (isCompact_level k).measurableSet fun a n => by simp only [Cylinder.ker_smul (t m _ n), mul_assoc]
  simp only [this, mul_assoc, true_and, mul_smul]
  rw [pot, pot, ← integral_smul (Real.exp _)]
  exact congrArg _ (setIntegral_congr_fun (c.isCompact k).measurableSet fun a n => by simp only [Cylinder.ker_smul (t m _ n.2), mul_smul])

namespace Couples
variable (c : Couples D G π G')
include c

theorem has_move (k : IsCompact K) (f : Sm H V π φ) (s : Supp K φ) (a : ContDiff ℝ ∞ α) (t : tsupport α ⊆ clear P K) (σ : D) :
    Has G π (fun b => α (level (σ • b)) * U P φ (σ • b))
      fun b => (deriv α (level (σ • b)) * U P φ (σ • b)) • 1 + α (level (σ • b)) • pot G π P K (slope G π φ) (σ • b) := by
  obtain ⟨β, a, t, e⟩ := exists_shift a t c.toCovers k s σ
  simpa only [e] using c.has k f s a t

theorem sends_up (h : Sends D S T) (add : ∀ f ∈ T, ∀ g ∈ T, (fun a => f a + g a) ∈ T) : Sends D (up D G π S) (up D G π T) := by
  intro P α K φ a k s t m
  obtain ⟨u, f, p⟩ := has_of_up m
  refine ⟨h a k s t m.1, fun b => (deriv α (level b) * U P φ b) • 1 + α (level b) • pot G π P K (slope G π φ) b, c.has_move k f.1 s a t, fun i => ?_⟩
  convert add _ (h ((smooth_deriv a).mul (contDiff_const (c := part i 1))) k s (tsupport_mul_subset_left.trans (tsupport_deriv_subset.trans t)) m.1) _
    (h a k (f.supp c.toCovers k s i) t (p i)) using 2 with b
  by_cases z : α (level b) = 0
  · simp [z]; ring
  · simp [f.part_potential_slope c.toCovers k s i (t (subset_closure z))]; ring

theorem sends_iterate (n) : ∃ T, Sends D ((up D G π)^[n] {f | Continuous f}) T ∧ Sends D T ((up D G π)^[n + 1] {f | Continuous f}) := by
  suffices ∃ T, (∀ f ∈ T, ∀ g ∈ T, (fun a => f a + g a) ∈ T) ∧ Sends D ((up D G π)^[n] {f | Continuous f}) T ∧
    Sends D T ((up D G π)^[n + 1] {f | Continuous f}) from this.imp fun _ => And.right
  induction n with
  | zero =>
    refine ⟨{f | Sm H V π f}, fun _ a _ => Sm.add a, fun P α K φ a k s t m => c.smooth_U₂ k m s a t, fun P α K φ a k s t m => ?_⟩
    have := c.has k m s a t
    exact ⟨this.1.1, _, c.has_move k m s a t, fun i => (part i).continuous.comp this.2⟩
  | succ n h =>
    obtain ⟨T, add, u, v⟩ := h
    rw [iterate_succ_apply' _ (n + 1)]
    refine ⟨up D G π T, fun f ⟨m, u, a, p⟩ g ⟨n, w, b, q⟩ => ⟨add _ m _ n, fun a => u a + w a, fun σ => (a σ).add (b σ), fun s => ?_⟩,
      iterate_succ_apply' (up D G π) n _ ▸ c.sends_up u add, c.sends_up v fun _ m _ => (sheaf_continuous.iterate c.toCovers _).add m⟩
    simpa using add _ (p s) _ (q s)

theorem sends_tower (h : Sends D S T) (t : Sheaf D T) (n) : Sends D ((up D G π)^[n] S) ((up D G π)^[n] T) := by
  induction n generalizing S T with
  | zero => exact h
  | succ n i => exact i (c.sends_up h fun _ m _ => t.add m) (t.up c.toCovers)

theorem sends_base : Sends D (up D G π (up D G π {f | Continuous f})) (base D G π) := by
  have two := c.sends_tower (S := {f | Continuous f}) (fun P α K φ a k s t m => (c.smooth_U₂ k m s a t).1) sheaf_continuous 2
  refine fun P α K φ a k s t m => ⟨two a k s t m, fun σ τ => ?_⟩
  obtain ⟨β, a, t, e⟩ := exists_shift a t c.toCovers k s σ
  simp only [e]
  generalize P.shift σ = P at t
  by_cases n : τ ∈ tsupport β; swap
  · refine ⟨_, .const 0, _, isClosed_closure.compl_mem_nhds n, ?_⟩
    filter_upwards [G.ae_mem, G.const 0, G.congr (fun x => β (level (π x)) * U P φ (π x)) fun _ => 0] with x m z r l
    simp [z, r (((c.tendsto m).eventually (notMem_tsupport_iff_eventuallyEq.1 l)).mono (by simp +contextual))]
  obtain ⟨χ, b, u, e⟩ := exists_cutoff_eq (α := fun τ => Real.exp (τ / 2)) (by fun_prop) ((isOpen_clear k).mem_nhds (t n))
  have g : ContDiff ℝ ∞ fun τ => β τ * Real.exp (-(τ / 2)) := by fun_prop
  have h := two b.smooth k s u m
  obtain ⟨ρ, d, i⟩ := inner_of_up ((sheaf_continuous.iterate (D := D) c.toCovers 2).rad g) h
  refine ⟨_, ((smooth_of_up h).mul (c.rad ((smooth_deriv (smooth_deriv g)).sub (smooth_deriv g))).1).add (d.add d), _,
    inter_mem e.eventuallyEq_nhds ((isOpen_clear k).mem_nhds (t n)), ?_⟩
  let A (x) := β (level (π x)) * Real.exp (-(level (π x) / 2))
  let B (x) := χ (level (π x)) * U P φ (π x)
  filter_upwards [G.ae_mem, i, G.mul A B, G.congr (fun x => β (level (π x)) * U P φ (π x)) (A * B), G.Δ_affine B, d_comp_log G (fun _ => c.affine) g] with x v i r j z w l
  have near := (c.tendsto v).eventually l.1
  rw [(j (near.mono fun y e => by simp [A, B, e, Real.exp_neg, mul_assoc])).2, (r ((c.rad g).smooth x v) ((smooth_of_up h).2 x v)).2, i, w.2,
    z ((c.affineAt_U k (smooth_of_up m) s v l.2).congr (near.mono fun y e => by simp [B, e]))]
  simp only [B, eta]; ring

end Couples
end QuaternionForms.Position
