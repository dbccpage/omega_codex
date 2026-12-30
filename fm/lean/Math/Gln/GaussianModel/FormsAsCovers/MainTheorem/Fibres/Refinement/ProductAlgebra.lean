import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.SectionEmbedding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.EquationRelations

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Grand.Limit Finset Filter TensorProduct RamanujanBound FormsAsCovers.Tests.Filtration
open scoped Grand.GradedComplexes
open Series (single)

variable {P P' A A' : Type} [Divisors P] [Divisors P'] [Ring A] [Ring A'] {d d' : ℕ} {F : Tests.Filtration (convex P) d A} {F' : Tests.Filtration (convex P') d' A'}
  {H : (convex P).Convex}

theorem eq_of_of (zero : F.X = 0) {g : Deg H} {s t} (a : s ∈ F.sec g) (b : t ∈ F.sec g) (e : F.of g s = F.of g t) : s = t := by
  obtain ⟨_, -, k⟩ := exists_X (sub_mem a b) (add_eq_right.1 ((of_add (sub_mem a b) b).symm.trans (by rw [sub_add_cancel, e])))
  rwa [zero, zero_smul, sub_eq_zero] at k

private theorem nonneg {P : Type} {g : ℝ × ℝ} {u v z z' : P → ℝ} (pos : 0 ≤ g) (e : ((0 : ℕ) + 1 : ℝ) • u⁺ = z ∧ ((0 : ℕ) + 1 : ℝ) • v⁺ = z') : 0 ≤ plane z z' g := by
  simpa [← e.1, ← e.2] using add_nonneg (smul_nonneg pos.1 (posPart_nonneg u)) (smul_nonneg pos.2 (posPart_nonneg v))

private theorem convex_plane {g : ℝ × ℝ} {u v : units P} {z z' : P → ℝ} (pos : 0 ≤ g) (e : ((0 : ℕ) + 1 : ℝ) • u.1⁺ = z ∧ ((0 : ℕ) + 1 : ℝ) • v.1⁺ = z') :
    IsConvex (plane z z' g) := by
  simpa [← e.1, ← e.2] using IsConvex.plus (Divisors.smul_mem pos.1 (convex_pos u.2)) (Divisors.smul_mem pos.2 (convex_pos v.2))

theorem of_congr {g : Deg H} {s t r} (a : t ∈ F.sec g) (b : r ∈ F.sec g) (e : s = t + F.X • r) : F.of g s = F.of g t := by rw [e, of_add a (X_mem b), of_X b, add_zero]

theorem commute_mod {g D : Deg H} {s t r} (a : s ∈ F.sec g) (b : t ∈ F.sec D) (m : r ∈ F.sec (D + g)) (e : s * t - t * s = F.X • r) : Commute (F.of g s) (F.of D t) := by
  rw [commute_iff_eq, ← of_mul a b (add_comm ..), ← of_mul b a rfl]
  exact of_congr (g := D + g) (F.mul b a) m (add_eq_of_eq_sub' e.symm).symm

variable [Algebra ℚ A] [Algebra ℚ A']

theorem exists_product (h : IsWhole F) (h' : IsWhole F') (u : units P × units P) (v : units P' × units P') (H : (convex P).Convex)
    (exact : ∀ ⦃L x⦄, F.IsChart L x → ∀ Q, IsConvex Q → IsExact x fun n => F.sec (Q + n • L)) :
    ∃ X : Product F F', (∀ q : ℕ, X.u q = (q + 1 : ℝ)⁻¹ • u ∧ X.v q = (q + 1 : ℝ)⁻¹ • v) ∧ ∀ i, (F.axes H).x i = F.of ((convex P).polar H) (X.x H i) := by
  have key (L : P → ℝ) : ∃ x : Fin (d + 1) → Subring.center A, (L = H → ∀ i, (F.axes H).x i = F.of ((convex P).polar H) (x i)) ∧
      (IsConvex L → (∀ i, (x i).1 ∈ F.sec L) ∧ ∀ Q, IsConvex Q → IsExact x fun n => F.sec (Q + n • L)) := by
    obtain rfl | ne := eq_or_ne L H; swap
    · by_cases c : IsConvex L
      exacts [(exists_exact h.zero c).imp fun _ k => ⟨(ne · |>.elim), fun _ => k⟩, ⟨0, (ne · |>.elim), (c · |>.elim)⟩]
    obtain ⟨x, chart, m, e⟩ := (F.exists_params (g' := (convex P).polar H) H.2).choose_spec.2.1
    exact ⟨x, fun _ => e, fun _ => ⟨m, exact chart⟩⟩
  choose x e k using key
  exact ⟨⟨h, h', _, _, x, k _⟩, fun _ => ⟨rfl, rfl⟩, e _ rfl⟩

namespace Product
variable (X : Product F F') (Λ : Type) [AddCommGroup Λ]

variable (H) in
abbrev map : F.Map (X.all Λ) H H := ⟨.id _, (Pi.constRingHom ℕ _).comp (Series.const.comp Algebra.TensorProduct.includeLeftRingHom), left_mem 0⟩

variable {X Λ}

theorem commute_of {A : Type} [Ring A] {F : Tests.Filtration (convex P) d A} {x} (h : ∀ g : Deg H, ∀ s ∈ F.sec g, Commute x (F.of g s)) (y) : Commute x y := by
  induction y using DirectSum.Decomposition.inductionOn (F.deg H) with
  | zero => exact .zero_right _
  | add _ _ a b => exact a.add_right b
  | homogeneous y => obtain ⟨s, m, e⟩ := exists_of y.2; exact e ▸ h _ s m

theorem of_commute {A : Type} [Ring A] {F : Tests.Filtration (convex P) d A} {g g' : Deg H} {s t} (a : s ∈ F.sec g) (b : t ∈ F.sec g') (c : Commute s t) :
    Commute (F.of g s) (F.of g' t) := by rw [commute_iff_eq, ← of_mul a b rfl, ← of_mul b a (add_comm ..), c]

namespace Legs
variable {z z' : Deg H} {w w' : P' → ℝ} (h : X.Legs z z' w w')
include h

theorem square_mem (q ρ i k) : square (X.u q) ρ i k ∈ Deg H := by
  have unit (u : units P) : u.1 ∈ Deg H := ⟨0, by simpa using! Divisors.unit_mem u.2, by simpa using! Divisors.unit_mem (neg_mem u.2)⟩
  have abs {u : units P} {z : Deg H} (e : (q + 1 : ℝ) • u.1⁺ = z) : |u.1| ∈ Deg H := by
    have m := (Submodule.smul_mem_iff _ (by positivity)).1 (e ▸ z.2)
    convert sub_mem (add_mem m m) (unit u) using 1
    linear_combination (norm := module) -posPart_add_negPart u.1 - posPart_sub_negPart u.1
  exact add_mem (add_mem (nsmul_mem (add_mem (abs (h.left q).1) (abs (h.left q).2)) _) (zsmul_mem (unit _) _)) (zsmul_mem (unit _) _)

variable (Λ) [F.IsWhole]

abbrev alg (h : X.Legs z z' w w') : Over (F.deg H) where
  B' := (X.all Λ).Alg H
  deg := (X.all Λ).deg H
  hom := (X.map H Λ).alg
  mem := (X.map H Λ).alg_mem _ _
  central y := commute_of fun g t k => by
    obtain ⟨s, m, e⟩ := exists_of y.mem
    rw [← e, Map.alg_of _ m]
    obtain ⟨ρ, l⟩ := Eventually.exists k
    refine of_commute ((X.map H Λ).mem m) k (funext fun q => ?_)
    refine level_le (N := (AddMonoidHom.mulLeft (single 0 (s ⊗ₜ 1) : Terms A A' Λ)).eqLocus (.mulRight (single 0 (s ⊗ₜ 1)))) (fun k i a x b _ => ?_) (l q)
    let D : Deg H := g + ⟨_, h.square_mem q ρ (-i) (-k.1)⟩
    have : s * a = a * s := eq_of_of (g := y.g + D) X.whole.zero (F.mul m x) (sec_congr (F.mul x m) (add_comm ..))
      (by rw [of_mul (g' := D) m x rfl, of_mul (g := D) x m (add_comm ..), e, y.central])
    exact (Series.single_mul (k := 0)).trans (.trans (by simp [this]) (Series.single_mul (j := 0)).symm)

theorem exists_rich_nef_eq (e : ∀ i, (F.axes H).x i = F.of ((convex P).polar H) (X.x H i)) : ∃ A : Language.Rich ((h.alg Λ).axes (F.axes H)), A.nef = (F.cox H).nef := by
  have : (h.alg Λ).axes (F.axes H) = (X.all Λ).axes H := by
    obtain ⟨x, rfl, -, k⟩ := ((X.all Λ).exists_params (g' := (convex P).polar H) H.2).choose_spec.2.1
    unfold Over.axes Tests.Filtration.axes; congr 1
    exact funext fun i => (congrArg _ (e i)).trans ((Map.alg_of _ ((X.exact H.2).1 i)).trans (k i).symm)
  rw [this]; exact ⟨(X.all Λ).rich H, rfl⟩

theorem mem_deg {g s p} (pos : 0 ≤ g) (k : X.Spreads w g s p) : (fun q => Finer.right (p q)) ∈ (X.all Λ).sec ↑(plane z z' g) := h.mem_sec pos k

theorem scalar_mem (l : Λ) : (central (0, l) 1).1 ∈ (X.all Λ).sec (0 : Deg H) := left_mem l (F.one le_rfl)

def scalar : AddChar Λ (Axes.Form (h.alg Λ).deg) where
  toFun l := .of ((X.all Λ).cen (0 : Deg H) (central (0, l) 1)) (of_mem ..)
  map_zero_eq_one' := Grand.GradedComplexes.form_ext rfl ((congrArg ((X.all Λ).of (0 : Deg H)) (funext fun _ => Series.single_one)).trans of_one)
  map_add_eq_mul' a b := Grand.GradedComplexes.form_ext (add_zero _).symm <|
    .trans (congrArg ((X.all Λ).of (0 : Deg H)) (a₁ := (central (0, a + b) 1).1) (a₂ := (central (0, a) 1).1 * (central (0, b) 1).1) (funext fun _ => by simp))
      (of_mul (h.scalar_mem Λ a) (h.scalar_mem Λ b) (add_zero _))

set_option maxHeartbeats 1000000 in
theorem exists_acts : ∃ α : Acts F' w w' (h.alg Λ) (F.cox H) z z', ∀ ⦃g s p⦄, 0 ≤ g → X.Spreads w g s p →
    α.of g s = (X.all Λ).of (plane z z' g) fun q => Finer.right (p q) := by
  obtain ⟨f, mem, e⟩ : ∃ f : ℝ × ℝ → A' → (X.all Λ).Alg H, (∀ g s, f g s ∈ (X.all Λ).deg H (plane z z' g)) ∧ ∀ ⦃g s p⦄, 0 ≤ g → X.Spreads w g s p →
      f g s = (X.all Λ).of (plane z z' g) fun q => Finer.right (p q) :=
    ⟨fun g s => (X.all Λ).of (plane z z' g) fun q => Finer.right (Classical.epsilon (X.Spreads w g s) q), fun _ _ => of_mem ..,
      fun g s _ pos k => by
        obtain ⟨r, m, e⟩ := h.unique (Λ := Λ) pos (Classical.epsilon_spec ⟨_, k⟩) k
        exact of_congr (h.mem_deg Λ pos k) m e⟩
  refine ⟨⟨X.whole'.zero, fun pos => ⟨convex_plane pos (h.right 0),
    nonneg pos (h.right 0)⟩, f, mem, fun pos a b => ?_, fun p q a b => ?_, fun {g} pos => ?_, fun pos a x => ?_, fun {g _} pos a c => commute_of fun D y m => ?_⟩, e⟩
  · obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (h.exists_spreads pos a) (h.exists_spreads pos b)
    rw [e pos a, e pos b, e pos (a.add b), ← of_add (h.mem_deg Λ pos a) (h.mem_deg Λ pos b)]
    exact congrArg _ (funext fun _ => map_add ..)
  · obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (h.exists_spreads p a) (h.exists_spreads q b)
    rw [e p a, e q b, e (add_nonneg p q) (a.mul b), ← of_mul (h.mem_deg Λ p a) (h.mem_deg Λ q b) (map_add (plane z z') ..).symm]
    exact congrArg _ (funext fun _ => map_mul ..)
  · have p : 0 ≤ (F.cox H).ord (plane z z' g) := nonneg pos (h.left 0)
    exact (e pos (h.spreads_one pos)).trans (((ite_eq_left p).trans (Map.alg_of _ (F.one p))).trans (congrArg _ 
      ((X.map H Λ).ring.map_one.trans (funext fun _ => (RingHom.map_one _).symm)))).symm
  · obtain ⟨_, a⟩ := h.exists_spreads pos a
    induction x using DirectSum.Decomposition.inductionOn (F.deg H) with
    | zero => rw [RingHom.map_zero]; exact .zero_right _
    | add _ _ a b => rw [RingHom.map_add]; exact a.add_right b
    | homogeneous y =>
      obtain ⟨s, m, k⟩ := exists_of y.2
      rw [← k, e pos a, Map.alg_of _ m]
      exact of_commute (h.mem_deg Λ pos a) ((X.map H Λ).mem m) (funext fun _ => commute_right ..)
  · obtain ⟨p, a⟩ := h.exists_spreads pos a
    obtain ⟨r, k, eq⟩ := h.commute pos a c m
    exact e pos a ▸ commute_mod (h.mem_deg Λ pos a) m k eq

end Legs
end Product
end FormsAsCovers.Summit.Fibres.Finer
