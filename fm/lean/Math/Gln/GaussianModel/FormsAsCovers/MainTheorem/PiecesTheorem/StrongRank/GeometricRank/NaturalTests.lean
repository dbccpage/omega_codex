import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.TestNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.RoundScale
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.CuttingAndGluing

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Transport RamanujanBound Robustness.Ranks
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Products.Rough (shift)
open Robustness.Link (Proper)
open Generic (IsNatural)

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] [NeZero d₀] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {Y : X.Over} {H : (convex P).Convex}
  {H₀ : (convex P₀).Convex} {t s : Test H} {h : Deg H}

theorem exists_size_le (am : IsAmple (Y.all.rich H) h) (p g : Deg H) : ∃ C > 0, ∀ {R : Type} [Ring R] [BigLength R] (E : (Y.all.axes H).Mod R),
    size p E ≤ C * size h E ∧ size h ((tw _ R g).obj E) ≤ C * size h E :=
  ((am.eventually p).and (am.eventually g)).exists.elim fun K dom => ⟨_, cost_twist_constant_pos d K, fun E => ⟨Transport.size_le am.nef dom.1 E, size_tw am.nef dom.2 E⟩⟩

theorem natural_twist {κ : Kind (Y.all.deg H)} {t} (k : IsNatural (Y.all.rich H) κ h t) (am : IsAmple (Y.all.rich H) h) {Z} (sub : κ.kill ⊆ Z) (g) :
    IsNatural (Y.all.rich H) { κ with kill := Z } h fun _ _ _ _ E => t ((tw _ _ g).obj E) := by
  obtain ⟨⟨s, piece, sum⟩, C, C0, le⟩ := And.intro k (exists_size_le am h g)
  have has {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} (k : Kind.Has { κ with kill := Z } h E) :=
    has_twist (κ := κ) am ⟨k.thick, fun y m => k.kill y (sub m), k.unit⟩ g
  refine ⟨fun l _ _ _ _ E => s l ((tw _ _ g).obj E), fun l => ⟨fun R _ _ _ _ _ _ e x y z => (piece l).add R (e.map (tw _ R g)) (has x) (has y) (has z), ?_⟩, fun ε pos =>
    (sum _ (div_pos pos C0)).imp fun n k R _ _ _ E x => (k (has x)).trans (by grw [(le E).2, ← mul_assoc, div_mul_cancel₀ _ C0.ne'])⟩
  refine (piece l).chain.imp fun z => .imp (sub ·) fun chain δ pos dom => ?_
  obtain ⟨k, y, e, a, b, dvd, deg⟩ := chain δ pos dom
  refine ⟨k, y, e, a, b, dvd, fun i => (deg i).elim fun f eq => ⟨f.equivMapDomain (.addRight g), fun R _ _ _ E x kill => (eq (has x) (Tests.Mods.kills_twist_obj.2 kill)).trans ?_⟩⟩
  rw [Finsupp.sum_equivMapDomain, chi_tw]; rfl

variable (H) in
def finites : Submodule ℝ (Test H) := .span ℝ (.range (.proj ·))

theorem derive_mem (n ξ) : .proj 0 ∘ₗ Fibres.derive H n ξ ∈ finites H := by
  rw [Fibres.derive, AlgHom.comp_apply]
  generalize MvPolynomial.aeval (R := ℝ) (S₁ := AddMonoidAlgebra ℝ (Deg H)) _ ξ = x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => rw [map_add, LinearMap.comp_add]; exact add_mem a b
  | single g c => rw [translate_single, LinearMap.comp_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0 + g, rfl⟩)

theorem abs_limit_sub_le {u : ℕ → ℝ} {x ε : ℝ} (k : ∀ᶠ j in atTop, |u j - x| ≤ ε) : |Fibres.exists_linearLimit.choose u - x| ≤ ε := by
  have := Layers.abs_limit_le (u := u - fun _ => x) k
  rwa [LinearMap.map_sub, Fibres.exists_linearLimit.choose_spec (tendsto_const_nhds (x := x))] at this

variable (X) in
def IsNearly (t : Test H) : Prop := ∀ ε > 0, ∃ f ∈ finites H, ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (X.self.all.axes H).Mod R⦄,
  Robustness.ExactTestTheory.Belongs ∅ E → |(t - f) E.obj.chi| ≤ ε * size ((convex P).polar H) E

namespace IsNearly

omit [NeZero d] in
theorem comb (a : IsNearly X t) (b : IsNearly X s) (x y : ℝ) : IsNearly X (x • t + y • s) := fun ε pos => by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (|x| + |y|)
  obtain ⟨⟨f, m, a⟩, g, n, b⟩ := And.intro (a δ δ0) (b δ δ0)
  refine ⟨x • f + y • g, add_mem (Submodule.smul_mem _ _ m) (Submodule.smul_mem _ _ n), fun R _ _ _ E has => ?_⟩
  have := size_nonneg ((convex P).polar H) E
  grw [show (x • t + y • s - (x • f + y • g)) E.obj.chi = x * (t - f) E.obj.chi + y * (s - g) E.obj.chi by simp; ring, abs_add_le, abs_mul, abs_mul, ← small.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left (a has) (abs_nonneg x)) (mul_le_mul_of_nonneg_left (b has) (abs_nonneg y))).trans_eq (by ring)

omit [NeZero d] in
theorem smul (a : IsNearly X t) (x : ℝ) : IsNearly X (x • t) := by simpa using a.comb a x 0

theorem push {t₀ : Test H₀} (k : IsNearly X₀ t₀) {ρ} (f : X₀.Hom X (· ∘ ρ)) (dom : H₀.1 ∘ ρ ∈ Deg H)
    (same : ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (E : (X.self.all.axes H).Mod R), t₀ (E.obj.chi ∘ f.isPull.deg dom) = t E.obj.chi) : IsNearly X t := fun ε pos => by
  obtain ⟨C, C0, le⟩ := exists_size_le (Y := X.self) .polar (f.isPull.deg dom ((convex P₀).polar H₀)) 0
  have := cost_twist_constant_pos d d₀
  obtain ⟨u, m, k⟩ := k (ε / ((d₀ + 1) * cost d d₀ * C)) (by positivity)
  refine ⟨u ∘ₗ .funLeft ℝ ℝ (f.isPull.deg dom), Submodule.span_le (p := (finites H).comap (LinearMap.lcomp ℝ ℝ _)).2
    (Set.range_subset_iff.2 fun a => Submodule.subset_span ⟨f.isPull.deg dom a, rfl⟩) m, fun R _ _ _ E has => ?_⟩
  replace k := k (belongs_complex (Proper.ground f X.self) dom has fun _ => False.elim)
  rw [funext (Proper.eulerChar_directImage _ dom E)] at k
  refine le_of_eq_of_le (congrArg (|· - _|) (same E).symm) (k.trans ?_)
  grw [(Proper.ground f X.self).size_directImage_le (h := (convex P₀).polar H₀) dom E H₀.2]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le E).1 (by positivity)) (by positivity)).trans_eq (by field_simp; rfl)

theorem twisted (k : IsNearly X t) (n) {ξ : Tests.Poly P} (vars : ∀ u ∈ ξ.vars, u ∈ Deg H) (g) : IsNearly X (twisted n ξ g t) := fun ε pos => by
  obtain ⟨K, dom⟩ := ((IsAmple.polar (A := X.self.all.rich H)).eventually g).exists
  obtain ⟨⟨J, -, C, C0, le⟩, w, eq⟩ := And.intro (exists_twisted X n vars K) (exists_shifts n vars)
  have := cost_twist_constant_pos d J
  obtain ⟨f, m, k⟩ := k (ε / (C * cost d J)) (by positivity)
  refine ⟨Strong.twisted n ξ g f, Submodule.span_le (p := (finites H).comap (LinearMap.lcomp ℝ ℝ _)).2 (Set.range_subset_iff.2 fun a => ?_) m, fun R _ _ _ E has =>
    (le stretches_self (t := t - f) (a := ε / (C * cost d J) * (cost d J * size ((convex P).polar H) E)) (IsConvex.zero.congr fun _ => (sub_self _).symm) dom fun x small => ?_).trans_eq (by field_simp)⟩
  · refine Set.mem_of_eq_of_mem (s := (finites H : Set (Test H))) (LinearMap.ext fun F => ?_)
      (Submodule.sum_smul_mem _ (t := w.support) w fun x _ => Submodule.subset_span ⟨a + x + g, rfl⟩)
    have same := eq (s := 1) .id fun _ => (one_smul ..).symm
    rw [show (fun u : P → ℝ => (1 : ℝ) • u) = id from funext (one_smul ℝ), MvPolynomial.rename_id_apply] at same
    simp [same, shift]
  grw [← chi_tw, k (has_twist .polar has x)]; gcongr; exact size_tw H.2 small E

theorem isNatural (k : IsNearly X t) {𝒵 𝒱} (some : Set.Nonempty 𝒵) (am : IsAmple (X.self.all.rich H) h) :
    IsNatural (X.self.all.rich H) ⟨injective X.self H, 𝒵, 𝒱⟩ h fun _ _ _ _ E => t E.obj.chi := by
  obtain ⟨C, C0, le⟩ := exists_size_le am ((convex P).polar H) 0
  choose f mem near using fun n : ℕ => k (1 / (n + 1)) (by positivity)
  obtain ⟨u, zero, next, mem⟩ : ∃ u : ℕ → Test H, u 0 = 0 ∧ (∀ n, u (n + 1) = f n) ∧ ∀ n, u n ∈ finites H := ⟨(·.casesOn 0 f), rfl, fun _ => rfl, (·.casesOn (zero_mem _) mem)⟩
  refine ⟨fun l _ _ _ _ E => (u (l + 1) - u l) E.obj.chi, fun l => ⟨fun R _ _ _ _ _ _ e _ _ _ => Far.Scales.test_ext _ e,
    some.imp fun z m => ⟨m, fun δ pos dom => ⟨1, fun _ => z, (· • z.g), fun i => by simp [add_smul], fun i l => ?_, by simp, fun _ => ?_⟩⟩⟩, fun ε pos => ?_⟩
  · interval_cases i
    exacts [by simpa using Dom.zero ((X.self.all.rich H).nef.smul_mem (by positivity : 0 ≤ 2 * δ) am.nef), by simpa using dom.of_le am.nef (show δ ≤ 2 * δ by linarith)]
  · exact (Finsupp.mem_span_range_iff_exists_finsupp.1 (sub_mem (mem (l + 1)) (mem l))).imp fun c e R _ _ _ E _ _ => by simp [← e, Finsupp.sum]
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (div_pos pos C0)
  refine ⟨n + 1, fun R _ _ _ E has => ?_⟩
  have := size_nonneg h E
  rw [← LinearMap.sum_apply, Finset.sum_range_sub, zero, sub_zero, next]
  exact (near n ⟨thick_any am has.thick _, Set.forall_mem_image.2 fun _ => False.elim, fun _ => False.elim⟩).trans (by grw [(le E).1, small.le, ← mul_assoc, div_mul_cancel₀ _ C0.ne'])

end IsNearly

end FormsAsCovers.Summit.Prime.Strong
