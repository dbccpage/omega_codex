import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.SecondMoment
import Gln.GaussianModel.AllRanks.CuspForms.InvariantMeasure

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space NumberField Fibres Filter Topology
open FormsAsCovers.Near.Copy (whole)
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors units IsConvex)
open FormsAsCovers.Graph (Pair IsGauss IsFinite)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open GaussianFoundations.Ideles (Place)
open RamanujanBound.Change (detPos)

variable {P Q : Type} [Divisors P] [Divisors Q] {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [IsGauss (Fld n)] {pr : P → Pair n}
  {bad : Finset (Place (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ψ ρ : ℝ → ℝ} {η L : ℝ} {V W υ υ' : P → ℝ}

set_option linter.unusedSectionVars false

structure IsBandOffFiniteFibres (pr : P → Pair n) (V W : P → ℝ) : Prop extends IsInner pr V W where
  concave : IsConvex (-W)
  large (𝔭 : Place (Fld n)) : ∃ c ≥ 0, ∀ p, 0 < special pr 𝔭 p → V p ≤ W p + c * leg pr 𝔭 p

theorem IsStrip.exists_trunk (h : IsStrip pr bad ψ 0 V) (fam : IsFamily pr) (bell : IsBell η ψ) : ∃ u ∈ units P, IsBandOffFiniteFibres pr V (V ⊓ u) :=
  have ⟨u, m, c, i, l⟩ := h.exists_inner fam bell; ⟨u, m, i, c, fun _ => ⟨0, le_rfl, fun p q => by simpa using l p (finite_of_special q)⟩⟩

theorem IsBandOffFiniteFibres.sub (h : IsBandOffFiniteFibres pr V W) (fam : IsFamily pr) (s : Finset (Place (Fld n))) {c : ℝ} (hc : 0 ≤ c) : IsBandOffFiniteFibres pr V (W - c • ∑ 𝔭 ∈ s, leg pr 𝔭) := by
  have convex : c • ∑ 𝔭 ∈ s, leg pr 𝔭 ∈ (whole P).Convex := (whole P).Convex.smul_mem hc (sum_mem fun 𝔭 _ => (Volume.isLeg fam 𝔭).convex)
  refine ⟨h.mono (sub_mem h.div (Space.mem_div convex)) (le_sup_of_le_left (sub_le_self _ (smul_nonneg hc (Finset.sum_nonneg fun _ _ => leg_nonneg)))),
    by rw [neg_sub', sub_neg_eq_add]; exact Divisors.add_mem h.concave convex, fun 𝔭 => ?_⟩
  obtain ⟨k, hk, le⟩ := h.large 𝔭
  refine ⟨k + c, by positivity, fun p q => ?_⟩
  classical
  have := (Finset.sum_le_sum_of_subset_of_nonneg (f := (leg pr · p)) (s.subset_insert 𝔭) fun _ _ _ => leg_nonneg p).trans_eq (sum_legs_eq (by simp) (lt_min_iff.1 q).1)
  rw [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; nlinarith [le p q]

theorem IsBandOffFiniteFibres.pull {σ : Q → P} (h : IsBandOffFiniteFibres pr V W) (k : Exact.Pulls σ) : IsBandOffFiniteFibres (pr <| σ ·) (V ∘ σ) (W ∘ σ) :=
  ⟨h.1.pull k, k h.concave, fun 𝔭 => (h.large 𝔭).imp fun _ => .imp_right fun l q => l (σ q)⟩

theorem IsBandOffFiniteFibres.isCore (h : IsBandOffFiniteFibres pr V W) (x : υ ∈ units P) (y : υ' ∈ units P) : IsCore pr V ((W - υ ⊔ 0 - υ' ⊔ 0) ⊔ 0) υ υ' := by
  have eq p : ((W - υ ⊔ 0 - υ' ⊔ 0) ⊔ 0) p = max (W p - max (υ p) 0 - max (υ' p) 0) 0 := rfl
  refine ⟨h.mono (by have := h.div; have := Space.mem_div (unit_convex x); have := Space.mem_div (unit_convex y); divisor)
    (sup_le_sup_right ((sub_le_self _ le_sup_right).trans (sub_le_self _ le_sup_right)) 0), ⟨x, y⟩, le_sup_right, fun {p} q => ?_,
    fun 𝔭 => (h.large 𝔭).imp fun c => .imp_right fun l p q => ?_⟩
  · have := @h.le p; rw [eq] at q; clear * - this q; grind
  · rw [eq]; change _ ≤ max (υ p) 0 + max (υ' p) 0 + _; linarith [l p q, le_max_left (W p - max (υ p) 0 - max (υ' p) 0) 0]

theorem AreClasses.pull {ζ} {σ : Q → P} (h : AreClasses N φ pr ρ L V ζ) (k : Exact.Pulls σ) (fam : IsFamily (pr <| σ ·)) :
    AreClasses N φ (pr <| σ ·) ρ L (V ∘ σ) fun a => (ζ a).pull σ := fun a m => (h a m).pull k ⟨fam.chains.2, fam.chains.3⟩

theorem band_eq_of_det_eq {k ε o V} {A : Exact.TubeFamily N (Exact.moved k pr) ε} (h : A.IsBand o ψ V) {p q} (e : (pr p).det = (pr q).det) (σ) :
    V (Exact.place k σ p) = V (Exact.place k σ q) := mul_left_cancel₀ two_ne_zero (h.strict.base (a := Exact.place k σ p) (b := Exact.place k σ q) (congrArg (look · _) e))

theorem le_wide {k ε o V} {A : Exact.TubeFamily N (Exact.moved k pr) ε} (h : A.IsBand o ψ V) (σ) : V ∘ Exact.place k σ ≤ A.W ∘ Exact.place k σ ⊔ 0 := fun p => by
  have : 2 * V (Exact.place k σ p) ≤ _ := h.le (Exact.place k σ p)
  change V _ ≤ max (A.W _) 0
  clear * - this; grind

theorem eventually_near {k} (fam : IsFamily pr) (rank : 2 ≤ frank n) (all : IsFamily (Exact.moved k pr)) : ∀ᶠ ε in 𝓝[>] 0,
    ∀ {A : Exact.TubeFamily N (Exact.moved k pr) ε} {J : Type} {V F o κ} (X : Exact.Suite (J := J) A V F o κ) {a : ℂ → J} {ψ ρ : ℝ → ℝ}, A.IsBand o ψ V →
      (∀ z ∈ ({1, .I} : Finset ℂ), F (a z) = weight N (z • φ) (ρ ·)) → AreClasses N φ pr ρ 0 (V ∘ Exact.place k 0) fun z => (X.ζ (a z)).pull (Exact.place k 0) := by
  refine (eventually_extends N all rank).mono fun ε h A _ V F o κ X a ψ ρ band eq z m => extends_mono ?_ (le_wide band 0)
  have e : (fun p => Exact.moved k pr (Exact.place k 0 p)) = pr := funext fun _ => Exact.scale_zero
  have := (h (X.splits (a z)) (X.valid _) (X.finite _)).pull (Exact.pulls_place (P := P) (k := k) 0) ⟨(e.symm ▸ fam).chains.2, (e.symm ▸ fam).chains.3⟩
  rwa [weightOf_far, neg_zero, show farCutoff n z ρ 0 = (z * ρ ·) from funext (by simp [farCutoff]), ← weight_turn, ← eq z m, ← congrArg (Extends (N := N)) e]

variable {S : Finset (Place (Fld n))} {α : Place (Fld n) → Fin (frank n) → ℂ} (form : Grand.Cusp.IsForm S α φ)
include form

theorem exists_central {g} (ne : φ g ≠ 0) : ∃ x, φ x ≠ 0 ∧ detPos x = 0 := by
  obtain ⟨⟨ω, central⟩, s, e⟩ := And.intro (Grand.Cusp.exists_character S α) (Grand.Cusp.exists_scale (n := frank n) (E := Fld n) (-detPos g))
  refine ⟨_, ?_, (e g).trans (add_neg_cancel _)⟩
  rw [← (Grand.Cusp.commute_scale s g).eq, Grand.Cusp.scale, central φ form]
  exact mul_ne_zero (Circle.coe_ne_zero _) ne

theorem eventually_far {k} (fam : IsFamily pr) (rank : 2 ≤ frank n) (all : IsFamily (Exact.moved k pr)) (tame : IsTame N φ) :
    ∃ c c' : ℝ → ℂ, (∀ s, ‖c s‖ = Real.exp ((frank n - 1) / 2 * -s) ∧ ‖c' s‖ = ‖c s‖) ∧ ∀ᶠ ε in 𝓝[>] 0,
      ∀ {A : Exact.TubeFamily N (Exact.moved k pr) ε} {J : Type} {V F o κ} (X : Exact.Suite (J := J) A V F o κ) {a b} {ψ ρ : ℝ → ℝ}, A.IsBand o ψ V →
        F a = weight N φ (ρ ·) → F b = weight N (Complex.I • φ) (ρ ·) → ∀ s, letI ζ a := (X.ζ a).pull (Exact.place k (-s))
          AreClasses N φ pr ρ s (V ∘ Exact.place k (-s)) fun z => if z = 1 then (c s).re • ζ a + (c s).im • ζ b else (c' s).re • ζ b + (c' s).im • (-1 : ℝ) • ζ a := by
  choose c norm phase using exists_phase form tame
  choose c' norm' phase' using exists_phase (φ := Complex.I • φ) (form.const_mul .I) (tame_smul tame _)
  refine ⟨c, c', fun s => ⟨norm s, (norm' s).trans (norm s).symm⟩,
    (eventually_extends N all rank).mono fun ε h A _ V F o κ X a b ψ ρ band x y s z m => extends_mono ?_ (le_wide band _)⟩
  have one a := (h (X.splits a) (X.valid a) (X.finite a)).pull (Exact.pulls_place (P := P) (k := k) (-s)) (isUnits_look ⟨fam.chains.2, fam.chains.3⟩ (Exact.scalar n (-s)))
  dsimp only
  split_ifs with e
  · rw [e, one_smul]; exact phase s (x ▸ one a) (y ▸ one b)
  obtain rfl : z = .I := by simpa [e] using m
  have : (-1 : ℝ) • F a = weight N (Complex.I • Complex.I • φ) (ρ ·) := by rw [x, smul_smul, weight_turn]; ext; simp [weight]
  exact phase' s (y ▸ one b) (this ▸ (one a).smul (-1))

end FormsAsCovers.Summit.Near
