import Gln.GaussianModel.RankTwo.Points.Defs

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField

def blocksAt (c c' : Leg) (δ r : ℝ) (j k : ℕ) : Multiset Member := .replicate j (skew δ r * .ofLegs c c') + .replicate k ((skew δ r).mirror * .ofLegs c c')

theorem blocksAt_eq (c c' δ r j k) : blocksAt c c' δ r j k = (blocks δ r j k).map (· * .ofLegs c c') := by simp [blocksAt, blocks]

@[simp] theorem Legs.ofLegs_one_one : Member.ofLegs 1 1 = 1 := by ext : 1 <;> simp [funext_iff]

theorem Legs.ofLegs_mul (a b c d) : Member.ofLegs a b * .ofLegs c d = .ofLegs (a * c) (b * d) := by ext : 1 <;> simp [funext_iff]

@[simp] theorem blocksAt_one : blocksAt 1 1 = blocks := by ext : 4; simp [blocksAt, blocks]

theorem eventually_blocksAt {p : ℝ → ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, p δ r) {c c' : ℝ} (a : 0 < c) (b : 0 < c') :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, p (c * δ) (c / c' * r) :=
  eventually_nhdsGT_zero_mul_left a (h.mono fun _ => (tendsto_id.const_mul_atTop (div_pos a b)).eventually)

theorem scale_skew_mul {δ r : ℝ} (d : 0 < δ) (p : 0 < r) (c c' : Leg) : (skew δ r * .ofLegs c c').scale = (skew (c * δ) (c / c' * r)).scale := by
  refine funext (Fin.forall_fin_two.2 ?_)
  simp (disch := positivity) only [Member.mul_scale, Member.of_zero, Member.of_one, Member.ofLegs_zero, Member.ofLegs_one]
  have := c.pos; have := c'.pos
  constructor <;> field_simp

theorem scale_mirror_mul {δ r : ℝ} (d : 0 < δ) (p : 0 < r) (c c' : Leg) :
    ((skew δ r).mirror * .ofLegs c c').scale = (skew (c' * δ) (c' / c * r)).mirror.scale := funext fun i => by
  rw [← Member.mirror_ofLegs c' c, ← map_mul, Member.mirror_apply_scale, scale_skew_mul d p, Member.mirror_apply_scale]

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K}

def Sample.Poised (Q : Sample S f) (w : Weight Q.P) : Prop := ∀ (c c' : Leg)
  (R : ℝ) ⦃ε : ℝ⦄, 0 < ε → ∃ η > 0, ∀ σ > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∃ n : ℕ, n * δ ≤ ε ∧
    ∀ O κ, S.Completes (skew δ r * .ofLegs c c') ((skew δ r).mirror * .ofLegs c c') σ η O κ →
      ∃ M, Q.IsLattice w (sysOver S f (O * S.prod (blocksAt c c' δ r n n))) M ∧ ∀ j k : ℕ, j * δ ≤ R → k * δ ≤ R →
        let X := (M * Q.plain (blocksAt c c' δ r j k)).map red
        X.deficit w (κ * (j * (c * δ)) * (k * (c' * δ))) ≤ ε * κ * w X.rank

theorem Sample.Poised.balanced {Q : Sample S f} {w : Weight Q.P} (h : Q.Poised w) : Q.Balanced w := by
  simpa only [blocksAt_one, Legs.ofLegs_one_one, mul_one, Leg.coe_one, one_mul, Balanced] using h 1 1

end RankTwoForms.Points
