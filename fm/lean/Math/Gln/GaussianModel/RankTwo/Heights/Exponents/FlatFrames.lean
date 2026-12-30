import Gln.GaussianModel.RankTwo.Heights.Exponents.LatticePowers
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.Heights.Frames.Degrees
import Gln.GaussianModel.RankTwo.Heights.Frames.PolynomialRates

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Filter Topology Points Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {X Y : Sys (Fun E)} {H H' b b' c c' r z z' δ μ ζ ζ' : ℝ}

variable (𝓛)

def Balanced (c ζ μ : ℝ) (X : Sys (Fun E)) : Prop := 𝓛.Likely ζ fun u => ∃ Y, 𝓛.Reduces u X Y ∧ Y.BalancedAt 𝓛.Q.w c ζ μ

structure Flat (c ζ μ : ℝ) (X : Sys (Fun E)) : Prop where
  balanced : Balanced 𝓛 c ζ μ X
  upper : X.hull (surface S j).const (4 * μ) ≤ (1 + ζ) * μ

structure Small (z : ℝ) (X : Sys (Fun E)) : Prop where
  size (i) : 𝓛.HasSize i z X
  degrees : Degrees S j (fun _ => z) X

def Shape (r δ b H z : ℝ) (X : Sys (Fun E)) : Prop :=
  ∃ (n : ℕ) (Z O : _), n * δ ≤ b ∧ Scalar 𝓛 H Z ∧ Small 𝓛 z O ∧ X = prod S j (blocks δ r n n) * Z * O

variable {𝓛}

namespace Balanced

theorem mono (h : Balanced 𝓛 c ζ μ X) (l : c ≤ c') (k : ζ ≤ ζ') (p : 0 < c := by positivity) (m : 0 ≤ μ := by positivity) : Balanced 𝓛 c' ζ' μ X :=
  (h.of_le k).mono fun _ ⟨Y, y, b⟩ => ⟨Y, y, b.mono l k⟩

protected theorem mul (h : Balanced 𝓛 c ζ μ X) (o : Y.Over (surface S j).const (surface S j).field) (p : 0 < c := by positivity)
    (m : 0 ≤ μ := by positivity) : Balanced 𝓛 c ζ μ (X * Y) :=
  Legs.Likely.mono h fun u ⟨_, x, b⟩ => (𝓛.exists_reduces u o).elim fun _ y => ⟨_, x.mul y, y.isLattice.balancedAt b⟩

protected theorem hullAt {σ : NeutralLattice 𝓛} (h : Balanced 𝓛 c ζ μ σ.sys) (p : 0 < c := by positivity) (m : 0 ≤ μ := by positivity) :
    𝓛.Likely ζ fun u => (1 - ζ) * (μ * σ.rank) ≤ 𝓛.Q.w.hullAt c μ (lat (𝓛.emb u σ.N)) (σ.B u) := Legs.Likely.mono h fun u ⟨_, x, b⟩ => by
  obtain ⟨B, v, rfl⟩ := Huge.reduces_iff.1 x
  have := (σ.values u).hasLim
  simpa [Weight.Balanced, Weight.share, σ.rank_eq] using Samp.balancedAt_samp_iff_balanced.1
    (Samp.Close.balancedAt ⟨_, B, σ.B u, v.hasLim, this, rfl, rfl, by simp [mean_dist v (σ.values u)]⟩ b)

theorem full (h : Balanced 𝓛 c ζ μ X) (r : 0 < X.rank) (p : 0 < c) (m : 0 < μ) (l : ζ < 1) : (1 - ζ) * μ ≤ X.hull (surface S j).const μ := by
  obtain ⟨u, -, Y, y, b⟩ := h.exists l
  have := b.trans ((Y.hullAt_le_hull _ c μ).trans (y.isLattice.hull_le Huge.w_mem r))
  rw [y.isLattice.mean_rank Huge.w_mem, ← mul_assoc] at this
  exact le_of_mul_le_mul_right this r

end Balanced

theorem Small.mono (h : Small 𝓛 z X) (l : z ≤ z') : Small 𝓛 z' X := ⟨fun i => (h.1 i).mono l, h.2.mono fun _ => l⟩

theorem Small.mul (h : Small 𝓛 z X) (k : Small 𝓛 z' Y) : Small 𝓛 (z + z') (X * Y) := ⟨fun i => (h.1 i).mul (k.1 i), h.2.mul k.2⟩

theorem Scalar.degrees_mul {a} (h : Scalar 𝓛 H X) (k : Degrees S j a Y) : Degrees S j a (Y * X) := by simpa using k.mul h.1.degrees

theorem prod_blocks_add (n m : ℕ) : prod S j (blocks δ r (n + m) (n + m)) = prod S j (blocks δ r n n) * prod S j (blocks δ r m m) := by
  simp only [blocks, prod_add, prod_replicate, pow_add]; ac_rfl

theorem Scalar.shape (h : Scalar 𝓛 H X) : Shape 𝓛 r δ 0 H 0 X := ⟨0, X, 1, by simp, h, ⟨fun _ => .one, .one⟩, by simp [blocks]⟩

namespace Shape
variable (h : Shape 𝓛 r δ b H z X)
include h

theorem mono (l : b ≤ b') (k : H ≤ H') (m : z ≤ z') : Shape 𝓛 r δ b' H' z' X :=
  let ⟨n, Z, O, a, s, o, e⟩ := h; ⟨n, Z, O, a.trans l, s.mono k, o.mono m, e⟩

protected theorem mul (k : Shape 𝓛 r δ b' H' z' Y) : Shape 𝓛 r δ (b + b') (H + H') (z + z') (X * Y) := by
  obtain ⟨n, Z, O, a, s, o, rfl⟩ := h; obtain ⟨n', Z', O', a', s', o', rfl⟩ := k
  exact ⟨n + n', _, _, by push_cast; linarith, s.mul s', o.mul o', by rw [prod_blocks_add]; ac_rfl⟩

theorem scalar (k : Scalar 𝓛 H' Y) : Shape 𝓛 r δ b (H + H') z (X * Y) := by simpa using h.mul k.shape

omit h in
protected theorem prod {α : Type*} {X : α → Sys (Fun E)} (h : ∀ a, Shape 𝓛 r δ b H z (X a)) (s : Finset α) :
    Shape 𝓛 r δ (s.card * b) (s.card * H) (s.card * z) (∏ a ∈ s, X a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using Scalar.one.shape
  | cons a s _ ih => simpa only [Finset.card_cons, Finset.prod_cons, Nat.cast_succ, add_one_mul, mul_comm (X a)] using ih.mul (h a)

protected theorem pow (n : ℕ) : Shape 𝓛 r δ (n * b) (n * H) (n * z) (X ^ n) := by simpa using Shape.prod (fun _ => h) (.range n)

end Shape

variable (𝓛) in
theorem exists_size : ∃ C ≥ 1, ∀ ⦃r δ b H z X⦄, Shape 𝓛 r δ b H z X → 1 ≤ r → 0 < δ → ∀ i, 𝓛.HasSize i (C * (b * (1 + log r)) + H + z) X := by
  obtain ⟨C, one, h⟩ := 𝓛.exists_hasSize_prod {1}
  refine ⟨2 * C, by linarith, ?_⟩
  rintro r δ b H z _ ⟨n, Z, O, a, s, o, rfl⟩ l d i
  have := log_nonneg l
  refine (((h i _ (by simpa using (plain_blocks d l n n).main)).mono ?_).mul (s.2 i)).mul (o.1 i)
  grw [Multiset.sum_le_card_nsmul _ (δ * (1 + log r)) (Multiset.forall_mem_map_iff.2 fun m k => ?_), ← a]
  · simp [blocks]; linarith
  rw [Member.sizeIn, skew_blocks d l m k]; gcongr
  have : 0 < δ / r := by positivity
  simp only [blocks, Multiset.mem_add, Multiset.mem_replicate] at k
  obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := k <;> fin_cases i <;> simp [d, this, div_le_self d.le l]

theorem exists_flat (F : 𝓛.HasFrames) (B : 𝓛.HasBases) : Moderate fun θ ξ => ∀ r, 1 ≤ ξ * r → ∀ H > (0 : ℝ), ∀ z > 0, ∃ l : Filter (Sys (Fun E) × ℝ), l.NeBot ∧
    (∀ᶠ p in l, 0 < p.2 ∧ Small 𝓛 z p.1) ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (n : ℕ) D (c ζ : ℝ), n * δ ∈ Icc (H / 4) H → Degrees S j (fun _ => ζ * H / 999) D →
      θ * H ≤ c → ζ ∈ Icc θ 1 → ∀ᶠ p in l, Flat 𝓛 c ζ ((n * δ) ^ 2 * p.2) (p.1 * (prod S j (blocks δ r n n) * D)) := by
  refine F.blocks.step 999 1 fun θ η ξ _ _ e _ η_le x _ h r big H pos z₀ _ => ?_
  rw [pow_one] at η_le
  have one : 1 ≤ r := by nlinarith
  obtain ⟨z, h, z0, hz⟩ := ((h H pos r ((inv_le_iff_one_le_mul₀' x).2 big)).and (Ioc_mem_nhdsGT (show 0 < min z₀ (min η (η * H)) by positivity))).exists
  simp only [le_min_iff] at hz
  obtain ⟨y, y0, ne⟩ := B z z0 z z0
  have late (t) := (eventually_isUpperBaseAt t).filter_mono (𝓛.sizeFilter_le_bases (y := y) (z := z))
  refine ⟨_, ne, ((late ∅).and (𝓛.eventually_hasSize)).mono fun p ⟨a, b⟩ => ⟨a.pos, .mono ⟨b, a.degrees⟩ hz.1⟩, ?_⟩
  filter_upwards [h y y0, eventually_mem_nhdsWithin] with δ h (d : 0 < δ) n D c ζ ⟨lo, hi⟩ deg depth ⟨_, _⟩
  have plain : Degrees S j (fun _ => n * δ + η * H) (prod S j (blocks δ r n n)) := (Degrees.prod _).mono fun i => by
    have : n * (δ / r) ≤ η * H := by grw [← mul_div_assoc, hi]; field_simp; nlinarith
    fin_cases i <;> simp [blocks, d, show 0 < δ / r by positivity] <;> linarith
  have a0 : 0 < n * δ := by linarith
  replace h := h n n ⟨by nlinarith, hi⟩ ⟨by nlinarith, hi⟩
  generalize n * δ = a at *
  filter_upwards [h, late {prod S j (blocks δ r n n) * D}] with p h late
  have := late.pos
  have bal : Balanced 𝓛 (η * H) η (a ^ 2 * p.2) (p.1 * prod S j (blocks δ r n n)) := h.mono fun u h =>
    (𝓛.exists_reduces u (late.degrees.mul plain).over).imp fun Y y => ⟨y, sq a ▸ h Y y⟩
  obtain ⟨β, rfl⟩ : ∃ β, ζ = 17 * β := ⟨ζ / 17, by ring⟩
  have b : 0 < β := by linarith
  replace bal := (mul_assoc p.1 _ D ▸ bal.mul deg.over).mono le_rfl (show η ≤ β by linarith)
  have small : 36 * η * H ≤ β * H := by gcongr; linarith
  replace deg := (plain.mul deg).mono (b := fun _ => a + β * H / 18) fun _ => by linarith [mul_pos b pos]
  have full := bal.full (late.degrees.mul deg).over.pos (by positivity) (by positivity) (by linarith)
  refine ⟨bal.mono (by nlinarith) (by linarith), ?_⟩
  grw [← mul_assoc 4, late.hull (μ := (1 + β) * a ^ 2) (η := 2 * β) (Finset.mem_singleton_self _) deg ?_ ?_ (by positivity)]
  · linear_combination a ^ 2 * p.2 * 8 * (by linarith : z ≤ β)
  · grw [← sq, show a + β * H / 18 + z ≤ a + β * a / 3 by nlinarith]; linear_combination a ^ 2 * β / 9 * (by linarith : β ≤ 3)
  · exact le_trans (by linear_combination 2 * a ^ 2 * p.2 * sq_nonneg β) (full.trans (Sys.hull_mono (by positivity) (by linear_combination a ^ 2 * p.2 * b.le)))

end RankTwoForms.Heights.Exponents
