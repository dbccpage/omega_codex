import Gln.GaussianModel.TensorProducts.Polarisation.CutRelation

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Filter Set MaxClosedConvexSet

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R Q δ η t k Z : ι → ℝ} {𝒮 : Theory R P} {Ω g M H Y Y' U : ι → P → ℝ} {𝒦 : ι → MaxClosedConvexSet P}
  {y : ι → Cls P} {G : ι → Set P}

theorem errors_enlarge {H K B : P → ℝ} {G δ F} (k : IsConvex fun p => K p - H p) : errors H B G δ F ⊆ errors K B G δ F :=
  fun _ ⟨V, x, h, l, c⟩ => ⟨V, x, h.mono k, l, c.imp_right fun ⟨f, m, b, e⟩ => ⟨f, m, b.mono k, e⟩⟩

theorem Sums.err {S : ι → Set (Cls P)} (h : ∀ i, Sums (S i) (k i) (y i)) (b : Bounded R k)
    (e : Err (fun x : Σ i, S i => R x.1) (G ·.1) (U ·.1) (·.2.1)) : Err R G U y := by
  choose A _ c x card le mem eq using fun i => (h i).exists_sum
  exact (Err.sum_finset (s := fun _ => Finset.univ) (y := fun i a => c i a • x i a) (b.of_le (by simpa))
    ((e.comp fun a : Σ i, (Finset.univ : Finset (A i)) => ⟨a.1, _, mem a.1 a.2⟩).smul ((b.comp Sigma.fst).of_le fun _ => le ..))).congr fun i => (eq i).symm

theorem eventually_le (d : Negligible R δ) (b : Bounded R fun i => (η i)⁻¹) (z : ∀ i, 0 < η i) : ∀ᶠ i in large R, δ i ≤ η i :=
  let ⟨T, h⟩ := (d.mul_bounded b).exists_scale one_pos
  (tendsto_comap.eventually_ge_atTop T).mono fun i l => (div_le_one (z i)).1 (le_of_abs_le (h i l))

variable (R H Y Y' t k y) in
def DeepPartBoundsCost (ε : ι → ℝ) : Prop := ∃ k' ε' : ι → ℝ, Bounded R k' ∧ Bounded R ε' ∧ (∀ i, 0 ≤ k' i ∧ 0 ≤ ε' i) ∧ (∀ᶠ i in large R, k' i ≤ k i ∧ ε' i ≤ ε i) ∧
  HasGaugedErrorSizePrice R H Y Y' t k' ε' y

variable (𝒮 Ω Y Y') in
structure Grounded (B : ι → P → ℝ) (T : ι → Set P) : Prop where
  base : IsBase R Y ∧ IsBase R Y'
  fibres : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, Dominates (fun p => Q i * Y' i p) z ∧ Dominates (fun p => Q i * Y' i p) z'
  linear : ∀ Z ∈ [Y, Y'], ∃ L, IsLinear R L ∧ NegligibleSize R fun i p => min (max (B i p - Ω i p) 0) |Z i p - L i p|
  own : ∃ (g : ι → P → ℝ) (Q : ι → ℝ), Bounded R Q ∧ BoundedSize R g ∧ (∀ i, Dominates (fun p => Q i * Y i p) (g i)) ∧
    Over R (fun i => 𝒮.good i \ T i) fun i p => min (B i p) (Ω i p) - g i p

theorem normed_of_dominates (a : BoundedSize R U) (b : BoundedSize R H) (d : ∀ i, Dominates (H i) (U i)) : Normed R U :=
  let ⟨Q, q, x, y⟩ := (huge_one.and ((huge_size a).and (huge_size b))).exists; ⟨Q, q.1, fun i => ⟨x i, _, y i, d i⟩⟩

namespace Slope
variable {B : J → ι → P → ℝ} {T : J → ι → Set P} {X : J → ι → (P → ℝ) → Cls P} {j : J}

section
variable {s : Slope 𝒮 Ω g Q B T X} (c : s.Covered δ M)
include c

omit c in
theorem mild (s : Slope 𝒮 Ω g Q B T X) : Bounded R Q := s.bounded.of_nonneg (fun i => zero_le_one.trans (s.le i).1) (s.le · |>.2)

omit c in
theorem sizes (s : Slope 𝒮 Ω g Q B T X) (b : BoundedSize R g) : BoundedSize R s.L ∧ BoundedSize R s.ψ := by
  constructor <;> refine (b.mul s.mild).of_le fun i p => le_trans ?_ ((s.size i p).2.trans (le_abs_self _)) <;> simp [(s.size i p).1, abs_of_nonneg]

theorem Covered.normed_gap : Normed R fun i p => M i p - s.L i p - s.U i p :=
  ((Normed.of_convex (c.convex · |>.1) c.size.1).sub (.of_convex (s.convex · |>.1) (s.sizes c.gauge.1).1)).sub (IsLinear.of_unit s.unit.1 s.unit.2).normed

theorem Covered.normed_deep (j) : Normed R fun i p => max (B j i p - Ω i p) 0 := ((s.operator j).normed.sub c.fibre.1.normed).max (.const .zero)

theorem Covered.normed_kept {κ : Type} (e : κ → ι) {η : κ → ℝ} (b : Bounded (fun k => R (e k)) η) (j) :
    Normed (fun k => R (e k)) fun k p => kept (B j (e k) p) (Ω (e k) p) (s.margin δ (fun _ => η k) M (e k) p) :=
  ((c.normed_deep j).comp e).min ((((((s.operator j).normed.comp e).const_mul (.const 2)).sub (((((Normed.const .majorant).const_mul c.faint.1.bounded).comp e).add
    ((c.normed_gap.comp e).const_mul b)).const_mul (.const 3))).sub (c.fibre.1.normed.comp e)).max (.const .zero))

theorem Covered.err (f : s.Fine δ η M) (j) : Err R (𝒮.only (s.keep j)).good (fun i p => max (B j i p - Ω i p) 0) fun i =>
    X j i (fun p => max (B j i p - Ω i p) 0) - X j i fun p => kept (B j i p) (Ω i p) (s.margin δ η M i p) :=
  s.vanishes j (c.normed_deep j) (c.normed_kept id f.pos.1 j)
    (fun i p => ⟨by simp [kept], min_le_left .., max_le (sub_le_self _ (c.fibre.2 i p)) ((s.operator j).nonneg i p)⟩) (f.horocycles j)

theorem Covered.kills (j) (l : IsLinear R U) : Kills R (𝒮.only (s.keep j)).good (fun i p => max (B j i p - Ω i p) 0) U :=
  (s.kills j l).mono (.of_le fun i p => by simpa [abs_of_nonneg] using ⟨c.fibre.2 i p, (s.operator j).nonneg i p⟩)

theorem Covered.kills_base (h : Grounded 𝒮 Ω Y Y' (B j) (T j)) : ∀ U ∈ [Y, Y'], Kills R (𝒮.only (s.keep j)).good (fun i p => max (B j i p - Ω i p) 0) U := by
  intro U m
  obtain ⟨L, l, e⟩ := h.linear U m
  have b : IsBase R U := by revert m; simp only [List.mem_cons]; rintro (rfl | rfl | ⟨⟨⟩⟩); exacts [h.base.1, h.base.2]
  exact ((Kills.of_min ((Normed.of_convex b.1 b.2).sub l.normed) ((e.on _).congr (by simp [abs_of_nonneg]))).add (c.kills j l)).congr (by simp)

end

variable {s : Slope 𝒮 Ω (fun i p => majorant (flow (t i) p)) Q B T X}

set_option maxHeartbeats 800000 in
theorem DominantSidePolarisations.close (m : s.DominantSidePolarisations δ η M 𝒦) (c : s.Covered δ M) (f : s.Fine δ η M) (h : Grounded 𝒮 Ω Y Y' (B j) (T j)) (bZ : Bounded R Z ∧ ∀ i, 1 ≤ Z i)
    (gap : ∀ i p, |M i p - s.L i p - s.U i p| ≤ Z i * majorant (flow (t i) p)) (fibre : ∀ i p, |Ω i p| ≤ Z i * majorant (flow (t i) p))
    (centre : BoundedSize R fun i => (𝒦 i).centre) :
    letI x i := X j i fun p => kept (B j i p) (Ω i p) (s.margin δ η M i p)
    ∃ C : ι → _, (∀ i, (𝒦 i).Reach 97 (C i)) ∧ ∀ {a : ℝ} {H θ : ι → P → ℝ}, 1 ≤ a → (∀ i, (𝒦 i).Mem (H i)) → BoundedSize R H → IsNegligibleClass R (fun i => cl (H i) - cl (θ i)) →
      (∀ i, C i (fun p => a * H i p) (θ i)) → Admits R H x ∧ ∃ y₀ y₁ y₂,
        DeepPartBoundsCost R t (fun i => 600 * Q i ^ 2 * a + 1) H Y Y' y₀ (fun i => Q i ^ 2) ∧ DeepPartBoundsCost R t (fun i => 600 * Q i ^ 2 * a + 1) H Y Y' y₁ (fun i => (s.Λ i ^ 2)⁻¹) ∧
        DeepPartBoundsCost R t (fun i => 1200 * s.Q' i ^ 3 * a + Z i + 1) H Y Y' y₂ (fun i => η i * (6 * Z i)) ∧
        Based R H (fun i p => Y i p + Y' i p) fun i => cl (H i) * x i - (y₀ i + (s.Λ i : ℂ) • y₁ i + y₂ i) := by
  obtain ⟨d, ⟨nd, -⟩, reach⟩ := (faint_zero.and (m.reach c f j)).exists
  refine ⟨_, reach, fun {a H θ} one mem size near r => ?_⟩
  simp only [Piece.Solved] at r
  choose expand x y sx sy eq using r
  choose x₁ x₂ x₃ sx₁ sx₂ sx₃ ex using sx
  choose y₁ y₂ y₃ sy₁ sy₂ sy₃ ey using sy
  choose A around on using fun i => m.mem i _ (mem i)
  choose cA lA K cK lK off using around
  have op := s.operator j
  have bQ := s.mild; have bQ' := s.bounded; have bη := f.pos.1; have bZ' := bZ.1
  have bΛ : Bounded R s.Λ := bQ'.of_nonneg (fun i => zero_le_one.trans (s.ratio i).1) (s.ratio · |>.2)
  have q (i) := (s.le i).1
  have q' (i) := (q i).trans (s.le i).2
  have cH (i) := (m.convex i).out (mem i)
  have pos (i) : 0 < 600 * Q i ^ 2 * a := by have := q i; positivity
  obtain ⟨L, lin, below⟩ := op.linear
  have admits {k : ι → ℝ} {y : ι → Cls P} (b : Bounded R k) (e : ∀ i, Sums (products (fun p => 600 * Q i ^ 2 * (a * H i p)) (B j i)) (k i) (y i)) : Admits R H y :=
    .of_sums (by bounded) pos b lin (fun i p => (op.nonneg i p).trans (below i p)) fun i =>
      (e i).mono fun _ ⟨V, x, h, l, e⟩ => ⟨V, x, by simpa only [mul_assoc] using h, fun p => (l p).trans (below i p), e⟩
  have ax := admits bQ expand
  obtain ⟨N, bN, gauge⟩ := (huge_one.and (c.bound (Normed.const (R := R) (P := P) .majorant).size)).exists
  have nδ := c.faint.1.mul_bounded bN.1
  have δ0 (i) := mul_nonneg (c.faint.2 i) (zero_le_one.trans (bN.2 i))
  have tol (i p) : 0 ≤ δ i * majorant p ∧ δ i * majorant p ≤ δ i * (N i * majorant (flow (t i) p)) :=
    ⟨mul_nonneg (c.faint.2 i) (majorant_pos (p : P)).le, mul_le_mul_of_nonneg_left (le_of_abs_le (gauge i p)) (c.faint.2 i)⟩
  have shadow {i p v} (l : |v - (s.L i p + (δ i * majorant p + η i * M i p) + m.E i p)| ≤ s.ψ i p + m.χ i p) : |v| ≤ (Q i + 3 + δ i * N i) * majorant (flow (t i) p) := by
    have a := abs_le.1 l; have b := abs_le.1 (f.size i p); have c := abs_le.1 (m.size i p).1; have d := le_of_abs_le (m.size i p).2; have e := (s.size i p).2
    exact abs_le.2 ⟨by linarith [neg_abs_le (s.L i p), tol i p], by linarith [le_abs_self (s.L i p), tol i p]⟩
  have priced {𝒯 : Theory R P} {D K : ι → P → ℝ} {k l b ε e : ι → ℝ} {F : ι → Set ((P → ℝ) × (P → ℝ))} {y : ι → Cls P}
      (sum : ∀ i, Sums (errors (fun p => b i * (a * H i p)) (D i) (𝒯.good i) (d i) (F i)) (l i) (y i))
      (bk : Bounded R k) (be : Bounded R ε) (le : ∀ i, b i * a ≤ k i ∧ l i ≤ k i) (sub : ∀ i, F i ⊆ s.F' i ∧ 𝒮.good i ∩ s.keep j i ⊆ 𝒯.good i ∧ 𝒯.good i ⊆ 𝒮.good i)
      (flat : ∀ i, ∀ f ∈ F i, ∀ p, |f.2 p| ≤ k i * majorant (flow (t i) p)) (small : ∀ᶠ i in large R, ε i ≤ e i)
      (lD : ∀ i p, 0 ≤ D i p ∧ D i p ≤ (m.S i).indicator (B j i) p ∧ D i p ≤ ε i * majorant (flow (t i) p))
      (cK : ∀ i, IsConvex (K i)) (lK : ∀ i p, |K i p| ≤ (k i + δ i * N i) * majorant (flow (t i) p))
      (off : ∀ i, ∀ p ∉ 𝒯.good i, A i p = K i p ∧ D i p ≤ max (B j i p - Ω i p) 0) : DeepPartBoundsCost R t (fun i => k i + 1) H Y Y' y e := by
    have kills {U} : Kills R (𝒮.only (s.keep j)).good (fun i p => max (B j i p - Ω i p) 0) U → Kills R 𝒯.good D U := fun ⟨Z, a, b, o⟩ =>
      ⟨Z, a, b, (NegligibleOn.mono o fun i => compl_subset_compl.2 (sub i).2.1).of_le fun i p m =>
        abs_le_abs_of_nonneg (by positivity) (min_le_min_right _ (abs_le_abs_of_nonneg (lD i p).1 (off i p m).2))⟩
    refine ⟨_, ε, bk.add nδ.bounded, be, fun i => ⟨add_nonneg ((sum i).nonneg.trans (le i).2) (δ0 i),
      nonneg_of_mul_nonneg_left ((lD i (Divisors.nonempty (P := P)).some).1.trans (lD ..).2.2) (majorant_pos _)⟩,
      ((eventually_le nδ (.const _) fun _ => one_pos).and small).mono fun _ h => ⟨by linarith, h.2⟩, 𝒯, D, K, d, F, nd,
      fun i => ((sum i).le (by linarith [le i, δ0 i])).mono (errors_enlarge (((cH i).const_mul (c := k i + δ i * N i - b i * a) (by linarith [le i, δ0 i])).congr fun _ => by ring)),
      (s.flat.comp fun x : Σ i, F i => ⟨x.1, _, (sub x.1).1 x.2.2⟩).le ⟨fun x => (sub x.1).2.2, .refl, .zero⟩, fun i p => (lD i p).2.2,
      fun i f m p => (flat i f m p).trans (mul_le_mul_of_nonneg_right (by linarith [δ0 i]) (majorant_pos _).le), cK, lK, ?_,
      kills (c.kills_base h _ (by simp)), kills (c.kills_base h _ (by simp))⟩
    refine ((Kills.of_min (((Normed.of_convex cH size).sub (.of_convex cK ((c.gauge.1.mul (bk.add nδ.bounded)).of_le fun i p => (lK i p).trans (le_abs_self _)))).sub
      m.linear.1.normed) (.of_zero fun i p g => ?_)).add (kills (c.kills j m.linear.1))).congr (by simp)
    by_cases k : p ∈ m.S i
    · simp [on i p k, (off i p g).1]
    · simp [le_antisymm (by simpa [k] using (lD i p).2.1) (lD i p).1]
  have ind (i p) : 0 ≤ (m.S i).indicator (B j i) p ∧ (m.S i).indicator (B j i) p ≤ B j i p := by by_cases k : p ∈ m.S i <;> simp [k, op.nonneg]
  have grow {x : ℝ} (h : 1 ≤ x) : x ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 3 ∧ x ^ 2 ≤ x ^ 2 * a ∧ x ^ 3 ≤ x ^ 3 * a ∧ x ^ 2 * a ≤ x ^ 3 * a :=
    have := pow_le_pow_right₀ h (Nat.le_succ 2)
    ⟨le_self_pow₀ h two_ne_zero, this, le_mul_of_one_le_right (by positivity) one, le_mul_of_one_le_right (by positivity) one, by gcongr ?_ * _⟩
  have more {i} {p : P} {x a b} (h : x ≤ a * majorant (flow (t i) p)) (l : a ≤ b) := h.trans (mul_le_mul_of_nonneg_right l (majorant_pos _).le)
  have mild {D : ι → P → ℝ} {l ε : ι → ℝ} {y : ι → Cls P} (sum : ∀ i, Sums (errors (fun p => 600 * Q i ^ 2 * (a * H i p)) (D i) (𝒮.good i) (d i) (s.F i)) (l i) (y i)) (be : Bounded R ε)
      (le : ∀ i, l i ≤ 600 * Q i ^ 2) (lD) := priced (k := fun i => 600 * Q i ^ 2 * a) (e := ε) sum (by bounded) be (fun i => ⟨le_rfl, by linarith [le i, grow (q i)]⟩)
    (fun i => ⟨(s.flats i).1, inter_subset_left, le_rfl⟩) (fun i f m p => more ((s.flats i).2.1 f m p) (by linarith [q i, grow (q i)])) (.of_forall fun _ => le_rfl) lD cK
    (fun i p => more (shadow (lK i p)) (by linarith [q i, grow (q i)])) fun i p g =>
      ⟨off i p g, le_max_of_le_left (by linarith [(lD i p).2.1, ind i p, (m.centre i).zero p g])⟩
  have norm (i) := (Complex.norm_of_nonneg (zero_le_one.trans (s.ratio i).1)).trans_le (s.ratio i).2
  have val (i p) : letI D := kept (B j i p) (Ω i p) (s.margin δ η M i p)
      0 ≤ D ∧ D ≤ max (B j i p - Ω i p) 0 ∧ max (B j i p - Ω i p) 0 ≤ B j i p ∧ max (B j i p - Ω i p) 0 - D ≤ 3 * s.margin δ η M i p ∧ (p ∉ m.S i → D = 0) := by
    have a := op.nonneg i p; have b := c.margin_nonneg (f.pos.2.2 i).le p; have o := c.fibre.2 i p; have e := m.support j i p
    simp only [kept]; clear * - a b o e; grind (splits := 30)
  refine ⟨ax, x₁, y₁, _, mild sx₁ (by bounded) (fun i => le_of_eq (by simp only [piece_Q]; ring)) fun i p => ⟨(ind i p).1, le_rfl, ?_⟩,
    mild sy₁ (.inv_of_le one_pos fun i => one_le_pow₀ (s.ratio i).1) (fun i => by simp only [piece_Q]; linarith [sq_nonneg (Q i)]) fun i p =>
      ⟨le_min (mul_nonneg (by positivity) (majorant_pos _).le) (ind i p).1, min_le_right .., min_le_left ..⟩,
    priced (𝒯 := 𝒮.only (s.keep j)) (F := s.F') (ε := fun i => 3 * (δ i * N i + η i * Z i)) (fun i => (sx₂ i).add ((sy₂ i).smul (q' i) (norm i))) (by bounded)
      (by have := nδ.bounded; bounded) (fun i => ⟨by linarith [q' i, grow (q' i), bZ.2 i], ?_⟩) (fun _ => ⟨le_rfl, le_rfl, inter_subset_left⟩)
      (fun i f m p => more ((s.flats i).2.2 f m p) (by linarith [q' i, grow (q' i), bZ.2 i]))
      ((eventually_le nδ f.pos.2.1 f.pos.2.2).mono fun i _ => by linarith [le_mul_of_one_le_right (f.pos.2.2 i).le (bZ.2 i)]) (fun i p => ?_) cA (fun i p => ?_)
      (fun i p _ => ⟨rfl, ?_⟩), ?_⟩
  · linarith [ind i p, op.nonneg i p, (s.band j i).2 p, mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (abs_nonneg _)).trans (s.size i p).2) (zero_le_one.trans (q i))]
  · have := q' i
    simp only [piece_Q']; grw [(s.le i).2]; linarith [grow this, bZ.2 i]
  · obtain ⟨a, b, e, g, -⟩ := val i p
    have := mul_le_mul_of_nonneg_left (le_of_abs_le (gap i p)) (f.pos.2.2 i).le
    have : s.margin δ η M i p ≤ (δ i * N i + η i * Z i) * majorant (flow (t i) p) := by unfold margin; linarith [tol i p]
    by_cases k : p ∈ m.S i <;> simp only [indicator, k, piece_ν, ↓reduceIte] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have := shadow (v := A i p - Ω i p) (by rw [sub_sub, add_comm]; exact lA i p)
    exact more (a := Q i + 3 + δ i * N i + Z i) (by linarith [abs_sub_abs_le_abs_sub (A i p) (Ω i p), fibre i p]) (by linarith [s.le i, grow (q' i)])
  · by_cases k : p ∈ m.S i <;> simp only [indicator, k, piece_ν, ↓reduceIte] <;> linarith [(val i p).1, (val i p).2.1]
  obtain ⟨g, Λ, b, sg, dg, small⟩ := h.own
  have sum (i) := (sx₃ i).add ((sy₃ i).smul (q' i) (norm i))
  have ay := admits (by bounded) fun i => (sum i).bind (zero_le_one.trans (q i)) fun _ ⟨_, _, _, h, _⟩ => h
  have err : Err R (fun i => 𝒮.good i \ T j i) (B j) _ := Sums.err sum (by bounded) (by
    choose w l d _ e using fun x : Σ i, Piece.values { s.piece δ η M j i (d i) with S := m.S i } fun p => 600 * Q i ^ 2 * (a * H i p) => x.2.2
    have le (x p) := abs_le_abs_of_nonneg (l x p).1 (l x p).2
    exact ((op.lives Sigma.fst (normed_of_dominates ((op.normed.size.comp Sigma.fst).of_le le) (((size.mul (.const a)).mul ((Bounded.const 600).mul (bQ.pow 2))).comp Sigma.fst) d)
      l).mono (.of_le fun x p => (abs_of_nonneg (l x p).1).trans_le (l x p).2)).congr fun x => (e x).symm)
  have n₁ := err.kill_cl ((op.normed.min c.fibre.1.normed).sub (normed_of_dominates sg (h.base.1.size.mul b) dg)) small
  have nD := c.normed_kept id bη j
  have supp := op.supp id nD (.const .zero)
  obtain ⟨_, zero⟩ := (s.machine j).exists
  simp only [id, (zero _).1.zero, sub_zero] at supp
  have nH := Normed.of_convex (c.convex · |>.2) c.size.2
  have nδ' := (Normed.const (P := P) .majorant).const_mul c.faint.1.bounded
  have lin := (c.fibre.1.add m.linear.2).add m.linear.1
  have n₂ := (Supp.cl ((Normed.of_convex (fun i => (m.convex i).out (𝒦 i).mem) centre).sub (((((Normed.of_convex (s.convex · |>.1) (s.sizes c.gauge.1).1).add nδ').add
    ((Normed.of_convex (c.convex · |>.1) c.size.1).const_mul bη)).add (nH.const_mul (bη.of_nonneg (m.le · |>.1) (m.le · |>.2)))).add lin.normed)) .refl).apart supp
    (NegligibleSize.zero.congr fun i p => by
      by_cases k : p ∈ m.S i
      · rw [m.eq i p k, sub_eq_zero.2 (by ring)]; simp
      · exact ((min_le_right ..).trans_eq ((abs_abs _).trans (abs_eq_zero.2 ((val i p).2.2.2.2 k)))).antisymm' (by positivity))
  have n₃ := (near.add ((Bdd.cl (Normed.const (P := P) .majorant)).isNegligibleClass_smul c.faint.1.ofReal)).mul supp.bdd
  refine ((((Based.mul b sg dg ay).mono_base h.base.1.1 (by simpa using h.base.2.1)).add ((Based.linear lin ax h.fibres).mono_base h.base.2.1 (by simpa using h.base.1.1))).add
    (.negl ((n₁.add n₂).add n₃))).congr fun i => ?_
  have e := eq i
  rw [ex, ey] at e
  have rest : cl (B j i) - cl (s.piece δ η M j i (d i)).D - cl (s.piece δ η M j i (d i)).ν = cl fun p => min (B j i p) (Ω i p) := by
    rw [← cl_sub, ← cl_sub]; exact cl_congr fun p => by simp only [piece_D, piece_ν]; clear * -; grind
  have same : s.margin δ (fun _ => η i) M i = s.margin δ η M i := rfl
  simp only [piece] at e rest ⊢
  rw [rest] at e
  simp only [same, cl_add, cl_sub, cl_mul, Algebra.smul_def] at e ⊢
  linear_combination -e

end Slope
end GaussianTensorProducts.Polar
