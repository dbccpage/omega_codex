import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.StepSequence

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set Lin.Sub

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  {K' : Lin} [Tensor K'] [Complete K'] {J : Type} [Fintype J] {S T : Set Site} {E' E Z : K.Sub Unit} {X Y : J → K.Sub Unit} {P : Class K}
  (𝒜 : Adic σ F K) {z ζ : Fin 3 → F} {B w δ : ℝ} {β : Addr → ℝ}

def solJets (c : Cancel S E' E) (X Y : J → K.Sub Unit) : K.Sub Unit := c.down (E ⊓ ⨅ a, X a ⊔ Y a)

section
variable (c : Cancel S E' E)

theorem solJets_mem (h : c.In P) (e' : P E') (x : ∀ a, P (X a)) (y : ∀ a, P (Y a)) : P (solJets c X Y) := by
  rw [solJets, ← inter_eq_iInf, inf_comm, ← c.down_inf_source]
  have := c.down_inf_source (inter fun a => X a ⊔ Y a)
  simp only [pow_unit, inf_right_idem] at this ⊢
  exact this ▸ h.down e' (P.inter fun a => P.sup (x a) (y a))

theorem map_solJets (j : SitedFieldEmbedding K K') : j (solJets c X Y) = solJets (c.map j) (fun a => j (X a)) fun a => j (Y a) := by
  rw [solJets, Cancel.map_down]; exact congrArg _ (by simp)

theorem dist_solJets_le (X Y X' Y' : J → K.Sub Unit) :
    dist (solJets c X Y) (solJets c X' Y') ≤ c.n * ∑ a, (dist (X a) (X' a) + dist (Y a) (Y' a)) := by
  refine (Lin.Map.dist_preimage_le ..).trans ?_
  rw [dist_left, Nat.card_fin]; gcongr
  grw [dist_sup_sup, dist_inf_inf]
  simpa using dist_iInf_iInf_le (fun a => dist_sup_sup (X a) (Y a) (X' a) (Y' a)) (hasSum_fintype _)

theorem excess_solJets_eq_rk_div (x : ∀ a, On c.newᶜ (X a)) (y : ∀ a, On c.newᶜ (Y a)) (o : On (S ∪ c.new)ᶜ Z) :
    exc (solJets c X Y) Z = (rk (E ⊓ ⨅ a, X a ⊔ Y a) - rk ((E ⊓ ⨅ a, X a ⊔ Y a) ⊓ (E' ⊔ Z))) / (rk E - rk E') := by
  rw [solJets, c.excess_down_left_eq_div ((On _).inf (c.off_new c.on_top) (on_iInf fun a => (On _).sup (x a) (y a))) o, pow_unit, pow_unit,
    inf_of_le_left inf_le_left, excess_eq_rank_sub_rank_inf₂, sup_comm]

end

theorem count_insert_top (M : Set (Mark F K)) : count 𝒜 z w (insert ⟨ζ, β, ⊤⟩ M) = count 𝒜 z w M := by
  unfold count countAt; simp [sol_insert]

def CountsLike (z : Fin 3 → F) (w : ℝ) (μ : J → Mark F K) (β : Addr → ℝ) (T : Set Site) (E' E : K.Sub Unit) (X : J → K.Sub Unit) (δ : ℝ) : Prop :=
  ∃ r : ℝ, |r * (rk E - rk E') - (w ^ 3 - count 𝒜 z w {⟨0, β, ⊥⟩})| ≤ δ ∧ ∀ Z, On T Z →
    |r * (rk E - rk ((E ⊓ ⨅ a, X a ⊔ (μ a).sub) ⊓ (E' ⊔ Z))) - (w ^ 3 - count 𝒜 z w (insert ⟨0, β, Z⟩ (range μ)))| ≤ δ

section
variable {𝒜} [IsRich K] {μ : J → Mark F K} (h : CountsLike 𝒜 z w μ β T E' E X δ)
include h

theorem CountsLike.ne (b : IsBoundedThickness β) (hz : HasBoundedDistortion z B) (l : ∀ v, 0 < β v → jetCostInterpolationConst B * β v ≤ w) (s : δ < mass β) : E' ≠ E := by
  rintro rfl
  obtain ⟨r, a, -⟩ := h
  rw [b.count_eq 𝒜 hz l, rk_bot] at a; linarith [neg_le_of_abs_le a]

theorem CountsLike.abs_exc_sub_reading_le (c : Cancel S E' E) (b : IsBoundedThickness β) (hz : HasBoundedDistortion z B) (l : ∀ v, 0 < β v → jetCostInterpolationConst B * β v ≤ w)
    (d : Disjoint (S ∪ c.new) T) (x : ∀ a, On S (X a)) (y : ∀ a, On T (μ a).sub) (o : On T Z) :
    |exc (solJets c X fun a => (μ a).sub) Z - reading 𝒜 z w (range μ) β Z| ≤ 3 * δ / mass β := by
  obtain ⟨r, a, h⟩ := h
  have m := mass_pos b.1 b.pos
  have e := excess_solJets_eq_rk_div c (fun a => c.off_new (x a)) (fun a => On.mono (y a) (by grind)) (On.mono o d.subset_compl_left)
  have top := h ⊤ (On T).top
  have h := h Z o
  have one := (excess_le_rk₂ (solJets c X fun a => (μ a).sub) Z).trans (rk_le_one _)
  have zero := exc_nonneg (solJets c X fun a => (μ a).sub) Z
  rw [b.count_eq 𝒜 hz l, rk_bot] at a
  rw [sup_top_eq, inf_top_eq, count_insert_top] at top
  rw [eq_div_iff c.pos.ne'] at e
  rw [reading, sub_div' m.ne', abs_div, abs_of_pos m]; gcongr
  have e := congr(r * $e)
  have := (abs_nonneg _).trans a
  rw [abs_le] at *; constructor <;> nlinarith

end

namespace Pattern
variable (p : Pattern K) {n : ℕ} [NeZero n] {I : Fin n → K.Sub Unit}

def slots (n : ℕ) [NeZero n] : Maass.Partition K (Fin n) :=
  p.label.partition (fun t => Fin.ofNat n ⌊n * t⌋₊) fun k =>
    (measurable_from_nat (f := Fin.ofNat n)).comp (measurable_const_mul (n : ℝ)).nat_floor (.singleton k)

variable {p} in
theorem In.mix_mem (h : p.In P) (i : ∀ k, P (I k)) : P ((p.slots n).mix I) := h.label.partition.mix i

theorem map_mix (j : SitedFieldEmbedding K K') : j ((p.slots n).mix I) = ((p.map j).slots n).mix fun k => j (I k) := (p.slots n).map_mix j.toEmb I

theorem dist_mix_le_sum (I I' : Fin n → K.Sub Unit) : dist ((p.slots n).mix I) ((p.slots n).mix I') ≤ ∑ k, dist (I k) (I' k) := by
  simp only [Maass.Partition.mix, Finset.sup_univ_eq_iSup]
  exact dist_iSup_iSup_le (fun k => (dist_inf_inf ..).trans (by simp)) (hasSum_fintype _)

variable [IsRich K]

theorem dist_mix_of_steps (hz : LinearIndependent ℚ_[ℓ] z) (o : ∀ k, p.label.Off (I k))
    (hi : ∀ k : Fin n, exc (I k) (p.stepAt 𝒜 z ζ ((k + 2) / n)) ≤ δ) (lo : ∀ k : Fin n, rk (p.stepAt 𝒜 z ζ (k / n)) ≤ rk (I k) + δ) :
    dist ((p.slots n).mix I) (p.valueOver 𝒜 z ζ) ≤ 4 / n + 3 * δ := by
  have n0 : (0 : ℝ) < n := mod_cast NeZero.pos n
  have m := p.stepAt_mono 𝒜 hz ζ
  have V := p.hasIntegral 𝒜 hz ζ
  set U := p.stepAt 𝒜 z ζ
  have slot {t : ℝ} (h : t ∈ Ioo 0 1) : (Fin.ofNat n ⌊n * t⌋₊ : ℕ) = ⌊n * t⌋₊ :=
    Nat.mod_eq_of_lt ((Nat.floor_lt' (NeZero.ne n)).2 (mul_lt_of_lt_one_right n0 h.2))
  have mix (f : Fin n → ℝ) : p.label.HasIntegral (fun t => U (f (.ofNat n ⌊n * t⌋₊))) ((p.slots n).mix fun k => U (f k)) :=
    Label.hasIntegral_mix (X := fun k => U (f k)) _ _ fun _ => V.off _
  have off (t) : (p.slots n).Off (U t) := Label.off_partition (V.off t)
  have o k : (p.slots n).Off (I k) := Label.off_partition (o k)
  have m' : Monotone fun t : ℝ => U (⌊n * t⌋₊ / n) := fun _ _ l => m (by gcongr)
  have A := p.label.hasIntegral_of_monotone m' fun _ => V.off _
  have C := mix fun k => (k + 2) / n
  have a := p.uniform.eq A (mix fun k => k / n) fun t h => by rw [slot h]
  rw [a] at A
  have below := rk_mono (p.uniform.le A V fun t h => m ((div_le_iff₀' n0).2 (Nat.floor_le (mul_pos n0 h.1).le)))
  have above := dist_of_le (p.uniform.le V C fun t h => m (by rw [slot h, le_div_iff₀' n0]; linarith [Nat.lt_floor_add_one (n * t)]))
  have gap := p.uniform.excess_le_of_shift_of_monotone (ε := 2 / n) C A m' (by positivity) le_rfl fun t a b => by
    rw [slot ⟨a, by linarith [div_pos two_pos n0]⟩, mul_add, mul_div_cancel₀ _ n0.ne', Nat.floor_add_ofNat (by positivity)]; simp
  have hi := (p.slots n).excess_mix_le o (fun _ => off _) hi
  have lo := (p.slots n).mean_le_mean fun k _ => lo k
  simp only [mul_add, Finset.sum_add_distrib, Maass.Partition.mean_const] at lo
  rw [← Maass.Partition.rk_mix _ o, ← Maass.Partition.rk_mix _ fun _ => off _] at lo
  replace gap := (sub_le_iff_le_add'.2 (rk_le_rk_add_excess ..)).trans gap
  grw [dist_triangle_right _ _ ((p.slots n).mix fun k => U ((k + 2) / n)), above, dist_eq_two_mul_excess]
  rw [Nat.card_unique, Nat.cast_one] at gap; linarith [show (4 / n : ℝ) = 2 * (2 / n) by ring]

variable {p}

theorem IsThin.dist_mix_valueOver_le_of_readings (h : p.IsThin B (1 / n) β) (hz : HasBoundedDistortion z B) (t : ∀ a, On T (p.sub a)) (o : ∀ k, p.label.Off (I k))
    (r : ∀ (k : Fin n) Z, On T Z → |exc (I k) Z - p.readingAtParameter 𝒜 z ζ ((k + 1) / n) β Z| ≤ δ) :
    dist ((p.slots n).mix I) (p.valueOver 𝒜 z ζ) ≤ 4 / n + 3 * δ := by
  refine p.dist_mix_of_steps 𝒜 hz.indep o (fun k => ?_) fun k => ?_
  · have a := h.readingAt_le_excess_stepAt 𝒜 hz ζ (τ := (k + 1) / n) (by positivity) (p.stepAt 𝒜 z ζ ((k + 2) / n))
    rw [show ((k + 1) / n + 1 / n : ℝ) = (k + 2) / n by ring, excess_self₃] at a
    linarith [le_of_abs_le (r k _ (p.on_stepAt 𝒜 hz.indep ζ t ((k + 2) / n)))]
  have a := h.excess_stepAt_le_readingAt 𝒜 hz ζ (τ := (k + 1) / n) (by gcongr; simp) ⊥
  have b := neg_le_of_abs_le (r k ⊥ (On T).bot)
  rw [show ((k + 1) / n - 1 / n : ℝ) = k / n by ring] at a
  rw [excess_bot₂] at a b; linarith

theorem IsThin.dist_mix_of_counts (h : p.IsThin B (1 / n) β) (hz : HasBoundedDistortion z B) (t : p.In (On T)) {S : Fin n → Set Site} {E' E : Fin n → K.Sub Unit}
    (c : ∀ k, Cancel (S k) (E' k) (E k)) (d : ∀ k, Disjoint (S k ∪ (c k).new) T) {X : Fin n → Fin p.n → K.Sub Unit} (x : ∀ k a, On (S k) (X k a))
    (r : ∀ k : Fin n, CountsLike 𝒜 z (p.degreeAt ((k + 1) / n)) (fun a => ⟨ζ, p.thickAt ((k + 1) / n) a, p.sub a⟩) β T (E' k) (E k) (X k) δ) :
    dist ((p.slots n).mix fun k => solJets (c k) (X k) p.sub) (p.valueOver 𝒜 z ζ) ≤ 4 / n + 9 * δ / mass β := by
  obtain ⟨A, C, -, -, ac, a, l⟩ := p.apart
  refine (h.dist_mix_valueOver_le_of_readings 𝒜 (δ := 3 * δ / mass β) hz t.sub (fun k => ?_) fun k Z o => ?_).trans_eq (by ring)
  · refine Label.In.off_of_disjoint (R := C ∩ T) (S := S k ∪ (c k).new ∪ A) (fun V => On.inter (l V) (t.label V)) ?_ ?_
    · exact ((d k).mono_right inter_subset_right).union_left (ac.mono_right inter_subset_left)
    exact solJets_mem _ ⟨On.inl (c k).in_on.1, On.inl (c k).in_on.2⟩ (On.inl (On.inl (c k).on_bot)) (fun b => On.inl (On.inl (x k b))) fun b => On.inr (a b)
  exact (r k).abs_exc_sub_reading_le (c k) h.probe hz (h.le_degreeAt _) (d k) (x k) t.sub o

end SteinbergRankThree.Coordinates.Pattern
