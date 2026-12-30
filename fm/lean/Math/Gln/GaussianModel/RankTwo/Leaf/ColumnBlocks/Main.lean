import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Limits.Main
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.BlockRelations
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.Main

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent ValuedField Filter Topology MeasureTheory Congruence Column Count
open Lattices hiding move Lat

theorem exists_splits : ∃ U, Splits U := by
  obtain ⟨x, n⟩ := Angle.coe_surjective.exists.1 (volume.ae_ne (0 : Angle)).exists
  replace n : ((1 : G) : Lattices.Lat) ≠ (slide x : G) := fun e =>
    n (Angle.coe_eq_zero_iff.2 (slide_mem_iff.1 (by simpa using QuotientGroup.eq.1 e)))
  obtain ⟨U, V, u, v, a, b, d⟩ := t2_separation n
  have pos {U : Set Lattices.Lat} (u : IsOpen U) (n : U.Nonempty) : 0 < volume.real U := ENNReal.toReal_pos (u.measure_ne_zero _ n) (measure_ne_top _ _)
  exact ⟨U, u.measurableSet, pos u ⟨_, a⟩, by
    linarith [pos v ⟨_, b⟩, measureReal_union (μ := volume) d v.measurableSet, measureReal_le_one (μ := volume) (s := U ∪ V)]⟩

theorem eventually_le_card {D : ℝ} (d : 0 < D) (c : ℝ) (ω) : ∀ᶠ p in late, c ≤ 2 ^ (turned ω p 0 D).card :=
  eventually_curry_iff.2 <| (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
    (tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop d))).eventually_ge_atTop c).mono fun _ h =>
      .of_forall fun _ => by simpa [turned, div_eq_mul_inv] using h

theorem nsmul_turned_le (ω p) (m : ℕ) (D : ℝ) : m • turned ω p 0 D ≤ turned ω p 0 (m * D) := by
  simp only [turned, zero_div, Nat.floor_zero, Multiset.replicate_zero, zero_add, Multiset.nsmul_replicate, Multiset.replicate_le_replicate]
  obtain h | h := le_total (D / p.1) 0
  · simp [Nat.floor_of_nonpos h]
  · exact Nat.le_floor (by push_cast; grw [Nat.floor_le h, mul_div_assoc])

variable {τ τ' : Scale} {L E Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor E] {𝒜 : Leaf.Line τ' E} {𝓛 : Leaf 𝒜} {F : Far W}
  {Y : Coordinate W} {Φ : Frame W (.N τ)} (𝒯 : Leaves F Y.toRules Φ 𝓛) [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {R : S.Realises Y}
  {f : SitedFieldEmbedding S.const.lin F.K} {s : Multiset Member} {U : Set Lattices.Lat} {b D η n₂ : ℝ}

theorem product_add (s t) : product 𝒯 (s + t) = product 𝒯 s * product 𝒯 t := by ext; simp [product]
theorem product_nsmul (m : ℕ) (s) : product 𝒯 (m • s) = product 𝒯 s ^ m := by ext; simp [product, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem rank_of_iso {i X} (h : (product 𝒯 s i).Iso X) : level (𝒯.T i) (𝒯.T i).ρ X.rank = 1 / 2 ^ s.card := by
  obtain ⟨C, c, e⟩ := exists_sized 𝒯 s i
  rw [← h.rank_eq, ← e, c.rebased.rank_eq, one_div_pow]

theorem Rebases.iso {K : Lin} [Tensor K] [ValuedField K] {P : Type} {X Z : Samp K P} (h : Rebases X Z) : X.Iso Z := by
  obtain ⟨A, _, Λ, β, w, rfl, rfl⟩ := h
  have := β.iso.symm
  rw [core_eq_bot w.1, show span Λ = ⊤ by simpa using w.2.span_le] at this
  simpa using Samp.iso_sampled_relImage this A

theorem grows : Grows F.𝒰 𝒯.T := ⟨(𝒯.primes 1 1).tendsto_p, 𝒯.tendsto_κ⟩

theorem Calibrates.isColumn {X v} (h : Calibrates F.𝒰 𝒯.T X (1 / 2 ^ (v : ℕ)) D U η) (n₁ : ℝ) (n : 0 < n₂) (d : 0 < D) (l : D / n₂ ≤ 2 ^ v)
    (k : ∀ i, Based (𝒯.T i) b (X i)) (r : ∀ i, level (𝒯.T i) (𝒯.T i).ρ (X i).rank = 1 / 2 ^ v) :
    ∃ C, (𝒯.primes n₁ n₂).IsColumn C U η ∧ C.degree = D / n₂ ∧ C.rank = 1 / 2 ^ v ∧ ∀ i, sampledSystem₂ ⊤ (C.kernel i) = X i := by
  choose I _ _ _ e using id k
  refine ⟨⟨I, 1 / 2 ^ v, D / n₂, by positivity, by positivity, by rwa [mul_one_div, div_le_one (by positivity)]⟩, ⟨⟨b, .of_forall fun i => ?_⟩, ?_⟩, rfl, rfl, e⟩
  · have := (e i ▸ k i).rebased
    rwa [e, r] at this
  · rw [mul_div_cancel₀ _ n.ne']
    exact Eventually.mono h fun _ h => h.mono fun i h => h _ (e i)

namespace HasColumnBlocks
variable (h : HasColumnBlocks (F.sample R f) F.w F.plane)
include h

theorem isColumn (ω) (n₁ : ℝ) (n : 0 < n₂) (d : 0 < D) (e : 0 < η) : ∀ᶠ p in late, ∃ C, (𝒯.primes n₁ n₂).IsColumn C .univ η ∧ C.degree = D / n₂ ∧
    C.rank = 1 / 2 ^ (blocksOf p 0 D).card ∧ ∀ i, sampledSystem₂ ⊤ (C.kernel i) = product 𝒯 ((blocksOf p 0 D).map (·.turn ω)) i := by
  simp only [show ∀ p, (blocksOf p 0 D).card = (turned ω p 0 D).card by simp [turned_eq], ← turned_eq]
  have h := h.supplies 𝒯
  obtain ⟨U, u, v⟩ := exists_splits
  obtain ⟨m, pos, k⟩ := (grows 𝒯).plain u ⟨v, ‹_›⟩ e
  obtain ⟨D, d', rfl⟩ : ∃ D' > 0, m * D' = D := ⟨D / m, by positivity, by field_simp⟩
  obtain ⟨ζ, k, z⟩ := ((k D d').and self_mem_nhdsWithin).exists
  filter_upwards [h.plain ω u ⟨v, ‹_›⟩ D d' ζ z, h.plain ω u.compl (by simp [probReal_compl_eq_one_sub u, *]) D d' ζ z, h.spanned ω _ d ζ z,
    eventually_le_card d (m * D / n₂) ω] with p a a' spans card
  obtain ⟨t, E⟩ := le_iff_exists_add'.1 (nsmul_turned_le ω p m D)
  have r (i) := rank_of_iso 𝒯 (.refl (product 𝒯 (turned ω p 0 (m * D)) i))
  refine Calibrates.isColumn 𝒯 ?_ n₁ n d card (based_product 𝒯 · le_rfl) r
  replace E := congr(product 𝒯 $E)
  rw [product_add, product_nsmul] at E
  rw [E] at spans r ⊢
  exact k a a' spans (.of_forall fun i => ⟨based_product 𝒯 i le_rfl, r i⟩)

theorem exists_cell (n₁ : ℝ) (n : 0 < n₂) (u : Splits U) (d : 0 < D) (e : 0 < η) : ∃ C s, (𝒯.primes n₁ n₂).IsColumn C U η ∧ C.degree = D / n₂ ∧
    C.rank = 1 / 2 ^ Multiset.card s ∧ (∀ i, (product 𝒯 s i).Iso (sampledSystem₂ ⊤ (C.kernel i))) ∧ Member.degree s 1 ≤ D * volume.real U + η := by
  have h := h.supplies 𝒯
  suffices ∃ s X b, Calibrates F.𝒰 𝒯.T X (1 / 2 ^ Multiset.card s) D U η ∧ D / n₂ ≤ 2 ^ s.card ∧ (∀ i, Based (𝒯.T i) b (X i)) ∧
      (∀ i, (product 𝒯 s i).Iso (X i)) ∧ Member.degree s 1 ≤ D * volume.real U + η by
    obtain ⟨s, X, b, c, l, k, iso, deg⟩ := this
    obtain ⟨C, c, a, r, E⟩ := c.isColumn 𝒯 n₁ n d l k fun i => rank_of_iso 𝒯 (iso i)
    exact ⟨C, s, c, a, r, fun i => E i ▸ iso i, deg⟩
  obtain ⟨α, α₀, α₁, α₂⟩ : ∃ α > 0, α ≤ 2⁻¹ ∧ α ≤ η / 10 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨Λ, pos, k⟩ := h.cell u.measurable ⟨u.pos, u.lt⟩ (α ^ 2 / 5) (by positivity)
  obtain ⟨m₀, o⟩ := (grows 𝒯).orders u.measurable ⟨u.pos, u.lt⟩ α₀ α₁ pos
  obtain ⟨m, big, card⟩ := ((eventually_gt_atTop m₀).and ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (D / n₂))).exists
  have pos := m₀.zero_le.trans_lt big
  obtain ⟨D, d', rfl⟩ : ∃ D' > 0, m * D' = D := ⟨D / m, by positivity, by field_simp⟩
  have cal {m} := eventually_calibrates (l := F.𝒰) (T := 𝒯.T) (U := U) (m := m) e d
  obtain ⟨ζ, ⟨c, c'⟩, (z : 0 < ζ), z₁, z₂⟩ := (((cal pos).and (cal one_pos)).and <| eventually_mem_nhdsWithin.and <|
    (eventually_le (60 * ·) (α ^ 2 * D)).and (eventually_le (m * ·) (η / 2))).exists
  obtain ⟨X, s, deg, r, block, spans⟩ := k D d' ζ z
  replace o : Orders _ _ _ _ _ _ (η / 2) (η / 2) := (o m big d' le_rfl (by linarith) z.le z₁ block).mono d
  obtain rfl | ne := eq_or_ne s 0
  ·
    obtain rfl : X = 1 := funext fun i => by
      obtain ⟨N, R, g, E⟩ := Samp.iso_iff.1 (show (sampledSystem₂ ⊤ fun _ => ⊥).Iso _ from (r i).iso)
      rw [← E, g.relImage_kernel, eq_of_le_of_rk_le (le_top (a := N)) (by simpa using g.rk_sub.le)]; rfl
    have : late.NeBot := frequently_true_iff_neBot _ |>.1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
    obtain ⟨p, spans, card, deg⟩ := ((h.spanned 0 η e ζ z).and ((eventually_le_card e (m * D / n₂) 0).and (eventually_degree_le e.le 0))).exists
    have o := o.mul_left (Y := product 𝒯 (turned 0 p 0 η)) (.of_forall fun i => ⟨(based_of_rebases 𝒯 (r i) le_rfl).pow pos, based_product 𝒯 i deg⟩) d
    rw [one_pow, mul_one, ← pow_one (product 𝒯 _)] at o
    exact ⟨_, _, _, pow_one (product 𝒯 _) ▸ c' o spans (.of_forall fun i => ⟨based_product 𝒯 i deg, rank_of_iso 𝒯 (by rw [pow_one])⟩), card,
      (based_product 𝒯 · deg), fun _ => .refl _, by linarith [mul_pos d u.pos]⟩
  have iso (i) : (product 𝒯 (m • s) i).Iso (X i ^ m) := by rw [product_nsmul]; exact (r i).iso.pow m
  refine ⟨m • s, _, _, c o spans (block.degree.and (.of_forall fun i => rank_of_iso 𝒯 (iso i))), card.trans (pow_le_pow_right₀ one_le_two ?_),
    fun i => (based_of_rebases 𝒯 (r i) le_rfl).pow pos, iso, ?_⟩
  · simpa using Nat.le_mul_of_pos_right m (Multiset.card_pos.2 ne)
  · rw [Member.degree, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul, ← Member.degree]
    grw [deg]; linarith

end HasColumnBlocks
end RankTwoForms.Leaf.Near
