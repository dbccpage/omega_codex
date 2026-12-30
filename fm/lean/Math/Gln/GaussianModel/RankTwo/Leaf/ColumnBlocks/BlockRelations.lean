import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.VanishingGenerators
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.SpanningRelations

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Congruence Rows Column Setting Filter Topology MeasureTheory Finset
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A E : G × Pt → K.Sub Unit}
  {R C : Samp K (G × Pt)} {U V U' V' : Set Lattices.Lat} {t : ℚ} {m : ℕ} {a b h s v D D' β γ δ ε η ζ π Λ : ℝ}

theorem Vanishing.lifts [HasLim E] (k : Vanishing T t U U (R * sampledSystem₂ ⊤ E) s η) (f : Spread T R (sampledSystem₂ ⊤ E) h ε γ π) (p : Based T a R) (q : T.Rebased E v b)
    (l : T.Outer t δ) (pos : 0 < s ∧ 0 ≤ h ∧ 0 ≤ D) (s₁ : s ≤ 1) (γ₁ : 1 ≤ γ) (le : (η + 2 * ε + 2 * (a + b) * δ + (γ - 1) + D * π) * s * v + h ≤ ζ) :
    ∃ R ϱ Λ S, T.Aux R ϱ a Λ S ∧ (∀ z, On Sᶜ (E z)) ∧ T.Lifts E R ϱ Λ U t s (D * s * v) ζ := by
  obtain ⟨⟨A, _, S, o, rfl, J, j, deep, rare⟩, s₀, h₀, D₀⟩ := And.intro f.at pos
  obtain ⟨Y, y, k⟩ := k.at (sample_top_mul o).symm
  have r := p.rebased; have W := (sample_top_mul o ▸ p.mul ⟨E, v, ‹_›, q, rfl⟩).rebased
  rw [← sample_top_mul o] at W
  rw [r.rank_mul, q.rank_eq] at k deep W
  generalize level T T.ρ (sampledSystem₂ ⊤ A).rank = x at *
  have u := r.target T.ρ U; have x₀ := u.pos; have v₀ := (q.target 0 U).pos; have := sub_nonneg.2 γ₁
  replace deep : gap (part T T.ρ U) _ J (ball 1) ≤ _ := (Weight.apply_le (Weight.restrict_le _ _) (fun _ => len_nonneg _ _) (bdd_len _ J (ball 1))).trans deep
  refine exists_aux r o ⟨Y ⊔ J, sup_le y j, ?_⟩
  simp only [twist_ball, add_zero, sup_comm (E _), ← gap_part,
    ← fun g => ultrafilterLimitMean_eq ((tendsto_len (T.S.point T.ρ) A (ball 0) (Y ⊔ J ⊔ ball s) g).min (tendsto_const_nhds (x := D * s * v * x)))]
  have b₁ := bdd_len A (ball 0) (Y ⊔ J ⊔ ball s); have b₂ := bdd_len (fun z => A z ⊔ E z) (ball 0) (Y ⊔ ball s)
  have b₃ := bdd_len (fun z => A z ⊔ E z) J (ball s)
  have tube := (part T T.ρ U).le_add_prob (f := fun z => min (len (ball 0) (Y ⊔ J ⊔ ball s ⊔ sub (A z))) (D * s * v * x)) (c := D * s * v * x)
    (g := fun z => len (ball 0) (Y ⊔ ball s ⊔ sub (A z ⊔ E z)) + len J (ball s ⊔ sub (A z ⊔ E z)) + h * exc ⊤ (A z) + (γ - 1) * s * exc ⊤ (A z ⊔ E z))
    {z | γ * (sampledSystem₂ ⊤ A * sampledSystem₂ ⊤ E).rank z < omitted h J (A z)} (fun z n => (min_le_left ..).trans <| by
      rw [Set.mem_ofPred_eq, not_lt, sample_top_mul o, Samp.rank_sampledSystem] at n
      have a := spans_add_vanishes j (A z ⊔ E z) s₀.le
      have b := len_eq_of_le_left y (J ⊔ ball s ⊔ sub (A z)); have c := len_eq_of_le_left y (J ⊔ ball s ⊔ sub (A z ⊔ E z))
      have d : len Y (J ⊔ ball s ⊔ sub (A z ⊔ E z)) ≤ len Y (J ⊔ ball s ⊔ sub (A z)) := by gcongr; exact le_sup_left
      have e : len (ball 0) (Y ⊔ J ⊔ ball s ⊔ sub (A z ⊔ E z)) ≤ len (ball 0) (Y ⊔ ball s ⊔ sub (A z ⊔ E z)) := by gcongr; exact le_sup_left
      simp only [twist_ball, add_zero, span_ball, ← sup_assoc] at a b c
      linarith only [a, b, c, d, e, len_le_omitted J (A z) h₀ s₀.le, mul_le_mul_of_nonneg_left n s₀.le])
    fun z _ => (min_le_right ..).trans (le_add_of_nonneg_left (by grw [← len_nonneg, ← len_nonneg, ← exc_nonneg, ← exc_nonneg]; simp))
  rw [part_apply] at tube
  simp only [Weight.map_add, Weight.const_mul, u.mean, (W.target ..).mean] at tube
  rw [← gap.eq_1 _ (fun z => A z ⊔ E z), ← gap.eq_1 _ (fun z => A z ⊔ E z)] at tube
  grw [tube, gap_sup_le Y J (ball s), gap_vanishes j s₀ s₁, gap_vanishes j s₀ s₁, W.gap_le l J 1, deep, u.mass, Weight.prob_restrict, Set.inter_subset_right, rare, ← le]
  linarith only [k]

variable {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {𝒜 : ∀ i, Line (τ i) (F i)}
  {𝓛 : ∀ i, Leaf (𝒜 i)} (l : Ultrafilter I) (T : ∀ i, Setting (K i) (𝓛 i)) {X Y : ∀ i, Samp (K i) (G × Pt)}

def Calibrates (X : ∀ i, Samp (K i) (G × Pt)) (v D : ℝ) (U : Set Lattices.Lat) (η : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ i in l, ∀ E [HasLim E], sampledSystem₂ ⊤ E = X i → (T i).HasColumnDegreeAtLeast E v D U η δ

abbrev Spanning := AreSpanned (K := K) l (fun i => level (T i) (T i).ρ) fun i => Based (T i)

variable {l T}

theorem Orders.mul_left (o : Orders l T U V X D a η) (h : ∀ᶠ i in l, Based (T i) β (X i) ∧ Based (T i) b (Y i)) (D₀ : 0 < D) : Orders l T U V (Y * X) D a η :=
  (o.and eventually_mem_nhdsWithin).mono fun δ ⟨o, (_ : 0 < δ)⟩ => (o.and h).mono fun _ ⟨o, p, q⟩ t l =>
    (o t l).imp fun R ⟨r, k⟩ => ⟨r, mul_left_comm R .. ▸ k.mul_left (r.mul p) q⟩

theorem AreBlocks.separates (h : Blocks l T X U D D' Λ η ζ) (u : volume.real U < 1) (a₀ : 0 < a) (b₀ : 0 < b) : Orders l T U Uᶜ 1 b a a := by
  obtain ⟨c, h⟩ := h.counts
  have H₀ : 0 < a / 2 / (1 - volume.real U) := div_pos (half_pos a₀) (sub_pos.2 u)
  filter_upwards [eventually_mem_nhdsWithin, eventually_le (· ^ 2) (a / 2), eventually_le (b * ·) _ (by simpa only [mul_zero] using H₀),
    eventually_le (fun δ => δ + 2 * a * b * δ / (a / 2 / (1 - volume.real U))) (a * b)] with δ (δ₀ : 0 < δ) δ₁ δ₂ δ₃
  filter_upwards [h _ (half_pos a₀) 1 one_pos ∅ (by simp) _ (pow_pos δ₀ 2)] with i ⟨_, R, _, _, _, r, s, _⟩ t o
  replace r := r.mono (b := a) (by grw [measureReal_le_one]; linarith)
  obtain ⟨A, x, _, k, rfl⟩ := id r
  obtain ⟨M, -, m, e⟩ := (s U (by simp)).exponent k
  refine ⟨_, r, A, ‹_›, (mul_one _).symm, M, m, ?_⟩
  generalize a / 2 / (1 - volume.real U) = H at *
  have x₀ := (k.target 0 U).pos
  grw [Pi.one_apply, mul_one, k.rank_eq, gap_vanishes m (mul_pos b₀ δ₀) δ₂, k.gap_le o M H, gap_mono (le_refl (ball 0)) (sup_le_sup_left (ball_le_ball δ₂) M), mul_add,
    mul_le_of_le_one_left (gap_nonneg _ A M (ball H)) (div_le_one_of_le₀ δ₂ H₀.le), ← add_assoc, e, ← mul_assoc a, ← δ₃]
  apply le_of_eq; ring

theorem Orders.glue (o : Orders l T U U X D a a) (o' : Orders l T Uᶜ Uᶜ X D a a) (s : Orders l T U Uᶜ 1 D a a) (s' : Orders l T Uᶜ Uᶜᶜ 1 D a a)
    (h : ∀ᶠ i in l, Based (T i) β (X i)) (D₀ : 0 < D) : Orders l T .univ .univ X D (4 * a) (4 * a) := by
  filter_upwards [o, o', s, s', eventually_mem_nhdsWithin] with δ o o' s s' (δ₀ : 0 < δ)
  filter_upwards [o, o', s, s', h] with i o o' s s' x t l
  obtain ⟨⟨R, r, o⟩, ⟨R', r', o'⟩, ⟨Q, q, s⟩, Q', q', s'⟩ := And.intro (o t l) (And.intro (o' t l) (And.intro (s t l) (s' t l)))
  rw [Pi.one_apply, mul_one] at s s'
  have k := (o.mul s (r.mul x) q).mul_left ((r.mul x).mul q) (r'.mul q')
  have k' := (o'.mul s' (r'.mul x) q').mul_left ((r'.mul x).mul q') (r.mul q)
  rw [Set.union_compl_self] at k k'
  rw [show R' * Q' * (R * X i * Q) = R * Q * (R' * X i * Q') by ac_rfl] at k
  exact ⟨_, ((r.mul q).mul (r'.mul q')).mono, by convert k.sup k' using 1; exacts [by simp, by ac_rfl, by ring]⟩

theorem eventually_calibrates (η₀ : 0 < η) (D₀ : 0 < D) (m₀ : 0 < m) : ∀ᶠ ζ in 𝓝[>] 0, ∀ ⦃X v β⦄, Orders l T U U (X ^ m) D (η / 2) (η / 2) → Spanning l T X ζ →
    (∀ᶠ i in l, Based (T i) β (X i) ∧ level (T i) (T i).ρ (X i ^ m).rank = v) → Calibrates l T (X ^ m) v D U η := by
  obtain ⟨γ, (γ₀ : 0 < γ), γ₁⟩ := (eventually_mem_nhdsWithin.and (eventually_le (fun γ => (1 + γ) ^ m - 1) (η / 8))).exists
  filter_upwards [eventually_le (m * ·) (η / 2), eventually_le (fun ζ => 2 * (m * ζ) + D * (m * (3 * ζ / γ))) (η / 8)] with ζ ζ₁ ζ₂ X v β o s x
  have v₀ : 0 < v := by obtain ⟨i, p, rfl⟩ := x.exists; obtain ⟨_, _, _, r, e⟩ := p.pow m₀; rw [← e, r.rank_eq]; exact (r.target 0 U).pos
  filter_upwards [o, eventually_mem_nhdsWithin, eventually_le (D * ·) 1, eventually_le (2 * (η + m * β) * ·) (η / 8),
    eventually_le (fun δ => η / 8 * (D * δ) * v) 2⁻¹] with δ o (δ₀ : 0 < δ) δ₁ δ₂ δ₃
  have h₀ : 0 < η / 8 * (D * δ) * v := by positivity
  filter_upwards [o, x, s _ ⟨h₀, by linarith⟩] with i o ⟨x, rank⟩ ⟨Q, q, s⟩ E _ (e : _ = X i ^ m) t l
  obtain ⟨R, r, k⟩ := o t l
  have f := ((s.spread q x h₀ δ₃ γ₀).pow (q.mul x) m₀).mul (.one r) ((q.pow m₀).mul (x.pow m₀)) (by rwa [mul_one])
  have k := k.mul_left (r.mul (x.pow m₀)) (q.pow m₀)
  simp only [mul_one, add_zero, Pi.pow_apply, ← e, ← mul_assoc (Q ^ m)] at f k rank
  exact k.lifts f ((q.pow m₀).mul r).mono (rank ▸ (e ▸ x.pow m₀).rebased) l ⟨by positivity, h₀.le, D₀.le⟩ δ₁ (one_le_pow₀ (by linarith))
    (by linarith only [mul_le_mul_of_nonneg_right (add_le_add γ₁ (add_le_add ζ₂ δ₂)) (show 0 ≤ D * δ * v by positivity)])

theorem Orders.mono (o : Orders l T U V X D a ε) (D₀ : 0 < D) (p : a ≤ b := by linarith) (q : ε ≤ η := by linarith) : Orders l T U V X D b η :=
  (o.and eventually_mem_nhdsWithin).mono fun δ ⟨o, (_ : 0 < δ)⟩ => o.mono fun _ o t l => (o t l).imp fun _ ⟨r, k⟩ => ⟨r.mono p, k.mono q⟩

variable (w : Grows l T) (mU : MeasurableSet U) (u : volume.real U ∈ Set.Ioo 0 1) (η₀ : 0 < η)
include w mU u η₀

theorem Grows.plain : ∃ m > 0, ∀ D > 0, ∀ᶠ ζ in 𝓝[>] 0, ∀ ⦃X Y v β⦄, Blocks l T X U D D 1 ζ ζ → Blocks l T X Uᶜ D D 1 ζ ζ → Spanning l T (Y * X ^ m) ζ →
    (∀ᶠ i in l, Based (T i) β (Y i) ∧ level (T i) (T i).ρ (Y i * X i ^ m).rank = v) → Calibrates l T (Y * X ^ m) v ((m : ℕ) * D) .univ η := by
  obtain ⟨α, α₀, α₁, α₂⟩ : ∃ α > 0, α ≤ 2⁻¹ ∧ α ≤ η / 40 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  have u' : volume.real Uᶜ ∈ Set.Ioo 0 1 := by simpa [measureReal_compl mU] using u.symm
  obtain ⟨⟨n, o⟩, n', o'⟩ := And.intro (w.orders mU u α₀ α₁ one_pos) (w.orders mU.compl u' α₀ α₁ one_pos)
  obtain ⟨m, m₀, p, p'⟩ : ∃ m > 0, n < m ∧ n' < m := ⟨n + n' + 1, by omega⟩
  refine ⟨m, m₀, fun D D₀ => ?_⟩
  have D₁ : 0 < m * D := by positivity
  have a₀ : 0 < η / 8 := by positivity
  filter_upwards [eventually_calibrates (l := l) (T := T) (U := .univ) η₀ D₁ one_pos, eventually_mem_nhdsWithin, eventually_le (60 * ·) (α ^ 2 * D),
    eventually_le (5 * ·) (α ^ 2), eventually_le (m * ·) (η / 8)] with ζ c (ζ₀ : 0 < ζ) ζ₁ ζ₂ ζ₃ X Y v β b b' s r
  have x := (b.degree.and r).mono fun _ h => And.intro (h.1.pow m₀) h.2.1
  simp only [pow_one] at c
  exact c ((Orders.glue (((o m p D₀ D₀.le ζ₂ ζ₀.le ζ₁ b).mul_left x D₁).mono (b := η / 8) D₁) (((o' m p' D₀ D₀.le ζ₂ ζ₀.le ζ₁ b').mul_left x D₁).mono D₁)
    (b.separates u.2 a₀ D₁) (b'.separates u'.2 a₀ D₁) (x.mono fun _ h => h.2.mul h.1) D₁).mono D₁) s ((x.and r).mono fun _ h => ⟨h.1.2.mul h.1.1, h.2.2⟩)

end RankTwoForms.Leaf.Near
