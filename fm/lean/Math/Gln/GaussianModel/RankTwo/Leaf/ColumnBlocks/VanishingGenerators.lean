import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Flags

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Congruence Rows Column Setting Filter Topology MeasureTheory Finset
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A E : G × Pt → K.Sub Unit}
  {X Y R : Samp K (G × Pt)} {U V U' V' : Set Lattices.Lat} {φ : G × Pt → ℝ} {k : ℕ} {t : ℚ} {a b d e h n s x D D' H α δ ε η ζ : ℝ}

variable (T t) in
def Vanishing (U V : Set Lattices.Lat) (X : Samp K (G × Pt)) (s η : ℝ) : Prop := ∃ (A : _) (_ : HasLim A), sampledSystem₂ ⊤ A = X ∧ ∃ Y ≤ ball 0,
  gap (part T T.ρ U) A (ball 0) (Y ⊔ ball s) + gap (part T t V) A Y (ball s) ≤ η * s * level T T.ρ X.rank

theorem gap_union_le (T : Setting K 𝓛) (t U V A) (L M : K.Mod Unit) (v : L ≲ M := by within) :
    gap (part T t (U ∪ V)) A L M ≤ gap (part T t U) A L M + gap (part T t V) A L M := by
  have := bdd_len A L M
  simp only [gap, Weight.restrict_apply, ← Weight.map_add]
  exact Weight.mono _ (fun z => by grind [Set.indicator, len_nonneg]) (this.indicator _) ((this.indicator _).add (this.indicator _))

namespace Vanishing

theorem empty (h : Based T b X) : Vanishing T t U ∅ X s 0 :=
  have ⟨A, _, i, _, e⟩ := h
  ⟨A, i, e, ball 0, le_rfl, by rw [gap_of_le le_sup_left]; simp [gap, part]⟩

theorem mono (h : Vanishing T t U V X s ε) (l : ε ≤ η := by linarith) (s₀ : 0 ≤ s := by positivity) : Vanishing T t U V X s η :=
  have ⟨A, i, e, Y, y, h⟩ := h
  ⟨A, i, e, Y, y, h.trans (mul_le_mul_of_nonneg_right (by gcongr) (Weight.nonneg _ X.rank_nonneg))⟩

theorem «at» [HasLim A] (h : Vanishing T t U V X s η) (e : sampledSystem₂ ⊤ A = X) : ∃ Y ≤ ball 0,
    gap (part T T.ρ U) A (ball 0) (Y ⊔ ball s) + gap (part T t V) A Y (ball s) ≤ η * s * level T T.ρ X.rank := by
  obtain ⟨E, _, f, Y, y, h⟩ := h
  obtain ⟨g, rfl⟩ := exists_perm_of_eq (f.trans e.symm)
  rw [← gap_move g, ← gap_move g Y] at h
  exact ⟨move g Y, by simpa, by simpa only [Hom.map_sup, move_ball] using h⟩

theorem sup (h : Vanishing T t U V X s ε) (k : Vanishing T t U' V X s η) : Vanishing T t (U ∪ U') V X s (ε + η) := by
  obtain ⟨A, _, e, Y, y, h⟩ := h
  obtain ⟨Z, z, k⟩ := k.at e
  refine ⟨A, ‹_›, e, Y ⊔ Z, sup_le y z, ?_⟩
  have a : gap (part T T.ρ U) A (ball 0) (Y ⊔ Z ⊔ ball s) ≤ gap _ A (ball 0) (Y ⊔ ball s) := gap_mono le_rfl (by order)
  have b : gap (part T T.ρ U') A (ball 0) (Y ⊔ Z ⊔ ball s) ≤ gap _ A (ball 0) (Z ⊔ ball s) := gap_mono le_rfl (by order)
  linarith [gap_union_le T T.ρ U U' A (ball 0) (Y ⊔ Z ⊔ ball s), gap_sup_le (w := part T t V) (A := A) Y Z (ball s)]

theorem mul (h : Vanishing T t U V X s ε) (k : Vanishing T t U V' Y s η) (p : Based T a X) (q : Based T b Y) (s₀ : 0 ≤ s := by positivity) :
    Vanishing T t U (V ∪ V') (X * Y) s (ε + η) := by
  obtain ⟨⟨A, _, rfl, M, m, h⟩, E, _, rfl, N, n, k⟩ := And.intro h k
  obtain ⟨g, S, -, o, l, o', l', e⟩ := exists_apart A E (fun _ : Unit => M) fun _ => N
  rw [← gap_move g, ← gap_move g N] at k
  simp only [Hom.map_sup, move_ball] at k
  specialize l (); specialize l' (); rw [← move_le_ball (g := g)] at n
  generalize move g N = N at *
  have i : M * N ≤ ball 0 := by simpa using mul_le_ball m n
  have mul t U := (q.rebased.target t U).copy g
  have a := (mul T.ρ U).gap_mul o' o (p.rebased.target ..) (ball 0) (M ⊔ ball s) (ball 0) (N ⊔ ball s)
  have b := (mul t V).gap_mul o' o (p.rebased.target ..) M (ball s) N (ball 0)
  have c := (mul t V').gap_mul o' o (p.rebased.target ..) M (ball 0) N (ball s)
  simp only [ball_mul_eq, twist_ball, add_zero, zero_add, gap_of_le m, gap_of_le n] at a b c
  replace a := a.trans' (gap_mono le_rfl (sup_mul_sup_le l l' m n s₀) ⟨s + s, by simpa using ball_le_mul (I := M ⊔ ball s) (J := N ⊔ ball s) le_sup_right le_sup_right⟩)
  refine ⟨_, inferInstance, e, _, i, ?_⟩
  grw [gap_union_le T t V V' _ (M * N) (ball s), a, b, c, p.rebased.rank_mul]
  linarith only [mul_le_mul_of_nonneg_left h (mul 0 U).pos.le, mul_le_mul_of_nonneg_left k (p.rebased.target 0 U).pos.le]

theorem mul_left (h : Vanishing T t U V X s ε) (p : Based T a X) (q : Based T b Y) (s₀ : 0 ≤ s := by positivity) : Vanishing T t U V (Y * X) s ε := by
  simpa using (empty q).mul h q p

end Vanishing

theorem len_add_val_le {L : K.Mod Unit} (w : L ≲ ball 0) (l : s ≤ e) (a) : len L (ball s ⊔ sub a) + (e - s) * val s L a ≤ len L (ball e ⊔ sub a) := by
  obtain ⟨r, w⟩ := w
  have := (len_sub_len (s := s + max r (-s)) (t := e + max r (-s)) ((twist_le_twist (le_max_left r (-s)) le_rfl).trans w) (by grind) (by simpa) a).1
  have v : val (s + max r (-s)) (twist (max r (-s)) L) a = val s L a := by rw [val, ← twist_sub (max r (-s)) a, ← Hom.map_sup, lead_twist]; simp
  have b : L ≲ ball 0 := ⟨r, w⟩
  rw [v, len_twist_left _ L (ball (s + _) ⊔ sub a), len_twist_left _ L (ball (e + _) ⊔ sub a)] at this
  simp at this; linarith

theorem HasFlag.witness {w} (f : HasFlag w A k e h ε φ) (u : Target w A x) (e₀ : 0 ≤ e) (h₀ : 0 ≤ h) :
    ∃ L ≥ ball 0, L ≲ ball 0 ∧ gap w A L (ball 0) ≤ k * (ε + h * x) ∧ ∀ z, e * φ z ≤ len L (ball 0 ⊔ sub (A z)) := by
  obtain ⟨Y, anti, y, -, v, rfl⟩ := f
  have b (l) : Y l ≤ ball 0 := y ▸ anti l.zero_le
  suffices ∃ L ≥ ball 0, L ≲ ball 0 ∧ gap w A L (ball 0) ≤ k * (ε + h * x) ∧ ∀ M ≥ L, M ≲ ball 0 → ∀ a,
      len M (ball (-(k * e)) ⊔ sub a) + e * ∑ l ∈ range k, val h (Y (l + 1)) a ≤ len M (ball 0 ⊔ sub a) from
    this.imp fun L ⟨a, b, c, d⟩ => ⟨a, b, c, fun z => (le_add_of_nonneg_left (len_nonneg _ _)).trans (d L le_rfl b _)⟩
  induction k with
  | zero => exact ⟨ball 0, le_rfl, .rfl, by simp⟩
  | succ k ih =>
    obtain ⟨L, l, w', g, ih⟩ := ih
    have := b (k + 1)
    refine ⟨L ⊔ twist (-h - (k + 1 : ℕ) * e) (Y (k + 1)), le_sup_of_le_left l, by within, ?_, fun M m v a => ?_⟩
    · have t := gap_triangle w A (twist (-h - (k + 1 : ℕ) * e) (Y (k + 1))) (twist (-h - (k + 1 : ℕ) * e) (ball ((k + 1 : ℕ) * e))) (ball 0)
      grw [gap_twist _ (Y (k + 1)) (ball _), v, twist_ball, sub_add_cancel, u.ball_le (neg_nonpos.2 h₀)] at t
      grw [gap_sup_le L _ (ball 0) (by within), g, t]; push_cast; linarith
    have p := len_add_val_le v (show -((k + 1 : ℕ) * e) ≤ -(k * e) by gcongr; simp) a
    have q : val h (Y (k + 1)) a ≤ val (-((k + 1 : ℕ) * e)) M a := (val_mono le_rfl (le_sup_right.trans m) a).trans_eq' <| by
      rw [val, ← twist_sub (-h - (k + 1 : ℕ) * e) a, ← Hom.map_sup, lead_twist]; congr 2; ring
    rw [sum_range_succ]; push_cast at p q ⊢
    nlinarith [ih M (le_sup_left.trans m) v a]

theorem HasFlag.ceiling [HasLim A] {H' : ℝ} (f : HasFlag (part T t U) A k e h ε φ) (r : T.Rebased A x n) (eq : sampledSystem₂ ⊤ A = R * X) (bR : Based T a R) (bX : Based T b X)
    (bY : Based T a Y) (l : T.Outer t δ) (m : T.Mixed U δ) (pos : 0 ≤ e ∧ 0 ≤ h ∧ 0 ≤ H ∧ 0 ≤ H' ∧ 0 ≤ a ∧ 0 ≤ b)
    (s : HasSection (level T T.ρ) (Y * X) (quadric T ⁻¹' U) H a) (s' : HasSection (level T T.ρ) (Y * X) (quadric T ⁻¹' Uᶜ) H' a) :
    (part T T.ρ U fun z => (e * φ z - H * (1 - volume.real U) * δ * x)⁺) ≤ k * (ε + h * x) +
      (a + b + a - (H + H') * volume.real U * (1 - volume.real U) + 8 * a + (24 * (a + b + a) + 2 * (H + H')) * δ) * δ * x := by
  obtain ⟨e₀, h₀, H₀, H₀', a₀, b₀⟩ := pos
  obtain ⟨L, l₀, w, outer, tube⟩ := f.witness (r.target t U) e₀ h₀
  obtain ⟨E, y, _, v, rfl⟩ := id bY
  obtain ⟨g, S, -, o, i, o', -, e⟩ := exists_apart A E (fun _ : Unit => L) fun _ => L
  replace e : _ = sampledSystem₂ ⊤ E * X * R := e.trans (by rw [eq]; ac_rfl)
  have rank : level T T.ρ (sampledSystem₂ ⊤ E * X * R).rank = y * x := by rw [mul_assoc, v.rank_mul, mul_comm X, ← eq, r.rank_eq]
  have W := (e ▸ (bY.mul bX).mul bR).rebased
  rw [e, rank] at W
  obtain ⟨M, p⟩ := s.exists_mul (bY.mul bX) bR e
  obtain ⟨M', q⟩ := s'.exists_mul (bY.mul bX) bR e
  have c := Near.ceiling W l m H₀ H₀' (by positivity) (rank ▸ p) (rank ▸ q) l₀ w
  have u t := (v.target t U).copy g
  have y₀ := (u 0).pos; have b := bdd_len A L (ball 0); have := f.bdd
  grw [(u t).gap_sup o' o (i ()) (lies_ball _ 0), outer] at c
  simp only [fun z => len_factor (i ()) (lies_ball _ 0) (o z) (o' z)] at c
  have k := (part T T.ρ U).mono (f := fun z => y * (len L (ball 0 ⊔ sub (A z)) - H * (1 - volume.real U) * δ * x)⁺)
    (g := fun z => (exc ⊤ (perm g (E z)) * len L (ball 0 ⊔ sub (A z)) - H * (1 - volume.real U) * δ * (y * x))⁺ + |exc ⊤ (perm g (E z)) - y| * len L (ball 0))
    fun z => by
      have := len_nonneg L (ball 0); have := len_nonneg L (ball 0 ⊔ sub (A z))
      rw [posPart_def, mul_max_of_nonneg _ _ y₀.le, mul_zero]
      exact sup_le (by grw [← le_posPart, ← len_mono_right L (le_sup_left (a := ball 0) (b := sub (A z))), ← neg_le_abs]; linarith) (by positivity)
  rw [Weight.const_mul, Weight.map_add, Weight.mul_const, (u _).abs] at k
  exact (Weight.mono _ fun z => posPart_mono (sub_le_sub_right (tube z) _)).trans (le_of_mul_le_mul_left (by linarith only [k, c]) y₀)

theorem HasFlag.vanishing [HasLim A] {M : ℝ} {m : ℕ} (f : HasFlag (part T t U) A k e h (ε * x) φ) (r : T.Rebased A x n)
    (pos : 0 < e ∧ 0 ≤ h ∧ 0 ≤ ε ∧ 0 < M ∧ 0 < α ∧ 0 < m) (α₁ : α ≤ 2⁻¹) (le : M ≤ k) (low : (part T T.ρ U fun z => (M * x - φ z)⁺) ≤ α ^ 2 * M * x)
    (big : Real.exp (-(α ^ 3 * M / k)) ^ m ≤ α) (small : (2 * k + 2) ^ m * ε + m * h ≤ α * (m * M * e)) :
    Vanishing T t U U (sampledSystem₂ ⊤ A ^ m) (m * M * e) (5 * α) := by
  obtain ⟨e₀, h₀, ε₀, M₀, α₀, m₀⟩ := pos
  have k₀ := M₀.trans_le le; have u := r.target T.ρ U; have x₀ := u.pos; have := f.bdd
  have β₀ : 0 ≤ 1 - α := by linarith
  obtain ⟨E, _, eq, -, p⟩ := f.pow (θ := α / k) (r.target t U) ε₀ e₀.le (by positivity) (by field_simp; linarith) h₀ m
  obtain ⟨Z, z, outer, tube⟩ := p (m * ((1 - 2 * α) * M))
  rw [div_mul_cancel₀ _ k₀.ne'] at tube
  have v := (eq ▸ Based.pow ⟨A, x, ‹_›, r, rfl⟩ m₀).rebased.target T.ρ U
  rw [eq, r.rank_pow] at v
  have θ₁ : α / k * (1 - α) * ((1 - α) * M) ≤ 1 := by grw [le]; field_simp; nlinarith
  have mean := u.mean_le (ε := α) (γ := α * M) (by fun_prop) f.bdd (by positivity) (by positivity) (by positivity) θ₁
    (fun z => by grw [(f.mem z).2]; field_simp; nlinarith [mul_nonneg (show 0 ≤ 1 - α * (1 - α) by nlinarith) (exc_nonneg ⊤ (A z))])
    (fun z => by rw [omitted_eq, ← Samp.rank_sampledSystem, eq]; simp) tube <| by
      refine (Weight.mono _ (g := fun z => (M * x - φ z)⁺ + M * |exc ⊤ (A z) - x|) fun z =>
        sup_le (by grw [← le_posPart, ← le_abs_self]; linarith) (by positivity)).trans ?_
      rw [Weight.map_add, Weight.const_mul, u.abs]; linarith
  have := sub_nonneg.2 θ₁
  grw [Real.one_sub_le_exp_neg (α / k * (1 - α) * ((1 - α) * M)), show Real.exp _ * Real.exp _ ^ m ≤ α from
    big.trans_eq' (by simp only [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf)] at mean
  refine ⟨E, ‹_›, eq, twist (2 * α * (m * M * e)) Z, (twist_le _ (by positivity)).trans z, ?_⟩
  have s₀ : 0 < m * M * e := by positivity
  rw [show m * ((1 - 2 * α) * M) * e = (1 - 2 * α) * (m * M * e) by ring] at outer
  generalize m * M * e = s at *
  rw [← gap_twist (2 * α * s) Z (ball _), twist_ball, ← add_mul, add_sub_cancel, one_mul] at outer
  have q z : omitted (m * h + 2 * α * s) (twist (2 * α * s) Z) (E z) = omitted (m * h) Z (E z) := by
    rw [omitted, ← twist_sub (2 * α * s), ← Hom.map_sup, lead_twist]; simp
  have g := (part T T.ρ U).mono (fun z => len_le_omitted (twist (2 * α * s) Z) (E z) (show 0 ≤ m * h + 2 * α * s by positivity) s₀.le) (bdd_len ..)
  simp only [q, Weight.map_add, Weight.const_mul, v.mean] at g
  grw [mean, u.mass] at g
  grw [outer, r.rank_pow, gap, g]
  linarith only [mul_le_mul_of_nonneg_right small (pow_pos x₀ m).le]

variable {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {𝒜 : ∀ i, Line (τ i) (F i)}
  {𝓛 : ∀ i, Leaf (𝒜 i)} {l : Ultrafilter I} {T : ∀ i, Setting (K i) (𝓛 i)}

variable (l T) in
def Orders (U V : Set Lattices.Lat) (X : ∀ i, Samp (K i) (G × Pt)) (D b η : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ i in l, ∀ t, (T i).Outer t δ → ∃ R, Based (T i) b R ∧ Vanishing (T i) t U V (R * X i) (D * δ) η

theorem Grows.orders (w : Grows l T) (mU : MeasurableSet U) (u : volume.real U ∈ Set.Ioo 0 1) (α₀ : 0 < α) (α₁ : α ≤ 2⁻¹) {Λ : ℝ} (Λ₀ : 0 < Λ) :
    ∃ m₀, ∀ m > m₀, ∀ ⦃X D D' η ζ⦄, 0 < D → 0 ≤ D' → 5 * η ≤ α ^ 2 → 0 ≤ ζ → 60 * ζ ≤ α ^ 2 * D → Blocks l T X U D D' Λ η ζ →
      Orders l T U U (X ^ (m : ℕ)) (m * D) (m * ζ) (5 * α) := by
  obtain ⟨M, M₀, hM⟩ : ∃ M > 0, α ^ 2 * M = 5 := ⟨5 / α ^ 2, by positivity, by field_simp⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (max M (Λ * M ^ 2))
  obtain ⟨k₁, k₂⟩ := max_le_iff.1 hk
  have k₀ := M₀.trans_le k₁; have u₀ := u.1; have u₁ := sub_pos.2 u.2
  obtain ⟨m₀, big⟩ := eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(α ^ 3 * M / k))).le
    (by simp only [Real.exp_lt_one_iff, Left.neg_neg_iff]; positivity)).eventually_le_const α₀)
  refine ⟨m₀, fun m lt X D D' η ζ D₀ D₁ η₁ ζ₀ ζ₁ h => ?_⟩
  have m₁ : 0 < m := by omega
  obtain ⟨d, d₀, rfl⟩ : ∃ d > 0, M * d = D := ⟨D / M, by positivity, by field_simp⟩
  obtain ⟨Q, (Q₀ : 0 < Q), Q₁, Q₂⟩ := (eventually_mem_nhdsWithin.and ((eventually_le (k * ((k + 1) * (5 * k) + 1) * ·) (d / 24)).and
    (eventually_le (((2 * k + 2) ^ m * ((k + 1) * (5 * k)) + m) * ·) (α * (m * M * d)) (by rw [mul_zero]; positivity)))).exists
  filter_upwards [w.eventually_hasFlagOfMeanOrder mU u h (by positivity) d₀ (Nat.cast_pos.1 k₀) Q₀, eventually_mem_nhdsWithin, eventually_le
    ((24 * (ζ + (M * d * volume.real U + D' * (1 - volume.real U) + ζ) + ζ) + 2 * (M * d / (1 - volume.real U) + D' / volume.real U)) * ·) (d / 24)]
    with δ flag (δ₀ : 0 < δ) δ₁
  filter_upwards [flag, h.degree, h.sections, w.mixed mU δ₀] with i flag bX ⟨Y, bY, s, s'⟩ mixed t o
  obtain ⟨R, A, x, φ, _, bR, eq, rank, f, low⟩ := flag t o
  have r := rank ▸ (eq ▸ bR.mul bX).rebased
  have x₀ := (r.target 0 U).pos; have := f.bdd
  have c := f.ceiling r eq bR bX bY o mixed (by and_intros <;> positivity) s s'
  have e : (M * d / (1 - volume.real U) + D' / volume.real U) * volume.real U * (1 - volume.real U) = M * d * volume.real U + D' * (1 - volume.real U) := by field_simp
  have p z : (d * δ * φ z - M * d * δ * x)⁺ = d * δ * ((M * x - φ z)⁺ + φ z - M * x) := by
    rw [add_sub_assoc, posPart_def, posPart_def, max_add, mul_max_of_nonneg _ _ (by positivity), max_comm]; ring_nf
  simp only [e, div_mul_cancel₀ _ u₁.ne', p, Weight.const_mul, Weight.map_sub, Weight.map_add, Weight.const, mass_part _ _ mU] at c
  refine ⟨R ^ m, bR.pow m₁, ?_⟩
  rw [Pi.pow_apply, ← mul_pow, ← eq, show m * (M * d) * δ = m * M * (d * δ) by ring]
  rw [← mul_assoc _ _ x] at f
  refine f.vanishing r (by and_intros <;> positivity) α₁ k₁ ?_ (big m lt.le) (by linarith only [mul_le_mul_of_nonneg_right Q₂ δ₀.le])
  have g₀ := (part (T i) (T i).ρ U).nonneg fun z => (f.mem z).1
  generalize part (T i) (T i).ρ U φ = g at low c g₀
  have mean : M * volume.real U * x - 4 * x ≤ g := by
    grw [show Λ * (M * d) / k ≤ d / M by field_simp; linarith only [k₂], show η ≤ 1 / M by field_simp; nlinarith only [η₁, hM, M₀]] at low
    field_simp at low
    by_contra! n
    nlinarith only [low, n, mul_pos (mul_pos M₀ x₀) u₁, M₀, x₀]
  have z : 12 * ζ ≤ d := by rw [← mul_assoc, hM] at ζ₁; linarith only [ζ₁]
  rw [hM]
  refine le_of_mul_le_mul_left ?_ (mul_pos d₀ δ₀)
  linarith only [c, mul_le_mul_of_nonneg_left mean (mul_pos d₀ δ₀).le, mul_le_mul_of_nonneg_left (add_le_add Q₁ δ₁) (mul_pos δ₀ x₀).le,
    mul_le_mul_of_nonneg_left z (mul_pos δ₀ x₀).le]

end RankTwoForms.Leaf.Near
