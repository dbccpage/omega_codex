import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.HallLemma

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Filter Topology Theory Set
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} [P : 𝔅.Perfect] {F : Cx 𝔅} {w δ ε : ℝ} {M N a : ℝ≥0}

theorem Sec.exists_narrower (s : Sec 𝔅 δ M) (z : 0 ≤ w) (l : w ≤ δ) :
    ∃ (N c : ℝ≥0) (t : Sec 𝔅 w N), c * N = M ∧ ∀ (K : Theory 𝔅) {F G : Cx 𝔅} (f : F ⟶ G), K.rank f s ≤ c * K.rank f t := by
  obtain e | z := z.eq_or_lt
  · exact ⟨1, M, .one e rfl, mul_one M, fun K _ _ f => (K.rank_le_source f s).trans (by simp [rank])⟩
  obtain ⟨C, y, x, p, e⟩ := P.exists_factor s.x s.source s.target z l
  refine ⟨_, Fintype.card (C.ι ⊕ Unit) / Fintype.card s.B.ι, ⟨lift y (0 : _ ⟶ free (𝔅.O fun _ => w) Unit 0), s.source,
    ⟨by simp [p.width], by simp [p.deg]⟩, (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).symm⟩, by rw [s.ratio]; simp <;> field_simp, fun K _ _ f => ?_⟩
  grw [rank, K.le_of_eq₂ f (y := lift y (0 : _ ⟶ free (𝔅.O fun _ => w) Unit 0)) (𝟙 _) (desc x 0) (by simpa)]
  apply le_of_eq; simp [rank]; field_simp

theorem Sec.persists (s : Sec 𝔅 δ M) (N : ℝ≥0) (z : 0 ≤ w) {k : ℕ} (e : k * w = δ) : ∃ C : ℝ≥0, ∀ (K : Theory 𝔅) {F G : Cx 𝔅} (f : F ⟶ G) (x : Sec 𝔅 w N),
    N ^ k * K.rank f s ≤ M * (K.tw 0 δ).ρ f + C * (K.tw 0 (δ - w)).nullity f x := by
  induction k generalizing δ M with
  | zero => exact ⟨0, fun K _ _ f _ => by simpa [← e] using K.rank_le_source f s⟩
  | succ k i =>
    rw [Nat.cast_succ] at e
    obtain ⟨M, c, t, rfl, l⟩ := s.exists_narrower (w := k * w) (by positivity) (by linarith)
    obtain ⟨C, i⟩ := i t rfl
    refine ⟨c * (C + N ^ k), fun K _ _ f x => ?_⟩
    have a := i (K.tw 0 w) f x
    have b := K.le_rank_mul f t x rfl rfl
    rw [tw_tw, tw_tw, add_zero, add_sub_cancel, show w + k * w = δ by linarith] at a
    grw [rank_mul_le_left'] at b
    rw [show δ - w = k * w by linarith]
    grw [l, mul_left_comm, _root_.pow_succ, mul_assoc, b, mul_add, a]; push_cast; linarith

omit P in
theorem eventually_faster (z : 0 < a) (i : ℕ) : ∀ᶠ j in atTop, ∃ k : ℕ, k * η j = η i ∧ (shape a i : ℝ) < shape a j ^ k := by
  have e : η i = 2 * η (i + 1) := by simp [η, pow_succ]
  have p := η_pos (i + 1)
  filter_upwards [eventually_ge_atTop (i + 1), ((((tendsto_shape a).const_mul (η (i + 1))).const_add 1).pow 2).eventually_const_lt
    ((shape_le a i).trans_lt (by nlinarith [show 0 < (a * η (i + 1)) ^ 2 by positivity, a.coe_nonneg]))] with j l u
  obtain ⟨k, o⟩ := exists_mul_η l
  refine ⟨k * 2, by push_cast; linarith, u.trans_le ?_⟩
  have n := sub_nonneg.2 (NNReal.one_le_coe.2 (one_le_shape a j))
  rw [pow_mul, ← o, mul_assoc, mul_div_cancel₀ _ (η_pos j).ne']; gcongr; exact one_add_mul_sub_le_pow (by linarith) k

omit P in
theorem eventually_η (C : ℝ) (z : 0 < ε) : ∀ᶠ i in atTop, η i * C < ε := (tendsto_η.mul_const C).eventually_lt_const (by simpa)

variable {K : Theory 𝔅} [K.Tame] {S : Set (Part F)}

theorem kills_D (h : ∀ᶠ i in atTop, Kills S (K.tw 0 (-η i)) ∧ Kills S (K.tw (-1) 0)) (a) : Kills S (K.D a) := fun p m ε z => by
  obtain ⟨C, d⟩ := K.D_le a p.X
  obtain ⟨i, h, l⟩ := (h.and (eventually_η C (half_pos z))).exists
  obtain ⟨θ, z, u⟩ := exists_pos_mul_lt (mul_pos (η_pos i) (half_pos z)) (Real.exp a + 1)
  obtain ⟨q, m, f, s, x⟩ := h.1 p m θ z
  obtain ⟨r, m, g, t, y⟩ := h.2 q m θ z
  refine ⟨r, m, f ≫ g, by simp [s, t], (d i f g (ε / 2) (.of_forall fun v k e => ?_)).trans (by linarith)⟩
  grw [nullity, corank, ← rank_nonneg, ← rank_nonneg, x, NNReal.coe_pow, shape_pow_le a (e ▸ η_le i)]
  simp [e]; linarith

variable (K a) in
def Covered (β : ℝ) : Set (Part F) := {p | ∀ t ∈ Ico (-β) 0, ∀ᶠ i in atTop, ∀ ε > 0, ∃ θ > 0, ∀ {Q} (c : F ⟶ Q) (x : Sec 𝔅 (η i) (shape a i)),
  (K.tw 0 t).nullity c x ≤ θ → K.ρ (p.b ≫ c) ≤ ε}

omit P [K.Tame] in
theorem covered_anti {β β'} (l : β ≤ β') : Covered (F := F) a K β' ⊆ Covered a K β := fun _ h t m => h t ⟨by linarith [m.1], m.2⟩

omit P [K.Tame] in
theorem closed_covered (β) : Closed (Covered (F := F) a K β) where
  zero _ _ := .of_forall fun _ ε z => ⟨ε, z, by simp [z.le]⟩
  join h k t m := by
    filter_upwards [h t m, k t m] with i h k ε z
    obtain ⟨θ, p, h⟩ := h _ (half_pos z); obtain ⟨δ, q, k⟩ := k _ (half_pos z)
    exact ⟨_, lt_min p q, fun c x l => by grw [desc_comp, K.desc_le, h c x (l.trans inf_le_left), k c x (l.trans inf_le_right), add_halves]⟩

theorem Closed.covered (c : Closed S) (z : 0 < a) {i t} {s : Sec 𝔅 (η i) (shape a i)} (slow : ∀ u ≥ t, Slow S (K.tw 0 u) s)
    (low : ∀ j > 0, ∀ u ≥ t, Kills S (K.tw j u)) : S ⊆ Covered a K (-(t + η i)) := fun p m u ⟨l, v⟩ => by
  filter_upwards [eventually_faster z i, eventually_η 1 (neg_pos.2 v)] with j ⟨k, e, fast⟩ v ε z
  have := c.neBot; have := η_pos i; have y := η_pos j
  obtain ⟨⟨q, m⟩, f, δ, z, o, late⟩ := System.Low.exists_step_comp_le_of_vanishing (Φ := system S) (K := K.tw 0 (u + η j)) (β := η j) (w := -(u + η j))
    (fun n b r c => by simpa using (low n b (u + r) (by linarith)).bound) y (by linarith) ⟨p, m⟩ z
  obtain ⟨C, h⟩ := s.persists (shape a j) y.le e
  obtain ⟨θ, z, b⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 fast) z) (shape a j ^ k + C : ℝ)
  obtain ⟨r, ⟨-, g, n⟩, x⟩ := ((along_ge m).and (slow (u + η j - η i) (by linarith) θ z)).exists
  refine ⟨θ, z, fun c y d => ?_⟩
  have h := h (K.tw 0 (u + η j - η i)) (r.b ≫ c) y
  replace x := (corank_comp _ r.b c s).trans x
  rw [Theory.corank, sub_le_comm] at x
  grw [← x, nullity_comp] at h
  simp at h; grw [d] at h
  simpa [reassoc_of% show f ≫ q.b = p.b from o, n] using
    late ((g ≫ r.b) ≫ c) (by grw [Category.assoc, le_right]; exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 fast))

theorem spans_D {Γ : Set (Theory 𝔅)} (lower : ∀ Q, ∀ ε > 0, ∃ e : Part Q, e ∈ core Γ univ ∧ (K.tw (-1) 0).ρ (toMappingCone e.b) ≤ ε)
    (fast : ∀ Q i t, t + η i ≤ 0 → ∀ ε > 0, ∃ e : Part Q, e ∈ core Γ univ ∧ ∃ x : Sec 𝔅 (η i) (shape a i), (K.tw 0 t).nullity (toMappingCone e.b) x ≤ ε)
    (F : Cx 𝔅) (z : 0 < ε) : ∃ p : Part F, p ∈ core Γ univ ∧ (K.D a).ρ (toMappingCone p.b) ≤ ε := by
  have att (p : Part F) (e) : ∃ g, toMappingCone (p.attach e).b = (toMappingCone p.b ≫ toMappingCone e.b) ≫ g :=
    have ⟨i, h⟩ := p.cone_attach e; ⟨i.inv, by rw [Category.assoc, ← h]; ext1; blocks []⟩
  have c : Closed (core Γ (univ : Set (Part F))) := .core ⟨trivial, fun _ _ => trivial⟩
  have := c.neBot
  obtain ⟨C, d⟩ := K.D_le a F
  obtain ⟨i, l⟩ := (eventually_η C (half_pos z)).exists
  obtain ⟨θ, z, u⟩ := exists_pos_mul_lt (mul_pos (η_pos i) (half_pos z)) (Real.exp a + 2)
  obtain ⟨p, m, top⟩ := (c.largest (K.tw 0 (-η i)) z).exists
  have key (j k : ℕ) (l : k * η j ≤ η i) : ∀ q : Part F, q ∈ core Γ univ → ∀ ε > 0, ∀ᶠ x in generic,
      shape a j ^ k * ((K.tw 0 (-η i)).ρ (toMappingCone p.b) - θ) ≤ (K.tw 0 (-η i)).rank (toMappingCone q.b) ((Stage.sec ⟨j, x⟩ a).pow k) + ε := by
    induction k with
    | zero => exact fun q m ε z => .of_forall fun x => by
                rw [rank_pow_zero]; linarith [top q m, (K.tw 0 (-η i)).exact (exact_cokernel₂ p.b), (K.tw 0 (-η i)).exact (exact_cokernel₂ q.b)]
    | succ k r =>
      intro q m ε z
      rw [Nat.cast_succ] at l
      obtain ⟨δ, z, v⟩ := exists_pos_mul_lt z (shape a j + 1 : ℝ)
      obtain ⟨e, n, s, b⟩ := fast (cone q.b) j (-η i + k * η j) (by linarith) δ z
      obtain ⟨g, o⟩ := att q e
      filter_upwards [r (by linarith [η_pos j]) _ (attach_core m n) δ z, s.eventually_generic_beats] with x r y
      have y : (Stage.sec ⟨j, x⟩ a).Beats s := by unfold Stage.sec; apply y
      grw [pow_succ', mul_assoc, r, o, rank_le_left, mul_add, ← rank_le_left _ (toMappingCone q.b) (toMappingCone e.b), Sec.pow_succ,
        le_rank_mul _ _ _ (Stage.sec ⟨j, x⟩ a) (w'' := (k + 1 : ℕ) * η j) (by simp [add_mul]) (pow_succ ..).symm, nullity_comp, y.nullity, tw_tw, add_zero, b]
      linarith
  obtain ⟨e, n, b⟩ := lower (cone p.b) θ z
  obtain ⟨g, o⟩ := att p e
  refine ⟨_, attach_core m n, ?_⟩
  grw [o, le_left, d i _ _ (ε / 2) (eventually_stages ((eventually_ge_atTop i).mono fun j l => ?_))]
  · linarith
  obtain ⟨k, o⟩ := exists_mul_η l
  filter_upwards [key j k o.le p m θ z] with x h k' o'
  obtain rfl : k = k' := Nat.cast_injective (mul_right_cancel₀ (η_pos j).ne' (o.trans o'.symm))
  have := mul_le_mul_of_nonneg_right (shape_pow_le a (o ▸ η_le i)) z.le
  grw [corank, ← rank_nonneg, nullity]; simp [o]; linarith

end SteinbergForms.Round
