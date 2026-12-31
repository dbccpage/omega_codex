import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.FarLines

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Finset Filter Topology Function
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α ι κ : Type} [Fintype α] {ω H ε ξ : ℝ} {t : (α → Problem) → ℝ} {c : Rows ι} {n : ℕ}

theorem exists_penalty (M : ℝ) (e : 0 < ε) : ∃ η > 0, η ≤ 1 ∧ η * M < ε :=
  ((eventually_le_nhds one_pos).and (((continuous_mul_const M).tendsto' 0 0 (zero_mul M)).eventually_lt_const e)).exists_gt

theorem exists_tendsto_of_almost_antitone {t : ℕ → ℝ} (p : ∀ n, 0 ≤ t n) (h : ∀ ε > 0, ∀ᶠ m in atTop, ∀ᶠ n in atTop, t n ≤ t m + ε) : ∃ x, Tendsto t atTop (𝓝 x) := by
  refine ⟨limsup t atTop, tendsto_order.2 ⟨fun a l => (h _ (half_pos (sub_pos.2 l))).mono fun m h => ?_,
    fun a l => eventually_lt_of_limsup_lt l ⟨_, (h 1 one_pos).exists.choose_spec⟩⟩⟩
  linarith [limsup_le_of_le (isCoboundedUnder_le_of_le _ p) h]

namespace Rules
variable (Y : Rules W)

def Within (ξ : ℝ) (x : α → Entry ι) (c : Rows ι) : Prop := ∀ a, Y.surplus c (x a) ≤ ξ

def limit (t : (α → Problem) → ℝ) (x : α → Entry ι) : ℝ := ⨆ ξ : Set.Ioi (0 : ℝ), ⨅ c : Subtype (Y.Within ξ x), t (c.1.array x)

theorem zero_le_least (x) : 0 ≤ Y.least x := Real.iInf_nonneg fun _ => Y.ex_nonneg _

theorem surplus_le_ex (x) : Y.surplus c x ≤ Y.ex (c.problem x) := sub_le_self _ (Y.zero_le_least _)

theorem surplus_nonneg (c : Rows ι) (x) : 0 ≤ Y.surplus c x := by
  have (x : Letter) B : Y.least x ≤ Y.ex (x.problem ⟨B, c.s, c.w, 0⟩) :=
    ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun _ => Y.ex_nonneg _⟩ ⟨⟨B, c.s, c.w, 0⟩, rfl⟩ le_rfl
  obtain ⟨g | i, m⟩ := x
  exacts [sub_nonneg.2 (this (some g, m) 1), sub_nonneg.2 (this (none, m) (c.B i))]

theorem exists_surplus_lt (x : Entry ι) (e : 0 < ε) : ∃ (c : Rows ι) (e : _), Y.ex (c.on e x) - Y.least x.letter < ε := by
  have : Nonempty {P : Problem // P.α = 0} := ⟨⟨1, 1, 1, 0⟩, rfl⟩
  obtain ⟨⟨@⟨B, s, w, _, ⟨e⟩⟩, ⟨⟩⟩, l⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_left (Y.least x.letter) e)
  exact ⟨⟨fun _ => B, s, w⟩, fun _ => e, sub_lt_iff_lt_add.2 (by obtain ⟨_ | _, _⟩ := x <;> exact l)⟩

theorem isTest_zero : Y.IsTest 1 0 fun _ : α → Problem => 0 := by
  simpa using (Y.weighted_block fun _ : α => 1).neutral (K := ⊥) (Class.bot _)

theorem tendsto_surplus (B : Fin n → G) (x) : Tendsto (Y.surplus · x) (genericRows B) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun p => l.trans_le (Y.surplus_nonneg p x), fun ε e => ?_⟩
  obtain ⟨p, e, l⟩ := Y.exists_surplus_lt x e
  obtain ⟨η, a, b, s⟩ := exists_penalty (4 * (2 * n + 7)) (sub_pos.2 l)
  have := Y.C_pos
  filter_upwards [IsCongruenceLipschitz.generic W (h := η ^ 2 / (2 * Y.C)) (by positivity) p (fun _ : Unit => x) B e] with d h
  specialize h (by simpa only [zero_div] using Y.isTest_zero.isCongruenceLipschitz_score a b)
  simp only [score, zero_div, zero_add, Fintype.sum_unique, Rows.array, Fintype.card_unit, Nat.cast_one, surplus] at h s ⊢
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)] at h
  grw [pow_le_of_le_one a.le b two_ne_zero] at h
  linarith

theorem eventually_within (B : Fin n → G) (x : α → _) (e : 0 < ξ) : ∀ᶠ c in genericRows B, Y.Within ξ x c :=
  eventually_all.2 fun _ => (Y.tendsto_surplus B _).eventually_le_const e

variable (α n) in
theorem exists_eventually_test_array_le (e : 0 < ε) : ∃ ξ > 0, ∀ {x : α → Entry (Fin n)} {c : Rows _} {e}, (∀ a, Y.ex (c.on e (x a)) - Y.least (x a).letter ≤ ξ) → ∀ B, ∀ᶠ d in genericRows B,
    ∀ ⦃ω t⦄, Y.IsTest ω 0 t → t (d.array x) ≤ t (fun a => c.on e (x a)) + ω * ε := by
  obtain ⟨η, a, b, s⟩ := exists_penalty ((2 * n + 7) * (Fintype.card α + 1) + Fintype.card α) e
  refine ⟨2 * η ^ 2, by positivity, fun {x c e} w B => ?_⟩
  have := Y.C_pos
  filter_upwards [IsCongruenceLipschitz.generic W (h := η ^ 2 / (2 * Y.C)) (by positivity) c x B e] with d h ω t i
  specialize h (by simpa only [zero_div] using i.isCongruenceLipschitz_score a b)
  have l : ∑ a, Y.ex (c.on e (x a)) ≤ ∑ a, (Y.ex (d.array x a) + 2 * η ^ 2) :=
    sum_le_sum fun a _ => by have := w a; have := Y.surplus_nonneg d (x a); simp only [surplus, Rows.array] at *; linarith
  simp only [score, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h l
  have := i.pos
  linear_combination (norm := (apply le_of_eq; field)) ω * η * h + ω / (2 * η) * l + ω * s.le

variable (α n) in
theorem exists_eventually_test_le (e : 0 < ε) : ∃ ξ > 0, ∀ {x : α → Entry (Fin n)} {c}, Y.Within ξ x c → ∀ B, ∀ᶠ d in genericRows B,
    ∀ ⦃ω t⦄, Y.IsTest ω 0 t → t (d.array x) ≤ t (c.array x) + ω * ε := let ⟨ξ, o, h⟩ := Y.exists_eventually_test_array_le α n e; ⟨ξ, o, h (e := 0)⟩

variable {Y}

theorem IsTest.iInf_le (i : Y.IsTest ω H t) {x} (w : Y.Within ξ x c) : ⨅ c : Subtype (Y.Within ξ x), t (c.1.array x) ≤ t (c.array x) :=
  ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun _ => i.nonneg _⟩ ⟨c, w⟩ le_rfl

theorem IsTest.tendsto (i : Y.IsTest ω 0 t) (B : Fin n → G) (x) : Tendsto (fun c => t (c.array x)) (genericRows B) (𝓝 (Y.limit t x)) := by
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩
  · obtain ⟨ξ, l⟩ := exists_lt_of_lt_ciSup l
    exact (Y.eventually_within B x ξ.2).mono fun c w => l.trans_le (i.iInf_le w)
  obtain ⟨ε, e, -, s⟩ := exists_penalty ω (sub_pos.2 l)
  obtain ⟨ξ, p, late⟩ := Y.exists_eventually_test_le α n e
  obtain ⟨M, le⟩ := i.bounded
  have : Nonempty (Subtype (Y.Within ξ x)) := nonempty_subtype.2 (Y.eventually_within B x p).exists
  have : ⨅ c : Subtype (Y.Within ξ x), t (c.1.array x) ≤ Y.limit t x :=
    le_ciSup_of_le ⟨M, Set.forall_mem_range.2 fun ξ => (i.iInf_le (Y.eventually_within B x ξ.2).exists.choose_spec).trans (le _)⟩ ⟨ξ, p⟩ le_rfl
  obtain ⟨c, l⟩ := exists_lt_of_ciInf_lt (this.trans_lt (lt_sub_comm.1 s))
  exact (late c.2 B).mono fun d h => by linarith [h i]

variable (Y)

variable (α n) in
theorem limit_le (e : 0 < ε) : ∀ᶠ ξ in 𝓝 0, ∀ ⦃x : α → Entry (Fin n)⦄ ⦃c ω t⦄, Y.Within ξ x c → Y.IsTest ω 0 t → Y.limit t x ≤ t (c.array x) + ω * ε :=
  let ⟨_, p, late⟩ := Y.exists_eventually_test_le α n e
  (eventually_le_nhds p).mono fun _ l _ _ _ _ w i => le_of_tendsto (i.tendsto 1 _) ((late (fun a => (w a).trans l) 1).mono fun _ h => h i)

variable (α n) in
theorem limit_le_on (e : 0 < ε) : ∀ᶠ ξ in 𝓝 0, ∀ ⦃x : α → Entry (Fin n)⦄ ⦃c : Rows _⦄ ⦃e ω t⦄, (∀ a, Y.ex (c.on e (x a)) - Y.least (x a).letter ≤ ξ) → Y.IsTest ω 0 t →
    Y.limit t x ≤ t (fun a => c.on e (x a)) + ω * ε :=
  let ⟨_, p, late⟩ := Y.exists_eventually_test_array_le α n e
  (eventually_le_nhds p).mono fun _ l _ _ _ _ _ w i => le_of_tendsto (i.tendsto 1 _) ((late (fun a => (w a).trans l) 1).mono fun _ h => h i)

omit [Fintype α] in
theorem limit_map (f : ι ↪ κ) (t) (x : α → Entry ι) : Y.limit t (fun a => ((x a).1.map id f, (x a).2)) = Y.limit t x := by
  have e (c : Rows κ) (y : Entry ι) : c.problem (y.1.map id f, y.2) = Rows.problem ⟨c.B ∘ f, c.s, c.w⟩ y := by obtain ⟨_ | _, _⟩ := y <;> rfl
  refine iSup_congr fun ξ => congrArg sInf (Set.ext fun r => ?_)
  simp only [Set.mem_range, Subtype.exists, Within, surplus, Entry.letter, Sum.getLeft?_map, Option.map_id_fun, id, exists_prop]
  unfold Rows.array
  simp only [e]
  exact ⟨fun ⟨c, h⟩ => ⟨⟨c.B ∘ f, c.s, c.w⟩, h⟩, fun ⟨c, h⟩ => ⟨⟨extend f c.B 1, c.s, c.w⟩, by rw [extend_comp f.injective]; exact h⟩⟩

variable {Y}

theorem IsTest.line (i : Y.IsTest ω H t) {m : α → Member} (B) {l : Leg × Leg} (ord : ∀ a, (m a).scale 1 * l.2 ≤ (m a).scale 0 * l.1) :
    ∃ x, Tendsto (fun ζ => t fun a => (m a).problem (onLine B l ζ)) atTop (𝓝 x) := by
  have := Y.C_pos
  obtain ⟨M, o, key⟩ : ∃ M ≥ 0, ∀ {ω H η t}, Y.IsTest ω H t → 0 < η → η ≤ 1 → ∀ z, ∀ᶠ ζ in atTop,
      Y.score ω η t (fun a => (m a).problem (onLine B l ζ)) ≤ Y.score ω η t (fun a => (m a).problem (onLine B l z)) + M :=
    ⟨#(inRow (fun a => (.inr (), m a)) ()) + 1, by positivity, fun i a b z => (IsCongruenceLipschitz.to_generic' W _ (c := ⟨1, l.1, l.2⟩) (x := fun a => (.inr (), m a))
      (div_pos (pow_pos a 2) (mul_pos two_pos this)) ord () B (γ := .upper z) (by simp)).mono fun ζ h => by
        rw [ofInt_upper, map_natCast] at h; exact h (i.isCongruenceLipschitz_score a b)⟩
  obtain ⟨E, ex⟩ := exists_tendsto_of_almost_antitone (t := fun ζ => ∑ a, Y.ex ((m a).problem (onLine B l ζ))) (fun _ => sum_nonneg fun _ _ => Y.ex_nonneg _) fun ε e => by
    obtain ⟨η, a, b, s⟩ := exists_penalty (2 * M) e
    refine .of_forall fun z => (key Y.isTest_zero a b z).mono fun ζ h => ?_
    simp only [score, zero_div, zero_add] at h
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)] at h
    grw [pow_le_of_le_one a.le b two_ne_zero] at h
    linarith
  refine exists_tendsto_of_almost_antitone (fun _ => i.nonneg _) fun ε e => ?_
  obtain ⟨η, a, b, s⟩ := exists_penalty (ω * (M + 1)) e
  filter_upwards [ex.eventually_le_const (lt_add_of_pos_right _ (pow_pos a 2))] with z hi
  filter_upwards [ex.eventually_const_le (sub_lt_self _ (pow_pos a 2)), key i a b z] with ζ lo h
  simp only [score] at h
  have := i.pos
  linear_combination (norm := (apply le_of_eq; field)) ω * η * h + ω / (2 * η) * (lo + hi) + s.le

theorem IsTest.scale {Y : Coordinate W} (i : Y.IsTest ω 0 t) {P : α → Problem} (z : ∀ a, (P a).α = 0) (u) :
    t (fun a => (P a).scale u u) = t P := by
  suffices key : ∀ {P : α → Problem} (u), (∀ a, (P a).α = 0) → t (fun a => (P a).scale u u) ≤ t P from
    (key u z).antisymm (by simpa [Problem.scale_scale] using key (P := fun a => (P a).scale u u) u⁻¹ z)
  refine fun {P} u z => le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨η, a, b, s⟩ := exists_penalty (ω * (3 * (Fintype.card α + 1))) e
  have := Y.C_pos
  have h := (zero_div (ω * η) ▸ i.isCongruenceLipschitz_score a b).scale (by positivity) z u
  have (a : α) : Y.ex ((P a).scale u u) = Y.ex (P a) := Y.ex_scale_on (z a) u
  simp only [score, this] at h
  have := i.pos
  linear_combination (norm := (apply le_of_eq; field)) ω * η * h + s.le

end Rules
end RankTwoForms.Planes
