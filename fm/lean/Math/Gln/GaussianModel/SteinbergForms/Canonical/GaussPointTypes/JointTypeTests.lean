import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Domination

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Finset Real

variable {β : Type} {r δ ε : ℝ}

theorem exists_small_step [DecidableEq β] (V : Finset β → ℝ) (F : Finset β) (h : V F < V ∅ + #F * δ) :
    ∃ a ∈ F, ∃ G ⊆ F, a ∉ G ∧ V (insert a G) - V G < δ := by
  contrapose! h
  refine F.induction_on' (by simp) fun a G i l n k => ?_
  rw [card_insert_of_notMem n]; push_cast; linarith [h a i G l n]

theorem exists_numbers (C : ℝ → ℝ) (p : 0 < r) (d : 0 < δ) : ∃ ρ > r, ∃ m > 0, ∃ k > (0 : ℕ),
    C ρ * ρ ^ m * √k / k + k * (r ^ m * exp (-(2 * δ ^ 2 * (m : ℕ)))) < δ * r ^ m := by
  have q : 1 < exp (δ ^ 2 / 4) := one_lt_exp_iff.2 (by positivity)
  refine ⟨r * exp (δ ^ 2 / 4), lt_mul_of_one_lt_right p q, ?_⟩
  generalize C _ = c
  obtain ⟨m, z, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_pow_atTop_atTop_of_one_lt q).eventually_gt_atTop ((|c| + 2) / δ))).exists
  have e : exp (-(2 * δ ^ 2 * m)) = ((exp (δ ^ 2 / 4) ^ m) ^ 8)⁻¹ := by simp only [← exp_nat_mul, ← exp_neg]; congr 1; ring
  have one := one_le_pow₀ (n := m) q.le
  refine ⟨m, z, ?_⟩
  rw [e, mul_pow]
  generalize exp (δ ^ 2 / 4) ^ m = x at *
  refine ⟨⌈x ^ 4⌉₊, by positivity, ?_⟩
  have lo : x ^ 2 ≤ √⌈x ^ 4⌉₊ := le_sqrt_of_sq_le (by linarith [Nat.le_ceil (x ^ 4)])
  have hi : (⌈x ^ 4⌉₊ : ℝ) ≤ 2 * x ^ 7 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ x ^ 4 by positivity), one_le_pow₀ (n := 7) one, pow_le_pow_right₀ one (show 4 ≤ 7 by simp)]
  rw [mul_div_assoc, sqrt_div_self]
  calc _ ≤ |c| * (r ^ m * x) * (x ^ 2)⁻¹ + 2 * x ^ 7 * (r ^ m * (x ^ 8)⁻¹) := by gcongr; exact le_abs_self c
    _ = (|c| + 2) / x * r ^ m := by field_simp
    _ < _ := by gcongr; rwa [div_lt_comm₀ (by positivity) d]

variable {K : Lin} [Tensor K] [ValuedField K]

structure Steady (r : ℝ) (C : ℝ → ℝ) (m : ℕ) (η : ℝ) (T : Set Site) (g : ℕ → Equiv.Perm Site) (θ : ℝ) (U : β → Set (K.Sub Unit)) : Prop where
  countable : T.Countable
  copies : Copies ∅ T g
  pos : 0 < θ
  «on» {b X} : X ∈ U b → On T X
  rank {b X} : X ∈ U b → |rk X - r| ≤ η
  near {x y : β → _} (F) : (∀ b, x b ∈ U b) → (∀ b, y b ∈ U b) → volume g m (m * θ) F x ≤ volume g m (m * θ) F y + η
  flat : ∃ x : β → _, (∀ b, x b ∈ U b) ∧ ∀ ρ > r, ∀ F, volume g m (m * θ) F x ≤ C ρ * ρ ^ m * √(#F)

theorem exists_dominated (r : ℝ) (C : ℝ → ℝ) (e : 0 < ε) : ∃ m > 0, ∃ k, ∃ η > 0, ∀ {K : Lin} [Tensor K] [ValuedField K] {β : Type} {T g θ}
    {U : β → Set (K.Sub Unit)}, Steady r C m η T g θ U → ∀ F, #F = k → ∀ Y s, (∀ b ∈ F, ∃ X ∈ U b, mark θ X Y ≤ s) →
      ∃ a ∈ F, ∀ X ∈ U a, mark θ X Y ≤ s + ε := by
  classical
  obtain z | p := le_or_gt r 0
  · refine ⟨1, one_pos, 1, ε, e, fun h F c Y s l => ?_⟩
    obtain ⟨a, rfl⟩ := card_eq_one.1 c
    obtain ⟨Z, -, l⟩ := l a (by simp)
    exact ⟨a, by simp, fun X x => by linarith [mark_le_rk X Y h.pos, mark_nonneg Z Y h.pos.le, le_of_abs_le (h.rank x)]⟩
  obtain ⟨δ, rfl⟩ : ∃ δ, ε = 3 * δ := ⟨ε / 3, by ring⟩
  have d : 0 < δ := by linarith
  obtain ⟨ρ, big, m, m0, k, k0, num⟩ := exists_numbers C p d
  obtain ⟨η, η0, num, lt, ratio⟩ := ((ContinuousAt.eventually_lt (x₀ := 0) (g := fun η : ℝ => δ * (r - η) ^ m)
    (f := fun η => C ρ * ρ ^ m * √k / k + 3 * η + k * ((r + η) ^ m * exp (-(2 * δ ^ 2 * m)))) (by fun_prop) (by fun_prop) (by simpa)).and
    ((eventually_lt_nhds p).and (ContinuousAt.eventually_lt (f := (r + ·)) (g := fun η => (1 + δ) * (r - η)) (by fun_prop) (by fun_prop)
      (by nlinarith)))).exists_gt
  refine ⟨m, m0, k, η, η0, fun {K _ _ β T g θ U} h F c Y s l => ?_⟩
  obtain ⟨o, mem, flat⟩ := h.flat
  have k1 : (0 : ℝ) < k := mod_cast k0
  obtain ⟨a, i, G, le, new, step⟩ := exists_small_step (δ := C ρ * ρ ^ m * √k / k + η) (volume g m (m * θ) · o) F (by
    grw [flat ρ big, c, mul_add, mul_div_cancel₀ _ k1.ne']; simp [volume]; positivity)
  refine ⟨a, i, fun X x => ?_⟩
  choose! y my ly using l
  have s0 := (mark_nonneg _ _ h.pos.le).trans (ly a i)
  have one : rk X ≤ 1 := by simpa using rk_le_card X
  obtain s1 | s1 := le_total 1 s
  · linarith [mark_le_rk X Y h.pos]
  let B (b) := if b = a then X else if b ∈ F then y b else o b
  have mB (b) : B b ∈ U b := by grind
  obtain ⟨S, cS, oY⟩ := exists_lies Y
  obtain ⟨g', c', -⟩ := exists_copies ℕ Set.countable_empty (h.countable.union cS) Set.countable_empty (Set.empty_disjoint _)
  have rank (b) := abs_le.1 (h.rank (mB b))
  have pos := sub_pos.2 lt
  have dom := dominate (s := s / (r - η)) (w := (r + η) ^ m) (F := G) (B := B) c' a (fun b => On.mono (h.on (mB b)) Set.subset_union_left)
    (Lies.mono oY Set.subset_union_right) h.pos d.le m0 (by positivity) fun b j =>
      ⟨div_le_div₀ s0 (by grind) pos (by linarith [rank b]), pow_le_pow_left₀ (rk_nonneg _) (by linarith [rank b]) _⟩
  simp only [← volume_eq h.countable h.copies (c'.mono le_rfl Set.subset_union_left) fun b => h.on (mB b), show B a = X by simp [B]] at dom
  have rX := abs_le.1 (h.rank x)
  have X0 : 0 < rk X := by linarith
  grw [card_le_card le, c] at dom
  grw [show r - η ≤ rk X by linarith] at num
  have : mark θ X Y / rk X - (s / (r - η) + δ) ≤ δ :=
    le_of_mul_le_mul_left (by linarith [h.near (insert a G) mB mem, h.near G mem mB]) (pow_pos X0 m)
  rw [sub_le_iff_le_add, div_le_iff₀ X0] at this
  have key : s / (r - η) * rk X ≤ s * (1 + δ) := by rw [div_mul_eq_mul_div, div_le_iff₀ pos]; nlinarith
  nlinarith

open Classical in
theorem exists_stable (r : ℝ) (C : ℝ → ℝ) (e : 0 < ε) : ∃ m > 0, ∃ k, ∃ η > 0, ∀ {K : Lin} [Tensor K] [ValuedField K] {β : Type} [Fintype β] {T g θ}
    {U : β → Set (K.Sub Unit)}, Steady r C m η T g θ U → ∀ Y s t, (∀ b, ∃ X ∈ U b, mark θ X Y ≤ s) → (∀ b, ∃ X ∈ U b, t ≤ mark θ X Y) →
      #{b | ∃ X ∈ U b, mark θ X Y ∉ Set.Icc (t - ε) (s + ε)} ≤ k := by
  obtain ⟨m, z, k, η, p, H⟩ := exists_dominated r C (half_pos e)
  refine ⟨m, z, k + k, η, p, fun {K _ _ β _ T g θ U} h Y s t lo hi => ?_⟩
  have few (P : β → Prop) (n : ∀ F : Finset β, #F = k → ¬∀ b ∈ F, P b) : #{b | P b} ≤ k := not_lt.1 fun l =>
    let ⟨F, i, c⟩ := exists_subset_card_eq l.le; n F c fun b j => (mem_filter.1 (i j)).2
  refine (card_le_card ?_).trans ((card_union_le _ _).trans (add_le_add (few (∃ X ∈ U ·, mark θ X Y ≤ t - ε) fun F c l => ?_)
    (few (∃ X ∈ U ·, s + ε < mark θ X Y) fun F c l => ?_)))
  · intro b; simp; grind
  · obtain ⟨a, -, l⟩ := H h F c Y _ l
    obtain ⟨X, x, k⟩ := hi a
    linarith [l X x]
  · obtain ⟨a, i, k⟩ := H h F c Y s fun b _ => lo b
    obtain ⟨X, x, l⟩ := l a i
    linarith [k X x]

end SteinbergForms.Canonical.Types
