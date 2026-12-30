import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.LimitsInMeasure

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub MeasureTheory

variable [SteinbergRankThree.Datum] {n : ℕ} {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {Y : Fibre n K} {ι κ : Type} [Finite ι] [Finite κ] {ε δ c : ℝ}
  {A B : Y.Pt → K.Sub ι} {X Z : Ω.Sub ι} {f : Y.Pt → ℝ}

theorem Algebraic.ae_eq (a : Algebraic A) (b : Algebraic B) (h : ∀ δ > 0, ∃ w, Typical w ∧ (w fun y => |exc (A y) (B y) - c|) ≤ δ) :
    ∀ᶠ y in ae (outer Y), exc (A y) (B y) = c := by
  refine (Small.ae (f := fun y => dist (exc (A y) (B y)) c) fun ε e => ?_).mono fun _ => dist_le_zero.1
  let M : ℝ := Nat.card ι + |c|
  obtain ⟨η, η0, l⟩ := exists_pos_mul_lt (show 0 < ε / 2 * (ε / 2) ^ 2 by positivity) (M * (2 + Nat.card ι))
  obtain ⟨ρ, m, i, s⟩ := a.exists_mem_ranks_near_exc b (lt_min η0 (half_pos e))
  obtain ⟨w, t, h⟩ := h η η0
  have := bdd m
  have q := mul_mem (sub_mem m (const_mem c)) (sub_mem m (const_mem c))
  refine (s.weaken (min_le_right ..)).halves (g := fun y => |ρ y - c|) ⟨by positivity, ?_⟩ fun _ => dist_triangle_left ..
  refine (measure_mono fun y (m : ε / 2 < |ρ y - c|) => ?_).trans ((outer_le (τ := (ε / 2) ^ 2) q (fun _ => mul_self_nonneg _) (by positivity)).trans
    (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ?_)))
  · exact le_of_le_of_eq (b := |ρ y - c| ^ 2) (by gcongr) (by simp [sq])
  have k := (s.weaken (min_le_left ..)).mean_le (C := Nat.card ι) (f := fun y => |ρ y - exc (A y) (B y)|) t (by positivity)
    fun y => by simpa using! Real.dist_le_of_mem_Icc (i y) (quotRank_mem_Icc_card (A y) (B y))
  rw [← t.mean_eq q]
  refine (w.mono (g := fun y => M * (|ρ y - exc (A y) (B y)| + |exc (A y) (B y) - c|)) (fun y => ?_) (bdd q)).trans ?_
  · exact (abs_mul_abs_self _).ge.trans (mul_le_mul ((abs_sub ..).trans (add_le_add ((abs_of_nonneg (i y).1).trans_le (i y).2) le_rfl)) (abs_sub_le ..)
      (abs_nonneg _) (by positivity))
  grw [w.const_mul, w.map_add, k, h]; linarith

variable (Y Ω) in
structure Probe where
  pt : Y.Pt
  emb : SitedFieldEmbedding Ω K
  depth : ℝ

structure Sample (𝓜 : Filter (Probe Ω Y)) : Prop where
  pos : ∀ᶠ p in 𝓜, 0 < p.depth
  values {ι : Type} [Finite ι] (X Z : Ω.Sub ι) : ∀ δ > 0, ∀ᶠ p in 𝓜, exc X Z ≤ excMod p.depth (p.emb X) (p.emb Z) + δ
  forms {ι : Type} [Finite ι] {A B : Y.Pt → K.Sub ι} : IsRange A → IsRange B → ∀ δ > 0, ∀ᶠ p in 𝓜, exc (A p.pt) (B p.pt) ≤ excMod p.depth (A p.pt) (B p.pt) + δ
  thick {S : Set Y.Pt} : (∀ᶠ p in 𝓜, p.pt ∉ S) → ∀ δ > 0, ∃ w, Typical w ∧ w.prob S ≤ δ
  absorb {P : Probe Ω Y → Prop} : (∀ δ > 0, ∃ N, outer Y N ≤ .ofReal δ ∧ ∀ᶠ p in 𝓜, p.pt ∉ N → P p) → ∀ᶠ p in 𝓜, P p

variable (𝓜 : Filter (Probe Ω Y))

def Under (ε : ℝ) (A : Y.Pt → K.Sub ι) (X : Ω.Sub ι) : Prop := ∀ᶠ p in 𝓜, excMod p.depth (A p.pt) (p.emb X) ≤ ε

structure Continues (A : Y.Pt → K.Sub ι) (X : Ω.Sub ι) : Prop where
  algebraic : Algebraic A
  rk_eq : ∀ᶠ y in ae (outer Y), rk (A y) = rk X
  under : ∀ ε > 0, Under 𝓜 ε A X

variable {𝓜}

namespace Continues

theorem const {C} (h : ∀ᶠ p in 𝓜, p.emb X = C) (r : rk C = rk X) : Continues 𝓜 (fun _ => C) X :=
  ⟨.const _, .of_forall fun _ => r, fun _ e => h.mono fun _ h => by simp [h, e.le]⟩

protected theorem perm (h : Continues 𝓜 A X) (g) : Continues 𝓜 (fun y => perm g (A y)) (perm g X) :=
  ⟨h.1.perm g, by simpa using h.2, by simpa [Under] using h.3⟩

protected theorem pi {A : Y.Pt → κ → K.Sub ι} {X : κ → Ω.Sub ι} (s : Sample 𝓜) (h : ∀ k, Continues 𝓜 (A · k) (X k)) : Continues 𝓜 (fun y => .pi (A y)) (.pi X) := by
  cases nonempty_fintype κ
  refine ⟨.pi (h · |>.1), (eventually_all.2 (h · |>.2)).mono fun _ h => by simp [h], fun ε e => ?_⟩
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (Fintype.card κ)
  filter_upwards [s.pos, eventually_all.2 (h · |>.3 δ d)] with p z h
  simp only [excMod_eq_excess _ _ z] at h ⊢
  exact le_trans (le_of_eq_of_le (by simp [excess_pi₂]) (Finset.sum_le_sum (s := .univ) fun k _ => h k)) (by simpa using l.le)

protected theorem move {G : Type} [Group G] {T : Y.Toric G} {g} {σ : SitedFieldEmbedding Ω Ω} (h : Continues 𝓜 A X)
    (t : Tendsto (fun p : Probe Ω Y => Probe.mk (T.move g p.pt) (p.emb.comp σ) p.depth) 𝓜 𝓜) : Continues 𝓜 (A ∘ T.move g) (σ X) :=
  ⟨h.1.move T g, by simpa using (tendsto_move T g).eventually h.2, fun ε e => (t.eventually (h.3 ε e)).mono fun _ h => h⟩

end Continues

namespace Sample
variable (s : Sample 𝓜)
include s

theorem ae {P : Y.Pt → Prop} (h : ∀ᶠ y in ae (outer Y), P y) : ∀ᶠ p in 𝓜, P p.pt := s.absorb fun _ _ => ⟨_, (ae_iff.1 h).trans_le zero_le, .of_forall fun _ => not_not.1⟩

theorem tight (a : Algebraic A) (b : Algebraic B) (e : 0 < ε) : ∀ᶠ p in 𝓜, exc (A p.pt) (B p.pt) ≤ excMod p.depth (A p.pt) (B p.pt) + ε := s.absorb fun δ d => by
  obtain ⟨η, z, x, y⟩ : ∃ η > 0, η ≤ δ ∧ η ≤ ε / 3 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨⟨A', a, u⟩, B', b, v⟩ := And.intro (a _ (half_pos z)) (b _ (half_pos z))
  refine ⟨_, (u.halves v fun _ => le_rfl).2.trans (by gcongr), ?_⟩
  filter_upwards [s.pos, s.forms a b η z] with ⟨y, _, θ⟩ p h m
  replace m := le_of_not_gt m
  linarith [(abs_le.1 (dist_excess_le₂ (A' y) (B' y) (A y) (B y))).1, excMod_le_add (A' y) (B' y) (A y) (B y) p, excess_le_dist₂ (A' y) (A y),
    excess_le_dist₂ (B y) (B' y), dist_comm (B y) (B' y)]

theorem exists_le (h : ∀ᶠ p in 𝓜, f p.pt ≤ c) (e : 0 < ε) (b : Bdd f := by fun_prop) : ∃ w, Typical w ∧ w f ≤ c + ε := by
  obtain ⟨C, k⟩ := b.sub (.const c)
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e |C|
  obtain ⟨w, t, p⟩ := s.thick (S := {y | c < f y}) (h.mono fun _ => not_lt.2) δ d
  have := t.isMean
  have := w.le_add_prob (f := f) (g := fun _ => c) (c := |C|) {y | c < f y} (fun y => le_of_not_gt (b := c) (a := f y)) fun y _ => by linarith [abs_le.1 (k y), le_abs_self C]
  exact ⟨w, t, by simp at this; nlinarith [abs_nonneg C]⟩

theorem mean_le {w} (t : Typical w) (a : Algebraic A) (b : Algebraic B) (h : ∀ δ > 0, ∀ᶠ p in 𝓜, exc (A p.pt) (B p.pt) ≤ c + δ) :
    (w fun y => exc (A y) (B y)) ≤ c := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨v, u, l⟩ := s.exists_le (f := fun y => exc (A y) (B y)) (h _ (half_pos e)) (half_pos e)
  linarith [a.mean_exc_eq_of_typical b t u]

theorem ae_eq (a : Algebraic A) (b : Algebraic B) (h : ∀ δ > 0, ∀ᶠ p in 𝓜, |exc (A p.pt) (B p.pt) - c| ≤ δ) : ∀ᶠ y in MeasureTheory.ae (outer Y), exc (A y) (B y) = c :=
  a.ae_eq b fun δ d => add_halves δ ▸ s.exists_le (h _ (half_pos d)) (half_pos d)

theorem eventually_exc_le_add (a : Algebraic A) (u : Under 𝓜 ε A X) (b : Continues 𝓜 B Z) (d : 0 < δ) : ∀ᶠ p in 𝓜, exc (A p.pt) (B p.pt) ≤ exc X Z + ε + δ := by
  filter_upwards [s.pos, s.tight a b.1 (half_pos d), u, b.3 _ (half_pos d), s.ae b.2] with ⟨y, χ, θ⟩ p t u v r
  linarith [excMod_triangle (A y) (χ X) (B y) p, excMod_triangle (χ X) (χ Z) (B y) p, excMod_swap (B y) (χ Z) p, χ.rk_eq Z, reducedExcess_le_excess (χ X) (χ Z) p, χ.excess_hom_eq X Z]

theorem ae_exc_eq (a : Continues 𝓜 A X) (b : Continues 𝓜 B Z) : ∀ᶠ y in MeasureTheory.ae (outer Y), exc (A y) (B y) = exc X Z := s.ae_eq a.1 b.1 fun δ d => by
  have e : 0 < δ / 3 := by positivity
  filter_upwards [s.pos, s.eventually_exc_le_add a.1 (a.3 _ e) b e, s.values X Z _ e, a.3 _ e, b.3 _ e, s.ae a.2] with ⟨y, χ, θ⟩ p h t u v r
  refine abs_sub_le_iff.2 ⟨by linarith, ?_⟩
  linarith [excMod_triangle (χ X) (A y) (χ Z) p, excMod_triangle (A y) (B y) (χ Z) p, excMod_swap (A y) (χ X) p, χ.rk_eq X, reducedExcess_le_excess (A y) (B y) p]

theorem unique (a : Continues 𝓜 A X) (b : Continues 𝓜 B X) : A =ᶠ[MeasureTheory.ae (outer Y)] B := by
  filter_upwards [s.ae_exc_eq a b, s.ae_exc_eq b a] with y h k
  rw [excess_self₃, excess_eq_zero₂] at h k
  exact h.antisymm k

theorem under_of_near (h : ∀ δ > 0, ∃ B, Under 𝓜 δ B X ∧ Small δ fun y => dist (B y) (A y)) : ∀ ε > 0, Under 𝓜 ε A X := fun ε e => s.absorb fun δ d => by
  obtain ⟨B, u, m⟩ := h _ (lt_min d (half_pos e))
  refine ⟨_, m.2.trans (ENNReal.ofReal_le_ofReal (min_le_left ..)), ?_⟩
  filter_upwards [s.pos, u] with ⟨y, χ, θ⟩ p u m
  linarith [le_of_not_gt m, excMod_triangle (A y) (B y) (χ X) p, reducedExcess_le_excess (A y) (B y) p, excess_le_dist₂ (A y) (B y), dist_comm (A y) (B y), min_le_right δ (ε / 2)]

theorem exists_continues [Complete K] (t : Typical Y.gauss.mean) (h : ∀ ε > 0, ∃ A, IsRange A ∧ Under 𝓜 ε A X ∧ rk X - ε ≤ Y.gauss.mean fun y => rk (A y)) :
    ∃ A, Continues 𝓜 A X := by
  let η (k : ℕ) : ℝ := (1 / 2) ^ k * (1 / 2) ^ k / 10
  have η0 (k) : 0 < η k := by positivity
  have le (k) : η k ≤ 2 * (1 / 2) ^ k := by
    have := pow_le_one₀ (n := k) one_half_pos.le (one_half_lt_one (α := ℝ)).le
    simp only [η]; nlinarith [pow_pos (one_half_pos (α := ℝ)) k]
  choose A a u r using fun k => h _ (η0 k)
  have near (j k) : (Y.gauss.mean fun y => exc (A j y) (A k y)) ≤ η j + 4 * η k := by
    obtain ⟨w, t, l⟩ := s.exists_le (f := fun y => exc (A j y) (A k y) + rk (A k y)) (c := rk X + η j + 2 * η k) (by
      filter_upwards [s.pos, s.forms (a j) (a k) _ (η0 k), u j, u k] with ⟨y, χ, θ⟩ p t u v
      linarith [excMod_triangle (A j y) (χ X) (A k y) p, excMod_swap (A k y) (χ X) p, χ.rk_eq X]) (η0 k)
    rw [w.map_add, t.mean_eq ((a j).exc_mem_ranks (a k)), t.mean_eq (a k).rk_mem] at l
    linarith [r k]
  obtain ⟨B, d⟩ := Small.exists_limit (A := A) fun k => .of_mean ((a _).dist_mem (a _)) (fun _ => dist_nonneg) (by positivity) <| by
    simp only [dist_eq_excess_add_excess, Weight.map_add]
    grw [near, near]; simp only [η, pow_succ]; nlinarith [mul_self_nonneg ((1 / 2 : ℝ) ^ k)]
  have far {δ : ℝ} (p : 0 < δ) : ∃ k, η k ≤ δ ∧ Small δ fun y => dist (A k y) (B y) :=
    (exists_pow_lt_of_lt_one (half_pos p) one_half_lt_one).imp fun k l => ⟨by linarith [le k], (d k).weaken (by linarith)⟩
  have b : Algebraic B := fun _ p => have ⟨k, _, d⟩ := far p; ⟨_, a k, d⟩
  have under := s.under_of_near (A := B) (X := X) fun _ p => have ⟨k, l, d⟩ := far p; ⟨_, (u k).mono fun _ h => h.trans l, d⟩
  have lo : rk X ≤ Y.gauss.mean fun y => rk (B y) := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (2 + Nat.card ι)
    obtain ⟨k, _, d⟩ := far p
    have := (d.mono (g := fun y => rk (A k y) - rk (B y)) fun y => (le_abs_self _).trans (abs_rk_sub_le ..)).mean_le t (C := Nat.card ι) (by positivity)
      fun y => (sub_le_self _ (rk_nonneg _)).trans (rk_le_card _)
    rw [Weight.map_sub] at this; linarith [r k]
  refine ⟨B, b, (b.ae_eq (.const ⊥) (c := rk X) fun δ d => ?_).mono (by simp), under⟩
  obtain ⟨w, v, l⟩ := s.exists_le (f := fun y => |rk (B y) - rk X| + rk (B y)) (c := rk X + δ / 2) (by
    filter_upwards [s.pos, under (δ / 4) (by positivity)] with ⟨y, χ, θ⟩ p u
    rcases abs_cases (rk (B y) - rk X) with h | h <;> linarith [excMod_swap (B y) (χ X) p, χ.rk_eq X, excMod_nonneg (χ X) (B y) p.le, h.1]) (half_pos d)
  have := b.mean_exc_eq_of_typical (.const ⊥) v t
  exact ⟨w, v, by simp at this l ⊢; linarith⟩

theorem isClosed (φ : Y.Pt → SitedFieldEmbedding Ω K) : IsClosed {X : Ω.Sub ι | Continues 𝓜 (φ · X) X} := isClosed_of_closure_subset fun X h => by
  refine ⟨((algebraicFunctions₂ φ).closed ι).closure_subset_iff.2 (fun _ => Continues.algebraic) h, by simp, fun ε e => ?_⟩
  obtain ⟨Z, c, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
  filter_upwards [s.pos, c.3 _ (half_pos e)] with ⟨y, χ, θ⟩ p u
  linarith [excMod_le_add (φ y X) (χ X) (φ y Z) (χ Z) p, χ.excess_hom_eq Z X, (φ y).excess_hom_eq X Z, dist_eq_excess_add_excess X Z]

end SteinbergForms.Filling.Map.Sample
