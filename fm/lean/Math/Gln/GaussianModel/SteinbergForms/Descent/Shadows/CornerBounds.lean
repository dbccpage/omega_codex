import Gln.GaussianModel.SteinbergForms.Descent.Shadows.TestLimits

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Maass Real Finset Filter Topology Weight Shadow

variable {Ω : Lin} [Tensor Ω] {I Λ : Type} [DecidableEq I] [DecidableEq Λ] {w w' : Weight I} {A G : Cx Ω (Finset I)} {J S₀ : Finset I} {k : I}
  {C : CoinSiteAssignment Ω I} {θ θ' r : ℝ}

namespace Shadow

theorem bump_eq (x : ℝ) : bump x = sin (max 0 (min x π)) := by
  unfold bump; split_ifs with h
  · simp [h.1, h.2.le]
  obtain h | h : x ≤ 0 ∨ π ≤ x := by grind
  all_goals simp [h, pi_pos.le]

theorem bump_nonneg (x : ℝ) : 0 ≤ bump x := bump_eq x ▸ sin_nonneg_of_nonneg_of_le_pi (by simp) (by simp [pi_pos.le])

theorem bump_eq_zero {x : ℝ} (h : x ≤ 0 ∨ π ≤ x) : bump x = 0 := by rcases h with h | h <;> simp [bump_eq, h, pi_pos.le]

theorem bump_sub_eq_zero {x : ℝ} {n : ℤ} (h : n ≠ ⌊x / π⌋) : bump (x - n * π) = 0 := ite_eq_right fun m =>
  h (Int.floor_eq_iff.2 ⟨(le_div_iff₀ pi_pos).2 (by linarith [m.1]), (div_lt_iff₀ pi_pos).2 (by linarith [m.2])⟩).symm

theorem sum_bump_le (x : ℝ) (F : Finset ℤ) : ∑ n ∈ F, bump (x - n * π) ≤ 1 :=
  (sum_le_hasSum F (fun _ _ => bump_nonneg _) (hasSum_single _ fun _ => bump_sub_eq_zero)).trans (bump_eq _ ▸ sin_le_one _)

theorem modulus_nonneg (s : w.IsStable) (S) : 0 ≤ (w S).1 := by
  induction s generalizing S with
  | single | block => simp only [single, block]; positivity
  | turn _ _ r ih => exact mul_nonneg r (ih S)
  | scale _ _ r ih => exact mul_nonneg (r _) (ih S)
  | mul _ _ _ a b => exact mul_nonneg (a _) (b _)
  | stretch _ _ ih => exact mul_nonneg (ih S) (norm_nonneg _)
  | limit _ t ih => exact ge_of_tendsto' (t S).1 (ih · S)

theorem stable_face (s : w.IsStable) (k b) : (w.face k b).IsStable := by
  convert s.scale k (r := fun a => if a = b then 1 else 0) (fun _ => by simp only [Pi.zero_apply]; positivity) using 1
  ext S <;> cases b <;> simp [face]

theorem h_eq_zero {m} (h : m ∉ G.degrees) (S) : G.h m S = 0 := excess_eq_zero₂.2 fun _ x => G.eq_zero_of_notMem x.1 h ▸ zero_mem _

variable {D : ℕ → Datum Ω I Λ} {c : ℕ → NNReal} {j : ℕ → Λ → ℤ}

theorem Steady.congr (h : Steady C w θ D c J j S₀) (s : w'.IsStable) (r : NNReal) [Finite I]
    (e : ∀ S (n : ℤ), C.table w' (θ' + n * π) S = r * C.table w (θ + n * π) S) : Steady C w' θ' D (r * c ·) J j S₀ :=
  ⟨h.μ_eq, fun _ => s, (Finite.exists_le fun S => (w' S).1).imp fun _ h _ => h, h.sound, h.natural.mul r, h.window, h.disjoint,
    fun S => ((h.table S).mul r).congr fun _ _ => by rw [e]; push_cast; ring⟩

theorem Steady.faces (h : Steady C w θ D c (insert k J) 0 S₀) (m : k ∉ J) [Finite I] : Steady C (w.face k true) θ D c J 0 (insert k S₀) ∧
    Steady C (w.face k false) (θ - π) D (.mk (C.μ k) (C.μ_pos k).le * c ·) J (fun i => 0 - ((D i).s k).width) S₀ := by
  obtain ⟨n, d⟩ := disjoint_insert_right.1 h.disjoint
  obtain ⟨line, s⟩ := h.sound
  have z := h.table
  simp only [Datum.table_insert _ m n, (s _).rk_eq k (mem_insert_self ..)] at z
  have b (w : Weight I) : ∃ M, ∀ (_ : ℕ) S, (w S).1 ≤ M := (Finite.exists_le fun S => (w S).1).imp fun _ h _ => h
  have s' i := (s i).of_subset (subset_insert k J)
  refine ⟨⟨h.μ_eq, fun i => stable_face (h.stable i) .., b _, ⟨_, s'⟩, h.natural, h.window, disjoint_insert_left.2 ⟨m, d⟩, fun S => ?_⟩,
    ⟨h.μ_eq, fun i => stable_face (h.stable i) .., b _, ⟨_, s'⟩, h.natural.mul _, ⟨1, .of_forall fun i l => ?_⟩, d, fun S => ?_⟩⟩
  · by_cases t : k ∈ S
    exacts [by simpa [CoinSiteAssignment.table, face, t] using z S, by simpa [CoinSiteAssignment.table, face, t, Datum.table_eq_zero _ m] using Null.zero]
  · obtain ⟨g, e⟩ := (s i).form k (mem_insert_self ..)
    by_cases c : l = line k <;> simp [e, c]
  · by_cases t : k ∈ S
    · simpa [CoinSiteAssignment.table, face, t, n, Datum.table_eq_zero _ m] using Null.zero
    · exact ((z S).shift (-1)).congr fun _ _ => by simp [CoinSiteAssignment.table, face, t]; ring_nf

def Morse (a b : ℤ → ℝ) : Prop := ∃ R : ℤ → ℝ, ∀ n, 0 ≤ R n ∧ b n = a n + R n + R (n + 1)

end Shadow

namespace CoinSiteAssignment
variable [Fintype I]

def split (C : CoinSiteAssignment Ω I) (w : Weight I) (θ : ℝ) (G : Cx Ω (Finset I)) : ℝ := ∑ S, ∑ m ∈ G.degrees, G.h m S * C.table w (θ - m * π) S

variable [Complete Ω] [IsRich Ω] (s : w.IsStable) (g : G.In C.cls)
include s g

omit g in
theorem exists_steady_datum (C : CoinSiteAssignment Ω I) (θ) (d : Disjoint S₀ J) (z : ∀ S, S \ J ≠ S₀ → (w S).1 = 0) (A G : Cx Ω (Finset I)) :
    ∃ D : ℕ → Datum Ω I I, Steady C w θ D 1 J 0 S₀ ∧ (∀ i, A.In fun _ => On (D i).Zᶜ) ∧ ∀ i, G.In fun _ => On (D i).Zᶜ := by
  obtain ⟨R, r, o⟩ := exists_sites A
  obtain ⟨R', r', o'⟩ := exists_sites G
  obtain ⟨D, h, d⟩ := exists_steady C s θ d z (r.union r')
  simp only [Set.disjoint_union_right] at d
  exact ⟨D, h, fun i => o (d i).1, fun i => o' (d i).2⟩

theorem rank_nonneg (θ) : 0 ≤ C.rank w θ G := by
  obtain ⟨D, h, o, -⟩ := exists_steady_datum (J := univ) (S₀ := ∅) s C θ (by simp) (by simp) G G
  simpa using ge_of_tendsto' (h.tendsto g o 0) fun _ => mul_nonneg zero_le_one (Cx.h_nonneg ..)

omit s g in
theorem rank_congr (s : w.IsStable) (s' : w'.IsStable) (g : G.In C.cls) (z : 0 ≤ r)
    (e : ∀ S (n : ℤ), C.table w' (θ' + n * π) S = r * C.table w (θ + n * π) S) : C.rank w' θ' G = r * C.rank w θ G := by
  obtain ⟨D, h, o, -⟩ := exists_steady_datum (J := univ) (S₀ := ∅) s C θ (by simp) (by simp) G G
  simpa using tendsto_nhds_unique ((h.congr s' (.mk r z) e).tendsto g o 0) (((h.tendsto g o 0).const_mul r).congr (by simp))

theorem rank_cone (a : A.In C.cls) (f : A.Hom G) (θ) : ∃ R : ℤ → ℝ, ∀ n : ℤ, 0 ≤ R n ∧ R n ≤ C.rank w (θ + n * π) A ∧ R n ≤ C.rank w (θ + n * π) G ∧
    C.rank w (θ + n * π) f.cone = C.rank w (θ + n * π) G - R n + (C.rank w (θ + (n + 1 : ℤ) * π) A - R (n + 1)) := by
  obtain ⟨D, h, o, o'⟩ := exists_steady_datum (J := univ) (S₀ := ∅) s C θ (by simp) (by simp) A G
  have v := h.valid Nat.hyperfilter_le_atTop 1 (fun i _ => h.movable i _) fun _ => le_rfl
  let F : (Obj.const (𝒰 := hyperfilter ℕ) (P := fun i => C.within (On (D i).Zᶜ)) fun i n S => ⟨a n S, o i n S⟩).Hom
    (.const fun i n S => ⟨g n S, o' i n S⟩) := fun _ => f
  have t := v.good.tame
  have e (n : ℤ) E (G) (e : Obj.cx E = fun _ => G) : _ = C.rank w (θ + n * π) G := tendsto_nhds_unique (h.tendsto_rank v n E) (by simp [e])
  refine ⟨fun n => Probe.rank _ n F, fun n => ⟨t.rank_nonneg n F, (t.le_source n F).trans_eq (e _ _ _ rfl), (t.le_target n F).trans_eq (e _ _ _ rfl), ?_⟩⟩
  rw [← e n F.cone f.cone rfl, t.h_cone, e _ _ G rfl, e _ _ A rfl]

theorem morse_faces (k θ) : Morse (fun n => C.rank w (θ + n * π) G)
    fun n => C.rank (w.face k false) (θ + n * π) G + C.rank (w.face k true) (θ + n * π) G := by
  obtain ⟨D, h, o, -⟩ := exists_steady_datum (J := insert k (univ.erase k)) (S₀ := ∅) s C θ (by simp) (by simp) G G
  have v := h.valid Nat.hyperfilter_le_atTop 1 (fun i _ => h.movable i _) fun _ => le_rfl
  obtain ⟨R, r⟩ := v.glued (by simp)
  obtain ⟨-, v₀, v₁⟩ := v.faces (by simp)
  obtain ⟨h₁, h₀⟩ := h.faces (by simp)
  have m i : G.In (C.within (On (D i).Zᶜ)) := fun n S => ⟨g n S, o i n S⟩
  refine ⟨(R · (.const m)), fun n => ⟨r.nonneg .., ?_⟩⟩
  have x := tendsto_nhds_unique (v.good.tame n (.const m)) (((h.tendsto g o n).mono_left v.free).congr (by simp [Datum.h]))
  have y := tendsto_nhds_unique (v₁.good.tame n (.const m)) (((h₁.tendsto g o n).mono_left v.free).congr (by simp [Datum.h]))
  have z := tendsto_nhds_unique ((v₀.good.tame (n + 1) (.const m)).const_mul (C.μ k)) (((h₀.tendsto g o (n + 1)).mono_left v.free).congr (by simp [Datum.h]))
  rw [show θ - π + (n + 1 : ℤ) * π = θ + n * π by push_cast; ring] at z
  linarith [r.h_eq n (.const m)]

theorem rank_corner (z : ∀ S ≠ S₀, (w S).1 = 0) (θ) : C.rank w θ G = C.split w θ G := by
  obtain ⟨D, h, o, -⟩ := exists_steady_datum (J := ∅) (S₀ := S₀) s C θ (by simp) (by simpa using z) G G
  obtain ⟨_, d⟩ := h.sound
  rw [split, Fintype.sum_eq_single S₀ fun S n => by simp [table, z S n]]
  refine tendsto_nhds_unique (by simpa using h.tendsto g o 0) <| (tendsto_finsetSum _ fun m _ => Tendsto.const_mul _ (f := fun i => (D i).K.h (-m) 0) <|
    tendsto_sub_nhds_zero_iff.1 (by simpa [Datum.table, sub_eq_add_neg] using (h.table S₀).tendsto (-m))).congr fun i => ?_
  rw [Datum.h, Datum.test_empty]
  refine (hasSum_sum_of_ne_finset_zero fun m n => by simp [h_eq_zero n]).unique (L := .unconditional ℤ) ?_
  simpa [Function.comp_def] using (Equiv.neg ℤ).hasSum_iff.2 (hasSum_value (d i).coins (fun n => (On.indep_compl (d i).on_kernel (o i n S₀)).symm) 0 0)

theorem morse (θ) : Morse (fun n => C.rank w (θ + n * π) G) fun n => C.split w (θ + n * π) G := by
  suffices ∀ J S₀ : Finset I, (∀ S, S \ J ≠ S₀ → (w S).1 = 0) → _ from this univ ∅ (by simp)
  intro J
  induction J using Finset.induction generalizing w with
  | empty => exact fun S₀ z => ⟨0, by simp [rank_corner s g (S₀ := S₀) (by simpa using z)]⟩
  | insert k J m ih =>
    intro S₀ z
    obtain ⟨R, r⟩ := morse_faces s g k θ
    obtain ⟨R₀, r₀⟩ := ih (stable_face s k false) S₀ fun S n => ite_eq_right_iff.2 fun _ => z S (by grind)
    obtain ⟨R₁, r₁⟩ := ih (stable_face s k true) (insert k S₀) fun S n => ite_eq_right_iff.2 fun _ => z S (by grind)
    have e θ : C.split w θ G = C.split (w.face k false) θ G + C.split (w.face k true) θ G := by
      rw [split, split, split, ← sum_add_distrib]; exact sum_congr rfl fun S _ => by by_cases t : k ∈ S <;> simp [table, face, t]
    exact ⟨fun n => R n + R₀ n + R₁ n, fun n => ⟨by linarith [(r n).1, (r₀ n).1, (r₁ n).1], by linarith [(r n).2, (r₀ n).2, (r₁ n).2, e (θ + n * π)]⟩⟩

theorem rank_le_split (θ) : C.rank w θ G ≤ C.split w θ G := by
  obtain ⟨R, r⟩ := morse s g θ
  have := r 0
  simp at this; linarith [(r 1).1]

omit s g [Complete Ω] [IsRich Ω] in
theorem eventually_split (C : CoinSiteAssignment Ω I) (w G) : ∀ᶠ θ in atBot ⊔ atTop, C.split w θ G = 0 := by
  have (S : Finset I) (m : ℤ) : ∀ᶠ θ in atBot ⊔ atTop, bump ((w S).2 - (θ - m * π)) = 0 :=
    ⟨(eventually_le_atBot ((w S).2 + m * π - π)).mono fun _ _ => bump_eq_zero (.inr (by linarith)),
      (eventually_ge_atTop ((w S).2 + m * π)).mono fun _ _ => bump_eq_zero (.inl (by linarith))⟩
  filter_upwards [eventually_all.2 fun S => G.degrees.eventually_all.2 fun m _ => this S m] with θ h
  exact sum_eq_zero fun S _ => sum_eq_zero fun m d => by simp [table, h S m d]

theorem eventually_rank : ∀ᶠ θ in atBot ⊔ atTop, C.rank w θ G = 0 :=
  (eventually_split C w G).mono fun θ h => (h ▸ rank_le_split s g θ).antisymm (rank_nonneg s g θ)

omit s g [Complete Ω] [IsRich Ω] in
theorem tendsto_steps (θ : ℝ) : Tendsto (fun n : ℤ => θ + n * π) cofinite (atBot ⊔ atTop) := Int.cofinite_eq ▸ Tendsto.sup_sup
  (tendsto_atBot_add_const_left _ _ ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const pi_pos))
  (tendsto_atTop_add_const_left _ _ (tendsto_intCast_atTop_atTop.atTop_mul_const pi_pos))

theorem finite_rank (θ : ℝ) : (Function.support fun n : ℤ => C.rank w (θ + n * π) G).Finite := tendsto_steps θ (eventually_rank s g)

omit s g [Complete Ω] [IsRich Ω] [Fintype I] in
theorem size_eq_sum (G : Cx Ω (Finset I)) (S) : G.size S = ∑ m ∈ G.degrees, G.h m S :=
  finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun _ n => h_eq_zero n S)

theorem sum_rank_le (θ : ℝ) (F : Finset ℤ) : ∑ n ∈ F, C.rank w (θ + n * π) G ≤ ∑ S, (w S).1 * (G.size S / C.unit S) := by
  grw [sum_le_sum fun n _ => rank_le_split s g _]
  simp only [split, size_eq_sum, sum_div, mul_sum]
  rw [sum_comm]; refine sum_le_sum fun S _ => ?_
  rw [sum_comm]; refine sum_le_sum fun m _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (mul_nonneg (modulus_nonneg s S) (div_nonneg (G.h_nonneg m S) (C.unit_pos S).le))
    (sum_bump_le ((w S).2 - θ + m * π) F))
  rw [mul_sum]; exact sum_congr rfl fun _ _ => by unfold table; ring_nf

end CoinSiteAssignment
end SteinbergForms.Descent
