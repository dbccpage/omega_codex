import Gln.GaussianModel.Foundations.Galois.LinearAlgebra

namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Equiv
variable {L N : Lin} [Sited N] {ι κ : Type} [Finite ι] [Finite κ] {R T : Set Site} {A : N.Sub ι}

def Sparse (R : Set Site) (A : N.Sub ι) : Prop :=
  ∀ ⦃κ : Type⦄ [Finite κ] ⦃X : N.Sub κ⦄ ⦃S⦄, On (R ∪ S) A → On (R ∪ Sᶜ) X → rk (A.tens X) ≤ rk A * rk X

omit [Sited N] in
theorem left_sorted (B : ℕ → N.Sub ι) (m k) : (sorted B m k).left κ = sorted (fun n => (B n).left κ) m k :=
  map_sorted (left κ) (by simp) (by simp) (fun _ _ => by rw [left_sup]) (fun _ _ => by rw [left_inf]) ..

theorem le_of_sorted {X : N.Sub κ} {p c : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ∀ m, ∃ (μ : Type) (_ : Finite μ) (_ : Nonempty μ) (B : ℕ → N.Sub μ),
    (∀ k, rk (sorted B m k) = Nat.card μ * binTail p m k) ∧ ∀ n < m, rk ((B n).tens X) = Nat.card μ * c) : c ≤ p * rk X := by
  have lim := ((show Continuous fun ε : ℝ => (p + ε) * rk X + ε * Nat.card κ by fun_prop).tendsto' 0 (p * rk X) (by simp)).mono_left
    (nhdsWithin_le_nhds (s := .Ioi 0))
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε e0 => ?_)
  obtain ⟨m, m0, big⟩ := ((eventually_gt_atTop 0).and (eventually_sum_min_binTail e0)).exists
  obtain ⟨μ, _, _, B, r, e⟩ := h m
  have n := Nat.card_pos (α := μ); have x := rk_nonneg X
  have sum := sum_rk_sorted (fun n => (B n).tens X) m
  rw [Finset.sum_congr rfl fun n l => e n (Finset.mem_range.1 l), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  have := sum.ge.trans <| le_trans (Finset.sum_le_sum fun k _ => le_min
    ((rk_mono (sorted_le (fun _ _ => inf_le_right) k.succ_pos)).trans (rk_right X).le)
    ((rk_mono (sorted_mono (Y := fun n => (B n).left κ) (fun _ _ => inf_le_left) _)).trans (by
      rw [← left_sorted, rk_left, r, mul_assoc])))
    (big p (Nat.card μ * rk X) (Nat.card κ * Nat.card μ) h0 h1 (by positivity) (by positivity))
  exact le_of_mul_le_mul_left (a := (m * Nat.card μ : ℝ)) (by linear_combination this) (by positivity)

theorem Sparse.of_off (r : R.Countable) (t : T.Countable) (h : ∀ {κ : Type} [Finite κ] {X : N.Sub κ} {U : Set Site}, U.Countable → Disjoint U T →
    On (R ∪ U) X → rk (A.tens X) ≤ rk A * rk X) : Sparse R A := by
  intro κ _ X S a x
  obtain ⟨V, l, v, a⟩ := On.exists_countable a
  obtain ⟨W, l', w, x⟩ := On.exists_countable x
  obtain ⟨g, f, d⟩ := exists_copy (T := W \ R) (r.union v) (w.mono fun _ h => h.1) t (by grind)
  have := h ((w.mono fun _ h => h.1).image g) d.symm (On.copy (On.mono x (by simp)) fun s m => f s (.inl m))
  rw [← (perm g).rk_eq, perm_tens, On.fixed a fun s m => f s (.inr m)]; simpa using this

theorem Sparse.of_copies {A : N.Sub Unit} (r : R.Countable) (t : T.Countable) (d : Disjoint R T) (h : ∀ g : ℕ → Perm Site, Copies R T g → ∀ m k,
    rk (sorted (fun n => perm (g n) A) m k ⊓ perm (g m) A) = rk (sorted (fun n => perm (g n) A) m k) * rk A) : Sparse R A := by
  refine .of_off r t fun {κ _ X U} u off x => ?_
  obtain ⟨g, c, -⟩ := exists_copies ℕ (r.union u) t t (d.union_left off)
  replace h := h g (c.mono Set.subset_union_left le_rfl)
  refine le_of_sorted (rk_nonneg A) (rk_le_one A) fun m => ⟨Unit, inferInstance, inferInstance, fun n => perm (g n) A, ?_, fun n _ => ?_⟩
  · induction m with
    | zero => rintro (_ | k) <;> simp
    | succ m ih =>
      rintro (_ | k); · simp
      have := rk_sup_add_inf (sorted (fun n => perm (g n) A) m (k + 1)) (sorted (fun n => perm (g n) A) m k ⊓ perm (g m) A)
      rw [← inf_assoc, inf_eq_left.2 (sorted_antitone _ m k.le_succ), h, h, ih, ih] at this
      rw [sorted_succ, binTail_succ]; linear_combination this
  · rw [← (perm (g n)).rk_eq (A.tens X), perm_tens, On.fixed x (c.fix n)]; simp

theorem Sparse.of_field [Tensor L] (r : R.Countable) (e : PartialRankEmbedding (On Rᶜ : Class L) N) {A : L.Sub ι} (a : On Rᶜ A)
    (hp : ∀ g : Perm Site, (∀ s ∈ R, g s = s) → e (perm g A) = perm g (e A)) : Sparse R (e A) := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable a
  refine .of_off r t fun {κ _ X U} u off x => ?_
  cases isEmpty_or_nonempty ι
  · simp [show e A = ⊥ from bot_unique fun _ _ => Subsingleton.elim ..]
  have n := Nat.card_pos (α := ι)
  obtain ⟨p, ep⟩ : ∃ p : ℝ, rk A = Nat.card ι * p := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨c, ec⟩ : ∃ c : ℝ, rk ((e A).tens X) = Nat.card ι * c := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  rw [e.rk_eq a, ep, ec, mul_assoc]; gcongr
  suffices ∀ m, ∃ (μ : Type) (_ : Finite μ) (_ : Nonempty μ) (B : ℕ → L.Sub μ), (∀ n, On Rᶜ (B n)) ∧
      (∀ k, rk (sorted B m k) = Nat.card μ * binTail p m k) ∧ ∀ n < m, rk ((e (B n)).tens X) = Nat.card μ * c by
    refine le_of_sorted (nonneg_of_mul_nonneg_right (ep ▸ rk_nonneg A) (by positivity))
      ((mul_le_iff_le_one_right (by positivity)).1 (ep ▸ rk_le_card A)) fun m => ?_
    obtain ⟨μ, _, _, B, o, s, q⟩ := this m
    refine ⟨μ, ‹_›, ‹_›, _, fun k => ?_, q⟩
    have := sorted_rel (X := B) (j := m) (fun X Y => On Rᶜ X ∧ e X = Y) (by simp) (by simp)
      (fun h k => ⟨(On _).sup h.1 k.1, by simp [h, k]⟩) (fun h k => ⟨(On _).inf h.1 k.1, by simp [h, k]⟩) (fun n _ => ⟨o n, rfl⟩) k
    rw [← this.2, e.rk_eq this.1, s]
  intro m
  induction m with
  | zero => exact ⟨Unit, inferInstance, inferInstance, fun _ => ⊥, by simp, by rintro (_ | k) <;> simp, by simp⟩
  | succ m ih =>
    obtain ⟨μ, _, _, B, b, s, q⟩ := ih
    obtain ⟨V, v, w⟩ := exists_on_family B
    obtain ⟨g, f, d⟩ := exists_copy (r.union u) t v ((disjoint_compl_right.mono_right l).union_left off)
    have f' s (m : s ∈ R) := f s (.inl m)
    have a' : On Rᶜ (perm g A) := by simpa only [g.image_compl, Site.image_of_fix f'] using On.image a g
    let B' n := if n = m then (perm g A).right μ else (B n).left ι
    have old k : sorted B' m k = (sorted B m k).left ι := by
      rw [left_sorted]; exact sorted_congr (fun n l => by simp [B', l.ne]) k
    have h k := rk_tens (On.indep ((On V).sorted (j := m) (k := k) fun n _ => w n) (On.image o g) d)
    refine ⟨μ × ι, inferInstance, inferInstance, B', fun n => by dsimp [B']; split <;> in_class, ?_, fun n l => ?_⟩
    · rintro (_ | k); · simp
      have := rk_sup_add_inf (sorted B' m (k + 1)) (sorted B' m k ⊓ B' m)
      rw [← sorted_succ, ← inf_assoc, inf_eq_left.2 (sorted_antitone _ m k.le_succ), old, old, show B' m = (perm g A).right μ by simp [B'],
        ← tens, ← tens, h, h, rk_left, s, s, Emb.rk_eq, ep] at this
      rw [binTail_succ, Nat.card_prod]; push_cast; linear_combination this
    · dsimp [B']; split
      · rw [e.map_right a', hp g f', ← On.fixed x f, ← Lax.map_right, ← perm_tens, Emb.rk_eq, ← top_tens, ← rk_reindex (.prodAssoc ..), tens_assoc]
        simp [ec, mul_assoc]
      · rw [e.map_left (b n), Nat.card_prod, Nat.cast_mul, mul_comm _ (Nat.card ι : ℝ), mul_assoc, ← q n (by omega), ← rk_left,
          ← rk_reindex (⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩ : (μ × ι) × κ ≃ (μ × κ) × ι)]
        congr 1; ext; simpa [forall_and] using and_congr forall_comm forall_comm

end GaussianFoundations.Galois
