import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.PositiveFlagPairings
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Basic
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.DeFinetti

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open GaussianFoundations.Flag Equiv Finset

variable {K : Lin} [Sited K] {P : Spins} {a b : ℝ} {m v : ℕ} {σ : RankOneConstantFlag K} {A B : Finset ℕ} {π π' : Perm ℕ}

def fresh (A : Finset ℕ) : ℕ := (Infinite.exists_notMem_finset A).choose

@[simp] theorem fresh_notMem (A) : fresh A ∉ A := (Infinite.exists_notMem_finset A).choose_spec

variable (P m σ) in
def marginal (A : Finset ℕ) : RankOneConstantFlag K :=
  if #A < m then shadow (P.sites A) (marginal (insert (fresh A) A))
  else img (perm (P.move (Classical.epsilon fun π : Perm ℕ => (range m).image π = A))) σ
termination_by m - #A
decreasing_by simp; omega

theorem exists_image_range (h : #A = m) : ∃ π : Perm ℕ, (range m).image π = A := by
  simpa [map_eq_image] using Perm.exists_map_finset_eq (range m) A (by simp [h])

theorem marginal_of_lt (l : #A < m) : marginal P m σ A = shadow (P.sites A) (marginal P m σ (insert (fresh A) A)) := by
  rw [marginal]; simp [l]

@[elab_as_elim] theorem downwards {p : ∀ A : Finset ℕ, #A ≤ m → Prop} (top : ∀ (π : Perm ℕ) l, p ((range m).image π) l)
    (step : ∀ A (l : #A < m), (∀ v (n : v ∉ A), p (insert v A) (by simpa [n])) → p A l.le) (A) (l : #A ≤ m) : p A l := by
  induction e : m - #A generalizing A with
  | zero => obtain ⟨π, rfl⟩ := exists_image_range (A := A) (m := m) (by omega); exact top ..
  | succ n ih => exact step A (by omega) fun v k => ih _ _ (by simp [k]; omega)

theorem img_move (π π') (y : RankOneConstantFlag K) : img (perm (P.move π)) (img (perm (P.move π')) y) = img (perm (P.move (π * π'))) y :=
  Flag.ext fun _ => P.move_move ..

theorem isState_move {A B : Set ℕ} {y : RankOneConstantFlag K} (h : IsState (P.sites A) y) (k : ∀ n ∈ A, π n ∈ B) : IsState (P.sites B) (img (perm (P.move π)) y) :=
  ⟨fun t => P.on_move (h.on t) k, IsWeight.map h.bounded _, ((Map.isEmb_ofEmb _).mean _).trans h.mean⟩

variable (h : P.Exchangeable a b m σ)
include h

theorem marginal_image_range (π : Perm ℕ) : marginal P m σ ((range m).image π) = img (perm (P.move π)) σ := by
  rw [marginal]; simp only [card_image_of_injective _ π.injective, card_range, lt_irrefl, ite_false]
  have e := Classical.epsilon_spec (p := fun k : Perm ℕ => (range m).image k = (range m).image π) ⟨π, rfl⟩
  generalize (Classical.epsilon _ : Perm ℕ) = k at e
  have lt (i : Fin m) : π⁻¹ (k i) < m := by
    obtain ⟨j, l, q⟩ := mem_image.1 (e ▸ mem_image_of_mem k (mem_range.2 i.2))
    simpa [← q] using l
  let f : Perm (Fin m) := .ofBijective (fun i => ⟨_, lt i⟩) (Finite.injective_iff_bijective.1 fun i j => by simp [Fin.val_inj])
  conv_rhs => rw [← h.symmetric f, img_move]
  exact Flag.ext fun t => P.on_congr (h.state.on t) fun n l => by simp [Spins.ofFin_of_lt f l]; simp [f]

theorem marginal_range : marginal P m σ (range m) = σ := by
  simpa [Flag.ext_iff] using marginal_image_range h 1

variable [Complete K]

theorem pos_marginal (l : #A ≤ m) : Pos (marginal P m σ A) := by
  induction A, l using downwards with
  | top π l =>
    obtain ⟨ε, p, s⟩ := h.positive; obtain ⟨c, s'⟩ := h.state.bounded
    exact marginal_image_range h π ▸ Pos.map ⟨ε, p, c, (s.and s').mono fun _ m => ⟨m.1, m.2.2⟩⟩ _
  | step A l ih =>
    obtain ⟨ε, p, c, s⟩ := ih _ (fresh_notMem A)
    exact marginal_of_lt (σ := σ) l ▸ ⟨ε, p, c, lawSupportedIn_shadow s _⟩

omit h in
theorem isState_shadow {S T U : Set Site} {y : RankOneConstantFlag K} (h : IsState U y) (l : T ∩ U ⊆ S) : IsState S (shadow T y) :=
  let ⟨c, s⟩ := h.bounded
  ⟨fun t => On.mono (shadow_on_inter s h.on T t) l, ⟨c, lawSupportedIn_shadow s _⟩, (mean_shadow s _).trans h.mean⟩

theorem isState_marginal (l : #A ≤ m) : IsState (P.sites A) (marginal P m σ A) := by
  induction A, l using downwards with
  | top π l => exact marginal_image_range h π ▸ isState_move h.state (by simp)
  | step A l ih => exact marginal_of_lt (σ := σ) l ▸ isState_shadow (ih _ (fresh_notMem A)) Set.inter_subset_left

private theorem shadow_aux (l : #A < m)
    (ih : ∀ π : Perm ℕ, marginal P m σ ((insert (fresh A) A).image π) = img (perm (P.move π)) (marginal P m σ (insert (fresh A) A)))
    (n : v ∉ A.image π) : shadow (P.sites (A.image π)) (marginal P m σ (insert v (A.image π))) = img (perm (P.move π)) (marginal P m σ A) := by
  let k := swap (π (fresh A)) v * π
  have e i (m : i ∈ A) : k i = π i := swap_apply_of_ne_of_ne (π.injective.ne (ne_of_mem_of_not_mem m (by simp)))
    (ne_of_mem_of_not_mem (mem_image_of_mem _ m) n)
  obtain ⟨_, -, _, s⟩ := pos_marginal h (A := insert (fresh A) A) (by simpa)
  rw [← image_congr e, ← show k (fresh A) = v by simp [k], ← image_insert, ih, coe_image, ← P.image_move, shadow_perm s, ← marginal_of_lt l]
  exact Flag.ext fun t => P.on_congr ((isState_marginal h l.le).on t) e

theorem marginal_image (l : #A ≤ m) (π : Perm ℕ) : marginal P m σ (A.image π) = img (perm (P.move π)) (marginal P m σ A) := by
  induction A, l using downwards generalizing π with
  | top k l => rw [image_image, ← Perm.coe_mul, marginal_image_range h, marginal_image_range h, img_move]
  | step A l ih => rw [marginal_of_lt (card_image_le.trans_lt l), shadow_aux h l (ih _ (by simp)) (fresh_notMem _)]

theorem shadow_marginal (l : #A < m) (n : v ∉ A) : shadow (P.sites A) (marginal P m σ (insert v A)) = marginal P m σ A := by
  simpa [Flag.ext_iff] using shadow_aux h (π := 1) (v := v) l (marginal_image h (by simpa)) (by simpa)

theorem marginal_bounds (l : #A < m) (n : v ∉ A) :
    ∃ τ, IsState (P.sites A) τ ∧ a • τ ≤ marginal P m σ (insert v A) ∧ marginal P m σ (insert v A) ≤ b • τ := by
  suffices ∀ B : Finset ℕ, #B ≤ m → v ∈ B → ∃ τ, IsState (P.sites (B \ {v})) τ ∧ a • τ ≤ marginal P m σ B ∧ marginal P m σ B ≤ b • τ by
    simpa [n] using this (insert v A) (by simpa [n]) (by simp)
  intro B l mem
  induction B, l using downwards with
  | top π l =>
    obtain ⟨u, hu, τ, s, l₁, l₂⟩ := h.bounds
    obtain ⟨v, hv, rfl⟩ := mem_image.1 mem
    have e : (range m).image π = (range m).image (π * swap u v : Perm ℕ) := by
      rw [Perm.coe_mul, ← image_image]; congr 1
      exact (eq_of_subset_of_card_le (by grind) (card_image_of_injective _ (swap u v).injective).ge).symm
    refine ⟨img (perm (P.move (π * swap u v))) τ, isState_move s (by simp; grind), ?_⟩
    rw [e, marginal_image_range h]; simp only [← Flag.map_smul]
    exact ⟨Flag.map_mono _ l₁, Flag.map_mono _ l₂⟩
  | step B l ih =>
    obtain ⟨τ, s, l₁, l₂⟩ := ih _ (fresh_notMem B) (by simp [mem])
    obtain ⟨_, -, _, k⟩ := pos_marginal h (A := insert (fresh B) B) (by simpa)
    obtain ⟨_, k'⟩ := s.bounded
    have q (c : ℝ) (y : RankOneConstantFlag K) : c • y = max c 0 • y := by simp [Flag.smul_def]
    refine ⟨shadow (P.sites B) τ, isState_shadow s (P.sites_inter .. ▸ P.sites_mono (by grind)), ?_⟩
    rw [q] at l₁ l₂
    rw [marginal_of_lt l, q a, q b, ← shadow_smul k' (by simp), ← shadow_smul k' (by simp)]
    exact ⟨shadow_mono (lawSupportedIn_const_smul k' (by simp)) k l₁ _, shadow_mono k (lawSupportedIn_const_smul k' (by simp)) l₂ _⟩

theorem pair_marginal_le (l : #(B ∪ A) ≤ m) {z : RankOneConstantFlag K} (o : ∀ t, On (P.sites B)ᶜ (z t)) :
    pair (marginal P m σ (B ∪ A)) z ≤ pair (marginal P m σ A) z := by
  induction B using Finset.induction with
  | empty => simp
  | insert v B _ ih =>
    rw [insert_union] at l ⊢
    refine le_trans ?_ (ih ((card_le_card (subset_insert ..)).trans l) fun t => P.off_mono (o t))
    by_cases n : v ∈ B ∪ A
    · rw [insert_eq_of_mem n]
    obtain ⟨_, -, _, s⟩ := pos_marginal h l
    rw [← shadow_marginal h (by rwa [card_insert_of_notMem n] at l) n]
    exact pair_le_shadow s (isState_marginal h l).on o (by rw [← Set.sdiff_eq_compl_inter, ← P.sites_diff]; exact P.sites_mono (by grind))

end GaussianFoundations.Nullstellensatz.DeFinettiTheory
