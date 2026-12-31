import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Hull
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Filter Topology

variable {K : Lin} {P Q ι : Type} [Finite ι] {w : Weight P} {w' : Weight Q} {N J J' X : K.Sub ι} {A A' : P → K.Sub ι} {B : Q → K.Sub ι}
  {Λ Λ' t : ℝ} {S : Set Site}

theorem exists_countable_sites [Sited K] [HasLim A] (n : On S N) (a : ∀ z, On S (A z)) : ∃ T ⊆ S, T.Countable ∧ On T N ∧ ∀ z, On T (A z) :=
  let ⟨T, c, b⟩ := HasLim.exists_on A
  let ⟨U, s, u, m⟩ := On.exists_countable n
  ⟨S ∩ T ∪ U, by simp [s], (c.mono Set.inter_subset_right).union u, On.inr m, fun z => On.inl (On.inter (a z) (b z))⟩

namespace Weight
section
variable [Ranked K]

theorem isMinimiser_of_le (i : J ≤ N) (h : exc N J + Λ * w.share A J ≤ w.hull Λ N A) : w.IsMinimiser Λ N A J := ⟨i, h.antisymm (w.hull_le ..)⟩

theorem isMinimiser_self : w.IsMinimiser Λ N A N ↔ w.deficit Λ N A = 0 :=
  ⟨fun h => by simp [deficit, ← h.eq], fun h => ⟨le_rfl, by simpa [deficit, sub_eq_zero] using h⟩⟩

namespace IsMinimiser
variable (h : w.IsMinimiser Λ N A J)
include h

theorem cost_minimiser_exc_add_share_le (X) : exc N J + Λ * w.share A J ≤ exc N X + Λ * w.share A X := h.eq ▸ w.hull_le ..

theorem tangent (Λ' : ℝ) : w.hull Λ' N A ≤ w.hull Λ N A + (Λ' - Λ) * w.share A J := by linarith [w.hull_le Λ' N A J, h.eq]

theorem corank_le_hull (l : 0 ≤ Λ := by positivity) : exc N J ≤ w.hull Λ N A := h.eq ▸ le_add_of_nonneg_right (mul_nonneg l (w.share_nonneg ..))

theorem mul_share_le : Λ * w.share A J ≤ w.hull Λ N A := by simp [← h.eq]

theorem mul_share_quot_le (Λ' : ℝ) : (Λ' - Λ) * (w.share A N - w.share A J) ≤ w.deficit Λ' N A - w.deficit Λ N A := by
  unfold deficit; linarith [h.tangent Λ']

theorem exc_le_mul_share (i : X ≤ N) : exc X J ≤ Λ * w.share (fun z => A z ⊔ J) X := by
  have := h.cost_minimiser_exc_add_share_le (X ⊔ J)
  rw [share_sup, sup_comm X J, exc_sup_eq_sub_of_le i] at this
  linarith

theorem minimiser_le_excess (X) (l : 0 ≤ Λ := by positivity) : Λ * w.share (fun z => A z ⊔ X) J ≤ exc J X := by
  have := h.cost_minimiser_exc_add_share_le (J ⊓ X)
  rw [excess_inf_eq_add₂, inf_eq_right.2 h.le] at this
  have e : w.share (A · ⊔ X) J ≤ w.share (A · ⊔ J ⊓ X) J := by gcongr; exact inf_le_right
  rw [w.share_quot (inf_le_left : J ⊓ X ≤ J)] at e
  nlinarith

theorem corank_le : exc N J ≤ Λ * (w.share A N - w.share A J) := w.share_quot h.le A ▸ h.exc_le_mul_share le_rfl

theorem hull_quot (i : X ≤ N) (p : Λ ≤ Λ') (l : 0 ≤ Λ := by positivity) : w.hull Λ' X (fun z => A z ⊔ J) = exc X J := by
  refine ((w.hull_le _ _ _ J).trans (by simp)).antisymm (w.le_hull_of_le (fun Y j => ?_) (l.trans p))
  nlinarith [h.exc_le_mul_share (j.trans i), excess_triangle₄ X Y J, w.share_nonneg (A · ⊔ J) Y]

theorem excess_le_hull (i : X ≤ N) (l : 0 ≤ Λ := by positivity) : exc X J ≤ w.hull Λ X A :=
  h.hull_quot i le_rfl l ▸ w.hull_mono le_rfl le_rfl fun _ => le_sup_left

theorem restrict (lo : J ≤ X) (hi : X ≤ N) : w.IsMinimiser Λ X A J := isMinimiser_of_le lo <| by
  linarith [w.hull_le_add_excess Λ N X A, h.eq, excess_of_ge₂ lo, excess_of_ge₂ hi, excess_of_ge₂ h.le]

theorem deficit_self : w.deficit Λ J A = 0 := isMinimiser_self.1 (h.restrict le_rfl h.le)

theorem hull_self (p : Λ' ≤ Λ) (a : ∀ z, A z ≤ A' z) (l : 0 ≤ Λ' := by positivity) : w.hull Λ' J A' = Λ' * w.share A' J :=
  (w.hull_le_mul ..).antisymm (sub_nonpos.1 ((w.deficit_mono p a).trans_eq h.deficit_self))

theorem split (Λ' : ℝ) (l' : 0 ≤ Λ' := by positivity) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ' N A = w.hull Λ' J A + w.hull Λ' N fun z => A z ⊔ J := by
  refine le_antisymm ?_ (w.hull_add_quot h.le A)
  obtain p | p := le_total Λ Λ'
  · rw [h.hull_quot le_rfl p]; exact w.hull_le_add_excess ..
  · rw [h.hull_self p fun _ => le_rfl, add_comm]; exact w.hull_le_quot_add N J A

theorem mul_excess_le₅ (i : X ≤ N) (p : Λ ≤ Λ') (l : 0 ≤ Λ := by positivity) : (Λ' - Λ) * exc X J ≤ Λ * w.deficit Λ' X A := by
  nlinarith [h.exc_le_mul_share i, w.mul_share_quot_le X J A (l.trans p)]

theorem sup_of_le (h' : w'.IsMinimiser Λ' X B J') (i : X ≤ N) (p : Λ * w.share (fun z => A z ⊔ J) J' ≤ Λ' * w'.share (fun z => B z ⊔ J) J')
    (l : 0 ≤ Λ' := by positivity) : w.IsMinimiser Λ N A (J' ⊔ J) := by
  refine isMinimiser_of_le (sup_le (h'.le.trans i) h.le) ?_
  rw [← h.eq, share_sup, sup_comm J' J, exc_sup_eq_sub_of_le (h'.le.trans i)]
  linarith [h'.minimiser_le_excess J]

theorem inf_of_le (h' : w'.IsMinimiser Λ' X B J') (i : X ≤ N) (p : Λ * w.share (fun z => A z ⊔ J) J' ≤ Λ' * w'.share (fun z => B z ⊔ J) J')
    (l : 0 ≤ Λ' := by positivity) : w'.IsMinimiser Λ' X B (J' ⊓ J) := by
  refine isMinimiser_of_le (inf_le_left.trans h'.le) ?_
  rw [← h'.eq, excess_inf_eq_add₂, inf_eq_right.2 h'.le]
  nlinarith [h.exc_le_mul_share (h'.le.trans i), w'.share_submodular B J' J, w'.share_sup B J' J]

theorem sup (h' : w.IsMinimiser Λ' X A' J') (p : Λ ≤ Λ') (i : X ≤ N) (a : ∀ z, A' z ≤ A z) (l : 0 ≤ Λ' := by positivity) : w.IsMinimiser Λ N A (J' ⊔ J) :=
  h.sup_of_le h' i (by gcongr; exacts [w.share_nonneg .., a _])

theorem inf (h' : w.IsMinimiser Λ' X A' J') (p : Λ ≤ Λ') (i : X ≤ N) (a : ∀ z, A' z ≤ A z) (l : 0 ≤ Λ' := by positivity) : w.IsMinimiser Λ' X A' (J' ⊓ J) :=
  h.inf_of_le h' i (by gcongr; exacts [w.share_nonneg .., a _])

theorem le_of_lt (h' : w.IsMinimiser Λ' X A' J') (p : Λ < Λ') (i : X ≤ N) (a : ∀ z, A' z ≤ A z) (l : 0 ≤ Λ := by positivity) : J' ≤ J := by
  have u := h.mul_excess_le₅ (h'.le.trans i) p.le
  grw [w.deficit_mono le_rfl a (l.trans p.le), h'.deficit_self] at u
  exact excess_eq_zero₂.1 (le_antisymm (by nlinarith) (exc_nonneg ..))

theorem layer (h' : w.IsMinimiser Λ' N A J') (t : ℝ) (z : 0 ≤ t := by positivity) (l : 0 ≤ Λ := by positivity) (l' : 0 ≤ Λ' := by positivity) :
    w.hull t J (fun z => A z ⊔ J') ∈ Set.Icc (min Λ t * w.share (fun z => A z ⊔ J') J) (min Λ' t * w.share (fun z => A z ⊔ J') J) := by
  constructor
  · rw [← h.hull_self (min_le_left ..) fun _ => le_sup_left]
    exact w.hull_mono_left _ (min_le_right ..) le_rfl
  obtain p | p := le_total Λ' t
  · rw [h'.hull_quot h.le p, min_eq_left p]; exact h'.exc_le_mul_share h.le
  · rw [min_eq_right p]; exact w.hull_le_mul ..

theorem exc_layer_mem_Icc (h' : w.IsMinimiser Λ' N A J') (i : J' ≤ J) : exc J J' ∈ Set.Icc (Λ * (w.share A J - w.share A J')) (Λ' * (w.share A J - w.share A J')) := by
  constructor <;> linarith [h.cost_minimiser_exc_add_share_le J', h'.cost_minimiser_exc_add_share_le J, excess_of_ge₂ i, excess_of_ge₂ h.le, excess_of_ge₂ h'.le]

end IsMinimiser

theorem hull_le_layers {J : ℕ → K.Sub ι} {δ : ℝ} (h : ∀ i : ℕ, w.IsMinimiser (i * δ) N A (J i)) (m : ℕ) : w.hull (m * δ) N A ≤
    ∑ i ∈ Finset.range m, i * δ * (w.share A (J i) - w.share A (J (i + 1))) + m * δ * w.share A (J m) + δ * (w.share A (J 0) - w.share A (J m)) := by
  induction m with
  | zero => simp
  | succ m e => have := (h m).tangent ((m + 1) * δ); rw [Finset.sum_range_succ]; push_cast; linarith

theorem _root_.RankTwoForms.supermodular_neg {f : K.Sub ι → ℝ} (N : K.Sub ι) (s : ∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y) (c : Continuous f := by fun_prop)
    (b : Bdd f := by fun_prop) : Supermodular (· ≤ N) fun X => -f X where
  nonempty := ⟨⊥, bot_le⟩
  sup := sup_le
  inf x _ := inf_le_left.trans x
  add_le {X Y} _ _ := by linarith [s X Y]
  closed _ := (isClosed_le continuous_id continuous_const).inter (isClosed_le continuous_const c.neg)
  bounded := b.imp fun _ h X _ => (neg_le_abs _).trans (h X)

variable (w)

theorem cost_supermodular_neg_exc_add_share (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ) : Supermodular (· ≤ N) fun J => -(exc N J + Λ * w.share A J) :=
  supermodular_neg N fun X Y => by
    have a := excess_submodular₄ N X N Y
    simp only [sup_idem, inf_idem] at a
    nlinarith [w.share_submodular A X Y]

theorem isMinimiser_iff (l : 0 ≤ Λ) : w.IsMinimiser Λ N A J ↔ IsMaximiser (· ≤ N) (fun J => -(exc N J + Λ * w.share A J)) J :=
  ⟨fun h => ⟨h.le, fun Y _ => neg_le_neg (h.cost_minimiser_exc_add_share_le Y)⟩, fun g => isMinimiser_of_le g.mem (w.le_hull_of_le fun _ i => neg_le_neg_iff.1 (g.le i))⟩

variable [Complete K]

@[irreducible] def minimiser (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) : K.Sub ι := greatestMax (· ≤ N) fun J => -(exc N J + Λ * w.share A J)

@[irreducible] def leastMinimiser (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) : K.Sub ι := leastMax (· ≤ N) fun J => -(exc N J + Λ * w.share A J)

theorem isMinimiser (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.IsMinimiser Λ N A (w.minimiser Λ N A) := by
  unfold minimiser; exact (w.isMinimiser_iff l).2 (w.cost_supermodular_neg_exc_add_share N A l).greatest

theorem isMinimiser_least (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.IsMinimiser Λ N A (w.leastMinimiser Λ N A) := by
  unfold leastMinimiser; exact (w.isMinimiser_iff l).2 (w.cost_supermodular_neg_exc_add_share N A l).least

@[simp] theorem minimiser_le (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) : w.minimiser Λ N A ≤ N := by unfold minimiser; exact iSup_le fun X => X.2.mem

variable {w} in
theorem IsMinimiser.le_minimiser (h : w.IsMinimiser Λ N A J) : J ≤ w.minimiser Λ N A := by
  unfold minimiser; exact IsMaximiser.le_greatestMax ⟨h.le, fun Y _ => neg_le_neg (h.cost_minimiser_exc_add_share_le Y)⟩

variable {w} in
theorem IsMinimiser.least_le (h : w.IsMinimiser Λ N A J) : w.leastMinimiser Λ N A ≤ J := by
  unfold leastMinimiser; exact IsMaximiser.leastMax_le ⟨h.le, fun Y _ => neg_le_neg (h.cost_minimiser_exc_add_share_le Y)⟩

@[gcongr] theorem minimiser_mono (p : Λ ≤ Λ') (i : X ≤ N) (a : ∀ z, A' z ≤ A z) (l : 0 ≤ Λ := by positivity) : w.minimiser Λ' X A' ≤ w.minimiser Λ N A :=
  have := l.trans p
  le_sup_left.trans ((w.isMinimiser Λ N A).sup (w.isMinimiser Λ' X A') p i a).le_minimiser

@[gcongr] theorem leastMinimiser_mono (p : Λ ≤ Λ') (i : X ≤ N) (a : ∀ z, A' z ≤ A z) (l : 0 ≤ Λ := by positivity) :
    w.leastMinimiser Λ' X A' ≤ w.leastMinimiser Λ N A :=
  have := l.trans p
  ((w.isMinimiser_least Λ N A).inf (w.isMinimiser_least Λ' X A') p i a).least_le.trans inf_le_right

theorem minimiser_anti (N : K.Sub ι) (A : P → K.Sub ι) (p : Λ ≤ Λ') (l : 0 ≤ Λ := by positivity) : w.minimiser Λ' N A ≤ w.minimiser Λ N A :=
  w.minimiser_mono p le_rfl fun _ => le_rfl

theorem minimiser_eq_self (h : w.deficit Λ N A = 0) : w.minimiser Λ N A = N := (w.minimiser_le ..).antisymm (isMinimiser_self.2 h).le_minimiser

@[simp] theorem minimiser_zero (N : K.Sub ι) (A : P → K.Sub ι) : w.minimiser 0 N A = N := w.minimiser_eq_self (by simp [deficit])

theorem hull_sub_le_of_le (p : Λ ≤ Λ') (i : X ≤ N) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ' X A - w.hull Λ X A ≤ w.hull Λ' N A - w.hull Λ N A := by
  obtain ⟨J, h⟩ : ∃ J, w.IsMinimiser Λ X A J := ⟨_, w.isMinimiser Λ X A⟩
  obtain ⟨J', h'⟩ : ∃ J, w.IsMinimiser Λ' N A J := ⟨_, w.isMinimiser Λ' N A (l.trans p)⟩
  have a := excess_submodular₄ X J N J'
  simp only [sup_eq_right.2 i, inf_eq_left.2 i] at a
  rw [← h.eq, ← h'.eq]
  nlinarith [w.hull_le Λ N A (J ⊔ J'), w.hull_le Λ' X A (J ⊓ J'), w.share_submodular A J J', w.share_le_share A (inf_le_right : J ⊓ J' ≤ J')]

def relations (N : K.Sub ι) (A : P → K.Sub ι) : K.Sub ι := ⨅ n : ℕ, w.minimiser n N A

theorem relations_le_minimiser (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.relations N A ≤ w.minimiser Λ N A :=
  (iInf_le _ ⌈Λ⌉₊).trans (w.minimiser_anti N A (Nat.le_ceil Λ))

@[simp] theorem relations_le (N : K.Sub ι) (A : P → K.Sub ι) : w.relations N A ≤ N := by simpa using w.relations_le_minimiser 0 N A

@[simp] theorem share_relations (N : K.Sub ι) (A : P → K.Sub ι) : w.share A (w.relations N A) = 0 := by
  refine (w.share_nonneg ..).antisymm' (ge_of_tendsto ((tendsto_const_nhds (x := rk N)).div_atTop tendsto_id) ((eventually_gt_atTop 0).mono fun Λ l => ?_))
  grw [w.relations_le_minimiser Λ N A, id, le_div_iff₀' l, (w.isMinimiser Λ N A).mul_share_le, hull_le_rk]

theorem le_relations : X ≤ w.relations N A ↔ X ≤ N ∧ w.share A X = 0 :=
  ⟨fun h => ⟨h.trans (w.relations_le ..), (w.share_nonneg ..).antisymm' (by simpa using w.share_le_share A h)⟩, fun ⟨i, h⟩ => le_iInf fun n =>
    (w.minimiser_eq_self (by simp [deficit, h, w.hull_eq_zero h n.cast_nonneg])).ge.trans (w.minimiser_mono le_rfl i fun z => le_refl (A z))⟩

theorem tendsto_minimiser (N : K.Sub ι) (A : P → K.Sub ι) : Tendsto (w.minimiser · N A) atTop (𝓝 (w.relations N A)) :=
  tendsto_iInf_of_eventually (fun n => (eventually_ge_atTop (n : ℝ)).mono fun _ p => w.minimiser_anti N A p)
    ((eventually_ge_atTop 0).mono fun Λ l => w.relations_le_minimiser Λ N A)

theorem hull_le_excess_relations (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) : w.hull Λ N A ≤ exc N (w.relations N A) := by
  simpa using w.hull_le Λ N A (w.relations N A)

theorem tendsto_hull (N : K.Sub ι) (A : P → K.Sub ι) : Tendsto (w.hull · N A) atTop (𝓝 (exc N (w.relations N A))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (((continuous_excess₃ continuous_const continuous_id).tendsto _).comp (w.tendsto_minimiser N A)) tendsto_const_nhds
    ((eventually_ge_atTop 0).mono fun Λ l => (w.isMinimiser Λ N A).corank_le_hull) (.of_forall (w.hull_le_excess_relations · N A))

end

variable [Sited K]

protected theorem IsMinimiser.perm (h : w.IsMinimiser Λ N A J) (g) : w.IsMinimiser Λ (perm g N) (fun z => perm g (A z)) (perm g J) :=
  ⟨by simp [h.le], by simp [h.eq]⟩

variable [Complete K] (w)

@[simp] theorem perm_minimiser (g) (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    perm g (w.minimiser Λ N A) = w.minimiser Λ (perm g N) fun z => perm g (A z) := ((w.isMinimiser Λ N A).perm g).le_minimiser.antisymm <| by
  simpa using (perm g).mono ((w.isMinimiser Λ (perm g N) fun z => perm g (A z)).perm g⁻¹).le_minimiser

@[simp] theorem perm_leastMinimiser (g) (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    perm g (w.leastMinimiser Λ N A) = w.leastMinimiser Λ (perm g N) fun z => perm g (A z) := ((w.isMinimiser_least Λ N A).perm g).least_le.antisymm' <| by
  simpa using (perm g).mono ((w.isMinimiser_least Λ (perm g N) fun z => perm g (A z)).perm g⁻¹).least_le

variable [HasLim A]

theorem on_minimiser (Λ : ℝ) (n : On S N) (a : ∀ z, On S (A z)) (l : 0 ≤ Λ := by positivity) : On S (w.minimiser Λ N A) := by
  obtain ⟨T, s, c, n, a⟩ := exists_countable_sites n a
  exact On.mono ((on_iff c).2 fun g f => by simp only [w.perm_minimiser g N A l, On.fixed n f, On.fixed (a _) f]) s

theorem on_leastMinimiser (Λ : ℝ) (n : On S N) (a : ∀ z, On S (A z)) (l : 0 ≤ Λ := by positivity) : On S (w.leastMinimiser Λ N A) := by
  obtain ⟨T, s, c, n, a⟩ := exists_countable_sites n a
  exact On.mono ((on_iff c).2 fun g f => by simp only [w.perm_leastMinimiser g N A l, On.fixed n f, On.fixed (a _) f]) s

theorem on_relations (n : On S N) (a : ∀ z, On S (A z)) : On S (w.relations N A) := on_iInf fun m : ℕ => w.on_minimiser m n a

end Weight
end RankTwoForms
