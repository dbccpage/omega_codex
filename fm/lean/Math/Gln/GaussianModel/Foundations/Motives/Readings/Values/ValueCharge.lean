import Gln.GaussianModel.Foundations.Motives.Readings.Values.ChargedBits
import Gln.GaussianModel.Foundations.Motives.Readings.Probabilities

noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function Equiv _root_.GaussianFoundations.Flag Filter Topology
variable {L : Lin} [World L] {S T : Finset Site} {γ : Gate Site Bool} {g : Perm Site} {y z : L.SubspaceFlag}

structure Moves (γ : Gate Site Bool) (g : Perm Site) : Prop where
  finite : ∃ U : Finset Site, ∀ s ∉ U, g s = s
  eq (x) : γ.1 x ∘ g = x

theorem exists_moves (g : Perm Site) (T : Finset Site) : ∃ γ σ, Moves γ σ ∧ ∀ s ∈ T, σ s = g s := by
  obtain ⟨σ, U, f, e⟩ : ∃ (σ : Perm Site) (U : Finset Site), (∀ s ∉ U, σ s = s) ∧ ∀ s ∈ T, σ s = g s := by
    induction T using Finset.induction with
    | empty => exact ⟨1, ∅, by simp⟩
    | insert a T _ ih =>
      obtain ⟨σ, U, f, e⟩ := ih
      exact ⟨Equiv.swap (σ a) (g a) * σ, U ∪ {σ a, g a}, by simp; grind, by simp; grind [σ.injective, g.injective]⟩
  refine ⟨⟨σ.arrowCongr (.refl _), U, U.finite_toSet, fun x b m => congrArg x (σ.symm_apply_eq.2 (f b m).symm), fun e b m => e ?_⟩,
    σ, ⟨⟨U, f⟩, fun x => by ext; simp⟩, e⟩
  exact by_contra fun n => n (by rwa [← f _ n, apply_symm_apply])

theorem ones_eq (s) : ones T s = if s ∈ T then 1 else 0 := by simp [ones]

namespace Bits
variable (B : Bits L)

def total (T : Finset Site) : L.SubspaceFlag := B.q (ones T)

theorem centred_total : Centred T (B.total T) := (B.centred _).mono fun s => by simp [ones_eq]

theorem norm_total : ‖B.total T‖ ^ 2 = T.card := by
  rw [← pair_self, total, B.pair_q, Finsupp.sum_of_support_subset (s := T)] <;> simp [ones_eq, Finset.subset_iff]

inductive MidpointHull (T : Finset Site) : L.SubspaceFlag → Prop
  | gate {γ : Gate Site Bool} : (∀ x, EqOn (γ.1 x) x T) → MidpointHull T (B.gate γ • B.total T)
  | mid {y z : L.SubspaceFlag} : MidpointHull T y → MidpointHull T z → MidpointHull T (mid y z)

variable {B} in
theorem MidpointHull.centred (h : B.MidpointHull T z) : ∃ U : Finset Site, Centred U z := by
  induction h with
  | @gate γ => exact let ⟨U, h⟩ := Gate.exists_finset γ; ⟨T ∪ U, B.centred_gate_smul (h.mono (by simp)) (B.centred_total.mono (by simp))⟩
  | mid _ _ h k => exact let ⟨U, h⟩ := h; let ⟨V, k⟩ := k; ⟨U ∪ V, ((h.mono (by simp)).add (k.mono (by simp))).smul _⟩

variable {B} in
theorem MidpointHull.copy_eq (h : B.MidpointHull T z) (m : Moves γ g) : copy g z = B.gate γ • z := by
  induction h with
  | @gate δ =>
    obtain ⟨U, f⟩ := m.finite
    rw [B.copy_gate_smul (δ := γ * δ * γ⁻¹) (γ.1.surjective.forall.2 (by simp [m.eq])), total, B.copy_q, ← B.move_q _ f m.eq]; simp [mul_smul]
  | mid _ _ h k => rw [aut_mid, ← h, ← k]; exact (isEmb_copy g).map_mid ..

theorem midpointHull_of_carries (h : ∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) : B.MidpointHull T (B.gate γ • B.total S) := by
  have r : Reads (S.restrict : (Site → Bool) → _) T.card := .of_iff_gate_eqOn fun x y => restrict_eq_iff_eqOn.trans (h x y)
  obtain ⟨g, e⟩ := Perm.exists_map_finset_eq S T (((Reads.digits S).le r .rfl).antisymm (r.le (.digits S) .rfl))
  obtain ⟨δ, σ, ⟨⟨U, f⟩, m⟩, k⟩ := exists_moves g S
  replace e : σ '' S = T := by rw [image_congr k, ← e]; simp
  have key x y : EqOn x y T ↔ EqOn ((γ * δ⁻¹).1 x) ((γ * δ⁻¹).1 y) T := by
    obtain ⟨x, rfl⟩ := δ.1.surjective x; obtain ⟨y, rfl⟩ := δ.1.surjective y
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply, Perm.coe_inv, symm_apply_apply, ← h]
    rw [← e, ← eqOn_comp_right_iff, m, m]
  let F (a : T → Bool) := T.restrict ((γ * δ⁻¹).1 (updateFinset default T a))
  have app x : F (T.restrict x) = T.restrict ((γ * δ⁻¹).1 x) := by rw [restrict_eq_iff_eqOn, ← key, ← restrict_eq_iff_eqOn, restrict_update]
  have inj : Injective F := fun a b q => by rwa [restrict_eq_iff_eqOn, ← key, ← restrict_eq_iff_eqOn, restrict_update, restrict_update] at q
  let ρ := Gate.ofPerm T (.ofBijective F inj.bijective_of_finite)
  have : B.gate ρ • B.gate δ • B.total S = B.total T := by
    rw [total, B.move_q _ f m, show (ones S).equivMapDomain σ = ones T by ext s; simp [ones_eq, show s ∈ T ↔ _ from (Set.ext_iff.1 e s).symm]]
    exact B.gate_q (Gate.ofPerm_on _) (by simp +contextual [ones_eq])
  simpa [← this, mul_smul] using MidpointHull.gate (B := B) (T := T) (γ := γ * δ⁻¹ * ρ⁻¹) <| ρ.1.surjective.forall.2 fun x => by
    simp [← restrict_eq_iff_eqOn, ρ, app]

theorem exists_shortest (T) : ∃ v : L.SubspaceFlag, (∃ z : ℕ → L.SubspaceFlag, (∀ n, B.MidpointHull T (z n)) ∧ Converges z atTop v) ∧ ∀ z, B.MidpointHull T z → ‖v‖ ^ 2 ≤ pair z v := by
  obtain ⟨v, m, l⟩ := Curved.Strong.exists_min (F := fun a : Sq (L.Sub Unit) => d2 0 a.1 ^ 2) (C := closure {a | B.MidpointHull T a.1})
    (fun _ _ => d2_mid_sq_le ..) (((continuous_const (y := Sq.mk 0)).dist continuous_id).pow 2) (fun _ => sq_nonneg _)
    (fun a h b k => map_mem_closure₂ (f := Curved.Nonpos.mid) (Sq.continuous_smul.comp ((continuous_const (y := 2⁻¹)).prodMk Sq.continuous_add)) h k
      fun _ h _ k => MidpointHull.mid h k) isClosed_closure ⟨⟨_⟩, subset_closure (MidpointHull.gate (γ := 1) fun _ _ _ => rfl)⟩
  obtain ⟨z, h, t⟩ := mem_closure_iff_seq_limit.1 m
  refine ⟨v.1, ⟨_, h, converges_iff.2 t⟩, fun z h => ?_⟩
  have := l ⟨z⟩ (subset_closure h)
  simp [d2_sq] at this; linarith [Flag.pair_comm z v.1]

def value (T : Finset Site) : L.SubspaceFlag := (B.exists_shortest T).choose

theorem exists_converges (T) : ∃ z : ℕ → L.SubspaceFlag, (∀ n, B.MidpointHull T (z n)) ∧ Converges z atTop (B.value T) := (B.exists_shortest T).choose_spec.1

variable {B} in
theorem MidpointHull.le_pair (h : B.MidpointHull T z) : ‖B.value T‖ ^ 2 ≤ pair z (B.value T) := (B.exists_shortest T).choose_spec.2 z h

theorem le_pair_value {c} (τ : Aut L) (h : ∀ γ : Gate Site Bool, (∀ x, EqOn (γ.1 x) x T) → c ≤ pair (τ • B.gate γ • B.total T) y) :
    c ≤ pair (τ • B.value T) y := by
  obtain ⟨z, m, t⟩ := B.exists_converges T
  refine ge_of_tendsto' ((t.aut τ).pair (.const y)) fun n => (m n).rec (motive := fun z _ => c ≤ pair (τ • z) y) (h _) fun _ _ h k => ?_
  grw [aut_mid, ← le_pair_mid]; linarith

theorem gate_smul_value_of_eqOn_iff (h : ∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) : B.gate γ • B.value S = B.value T := by
  have key {S T : Finset Site} {γ : Gate Site Bool} (h : ∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) :
      ‖B.value T‖ ^ 2 ≤ pair (B.gate γ • B.value S) (B.value T) := B.le_pair_value _ fun δ k => by
    rw [← mul_smul, ← map_mul]
    refine (B.midpointHull_of_carries (S := S) (T := T) (γ := γ * δ) fun x y => Iff.trans ?_ (h (δ.1 x) (δ.1 y))).le_pair
    exact forall₂_congr fun _ m => by rw [k x m, k y m]
  have := key (S := T) (T := S) (γ := γ⁻¹) (by simp [h])
  rw [← pair_aut (B.gate γ), map_inv, smul_inv_smul, Flag.pair_comm] at this
  exact eq_of_le_pair (by rw [norm_aut]; linarith [key h])

theorem gate_smul_value_eq_self (k : ∀ x, EqOn (γ.1 x) x T) : B.gate γ • B.value T = B.value T :=
  B.gate_smul_value_of_eqOn_iff fun x y => forall₂_congr fun _ m => by rw [k x m, k y m]

theorem centred_value (T : Finset Site) : Centred T (B.value T) := by
  obtain ⟨z, m, t⟩ := B.exists_converges T
  choose U c using fun n => (m n).centred
  refine ⟨fun a => (on_iff T.countable_toSet).2 fun g f => ?_, t.isIn (closed_neutral _) (.of_forall fun n => (c n).neutral),
    tendsto_nhds_unique t.mean (by simp [(c _).mean])⟩
  refine DFunLike.congr_fun ((t.map (isEmb_copy g).toIsSpec).unique (Tendsto.congr (fun n => ?_) t)) a
  obtain ⟨γ, σ, k, e⟩ := exists_moves g (T ∪ U n)
  have : copy σ (z n) = copy g (z n) := Flag.ext fun a => On.congr ((c n).lies a) fun s h => e s (by simp_all)
  rw [← d2_aut (B.gate γ), ← (m n).copy_eq k, this, B.gate_smul_value_eq_self fun x s h => ?_]
  simpa [e s (by simp_all), f s h] using congrFun (k.eq x) s

theorem norm_le_pair (l : S ⊆ T) : ‖B.value S‖ ^ 2 ≤ pair (B.value T) (B.value S) := by
  rw [← one_smul (Aut L) (B.value T)]; refine B.le_pair_value _ fun γ k => ?_
  have e : B.total T = B.total S + B.total (T \ S) := .trans (congrArg B.q (by ext; simp [ones_eq]; grind)) (B.q_add ..)
  conv_rhs => rw [one_smul, ← B.gate_smul_value_eq_self fun x => (k x).mono l, pair_aut, e]
  grw [← le_pair_add_left, B.centred_total.pair (S := (T \ S : Finset Site)) (B.centred_value S) (by simp [disjoint_sdiff_left])]
  simpa using (MidpointHull.gate (B := B) (T := S) (γ := 1) fun _ _ _ => rfl).le_pair

def var (n : ℕ) : ℝ := ‖B.value (Infinite.exists_subset_card_eq Site n).choose‖ ^ 2

theorem law_value (c : S.card = T.card) : (B.value S).law = (B.value T).law := by
  obtain ⟨g, e⟩ := Perm.exists_map_finset_eq S T c
  obtain ⟨γ, σ, m, k⟩ := exists_moves g S
  rw [← B.gate_smul_value_of_eqOn_iff (γ := γ) (S := S) (T := T) fun x y => ?_, law_aut]
  rw [← e, Finset.coe_map, coe_toEmbedding, ← image_congr k, ← eqOn_comp_right_iff, m.eq, m.eq]

theorem norm_value (T) : ‖B.value T‖ ^ 2 = B.var T.card := by
  rw [var, Flag.norm_sq, Flag.norm_sq, B.law_value (Infinite.exists_subset_card_eq Site T.card).choose_spec]

theorem var_le (n) : B.var n ≤ n := by
  obtain ⟨T, rfl⟩ := Infinite.exists_subset_card_eq Site n
  have := (MidpointHull.gate (B := B) (T := T) (γ := 1) fun _ _ _ => rfl).le_pair
  rw [map_one, one_smul] at this
  linarith [sq_nonneg (d2 (B.total T) (B.value T)), d2_sq (B.total T) (B.value T), B.norm_value T, B.norm_total (T := T)]

theorem d2_value (l : S ⊆ T) : d2 (B.value S) (B.value T) ^ 2 ≤ B.var T.card - B.var S.card := by
  rw [d2_comm, d2_sq, ← norm_value, ← norm_value]; linarith [B.norm_le_pair l]

theorem d2_add_value (d : Disjoint S T) :
    d2 (B.value S + B.value T) (B.value (S ∪ T)) ^ 2 ≤ B.var (S.card + T.card) - B.var S.card - B.var T.card := by
  rw [d2_comm, d2_sq, Flag.norm_add_sq, (B.centred_value S).pair (B.centred_value T) (by simpa), ← Finset.card_union_of_disjoint d]
  grw [← le_pair_add_right, ← B.norm_le_pair Finset.subset_union_left, ← B.norm_le_pair Finset.subset_union_right]
  simp only [norm_value]; linarith

end Bits
end GaussianFoundations.Motives.Readings.Values
