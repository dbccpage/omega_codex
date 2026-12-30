import Gln.GaussianModel.SteinbergRankThree.Labels.NormalBasis.Defs
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section

namespace SteinbergRankThree.NormalBasis
open GaussianFoundations GaussianFoundations.Galois Maass Set Filter Topology

variable {Γ H : Type} [Group Γ] [MulAction Γ H] [TopologicalSpace H] {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ρ : Γ → SitedFieldEmbedding Ω Ω}
  {S : Set Site} {X X' Y Y' : Ω.Sub Unit}

theorem excess_inf_sup_eq_mul_split (x : On S X) (x' : On S X') (y : On Sᶜ Y) (y' : On Sᶜ Y') : exc (X ⊓ Y) (X' ⊔ Y') = exc X X' * exc Y Y' := by
  have e (Q : Ω.Sub Unit) : Q.right Unit = Q.left Unit := by ext; simp
  have := excess_tensor₂ x x' y y'
  rw [Lin.Sub.tens, e, e, ← Lin.Sub.left_inf, ← Lin.Sub.left_sup, excess_left₂] at this
  simpa

theorem _root_.SteinbergRankThree.Separates.top_rich_of_separates (h : Separates H k ρ) : (⊤ : SubField Ω).Rich := ⟨h.packings.mono le_top, h.swaps.mono le_top le_rfl⟩

variable (H ρ) in
structure Equivariant where
  sites : Set Site
  countable : sites.Countable
  K : H → Ω.Sub Unit
  lies (g) : On sites (K g)
  q : ℝ
  pos : 0 < q
  continuous : Continuous K
  map (γ g) : ρ γ (K (γ • g)) = K g
  corank (g) : exc ⊤ (K g) = q

namespace Equivariant
variable (A B : Equivariant H ρ) {Z Z' Z₁ Z₂ : Set H} {η η' η₁ η₂ η₁' η₂' : ℝ}

def shift : Equiv.Perm Site := (Site.exists_disjoint B.countable A.countable).choose

theorem off (x : On B.sites X) : On A.sitesᶜ (perm (A.shift B) X) :=
  On.compl (On.image x _) (Site.exists_disjoint B.countable A.countable).choose_spec

instance instOne : One (Equivariant H ρ) := ⟨∅, countable_empty, fun _ => ⊥, by simp, 1, one_pos, continuous_const, by simp, by simp⟩

instance instMul : Mul (Equivariant H ρ) where
  mul A B := {
    sites := A.sites ∪ A.shift B '' B.sites
    countable := A.countable.union (B.countable.image _)
    K g := A.K g ⊔ perm (A.shift B) (B.K g)
    lies g := (On _).sup (On.inl (A.lies g)) (On.inr (On.image (B.lies g) _))
    q := A.q * B.q
    pos := mul_pos A.pos B.pos
    continuous := A.continuous.sup ((perm _).continuous.comp B.continuous)
    map γ g := by simp [A.map, B.map]
    corank g := by
      rw [← A.corank g, ← B.corank g, ← (perm (A.shift B)).excess_hom_eq ⊤ (B.K g), ← excess_inf_sup_eq_mul_split (On _).top (A.lies g) (A.off B (On _).top) (A.off B (B.lies g))]
      simp }

def cost : ℝ := -Real.log A.q

@[simp] theorem cost_equivariant_one_defect_eq_zero : (1 : Equivariant H ρ).cost = 0 := neg_eq_zero.2 Real.log_one

@[simp] theorem cost_additiveInvariant_mul : (A * B).cost = A.cost + B.cost := by
  rw [cost, cost, cost, ← neg_add, ← Real.log_mul A.pos.ne' B.pos.ne']; rfl

theorem excess_kernel_le₄ (X g) : exc X (A.K g) ≤ A.q := A.corank g ▸ excess_mono₃ le_top le_rfl

theorem excess_inf_perm_eq_mul (x : On A.sites X) (y : On B.sites Y) (g) : exc (X ⊓ perm (A.shift B) Y) ((A * B).K g) = exc X (A.K g) * exc Y (B.K g) :=
  (excess_inf_sup_eq_mul_split x (A.lies g) (A.off B y) (A.off B (B.lies g))).trans (by simp)

def Splits (Z Z' : Set H) (η η' : ℝ) : Prop :=
  ∃ R R', On A.sites R ∧ On A.sites R' ∧ R ⊔ R' = ⊤ ∧ (∀ g ∈ Z, exc R (A.K g) ≤ η * A.q) ∧ ∀ g ∈ Z', exc R' (A.K g) ≤ η' * A.q

theorem splits_empty : A.Splits ∅ Z 0 0 := ⟨⊤, ⊥, by simp [exc]⟩

namespace Splits
variable {A B}

theorem symm : A.Splits Z Z' η η' → A.Splits Z' Z η' η := fun ⟨R, R', o, o', e, a, b⟩ => ⟨R', R, o', o, sup_comm R R' ▸ e, b, a⟩

theorem mono (h : A.Splits Z Z' η₁ η₁') (l : η₁ ≤ η) (l' : η₁' ≤ η') : A.Splits Z Z' η η' := by
  obtain ⟨R, R', o, o', e, a, b⟩ := h
  have := A.pos
  exact ⟨R, R', o, o', e, fun g m => (a g m).trans (by gcongr), fun g m => (b g m).trans (by gcongr)⟩

theorem subset (s : Z ⊆ Z₁) : A.Splits Z₁ Z' η η' → A.Splits Z Z' η η' := fun ⟨R, R', o, o', e, a, b⟩ => ⟨R, R', o, o', e, fun g m => a g (s m), b⟩

theorem mul (h : A.Splits Z₁ Z' η₁ η₁') (h' : B.Splits Z₂ Z' η₂ η₂')
    (c : ∀ g ∈ Z, g ∈ Z₁ ∧ η₁ ≤ η ∨ g ∈ Z₂ ∧ η₂ ≤ η ∨ g ∈ Z₁ ∧ g ∈ Z₂ ∧ η₁ * η₂ ≤ η) : (A * B).Splits Z Z' η (η₁' + η₂') := by
  obtain ⟨X, X', x, x', e, a, a'⟩ := h
  obtain ⟨Y, Y', y, y', f, b, b'⟩ := h'
  have p := A.pos
  have p' := B.pos
  have q : (A * B).q = A.q * B.q := rfl
  refine ⟨X ⊓ perm (A.shift B) Y, X' ⊔ perm (A.shift B) Y', (On _).inf (On.inl x) (On.inr (On.image y _)),
    (On _).sup (On.inl x') (On.inr (On.image y' _)), eq_of_le_of_rk_le le_top ?_, fun g m => ?_, fun g m => ?_⟩
  · have h := excess_inf_sup_eq_mul_split x x' (A.off B y) (A.off B y')
    rw [Emb.excess_hom_eq, exc, exc, exc, e, f, (On.indep_compl x' (A.off B y')).rk_sup] at h
    simp at h ⊢; linarith
  · rw [A.excess_inf_perm_eq_mul B x y, q]
    have key {s t} (u : exc X (A.K g) ≤ s * A.q) (v : exc Y (B.K g) ≤ t * B.q) (l : s * t ≤ η) : exc X (A.K g) * exc Y (B.K g) ≤ η * (A.q * B.q) :=
      (mul_le_mul u v (by simp) ((exc_nonneg ..).trans u)).trans (by rw [mul_mul_mul_comm]; gcongr)
    obtain ⟨m, l⟩ | ⟨m, l⟩ | ⟨m, n, l⟩ := c g m
    · exact key (t := 1) (a g m) (by simp [excess_kernel_le₄]) (by simpa)
    · exact key (s := 1) (by simp [excess_kernel_le₄]) (b g m) (by simpa)
    · exact key (a g m) (b g n) l
  · have u := A.excess_inf_perm_eq_mul B x' (On _).top g
    have v := A.excess_inf_perm_eq_mul B (On _).top y' g
    simp only [Lax.map_top, inf_top_eq, top_inf_eq, corank] at u v
    grw [excess_sup_le₂, u, v, a' g m, b' g m, q]; linarith

theorem mul_right (h : A.Splits Z Z' η η') : (A * B).Splits Z Z' η η' := by simpa using h.mul B.splits_empty fun g m => .inl ⟨m, le_rfl⟩

theorem mul_left (h : B.Splits Z Z' η η') : (A * B).Splits Z Z' η η' := by simpa using A.splits_empty.mul h fun g m => .inr (.inl ⟨m, le_rfl⟩)

theorem times (h : A.Splits Z Z' η₁ η₁') (h' : B.Splits Z Z' η₂ η₂') : (A * B).Splits Z Z' (η₁ * η₂) (η₁' + η₂') :=
  h.mul h' fun _ m => .inr (.inr ⟨m, m, le_rfl⟩)

end Splits
end Equivariant

open Equivariant
variable {Z Z' Z₁ Z₂ : Set H}

variable (ρ) in
def Parted (Z Z' : Set H) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ A : Equivariant H ρ, A.cost ≤ C * 4 ^ n ∧ A.Splits Z Z' (C / 8 ^ n) (C / 8 ^ n)

theorem Parted.symm : Parted ρ Z Z' → Parted ρ Z' Z := fun ⟨C, c, h⟩ => ⟨C, c, fun n => (h n).imp fun _ a => ⟨a.1, a.2.symm⟩⟩

theorem Equivariant.Splits.parted {A : Equivariant H ρ} (h : A.Splits Z Z' 32⁻¹ 32⁻¹) : Parted ρ Z Z' := by
  have key (n : ℕ) : ∃ B : Equivariant H ρ, B.cost = A.cost * 4 ^ n ∧ B.Splits Z Z' (32⁻¹ / 8 ^ n) (32⁻¹ / 8 ^ n) := by
    induction n with
    | zero => exact ⟨A, by simpa⟩
    | succ n ih =>
      obtain ⟨B, c, s⟩ := ih
      have t := (s.times s).symm
      have l : (32⁻¹ / 8 ^ n : ℝ) ≤ 32⁻¹ := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
      have p : (0 : ℝ) ≤ 32⁻¹ / 8 ^ n := by positivity
      rw [pow_succ, pow_succ, ← div_div]
      exact ⟨_, by simp only [cost_additiveInvariant_mul, c]; ring, (t.times t).symm.mono (by nlinarith) (by nlinarith)⟩
  refine ⟨max A.cost 32⁻¹, by positivity, fun n => (key n).imp fun B ⟨c, s⟩ => ⟨?_, s.mono ?_ ?_⟩⟩ <;> (try rw [c]) <;> gcongr <;> simp

theorem parted_empty : Parted ρ ∅ Z := ⟨0, le_rfl, fun n => ⟨1, by simp [splits_empty]⟩⟩

theorem Parted.subset (s : Z ⊆ Z₁) : Parted ρ Z₁ Z' → Parted ρ Z Z' := fun ⟨C, c, h⟩ => ⟨C, c, fun n => (h n).imp fun _ a => ⟨a.1, a.2.subset s⟩⟩

theorem Parted.union : Parted ρ Z₁ Z → Parted ρ Z₂ Z → Parted ρ (Z₁ ∪ Z₂) Z := by
  rintro ⟨C, c, h⟩ ⟨D, d, h'⟩
  refine ⟨C + D, by positivity, fun n => ?_⟩
  obtain ⟨A, a, s⟩ := h n
  obtain ⟨B, b, t⟩ := h' n
  rw [add_div]
  exact ⟨A * B, by rw [cost_additiveInvariant_mul]; linarith, s.mul t fun g m =>
    m.imp (⟨·, le_add_of_nonneg_right (by positivity)⟩) fun m => .inl ⟨m, le_add_of_nonneg_left (by positivity)⟩⟩

variable [Complete Ω] [SecondCountableTopology H] (h : Separates H k ρ) (d : ∃ g : H, Dense (MulAction.orbit Γ g))
include h d

theorem exists_splits {g g' : H} (n : g ≠ g') : ∃ (A : Equivariant H ρ) (η : ℝ), η < 1 ∧ A.Splits {g} {g'} η 0 := by
  obtain ⟨K, c, m, n⟩ := h.separate n
  obtain ⟨o, d⟩ := d
  have r (x) : rk (K x) = rk (K o) :=
    congrFun ((continuous_rk.comp c).ext_on d continuous_const (by rintro _ ⟨γ, rfl⟩; rw [← m γ o]; simp)) x
  have l : rk (K g) < rk (K g ⊔ K g') := rk_strictMono (left_lt_sup.2 fun l => n (eq_of_le_of_rk_le l (by rw [r g, r g'])).symm)
  obtain ⟨C, -, i⟩ := h.top_rich_of_separates.exists_isCompl (X := K g ⊔ K g') auxiliaryOperator_top
  have e := rk_add_of_isCompl i
  rw [Nat.card_unique, Nat.cast_one] at e
  obtain ⟨S, s, oK⟩ := exists_on_of_continuous c
  obtain ⟨T, t, oC⟩ := exists_on C
  have p : 0 < 1 - rk (K g) := by linarith [rk_nonneg C]
  refine ⟨⟨S ∪ T, s.union t, K, fun x => On.inl (oK x), _, p, c, m, fun x => by simp [exc, r x, r g]⟩, rk C / (1 - rk (K g)),
    (div_lt_one p).2 (by linarith), K g ⊔ C, K g', (On _).sup (On.inl (oK g)) (On.inr oC), On.inl (oK g'),
    by rw [sup_right_comm, i.sup_eq_top], ?_, by simp⟩
  simpa [p.ne'] using (excess_sup_le₂ (K g) C (K g)).trans (by simpa using excess_le_rk₂ C (K g) : _ ≤ rk C)

theorem exists_parted {g g' : H} (n : g ≠ g') : ∃ U ∈ 𝓝 g, ∃ U' ∈ 𝓝 g', Parted ρ U U' := by
  obtain ⟨A, η, l, s⟩ := exists_splits h d n
  have key (n : ℕ) : ∃ B : Equivariant H ρ, B.Splits {g} {g'} (η ^ n) 0 := by
    induction n with
    | zero => exact ⟨A, ⊤, ⊥, by simp [excess_kernel_le₄, excess_eq_zero₂.2]⟩
    | succ n ih => obtain ⟨B, t⟩ := ih; exact ⟨B * A, by simpa [pow_succ] using t.times s⟩
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 32⁻¹) l
  obtain ⟨B, R, R', o, o', e, a, b⟩ := key n
  have p := B.pos
  have op (R) : IsOpen {x | exc R (B.K x) < 32⁻¹ * B.q} := isOpen_lt (continuous_excess₃ continuous_const B.continuous) continuous_const
  exact ⟨_, (op R).mem_nhds ((a g rfl).trans_lt (by gcongr)), _, (op R').mem_nhds ((b g' rfl).trans_lt (by linarith)),
    Splits.parted (A := B) ⟨R, R', o, o', e, fun _ m => le_of_lt m, fun _ m => le_of_lt m⟩⟩

theorem parted (c : IsCompact Z) (c' : IsCompact Z') (j : Disjoint Z Z') : Parted ρ Z Z' := by
  refine c.induction_on (p := (Parted ρ · Z')) parted_empty (fun _ _ => .subset) (fun _ _ => .union) fun g m => ?_
  obtain ⟨U, u, p⟩ := c'.induction_on (p := fun V => ∃ U ∈ 𝓝 g, Parted ρ V U) ⟨_, univ_mem, parted_empty⟩ (fun _ _ s ⟨U, u, p⟩ => ⟨U, u, p.subset s⟩)
    (fun _ _ ⟨U, u, p⟩ ⟨V, v, q⟩ => ⟨_, inter_mem u v, (p.symm.subset inter_subset_left).symm.union (q.symm.subset inter_subset_right).symm⟩)
    fun g' m' => let ⟨U, u, V, v, p⟩ := exists_parted h d (j.ne_of_mem m m'); ⟨V, nhdsWithin_le_nhds v, U, u, p.symm⟩
  exact ⟨U, nhdsWithin_le_nhds u, p.symm⟩

theorem exists_equivariant {α : Type} [Finite α] {Z Z' : α → Set H} (c : ∀ a, IsCompact (Z a)) (c' : ∀ a, IsCompact (Z' a))
    (j : ∀ a, Disjoint (Z a) (Z' a)) (b : ℝ) {δ : ℝ} (p : 0 < δ) :
    ∃ (A : Equivariant H ρ) (η : ℝ), 0 ≤ η ∧ η * (b + A.cost) ≤ δ ∧ ∀ a, A.Splits (Z a) (Z' a) η η := by
  have key (s : Finset α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ A : Equivariant H ρ, A.cost ≤ C * 4 ^ n ∧
      ∀ a ∈ s, A.Splits (Z a) (Z' a) (C / 8 ^ n) (C / 8 ^ n) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, le_rfl, fun _ => ⟨1, by simp⟩⟩
    | cons a s _ ih =>
      obtain ⟨C, _, x⟩ := parted h d (c a) (c' a) (j a)
      obtain ⟨D, _, y⟩ := ih
      refine ⟨C + D, by positivity, fun n => ?_⟩
      obtain ⟨A, _, s⟩ := x n
      obtain ⟨B, _, t⟩ := y n
      refine ⟨A * B, by rw [cost_additiveInvariant_mul]; linarith, (Finset.forall_mem_cons ..).2 ⟨s.mul_right.mono ?_ ?_, fun a m => (t a m).mul_left.mono ?_ ?_⟩⟩ <;>
        gcongr <;> linarith
  obtain ⟨C, _, x⟩ := key (@Finset.univ α (.ofFinite α))
  have t (r : ℝ) (l : 1 < r) (c : ℝ) := (tendsto_pow_atTop_atTop_of_one_lt l).const_div_atTop c
  obtain ⟨n, l⟩ := (((t 8 (by norm_num) (C * b)).add (t 2 one_lt_two (C * C))).eventually_le_const (by simpa : 0 + 0 < δ)).exists
  obtain ⟨A, a, s⟩ := x n
  refine ⟨A, C / 8 ^ n, by positivity, ?_, fun a => s a (by simp)⟩
  grw [a, ← l, show (8 : ℝ) ^ n = 2 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
  exact le_of_eq (by field_simp)

end SteinbergRankThree.NormalBasis
