import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.SquareMatricesCost

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Half Half.Coef Matrix
open Fintype (card)

attribute [-instance] NumberField.IsCMField.starRing

variable [Datum] {σ : Scale} {ι κ : σ → Type} [∀ i, Fintype (ι i)] {𝕜 : Coef}

structure Cuts (Λ : ∀ i, Submodule 𝕜.int (ι i → Cl)) (c : ∀ i, Matrix (ι i) (ι i) Cl) : Prop where
  ord : OrdOver 𝕜 c
  iff : ∀ᶠ i in σ.𝒰, ∀ x ∈ 𝕜.cube _ 1, c i *ᵥ x ∈ 𝕜.cube _ 1 ↔ x ∈ Λ i

theorem mem_cube_one {n : Type} {x : n → Cl} : x ∈ 𝕜.cube n 1 ↔ ∀ u, x u ∈ 𝕜.int := by simp [mem_cube, mem_int']

theorem mulVec_mem {m n : Type} [Fintype n] {a : Matrix m n Cl} {x} (h : Entries 𝕜.int a) (k : x ∈ 𝕜.cube n 1) : a *ᵥ x ∈ 𝕜.cube m 1 :=
  mem_cube_one.2 (h.mulVec (mem_cube_one.1 k))

theorem exists_cuts {Λ : ∀ i, Submodule 𝕜.int (ι i → Cl)} (f : IsFull Λ) : ∃ c, Cuts Λ c := by
  classical
  obtain ⟨a, c, -, o, h⟩ := ((isOrdLat_cube (c := fun _ => 1)).inf Λ).exists_basis ((isFull_cube fun _ => one_ne_zero).inf f)
  refine ⟨c, o, h.mono fun i ⟨e, h⟩ x m => ?_⟩
  rw [← and_iff_right m (b := x ∈ Λ i), ← Submodule.mem_inf, ← e, mem_columns, mem_cube_one]
  exact ⟨fun k => ⟨_, k, by simp [h]⟩, fun ⟨y, k, e⟩ => by simpa [← e, mul_eq_one_comm.1 h] using k⟩

theorem isFull_comap {Λ : ∀ i, Submodule 𝕜.int (κ i → Cl)} {θ : ∀ i, Matrix (κ i) (ι i) Cl} :
    IsFull Λ → OrdOver 𝕜 θ → IsFull fun i => (Λ i).comap (𝕜.lin (θ i))
  | ⟨C, f⟩, ⟨⟨B, b⟩, k⟩ => ⟨C - B, by
    filter_upwards [f, b, k] with i f b k x m l
    exact f _ (Entries.mulVec k m) fun u => (Adic.norm_dotProduct_le (by positivity) (by positivity) (b u) l).trans_eq (by rw [← Real.exp_add]; ring_nf)⟩

omit [∀ i, Fintype (ι i)] in
theorem isFull_inf {β : Type} (s : Finset β) {Λ : β → ∀ i, Submodule 𝕜.int (ι i → Cl)} (f : ∀ j, IsFull (Λ j)) : IsFull fun i => s.inf (Λ · i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons j s _ h => simpa using (f j).inf h

variable [∀ i, Fintype (κ i)] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Finite α] (Y : α → K.Sub Unit)
  {Λ Λ₁ Λ₂ : α → ∀ i, Submodule 𝕜.int (ι i → Cl)} {p t : ℝ} {δ : σ → Cl}

def colength (Λ : α → ∀ i, Submodule 𝕜.int (ι i → Cl)) : ℝ := cost Y fun a => Classical.epsilon (Cuts (Λ a))

theorem exists_colength (f : ∀ a, IsFull (Λ a)) : ∃ c : α → _, (∀ a, Cuts (Λ a) (c a)) ∧ (∀ a, Ordinary (c a)) ∧ colength Y Λ = cost Y c :=
  have h (a) := Classical.epsilon_spec (exists_cuts (f a))
  ⟨_, h, fun a => (h a).ord.ordinary, rfl⟩

omit [∀ i, Fintype (ι i)] in
theorem opLen_smul (R : Chart ι) {c : α → ∀ i, Matrix (ι i) (ι i) Cl} (h : ∀ a, Ordinary (c a)) (o : OrdScalar δ) (e : ‖scalarOp K δ‖ = (ℓ : ℝ) ^ (-t)) :
    (opLen Y fun a => ordOp K R fun i => δ i • c a i) = len (ball t) (passes Y fun a => ordOp K R (c a)) := by
  simp only [ordOp_smul R o (h _), (commute_scalarOp δ _).eq, opLen_mul, Bop.lattice, act_scalarOp e, twist_ball, add_zero]

variable (s : IsSpace ι)
include s

theorem cost_colength_const_smul {c : α → ∀ i, Matrix (ι i) (ι i) Cl} (h : ∀ a, Ordinary (c a)) {k : Cl} (z : k ≠ 0) :
    (cost Y fun a i => k • c a i) = cost Y c := by
  classical
  obtain ⟨R, -, -, e⟩ := s.cost_exists_chart_markedLength_eq Y
  rw [e h, e fun a => by fun_prop, opLen_smul Y R h (.const k) (t := 0) (by simp [scalarOp_const, Algebra.algebraMap_eq_smul_one, Bop.norm_smul z]), opLen]

theorem colength_le (s' : IsSpace κ) (t : Tendsto (fun i => (card (ι i) / card (κ i) : ℝ)) σ.𝒰 (𝓝 p)) {θ : ∀ i, Matrix (κ i) (ι i) Cl}
    {Λ' : α → ∀ i, Submodule 𝕜.int (κ i → Cl)} (n : ∀ᶠ i in σ.𝒰, Entries 𝕜.int (θ i)) (f : ∀ a, IsFull (Λ a)) (f' : ∀ a, IsFull (Λ' a))
    (h : ∀ a, ∀ᶠ i in σ.𝒰, ∀ x ∈ 𝕜.cube _ 1, θ i *ᵥ x ∈ Λ' a i → x ∈ Λ a i) : p * colength Y Λ ≤ colength Y Λ' := by
  obtain ⟨⟨c, k, o, e⟩, c', k', -, e'⟩ := And.intro (exists_colength Y f) (exists_colength Y f')
  rw [e, e']
  refine mul_length_le_length_of_integral_for_cost Y s s' t n o (fun a => (k' a).ord) fun a => ?_
  filter_upwards [h a, (k a).iff, (k' a).iff, n] with i h k k' n x m
  rw [k x m, k' _ (mulVec_mem n m)]; exact h x m

theorem colength_le_add (f : ∀ a, IsFull (Λ a)) (f₁ : ∀ a, IsFull (Λ₁ a)) (f₂ : ∀ a, IsFull (Λ₂ a))
    (h : ∀ a, ∀ᶠ i in σ.𝒰, ∀ x ∈ 𝕜.cube _ 1, x ∈ Λ₁ a i → x ∈ Λ₂ a i → x ∈ Λ a i) : colength Y Λ ≤ colength Y Λ₁ + colength Y Λ₂ := by
  classical
  obtain ⟨c, k, o, e⟩ := exists_colength Y f
  obtain ⟨⟨c₁, k₁, o₁, e₁⟩, c₂, k₂, o₂, e₂⟩ := And.intro (exists_colength Y f₁) (exists_colength Y f₂)
  obtain ⟨R, -, off, r⟩ := s.cost_exists_chart_markedLength_eq Y
  rw [e, e₁, e₂, r o, r o₁, r o₂]
  have w := (within_passes Y fun a => ordOp K R (c₁ a)).inf (within_passes Y fun a => ordOp K R (c₂ a))
  refine ((len_mono_right _ (le_passes_of_controls Y off (fun a => (k₁ a).ord) (fun a => (k₂ a).ord) (fun a => ?_) inf_le_left
    (inf_le_of_right_le inf_le_left) (inf_le_of_right_le inf_le_right)) (.inf .rfl w)).trans_eq (len_inf ..)).trans (len_inf_le _ _ _ w)
  filter_upwards [h a, (k a).iff, (k₁ a).iff, (k₂ a).iff] with i h k k₁ k₂ x m
  rw [k x m, k₁ x m, k₂ x m]; exact h x m

theorem add_colength_le {θ : ∀ i, Matrix (ι i) (ι i) Cl} (n : ∀ i, Entries 𝕜.int (θ i)) (f : ∀ a, IsFull (Λ a)) (f₁ : ∀ a, IsFull (Λ₁ a))
    (f₂ : ∀ a, IsFull (Λ₂ a))
    (h : ∀ a, ∀ᶠ i in σ.𝒰, ∀ x ∈ 𝕜.cube _ 1, (x ∈ Λ a i → x ∈ Λ₁ a i) ∧ θ i *ᵥ x ∈ Λ₁ a i ∧ (θ i *ᵥ x ∈ Λ a i → x ∈ Λ₂ a i)) :
    colength Y Λ₁ + colength Y Λ₂ ≤ colength Y Λ := by
  classical
  obtain ⟨c, k, o, e⟩ := exists_colength Y f
  obtain ⟨⟨c₁, k₁, o₁, e₁⟩, c₂, k₂, o₂, e₂⟩ := And.intro (exists_colength Y f₁) (exists_colength Y f₂)
  obtain ⟨R, -, off, r⟩ := s.cost_exists_chart_markedLength_eq Y
  have t : OrdOver 𝕜 θ := .of_int (.of_forall n)
  have key {c d : α → ∀ i, Matrix (ι i) (ι i) Cl} (o : ∀ a, OrdOver 𝕜 (c a))
      (h : ∀ a, ∀ᶠ i in σ.𝒰, ∀ x ∈ 𝕜.cube _ 1, c a i *ᵥ x ∈ 𝕜.cube _ 1 → d a i *ᵥ x ∈ 𝕜.cube _ 1) :=
    le_passes_of_controls Y (c := d) off o o (fun a => (h a).mono fun _ h x m _ => h x m) inf_le_left inf_le_right inf_le_right
  have x := key (d := c₁) (fun a => (k a).ord) fun a => by
    filter_upwards [h a, (k a).iff, (k₁ a).iff] with i h k k₁ x m
    rw [k x m, k₁ x m]; exact (h x m).1
  have y := key (d := fun a i => c₁ a i * θ i) (fun _ => .one) fun a => by
    filter_upwards [h a, (k₁ a).iff] with i h k₁ x m _
    rw [← mulVec_mulVec, k₁ _ (mulVec_mem (n i) m)]; exact (h x m).2.1
  have z := key (d := c₂) (fun a => (k a).ord.mul t) fun a => by
    filter_upwards [h a, (k a).iff, (k₂ a).iff] with i h k k₂ x m
    rw [← mulVec_mulVec, k _ (mulVec_mem (n i) m), k₂ x m]; exact (h x m).2.2
  simp only [ordOp_mul R (o _) t.ordinary, ordOp_mul R (o₁ _) t.ordinary] at y z
  rw [inf_of_le_left (ball_le_passes Y _ fun _ => by simpa using norm_of_entries (𝕜 := 𝕜) R (.of_forall fun _ => .one)), passes_mul, ← act_le_iff] at y
  have w := within_passes Y fun a => ordOp K R (c a)
  have z := ((len_mono_right _ z (.inf .rfl (within_passes ..))).trans_eq (len_inf ..)).trans_eq (opLen_mul ..)
  rw [e, e₁, e₂, r o, r o₁, r o₂]
  have := len_eq_of_le_right (ball 0) x (.inf .rfl w)
  rw [len_inf, inf_comm _ (passes Y fun a => ordOp K R (c a)), len_inf_of_le inf_le_left] at this
  exact (add_le_add le_rfl (z.trans (len_mono_left (le_inf (Bop.norm_le_one_iff.1 (norm_of_entries R (.of_forall n))) y) _
    (inf_le_left.trans_within w)))).trans this.ge

theorem colength_le_of_smul (n : ∀ i, δ i ∈ 𝕜.int) (v : ‖scalarOp K δ‖ = (ℓ : ℝ) ^ (-t)) (p : 0 ≤ t) (f : ∀ a, IsFull (Λ a)) (f₁ : ∀ a, IsFull (Λ₁ a))
    (h : ∀ a i, ∀ x ∈ Λ₁ a i, δ i • x ∈ Λ a i) : colength Y Λ ≤ colength Y Λ₁ + t := by
  classical
  obtain ⟨⟨c, k, o, e⟩, c₁, k₁, -, e₁⟩ := And.intro (exists_colength Y f) (exists_colength Y f₁)
  obtain ⟨R, -, -, r⟩ := s.cost_exists_chart_markedLength_eq Y
  have d := OrdScalar.of_int 𝕜 n
  have := cost_colength_le_colength_of_square Y s (.of_forall fun _ => .one) (fun a => (o a).smul d) (fun a => (k₁ a).ord) fun a => by
    filter_upwards [(k a).iff, (k₁ a).iff] with i k k₁ x m
    rw [one_mulVec, k₁ x m, smul_mulVec, ← mulVec_smul, k (δ i • x) (Submodule.smul_mem _ ⟨_, n i⟩ m)]; exact h a i x
  rw [r fun a => (o a).smul d, opLen_smul Y R o d v] at this
  grw [e, e₁, r o, ← this, opLen, len_triangle _ (ball t) _ (ball_within_ball ..) ((ball_within_ball ..).trans (within_passes ..)), len_ball_ball p]
  simp [add_comm]

theorem colength_le_rank {q : ∀ i, Matrix (ι i) (ι i) Cl} (n : ∀ i, δ i ∈ 𝕜.int) (v : ‖scalarOp K δ‖ = (ℓ : ℝ) ^ (-t)) (p : 0 ≤ t)
    (int : ∀ᶠ i in σ.𝒰, Entries 𝕜.int (q i)) (f : ∀ a, IsFull (Λ a)) (h : ∀ a, ∀ᶠ i in σ.𝒰, ∀ x ∈ 𝕜.cube _ 1, δ i • x ∈ Λ a i) :
    (colength Y fun a i => (Λ a i).comap (𝕜.lin (q i))) ≤ t * ordRank q := by
  classical
  have oq := OrdOver.of_int int
  obtain ⟨⟨c, k, o, -⟩, c₁, k₁, o₁, e₁⟩ := And.intro (exists_colength Y f) (exists_colength Y fun a => isFull_comap (f a) oq)
  obtain ⟨R, one, off, r⟩ := s.cost_exists_chart_markedLength_eq Y
  have d := OrdScalar.of_int 𝕜 n
  have := cost_colength_le_colength_of_square Y s (.of_forall fun _ => .one) o₁ (fun a => (k a).ord.mul oq) fun a => by
    filter_upwards [(k a).iff, (k₁ a).iff, int] with i k k₁ int x m
    rw [one_mulVec, k₁ x m, ← mulVec_mulVec, k _ (mulVec_mem int m)]; exact id
  have l : ball 0 ≤ passes Y fun _ => ordOp K R fun _ => 1 := ball_le_passes Y _ (by simp [ordOp_eq_one.2 one])
  replace l := le_passes_of_controls Y (𝕜 := 𝕜) (c := fun a i => δ i • c a i) off (fun _ => .one) (fun _ => .one) (fun a => by
    filter_upwards [(k a).iff, h a] with i k h x m _ _
    rw [smul_mulVec, ← mulVec_smul, k (δ i • x) (Submodule.smul_mem _ ⟨_, n i⟩ m)]; exact h x m) le_rfl l l
  simp only [ordOp_smul R d (o _), (commute_scalarOp δ _).eq, passes_mul, ← act_le_iff, act_scalarOp v] at l
  grw [e₁, this, r fun a => (o a).mul oq.ordinary, ← rank_ordOp_of_one one oq.ordinary]
  simp only [ordOp_mul R (o _) oq.ordinary, opLen_mul]
  rw [Bop.rank, ← Bop.span_lattice]
  exact len_le_mul_rk p (by grw [Bop.norm_le_one_iff.1 (norm_of_entries R int), l])

theorem colength_inf_le {β : Type} (S : Finset β) {Λ : β → α → ∀ i, Submodule 𝕜.int (ι i → Cl)} (f : ∀ j a, IsFull (Λ j a)) :
    (colength Y fun a i => S.inf (Λ · a i)) ≤ ∑ j ∈ S, colength Y (Λ j) := by
  induction S using Finset.cons_induction with
  | empty =>
    simpa using colength_le_rank Y s (𝕜 := 𝕜) (δ := fun _ => 1) (Λ := fun _ _ => ⊤) (fun _ => one_mem _) (by simp) le_rfl (.of_forall fun _ => .zero)
      (fun _ => ⟨0, by simp⟩) (by simp)
  | cons j S _ h =>
    grw [Finset.sum_cons, ← h]
    exact colength_le_add Y s (fun a => isFull_inf _ (f · a)) (f j) (fun a => isFull_inf _ (f · a)) fun a => .of_forall fun i x _ m k => by
      rw [Finset.inf_cons]; exact ⟨m, k⟩

omit [Datum] in
theorem IsSpace.blocks (β : Type) [Fintype β] [Nonempty β] : IsSpace fun i => β × ι i := .prod ⟨.const _, .of_forall fun _ => ‹_›⟩ s

theorem sum_colength_le {β : Type} [Fintype β] [Nonempty β] (order : β → ℕ) {A : β → α → ∀ i, Submodule 𝕜.int (ι i → Cl)}
    {Λ : α → ∀ i, Submodule 𝕜.int (β × ι i → Cl)} (fA : ∀ j a, IsFull (A j a)) (f : ∀ a, IsFull (Λ a))
    (h : ∀ᶠ i in σ.𝒰, ∀ a j, ∀ x ∈ 𝕜.cube _ 1, (∀ u : β × ι i, order u.1 < order j → x u = 0) → x ∈ Λ a i → (fun u => x (j, u)) ∈ A j a i) :
    ∑ j, colength Y (A j) ≤ card β * colength Y Λ := by
  classical
  let P (S : Finset β) (i) : Matrix (β × ι i) (β × ι i) Cl := diagonal fun u => if u.1 ∈ S then 1 else 0
  let π (j : β) (i) : Matrix (ι i) (β × ι i) Cl := submatrix 1 (j, ·) id
  have iP (S i) : Entries 𝕜.int (P S i) := .diagonal fun _ => by split_ifs <;> simp
  have eP (S i x) : P S i *ᵥ x = fun u => if u.1 ∈ S then x u else 0 := by ext; simp [P, mulVec_diagonal]
  have eπ (j i x) : π j i *ᵥ x = fun u => x (j, u) := by ext; simp [π, mulVec, dotProduct, one_apply]
  have iπ (j i) : Entries 𝕜.int (π j i) := fun _ _ => Entries.one ..
  have fP (S a) := isFull_comap (f a) (.of_int (.of_forall (iP S)))
  have fπ (j a) := isFull_comap (fA j a) (.of_int (.of_forall (iπ j)))
  suffices ∀ S, (card β : ℝ)⁻¹ * ∑ j ∈ S, colength Y (A j) ≤ colength Y fun a i => (Λ a i).comap (𝕜.lin (P S i)) by
    rw [← inv_mul_le_iff₀ (by positivity)]
    convert this .univ; ext; simp [eP]
  refine fun S => S.induction_on_min_value order (by simp [colength, cost_markedLength_nonneg]) fun j S n l ih => ?_
  grw [Finset.sum_insert n, mul_add, ih, colength_le Y s (s.blocks β) (tendsto_const_nhds.congr' (s.nonempty.mono fun i _ => by simp; field_simp))
    (.of_forall fun i => (iπ j i).transpose) (fA j) (fπ j) fun a => .of_forall fun i x _ m => by
      rw [Submodule.mem_comap, lin_apply, eπ] at m; simpa [π, mulVec, dotProduct, one_apply] using m]
  refine add_colength_le Y (s.blocks β) (iP S) (fP _) (fπ j) (fP S) fun a => h.mono fun i h x m => ⟨fun k => ?_, ?_, fun k => ?_⟩
  · simpa [eP, eπ] using h a j _ (mulVec_mem (iP _ i) m) (fun u lt => by rw [eP]; exact ite_eq_right (by grind)) k
  · simp [eP, eπ, n, ← Pi.zero_def]
  · simp only [Submodule.mem_comap, lin_apply, eP] at k ⊢
    convert k using 2; grind

end SteinbergRankThree.Coordinates.Many.Length
