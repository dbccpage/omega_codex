import Gln.Reciprocity.FontaineMazur.WittVectors.WindowsAtOneFrequency
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Group
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Existence

noncomputable section

open Finset CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine
open scoped NNReal RealInnerProductSpace Matrix

namespace FontaineMazurTheory.Witt

variable {I : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} (E : Elements S β) {N : I → ℕ}
  [∀ i, NeZero (N i)] {R R' : I → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (R' i)] (W : ∀ i, Stacks (R i) (N i) (P i))
  {m n m' n' ι : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [Fintype ι] {M : ∀ i, Matrix m n (R i)}
  {M' : ∀ i, Matrix m' n' (R i)} {a b : ∀ i, R i} {c : I → ℤ}

variable (S) in
theorem arrow (T : Matrix n' n ℤ) (hM : ∀ i, FreeRows (M i)) (hM' : ∀ i, FreeRows (M' i)) (C : ∀ i, Matrix m' m (R i))
    (eq : ∀ i, M' i * T.map (Int.cast : ℤ → R i) = C i * M i) :
    S.Arrow (fun i v => onResidues (N i) T v) (fun i => (W i).solutionGroupPoint (M i)) fun i => (W i).solutionGroupPoint (M' i) :=
  (S.short_const _).arrow fun i => (Points.shearDist_coneAdd_neg ..).trans_le
    ((W i).shearDist_le T (C i) (hM i) (hM' i) (eq i))

variable (S) in
theorem isCrudeSubgroup (hM : ∀ i, FreeRows (M i)) : S.IsCrudeSubgroup₂ fun i => (W i).solutionGroupPoint (M i) := by
  classical
  have one (i v) : onResidues (N i) (1 : Matrix n n ℤ) v = v := by ext; simp [Matrix.one_apply]
  constructor
  · simpa only [one, Stacks.crude_one_eq_zero] using arrow S W 1 (fun _ => freeRows_one) hM M (by simp)
  · simpa only [one] using arrow S W 1 hM hM 1 (by simp)
  · simpa only [one, Stacks.crude_empty_eq_neg] using arrow S W (1 : Matrix n n ℤ) hM (fun _ => freeRows_empty) 0 (by simp)

instance : S.IsCrudeSubgroup₂ fun i => (W i).solutionGroupPoint (graphRow (b i)) := isCrudeSubgroup S W fun _ => freeRows_graphRow _

omit [∀ i, NeZero (N i)] [Fintype n'] in
theorem proj_onResidues (T : Matrix n' n ℤ) (x : E.El fun i => n → ZMod (N i)) (k : n') :
    E.proj k (E.map (fun i => onResidues (N i) T) x) = ∑ j, T k j • E.proj j x := by
  rw [E.proj_map (fun i => ∑ j, T k j • Pi.evalAddMonoidHom (fun _ => ZMod (N i)) j) (by simp), E.sum_map]
  exact sum_congr rfl fun j _ => map_zsmul (E.eval x) (T k j) fun i => Pi.evalAddMonoidHom (fun _ => ZMod (N i)) j

open Classical in
def op (b : ∀ i, R i) : (E.El fun i => ZMod (N i)) →+ E.El fun i => ZMod (N i) :=
  if h : ∃ u, E.IsDefHom u ∧ ∀ x, (x ∈ E.group fun i => (W i).solutionGroupPoint (graphRow (b i))) ↔ u (E.proj 0 x) = E.proj 1 x
  then h.choose else 0

variable (S β) in
def Acts (b : ∀ i, R i) : Prop := S.Small fun i => (W i).loss (β i) 0 (b i)

variable (N) in
abbrev mulInt (c : I → ℤ) : (E.El fun i => ZMod (N i)) →+ E.El fun i => ZMod (N i) :=
  E.map fun i => .mulLeft (c i : ZMod (N i))

variable [S.Moderate fun i => ZMod (N i)]

instance : E.IsDefHom (op E W b) := by
  unfold op
  split_ifs with h
  exacts [h.choose_spec.1, inferInstance]

variable [∀ i, (β i).IsLocal]

theorem dim_group_crude_eq_mul_entropy (hM : ∀ i, FreeRows (M i)) : E.dim (E.group fun i => (W i).solutionGroupPoint (M i)) =
    (Fintype.card n - Fintype.card m) * E.entropy fun i => ZMod (N i) := by
  have := isCrudeSubgroup S W hM
  simp [E.dim_group, (W _).mass_crude_of_freeRows (hM _), Elements.entropy]

theorem dim_graphRow (b : ∀ i, R i) :
    E.dim (E.group fun i => (W i).solutionGroupPoint (graphRow (b i))) = E.entropy fun i => ZMod (N i) := by
  rw [dim_group_crude_eq_mul_entropy E W fun _ => freeRows_graphRow _]
  norm_num

theorem value_loss (j : Fin 2) (b : ∀ i, R i) : E.value (fun i => (W i).loss (β i) j (b i)) =
    E.dim ((E.group fun i => (W i).solutionGroupPoint (graphRow (b i))) ⊓ (E.proj j).ker) := by
  have total := E.dim_map_add (E.group fun i => (W i).solutionGroupPoint (graphRow (b i))) (E.proj j)
  have image := E.dim_map_group (fun i => (W i).solutionGroupPoint (graphRow (b i))) fun i => Pi.evalAddMonoidHom (fun _ => ZMod (N i)) j
  have eq (i) : (β i).pair ((P i).info (Pi.evalAddMonoidHom (fun _ : Fin 2 => ZMod (N i)) j)) ((W i).solutionGroupPoint (graphRow (b i))) =
      (W i).loss (β i) j (b i) - Real.log (Nat.card (ZMod (N i))) := by
    rw [Stacks.solutionGroupPoint, (β i).pair_coneAdd_neg, (P i).mass_info (isUniform_addMonoidHom _), logRange,
      Set.range_eq_univ.2 (by exact Function.surjective_eval j), Nat.card_univ]
    rfl
  simp only [eq, E.value_sub, E.eval_map] at image
  rw [dim_graphRow, Elements.entropy] at total
  linarith

variable {W}

theorem Acts.mem_iff (h : Acts S β W b) {x} :
    (x ∈ E.group fun i => (W i).solutionGroupPoint (graphRow (b i))) ↔ op E W b (E.proj 0 x) = E.proj 1 x := by
  have ex := E.exists_hom_of_dim _ (E.proj 0) (E.proj 1) (dim_graphRow E W b).ge (value_loss E W 0 b ▸ E.value_nonpos h)
    fun x h0 h1 => E.tuple_ext (by simp [Fin.forall_fin_two, h0, h1])
  rw [op, dif_pos ex]
  exact ex.choose_spec.2 x

theorem sum_op_eq_zero (hM : ∀ i, FreeRows (M i)) {b : ι → ∀ i, R i} (hb : ∀ t, Acts S β W (b t)) (s : ι → ℤ) (v : ι → n)
    (C : ∀ i, m → R i) (eq : ∀ i (z : n → R i), ∑ t, s t * (b t i * z (v t)) = C i ⬝ᵥ M i *ᵥ z)
    {x} (hx : x ∈ E.group fun i => (W i).solutionGroupPoint (M i)) : ∑ t, s t • op E W (b t) (E.proj (v t) x) = 0 := by
  classical
  let M' (i) : Matrix (m ⊕ ι) (n ⊕ ι) (R i) := .fromBlocks (M i) 0 (.of fun t j => if v t = j then -b t i else 0) 1
  have hM' (i) : FreeRows (M' i) := fun c h => by
    rw [Matrix.vecMul_fromBlocks, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at h
    have right : c ∘ .inr = 0 := by simpa using h.2
    rw [← Sum.elim_comp_inl_inr c, right, hM i (c ∘ .inl) (by simpa [right] using h.1), Sum.elim_zero_zero]
  have := isCrudeSubgroup S W hM
  have := isCrudeSubgroup S W hM'
  let T : Matrix n (n ⊕ ι) ℤ := .fromCols 1 0
  have first (y j) : E.proj j (E.map (fun i => onResidues (N i) T) y) = E.proj (.inl j) y := by
    simp [proj_onResidues, T, Matrix.one_apply]
  have graph {y} (hy : y ∈ E.group fun i => (W i).solutionGroupPoint (M' i)) (t) :
      op E W (b t) (E.proj (.inl (v t)) y) = E.proj (.inr t) y := by
    have := ((hb t).mem_iff E).1 (E.map_mem_group _ (arrow S W (.of ![Pi.single (.inl (v t)) 1, Pi.single (.inr t) 1]) hM'
      (fun i => freeRows_graphRow (b t i)) (fun _ => .of fun _ => Pi.single (.inr t) 1) fun i => by
        ext _ (j | j) <;> simp [Matrix.mul_apply, graphRow, M', Pi.single_apply, Matrix.one_apply, eq_comm]) hy)
    simpa [proj_onResidues, Pi.single_apply] using this
  obtain ⟨y, hy, rfl⟩ := E.surjOn_of_injOn (E.group fun i => (W i).solutionGroupPoint (M' i)) _ (E.map fun i => onResidues (N i) T)
    (fun _ => E.map_mem_group _ (arrow S W T hM' hM (fun _ => .fromCols 1 0) fun i => by
      simp [T, M', Matrix.fromCols_map, Matrix.fromCols_mul_fromBlocks]))
    (fun y hy zero => E.tuple_ext (by rintro (j | t) <;> simp [← graph hy, ← first, zero]))
    (by simp [dim_group_crude_eq_mul_entropy E W hM, dim_group_crude_eq_mul_entropy E W hM']) x hx
  have zero := E.map_mem_group _ (arrow S W (.of fun _ : Unit => Sum.elim (0 : n → ℤ) s) hM' (fun _ => freeRows_one)
    (fun i => .of fun _ => Sum.elim (C i) (s ·)) fun i => by
      ext _ (j | t)
      · have := eq i (Pi.single j 1)
        simp only [Matrix.mulVec_single_one, dotProduct, Matrix.col_apply] at this
        simp [Matrix.mul_apply, M', ← this, ← sum_add_distrib, Pi.single_apply, ite_add_ite]
      · simp [Matrix.mul_apply, M', Matrix.one_apply]) hy
  simp only [Stacks.crude_one_eq_zero, E.group_zero, AddSubgroup.mem_bot] at zero
  simp only [first, graph hy]
  simpa [proj_onResidues] using congrArg (E.proj ()) zero

theorem op_add (ha : Acts S β W a) (hb : Acts S β W b) (h : Acts S β W (a + b)) (x) :
    op E W (a + b) x = op E W a x + op E W b x := by
  have := sum_op_eq_zero E (W := W) (fun _ => freeRows_empty) (b := ![a, b, a + b]) (by simp [Fin.forall_fin_succ, *])
    ![1, 1, -1] (fun _ => ()) 0 (fun i z => by simp [Fin.sum_univ_three]; ring) (x := E.tuple fun _ => x)
    (by simp [Stacks.crude_empty_eq_neg])
  exact .symm (by simpa [Fin.sum_univ_three, add_neg_eq_zero] using this)

theorem op_mul (ha : Acts S β W a) (hb : Acts S β W b) (h : Acts S β W (a * b)) (x) :
    op E W (a * b) x = op E W a (op E W b x) := by
  have := sum_op_eq_zero E (W := W) (fun i => freeRows_graphRow (b i)) (b := ![a, a * b]) (by simp [Fin.forall_fin_succ, *])
    ![1, -1] ![1, 0] (fun i _ => a i) (fun i z => by simp [graphRow, Matrix.mulVec, dotProduct]; ring)
    (x := E.tuple ![x, op E W b x]) ((hb.mem_iff E).2 (by simp))
  exact .symm (by simpa [add_neg_eq_zero] using this)

theorem op_eq_sum [DecidableEq m] {Q : ∀ i, R i} {Ψ : ∀ i, Matrix m n (R i)} (regular : ∀ i c, c * Q i = 0 → c = 0)
    (hQ : Acts S β W Q) (hΨ : ∀ r j, Acts S β W (Ψ · r j)) {x} (hx : x ∈ E.group fun i => (W i).solutionGroupPoint (graphRows (Q i) (Ψ i)))
    (r : m) : op E W Q (E.proj (.inr r) x) = ∑ j, op E W (Ψ · r j) (E.proj (.inl j) x) := by
  have := sum_op_eq_zero E (W := W) (fun i => freeRows_graphRows (regular i) (Ψ i)) (ι := Option n)
    (b := (Option.elim · Q fun j => (Ψ · r j))) (by simp [Option.forall, hQ, hΨ]) (Option.elim · 1 fun _ => -1)
    (Option.elim · (.inr r) .inl) (fun _ => Pi.single r 1)
    (fun i z => by rw [single_dotProduct]; simp [graphRows, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, add_comm]) hx
  simpa [add_neg_eq_zero] using this

theorem mem_graphRows [DecidableEq m] {Q : ∀ i, R i} {Ψ : ∀ i, Matrix m n (R i)} (regular : ∀ i c, c * Q i = 0 → c = 0)
    (hQ : Acts S β W Q) (hΨ : ∀ r j, Acts S β W (Ψ · r j)) (inj : Function.Injective (op E W Q)) {x} :
    (x ∈ E.group fun i => (W i).solutionGroupPoint (graphRows (Q i) (Ψ i))) ↔
      ∀ r, op E W Q (E.proj (.inr r) x) = ∑ j, op E W (Ψ · r j) (E.proj (.inl j) x) := by
  refine ⟨op_eq_sum E regular hQ hΨ, fun h => ?_⟩
  have free (i) := freeRows_graphRows (regular i) (Ψ i)
  have := isCrudeSubgroup S W free
  let u : (E.El fun i => n ⊕ m → ZMod (N i)) →+ _ := E.each fun j => E.proj (.inl j)
  have unique {x y} (hy : y ∈ E.group fun i => (W i).solutionGroupPoint (graphRows (Q i) (Ψ i)))
      (h : ∀ r, op E W Q (E.proj (.inr r) x) = ∑ j, op E W (Ψ · r j) (E.proj (.inl j) x)) (eq : u y = u x) : y = x := by
    have left (j) : E.proj (.inl j) y = E.proj (.inl j) x := by simpa [u] using congrArg (E.proj j) eq
    exact E.tuple_ext (Sum.forall.2 ⟨left, fun r => inj (by simp only [h, op_eq_sum E regular hQ hΨ hy, left])⟩)
  obtain ⟨y, hy, eq⟩ := E.surjOn_of_injOn _ ⊤ u (fun _ _ => trivial) (fun y hy zero => unique hy (by simp) (by rw [zero, map_zero]))
    (by simp [dim_group_crude_eq_mul_entropy E W free]) (u x) trivial
  exact unique hy h eq ▸ hy

theorem op_congr {W' : ∀ i, Stacks (R' i) (N i) (P i)} {b' : ∀ i, R' i}
    (h : ∀ i, Same (β i) ((W i).point (graphRow (b i))) ((W' i).point (graphRow (b' i)))) : op E W b = op E W' b' := by
  have := E.group_eq_of_short_disagreement (fun i => (W i).solutionGroupPoint (graphRow (b i))) (fun i => (W' i).solutionGroupPoint (graphRow (b' i)))
    (by simpa only [Stacks.solutionGroupPoint, (h _).coneAdd_neg.dis_eq_zero_of_same] using S.short_const 0)
  rw [op, op, this]

theorem mem_of_isInt (h : ∀ i, (W i).IsInt (β i) (b i) (c i)) {x} :
    (x ∈ E.group fun i => (W i).solutionGroupPoint (graphRow (b i))) ↔ mulInt E N c (E.proj 0 x) = E.proj 1 x := by
  rw [E.group_eq_of_short_disagreement _ (fun i => (P i).subgroupPointNoise (line (N i) (c i)).ker) (by
    simpa only [Points.subgroupPointNoise_ker, Points.noise, Stacks.solutionGroupPoint, (Same.coneAdd_neg (h _)).dis_eq_zero_of_same] using S.short_const 0),
    E.group_subgroupPointNoise_ker, E.map_congr (g := fun i => Pi.evalAddMonoidHom (fun _ => ZMod (N i)) 1 -
      (AddMonoidHom.mulLeft (c i : ZMod (N i))).comp (Pi.evalAddMonoidHom (fun _ => ZMod (N i)) 0)) (by simp)]
  simp [sub_eq_zero, eq_comm (a := E.proj 1 x)]

omit [∀ i, (β i).IsLocal] in
theorem small_loss (h : ∀ i, (W i).HasIntPart (β i) (b i) (c i)) (j : Fin 2)
    (ker : j = 1 → S.Small fun i => Real.log (Nat.card (AddMonoidHom.mulLeft (c i : ZMod (N i))).ker)) :
    S.Small fun i => (W i).loss (β i) j (b i) := by
  choose β' _ le h using h
  refine (Scale.small_of_elements β' (f := fun i => (W i).loss (β' i) j (b i)) fun E => ?_).mono fun i => le ..
  rw [value_loss, E.dim_nonpos_iff, AddSubgroup.eq_bot_iff_forall]
  rintro x ⟨hx, zero : E.proj j x = 0⟩
  replace hx := (mem_of_isInt E h).1 hx
  suffices E.proj 0 x = 0 from E.tuple_ext (by simp [Fin.forall_fin_two, ← hx, this])
  fin_cases j
  · exact zero
  exact ((E.dim_nonpos_iff _).1 ((E.dim_ker_map _).trans_le (E.value_nonpos (ker rfl)))).le (hx.trans zero)

omit [∀ i, (β i).IsLocal] in
theorem acts_of_hasIntPart (h : ∀ i, (W i).HasIntPart (β i) (b i) (c i)) : Acts S β W b := small_loss h 0 (by simp)

theorem op_of_isInt (h : ∀ i, (W i).IsInt (β i) (b i) (c i)) : op E W b = mulInt E N c := by
  ext x
  simpa using ((acts_of_hasIntPart fun i => ⟨β i, inferInstance, fun _ _ => le_rfl, h i⟩).mem_iff E).1
    ((mem_of_isInt E h (x := E.tuple ![x, mulInt E N c x])).2 (by simp))

theorem Acts.injective (h : Acts S β W b) (small : E.value (fun i => (W i).loss (β i) 1 (b i)) ≤ 0) :
    Function.Injective (op E W b) := by
  rw [value_loss, E.dim_nonpos_iff, AddSubgroup.eq_bot_iff_forall] at small
  exact (injective_iff_map_eq_zero _).2 fun x zero => by
    simpa using congrArg (E.proj 0) (small (E.tuple ![x, 0]) ⟨(h.mem_iff E).2 (by simp [zero]), by simp⟩)

omit [∀ i, (β i).IsLocal] [∀ i, NeZero (N i)] in
theorem bijective_of_injective {u : (E.El fun i => ZMod (N i)) →+ E.El fun i => ZMod (N i)} [E.IsDefHom u]
    (h : Function.Injective u) : Function.Bijective u :=
  ⟨h, fun y => by simpa using E.surjOn_of_injOn ⊤ ⊤ u (by simp) (by simp [map_eq_zero_iff _ h]) le_rfl y trivial⟩

end FontaineMazurTheory.Witt
