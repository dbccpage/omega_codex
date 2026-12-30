import Gln.GaussianModel.Varieties.MarkedSpace.Pairing

noncomputable section
namespace GaussianVarieties.Marked
open GaussianCohomology Submodule GaussianFoundations.Laurent MulOpposite Matrix
open GaussianFoundations (Site)
variable {Λ C F J V V' V'' α β ι : Type} [Ring Λ] [Norm Λ] [Neumann Λ] [Ring C] [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [AddCommGroup V'']
  [Module Λ V''] [Fintype α] [Fintype β] [Fintype ι] [OpField F] {s : Finset J} {η η' : ℝ}

section
variable {x : Marked Λ C J V} {y : Marked Λ C J V'} {z : Marked Λ C J V''} {k k' : (Option J → C) → ℝ}

variable (x y s η k) in
def Maps : Prop := ∃ g, x.Linear y g ∧ x.loss y s g ≤ η ∧ ∀ w, rdim Λ ↥(x.solve s w ⊓ g.ker) ≤ k w

theorem Maps.mono (h : Maps s η x y k) (a : η ≤ η') (b : ∀ w, k w ≤ k' w) : Maps s η' x y k' := h.imp fun _ h => ⟨h.1, h.2.1.trans a, fun w => (h.2.2 w).trans (b w)⟩

theorem Linear.maps {g} (h : x.Linear y g) (l : ∀ j, ∀ v ∈ x.part j, g v ∈ y.part j) (i : ∀ v ∈ x.top, g v = 0 → v = 0) : Maps s 0 x y 0 :=
  ⟨g, h, (Finset.sum_eq_zero fun j _ => excess_eq_zero_of_le₂ (map_le_iff_le_comap.2 (l j))).le, fun w => by rw [(Submodule.eq_bot_iff (x.solve s w ⊓ g.ker)).2 fun v m => i v m.1.1 m.2]; simp⟩

variable [FinDim Λ x.top]

theorem Linear.exc_map_solve_le_two_mul_loss {g} (h : x.Linear y g) (w) : exc ((x.solve s w).map g) (y.solve s w) ≤ 2 * x.loss y s g := by
  rw [two_mul]
  refine excess_inf_le₃.trans (add_le_add ((excess_mono₄ (A := (x.part none).map g) (map_mono inf_le_left) le_rfl).trans (le_loss (j := none) (by simp)))
    ((excess_iInf_le₂ ..).trans (Finset.sum_le_sum fun j m => ?_)))
  have l : ((x.solve s w).map g).map (y.act (op (w j))) ≤ (x.top ⊓ x.cond j).map g := by
    rintro _ ⟨_, ⟨v, k, rfl⟩, rfl⟩; exact ⟨_, ⟨x.act_top _ k.1, (x.mem_solve.1 k).2 _ m⟩, h ..⟩
  rw [← excess_map_eq_excess_comap]; cases j; exacts [(excess_eq_zero_of_le₂ (l.trans (by simp))).trans_le excess_nonneg₅, excess_mono₄ (A := (x.part (some _)).map g) l inf_le_right]

theorem solve_pi (x : Marked Λ C J V) (w) : (x.pi ι).solve s w = .pi .univ fun _ => x.solve s w := by
  ext; simp [mem_solve, Option.forall, funext_iff]; grind

theorem rdim_solve_pi_eq_card_mul (w) : rdim Λ ((x.pi ι).solve s w) = Fintype.card ι * rdim Λ (x.solve s w) := by rw [solve_pi, rdim_submodule_pi_eq_sum]; simp

theorem Maps.pi (h : Maps s η x y k) : Maps s (Fintype.card ι * η) (x.pi ι) (y.pi ι) (Fintype.card ι * k ·) := by
  obtain ⟨g, l, a, b⟩ := h
  refine ⟨g.compLeft ι, fun _ _ => funext fun _ => l .., ?_, fun w => ?_⟩
  · grw [← a, loss, loss, Finset.mul_sum]; gcongr with j
    rw [← excess_pi₂]
    exact excess_mono₄ (map_le_iff_le_comap.2 fun r m i _ => mem_map_of_mem (by cases j <;> simp_all)) fun r m => by cases j <;> simp_all
  · dsimp only; grw [← b, solve_pi, realModuleDim_mono (A := .pi .univ (fun _ => x.solve s w) ⊓ (g.compLeft ι).ker) (B := .pi .univ fun _ : ι => x.solve s w ⊓ g.ker)
      fun r m i t => ⟨m.1 i t, congrFun m.2 i⟩, rdim_submodule_pi_eq_sum]; simp

variable [FinDim Λ y.top]

theorem Maps.solve_le (h : Maps s η x y k) (w) : rdim Λ (x.solve s w) ≤ rdim Λ (y.solve s w) + k w + 2 * η := by
  obtain ⟨g, l, a, b⟩ := h
  linarith [le_kernel (g := g) (B := y.solve s w) (le_refl (x.solve s w)), l.exc_map_solve_le_two_mul_loss (s := s) w, b w]

theorem Maps.trans (h : Maps s η x y k) (h' : Maps s η' y z k') : Maps s (η + η') x z fun w => k w + k' w + 2 * η := by
  obtain ⟨g, l, a, b⟩ := h; obtain ⟨g', l', a', b'⟩ := h'
  refine ⟨_, l'.comp l, (loss_comp (y := y)).trans (add_le_add a a'), fun w => ?_⟩
  let A := x.solve s w ⊓ (g' ∘ₗ g).ker
  have one : rdim Λ ↥(A ⊓ g.ker) ≤ _ := realModuleDim_mono (inf_le_inf_right _ inf_le_left)
  have two : exc (A.map g) (y.solve s w) ≤ _ := excess_mono₄ (map_mono inf_le_left) le_rfl
  have three : rdim Λ ↥(A.map g ⊓ y.solve s w) ≤ rdim Λ ↥(y.solve s w ⊓ g'.ker) := realModuleDim_mono fun _ ⟨⟨_, m, e⟩, k⟩ => ⟨k, e ▸ m.2⟩
  rw [exc] at two
  linarith [realModuleDim_inf_ker_add_map g A, l.exc_map_solve_le_two_mul_loss (s := s) w, b w, b' w]

end

variable [Countable J] [DecidableEq ι] [DecidableEq β] {κ : Option J → Type} [∀ j, Fintype (κ j)]

theorem exists_scalar_conj [Nonempty ι] (A : J → ι → ι → F) : ∃ (σ : Matrix ι ι F) (a : J → F), σ * σ = 1 ∧ ∀ k, diagonal (fun _ => a k) = σ * .of (A k) * σ := by
  obtain ⟨S, c, l⟩ := exists_lies A
  obtain ⟨E, T, u, _, d, o⟩ := FormsAsCovers.Hall.exists_units (R := F) (ι := ι) c
  have comm (k p q i j) := ((((l.apply k).apply p).apply q).apart (o i j) d).commute
  refine ⟨.of fun p q => E q p, fun k => ∑ q, ∑ p, E p q * A k p q, ?_, fun k => ?_⟩ <;> ext i j <;> by_cases h : i = j <;>
    simp [mul_apply, Finset.sum_mul, (comm ..).right_comm, u.mul, u.sum, h, Matrix.one_apply]

structure Folds (M : ∀ j, Matrix β (κ j) F) (f : Option J → F) (P : Matrix β ι F) (Q : Matrix ι β F) : Prop where
  left : Q * M none = 0
  right : P * diagonal (fun _ : ι => f none) = 0
  forth : ∃ X : Matrix (κ none) β F, P * Q = 1 - M none * X
  back : Q * P = 1 - diagonal fun _ => f none
  mark (j : J) : (∃ X : Matrix ι (κ j) F, Q * M j = diagonal (fun _ : ι => f j) * X) ∧ ∃ X : Matrix (κ j) ι F, diagonal (fun _ : ι => f j) = Q * M j * X

theorem exists_folds [Nonempty ι] (M : ∀ j, Matrix β (κ j) F) (h : Fintype.card β ≤ Fintype.card ι + mrank (M none)) : ∃ f P Q, Folds (ι := ι) M f P Q := by
  obtain ⟨X, e⟩ := exists_quasi_matrix (M none)
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - M none * X := ⟨_, rfl⟩
  have z : p * M none = 0 := by simp [hp, Matrix.sub_mul, e]
  have i : p * p = p := by nth_rw 2 [hp]; simp [Matrix.mul_sub, ← Matrix.mul_assoc, z]
  obtain ⟨P, Q, pq, l, r⟩ : ∃ (P : Matrix β ι F) (Q : Matrix ι β F), P * Q = p ∧ p * P = P ∧ Q * M none = 0 := by
    obtain ⟨P, Q, e⟩ := exists_factor_of_mrank_le (A := p) (D := (1 : Matrix ι ι F)) (by have := mrank_sylvester p (M none); simp [z] at this ⊢; linarith)
    rw [Matrix.mul_one] at e
    exact ⟨p * P, Q * p, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, e, i, i], by rw [← Matrix.mul_assoc, i], by simp [Matrix.mul_assoc, z]⟩
  choose Y hY using fun j : J => exists_quasi_matrix (Q * M j)
  obtain ⟨σ, f, ss, h⟩ := exists_scalar_conj (ι := ι) fun j : Option J => (j.elim (1 - Q * P) fun j => Q * M j * Y j : Matrix ι ι F)
  replace h (j) : diagonal (fun _ => f j) = σ * (j.elim (1 - Q * P) fun j => Q * M j * Y j) * σ := h j
  have s' {τ : Type} (A : Matrix ι τ F) : σ * (σ * A) = A := by simp [← Matrix.mul_assoc, ss]
  refine ⟨f, P * σ, σ * Q, by simp [Matrix.mul_assoc, r], ?_, ⟨X, by rw [Matrix.mul_assoc, s', pq, hp]⟩, by simp [h, mul_sub, sub_mul, ss, Matrix.mul_assoc],
    fun j => ⟨⟨σ * (Q * M j), by rw [h, Matrix.mul_assoc _ σ, s', Matrix.mul_assoc, Matrix.mul_assoc σ, Option.elim, hY]⟩, Y j * σ, by simp [h, Matrix.mul_assoc]⟩⟩
  rw [h, Matrix.mul_assoc P, Matrix.mul_assoc σ, s']; simp [← Matrix.mul_assoc, Matrix.mul_sub, pq, l]

theorem Folds.maps {M : ∀ j, Matrix β (κ j) F} {f P Q} (h : Folds (ι := ι) M f P Q) (x : Marked Λ F J V) {A : Set (β → V)}
    (mem : ∀ r, r ∈ A ↔ (∀ b, r b ∈ x.top) ∧ ∀ j ∈ s.insertNone, ∀ k, x.mat (M j) r k ∈ x.cond j) :
    (∀ r ∈ A, (∀ i, x.mat P r i ∈ x.solve s f) ∧ x.mat Q (x.mat P r) = r) ∧ ∀ v, (∀ i, v i ∈ x.solve s f) → x.mat Q v ∈ A ∧ x.mat P (x.mat Q v) = v := by
  have zero {α τ : Type} [Fintype α] (r) : x.mat (0 : Matrix α τ F) r = 0 := by ext; simp
  have sub {α : Type} [Fintype α] [DecidableEq α] (B : Matrix α α F) (r) : x.mat (1 - B) r = r - x.mat B r := by
    nth_rw 2 [← show x.mat 1 r = r by simp]; ext; simp [-mat_one]
  have mul {α β τ : Type} [Fintype α] [Fintype β] (B : Matrix α β F) (D : Matrix β τ F) (r) : x.mat D (x.mat B r) = x.mat (B * D) r := by rw [mat_mul]; rfl
  have stable {α τ : Type} [Fintype α] (B : Matrix α τ F) {j r} (h : ∀ a, r a ∈ x.cond j) (k) : x.mat B r k ∈ x.cond j := by
    rw [mat_apply, form_apply]; exact sum_mem fun a _ => x.act_cond _ (h a)
  have mark (j : J) (v) : (∀ k, x.mat (M j) (x.mat Q v) k ∈ x.cond j) ↔ ∀ i, x.mat (diagonal fun _ => f j) v i ∈ x.cond j :=
    let ⟨⟨X, a⟩, Y, b⟩ := h.mark j; ⟨fun m => by rw [b, ← mul, ← mul]; exact stable _ m, fun m => by rw [mul, a, ← mul]; exact stable _ m⟩
  simp only [mat_diagonal] at mark
  refine ⟨fun r m => ?_, fun v m => ⟨(mem _).2 ⟨fun _ => x.form_mem _ fun i => (m i).1, ?_⟩, ?_⟩⟩
  · obtain ⟨t, m⟩ := (mem r).1 m
    have e : x.mat Q (x.mat P r) = r := let ⟨X, e⟩ := h.forth; by rw [mul, e, sub, ← mul, show x.mat (M none) r = 0 from funext (m none (by simp))]; simp
    refine ⟨fun i => x.mem_solve.2 ⟨x.form_mem _ t, fun | none, _ => ?_ | some j, k => (mark j _).1 (e.symm ▸ m _ k) i⟩, e⟩
    have := mul P (diagonal fun _ => f none) r
    rw [h.right, zero, mat_diagonal] at this; exact congrFun this i
  · rintro (_ | j) k; exacts [fun _ => by rw [mul, h.left, zero]; rfl, (mark j v).2 fun i => (x.mem_solve.1 (m i)).2 _ k]
  · rw [mul, h.back, sub, sub_eq_self, mat_diagonal]; exact funext fun i => (x.mem_solve.1 (m i)).2 none (by simp)

theorem Folds.realDim_eq_of_folds {M : ∀ j, Matrix β (κ j) F} {f P Q} (h : Folds (ι := ι) M f P Q) (x : Marked Λ F J V) [FinDim Λ x.top] {A : Submodule Λ (β → V)}
    (mem : ∀ r, r ∈ A ↔ (∀ b, r b ∈ x.top) ∧ ∀ j ∈ s.insertNone, ∀ k, x.mat (M j) r k ∈ x.cond j) : rdim Λ A = Fintype.card ι * rdim Λ (x.solve s f) := by
  obtain ⟨a, b⟩ := h.maps (A := A) x mem
  rw [← rdim_solve_pi_eq_card_mul, solve_pi, ← realDim_map_eq₂ (g := x.mat Q) (A := .pi _ _) fun v m z => by rw [← (b v (m · trivial)).2, z, map_zero]]
  exact congrArg (fun A : Submodule Λ _ => rdim Λ A) (le_antisymm (fun r m => ⟨_, fun i _ => (a r m).1 i, (a r m).2⟩) (map_le_iff_le_comap.2 fun v m => (b v (m · trivial)).1))

omit [Countable J] in
theorem Conds.Uses.exists_tuple {W : Conds J F α} (u : W.Uses s) : ∃ w, ∀ {Λ V : Type} [Ring Λ] [Norm Λ] [Neumann Λ] [AddCommGroup V] [Module Λ V]
    (x : Marked Λ F J V) [FinDim Λ x.top], x.dim W = Fintype.card α * rdim Λ (x.solve s w) := by
  classical
  cases isEmpty_or_nonempty α
  · exact ⟨0, by simp [dim]⟩
  have (j : _) : Fintype {f // (j, f) ∈ W} := (u.1.preimage (Prod.mk_right_injective j).injOn).fintype
  obtain ⟨f, P, Q, h⟩ := exists_folds (ι := α) (J := s) (fun j => .of fun a (f : {f // (j.map (·.1), f) ∈ W}) => f.1 a) (by simp)
  obtain ⟨w, rfl⟩ := (Option.map_injective Subtype.val_injective).surjective_comp_right f
  refine ⟨w, fun x _ => (h.realDim_eq_of_folds (s := .univ) (x.reindex (·.1)) fun r => x.mem_sol.trans (and_congr_right' ⟨fun h j _ f => by cases j <;> exact h _ f.2, ?_⟩)).trans
    (congrArg (fun A : Submodule _ _ => _ * rdim _ A) (Submodule.ext fun v => by simp [mem_solve, Option.forall]))⟩
  rintro h ⟨_ | j, f⟩ m; exacts [h none (by simp) ⟨_, m⟩, h (some ⟨j, u.2 m⟩) (by simp) ⟨_, m⟩]

theorem exists_equations_off {od ev : Site ↪ Site} (cover : ∀ s, s ∈ Set.range od ∪ .range ev) {A : Submodule F (β → F)} (fg : A.FG)
    (h : ∀ c, ∀ v ∈ A, (v · * RamanujanBound.copyAlong od c) ∈ A) : ∃ M : Matrix β β F, ∀ v, v ∈ A ↔ v ᵥ* M.map (RamanujanBound.copyAlong ev) = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : β → β → F, ∀ v, v ∈ A ↔ ∀ k, ∑ b, v b * M b k = 0 := by
    obtain ⟨p, a, b⟩ := exists_retraction_of_fg fg
    obtain ⟨M, e⟩ := vecMulLinear_bijective.2 (p - .id)
    exact ⟨M, fun v => .trans (by rw [e]; exact .trans ⟨b v, (· ▸ a v)⟩ sub_eq_zero.symm) (funext_iff (f := M.vecMulLinear v) (g := 0))⟩
  obtain ⟨T, c, l⟩ := exists_lies M
  have big (e : Site ↪ Site) : (Set.range e \ T).Infinite := by
    obtain ⟨e', h⟩ := Angles.Exact.exists_onto_compl (c.preimage e.injective)
    exact (Set.infinite_range_of_injective (e'.trans e).2).mono (Set.range_subset_iff.2 fun a => ⟨⟨_, rfl⟩, h.le ⟨a, rfl⟩⟩)
  have keep {θ : F} (o : Lies (T ∩ .range ev)ᶜ θ) {v} (m : v ∈ A) : (v · * θ) ∈ A := by
    obtain ⟨g, fix, o⟩ := Formula.exists_move_into o c (big od) Set.disjoint_sdiff_right
    obtain ⟨a, e⟩ : g • θ ∈ (RamanujanBound.copyAlong od).range := (Angles.Exact.range_copy _).ge
      (o.mono <| Set.union_subset (fun s m => (cover s).resolve_right fun k => m.1 ⟨m.2, k⟩) Set.sdiff_subset)
    have f (b k) := ((l.apply b).apply k).fixed fix
    have := (hM _).1 (h a (g • v ·) ((hM _).2 fun k => by simpa [Finset.smul_sum, f] using congr(g • $((hM _).1 m k))))
    exact (hM _).2 fun k => MulAction.injective g (by simpa [Finset.smul_sum, f, e] using this k)
  obtain ⟨g, fix, o⟩ := Formula.exists_move_into l (c.mono (Set.inter_subset_left (t := .range ev))) (big ev) (by grind)
  choose N hN using fun b k => show g • M b k ∈ (RamanujanBound.copyAlong ev).range from (Angles.Exact.range_copy ev).ge (((o.apply b).apply k).mono (by grind))
  obtain ⟨n, sur⟩ := exists_surjective_nat (Option (β × β))
  obtain ⟨_, ⟨θ, rfl⟩, o, e⟩ := OpField.swaps g _ (fun i => (n i).elim 0 fun p => M p.1 p.2) (c.mono Set.inter_subset_left) fix
  replace e (b k) : θ * M b k = g • M b k * θ := let ⟨i, h⟩ := sur (b, k); by simpa [h] using e i
  refine ⟨.of N, fun v => .trans ⟨keep o, fun m => by
    simpa using keep (θ := ↑θ⁻¹) (o.of fun g e => Units.eq_inv_of_mul_eq_one_left (by rw [← e, ← smul_mul']; simp)) m⟩ ?_⟩
  simp [hM, funext_iff, vecMul, dotProduct, hN, mul_assoc, e]; simp [← mul_assoc, ← Finset.sum_mul]

theorem exists_even {A : Submodule F (β → F)} : A.FG → (∀ c, ∀ v ∈ A, (v · * odds c) ∈ A) → ∃ M : Matrix β β F, ∀ v, v ∈ A ↔ v ᵥ* M.map evens = 0 :=
  exists_equations_off (Angles.Exact.halves.surjective.forall.2 fun | .inl s => .inl ⟨s, rfl⟩ | .inr s => .inr ⟨s, rfl⟩)

variable [Module F V] {x : Marked F F J V}

variable (x) in
structure Plain : Prop where
  fg (j) : (x.part j).FG
  free : ∃ (β : Type) (_ : Fintype β) (a : V →ₗ[F] β → F) (b : (β → F) →ₗ[F] V), (∀ v ∈ x.top, b (a v) = v) ∧
    (∀ c v, a (x.act (op c) v) = (a v · * odds c)) ∧ ∀ c r, b (r · * odds c) = x.act (op c) (b r)

theorem Plain.finDim (h : x.Plain) : FinDim F x.top := have : Module.Finite F x.top := .of_fg (h.fg none); inferInstance

theorem Plain.exists_tuple [Nonempty ι] (h : x.Plain) (l : rdim F x.top ≤ Fintype.card ι) : ∃ f, ∀ s, Maps s 0 x ((ofTuple f).pi ι) 0 ∧ Maps s 0 ((ofTuple f).pi ι) x 0 := by
  classical
  obtain ⟨β, _, a, b, ba, la, lb⟩ := h.free
  choose M hM using fun j => exists_even ((h.fg j).map a) (by rintro c _ ⟨v, m, rfl⟩; exact ⟨_, x.act_part _ m, la ..⟩)
  obtain ⟨f, P, Q, k⟩ := exists_folds (ι := ι) M <| by
    have := realDim_ker_add_lrank ((M none).map evens).vecMulLinear
    rw [← show x.top.map a = ((M none).map evens).vecMulLinear.ker from Submodule.ext (hM none), realDim_map_eq₂ fun v m z => by rw [← ba v m, z, map_zero], ← mrank] at this
    simp at this; linarith
  have mul {α β τ : Type} [Fintype α] [Fintype β] (B : Matrix α β F) (D : Matrix β τ F) (r) : r ᵥ* B.map evens ᵥ* D.map evens = r ᵥ* (B * D).map evens := by simp
  have sub {α : Type} [Fintype α] [DecidableEq α] (B : Matrix α α F) (r) : r ᵥ* (1 - B).map evens = r - r ᵥ* B.map evens := by simp [Matrix.map_sub, vecMul_sub]
  have lin {α τ : Type} [Fintype α] (B : Matrix α τ F) (r : α → F) (c) : (r · * odds c) ᵥ* B.map evens = ((r ᵥ* B.map evens) · * odds c) := by
    ext; simp [vecMul, dotProduct, Finset.sum_mul, (commute_halves (F := F) ..).right_comm]
  have mem (j r) : r ∈ ((ofTuple f).pi ι).part j ↔ r ᵥ* (diagonal fun _ => f none).map evens = 0 ∧ r ᵥ* (diagonal fun _ => f j).map evens = 0 := by
    cases j <;> simp [funext_iff, -vecMul_diagonal_const, vecMul_diagonal]
  have forth {v} (m : v ∈ x.top) : a v ᵥ* P.map evens ᵥ* Q.map evens = a v := let ⟨X, e⟩ := k.forth; by rw [mul, e, sub, ← mul, (hM none _).1 (mem_map_of_mem m)]; simp
  have back {j r} (m : r ∈ ((ofTuple f).pi ι).part j) : r ᵥ* Q.map evens ∈ (x.part j).map a := (hM ..).2 <| by
    rw [mul]; cases j with
    | none => simp [k.left]
    | some j => obtain ⟨X, e⟩ := (k.mark j).1; rw [e, ← mul, ((mem ..).1 m).2, zero_vecMul]
  refine ⟨f, fun s => ⟨Linear.maps (g := (P.map evens).vecMulLinear ∘ₗ a) (fun c v => (congrArg (· ᵥ* _) (la c.unop v)).trans (lin ..)) (fun j v m => (mem ..).2 ?_)
    fun v m (z : a v ᵥ* _ = 0) => by rw [← ba v m, ← forth m, z]; simp,
    Linear.maps (g := b ∘ₗ (Q.map evens).vecMulLinear) (fun c r => (congrArg b (lin Q r c.unop)).trans (lb ..)) (fun j r m => ?_) fun r m (z : b (r ᵥ* _) = 0) => ?_⟩⟩
  · have t : a v ᵥ* P.map evens ᵥ* (diagonal fun _ => f none).map evens = 0 := by rw [mul, k.right]; simp
    refine ⟨t, ?_⟩; cases j with
    | none => exact t
    | some j => obtain ⟨X, e⟩ := (k.mark j).2; rw [e, ← mul, ← mul]; erw [forth m.1]; rw [(hM j _).1 (mem_map_of_mem m), zero_vecMul]
  · obtain ⟨v, m, e⟩ := back m; show b (r ᵥ* _) ∈ _; rwa [← e, ba v (x.part_le j m)]
  · obtain ⟨v, t, e⟩ := back (j := none) m
    rw [← e, ba v t] at z
    have := mul Q P r
    rw [← e, z, k.back, sub, ((mem none r).1 m).1] at this; simpa using this.symm

end GaussianVarieties.Marked
