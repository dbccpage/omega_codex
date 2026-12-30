import Gln.GaussianModel.SteinbergForms.Canonical.Forms.CommonPerfectVariety
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.FormAxioms

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent Round Pencil

set_option linter.unusedSectionVars false

variable {m : ℕ} {A a b : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Fintype a] [Fintype b] {S : Set Site}

theorem drop_insert (l l' : List Width) (w v) : drop m (l ++ w :: l') v = drop m (l ++ l') v - drop m (l ++ l') (v - w) := by
  induction l generalizing v with
  | nil => rfl
  | cons u l h => simp only [drop, List.cons_append, List.foldr_cons] at *; rw [h, h, sub_right_comm v]; ring

theorem drop_eq (l : List Width) (v) : drop m l (v + l.sum) = difference (vol m) l v := by
  induction l generalizing v with
  | nil => simp [drop, difference]
  | cons u l h => exact congrArg₂ (· - ·) (.trans (by simp [drop, add_assoc]) (h _)) (.trans (congrArg (drop m l) (by simp; abel)) (h _))

theorem rest_le {w : a → Width} {x : a → A} {u : b → Width} {y : b → A} (e : a → b) (h : ∀ i, u (e i) = w i ∧ y (e i) = x i) (v) : ℓ.rest u y v ≤ ℓ.rest w x v :=
  sub_le_sub_left (ℓ.sub id e (by simp [h]) (by simp [h])) _

abbrev more (w : b → Width) (x : b → A) (u : Width) (y : A) := ℓ.rest (Option.elim · u w) (Option.elim · y x)

theorem more_mul (w : b → Width) {x : b → A} {y z : A} {s t} (hx : ∀ i, x i ∈ form (w i)) (hy : y ∈ form s) (hz : z ∈ form t) (c : ∀ i, Commute (x i) y) (v) :
    more w x (s + t) (y * z) v ≤ more w x s y v + more w x t z (v - s) := by
  classical
  let C : Matrix (Option b) (b ⊕ Option b) A := fromCols (submatrix 1 id some) (of fun i j => i.elim (j.elim z x) 0)
  let u : b ⊕ Option b → Width := Sum.elim (v - w ·) (v - s - Option.elim · t w)
  have i := ℓ.sylvester (u := u) (v := (v - Option.elim · s w)) (of fun _ : Unit => (Option.elim · y x)) (C := C) (by
    rintro (_ | i) (j | _ | j) <;> simp [C, u, hx, hz, one_apply]; split <;> simp [*, Filtered.one_mem])
  have j := ℓ.two (f := C) (v := u) (u := (v - w ·)) (g := (1 : Matrix b b A)) (s := (v - s - Option.elim · t w)) (h := of fun _ : Unit => (Option.elim · z x)) some _
    (fun _ => none) .inr (.sub (e := .inl) fun _ => le_rfl) (fun _ _ => by rw [mul_apply]; simp [one_apply, C]) (fun _ _ => by rw [mul_apply]; simp [one_apply, C]) (by simp [C])
  have k := ℓ.le (u := u) (v := (v - Option.elim · (s + t) w)) (f := of fun _ : Unit => (Option.elim · (y * z) x)) (g := (of fun _ : Unit => (Option.elim · y x)) * C) 1
    (fromCols (submatrix 1 id some) (diagonal (Option.elim · 1 fun _ => y)))
    (by rintro (_ | i) (j | _ | j) <;> simp [u, one_apply, diagonal_apply]; exact one_form; all_goals split <;> simp [*, Filtered.one_mem])
    (by rw [Matrix.one_mul]; ext _ (j | _ | j) <;> simp only [mul_apply] <;> simp [C, one_apply, diagonal_apply, (c _).eq])
  simp only [Len.one, size, Fintype.sum_option, Option.elim_none, Option.elim_some] at i j
  simp only [more, Len.rest]; linarith

theorem more_spread (w : b → Width) (x : b → A) (y : A) (v : Width) {t : b → a → A} {u} (h : ∀ i k, t i k ∈ form u) :
    letI l := ℓ.len (fun s : Option (b × a) => v - s.elim 0 (w ·.1) - u) (of fun (_ : Unit) s => s.elim y fun s => x s.1 * t s.1 s.2)
    letI r := ℓ.len (v - Option.elim · u w) (of fun _ : Unit => (Option.elim · y x))
    l ≤ r ∧ ((∀ i, vol m (v - w i - u + u) ≤ ℓ.row (v - w i - u) (t i)) → r ≤ l) := by
  classical
  let V (s : Option (b × a)) := v - s.elim 0 (w ·.1) - u
  let C : Matrix (Option b) (Option (b × a)) A := of fun i s => if i = s.map (·.1) then s.elim 1 t.uncurry else 0
  have maps : Maps V (v - Option.elim · u w) C := fun i s => by
    dsimp [C]; split; swap; exact zero_mem _
    subst i; cases s <;> simp [V, Filtered.one_mem, Function.uncurry, h]
  rw [show of (fun (_ : Unit) (s : Option (b × a)) => s.elim y fun s => x s.1 * t s.1 s.2) = of (fun _ : Unit => (Option.elim · y x)) * C by
    ext _ (_ | _) <;> simp [mul_apply, C, Function.uncurry]]
  refine ⟨ℓ.right _ maps, fun l => ?_⟩
  have i := ℓ.sylvester (of fun _ : Unit => (Option.elim · y x)) maps
  have j := ℓ.two (f := C) (v := V) (u := fun _ => v - u) (g := (1 : Matrix Unit Unit A)) (s := V) (h := C.submatrix some id) (fun _ => none) _ some id
    (.sub (e := fun _ => none) (by simp [V])) (fun _ _ => by rw [mul_apply]; simp [one_apply, C]) (fun _ _ => by rw [mul_apply]; simp [one_apply, C]) fun _ _ => rfl
  have k := (sum_le_sum fun i _ => l i).trans (ℓ.triangle (f := C.submatrix some id) (v := V) (fun i _ => i) (fun i k => some (i, k)) (by simp +contextual [C]))
  simp only [size, Fintype.sum_option, Option.elim_none, Option.elim_some, ℓ.unit, sub_add_cancel] at i j k; linarith

variable [Constants A] [Common A]

theorem Dense.exists_more {q : (R A)ˣ} {u} (h : Dense q u) (c : S.Countable) (o : Lies Sᶜ q) {J : Type} [Fintype J] {b : J → Type} [∀ j, Fintype (b j)]
    (w : ∀ j, b j → Width) (x : ∀ j, b j → A) {y : J → A} (hy : ∀ j, y j ∈ form u) (off : Lies Sᶜ y) (on : ∀ j, Lies S (x j)) :
    ∃ z ∈ sec q u, Lies Sᶜ z ∧ ∀ j v, (∀ i, w j i + u ≤ v) → more (w j) (x j) u z v ≤ more (w j) (x j) u (y j) v := by
  classical
  obtain ⟨v, dense⟩ := TopologicalSpace.exists_dense_seq Width
  let Late j (v : Width) := ∀ i k, 0 < (v - w j i - u) k
  have (ε : ℝ) (e : 0 < ε) : ∃ z : Unit → A, (∀ i, z i ∈ sec q u) ∧ Lies Sᶜ z ∧ ∀ j : J × Fin ⌈ε⁻¹⌉₊, Late j.1 (v j.2) →
      more (w j.1) (x j.1) u (z ()) (v j.2) ≤ more (w j.1) (x j.1) u (y j.1) (v j.2) + ε := by
    let T := {j : J × Fin ⌈ε⁻¹⌉₊ // Late j.1 (v j.2)}
    obtain ⟨N, k⟩ := (eventually_all.2 fun p : Σ j : T, b j.1.1 => (Space.toric (A := A)).onto (p.1.2 p.2) h.1).exists
    choose t ht onto using k
    obtain ⟨g, far, -⟩ := exists_off c t t
    let V (j : T) (s : Option (b j.1.1 × Fin N)) := v j.1.2 - s.elim 0 (w _ ·.1) - u
    let P (j : T) (_ : Unit) (s : Option (b j.1.1 × Fin N)) : Option ((Σ j : T, b j.1.1) × Fin N) → A := s.elim (Pi.single none 1) fun s => Pi.single (some (⟨j, s.1⟩, s.2)) (x _ s.1)
    obtain ⟨z, hz, lies, l⟩ := h.general c o V (fun _ => 0) P (y := fun j s => s.elim (y j.1.1) fun s => g • t s.1 s.2) (fun _ => Option.rec (hy _) fun _ => smul_form g (ht ..))
      (lies_pi.2 fun _ => lies_pi.2 (Option.rec (off.apply _) fun s => (far.apply s.1).apply s.2)) e fun j _ => .inr ⟨rfl, (on j.1.1).of fun g e => by
        ext (_ | s) <;> simp [P, Pi.single_apply, show ∀ i, g • x j.1.1 i = _ from congrFun e]⟩
    refine ⟨fun _ => z none, fun _ => hz _, lies_pi.2 fun _ => lies.apply _, fun j late => ?_⟩
    have eq z : eval 0 (P ⟨j, late⟩) z = of fun _ s => s.elim (z none) fun s => x _ s.1 * z (some (⟨⟨j, late⟩, s.1⟩, s.2)) := by ext _ (_ | _) <;> simp [eval, P]
    replace l := l ⟨j, late⟩; rw [eq, eq] at l
    have i := (more_spread (w j.1) (x j.1) (z none) (v j.2) fun i k => (hz (some (⟨⟨j, late⟩, i⟩, k))).2).1
    have k := (more_spread (w j.1) (x j.1) (y j.1) (v j.2) fun i k => smul_form g (ht ⟨⟨j, late⟩, i⟩ k)).2 fun i => (onto ⟨⟨j, late⟩, i⟩).trans (row_smul ..).ge
    have := k.trans (l.trans (add_le_add_left i ε))
    simp only [more, Len.rest]; linarith
  choose! z hz on l using this
  have k j n (late : Late j (v n)) : ∀ᶠ Λ in lim, more (w j) (x j) u (limForm Λ (z · ())) (v n) ≤ more (w j) (x j) u (y j) (v n) := by
    obtain ⟨t, -, f⟩ := exists_width (of fun _ : Unit => x j)
    filter_upwards [eventually_all.2 fun i => Lim.form_const (x j i), Lim.len (x := fun ε => of fun _ : Unit => (Option.elim · (z ε ()) (x j))) (w := u ⊔ dg t)
      (fun ε p _ => Option.rec (Lim.wide (widen (hz ε p ()).2 le_sup_left) p) fun i => Lim.wide (widen (f () i) le_sup_right) p) (v n - Option.elim · u (w j))] with Λ e k
    have := k.above (f := (ℓ.len (v n - Option.elim · u (w j)) (of fun _ : Unit => (Option.elim · (y j) (x j))) - ·)) (by
      filter_upwards [eventually_mem_nhdsWithin, (tendsto_nat_ceil_atTop.comp tendsto_inv_nhdsGT_zero).eventually_gt_atTop n] with ε p h
      have := l ε p (j, ⟨n, h⟩) late; simp only [more, Len.rest] at this; linarith)
    exact sub_le_sub_left ((sub_zero _).ge.trans (this.trans (ℓ.sub id id (by rintro _ (_ | _) <;> simp [e])))) _
  obtain ⟨Λ, i, j, e, le⟩ := ((Lim.sec fun ε p => (hz ε p ()).imp_right (Lim.wide · p)).and <|
    (Lim.lies (S := Sᶜ) (fun ε p => Lim.wide (hz ε p ()).2 p) 0 (Lim.pos (by simpa using (on · · |>.apply ())))).and <| (Lim.unit_const q).and <|
    eventually_all.2 fun j => eventually_countable_forall.2 fun n => eventually_imp_distrib_left.2 (k j n)).exists
  refine ⟨_, e ▸ i, by simpa using j, fun j a l => ?_⟩
  have closed : IsClosed {v | more (w j) (x j) u (limForm Λ (z · ())) v ≤ more (w j) (x j) u (y j) v} := by apply isClosed_le <;> unfold more Len.rest <;> fun_prop
  refine IsClosed.mem_of_tendsto (x := a) closed (b := 𝓝[>] 0) (f := fun t : ℝ => a + dg t) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) <| Lim.pos fun ε p =>
    dense.induction_on (p := fun v => Late j v → more (w j) (x j) u (limForm Λ (z · ())) v ≤ more (w j) (x j) u (y j) v) (a + dg ε) (isClosed_imp ?_ closed) (le j) fun i k => by
      have := l i k; dsimp at this ⊢; linarith
  simp only [Late, Set.ofPred_forall]; exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by dsimp; fun_prop)

variable [Spanning A] [NeZero m]

theorem exists_regular {k} (w : Fin k → Width) (nef : 0 ≤ w) (c : S.Countable) {J : Type} [Fintype J] {n : J → ℕ} {u : ∀ j, Fin (n j) → Width} {I : ∀ j, Fin (n j) → A}
    (h : ∀ j, (Space.toric (A := A)).chain.choose (u j) (I j)) (pos : ∀ j, 0 ≤ u j) (mem : ∀ j i, I j i ∈ form (u j i)) : ∃ (L : Fin k → Line A) (x : Fin k → A),
      (∀ i, (L i).Good ∧ (L i).width = w i ∧ Disjoint (L i).sites S ∧ Lies (L i).sites (x i) ∧ x i ∈ sec (L i).unit (w i)) ∧
      Pairwise (fun i j => Disjoint (L i).sites (L j).sites) ∧
      ∀ j, ∀ v ≥ ∑ i, w i + ∑ i, u j i, ℓ.rest (Sum.elim w (u j)) (Sum.elim x (I j)) v ≤ drop m (.ofFn w ++ .ofFn (u j)) v := by
  have chain {k} := @(Space.toric (A := A)).chain.choose_spec.2 k
  induction k generalizing J S with
  | zero => exact ⟨1, 0, by simp, by simp [Pairwise], fun j v l => (rest_le .inr (by simp) v).trans ((chain (h j)).1 v (by simpa using l))⟩
  | succ k ih =>
    choose y hy next using fun p : J × Fin 2 => (chain (h p.1)).2 p.2 _ (nef 0 p.2)
    obtain ⟨V, cV, old⟩ := exists_lies fun p : Σ j, Fin (n j) => I p.1 p.2
    obtain ⟨g, off, far⟩ := exists_off (c.union cV) y fun p : Σ j, Fin (n j) => I p.1 p.2
    obtain ⟨T, d, on⟩ := exists_lies (g • y)
    obtain ⟨L, x, hx, apart, l⟩ := ih (w ·.succ) (nef ·.succ) (c.union d) (next · g) (fun p => Fin.cases (by simpa using nef 0 p.2) (pos p.1)) fun p => Fin.cases (smul_form g (hy p)) (mem p.1)
    have c' := (c.union cV).union (Set.countable_iUnion fun i => (L i).countable)
    obtain ⟨q, o, dense⟩ := exists_dense A (nef 0) c'
    replace off := (off.inter on).mono (T := (S ∪ V ∪ ⋃ i, (L i).sites)ᶜ) fun s p => by simpa using ⟨not_or.1 p.1, fun i => (hx i).2.2.1.notMem_of_mem_right (.inr p.2)⟩
    have split : Pi.single 0 (w 0 0) + Pi.single 1 (w 0 1) = w 0 := by simpa using univ_sum_single (w 0)
    obtain ⟨z, hz, oz, best⟩ := dense.exists_more c' o (fun j => Sum.elim (w <| Fin.succ ·) (u j)) (fun j => Sum.elim x (I j)) (y := fun j => g • y (j, 0) * g • y (j, 1))
      (fun j => mul_form (smul_form g (hy _)) (smul_form g (hy _)) split.le) (lies_pi.2 fun _ => (sited A _).mul_mem (off.apply _) (off.apply _))
      fun j => lies_pi.2 (Sum.rec (fun i => (hx i).2.2.2.1.mono ((Set.subset_iUnion (L · |>.sites) i).trans Set.subset_union_right)) fun i => (old.apply ⟨j, i⟩).mono (by grind))
    obtain ⟨U, sub, cU, lies⟩ := (lies_prod.2 ⟨o, oz⟩).exists_countable
    rw [lies_prod] at lies; simp only [Set.subset_compl_iff_disjoint_right, Set.disjoint_union_right, Set.disjoint_iUnion_right] at sub
    let E : Line A := ⟨U, w 0, q, cU, by simp [lies]⟩
    have good := Line.good (L := E) rfl dense.isLine
    refine ⟨vecCons E L, vecCons z x, Fin.cases ⟨good.1, rfl, sub.1.1, lies.2, by simpa [good]⟩ fun i => by have := hx i; simp_all,
      by simpa [pairwise_fin_succ_iff, E, sub.2, (sub.2 _).symm], fun j v le => ?_⟩
    have p s : 0 ≤ (Pi.single s (w 0 s) : Width) := Pi.single_nonneg.2 (nef ..)
    replace best := best j v fun i => le.trans' <| by
      grw [single_le_sum (f := Sum.elim (w <| Fin.succ ·) (u j)) (fun i _ => i.rec (nef ·.succ) (pos j)) (mem_univ i), Fin.sum_univ_succ]; simp [add_assoc, add_comm (w 0)]
    rw [Fin.sum_univ_succ, ← split] at le
    refine (rest_le (Option.elim · (.inl 0) (Sum.map .succ id)) (by rintro (_ | _ | _) <;> simp) v).trans <| best.trans ?_
    have step s v (le) := (rest_le (u := (Option.elim · (Pi.single s (w 0 s)) (Sum.elim (w <| Fin.succ ·) (u j)))) (y := (Option.elim · (g • y (j, s)) (Sum.elim x (I j))))
      (Sum.elim (some <| .inl ·) (vecCons none (some <| .inr ·))) (by simp [Fin.forall_fin_succ]) v).trans (l (j, s) v le)
    simp only [Fin.sum_univ_succ, cons_val_zero, cons_val_succ, List.ofFn_succ, drop_insert] at step
    conv_lhs => rw [← split]
    refine (more_mul _ (Sum.rec (hx · |>.2.2.2.2.2) (mem j)) (smul_form g (hy (j, 0))) (smul_form g (hy (j, 1))) (Sum.rec
      (fun i => Sited.commute ((hx i).2.2.2.1.apart (on.apply _) ((hx i).2.2.1.mono_right (by simp)))) fun i => Sited.commute ((far.apply _).symm.apply ⟨j, i⟩)) v).trans <|
      (add_le_add (step 0 _ fun s => ?_) (step 1 _ fun s => ?_)).trans_eq ?_
    iterate 2 have := le s; have := p 1 s; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at *; linarith
    rw [sub_add_sub_cancel, sub_sub, split, List.ofFn_succ]; rfl

variable (A) in
theorem regular : Placed.Regular (length A) (vol m) (2 * m + 1) where
  volume _ _ := ℓ.unit _
  degree l e nef u p := by
    refine Eq.trans ?_ (congrFun (difference_monomial (m • univ.val) l (by simpa [mul_comm] using e)) u)
    clear e; induction l generalizing u with
    | nil => exact (vol_eq p).trans (by rw [difference, List.foldr_nil, Multiset.map_nsmul, Multiset.prod_nsmul]; rfl)
    | cons w l h => simp only [List.forall_mem_cons] at nef; exact congrArg₂ (· - ·) (h nef.2 _ (add_nonneg p nef.1)) (h nef.2 _ p)
  out {k} w nef := by
    obtain ⟨L, x, h, d, l⟩ := exists_regular w nef Set.countable_empty (fun _ : Unit => (Space.toric (A := A)).chain.choose_spec.1) (fun _ => finZeroElim) (by simp)
    refine ⟨L, (L · |>.sites), x, fun i => ⟨Line.one_mem.2 (h i).1, (h i).2.1, le_rfl, ⟨(L i).countable, fun _ => (h i).2.2.2.1.fixed⟩,
      Line.mem_hom (h i).1 ((h i).2.1 ▸ (h i).2.2.2.2)⟩, d, fun E _ p _ => ?_⟩
    have e (s : Finset (Fin k)) : (∏ j ∈ s, L j).width = ∑ j ∈ s, w j := by induction s using Finset.cons_induction <;> simp [*]
    convert l () (E.width + ∑ i, w i) (by simpa using p) using 1
    · exact congrArg (_ - ·) (ℓ.reindex (.refl _) (Equiv.sumEmpty ..).symm (fun _ _ => rfl) (by simp [e, add_sub_assoc]))
    · rw [List.ofFn_zero, List.append_nil, ← List.sum_ofFn, drop_eq, List.ofFn_eq_map, difference_eq _ _ (List.nodup_finRange k)]; simp [compl_eq_univ_sdiff]

end SteinbergForms.Canonical.Forms
