import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.PairFormulas
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Finset Twigs Equiv Lin.Sub
open GaussianFoundations.Nullstellensatz (FlatExt FlatTheory)
open Function (update update_apply update_self update_injective update_eq_iff comp comp_def Injective not_injective_iff)
open GaussianFoundations.Laurent (Op Products)

variable {Ω N N' : Lin} {J R I γ α : Type} [Finite α] [Ring R] {q : ℕ} {S T B H : Set Site}

section
variable [Fintype J] [DecidableEq J] (i : Fin q) (C : Matrix J J R) (M : Matrix (Fin q → J) (Fin q → J) R)

theorem sum_update (w : Fin q → J) (f : (Fin q → J) → R) : (∑ x, if ∀ l ≠ i, x l = w l then f x else 0) = ∑ v, f (update w i v) := by
  rw [← sum_filter, ← sum_image (update_injective w i).injOn]; congr 1; ext x; simp [update_eq_iff, eq_comm (a := w _)]

theorem mul_onFactor (w' w) : (M * onFactor i C) w' w = ∑ v, M w' (update w i v) * C v (w i) := by
  simp only [Matrix.mul_apply, onFactor, Matrix.of_apply, mul_ite, mul_zero, sum_update, update_self]

theorem onFactor_mul (w' w) : (onFactor i C * M) w' w = ∑ v, C (w' i) v * M (update w' i v) w := by
  simp only [Matrix.mul_apply, onFactor, Matrix.of_apply, ite_mul, zero_mul, eq_comm (a := w' _), sum_update, update_self]

def factorHom : Matrix J J R →+* Matrix (Fin q → J) (Fin q → J) R where
  toFun := onFactor i
  map_one' := by ext; simp only [onFactor, Matrix.of_apply, Matrix.one_apply, funext_iff]; grind
  map_zero' := by ext; simp [onFactor]
  map_add' _ _ := by ext; simp [onFactor, ite_add_ite]
  map_mul' _ _ := by ext; rw [mul_onFactor]; simp +contextual [onFactor, Matrix.mul_apply]

theorem factorHom_apply : factorHom i C = onFactor i C := rfl

variable {i C} in
theorem commute_factorHom {l} (n : i ≠ l) {C'} (c : ∀ a b u v, Commute (C a b) (C' u v)) : Commute (factorHom i C) (factorHom l C') := by
  have e {i l : Fin q} (n : i ≠ l) (C C' : Matrix J J R) (w' w) :
      (onFactor i C * onFactor l C') w' w = if ∀ k, k ≠ i ∧ k ≠ l → w' k = w k then C (w' i) (w i) * C' (w' l) (w l) else 0 := by
    rw [mul_onFactor, Fintype.sum_eq_single (w' l)] <;> simp only [onFactor, Matrix.of_apply, update_apply, ite_mul, zero_mul] <;> grind
  ext; simp only [factorHom_apply, e n, e n.symm, (c ..).eq, and_comm]

theorem prod_factorHom (w' w : Fin q → J) (d : Fin q → R) : (List.ofFn fun i => factorHom i (.single (w' i) (w i) (d i))).prod = .single w' w (List.ofFn d).prod := by
  suffices ∀ l : List (Fin q), l.Nodup → ∀ x' x, (l.map fun i => factorHom i (.single (w' i) (w i) (d i))).prod x' x =
      if ∀ i, if i ∈ l then w' i = x' i ∧ w i = x i else x' i = x i then (l.map d).prod else 0 by
    ext; simp [List.ofFn_eq_map, this _ (List.nodup_finRange q), Matrix.single_apply, funext_iff, forall_and]
  intro l n
  induction l with | nil => simp [Matrix.one_apply, funext_iff] | cons i l ih
  intro x' x; rw [List.nodup_cons] at n
  rw [List.map_cons, List.prod_cons, factorHom_apply, onFactor_mul, Fintype.sum_eq_single (w i) fun v n => by simp [n.symm], ih n.2, Matrix.single_apply,
    ite_zero_mul_ite_zero]
  refine if_congr ?_ rfl rfl; simp only [update_apply]; grind

variable {i C} in
theorem factorHom_mem {P : Class Ω} {C : Matrix J J (Op Ω)} (h : ∀ v' v, P (C v' v).graph) (w' w) : P (factorHom i C w' w).graph := by
  rw [factorHom_apply, onFactor, Matrix.of_apply]; split <;> simp [h]

theorem factorHom_map {R' : Type} [Ring R'] (φ : R → R') (z : φ 0 = 0) : (factorHom i C).map φ = factorHom i (C.map φ) := by
  ext; simp [factorHom_apply, onFactor, apply_ite φ, z]

variable {i} in
theorem ignores_of_commute [Sited Ω] {M : Matrix (Fin q → J) (Fin q → J) (Op Ω)} (c : ∀ v' v, Commute (factorHom i (.single v' v 1)) M)
    (o : ∀ w' w, On Sᶜ (M w' w).graph) : Ignores i S M := by
  have e v' v w' w := congrFun₂ (c v' v) w' w
  simp only [factorHom_apply, mul_onFactor, onFactor_mul, Matrix.single_apply] at e
  exact ⟨fun {w' w} n => by simpa [n] using e (w' i) (w' i) w' w, fun {w' w} v k => by simpa [← k] using (e v (w i) (update w' i v) w).symm, o⟩

end

theorem single_entry [DecidableEq J] {P : Class N} {c : Op N} {a b : J} (h : P c.graph) (v' v) : P (Matrix.single a b c v' v).graph := by
  rw [Matrix.single_apply]; split <;> simp [h]

theorem diagonal_entry [DecidableEq J] {P : Class N} {c : J → Op N} (h : ∀ v, P (c v).graph) (v' v) : P (Matrix.diagonal c v' v).graph := by
  rw [Matrix.diagonal_apply]; split <;> simp [h]

theorem norm_conj [Ranked N] {a b x : Op N} (e : a * b = 1) : ‖b * x * a‖ = ‖x‖ :=
  have l (a b x : Op N) := (Op.rank_le_left (b * x) a).trans (Op.rank_le_right ..)
  (l ..).antisymm (by simpa [mul_assoc, ← mul_assoc a, e] using l b a (b * x * a))

theorem quotRank_turn_conj_graph [Ranked N] {a b x : Op N} {X Y : N.Sub α} (e : a * b = 1) (f : b * a = 1) (h : kept a X ∧ kept b X) (k : kept a Y ∧ kept b Y) :
    exc (turn (a * x * b).graph X) Y = exc (turn x.graph X) Y := by
  simp only [turn_eq_image, map_mul, Lin.Map.mul_eq_comp, Lin.Map.image_comp]; rw [excess_image₅]; congr 2
  · exact le_antisymm (Lin.Map.image_le_iff.2 fun v m => Lin.Map.mem_preimage.2 (h.2 v m)) fun v m =>
      Lin.Map.mem_image.2 ⟨_, h.1 v m, funext fun _ => DFunLike.congr_fun f _⟩
  ext v; rw [Lin.Map.mem_preimage]; exact ⟨fun m => by simpa only [diag_apply, ← Op.mul_apply, f, Op.one_apply] using k.2 _ m, k.1 v⟩

theorem Depth.mem {s : Set (Op N)} {m} {X : N.Sub α} (h : Depth s m X) {P : Class N} (g : ∀ a ∈ s, P a.graph) : P X := by
  induction h with | graph m => exact g _ m | _ => in_class

theorem Depth.lift {s : Set (Op N)} {t : Set (Op N')} {m} {X : N.Sub α} (h : Depth s m X) (φ : Hom N' N) (g : ∀ a ∈ s, ∃ b ∈ t, b.map φ = a) :
    ∃ Y, Depth t m Y ∧ φ Y = X := by
  induction h with
  | graph n => obtain ⟨b, m, rfl⟩ := g _ n; exact ⟨_, .graph m, by simp⟩
  | top => exact ⟨_, .top, by simp⟩
  | inf _ _ x y => obtain ⟨_, x, rfl⟩ := x; obtain ⟨_, y, rfl⟩ := y; exact ⟨_, x.inf y, by simp⟩
  | map f _ x => obtain ⟨_, x, rfl⟩ := x; exact ⟨_, x.map f, by simp⟩
  | comap f _ x => obtain ⟨_, x, rfl⟩ := x; exact ⟨_, x.comap f, by simp⟩

variable [Tensor Ω] [Complete Ω]

theorem exists_swap [Products Ω] [Countable γ] (g : Perm Site) (x : γ → Op Ω) (c : T.Countable) (f : ∀ s ∈ T, g s = s) :
    ∃ θ : Op Ω, IsUnit θ ∧ On Tᶜ θ.graph ∧ ∀ n, θ * x n = g • x n * θ := by
  obtain ⟨e, s⟩ := exists_surjective_nat (Option γ)
  obtain ⟨θ, u, l, k⟩ := Laurent.OpField.swaps g T (fun n => (e n).elim 0 x) c f
  exact ⟨θ, u, Op.lies_iff.1 l, fun i => let ⟨n, q⟩ := s i; by simpa [q] using k n⟩

theorem exists_swaps [Products Ω] [Countable γ] [Fintype I] {A : I → Set Site} (d : Pairwise fun k l => Disjoint (A k) (A l)) (b : B.Countable) (l : ∀ k, A k ⊆ B)
    (c : γ → Op Ω) : ∃ (τ : Perm Site) (Y : I → Set Site) (u : (I → ℤ) → Op Ω), (∀ x ∈ B \ ⋃ k, A k, τ x = x) ∧ Disjoint B (τ '' ⋃ k, A k) ∧
      (∀ k, (Y k).Countable ∧ Disjoint (B ∪ τ '' B) (Y k)) ∧ (Pairwise fun k l => Disjoint (Y k) (Y l)) ∧ u 0 = 1 ∧ (∀ m n, u (m + n) = u m * u n) ∧
        (∀ n S, (∀ k, n k ≠ 0 → A k ∪ τ '' A k ∪ Y k ⊆ S) → On S (u n).graph) ∧
          ∀ (s : Set I) i, On (B \ ⋃ k ∈ s, A k) (c i).graph → u (sᶜ.indicator 1) * τ • c i = c i * u (sᶜ.indicator 1) := by
  classical
  obtain ⟨τ, fix, far⟩ := exists_perm_disjoint (S := ∅) Set.countable_empty b b (by simp)
  have glue {S} (s : S ⊆ B) := exists_perm_glue τ (b.mono Set.sdiff_subset) (b.mono s) Set.disjoint_sdiff_left (far.mono Set.sdiff_subset (Set.image_mono s))
  choose h stay go using fun s : Finset I => glue (S := ⋃ k ∈ s, A k) (by simp [l])
  have b' := b.union (b.image τ)
  have ne {x y} (m : x ∈ B) (n : y ∈ B) : τ y ≠ x := (far.ne_of_mem m ⟨y, n, rfl⟩).symm
  obtain ⟨Z, z, inf, off⟩ := exists_infinite_off b'
  obtain ⟨Y, y, apart⟩ := exists_infinite_family I inf
  have one k : ∃ θ : (Op Ω)ˣ, On (A k ∪ τ '' A k ∪ Y k) θ.1.graph ∧ ∀ s i, k ∉ s → On B (c i).graph → θ * h (insert k s) • c i = h s • c i * θ := by
    obtain ⟨t, f, back⟩ := exists_perm_glue τ⁻¹ (A := (B ∪ τ '' B) \ (A k ∪ τ '' A k)) (b'.mono Set.sdiff_subset) ((b.mono (l k)).image τ)
      (Set.disjoint_sdiff_left.mono_right Set.subset_union_right) (Set.disjoint_sdiff_left.mono_right (by simp))
    obtain ⟨θ, u, o, e⟩ := exists_swap t (fun p : Finset I × γ => h p.1 • c p.2) (b'.mono Set.sdiff_subset) f
    obtain ⟨g, fix, on⟩ := exists_ops_into (fun _ : Unit => θ) b' (y k).1 (off.mono_right (y k).2)
    have val s {x} (m : x ∈ B) : h s x = if ∃ k ∈ s, x ∈ A k then τ x else x := by split; exacts [go s x (by simpa), stay s x (by simp_all)]
    refine ⟨(u.map (MulSemiringAction.toRingHom _ _ g)).unit, on () _ o, fun s i n o => ?_⟩
    have p s : g • h s • c i = h s • c i := smul_fixed (on_smul o _) (Set.forall_mem_image.2 fun x m => fix _ (by rw [val s m]; split <;> simp [m]))
    have q : t • h (insert k s) • c i = h s • c i := (mul_smul ..).symm.trans (smul_congr o fun x m => by
      rw [Perm.mul_apply, val _ m, val _ m]; by_cases a : x ∈ A k
      · have : ¬∃ j ∈ s, x ∈ A j := fun ⟨j, m, b⟩ => Set.disjoint_left.1 (d (ne_of_mem_of_not_mem m n)) b a
        simp [a, this, back _ ⟨x, a, rfl⟩]
      simp only [exists_mem_insert, a, false_or]; apply f; split
      exacts [⟨.inr ⟨x, m, rfl⟩, (·.elim (fun n => ne (l k n) m rfl) (by simpa))⟩, ⟨.inl m, (·.elim a fun ⟨y, n, e⟩ => ne m (l k n) e)⟩])
    simpa [smul_mul', q, p] using congrArg (g • ·) (e (insert k s, i))
  choose θ on sw using one
  have comm : Pairwise fun k l => Commute (θ k) (θ l) := fun k j n => .units_of_val (commute (on k) (On.compl (on j) <|
    have a k j := far.mono (l k) (Set.image_mono (l j))
    have b k j := off.mono (Set.union_subset_union (l k) (Set.image_mono (l k))) (y j).2
    ((((d n).union_right (a _ _)).union_left ((a _ _).symm.union_right ((Set.disjoint_image_iff τ.injective).2 (d n)))).union_right (b _ _)).union_left
      ((b _ _).symm.union_right (apart n))))
  let Θ := MonoidHom.noncommPiCoprod (fun k => zpowersHom _ (θ k)) fun _ _ n _ _ => (comm n).zpow_zpow ..
  let u (n : I → ℤ) : Op Ω := Θ (.ofAdd <| n ·)
  have zero : u 0 = 1 := congrArg _root_.Units.val Θ.map_one
  have add m n : u (m + n) = u m * u n := congrArg _root_.Units.val (Θ.map_mul (.ofAdd <| m ·) (.ofAdd <| n ·))
  have single k n : u (Pi.single k n) = ↑(θ k ^ n) := congrArg _root_.Units.val (MonoidHom.noncommPiCoprod_mulSingle (fun k => zpowersHom _ (θ k)) k (.ofAdd n))
  have same k : h univ '' A k = τ '' A k := Set.image_congr fun x m => go _ x (by simpa using ⟨k, m⟩)
  refine ⟨h univ, Y, u, by simpa using stay univ, ?_, fun k => ⟨z.mono (y k).2, off.mono (Set.union_subset Set.subset_union_left ?_) (y k).2⟩, apart, zero, add,
    fun n S s => ?_, fun s i o => ?_⟩
  · simpa only [Set.image_iUnion, same, Set.disjoint_iUnion_right] using fun k => far.mono_right (Set.image_mono (l k))
  · rintro _ ⟨x, m, rfl⟩; by_cases a : x ∈ ⋃ k ∈ univ, A k; exacts [.inr ⟨x, m, (go _ x a).symm⟩, .inl (by rwa [stay _ x ⟨m, a⟩])]
  · rw [← univ_sum_single n]
    refine sum_induction _ (fun n => On S (u n).graph) (fun _ _ a b => add .. ▸ op_mul a b) (by simp [zero]) fun k _ => ?_
    by_cases z : n k = 0; simp [z, zero]
    have a := On.mono (on k) (same k ▸ s k z)
    have b : On S (θ k)⁻¹.1.graph := by rw [Op.graph_of_inverse (θ k).mul_inv (θ k).inv_mul]; exact Class.comap _ a
    rw [single]; induction n k with
    | zero => simp
    | succ n h => rw [zpow_add_one]; exact op_mul h a
    | pred n h => rw [zpow_sub_one]; exact op_mul h b
  have b := On.mono o Set.sdiff_subset
  suffices ∀ t : Finset I, u (∑ k ∈ t, Pi.single k 1) * h t • c i = c i * u (∑ k ∈ t, Pi.single k 1) by
    rw [show sᶜ.indicator 1 = ∑ k with k ∉ s, Pi.single k (1 : ℤ) by ext; simp [Set.indicator], ← this]; congr 1
    refine smul_congr o fun x m => ?_
    by_cases a : ∃ k, x ∈ A k; exacts [by rw [go, go] <;> simp at m ⊢ <;> grind, by rw [stay, stay] <;> simp_all]
  intro t
  induction t using Finset.induction with
  | empty => simp [zero, smul_fixed b fun x m => stay ∅ x (by simpa)]
  | insert k t n ih => rw [sum_insert n, add_comm, add, single, zpow_one, mul_assoc, sw k t i n b, ← mul_assoc, ih, mul_assoc]

variable [Preorder J] [Fintype J] [DecidableEq J] {D : Dg Ω J} {U : J →o Set Site} {o : D.LiesOn U} {p : 0 < D.total}

omit [Complete Ω] in
theorem Dg.norm_op (C) : ‖Dg.op o p C‖ = D.rank C.1 / D.total := by
  have := SubquotientOperators.excess_turn₃ (quot p) (ι := Unit) ⟨D.hom C.1, hom_mem D.top_mono (fun j => (o j).1) C.2, hom_mem D.bot_mono (fun j => (o j).2) C.2⟩ ⊤ ⊥
  rw [Subquot.lift_top, Subquot.lift_bot, Lin.Map.image_right, excess_bot₂, excess_eq_rank_sub_rank_inf₂, show _ ⊓ _ = ((D.hom C.1).image (.pi D.top) ⊓ .pi D.bot).right Unit by
    ext; simp only [Lin.Sub.mem_inf, mem_right, forall_and]; rfl] at this
  rw [eq_div_iff p.ne', mul_comm, rank, excess_eq_rank_sub_rank_inf₂, ← Op.rk_range]; convert this using 2
  · exact total_eq
  · congr 1; ext; simp [Op.mem_turn_graph, GaussianFoundations.Laurent.exists_unit_fun, GaussianFoundations.Laurent.unit_fun_eq]; rfl
  all_goals simp

variable (o p) in
structure Acting (H : Set Site) where
  N : Lin
  [sited : Sited N]
  j : SitedFieldEmbedding Ω N
  flat : FlatExt j
  b : Emb (Dg.quot p).lin N
  Rel : Subring (Matrix J J (Op Ω) × Op N)
  rel_iff {C x} : (C, x) ∈ Rel ↔ ∃ h, (Dg.op o p ⟨C, h⟩).map b.toHom = x
  scalar {c : Op Ω} : On Hᶜ c.graph → (Matrix.scalar J c, c.map j.toHom) ∈ Rel
  smul {C x} {g : Perm Site} : (∀ s ∈ H, g s = s) → (C, x) ∈ Rel → (C.map (g • ·), g • x) ∈ Rel
  «on» {C x T} : (C, x) ∈ Rel → (∀ w' w, On (H ∪ T) (C w' w).graph) → On T x.graph

attribute [instance] Acting.sited

omit [Complete Ω] in
theorem Acting.unique (A : Acting o p H) {x y} (a : x ∈ A.Rel) (b : y ∈ A.Rel) (e : x.1 = y.1) : x.2 = y.2 := by
  obtain ⟨_, a⟩ := A.rel_iff.1 a; obtain ⟨_, b⟩ := A.rel_iff.1 b; simp only [← a, ← b, e]

theorem nonempty_acting [IsRich Ω] (c : H.Countable) (l : ∀ w, U w ⊆ H) : Nonempty (Acting o p H) := by
  obtain ⟨Q⟩ := nonempty_space rich_top (FlatTheory.refl Ω) c (Dg.quot p) (Class.pi _ fun w => On.mono (o w).2 (l w)) (Class.pi _ fun w => On.mono (o w).1 (l w))
  let Φ := (Op.mapHom Q.b.toHom).comp (Dg.op o p)
  have gr C : (Φ C).graph = Q.b ((Dg.quot p).induce ((D.hom C.1).graph.comap _)) := (Op.graph_map ..).trans (congrArg _ (SubquotientOperators.graph_op ..))
  have iff {C x} : (C, x) ∈ ((adm U).subtype.prod Φ).range ↔ ∃ h, Φ ⟨C, h⟩ = x := by simp
  refine ⟨Q.N, Q.i, Q.flat, Q.b, _, iff, fun {c} k => iff.2 ⟨fun w' w => ?_, Op.graph_inj.1 ?_⟩, fun {C x g} f r => ?_, fun {C x T} r k => ?_⟩
  · rw [Matrix.scalar_apply, Matrix.diagonal_apply]; split <;> simp [*, On.mono k (Set.compl_subset_compl.2 (l _))]
  · rw [gr, Op.graph_map, ← Q.const, SitedFieldEmbedding.id_apply, ← Q.off k, Subquot.lax_apply]; congr 2; ext
    simp [Lin.Map.mem_graph, mem_graph, funext_iff, Matrix.diagonal_apply, apply_ite (DFunLike.coe (F := Op Ω)), ite_apply]
  · obtain ⟨h, rfl⟩ := iff.1 r
    refine iff.2 ⟨fun w' w => ⟨fun n => by simp [(h w' w).1 n], On.mono (on_smul (h w' w).2 g) ?_⟩, Op.graph_inj.1 ?_⟩
    · rintro _ ⟨s, n, rfl⟩ m; exact n (g.injective (f _ (l w m)) ▸ m)
    rw [Op.graph_smul, gr, gr, ← Q.b_perm _ f, Hom.map_comap, Hom.map_graph]; congr 4
    change _ = (perm g).onMap ((mat C).left _); rw [Hom.onMap_left, onMap_mat]; rfl
  obtain ⟨h, rfl⟩ := iff.1 r
  exact gr _ ▸ Q.on (Class.comap _ (hasMap_mat k).left)

end SteinbergForms.Descent
