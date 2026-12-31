import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.Defs
import Gln.GaussianModel.Foundations.Laurent.RichFields.Basic

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Equiv Twigs
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} {ι γ : Type} [Fintype ι] {S A Z : Set Site} {e : Op Ω}

theorem op_nonneg [Ranked Ω] (x : Op Ω) : 0 ≤ ‖x‖ := rk_nonneg _

@[simp] theorem op_norm_zero [Ranked Ω] : ‖(0 : Op Ω)‖ = 0 := by rw [← Op.rk_range, Op.range_zero, rk_bot]

@[simp] theorem op_norm_one [Ranked Ω] : ‖(1 : Op Ω)‖ = 1 := by rw [← Op.rk_range, Op.range_one]; simp

theorem op_le_one [Ranked Ω] (x : Op Ω) : ‖x‖ ≤ 1 := rk_le_one _

theorem op_norm_sum_le [Ranked Ω] (s : Finset γ) (x : γ → Op Ω) : ‖∑ i ∈ s, x i‖ ≤ ∑ i ∈ s, ‖x i‖ :=
  le_sum_of_subadditive _ op_norm_zero.le Op.rank_add_le ..

theorem norm_sum_idem [Ranked Ω] {e : γ → Op Ω} (h : OrthogonalIdempotents e) (s : Finset γ) : ‖∑ i ∈ s, e i‖ = ∑ i ∈ s, ‖e i‖ := by
  classical
  induction s using Finset.induction with | empty => simp | insert i s n ih
  have p : e i * ∑ j ∈ s, e j = 0 := h.mul_sum_of_notMem n
  have q : (∑ j ∈ s, e j) * e i = 0 := by rw [sum_mul]; exact sum_eq_zero fun j m => h.ortho (by grind)
  have z : (e i).range ⊓ (∑ j ∈ s, e j).range = ⊥ := le_bot_iff.1 fun x ⟨a, b⟩ => Lin.Sub.mem_bot.2 (funext fun _ => by
    rw [← (Op.mem_range_idem (h.idem i)).1 a, ← (Op.mem_range_idem h.isIdempotentElem_sum).1 b, ← Op.mul_apply, p]; rfl)
  rw [sum_insert n, sum_insert n, ← ih, ← Op.rk_range, Op.range_add (h.idem i) h.isIdempotentElem_sum p q]
  simpa [z] using rk_sup_add_inf (e i).range (∑ j ∈ s, e j).range

theorem on_smul [Sited Ω] {x : Op Ω} (o : On S x.graph) (g : Perm Site) : On (g '' S) (g • x).graph := by simpa using On.image o g

@[simp] theorem op_norm_map {Ω' : Lin} [Ranked Ω] [Ranked Ω'] (φ : Emb Ω Ω') (x : Op Ω) : ‖x.map φ.toHom‖ = ‖x‖ := by
  rw [← Op.rk_range, Op.range_map, φ.rk_eq]; rfl

@[simp] theorem op_norm_smul [Sited Ω] (g : Perm Site) (x : Op Ω) : ‖g • x‖ = ‖x‖ := op_norm_map ..

theorem hasMap_diag {ι : Type} [Finite ι] {P : Class Ω} (h : P e.graph) : P.HasMap (diag ι e) := by
  change P _; convert P.inter fun i : ι => P.comap (f := .pull (Sum.map (fun _ => i) fun _ => i)) h
  ext; simp [Lin.Map.mem_graph, mem_graph, funext_iff]

theorem excess_image₅ {ι κ : Type} [Finite ι] [Finite κ] [Ranked Ω] (f : Ω.Map ι κ) (X Y) : exc (f.image X) Y = exc X (f.preimage Y) := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← f.image_inf_preimage, ← f.rk_exact X, ← f.rk_exact (X ⊓ f.preimage Y), inf_assoc, inf_eq_right.2 (f.preimage_mono (bot_le (a := Y)))]; ring

theorem sum_mem_map {Ω' : Lin} {κ : Type} [Fintype κ] (φ : GaussianFoundations.Hom Ω Ω') (M : κ → ι → Op Ω) {X Y} (h : ∀ x ∈ X, (fun i => ∑ j, M i j (x j)) ∈ Y) :
    ∀ x ∈ φ X, (fun i => ∑ j, (M i j).map φ (x j)) ∈ φ Y := fun v m => by
  simpa [onMap_mat] using φ.mono (X := X) (Y := (mat (.of M)).preimage Y) (by simpa [SetLike.le_def]) m

theorem smul_fixed [Sited Ω] {x : Op Ω} (o : On S x.graph) {g : Perm Site} (f : ∀ s ∈ S, g s = s) : g • x = x :=
  Op.graph_inj.1 (by simpa using On.fixed o f)

theorem exists_infinite_off (c : S.Countable) : ∃ Z : Set Site, Z.Countable ∧ Z.Infinite ∧ Disjoint S Z :=
  let f := Infinite.natEmbedding Site
  let ⟨g, d⟩ := Site.exists_disjoint (Set.countable_range f) c
  ⟨_, (Set.countable_range f).image g, (Set.infinite_range_of_injective f.injective).image g.injective.injOn, d⟩

theorem exists_perm_into {T : Set Site} (s : S.Countable) (t : T.Countable) (z : Z.Infinite) (d : Disjoint S Z) :
    ∃ g : Perm Site, (∀ x ∈ S, g x = x) ∧ g '' (T \ S) ⊆ Z := by
  obtain ⟨i, inj⟩ := Set.countable_iff_exists_injective.1 (t.mono (Set.sdiff_subset (t := S)))
  have := s.to_subtype; have := inj.countable
  obtain ⟨g, e⟩ := Site.exists_perm (u := Sum.elim (fun x : S => x.1) fun x : ↥(T \ S) => x.1) (v := Sum.elim (·.1) fun x => (z.natEmbedding _ (i x)).1) (by
    have a (x : S) (y : ↥(T \ S)) : x.1 ≠ y.1 := fun e => y.2.2 (e ▸ x.2)
    have b (x : S) (y : Z) : x.1 ≠ y.1 := d.ne_of_mem x.2 y.2
    rintro (x | x) (y | y) <;> simp [a, b, (a _ _).symm, (b _ _).symm, Subtype.val_inj, inj.eq_iff])
  exact ⟨g, fun x m => e (.inl ⟨x, m⟩), Set.image_subset_iff.2 fun x m => show g x ∈ Z from (e (.inr ⟨x, m⟩)).symm ▸ Subtype.prop _⟩

theorem exists_infinite_family (γ : Type) [Countable γ] (z : Z.Infinite) :
    ∃ Y : γ → Set Site, (∀ i, (Y i).Infinite ∧ Y i ⊆ Z) ∧ Pairwise fun i l => Disjoint (Y i) (Y l) := by
  obtain ⟨e, inj⟩ := exists_injective_nat (γ × ℕ)
  let f (b : γ) (n : ℕ) := (z.natEmbedding _ (e (b, n))).1
  have i {b c m n} (e : f b m = f c n) := Prod.mk.inj (inj ((z.natEmbedding _).injective (Subtype.ext e)))
  exact ⟨fun b => .range (f b), fun _ => ⟨Set.infinite_range_of_injective fun _ _ e => (i e).2, Set.range_subset_iff.2 fun _ => Subtype.prop _⟩,
    fun _ _ n => Set.disjoint_range_iff.2 fun _ _ e => n (i e).1⟩

theorem exists_disjoint_copies (γ : Type) [Countable γ] (c : S.Countable) : ∃ g : γ → Perm Site, Pairwise fun i l => Disjoint (g i '' S) (g l '' S) := by
  obtain ⟨Y, y, d⟩ := exists_infinite_family γ Set.infinite_univ
  choose g _ l using fun i => exists_perm_into Set.countable_empty c (y i).1 (by simp)
  exact ⟨g, fun _ _ n => by simpa using (d n).mono (l _) (l _)⟩

theorem exists_perm_glue (g : Perm Site) (a : A.Countable) (s : S.Countable) (d : Disjoint A S) (k : Disjoint A (g '' S)) :
    ∃ h : Perm Site, (∀ x ∈ A, h x = x) ∧ ∀ x ∈ S, h x = g x := by
  have := a.to_subtype; have := s.to_subtype
  obtain ⟨h, e⟩ := Site.exists_perm (u := Sum.elim (fun x : A => x.1) fun x : S => x.1) (v := Sum.elim (·.1) (g ·)) (by
    have a (x : A) (y : S) : x.1 ≠ y.1 := d.ne_of_mem x.2 y.2
    have b (x : A) (y : S) : x.1 ≠ g y := k.ne_of_mem x.2 ⟨y, y.2, rfl⟩
    rintro (x | x) (y | y) <;> simp [a, b, (a _ _).symm, (b _ _).symm])
  exact ⟨h, fun x m => e (.inl ⟨x, m⟩), fun x m => e (.inr ⟨x, m⟩)⟩

theorem exists_ops_into [Sited Ω] [Countable γ] (x : γ → Op Ω) (s : S.Countable) (z : Z.Infinite) (d : Disjoint S Z) :
    ∃ g : Perm Site, (∀ x ∈ S, g x = x) ∧ ∀ i V, On (S \ V)ᶜ (x i).graph → On (V ∪ Z) (g • x i).graph := by
  choose T t o using fun i => exists_on (x i).graph
  obtain ⟨g, f, l⟩ := exists_perm_into s (Set.countable_iUnion t) z d
  refine ⟨g, f, fun i V k => On.mono (on_smul (On.inter (o i) k) g) ?_⟩
  rintro _ ⟨y, ⟨m, n⟩, rfl⟩
  by_cases c : y ∈ S; exacts [.inl (by simpa [f y c, c] using n), .inr (l ⟨y, ⟨Set.mem_iUnion_of_mem i m, c⟩, rfl⟩)]

theorem exists_ops_off [Sited Ω] [Countable γ] (x : γ → Op Ω) (s : S.Countable) (a : A.Countable) (d : Disjoint A S) :
    ∃ g : Perm Site, (∀ x ∈ S, g x = x) ∧ ∀ i, On Aᶜ (g • x i).graph := by
  choose T t o using fun i => exists_on (x i).graph
  obtain ⟨g, f, l⟩ := exists_perm_disjoint s (Set.countable_iUnion t) a d
  exact ⟨g, f, fun i => On.compl (on_smul (On.mono (o i) (Set.subset_iUnion T i)) g) l⟩

variable [Tensor Ω]

theorem norm_prod_of_disjoint {k : ℕ} {a : Fin k → Op Ω} {S : Fin k → Set Site} (d : Pairwise fun i l => Disjoint (S i) (S l))
    (o : ∀ i, On (S i) (a i).graph) : ‖(List.ofFn a).prod‖ = ∏ i, ‖a i‖ := by
  induction k with | zero => simp | succ k ih
  rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ← ih (fun _ _ n => d (by simpa)) (o ·.succ)]
  exact (Op.tensor (Op.apart_iff.2 ⟨_, o 0, (ops (On _)).list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => On.compl (o _) (d i.succ_ne_zero.symm))⟩)).2

theorem exc_inf_pow_eq_exc_mul_rk {X Y : Ω.Sub ι} {Q : Ω.Sub Unit} (x : On S X) (y : On S Y) (q : On Sᶜ Q) : exc (X ⊓ Q.pow ι) Y = exc X Y * rk Q := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, rk_inf_pow ⟨S, x, q⟩, rk_inf_pow ⟨S, (On S).inf x y, q⟩, sub_mul]

theorem image_idem {X : Ω.Sub ι} (i : e * e = e) (d : Indep X e.graph) : (diag ι e).image X = X ⊓ e.range.pow ι := le_antisymm
  (Lin.Map.image_le_iff.2 fun v h => by simpa using Op.apply_mem d h)
  fun v h => Lin.Map.mem_image.2 ⟨v, h.1, funext fun k => (Op.mem_range_idem i).1 (mem_pow.1 h.2 k)⟩

variable [Complete Ω] [IsRich Ω]

theorem exists_idempotents [Fintype γ] (z : Z.Infinite) {r : γ → ℝ} (p : 0 ≤ r) (l : ∑ i, r i ≤ 1) :
    ∃ e : γ → Op Ω, OrthogonalIdempotents e ∧ ∀ i, On Z (e i).graph ∧ ‖e i‖ = r i := by
  classical
  suffices ∀ s : Finset γ, ∃ e : γ → Op Ω, OrthogonalIdempotents e ∧ ∀ i, ‖e i‖ = if i ∈ s then r i else 0 by
    obtain ⟨e, h, n⟩ := this univ
    obtain ⟨g, -, o⟩ := exists_ops_into e Set.countable_empty z (by simp)
    exact ⟨(g • e ·), h.map (MulSemiringAction.toRingHom _ _ g), fun i => ⟨by simpa using o i ∅ (by simp), by simpa using n i⟩⟩
  intro s
  induction s using Finset.induction with | empty => exact ⟨0, ⟨fun _ => .zero, fun _ _ _ => by simp⟩, by simp⟩ | insert i s n ih
  obtain ⟨e, h, k⟩ := ih
  have E : IsIdempotentElem (∑ j, e j) := h.isIdempotentElem_sum
  obtain ⟨X, -, -, x, rx⟩ := rich_top.exists_between (k := (⊤ : SubField Ω)) (N' := ⊥) (N := (∑ j, e j).ker) trivial trivial bot_le (t := r i) (by simpa using p i) (by
    have := sum_le_univ_sum_of_nonneg (s := insert i s) p
    simp [norm_sum_idem h, k, n] at this ⊢; linarith)
  obtain ⟨Y, -, c⟩ := rich_top.exists_isCompl (le_baseConstantPart (k := (⊤ : SubField Ω)) (X := X) trivial)
  obtain ⟨f, idem, rfl, -⟩ := Op.exists_proj c
  have z : (∑ j, e j) * f = 0 := Op.ext fun a => Op.mem_ker.1 (x (Op.mem_range (v := fun _ => f a).2 ⟨a, rfl⟩))
  have a j : e j * ∑ j, e j = e j := h.mul_sum_of_mem (mem_univ j)
  have b j : (∑ j, e j) * e j = e j := by simp [sum_mul, h.mul_eq]
  have u : f * (1 - ∑ j, e j) * f = f := by rw [mul_assoc, sub_mul, z]; simpa
  refine ⟨Function.update e i (f * (1 - ∑ j, e j)), ⟨fun j => ?_, fun j l ne => ?_⟩, fun j => ?_⟩ <;> simp only [Function.update_apply]
  · split; exacts [by rw [IsIdempotentElem, ← mul_assoc, u], h.idem j]
  · split_ifs; exacts [by grind, by simp [mul_assoc, sub_mul, b], by rw [← a, mul_assoc, ← mul_assoc _ f, z]; simp, h.ortho ne]
  split
  · have := Op.rank_le_left (f * (1 - ∑ j, e j)) f
    rw [u] at this; rw [(Op.rank_le_left f (1 - ∑ j, e j)).antisymm this, ‹j = i›, ite_eq_left (mem_insert_self i s)]; exact rx
  · simp [*]

theorem exists_proj_off {X : Ω.Sub ι} (u : A.Countable) (o : On Aᶜ X) : ∃ M : Matrix ι ι (Op Ω), (mat M).range = X ∧ M * M = M ∧ ∀ p q, On Aᶜ (M p q).graph := by
  obtain ⟨M, r, -⟩ := exists_mat_range (b := ι) (B := X) rich_top Set.countable_empty trivial (by simp) (rk_le_card _)
  obtain ⟨g, -, s⟩ := exists_section (k := ⊤) (f := mat M) rich_top trivial
  obtain ⟨S, l, c, x⟩ := On.exists_countable o
  obtain ⟨t, P, fix, e, off⟩ := exists_mat_off (k := ⊤) (g := (mat M).comp g) trivial u c (disjoint_compl_right.mono_right l)
  have a : ((mat M).comp g).range = X := .trans (le_antisymm (by simpa using (mat M).image_mono le_top) fun x m => Lin.Map.mem_image.2 ⟨x, Lin.Sub.mem_top, s x m⟩) r
  have b : ((mat M).comp g).comp ((mat M).comp g) = (mat M).comp g := Lin.Map.ext fun x => s _ (Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩)
  generalize (mat M).comp g = p at *
  exact ⟨P, by rw [e, ← On.fixed x fix, ← a]; simp, mat_injective (by rw [mat_mul, e]; conv_rhs => rw [← b]; simp), fun p q => (off p q).2⟩

theorem exists_split {X Y : Ω.Sub ι} (l : Y ≤ X) (i : e * e = e) (r : ‖e‖ = exc X Y) (s : S.Countable) (a : A.Countable) (d : Disjoint A S) (x : On S X)
    (y : On S Y) (o : On S e.graph) : ∃ σ π : ι → Op Ω, (∀ i, On Aᶜ (σ i).graph ∧ On Aᶜ (π i).graph ∧ σ i * e = σ i ∧ e * π i = π i) ∧ ∑ i, π i * σ i = e ∧
      (∀ x, (σ · x) ∈ X) ∧ (∀ x ∈ Y, ∑ i, π i (x i) = 0) ∧ ∀ x ∈ X, (fun j => σ j (∑ i, π i (x i)) - x j) ∈ Y := by
  let E : Matrix Unit Unit (Op Ω) := .of fun _ _ => e
  let p (σ : Matrix ι Unit (Op Ω)) (π : Matrix Unit ι (Op Ω)) := σ * E = σ ∧ E * π = π ∧ π * σ = E ∧ Y ⊔ (mat σ).range = X ∧ Y ≤ (mat π).ker
  obtain ⟨σ, π, h⟩ : ∃ σ π, p σ π := by
    obtain ⟨P, -, -, z, t, n⟩ := rich_top.exists_compl_in (le_baseConstantPart (k := (⊤ : SubField Ω)) (X := Y) trivial) (N := X) trivial
    obtain ⟨σ, -, k, rfl⟩ := rich_top.exists_map (k := (⊤ : SubField Ω)) (E := e.ker) (F := P) trivial trivial (by simp [n, r])
    obtain ⟨Q, -, c⟩ := rich_top.exists_isCompl (le_baseConstantPart (k := (⊤ : SubField Ω)) (X := Y) trivial)
    obtain ⟨q, -, rfl, -⟩ := rich_top.exists_map (k := (⊤ : SubField Ω)) (E := Y) (F := Q) trivial trivial (by simp [← rk_sup_add_inf, c.sup_eq_top, c.inf_eq_bot])
    obtain ⟨g, -, sec⟩ := exists_section (k := ⊤) (f := q.comp σ) rich_top trivial
    have ker u v : σ u = σ v ↔ e (u ()) = e (v ()) := by simpa [sub_eq_zero] using SetLike.ext_iff.1 k (u - v)
    obtain ⟨π, m, -⟩ := exists_mat (P := ⊤) (g := (mat E).comp (g.comp q)) trivial
    have inv u : e (g (q (σ u)) ()) = e (u ()) := (ker _ _).1 (sub_eq_zero.1 (Lin.Sub.mem_bot.1 (z.le
      ⟨by simpa [sub_eq_zero] using sec _ (Lin.Map.mem_image.2 ⟨u, trivial, rfl⟩), Lin.Map.mem_image.2 ⟨_, trivial, map_sub ..⟩⟩)))
    obtain ⟨τ, m', -⟩ := exists_mat (P := ⊤) (g := σ) trivial
    refine ⟨τ, π, mat_injective ?_, mat_injective ?_, mat_injective ?_, by rwa [m', ← inf_eq_left.2 l], fun x h => by simp at h; simp [m, h, -mat_apply]⟩ <;>
      simp only [mat_mul, m, m'] <;> ext1 u
    exacts [(ker _ _).2 (by simp [E, Op.idem_apply i]), by simp [E, Op.idem_apply i], by simp [E, inv]]
  obtain ⟨g, f, off⟩ := exists_ops_off (Sum.elim (σ · ()) (π ())) s a d
  have fix : E.map (Op.mapHom (perm g).toHom) = E := Matrix.ext fun _ _ => smul_fixed o f
  obtain ⟨a, b, c, t, z⟩ : p (σ.map (Op.mapHom (perm g).toHom)) (π.map (Op.mapHom (perm g).toHom)) := by
    unfold p; rw [← fix]; simp only [← Matrix.map_mul, ← onMap_mat, h.1, h.2.1, h.2.2.1, true_and]
    exact ⟨by simpa [On.fixed x f, On.fixed y f] using congrArg (fun X => perm g X) h.2.2.2.1, by simpa [On.fixed y f] using (perm g).mono h.2.2.2.2⟩
  have c : ∑ i, g • π () i * g • σ i () = e := congrFun₂ c () ()
  have a i : g • σ i () * e = g • σ i () := by simpa [Matrix.mul_apply, E] using! congrFun₂ a i ()
  have z x (m : x ∈ Y) : ∑ i, (g • π () i) (x i) = 0 := (congrFun (mat_apply ..) ()).symm.trans (congrFun (Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 (z m))) ())
  refine ⟨(g • σ · ()), (g • π () ·), fun i => ⟨off (.inl i), off (.inr i), a i, by simpa [Matrix.mul_apply, E] using! congrFun₂ b () i⟩, c,
    fun x => t.le (le_sup_right (a := Y) (Lin.Map.mem_image.2 ⟨fun _ => x, trivial, by simp; rfl⟩)), z, fun x k => ?_⟩
  obtain ⟨y, m, _, n, rfl⟩ := Lin.Sub.mem_sup.1 (t.ge k)
  obtain ⟨u, -, rfl⟩ := Lin.Map.mem_image.1 n
  rw [show mat (σ.map (Op.mapHom (perm g).toHom)) u = fun i => (g • σ i ()) (u ()) by simp; rfl]
  simp only [Pi.add_apply, map_add, sum_add_distrib, z y m, zero_add, ← Op.mul_apply, ← Op.sum_apply, c, a]
  simpa [← Pi.neg_def]

variable (Ω ι) in
structure Units (Z : Set Site) where
  E : Op Ω
  (a b : ι → Op Ω)
  idem : E * E = E
  pos : 0 < ‖E‖
  on_E : On Z E.graph
  on_a (i) : On Z (a i).graph
  on_b (i) : On Z (b i).graph
  a_E (i) : a i * E = a i
  b_a (i) : b i * a i = E
  orth {i j} : i ≠ j → b i * a j = 0

theorem nonempty_units (z : Z.Infinite) : Nonempty (Units Ω ι Z) := by
  obtain ⟨e, h, k⟩ := exists_idempotents (Ω := Ω) z (r := fun _ : Option ι => (Fintype.card (Option ι) : ℝ)⁻¹) (fun _ => by dsimp; positivity)
    (by simp [-Fintype.card_option])
  choose T t o using fun i => exists_on (e i).graph
  choose σ π p c m _ using fun i : ι => exists_split (A := ∅) (X := (e i).range) bot_le (h.idem none) (by simp [k]) ((t i).union (t none)) (by simp) (by simp)
    (On.inl (range_mem (o i))) (Class.bot _) (On.inr (o none))
  have fix i : e (some i) * σ i () = σ i () := Op.ext fun x => (Op.mem_range_idem (h.idem i)).1 (m i x)
  obtain ⟨g, -, o⟩ := exists_ops_into (Option.elim' (e none) (Sum.elim (σ · ()) fun i => π i () * e i)) Set.countable_empty z (by simp)
  replace o i := Set.empty_union Z ▸ o i ∅ (by simp)
  refine ⟨g • e none, (g • σ · ()), fun i => g • (π i () * e i), ?_, ?_, o none, fun i => o (some (.inl i)), fun i => o (some (.inr i)), fun i => ?_,
    fun i => ?_, fun {i j} n => ?_⟩
  · rw [← smul_mul', h.idem]
  · rw [← Op.rk_range, Op.range_smul, Emb.rk_eq, Op.rk_range, (k _).2]; positivity
  · rw [← smul_mul', (p i ()).2.2.1]
  · rw [← smul_mul', mul_assoc, fix]; congr 1; simpa using c i
  · rw [← smul_mul', ← fix, mul_assoc, ← mul_assoc (e i), h.ortho (by simpa)]; simp

end SteinbergForms.Descent
