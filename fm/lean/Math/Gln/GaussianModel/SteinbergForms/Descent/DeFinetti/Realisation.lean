import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.Idempotents

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Twigs
open GaussianFoundations.Laurent (Op)

variable {Ω Ω' : Lin} {J : Type} [Preorder J]

namespace Rep

variable (ρ : Rep Ω J)

@[simps] def map (φ : Op Ω →+* Op Ω') : Rep Ω' J :=
  ⟨fun w' w => φ (ρ.f w' w), fun n => by simp [ρ.zero n], fun a b => by rw [← map_mul, ρ.mul a b], fun _ _ n => by rw [← map_mul, ρ.orth _ _ n, map_zero]⟩

@[simp] theorem id_mul (w' w) : ρ.f w' w' * ρ.f w' w = ρ.f w' w := by by_cases l : w ≤ w'; exacts [ρ.mul l le_rfl, by simp [ρ.zero l]]

@[simp] theorem mul_id (w' w) : ρ.f w' w * ρ.f w w = ρ.f w' w := by by_cases l : w ≤ w'; exacts [ρ.mul le_rfl l, by simp [ρ.zero l]]

theorem idempotents : OrthogonalIdempotents fun w => ρ.f w w := ⟨fun _ => ρ.id_mul .., fun _ _ => ρ.orth _ _⟩

theorem mul_value [Fintype J] (C) (w') : ρ.f w' w' * value ρ.f C = ∑ w, ρ.f w' w * C w' w := by
  simp only [value, mul_sum, ← mul_assoc]; rw [Fintype.sum_eq_single w' fun v n => by simp [ρ.orth _ _ n.symm]]; simp

end Rep

variable [Tensor Ω] [Fintype J] [DecidableEq J] {D : Dg Ω J} {ρ : Rep Ω J} {U : J →o Set Site} {C : Matrix J J (Op Ω)} {Z : Set Site}

theorem Dg.Contains.bounds (h : D.Contains ρ U) (o : D.LiesOn U) (c : C ∈ adm U) :
    ‖value ρ.f C‖ ≤ D.rank C ∧ D.rank C ≤ ‖value ρ.f C‖ + (D.total - ρ.total) := by
  let σ := mat (.of fun (p : J × D.ι) (_ : Unit) => h.σ p.1 p.2)
  have inj (a : Op Ω) (e : (∑ w, ρ.f w w) * a = a) : exc (σ.image a.range) (.pi D.bot) = ‖a‖ := by
    have z : a.range ⊓ σ.preimage (.pi D.bot) = ⊥ := le_bot_iff.1 fun x m => Lin.Sub.mem_bot.2 (funext fun _ => by
      obtain ⟨y, k⟩ := Op.mem_range.1 m.1
      rw [← k, ← e, Op.mul_apply, k, Op.sum_apply]
      exact sum_eq_zero fun w _ => by simpa [← h.π_σ, σ] using h.π_bot (Lin.Sub.mem_pi.1 (Lin.Map.mem_preimage.1 m.2) w))
    rw [excess_eq_rank_sub_rank_inf₂, ← σ.image_inf_preimage, z, σ.rk_image, excess_eq_rank_sub_rank_inf₂, le_bot_iff.1 ((inf_le_inf_left _ (σ.preimage_mono _root_.bot_le)).trans z.le)]; simp
  have key x : D.hom C (σ x) - σ (fun _ => value ρ.f C (x ())) ∈ Lin.Sub.pi D.bot := Lin.Sub.mem_pi.2 fun w' => by
    have e i : h.σ w' i * value ρ.f C = ∑ w, h.σ w' i * (ρ.f w' w * C w' w) := by rw [← mul_sum, ← ρ.mul_value, ← mul_assoc, h.σ_mul]
    convert neg_mem (sum_mem (S := D.bot w') (t := univ) (f := fun w i => h.σ w' i (ρ.f w' w (C w' w (x ()))) - h.σ w i (C w' w (x ()))) fun w _ => ?_) using 1
    · ext i
      have k w : h.σ w i (C w' w (x ())) = C w' w (h.σ w i (x ())) := DFunLike.congr_fun (commute (h.on_σ w i) (c w' w).2).eq _
      simpa [σ, k] using DFunLike.congr_fun (e i) (x ())
    by_cases l : w ≤ w'; exacts [h.natural _ l, by simp [(c w' w).1 l]]
  have eq : exc ((D.hom C).image σ.range) (.pi D.bot) = ‖value ρ.f C‖ := by
    rw [← inj _ (by simp only [sum_mul, ρ.mul_value]; rfl), exc, exc]; congr 2
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> simp only [SetLike.le_def, Lin.Map.mem_image, Op.mem_range, Lin.Sub.mem_sup]
    · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact ⟨_, ⟨fun _ => _, ⟨x (), rfl⟩, rfl⟩, _, key x, add_sub_cancel ..⟩
    · rintro _ ⟨y, ⟨x, e⟩, rfl⟩; exact ⟨_, ⟨_, ⟨fun _ => x, trivial, rfl⟩, rfl⟩, _, neg_mem (key fun _ => x), by simp only [e]; abel⟩
  have le : σ.range ≤ .pi D.top := Lin.Map.image_le_iff.2 fun x _ => by simp [σ, h.σ_mem]
  refine ⟨by rw [← eq, Dg.rank]; gcongr, ?_⟩
  have tot : ρ.total ≤ exc σ.range (.pi D.bot) := by
    rw [Rep.total, ← norm_sum_idem ρ.idempotents, ← inj _ ρ.idempotents.isIdempotentElem_sum]; gcongr; exact σ.image_mono le_top
  have a := (D.hom C).excess_image_le₄ (.pi D.top) (σ.range ⊔ .pi D.bot)
  rw [excess_of_ge₂ (sup_le le Dg.pi_le)] at a
  have b : exc ((D.hom C).image (.pi D.bot)) (.pi D.bot) = 0 := excess_eq_zero₂.2 (Lin.Map.image_le_iff.2 fun x m =>
    Lin.Map.mem_preimage.2 (Dg.hom_mem D.bot_mono (fun j => (o j).2) c x m))
  grw [Dg.rank, excess_triangle₄ _ ((D.hom C).image (σ.range ⊔ .pi D.bot)), a, Lin.Map.image_sup, excess_sup_le₂, eq, b, tot, Dg.total_eq, exc]
  linarith

theorem Dg.Contains.le_rank (h : D.Contains ρ U) (o : D.LiesOn U) (c : C ∈ adm U) : ‖value ρ.f C‖ ≤ D.rank C := (h.bounds o c).1

theorem Dg.Contains.rank_le (h : D.Contains ρ U) (o : D.LiesOn U) (c : C ∈ adm U) : D.rank C ≤ ‖value ρ.f C‖ + (D.total - ρ.total) := (h.bounds o c).2

open Classical in
def trim {R : Type} [Zero R] (C : Matrix J J R) : Matrix J J R := .of fun w' w => if w ≤ w' then C w' w else 0

theorem trim_mem (o : ∀ w' w, On (U w)ᶜ (C w' w).graph) : trim C ∈ adm U := fun w' w => by by_cases l : w ≤ w' <;> simp [trim, l, o]

omit [Tensor Ω] [DecidableEq J] in
@[simp] theorem value_trim : value ρ.f (trim C) = value ρ.f C := by
  unfold value trim; congr! 2 with w' _ w; by_cases l : w ≤ w'; exacts [by simp [l], by simp [ρ.zero l]]

omit [Tensor Ω] [Preorder J] [DecidableEq J] in
theorem value_mem {P : Class Ω} {f : J → J → Op Ω} (a : ∀ w' w, P (f w' w).graph) (b : ∀ w' w, P (C w' w).graph) : P (value f C).graph :=
  op_sum fun _ => op_sum fun _ => op_mul (a ..) (b ..)

omit [Preorder J] [DecidableEq J] [Fintype J] in
theorem arrows_mem {q} {P : Class Ω} {f : Fin q → J → J → Op Ω} {w' w} (a : ∀ i, P (f i (w' i) (w i)).graph) : P (arrows f w' w).graph :=
  (ops P).list_prod_mem (List.forall_mem_ofFn_iff.2 a)

omit [Preorder J] [DecidableEq J] in
theorem value_comm {R J' : Type} [Ring R] [Fintype J'] {f : J → J → R} {g : J' → J' → R} (c : ∀ a b u v, Commute (f a b) (g u v)) (C : J → J → J' → J' → R) :
    value f (.of fun a b => value g (.of (C a b))) = value g (.of fun u v => value f (.of (C · · u v))) := by
  simp only [value, Matrix.of_apply, mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun (a, b, u, v) => (u, v, a, b), fun (a, b, u, v) => (u, v, a, b), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => (c ..).left_comm _

omit [Preorder J] in
theorem value_arrows_succ {R : Type} [Ring R] {q} (f : Fin (q + 1) → J → J → R) (C) : value (arrows f) C =
    value (f 0) (.of fun v' v => value (arrows (f ·.succ)) (.of fun w' w => C (Fin.cons v' w') (Fin.cons v w))) := by
  simp only [value, ← (Fin.consEquiv fun _ => J).sum_comp, Fintype.sum_prod_type, Matrix.of_apply, mul_sum]
  congr! 1; rw [sum_comm]; simp [arrows, mul_assoc, Fin.consEquiv]

theorem norm_arrows {q : ℕ} {ρ ρ' : Fin q → Rep Ω J} {U : Fin q → J →o Set Site} {r : Fin q → ℝ} (o : ∀ i, (ρ i).LiesOn (U i)) (o' : ∀ i, (ρ' i).LiesOn (U i))
    (d : Pairwise fun i l => ∀ v w, Disjoint (U i v) (U l w)) (e : ∀ i, ∀ C ∈ adm (U i), ‖value (ρ' i).f C‖ = r i * ‖value (ρ i).f C‖)
    {C : Matrix (Fin q → J) (Fin q → J) (Op Ω)} (c : ∀ w' w i, On (U i (w i))ᶜ (C w' w).graph) :
    ‖value (arrows fun i => (ρ' i).f) C‖ = (∏ i, r i) * ‖value (arrows fun i => (ρ i).f) C‖ := by
  induction q with | zero => simp [value, arrows] | succ q ih
  have off {ρ : Fin (q + 1) → Rep Ω J} (o : ∀ i, (ρ i).LiesOn (U i)) (v w' w) : On (U 0 v)ᶜ (arrows (fun i : Fin q => (ρ i.succ).f) w' w).graph :=
    arrows_mem fun i => On.compl (o _ _ _) (d i.succ_ne_zero.symm _ _)
  rw [value_arrows_succ, value_arrows_succ, ← value_trim, e 0 _ (by exact trim_mem fun v' v => value_mem (off o' v) fun w' w => c (Fin.cons v' w') (Fin.cons v w) 0), value_trim,
    value_comm fun _ _ _ _ => commute (o 0 _ _) (off o' _ _ _), value_comm fun _ _ _ _ => commute (o 0 _ _) (off o _ _ _),
    ih (fun i => o i.succ) (fun i => o' i.succ) (fun _ _ n => d (by simpa)) (fun i => e i.succ), Fin.prod_univ_succ, mul_assoc]
  exact fun w' w i => value_mem (fun _ _ => On.compl (o 0 _ _) (d i.succ_ne_zero _ _)) fun v' v => by simpa using c (Fin.cons v' w') (Fin.cons v w) i.succ

abbrev Dg.scale (D : Dg Ω J) (m : ℕ) (Q : Ω.Sub Unit) : Dg Ω J :=
  have h : Monotone fun X : Ω.Sub D.ι => (X ⊓ Q.pow _).left (Fin m) := fun _ _ l _ h => mem_left.2 fun k => inf_le_inf_right _ l (mem_left.1 h k)
  ⟨_, _, _, h.comp D.top_mono, h.comp D.bot_mono, fun j => h (D.bot_le j)⟩

theorem Dg.rank_scale {E : Op Ω} (i : E * E = E) (e : On Z E.graph) (o : D.LiesOn fun _ => Zᶜ) (c : ∀ w' w, On Zᶜ (C w' w).graph) (m : ℕ) :
    (D.scale m E.range).rank C = m * ‖E‖ * D.rank C := by
  have p (X : J → Ω.Sub D.ι) : (Lin.Sub.pi fun j => (X j ⊓ E.range.pow _).left (Fin m)) = ((Lin.Sub.pi X ⊓ E.range.pow _).left (Fin m)).reindex (.prodAssoc ..) := by
    ext; simp [-Op.mem_range]; aesop (erase Op.mem_range)
  have q (X : Ω.Sub (J × D.ι)) : ((D.scale m E.range).hom C).image ((X.left (Fin m)).reindex (.prodAssoc ..)) = (((D.hom C).image X).left (Fin m)).reindex (.prodAssoc ..) := by
    simp only [← Lin.Map.image_left, reindex_eq_map, ← Lin.Map.image_ofMat, ← Lin.Map.image_comp]; congr 1; ext; rw [Lin.Map.comp_apply, hom_apply]; simp
  have t : On Zᶜ (Lin.Sub.pi D.top) := Class.pi _ fun j => (o j).1
  have im : On Zᶜ ((D.hom C).image (.pi D.top)) := ((hasMap_mat c).left).image t
  have cut {X : Ω.Sub (J × D.ι)} (x : On Zᶜ X) : X ⊓ E.range.pow _ = (diag _ E).image X := (image_idem i ⟨_, x, by simpa⟩).symm
  have comm : (D.hom C).comp (diag _ E) = (diag _ E).comp (D.hom C) := by
    ext; simp only [Lin.Map.comp_apply, hom_apply, diag_apply, map_sum, ← Op.mul_apply, (commute e (c ..)).eq]
  have ex (X Y : Ω.Sub (J × D.ι)) : exc ((X.left (Fin m)).reindex (.prodAssoc ..)) ((Y.left (Fin m)).reindex (.prodAssoc ..)) = m * exc X Y := by
    rw [excess_eq_rank_sub_rank_inf₂, show _ ⊓ _ = ((X ⊓ Y).left (Fin m)).reindex (.prodAssoc ..) by ext; simp [forall_and], excess_eq_rank_sub_rank_inf₂]; simp [mul_sub]
  refine (congrArg₂ (fun X Y => exc (((D.scale m E.range).hom C).image X) Y) (p D.top) (p D.bot)).trans ?_
  rw [q, ex, cut t, ← Lin.Map.image_comp, comm, Lin.Map.image_comp, ← cut im, mul_assoc, mul_comm ‖E‖, ← Op.rk_range, rank,
    ← exc_inf_pow_eq_exc_mul_rk im (Class.pi _ fun j => (o j).2) (by simpa using range_mem e), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  congr 3; ac_rfl

variable [Complete Ω] [IsRich Ω]

theorem Dg.exists_rep (u : ∀ j, (U j).Countable) (z : Z.Infinite) (l : ∀ j, Z ⊆ U j) (o : D.LiesOn (U · \ Z)) (t : D.total ≤ 1) :
    ∃ ρ : Rep Ω J, ρ.LiesOn U ∧ ρ.total = D.total ∧ Nonempty (D.Contains ρ U) := by
  classical
  obtain ⟨e, h, k⟩ := exists_idempotents (Ω := Ω) z (fun _ => exc_nonneg ..) t
  let S := (⋃ j, U j) \ Z
  have s : S.Countable := (Set.countable_iUnion u).mono Set.sdiff_subset
  let p (e : J → Op Ω) (σ π : J → D.ι → Op Ω) := ∀ w, (∀ i, σ w i * e w = σ w i ∧ e w * π w i = π w i) ∧ ∑ i, π w i * σ w i = e w ∧
    (∀ x, (σ w · x) ∈ D.top w) ∧ (∀ x ∈ D.bot w, ∑ i, π w i (x i) = 0) ∧ ∀ x ∈ D.top w, (fun j => σ w j (∑ i, π w i (x i)) - x j) ∈ D.bot w
  obtain ⟨e, σ, π, h, k, on, H⟩ : ∃ e σ π, OrthogonalIdempotents e ∧ (∀ w, ‖e w‖ = exc (D.top w) (D.bot w)) ∧
      (∀ w i, On (U w) (σ w i).graph ∧ On (U w) (π w i).graph) ∧ p e σ π := by
    choose σ π a b c d f using fun w => exists_split (A := S \ U w) (D.bot_le w) (h.idem w) (k w).2 (u w) (s.mono Set.sdiff_subset) Set.disjoint_sdiff_left
      (On.mono (o w).1 Set.sdiff_subset) (On.mono (o w).2 Set.sdiff_subset) (On.mono (k w).1 (l w))
    obtain ⟨g, fix, on⟩ := exists_ops_into (Sum.elim σ.uncurry π.uncurry) s z Set.disjoint_sdiff_left
    have fx {w} {X : Ω.Sub D.ι} (o : On (U w \ Z) X) : perm g X = X := On.fixed o fun x m => fix x ⟨Set.mem_iUnion_of_mem w m.1, m.2⟩
    have tr {a b : Type} [Fintype a] [Fintype b] (M : a → b → Op Ω) {X Y} (x : perm g X = X) (y : perm g Y = Y) (h : ∀ x ∈ X, (fun i => ∑ j, M i j (x j)) ∈ Y) :
        ∀ x ∈ X, (fun i => ∑ j, (g • M i j) (x j)) ∈ Y := x ▸ y ▸ sum_mem_map (perm g).toHom M h
    refine ⟨(g • e ·), (g • σ · ·), (g • π · ·), h.map (MulSemiringAction.toRingHom _ _ g), fun w => by simpa using (k w).2,
      fun w i => Set.union_eq_left.2 (l w) ▸ ⟨on (.inl (w, i)) _ (a w i).1, on (.inr (w, i)) _ (a w i).2.1⟩, fun w =>
      ⟨fun i => by simp [← smul_mul', a w i], by simp only [← smul_mul', ← smul_sum, b], fun x => ?_, ?_, ?_⟩⟩
    · simpa using tr (fun i (_ : Unit) => σ w i) (X := ⊤) (by simp) (fx (o w).1) (by simp [c]) (fun _ => x) trivial
    · simpa [funext_iff] using tr (fun _ : Unit => π w) (Y := ⊥) (fx (o w).2) (by simp) (by simpa [funext_iff] using d w)
    have q (σ π : D.ι → Op Ω) (x : D.ι → Ω.M) j : ∑ i, (σ j * π i - if j = i then 1 else 0 : Op Ω) (x i) = σ j (∑ i, π i (x i)) - x j := by
      simp [apply_ite (DFunLike.coe (F := Op Ω)), ite_apply]
    simpa only [smul_sub, smul_mul', smul_ite, smul_one, smul_zero, q (g • σ w ·) (g • π w ·)] using
      tr (fun j i => σ w j * π w i - if j = i then 1 else 0) (fx (o w).1) (fx (o w).2) (by simpa only [q] using f w)
  choose a b c d f using H
  refine ⟨⟨fun w' w => if w ≤ w' then ∑ i, π w' i * σ w i else 0, fun n => by simp [n], fun {u v w} x y => ?_, fun {v v'} w u n => ?_⟩, fun w' w => ?_,
    by simp [Rep.total, total, b, k], ⟨σ, π, fun _ _ => (on ..).1, fun _ _ => (on ..).2, c, by simp [b, a], by simp, d _ _,
      fun x l => by simpa [l] using f _ _ (D.top_mono l (c _ x))⟩⟩
  · ext m; simpa [x, y, x.trans y, sub_eq_zero, -map_sum] using d w _ (D.bot_mono y (f v _ (D.top_mono x (c u m))))
  · split_ifs <;> try simp only [mul_zero, zero_mul]
    rw [sum_mul_sum]; refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rw [← (a v i).1, ← (a v' j).2]; simp only [mul_assoc]; rw [← mul_assoc (e v), h.ortho n]; simp
  dsimp only; split; exacts [op_sum fun i => op_mul (on ..).2 (On.mono (on ..).1 (U.mono ‹_›)), by simp]

theorem Dg.rank_single {Ω : Lin} [Tensor Ω] {D : Dg Ω J} (j) : D.rank (Matrix.single j j 1) = exc (D.top j) (D.bot j) := by
  have e : (D.hom (Matrix.single j j 1)).image (.pi D.top) = .pi fun w => if w = j then D.top w else ⊥ := by
    have a x : D.hom (Matrix.single j j 1) x = fun p => if p.1 = j then x p else 0 := by
      ext ⟨w, i⟩; by_cases c : j = w <;> simp [Matrix.single_apply, apply_ite (DFunLike.coe (F := Op Ω)), ite_apply, c, eq_comm (a := w)]
    ext x; simp only [Lin.Map.mem_image, a, Lin.Sub.mem_pi]; constructor
    · rintro ⟨y, h, rfl⟩ w; split <;> simp [*]
    refine fun h => ⟨x, fun w => ?_, funext fun ⟨w, i⟩ => ?_⟩ <;> have := h w <;> split at this <;> simp_all [funext_iff]
  rw [rank, e, excess_eq_rank_sub_rank_inf₂, show _ ⊓ _ = Lin.Sub.pi fun w => (if w = j then D.top w else ⊥) ⊓ D.bot w by ext; simp [forall_and], rk_pi, rk_pi, ← sum_sub_distrib,
    Fintype.sum_eq_single j fun w n => by simp [n]]
  simp [excess_eq_rank_sub_rank_inf₂]

omit [Tensor Ω] [Preorder J] in
@[simp] theorem value_single {R : Type} [Ring R] (f : J → J → R) (w' w c) : value f (Matrix.single w' w c) = f w' w * c := by simp [value, Matrix.single_apply, ite_and]

omit [Complete Ω] [IsRich Ω] in
theorem single_mem {w' w} (l : w ≤ w') {c : Op Ω} (o : On (U w)ᶜ c.graph) : Matrix.single w' w c ∈ adm U := fun v' v => by
  rw [Matrix.single_apply]; split <;> aesop

theorem Dg.exists_scaled (u : ∀ j, (U j).Countable) (z : Z.Infinite) (l : ∀ j, Z ⊆ U j) (o : D.LiesOn (U · \ Z)) {r : ℝ} (p : 0 ≤ r) (t : r * D.total ≤ 1) :
    ∃ ρ : Rep Ω J, ρ.LiesOn U ∧ (∀ j, ‖ρ.f j j‖ = r * exc (D.top j) (D.bot j)) ∧ ∀ C ∈ adm U, ‖value ρ.f C‖ = r * D.rank C := by
  obtain ⟨Y, Y', y, y', d, a, b⟩ : ∃ Y Y' : Set Site, Y.Infinite ∧ Y'.Infinite ∧ Disjoint Y Y' ∧ Y ⊆ Z ∧ Y' ⊆ Z :=
    let ⟨_, y, d⟩ := exists_infinite_family Bool z; ⟨_, _, (y _).1, (y _).1, d Bool.false_ne_true, (y _).2, (y _).2⟩
  obtain ⟨m, lt⟩ := exists_nat_gt r
  obtain ⟨e, h, k⟩ := exists_idempotents (Ω := Ω) y (r := fun _ : Unit => r / m) (fun _ => div_nonneg p m.cast_nonneg)
    (by simpa using div_le_one_of_le₀ lt.le m.cast_nonneg)
  have rank {C} (c : C ∈ adm U) : (D.scale m (e ()).range).rank C = r * D.rank C := by
    have s j : U j \ Z ⊆ Yᶜ := fun _ m n => m.2 (a n)
    rw [rank_scale (h.idem ()) (k ()).1 (fun j => ⟨On.mono (o j).1 (s j), On.mono (o j).2 (s j)⟩)
      (fun w' w => On.mono (c w' w).2 (Set.compl_subset_compl.2 (a.trans (l w)))), (k ()).2, mul_div_cancel₀ _ (p.trans_lt lt).ne']
  have one j := single_mem (Ω := Ω) (U := U) (le_refl j) op_one
  have on {j} {X : Ω.Sub D.ι} (x : On (U j \ Z) X) : On (U j \ Y') ((X ⊓ (e ()).range.pow _).left (Fin m)) := by
    have := On.mono x (Set.sdiff_subset_sdiff_right b); have := range_mem (On.mono (k ()).1 (Set.subset_sdiff.2 ⟨a.trans (l j), d⟩)); in_class
  obtain ⟨ρ, lies, tot, ⟨H⟩⟩ := (D.scale m (e ()).range).exists_rep u y' (fun j => b.trans (l j)) (fun j => ⟨on (o j).1, on (o j).2⟩)
    (t.trans_eq' ((mul_sum ..).trans (sum_congr rfl fun j _ => by rw [← rank_single, ← rank (one j), rank_single])))
  have eq C (c : C ∈ adm U) : ‖value ρ.f C‖ = r * D.rank C := by
    have := H.bounds (fun j => ⟨On.mono (on (o j).1) Set.sdiff_subset, On.mono (on (o j).2) Set.sdiff_subset⟩) c
    linarith [rank c]
  exact ⟨ρ, lies, fun j => by simpa [rank_single] using eq _ (one j), eq⟩

end SteinbergForms.Descent
