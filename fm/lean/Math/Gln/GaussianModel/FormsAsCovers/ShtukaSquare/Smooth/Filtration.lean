import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.LabelledRing

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Grand.Variety (ev od commute_evenEmbedding_oddEmbedding)
open Gens (all)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ ι : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C ρ κ ε : ℝ} {N₀ : ℕ}

theorem Square.move_mem' (J) {D} {s : S.R} (h : s ∈ S.sec D) : QuaternionForms.move J s ∈ S.sec D := let ⟨g, e⟩ := QuaternionForms.exists_move_eq J s; e ▸ S.copy_mem g h

structure IsColouring {T : Type} [TopologicalSpace T] (E : Set T) (V : ι → Set T) (colour : ι → Fin N₀) : Prop where
  isOpen (i : ι) : IsOpen (V i)
  cover : E ⊆ ⋃ i, V i
  disjoint {i j : ι} : colour i = colour j → i ≠ j → Disjoint (V i) (V j)

namespace Cells.Action
variable (a : 𝓒.Action S 𝔾)

theorem isLocal_at {D} {F : Set S.R} (m : F ⊆ S.sec D) (h : ∀ y, ∀ c ∈ a.levels.cell ⊥, F.MapsTo (a.act (onSide y c)) F) : a.levels.IsLocal fun _ => .at D F :=
  ⟨fun _ => Set.image_subset_iff.2 m, monotone_const, by rintro y l c k _ ⟨_, ⟨f, x, rfl⟩, rfl⟩; exact ⟨_, h y c (𝓒.anti bot_le k) x, rfl⟩⟩

theorem exists_chain (small : 𝓒.IsSmall S C) (sharp : S.IsSharp K (𝓒.set ⊥) ρ κ) (thin : S.HasThinLayers K (𝓒.set ⊥)) (pos : 0 < ε) : ∃ D₀ ≥ 0, ∀ N₀ N, ∃ ε' > 0,
    ∀ {I} {V : Fin (I + 1) → _} {colour : _ → Fin N₀}, IsColouring 𝓒.E V colour → ∀ δ₀ > 0, ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (𝔪 : J → Gens S.R)
    (piece : J → Fin (I + 1)), a.levels.IsChain 𝔪 D₀ ∧ (∀ j, ∀ p ∈ 𝔪 j, ∀ s, Commute (od (od s)) p.2) ∧ ∀ {Ω : Type} [Fintype Ω] {X : Ω → Set 𝔎} {χ : Ω → S.R} {E E'}
    {f : J → Ω → Fin N → S.R}, (∀ ω, 𝓒.IsPiece (X ω)) → (Pairwise fun i j => Disjoint (X i) (X j)) → (∀ ω, χ ω ∈ S.eqns (𝓒.set ⊥ \ 𝓒.box (X ω) .univ) 1 E) →
    (∀ j ω t, f j ω t ∈ S.sec E' ∧ S.Nearly (𝓒.box (X ω) (V (piece j))) δ₀ ε' (f j ω t)) → ∀ᶠ T in atTop,
      ∑ j, K.excess ((𝔪 j).mul (.of (E' + E) fun x : Ω × Fin N => od (od (f j x.1 x.2 * χ x.1)))) (.after 𝔪 j ∪ S.rels (𝓒.set ⊥)) T ≤ .ofReal ε := by
  obtain ⟨D₀, p₀, thin⟩ := thin ε pos
  refine ⟨D₀ + 1, add_nonneg p₀ zero_le_one, fun N₀ N => (thin (N₀ * N)).imp fun ε' ⟨pε, thin⟩ => ⟨pε, fun {I V colour} col δ₀ pδ₀ => ?_⟩⟩
  obtain ⟨W, compact, sub, cover⟩ := 𝓒.isCompact.finite_compact_cover .univ V (fun i _ => col.isOpen i) (by simpa using col.cover)
  choose O o inner outer using fun i => (compact i).exists_isOpen_closure_subset ((col.isOpen i).mem_nhdsSet.2 (sub i))
  obtain ⟨_, pE, _, _, part⟩ := exists_partition (S := S) (A := 𝓒.set ⊥) (fun _ m => by
      obtain ⟨g, m, x, k, e⟩ := 𝓒.mem_box.1 m
      obtain ⟨i, -, w⟩ := Set.mem_iUnion₂.1 (cover.le k.1)
      exact Set.mem_iUnion_of_mem i (𝓒.mem_box.2 ⟨g, m, x, ⟨k.1, w⟩, e⟩))
    fun i => small.box subset_rfl (𝓒.compact ⊥) (by simp) (compact i).isClosed (o i) (inner i)
  obtain ⟨D₁, narrow, δ₁, pδ₁, ψ, denom, off⟩ := part.narrow pE
  obtain ⟨k, pk, le₀, le₁⟩ := ((eventually_gt_atTop 0).and (tendsto_inv_atTop_nhds_zero_nat.eventually ((eventually_le_nhds pδ₀).and (eventually_le_nhds pδ₁)))).exists
  have pδ : 0 < (k : ℝ)⁻¹ := by positivity
  have one : k * (k : ℝ)⁻¹ = 1 := by field_simp
  generalize (k : ℝ)⁻¹ = δ at le₀ le₁ pδ one
  have below {j : ℕ} (l : j ≤ k) : j * δ ≤ 1 := one ▸ by gcongr
  let 𝔢 (j : ℕ) : Gens S.R := .at ((j * δ) • D₀) (ev '' S.eqns (𝓒.set ⊥) (j * δ) ((j * δ) • D₀))
  let A (i) := (od <| ev ·) '' S.eqns (𝓒.box (𝓒.cell ⊥) (O i)ᶜ) δ D₁
  let 𝔞 (i : WithBot (Fin (I + 1))) : Gens S.R := i.recBotCoe (.at 0 {1}) fun i => .at D₁ (A i)
  let 𝔪 (j : Fin k ×ₗ WithBot (Fin (I + 1))) := (𝔢 (ofLex j).1).mul (𝔞 (ofLex j).2)
  have loc (j) : a.levels.IsLocal fun _ => 𝔢 j := a.isLocal_at (Set.image_subset_iff.2 fun _ h => move_mem' _ h.1) <| by
    rintro y c m _ ⟨f, h, rfl⟩; exact ⟨_, ⟨a.mem _ h.1, a.stable y m h.2⟩, (a.move ..).symm⟩
  have loc' (i) : a.levels.IsLocal fun _ => 𝔞 i := by
    cases i
    · exact a.isLocal_at (by simpa using S.one_mem) (by simp)
    · refine a.isLocal_at (Set.image_subset_iff.2 fun _ h => move_mem' _ (move_mem' _ h.1)) ?_
      rintro y c m _ ⟨f, h, rfl⟩; exact ⟨_, ⟨a.mem _ h.1, a.stable y m h.2⟩, by simp [ev, od, a.move]⟩
  refine ⟨_, inferInstance, inferInstance, 𝔪, fun j => (ofLex j).2.unbotD 0, ⟨fun j => ⟨fun l => Gens.mul_subset S.mul_mem ((loc _).subset l) ((loc' _).subset l),
    monotone_const, fun y _ _ m => Gens.map_mul.trans_subset (Gens.mul_mono ((loc _).stable y m) ((loc' _).stable y m))⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact Set.mem_iUnion_of_mem (toLex (⟨0, pk⟩, ⊥)) ⟨_, ⟨_, ⟨1, ⟨by simpa using S.one_mem, by simpa using .of_poly (one_mem _)⟩, rfl⟩, rfl⟩, _, ⟨1, rfl, rfl⟩, by simp⟩
  · refine toLex.surjective.forall.2 <| Prod.forall.2 fun j i => Set.forall_mem_image2.2 (Set.forall_mem_image.2 fun _ _ q m => ?_)
    have : q.1 ∈ Set.Icc 0 1 := by cases i <;> obtain ⟨_, -, rfl⟩ := m; exacts [by simp, narrow]
    exact ⟨add_nonneg (smul_nonneg (by positivity) p₀) this.1, add_le_add (smul_le_of_le_one_left p₀ (below j.2.le)) this.2⟩
  · refine toLex.surjective.forall.2 <| Prod.forall.2 fun j i => Set.forall_mem_image2.2 (Set.forall_mem_image.2 (Set.forall_mem_image.2 fun _ _ q m s => (commute_evenEmbedding_oddEmbedding ..).symm.mul_right ?_))
    cases i
    · obtain ⟨_, rfl, rfl⟩ := m; simp
    · obtain ⟨_, ⟨f, -, rfl⟩, rfl⟩ := m; exact (commute_evenEmbedding_oddEmbedding f s).symm.map od
  intro Ω _ X χ E E' f piece disj cut near
  have secs (j) : (Gens.of (E' + E) fun x : Ω × Fin N => od (od (f j x.1 x.2 * χ x.1))) ⊆ all S.sec :=
    Set.range_subset_iff.2 fun _ => move_mem' _ (move_mem' _ (S.mul_mem (near ..).1 (cut _).1))
  have onto : ∀ᶠ T in atTop, K.excess {(0, 1)} ((⋃ i : Fin (I + 1), 𝔞 i) ∪ S.rels (𝓒.set ⊥)) T = 0 :=
    (sharp.onto (σ := od (ev _)) ((denom.move _).move _)).mono fun T h => K.G.zero_trans h <| K.G.eq_zero <| by
      simp only [Space₂.ideal_union]
      refine sup_le_sup_right (K.ideal_le_iff.2 fun _ e ξ m => ?_) _
      subst e; simp only [map_sum, Finset.sum_smul]
      exact sum_mem fun i _ => K.smul_mem_ideal (p := (D₁, _)) (Set.mem_iUnion_of_mem i ⟨_, ⟨_, ⟨(off i).1, ((off i).2.mono le₁ le_rfl).subset
        (Set.subset_sdiff.2 ⟨𝓒.box_mono subset_rfl (by simp), 𝓒.disjoint_box (.inr disjoint_compl_left)⟩)⟩, rfl⟩, rfl⟩) m
  let row (j : Fin k) (c : Fin N₀ × Fin N) : Set S.R := {z | ∃ i ω, colour i = c.1 ∧ ∃ x ∈ A i, x * od (od (f (toLex (j, i)) ω c.2 * χ ω)) = z}
  have slight (j c) : S.IsSlight (𝓒.set ⊥) δ ε' (row j c) := by
    refine isSlight (ι := {i // colour i = c.1} × Ω) (U := fun x => 𝓒.box (X x.2) (closure (O x.1))) (V := fun x => 𝓒.box (X x.2) (V x.1))
      (f := fun x => od (od (f (toLex (j, x.1.1)) x.2 c.2)))
      (fun x y n => 𝓒.disjoint_box ((ne_or_eq x.2 y.2).imp (disj ·) fun e => col.disjoint (x.1.2.trans y.1.2.symm) fun e' => n (by ext1; exacts [Subtype.ext e', e])))
      (fun _ => 𝓒.box_mono subset_rfl (outer _)) (fun _ => small.box (piece _).1 (piece _).2 (piece _).3 isClosed_closure (col.isOpen _) (outer _))
      (by simpa using below pk) pε.le (fun _ => S.poly_mem (move_mem' _ (move_mem' _ (near ..).1))) (fun x => (((near (toLex (j, x.1.1)) ..).2.mono le₀ le_rfl).move _).move _) ?_
    rintro _ ⟨i, ω, e, _, ⟨x, m, rfl⟩, rfl⟩
    have p : od (ev x) ∈ S.poly := S.poly_mem (move_mem' _ (move_mem' _ m.1))
    have q : od (od (χ ω)) ∈ S.poly := S.poly_mem (move_mem' _ (move_mem' _ (cut ω).1))
    refine ⟨(⟨i, e⟩, ω), _, S.poly.mul_mem p q, ((((m.2.move _).move _).mul_right q).union
      (((((cut ω).2.mono (by simpa using below pk) le_rfl).move _).move _).mul_left p)).subset fun _ ⟨m, n⟩ => ?_, ?_⟩
    · refine or_iff_not_imp_right.2 fun h => ?_
      obtain ⟨g, k, x, e, rfl⟩ := 𝓒.mem_box.1 (not_not.1 fun k => h ⟨m, k⟩)
      exact 𝓒.mem_box.2 ⟨g, (piece ω).1 k, x, ⟨e.1, fun o => n (𝓒.mem_box.2 ⟨g, k, x, ⟨e.1, subset_closure o⟩, rfl⟩)⟩, rfl⟩
    · simpa only [map_mul] using ((commute_evenEmbedding_oddEmbedding x _).map od).left_comm _
  have layer (j : Fin k) := thin δ pδ (j * δ) (by positivity) (by simpa [add_mul] using below j.2) (D₁ + (E' + E)) (row j <| finProdFinEquiv.symm ·) fun c => ⟨by
    rintro _ ⟨i, ω, -, x, m, rfl⟩; exact S.mul_mem ((loc' i).subset ⊥ ⟨x, m, rfl⟩) (secs _ ⟨(ω, _), rfl⟩), by
    rintro _ ⟨i, ω, -, _, ⟨x, -, rfl⟩, rfl⟩; exact ⟨_, map_mul ..⟩, slight ..⟩
  have top (j : Fin k) := absorb (𝔟 := .after 𝔪 (toLex (j, ⊥)) ∪ S.rels (𝓒.set ⊥)) onto ((loc j).subset ⊥) (Set.forall_mem_image.2 fun _ _ => le_refl ((j * δ) • D₀))
    Set.subset_union_right
  filter_upwards [eventually_all.2 layer, eventually_all.2 top] with T layer top
  rw [← toLex.sum_comp, Fintype.sum_prod_type]
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => le_trans ?_ (layer j)).trans (by simp [← ENNReal.ofReal_nsmul, -nsmul_eq_mul]; simp [mul_left_comm _ ε, one])
  have later {x y} (l : x < y) : 𝔪 y ⊆ .after 𝔪 x ∪ S.rels (𝓒.set ⊥) := fun _ m => .inl (Set.mem_biUnion l m)
  let Y (i : Fin (I + 1)) := (𝔪 (toLex (j, i))).mul (.of (E' + E) fun x : Ω × Fin N => od (od (f (toLex (j, i)) x.1 x.2 * χ x.1)))
  refine le_trans ?_ ((K.sum_excess Y _ T).trans_le (K.excess_mono (Set.iUnion_subset fun i => (Gens.mul_assoc ..).trans_subset (Gens.mul_mono subset_rfl ?_)) subset_rfl))
  · refine (Fintype.sum_option _).trans_le ((add_le_add ((K.G.mono_left (K.isSub_Γ.ideal_mul_le (secs _) |>.trans
      (K.isSub_Γ.ideal_mul_le ((loc' ⊥).subset ⊥)))).trans ((top j).trans (K.G.eq_zero (K.ideal_mono ?_)).le))
        (Finset.sum_le_sum fun i _ => K.G.anti_right ?_)).trans (zero_add _).le)
    · exact (Set.image2_iUnion_right ..).trans_subset (Set.iUnion_subset fun i => later (y := toLex (j, i)) (Prod.Lex.right _ (WithBot.bot_lt_coe i)))
    rw [K.ideal_union (𝔞 := .after Y i)]
    refine sup_le (K.ideal_le_iff.2 fun p m ξ x => ?_) (K.ideal_mono (Set.union_subset ?_ Set.subset_union_right))
    · obtain ⟨i', l, m⟩ := Set.mem_iUnion₂.1 m
      exact K.ideal_mono (later (y := toLex (j, i')) (Prod.Lex.right _ (WithBot.coe_lt_coe.2 l))) (K.isSub_Γ.ideal_mul_le (secs _) (K.smul_mem_ideal m x))
    obtain l | e := (Nat.succ_le_of_lt j.2).lt_or_eq
    · refine .trans (le_of_eq ?_) (later (y := toLex (⟨_, l⟩, ⊥)) (Prod.Lex.left _ _ j.1.lt_succ_self))
      simp [𝔪, 𝔢, 𝔞, Gens.at.eq_1 0, add_mul]
    · rintro _ ⟨_, ⟨f, m, rfl⟩, rfl⟩
      exact .inr ⟨move_mem' _ m.1, (m.2.move _).mono (one.ge.trans (by simp [← e, add_mul])) le_rfl⟩
  · rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨⟨ω, t⟩, rfl⟩, rfl⟩
    exact ⟨_, Set.mem_iUnion_of_mem (finProdFinEquiv (colour i, t)) (by rw [Equiv.symm_apply_apply]; exact ⟨i, ω, rfl, x, m, rfl⟩), rfl⟩

end Cells.Action
end FormsAsCovers.Blur.Diagonal
