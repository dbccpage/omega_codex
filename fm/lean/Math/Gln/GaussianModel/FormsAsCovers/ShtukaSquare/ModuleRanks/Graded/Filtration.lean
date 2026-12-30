import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ApproximateEquations
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Affine

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Grand.Variety (ev od commute_evenEmbedding_oddEmbedding)
open Gens (all)
open scoped ENNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ ι : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C ρ κ ε θ : ℝ} {N₀ : ℕ} {P : Gens S.R → Prop}

structure Square.Builds (S : Square L n) (P : Gens S.R → Prop) : Prop where
  one : P (.at 0 {1})
  even (U θ D) : P (.at D (ev '' S.eqns U θ D))
  odd (U θ D) : P (.at D ((od <| ev ·) '' S.eqns U θ D))
  mul {𝔞 𝔟 : Gens S.R} : P 𝔞 → P 𝔟 → P (𝔞.mul 𝔟)

variable (𝓒 S) in
def Cells.near' (U : Set (Label n)) (δ ε : ℝ) (E : ℝ × ℝ) (l : ℒ) : Gens S.R :=
  (fun p => (p.1, od (od (ev p.2)))) '' {p : (ℝ × ℝ) × S.R | p.1 ∈ Set.Icc 0 E ∧ p.2 ∈ S.sec p.1 ∧ S.Nearly (𝓒.box (𝓒.cell l) U) δ ε p.2}

namespace Cells.Action
variable (a : 𝓒.Action S 𝔾)
set_option maxHeartbeats 800000

theorem exists_chain' (built : S.Builds P) (small : 𝓒.IsSmall S C) (sharp : S.IsSharp K (𝓒.set ⊥) ρ κ) (thin : S.HasThinLayers K (𝓒.set ⊥)) (pos : 0 < ε) : ∃ D₀ ≥ 0, ∀ N₀ N, ∃ ε' > 0,
    ∀ {I} {V : Fin (I + 1) → _} {colour : _ → Fin N₀}, IsColouring 𝓒.E V colour → ∀ δ₀ > 0, ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (𝔪 : J → Gens S.R)
    (piece : J → Fin (I + 1)), (∀ j, P (𝔪 j)) ∧ a.levels.IsChain 𝔪 D₀ ∧ (∀ j, ∀ p ∈ 𝔪 j, ∀ s, Commute (od (od s)) p.2) ∧ ∀ {Ω : Type} [Fintype Ω] {X : Ω → Set 𝔎} {χ : Ω → S.R} {E E'}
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
  have made (i) : P (𝔞 i) := by cases i; exacts [built.one, built.odd ..]
  refine ⟨_, inferInstance, inferInstance, 𝔪, fun j => (ofLex j).2.unbotD 0, fun j => built.mul (built.even ..) (made _), ⟨fun j => ⟨fun l => Gens.mul_subset S.mul_mem ((loc _).subset l) ((loc' _).subset l),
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

variable (pure : S.IsPure) (small : 𝓒.IsSmall S C) (sharp : S.IsSharp K (𝓒.set ⊥) ρ κ) (pρ : 0 < ρ) (pθ : 0 < θ) (pκ : 0 < κ) (up : κ⁻¹ ≤ 1 + θ)
include a pure small sharp pρ pθ pκ up

theorem eventually_total : ∀ᶠ D : ℝ × ℝ in atTop, ∀ l, 𝓒.index l * S.colength (𝓒.set l) D ≤ .ofReal (ρ * (1 + θ) ^ (S.d + 1) * (D.1 + D.2) ^ S.d) := by
  have pC := small.nonneg
  rw [← prod_atTop_atTop_eq]
  filter_upwards [(eventually_ge_atTop C).prod_mk ((eventually_ge_atTop C).and (((tendsto_id.const_mul_atTop pθ).eventually_ge_atTop (C + C / κ)).and
    ((tendsto_atTop_add_const_left _ C tendsto_id).eventually (sharp.upper (ρ * (1 + θ)) (by nlinarith)))))] with D ⟨x, y, z, le⟩ l
  have px := pC.trans x; have py := pC.trans y
  refine (a.colength_le pure small l ⟨x, y⟩).trans ((le (C + D.1) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [pow_succ', ← mul_assoc, mul_assoc (ρ * _), ← mul_pow]; dsimp at z ⊢; gcongr
  rw [add_div, div_eq_mul_inv D.1]; nlinarith

theorem exists_layers' (built : S.Builds P) (thin : S.HasThinLayers K (𝓒.set ⊥)) (lθ : θ ≤ 1) (down : 1 - θ ≤ κ) : ∃ D₁ : ℝ × ℝ, ∀ N₀ N : ℕ, ∃ ε > 0,
    ∀ {I} {V : Fin (I + 1) → _} {colour : _ → Fin N₀}, IsColouring 𝓒.E V colour → ∀ δ > 0,
      ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (𝔪 : J → Gens S.R) (piece : J → Fin (I + 1)), (∀ j, P (𝔪 j)) ∧ a.levels.IsChain 𝔪 D₁ ∧
        ∀ D ≥ D₁, ∀ E ≥ 0, ∀ l (F : J → Gens S.R), (∀ j, F j ⊆ 𝓒.near' S (V (piece j)) δ ε E l ∧ (F j).encard ≤ N) →
          𝓒.index l * ∑ j, S.space₂.excess ((𝔪 j).mul (F j)) (.after 𝔪 j ∪ S.rels (𝓒.set l)) D ≤
            .ofReal (ρ * ((1 + θ) ^ (S.d + 1) - (1 - θ) ^ (S.d + 1)) * (D.1 + D.2) ^ S.d) := by
  obtain ⟨ε, pε, eε⟩ : ∃ ε > 0, ε = ρ * θ := ⟨_, mul_pos pρ pθ, rfl⟩
  obtain ⟨D₀, p₀, chain⟩ := a.exists_chain' built small sharp thin pε
  obtain ⟨t, lower⟩ := sharp.lower
  obtain ⟨D₁, large⟩ := eventually_atTop.1 <| (eventually_ge_atTop D₀).and <| (a.eventually_total pure small sharp pρ pθ pκ up).and <|
    (eventually_ge_atTop (|t| + D₀.1, |t| + D₀.2)).and (eventually_ge_atTop (0, (D₀.2 + κ * (t + D₀.1)) / θ))
  refine ⟨D₁, fun N₀ N => (chain N₀ N).imp fun ε' ⟨pε', chain⟩ => ⟨pε', fun {I V _} col δ pδ => ?_⟩⟩
  obtain ⟨J, _, _, 𝔪, piece, made, chain, comm, rank⟩ := chain col δ pδ
  refine ⟨J, ‹_›, ‹_›, 𝔪, piece, made, ⟨chain.1, chain.2, fun j p m => ⟨(chain.deg j p m).1, (chain.deg j p m).2.trans (large _ le_rfl).1⟩⟩, fun D big E' pE l F h => ?_⟩
  obtain ⟨-, total, ⟨lx, ly⟩, px, lz⟩ := large D big
  dsimp at lx ly px lz; rw [div_le_iff₀ pθ] at lz
  have py : 0 ≤ D.2 := by linarith [abs_nonneg t, show 0 ≤ D₀.2 from p₀.2]
  replace lower := lower (D.1 - (t + D₀.1)) (by linarith [le_abs_self t]) (D.2 - D₀.2) (by linarith [le_abs_self t])
  have pθ' := sub_nonneg.2 lθ
  have pow : ((1 - θ) * (D.1 + D.2)) ^ S.d ≤ (D.2 - D₀.2 + κ * (D.1 - (t + D₀.1))) ^ S.d := by gcongr; nlinarith
  have pc := le_trans (by positivity : (0 : ℝ) ≤ _) pow
  have deg : D₀ + (t + (D.1 - (t + D₀.1)), D.2 - D₀.2) = D := by ext <;> dsimp <;> ring
  generalize (D.2 - D₀.2 + κ * (D.1 - (t + D₀.1))) ^ S.d = c at lower pc pow
  have le : ρ * (1 + θ) ^ (S.d + 1) * (D.1 + D.2) ^ S.d ≤ ρ * ((1 + θ) ^ (S.d + 1) - (1 - θ) ^ (S.d + 1)) * (D.1 + D.2) ^ S.d + c * (ρ - ε) := by
    rw [mul_pow] at pow; rw [eε]; linear_combination mul_le_mul_of_nonneg_right pow (mul_nonneg pρ.le pθ')
  replace total := total l
  have secs (j) := (chain.isLocal j).subset ⊥
  have after (j) : .after 𝔪 j ⊆ all S.sec := Set.iUnion₂_subset fun i _ => secs i
  have mults (j) : F j ⊆ all S.sec := (h j).1.trans (Set.image_subset_iff.2 fun _ h => move_mem' _ (move_mem' _ (move_mem' _ h.2.1)))
  choose f near sub using fun j => exists_fin_range (by exact ⟨0, ⟨le_rfl, pE⟩, zero_mem _, nearly_zero.mono le_rfl pε'.le⟩) (h j).1 (h j).2
  obtain ⟨k, γ, index, cover, disj⟩ := a.exists_pieces (bot_le (a := l)) true
  obtain ⟨E, -, σ, χ, part⟩ := small.partition cover disj
  replace part : S.IsPartition _ _ E (od σ) fun i => od (χ i) := part.move _
  let f' (j i t) := ev (a.act (onSide true (γ i).1) (f j t).2)
  have mem (j i t) : f' j i t ∈ S.sec (f j t).1 := move_mem' _ (a.mem _ (near j t).2.1)
  have pad (j t) := (IsDenom.theta (S := S) (sub_nonneg.2 (near j t).1.2)).1
  replace rank := rank (f := fun j i t => f' j i t * S.theta (E' - (f j t).1)) (E' := E') (X := fun i => a.shift (onSide true (γ i).1) l) (fun i => ⟨fun _ m => cover.le (Set.mem_iUnion_of_mem i m), 𝓒.compact_shift ..,
    by simpa only [cover] using 𝓒.compact_compl (fun _ => 𝓒.compact_shift ..) disj i⟩) disj part.mem fun j i t => 
    ⟨by simpa using S.mul_mem (mem j i t) (pad j t), ((a.box _ (near j t).2.2 fun _ => id).move _).mul_right (S.poly_mem (pad j t))⟩
  replace part : S.IsPartition _ _ E (od (od (od σ))) fun i => od (od (od (χ i))) := (part.move _).move _
  generalize od (od (od σ)) = σ at part
  let X (j) : Gens S.R := .range fun x : _ × Fin N => ((f j x.2).1 + E, od (od (f' j x.1 x.2 * od (χ x.1))))
  have secs' (j) : X j ⊆ all S.sec := Set.range_subset_iff.2 fun _ => by
    simp only [map_mul]; exact S.mul_mem (move_mem' _ (move_mem' _ (mem ..))) (part.mem _).1
  let Rel (j l) := .after 𝔪 j ∪ S.rels (𝓒.set l)
  have rel (j l) {F} (h : F ⊆ all S.sec) : (𝔪 j).mul F ∪ Rel j l ⊆ all S.sec := Set.union_subset (Gens.mul_subset S.mul_mem (secs j) h) (Set.union_subset (after j) rels_subset)
  have long (j) : S.space₂.excess ((𝔪 j).mul {(E, σ)}) ((𝔪 j).mul (X j) ∪ Rel j ⊥) (E + D) ≤ 𝓒.index l * S.space₂.excess (𝔪 j) ((𝔪 j).mul (F j) ∪ Rel j l) D := by
    let 𝔠 (i) : Gens S.R := (𝔪 j).mul (.range fun t => ((f j t).1, od (od (f' j i t)))) ∪ .after 𝔪 j
    refine le_trans (S.G.anti_right ?_) ((part.excess_le (𝔞 := 𝔪 j) (𝔠 := 𝔠) (fun i => ?_) D).trans <| (Finset.sum_le_card_nsmul _ _
      (S.space₂.excess (𝔪 j) ((𝔪 j).mul (F j) ∪ Rel j l) D) fun i _ => ?_).trans (by simp [index, 𝓒.index_bot]))
    · refine (S.space₂.ideal_mono (𝔞' := (Gens.after 𝔪 j).mul (all S.sec) ∪ ((𝔪 j).mul (X j) ∪ Rel j ⊥)) ?_).trans <| S.space₂.ideal_union.trans_le <|
        sup_le ((S.space₂.isSub_Γ.ideal_mul_le subset_rfl).trans (S.space₂.ideal_mono fun _ m => .inr (.inl m))) le_rfl
      refine Set.union_subset (Set.iUnion_subset fun i => ?_) fun _ m => .inr (.inr (.inr m))
      rintro _ ⟨p, ⟨q, m, _, ⟨t, rfl⟩, rfl⟩ | m, _, rfl, rfl⟩
      exacts [.inr (.inl ⟨q, m, _, ⟨(i, t), rfl⟩, by simp only [map_mul, add_assoc, mul_assoc]⟩), .inl ⟨p, m, (E, _), (part.mem i).1, rfl⟩]
    · rintro p (m | ⟨q, m, _, ⟨t, rfl⟩, rfl⟩ | m)
      · exact comm j p m _
      · exact (comm j q m _).mul_right (((Grand.Variety.commute_evenEmbedding_oddEmbedding ..).symm.map od).map od)
      · obtain ⟨j, -, m⟩ := Set.mem_iUnion₂.1 m; exact comm j p m _
    rw [← (a.respects (onSide true (γ i).1)).excess (secs j) (rel j l (mults j))]
    have keep (j) : (𝔪 j).map (a.act (onSide true (γ i).1)) ⊆ 𝔪 j := (chain.isLocal j).stable true (γ i).2
    refine S.space₂.excess_mono (Gens.subset_map ((chain.isLocal j).back le_rfl true (γ i))) ?_
    rw [Gens.map_union, Gens.map_union, a.map_rels, Gens.map_mul, ← Set.union_assoc]
    refine Set.union_subset_union_left _ (Set.union_subset_union (Gens.mul_mono (keep j) ((Gens.map_mono (sub j)).trans ?_))
      ((Set.image_iUnion₂ ..).trans_subset (Set.iUnion₂_mono fun j _ => keep j)))
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, by simp [f', ev, od, a.move]⟩
  have each (j) : ∀ᶠ T in atTop, .ofReal c * K.excess (𝔪 j) ((𝔪 j).mul (X j) ∪ Rel j ⊥) T ≤ 𝓒.index l * S.space₂.excess (𝔪 j) ((𝔪 j).mul (F j) ∪ Rel j l) D := by
    filter_upwards [lower _ (Gens.mul_subset (𝔟 := {(E, σ)}) S.mul_mem (secs j) (Set.singleton_subset_iff.2 part.denom.1)) _ (rel j ⊥ (secs' j)) (fun _ m => .inr (.inr m))
      (E + D) (by rintro _ ⟨p, m, _, rfl, rfl⟩; dsimp only; grw [(chain.deg j p m).2, add_comm D₀, add_assoc, deg]),
      absorb (𝔟 := (𝔪 j).mul (X j) ∪ Rel j ⊥) (sharp.onto part.denom) (secs j) (fun p m => (chain.deg j p m).2) fun _ m => .inr (.inr m)] with T x y
    exact (mul_le_mul_right y _).trans (x.trans (long j))
  replace rank : ∀ᶠ T in atTop, ∑ j, K.excess ((𝔪 j).mul (X j)) (Rel j ⊥) T ≤ .ofReal ε := by
    filter_upwards [rank, eventually_all.2 fun j => absorb (𝔟 := Rel j ⊥) (D := D₀ + (E' + E)) (sharp.onto (.theta pE)) (Gens.mul_subset S.mul_mem (secs j) (secs' j))
      (Set.forall_mem_image2.2 fun p m => Set.forall_mem_range.2 fun x => add_le_add (chain.deg j p m).2 (add_le_add_left (near j x.2).1.2 _)) Set.subset_union_right] with T rank le
    refine (Finset.sum_le_sum fun j _ => (le j).trans (K.G.mono_left (K.ideal_le_iff.2 ?_))).trans rank
    rintro _ ⟨_, ⟨p, m, _, ⟨x, rfl⟩, rfl⟩, _, rfl, rfl⟩ ξ mξ
    have fix (D) : od (S.theta D) = S.theta D := let ⟨g, e⟩ := QuaternionForms.exists_move_eq TestsBoundedBy.odd (S.theta D); e.trans (by simp only [theta, smul_mul', ← map_smul, Square.Θ_scalar])
    refine Set.mem_of_eq_of_mem ?_ (K.smul_mem_ideal (Set.mem_image2_of_mem m ⟨x, rfl⟩) ((congrArg K.Γ (by dsimp only; abel)).le (K.smul_mem (IsDenom.theta (near j x.2).1.1).1 mξ)))
    simp only [← mul_smul, map_mul, fix, mul_assoc, (theta_comm (S := S) _ (od _)).left_comm, theta_mul, sub_add_cancel]
  obtain ⟨T, each, rank, eq⟩ := ((eventually_all.2 each).and (rank.and sharp.rank)).exists
  have sum (N : Space₂ S.sec) {F : J → Gens S.R} (h : ∀ j, F j ⊆ all S.sec) (l D) :
      ∑ j, N.excess ((𝔪 j).mul (F j)) (Rel j l) D + ∑ j, N.excess (𝔪 j) ((𝔪 j).mul (F j) ∪ Rel j l) D = N.excess {(0, 1)} (S.rels (𝓒.set l)) D := by
    rw [← Finset.sum_add_distrib, Space₂.excess.eq_1 _ {_}, N.ideal_unit, ← N.ideal_one (Set.iUnion_subset secs) chain.one, ← Space₂.excess, ← N.sum_excess]
    exact Finset.sum_congr rfl fun j _ => by rw [← N.excess_union, Space₂.excess, N.ideal_union, sup_eq_right.2 (N.isSub_Γ.ideal_mul_le (h j))]; rfl
  rw [colength, ← sum _ mults, mul_add] at total
  rw [← sum _ secs'] at eq
  refine ENNReal.le_of_add_le_add_right (a := .ofReal (c * (ρ - ε))) (by simp) <| (add_le_add le_rfl ?_).trans <|
    total.trans ((ENNReal.ofReal_le_ofReal le).trans ENNReal.ofReal_add_le)
  grw [ENNReal.ofReal_mul pc, ENNReal.ofReal_sub _ pε.le, tsub_le_iff_left.2 (eq.ge.trans (add_le_add_left rank _)), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => each j

end Cells.Action
end FormsAsCovers.Blur.Diagonal
