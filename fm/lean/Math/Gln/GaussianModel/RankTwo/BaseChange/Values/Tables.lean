import Gln.GaussianModel.RankTwo.BaseChange.Values.FlatAtIndependentPointsSample
import Gln.GaussianModel.RankTwo.BaseChange.Values.Shrink
import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section
namespace RankTwoForms.Values
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Lin.Sub Finset Function
open scoped BigOperators

variable {k K : Lin} [Tensor k] [Tensor K] {ι α β : Type} [Finite ι] [Fintype α] [DecidableEq α] {R U : Set Site} {ε δ ρ : ℝ} {m : ℕ}

def only (Q : Partition k α) (j : α) (X : k.Sub ι) : k.Sub ι := Q.mix fun i => if i = j then X else ⊤

theorem inf_only (Q : Partition k α) (X : α → k.Sub ι) : (univ.inf fun j => only Q j (X j)) = Q.mix X := by
  refine (Q.mix_finsetInf univ fun i j => if i = j then X j else ⊤).symm.trans (congrArg _ (funext fun i => ?_))
  exact le_antisymm (Finset.inf_le_of_le (mem_univ i) (by simp)) (Finset.le_inf fun j _ => by split <;> simp_all)

theorem map_only (σ : SitedFieldEmbedding k K) (Q : Partition k α) (j) (X : k.Sub ι) : σ (only Q j X) = only (Q.image σ.toEmb) j (σ X) := by
  rw [only, Q.map_mix σ.toEmb, only]; congr! 2; split <;> simp

theorem only_sup {Q : Partition k α} (j) {A : k.Sub Unit} {Y : k.Sub ι} (a : Q.Off A) (y : Q.Off Y) : (only Q j A).pow ι ⊔ Y = only Q j (A.pow ι ⊔ Y) := by
  conv_lhs => rw [only, ← Q.mix_pow, ← Q.mix_const y]
  rw [← Q.mix_sup (fun _ => Class.pow _ (by split; exacts [a, Class.top _])) fun _ => y, only]
  congr! 2; split <;> simp

theorem rankModulo_only_eq_rk_mul {Q : Partition k α} (j) {C Y : k.Sub ι} (c : Q.Off C) (y : Q.Off Y) : exc C (only Q j Y) = rk (Q j) * exc C Y := by
  rw [only, Q.excess_mix_right c fun _ => by split; exacts [y, Class.top _], Fintype.sum_eq_single j] <;> simp +contextual

theorem on_only {Q : Partition k α} (q : Q.In (On U)) (j) {X : k.Sub ι} (x : On U X) : On U (only Q j X) :=
  q.mix' fun _ _ => by split; exacts [x, Class.top _]

omit [Tensor k] in
theorem of_pi {P : Class k} {X : α → k.Sub ι} (h : P (.pi X)) (j) : P (X j) := by
  convert P.map (f := .pull (j, ·)) h
  refine le_antisymm (fun x m => ?_) ?_
  · exact ⟨fun p => if p.1 = j then x p.2 else 0, Lin.Sub.mem_pi.2 fun i => by by_cases e : i = j <;> simp [e, m, ← Pi.zero_def], by simp⟩
  · rintro _ ⟨x, m, rfl⟩; simpa using Lin.Sub.mem_pi.1 m j

theorem excess_univ_inf_le_sum (C : k.Sub ι) (X : α → k.Sub ι) : exc C (univ.inf X) ≤ ∑ j, exc C (X j) :=
  (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans (exc_finsetInf_le_sum₂ univ (fun _ => C) X)

theorem exists_quotient {Θ Θ' : k.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (p' : IsPacking Θ') (c : R.Countable) (o : On Rᶜ Θ) (o' : On Rᶜ Θ') :
    ∃ Φ, IsPacking Φ ∧ On Rᶜ Φ ∧ Lin.Sub.relComp Φ Θ = Θ' := by
  obtain ⟨_, ⟨θ, rfl⟩, e⟩ := Op.exists_unit p
  obtain ⟨_, ⟨θ', rfl⟩, e'⟩ := Op.exists_unit p'
  obtain ⟨g, f, o⟩ := Maass.exists_perm_off c (Class.prod _ o o') (θ' * θ⁻¹).1.graph
  have : (θ' * θ⁻¹).1.graph.relComp Θ = Θ' := by rw [← e, ← Op.graph_mul, ← e', ← Units.val_mul, inv_mul_cancel_right]
  have f₁ := congr(Lin.Sub.map .fst $f)
  have f₂ := congr(Lin.Sub.map .snd $f)
  simp at f₁ f₂
  refine ⟨_, (Op.isPacking_graph.2 (θ' * θ⁻¹).isUnit).hom (perm g).toHom, o, ?_⟩
  generalize (θ' * θ⁻¹).1.graph = Φ at this
  simpa [f₁, f₂] using congr(perm g $this)

omit [Tensor k] in
theorem turn_relComp (Θ Φ : k.Sub (Unit ⊕ Unit)) (X : k.Sub ι) : turn (Θ.relComp Φ) X = turn Θ (turn Φ X) := by
  ext y
  simp only [mem_turn]
  have (x z : Unit → k.M) : Sum.elim x z ∈ Θ.relComp Φ ↔ ∃ y, Sum.elim x y ∈ Φ ∧ Sum.elim y z ∈ Θ := rel_relComp
  simp only [this, Classical.skolem]
  exact ⟨fun ⟨x, m, w, h⟩ => ⟨(w · ()), ⟨x, m, fun i => (h i).1⟩, fun i => (h i).2⟩, fun ⟨w, ⟨x, m, h⟩, h'⟩ => ⟨x, m, fun i _ => w i, fun i => ⟨h i, h' i⟩⟩⟩

theorem isPacking_of_injective {θ : k.Map Unit Unit} (i : Injective θ) : IsPacking θ.graph := by
  have s := (θ.injective_iff_surjective rfl).1 i
  refine ⟨⟨⊤, ?_⟩, top_unique fun y _ => ?_, bot_unique fun v ⟨g, z⟩ => ?_, bot_unique fun v ⟨g, z⟩ => ?_⟩
  · rw [pow_top]; exact top_unique fun x _ => ⟨Sum.elim x (θ x), Lin.Map.mem_graph.2 rfl, by simp⟩
  · obtain ⟨x, rfl⟩ := s y; exact ⟨Sum.elim x (θ x), Lin.Map.mem_graph.2 rfl, by simp⟩
  all_goals
    obtain ⟨x, y, rfl⟩ : ∃ x y, v = Sum.elim x y := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
    obtain rfl : θ x = y := Lin.Map.mem_graph.1 g
    obtain rfl : x = 0 := by simpa [map_eq_zero_iff θ i] using z
    simp

variable [Complete k] [Complete K] [IsRich k]

theorem FlatAt.exists_conditions [Nonempty α] {a : α → k.Sub Unit} (h : FlatAt ρ ε a) (one : ρ ≤ 1) (d : 0 < δ) (u : U.Countable) (l : R ⊆ U)
    (oU : ∀ j, On U (a j)) (oR : ∀ j, On Rᶜ (a j)) :
    ∃ B : α → k.Sub Unit, (∀ j, On Rᶜ (B j)) ∧ rk (univ.inf B) ≤ ε + δ ∧ ∀ {K : Lin} [Tensor K] [Complete K] (σ : SitedFieldEmbedding k K) {ι : Type} [Finite ι] {C Y : K.Sub ι} (j), On U C → On R Y →
      exc C ((σ (B j)).pow ι ⊔ Y) ≤ (Fintype.card α : ℝ)⁻¹ * (exc C ((σ (a j)).pow ι ⊔ Y) / ρ) := by
  have p := h.1
  obtain ⟨Q, q, -, oQ⟩ := (rich_top (Ω := k)).1.exists_uniform α u
  obtain ⟨S, s, dS, oS⟩ : ∃ S : Set Site, S.Countable ∧ S ⊆ Uᶜ ∧ Q.In (On S) :=
    let ⟨S, s, o⟩ := Q.exists_on; ⟨S ∩ Uᶜ, s.mono Set.inter_subset_left, Set.inter_subset_right, fun j => On.inter (o j) (oQ j)⟩
  obtain ⟨T, G, P, -, r, dT, H, j⟩ := exists_isHall (α := Unit) (J := fun _ => Q.mix a) (N := ⊤) (ε := ρ * δ / 2) rich_top s u trivial (by simp) p.le (by simpa)
    (by positivity) fun _ => auxiliaryOperator_top
  obtain ⟨-, J, j, near⟩ := j ()
  have oG := H.on_sites
  have hall := H.near (X := ⊤) (by simp) j (Q.mix a)
  have x := hallSub_off (S := S) (N := ⊤) (r := rk G) (X := ⊤) (J := Q.mix a) (by simp)
  rw [hallRank] at hall
  generalize hallSub S ⊤ (rk G) ⊤ (Q.mix a) = X at hall x
  have flat := h.le_pow X
  simp only [pow_unit, inf_top_eq, top_inf_eq, rk_top, Nat.card_unique, Nat.cast_one, r, Fintype.expect_eq_sum_div_card, div_eq_inv_mul _ (Nat.cast _ : ℝ),
    Q.excess_mix_right (oS.off x) fun j => oQ.off_compl (oU j), q, ← mul_sum] at hall flat
  obtain ⟨c, new⟩ := exists_cancel (E' := ⊥) (E := G) (bot_lt_iff_ne_bot.2 fun e => by simp [← r, e] at p) (s.union H.countable) (by simp) oG u
  have o (j) {V} (v : On V (a j)) : On (S ∪ V) (only Q j (a j)) := on_only (oS.subset Set.subset_union_left) j (On.inr v)
  have dis := c.disjoint
  refine ⟨fun j => c.down (only Q j (a j)), fun j => On.mono (c.on_down (o j (oR j))) (by sites), ?_, fun {K} _ _ σ ι _ C Y j oC oY => ?_⟩
  · have : On (S ∪ U) (Q.mix a) := (oS.subset Set.subset_union_left).mix' fun j _ => On.inr (oU j)
    rw [← comp_def c.down, ← apply_inf_eq_inf_comp c.down (fun _ _ => c.down_inf (by simp) _) c.down_top, inf_only, c.rk_down (by sites)]
    simp only [pow_unit, excess_bot₂, rk_bot, sub_zero, r, div_le_iff₀ p, inf_comm _ G]
    linarith [excess_eq_rank_sub_rank_inf₂ G (Q.mix a)]
  have oa := σ.on (oU j)
  have oM := σ.on (o j (On.inter (oU j) (oR j)))
  have e := exc_down_le (Z := C) (A := σ (only Q j (a j))) (Y := Y) (c.map σ) (by rw [c.map_new]; sites) (by rw [c.map_new]; sites) (by rw [c.map_new]; sites) (by sites)
  have oQ := oQ.emb σ
  rw [Cancel.down_off _ (Y := C) (by rw [c.map_new]; sites), ← c.map_down] at e
  rw [map_only, only_sup j (oQ.off_compl oa) (oQ.off_compl (by sites)), rankModulo_only_eq_rk_mul j (oQ.off_compl oC) (oQ.off_compl (by sites))] at e
  exact e.trans (by simp [q, r, mul_div_assoc])

theorem exists_turn (Q : Partition k α) {B : α → k.Sub Unit} (h : ∀ j, 1 - rk (B j) ≤ rk (Q j)) :
    ∃ Θ D, IsPacking Θ ∧ rk D + rk (univ.inf B) = 1 ∧ ∀ j, turn Θ (B j ⊓ D) ≤ only Q j ⊥ := by
  choose F _ _ l r using fun j => rich_top.exists_between (N' := ⊥) (N := Q j) trivial trivial bot_le (by simp [rk_le_one]) (h j)
  choose f _ ker range using fun j => rich_top.exists_map (E := B j) (F := F j) trivial trivial (by simp [r])
  have mem_ker {f : k.Map Unit Unit} {x} : x ∈ f.ker ↔ f x = 0 := by simp
  have mem (x j) : f j x ∈ (Q j).pow Unit := by rw [pow_unit]; exact l j (by simp [← range])
  have K : (∑ j, f j).ker = univ.inf B := by
    ext x; simp [← inter_eq_inf, ← ker]; exact ⟨Q.eq_zero_of_sum (mem x), fun h => by simp [h]⟩
  obtain ⟨D, -, d⟩ := rich_top.exists_isCompl (X := (∑ j, f j).ker) auxiliaryOperator_top
  obtain ⟨D', -, d'⟩ := rich_top.exists_isCompl (X := (∑ j, f j).range) auxiliaryOperator_top
  have add {X Y : k.Sub Unit} (h : IsCompl X Y) : rk Y + rk X = 1 := by simp [← rk_sup_add_inf, h.symm.sup_eq_top, h.symm.inf_eq_bot]
  obtain ⟨g, -, gk, gr⟩ := rich_top.exists_map (E := D) (F := D') trivial trivial (by
    have := (∑ j, f j).rk_ker_add_range; simp only [Nat.card_unique, Nat.cast_one] at *; linarith [add d, add d'])
  have i (x) (e : ((∑ j, f j) + g) x = 0) : x = 0 := by
    have e : (∑ j, f j) x = g (-x) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left e
    have z : (∑ j, f j) x = 0 := mem_bot.1 (d'.1.le_bot ⟨Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩, gr ▸ Lin.Map.mem_image.2 ⟨_, trivial, e.symm⟩⟩)
    exact mem_bot.1 (d.1.le_bot ⟨mem_ker.2 z, gk ▸ mem_ker.2 (by rwa [e, map_neg, neg_eq_zero] at z)⟩)
  replace i := (injective_iff_map_eq_zero _).2 i
  refine ⟨((∑ j, f j) + g).graph, D, isPacking_of_injective i, K ▸ add d, fun j y m => ?_⟩
  obtain ⟨x, ⟨b, d⟩, e⟩ := mem_turn.1 m
  replace e : (∑ j, f j) x + g x = y := Lin.Map.mem_graph.1 (e ())
  rw [← e, mem_ker.1 (show x ∈ g.ker from gk ▸ d), add_zero, Lin.Map.sum_apply, only, Q.sum_mem_mix (mem x)]
  intro i; split
  · subst j; exact mem_bot.2 (mem_ker.1 (ker i ▸ b))
  · trivial

theorem FlatAt.exists_table [Nonempty α] {a : α → k.Sub Unit} (h : FlatAt ρ ε a) (one : ρ ≤ 1) (e : 0 < ε) (u : U.Countable) (l : R ⊆ U)
    (oU : ∀ j, On U (a j)) (oR : ∀ j, On Rᶜ (a j)) {Q : Partition k α} (q : ∀ j, rk (Q j) = (Fintype.card α : ℝ)⁻¹) (oQ : Q.In (On Rᶜ)) (σ : SitedFieldEmbedding k K) :
    ∃ Θ, IsPacking Θ ∧ On Rᶜ Θ ∧ ∀ {C : K.Sub ι} {v : α → _}, On U C → (∀ j, On R (v j)) → (∀ j, PresentsAt ρ ε (σ (a j)) C (v j)) →
      dist (turn (σ Θ) C) ((Q.image σ.toEmb).mix v) ≤ (4 * Nat.card ι + 3) * ε := by
  obtain ⟨B, oB, r, b⟩ := h.exists_conditions one e u l oU oR
  obtain ⟨Θ, D, p, rD, t, oΘ, oD⟩ : ∃ Θ D, IsPacking Θ ∧ rk D + rk (univ.inf B) = 1 ∧ (∀ j, turn Θ (B j ⊓ D) ≤ only Q j ⊥) ∧ On Rᶜ Θ ∧ On Rᶜ D := by
    obtain ⟨Θ, D, p, r, t⟩ := exists_turn Q (B := B) fun j => by
      have := b (.id k) (ι := Unit) (C := ⊤) (Y := ⊥) j (by simp) (by simp)
      simp [excess_of_ge₂ le_top, -tsub_le_iff_right] at this
      exact q j ▸ this.trans (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (h.2 j) h.1.le))
    obtain ⟨S, s, o⟩ := Site.exists_large (Filter.eventually_all.2 fun j => (eventually_on (B j)).and (eventually_on (Q j)))
    obtain ⟨g, T, f, -, -, d, o'⟩ := exists_perm_fresh (S := S ∩ Rᶜ) (s.mono Set.inter_subset_left) (u.mono l) (Θ.prod D)
    replace o' : On Rᶜ (perm g (Θ.prod D)) := On.mono o' (by sites)
    refine ⟨perm g Θ, perm g D, p.hom (perm g).toHom, by simpa, fun j => ?_, by simpa using Class.map _ (f := .fst) o', by simpa using Class.map _ (f := .snd) o'⟩
    have := (perm g).mono (t j)
    rwa [map_turn, Hom.map_inf, On.fixed (On.inter (o j).1 (oB j)) f, On.fixed (on_only (fun j => On.inter (o j).2 (oQ j)) j (Class.bot _)) f] at this
  refine ⟨Θ, p, oΘ, fun {C v} oC ov pr => ?_⟩
  replace p := p.hom σ.toHom
  replace oQ := oQ.emb σ
  replace oΘ := σ.on oΘ
  replace oD := σ.on oD
  have le : turnEmb p ((univ.inf fun j => (σ (B j)).pow ι ⊔ v j) ⊓ (σ D).pow ι) ≤ (Q.image σ.toEmb).mix v := by
    rw [← inf_only]
    refine Finset.le_inf fun j _ => ((turnEmb p).mono (inf_le_inf (Finset.inf_le (mem_univ j)) (le_sup_left (b := v j)))).trans ?_
    have oB := σ.on (oB j); have ov := ov j
    have t := σ.mono (t j)
    rw [map_turn, Hom.map_inf, map_only, Lax.map_bot] at t
    rw [pow_inf_sup (by sites) (by sites), Hom.map_sup, turnEmb_of_indep (X := v j) p (by sites), Lax.map_pow, turnEmb_apply]
    refine (sup_le_sup_right (pow_mono t) _).trans ?_
    simp [only_sup j (Class.bot _) (oQ.off_compl ov)]
  have x := (excess_mono₃ (le_refl (turnEmb p C)) le).trans_eq (Emb.excess_hom_eq ..)
  have s := (excess_univ_inf_le_sum C _).trans (sum_le_sum fun j _ => (b σ j oC (ov j)).trans (mul_le_mul_of_nonneg_left ((div_le_iff₀' h.1).2 (pr j).1) (by positivity)))
  have d := excess_mono₃ (le_top (a := C)) (le_refl ((σ D).pow ι))
  have m := (Partition.rk_mix _ fun j => oQ.off_compl (ov j)).trans_le (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pr j).2 (rk_nonneg _))
  simp [excess_of_ge₂ le_top, q] at s d m
  rw [← turnEmb_apply p, dist_eq_two_mul_excess, Emb.rk_eq]
  have := mul_le_mul_of_nonneg_left (show 1 - rk D ≤ 2 * ε by linarith) (Nat.card ι).cast_nonneg
  linarith [x.trans (GaussianFoundations.excess_inf_le₂ ..)]

theorem closeTables [NeZero m] [Finite β] {a a' : Fin m → k.Sub Unit} {v v' : β → Fin m → K.Sub ι} {C : β → K.Sub ι} {σ : SitedFieldEmbedding k K} (h : FlatAt ρ ε a) (h' : FlatAt ρ ε a')
    (one : ρ ≤ 1) (e : 0 < ε) (c : R.Countable) (oa : ∀ j, On Rᶜ (a j) ∧ On Rᶜ (a' j)) (ov : ∀ b j, On R (v b j) ∧ On R (v' b j))
    (p : ∀ b j, PresentsAt ρ ε (σ (a j)) (C b) (v b j)) (p' : ∀ b j, PresentsAt ρ ε (σ (a' j)) (C b) (v' b j)) :
    CloseTables σ (2 * (4 * Nat.card ι + 3) * ε) v v' := fun V cV => by
  obtain ⟨U, u, oU, oC⟩ := Site.exists_large ((Filter.eventually_all.2 fun j => (eventually_on (a j)).and (eventually_on (a' j))).and
    (Filter.eventually_all.2 fun b => eventually_on (C b)))
  obtain ⟨Q, q, -, oQ⟩ := (rich_top (Ω := k)).1.exists_uniform (Fin m) c
  obtain ⟨Θ, θ, o, t⟩ := h.exists_table (ι := ι) one e (c.union u) Set.subset_union_left (fun j => On.inr (oU j).1) (fun j => (oa j).1) q oQ σ
  obtain ⟨Θ', θ', o', t'⟩ := h'.exists_table (ι := ι) one e (c.union u) Set.subset_union_left (fun j => On.inr (oU j).2) (fun j => (oa j).2) q oQ σ
  obtain ⟨Φ, φ, oΦ, rfl⟩ := exists_quotient θ θ' c o o'
  have near (b) : dist (turn (σ Φ) ((Q.image σ.toEmb).mix (v b))) ((Q.image σ.toEmb).mix (v' b)) ≤ 2 * (4 * Nat.card ι + 3) * ε := by
    have t := t (On.inr (oC b)) (fun j => (ov b j).1) (p b)
    have t' := t' (On.inr (oC b)) (fun j => (ov b j).2) (p' b)
    rw [Hom.map_relComp, turn_relComp] at t'
    rw [← (turnEmb (φ.hom σ.toHom)).dist_eq, turnEmb_apply, turnEmb_apply] at t
    linarith [dist_triangle_left (turn (σ Φ) ((Q.image σ.toEmb).mix (v b))) ((Q.image σ.toEmb).mix (v' b)) (turn (σ Φ) (turn (σ Θ) (C b)))]
  obtain ⟨g, T, f, -, -, d, o⟩ := exists_perm_fresh c cV (Φ.prod (.pi Q))
  have off {κ : Type} [Finite κ] {X : k.Sub κ} (x : On Rᶜ X) (o : On (R ∪ T) (perm g X)) : On Vᶜ (perm g X) := On.mono (On.inter o (off_perm x f)) (by sites)
  refine ⟨Q.image (perm g), perm g Φ, by simp [q], fun j => off (oQ j) ?_, φ.hom (perm g).toHom, off oΦ (by simpa using Class.map _ (f := .fst) o), fun b => ?_⟩
  · exact of_pi (X := fun j => perm g (Q j)) (by simpa using Class.map _ (f := .snd) o) j
  have := near b
  rw [← (perm g).dist_eq, map_turn, Partition.map_mix, Partition.map_mix] at this
  simp only [On.fixed (ov b _).1 f, On.fixed (ov b _).2 f] at this
  rwa [σ.map_perm, show (Q.image (perm g)).image σ.toEmb = (Q.image σ.toEmb).image (perm g) from Maass.Partition.ext fun j => σ.map_perm g (Q j)]

end RankTwoForms.Values
