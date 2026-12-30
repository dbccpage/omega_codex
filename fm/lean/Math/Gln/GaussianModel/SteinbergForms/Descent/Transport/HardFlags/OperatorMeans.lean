import Gln.GaussianModel.SteinbergForms.Descent.Transport.HardFlags.SeparatingFlags
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Maass Finset RamanujanBound.Pigeon
open scoped BigOperators

variable {L : Lin} [Tensor L] [Complete L] [IsRich L] [Products L] {S A : Set Site}

omit [Tensor L] [Complete L] [IsRich L] [Products L] in
theorem mem_op_graph {x : Op L} {v} : v ∈ x.graph ↔ x (v (.inl ())) = v (.inr ()) := by
  conv_lhs => rw [← Sum.elim_comp_inl_inr v]
  exact Op.rel_graph

omit [IsRich L] in
theorem isUnit_of_ker {x : Op L} (h : x.ker = ⊥) : IsUnit x := Op.isUnit_iff_bijective.2 ⟨Op.ker_eq_bot.1 h, Op.range_eq_top.1 <|
  eq_of_le_of_rk_le le_top <| by have := congrArg rk h; simp only [Op.rk_ker, rk_bot] at this; simp; linarith⟩

theorem exists_units (x : Op L) : ∃ u v : (Op L)ˣ, (u - v : Op L) = x := by
  obtain ⟨C, -, c⟩ := rich_top.exists_common_compl (Y := ![x.graph, (0 : Op L).graph, .prod ⊥ ⊤]) (fun _ => auxiliaryOperator_top) (by simp [Fin.forall_fin_succ])
  have z (i) {v} (a : v ∈ ![x.graph, (0 : Op L).graph, .prod ⊥ ⊤] i) (b : v ∈ C) (t) : v t = 0 :=
    congrFun (Lin.Sub.mem_bot.1 ((c i).disjoint.le_bot ⟨a, b⟩)) t
  obtain ⟨u, rfl⟩ := (Op.exists_graph (Γ := C)).2 ⟨top_unique fun v _ => by
    obtain ⟨a, p, b, q, e⟩ := Lin.Sub.mem_sup.1 ((c 2).codisjoint.top_le (mem_top (x := Sum.elim v 0)))
    exact ⟨b, q, funext fun i => by simpa [show a (.inl i) = 0 from congrFun (Lin.Sub.mem_bot.1 (mem_prod.1 p).1) i] using congrFun e (.inl i)⟩,
    le_bot_iff.1 fun v h => funext fun i => by simpa using z 2 (by simp [← Pi.zero_def]) h (.inr i)⟩
  have h (i y) (e : ![x.graph, (0 : Op L).graph, .prod ⊥ ⊤] i = Op.graph y) : IsUnit (u - y) := isUnit_of_ker <| le_bot_iff.1 fun v h => funext fun t =>
    z i (v := Sum.elim v fun _ => u (v ())) (e ▸ mem_op_graph.2 (sub_eq_zero.1 (Op.mem_ker.1 h)).symm) (mem_op_graph.2 rfl) (.inl t)
  exact ⟨(h 1 0 rfl).unit, (h 0 x rfl).unit, by simp⟩

omit [Products L] in
theorem exists_unit_near (x : Op L) : ∃ u, IsUnit u ∧ ‖u - x‖ ≤ 1 - ‖x‖ := by
  obtain ⟨θ, -, b, d⟩ := rich_top.exists_bijective_near (R := x.graph) trivial
  obtain ⟨u, e⟩ := (Op.exists_graph (Γ := θ.graph)).2 ⟨top_unique fun v _ => mem_map_fst.2 ⟨θ v, by simp⟩, le_bot_iff.1 fun v h => by
    simpa [eq_comm] using mem_comap_inr.1 h⟩
  have k (a) : u a = θ (fun _ => a) () := (Op.rel_graph (v := fun _ => a)).1 (by simp [e])
  refine ⟨u, Op.isUnit_iff_bijective.2 (funext k ▸ ((Equiv.funUnique Unit L.M).bijective.comp b).comp (Equiv.funUnique Unit L.M).symm.bijective), ?_⟩
  rw [← e, Op.dist_graph, ← Op.ker] at d; simpa using d

theorem exists_rescale {e : Op L} (i : e * e = e) (pos : 0 < ‖e‖) (cS : S.Countable) (cA : A.Countable) (o : Lies Sᶜ e) :
    ∃ R : Subring (Op L × Op L), (e, 1) ∈ R ∧ (∀ p ∈ R, ‖p.2‖ = ‖p.1 * e‖ / ‖e‖) ∧ (∀ x, Lies S x → (x, x) ∈ R) ∧
      ∀ x, Lies A x → e * x = x → ∃ y, (x, y) ∈ R ∧ (Lies Sᶜ x → Lies Sᶜ y) := by
  obtain ⟨T, sub, cT, oT⟩ := o.exists_countable
  obtain ⟨c, d⟩ := exists_cancel (E' := ⊥) (E := e.range) (bot_lt_iff_ne_bot.2 fun h => pos.ne' (rk_eq_zero.2 h)) cT (On T).bot
    ((On T).map (Op.lies_iff.1 oT)) (cS.union cA)
  have b (ι) [Finite ι] : (⊥ : L.Sub Unit).pow ι = ⊥ := by ext; simp [funext_iff]
  have range := c.range
  simp only [b, sup_bot_eq, bot_sup_eq] at range
  have inj : Function.Injective c.ψ := (injective_iff_map_eq_zero _).2 fun v h => Lin.Sub.mem_bot.1 (c.injective.le (by simp [h]))
  have onto (w) : (∃ v, c.ψ v = w) ↔ ∀ a, e (w a) = w a ∧ (fun _ => w a) ∈ c.Q := by
    simpa [-Op.mem_range, Op.mem_range_idem i] using SetLike.ext_iff.1 range w
  let f (a) : L.M →+ L.M := .mk' (fun v => c.ψ (fun _ => v) a) fun _ _ => congrFun (map_add c.ψ _ _) a
  have graph (x : Op L) (v) : v ∈ c.down x.graph ↔ ∀ a, x (f a (v (.inl ()))) = f a (v (.inr ())) := by simp [c.mem_down, b, mem_op_graph, f]
  have same {v w} (h : ∀ a, f a v = f a w) : v = w := congrFun (inj (funext h)) ()
  have rep {x y : Op L} (h : y.graph = c.down x.graph) (a v) : x (f a v) = f a (y v) :=
    (graph x (Sum.elim (fun _ => v) fun _ => y v)).1 (h ▸ mem_op_graph.2 rfl) a
  let R : Subring (Op L × Op L) :=
    { carrier := {p | ∀ a v, p.1 (f a v) = f a (p.2 v)}, one_mem' := by simp, zero_mem' := by simp, mul_mem' := by simp +contextual
      add_mem' := by simp +contextual, neg_mem' := by simp }
  have := c.disjoint
  refine ⟨R ⊓ (lying (Op L) c.newᶜ).comap (.fst _ _), ⟨fun a _ => ((onto _).1 ⟨_, rfl⟩ a).1, oT.mono (by sites)⟩, fun p ⟨h, o⟩ => ?_,
    fun x o => ⟨rep (c.down_off (On.mono (Op.lies_iff.1 o) (by sites))).symm, o.mono (by sites)⟩, fun x o h => ?_⟩
  · have k : p.2.ker = c.down p.1.ker := by
      ext v; simp only [c.mem_down, b, sup_bot_eq, Op.mem_ker]
      exact ⟨fun z a => (h a _).trans (by simp [z]), fun z => same fun a => by rw [← h, map_zero]; exact z a⟩
    have := congrArg rk k
    rw [c.rk_down (X := p.1.ker) ((On _).comap (Op.lies_iff.1 o)), b, show e.range.pow Unit = e.range by ext; simp] at this
    simp only [Op.rk_ker, excess_bot₂, rk_bot, Op.rk_range, sub_zero] at this
    rw [norm_mul_eq, excess_eq_rank_sub_rank_inf₂, inf_comm, sub_div, ← this, Op.rk_range, div_self pos.ne']; ring
  replace o : Lies c.newᶜ x := o.mono (by sites)
  obtain ⟨y, k⟩ := (Op.exists_graph (Γ := c.down x.graph)).2 ⟨top_unique fun v _ => by
    obtain ⟨w, k⟩ := (onto fun a => x (c.ψ v a)).2 fun a => ⟨congr($h _), Op.apply_mem (On.indep_compl c.on_Q (Op.lies_iff.1 o)) ((onto _).1 ⟨v, rfl⟩ a).2⟩
    exact mem_map_fst.2 ⟨w, (graph ..).2 fun a => (congrFun k a).symm⟩,
    le_bot_iff.1 fun v m => funext fun _ => same fun a => by simpa using ((graph ..).1 m a).symm⟩
  exact ⟨y, ⟨rep k, o⟩, fun o => Op.lies_iff.2 (k ▸ c.on_down_of_subset (Op.lies_iff.1 o) sub (by sites))⟩

variable {α : Type} [Fintype α]

def defect (p : Bool → α → Op L) (φ : Op L) (u : α → Op L) : Op L := φ * ∑ a, u a * p true a - (∑ a, u a * p false a) * φ

theorem exists_whole {J : Type} {G : Letters (Op L) J α Bool} {δ} (h : OpRelation S G δ) (cS : S.Countable) (v) : ∃ (p : Bool → α → Op L) (φ : Op L),
    (∀ b, CompleteOrthogonalIdempotents (p b)) ∧ (∀ b a, Lies Sᶜ (p b a)) ∧ (∀ a, p true a = 0 ∨ p false a = 0) ∧ ‖φ‖ = ‖h.φ v‖ / h.σ ∧
      ∀ u : α → Op L, (∀ a, Lies S (u a)) → ‖defect p φ u‖ ≤ ‖defect h.q (h.φ v) u‖ / h.σ := by
  classical
  have o (b) : Lies Sᶜ (∑ a, h.q b a) := (lying _ _).sum_mem fun a _ => h.lies b a
  have n (b) : ‖∑ a, h.q b a‖ = h.σ := (norm_sum_orthogonal (h.idem b) _).trans (h.sum b)
  have i (b) := ((h.idem b).isIdempotentElem_sum (s := univ)).eq
  set e := ∑ a, h.q true a
  have conj (b) : ∃ τ : (Op L)ˣ, Lies Sᶜ τ.1 ∧ e * τ = τ * ∑ a, h.q b a := by
    obtain ⟨τ, u, k⟩ := exists_conjugate (i true) (i b) (by rw [n, n])
    obtain ⟨g, fix, off⟩ := exists_perm_off_family cS (fun b => Op.lies_iff.1 (o b)) fun _ : Unit => τ.graph
    simp only [← Op.graph_smul, Op.graph_inj] at fix off
    exact ⟨(u.map (MulSemiringAction.toRingHom Laurent.Sym _ g)).unit, Op.lies_iff.2 (off ()), by simpa only [smul_mul', fix] using! congr(g • $k)⟩
  choose τ oτ conj using conj
  have oτ' (b) : Lies Sᶜ (τ b)⁻¹.1 := by
    obtain ⟨T, s, c, l⟩ := (oτ b).exists_countable
    exact ((lies_iff c).2 fun g f => Units.eq_inv_of_mul_eq_one_left (by rw [← (lies_iff c).1 l g f, ← smul_mul']; simp)).mono s
  have norm (b c) (x : Op L) : ‖τ b * x * (τ c)⁻¹.1‖ = ‖x‖ := by
    have l (u x w : Op L) : ‖u * x * w‖ ≤ ‖x‖ := (OpField.rank_mul_le_left ..).trans (OpField.rank_mul_le_right ..)
    exact (l ..).antisymm (by simpa [mul_assoc] using l (τ b)⁻¹.1 (τ b * x * (τ c)⁻¹.1) (τ c))
  let x : Option (Bool × α) → Op L := Option.rec (τ false * h.φ v * (τ true)⁻¹.1) fun t => τ t.1 * h.q t.1 t.2 * (τ t.1)⁻¹.1
  choose A cA oA using fun t => exists_lies (x t)
  obtain ⟨R, one, rank, fix, rep⟩ := exists_rescale (e := e) (i true) (n true ▸ h.pos) cS (Set.countable_iUnion cA) (o true)
  rw [n] at rank
  choose y m off using fun t => rep (x t) ((oA t).mono (Set.subset_iUnion A t)) <| by
    obtain _ | ⟨b, a⟩ := t <;> simp only [x, ← mul_assoc, conj] <;> rw [mul_assoc (τ _).1]
    exacts [by rw [← h.corner v, ← mul_assoc (∑ a, _), ← mul_assoc (∑ a, _), i], by simp [sum_mul, (h.idem b).mul_eq]]
  have same {p q} (a : p ∈ R) (b : q ∈ R) (k : p.1 = q.1) : p.2 = q.2 := by simpa [k, sub_eq_zero] using rank _ (sub_mem a b)
  refine ⟨fun b a => y (b, a), y none, fun b => ⟨⟨fun a => same (mul_mem (m _) (m _)) (m _) ?_, fun a c d => same (mul_mem (m _) (m _)) (zero_mem _) ?_⟩, ?_⟩,
    fun b a => off _ ((lying _ _).mul_mem ((lying _ _).mul_mem (oτ b) (h.lies b a)) (oτ' b)), fun a => (h.disjoint a).imp ?_ ?_, ?_, fun u l => ?_⟩
  · simp [x, mul_assoc, ← mul_assoc (h.q b a) (h.q b a), ((h.idem b).idem a).eq]
  · simp [x, mul_assoc, ← mul_assoc (h.q b a) (h.q b c), (h.idem b).ortho d]
  · simpa [Prod.snd_sum] using same (sum_mem (t := univ) fun a _ => m (some (b, a))) one (by simp [Prod.fst_sum, x, ← sum_mul, ← mul_sum, ← conj])
  iterate 2 exact fun z => same (m _) (zero_mem _) (by simp [x, norm_eq_zero.1 z])
  · rw [rank _ (m none), ← norm false true (h.φ v), (Units.eq_mul_inv_iff_mul_eq _).2 (conj true)]; congr 2
    simp only [x, mul_assoc, Units.inv_mul_cancel_left]; rw [← mul_assoc (h.φ v), show h.φ v * e = h.φ v by rw [← h.corner v, mul_assoc _ e e, i]]
  have s (b) := sum_mem (t := univ) fun a _ => mul_mem (fix _ (l a)) (m (some (b, a)))
  have k (b) : ∑ a, u a * x (b, a) = τ b * (∑ a, u a * h.q b a) * (τ b)⁻¹.1 := by
    simp only [x, mul_sum, sum_mul, ← mul_assoc, ((l _).apart (oτ b) disjoint_compl_right).commute.eq]
  have := rank _ (sub_mem (mul_mem (m none) (s true)) (mul_mem (s false) (m none)))
  simp only [Prod.snd_sub, Prod.snd_mul, Prod.snd_sum, Prod.fst_sub, Prod.fst_mul, Prod.fst_sum, k] at this
  refine this.trans_le (div_le_div_of_nonneg_right ((OpField.rank_mul_le_left ..).trans_eq ?_) h.pos.le)
  rw [← norm false true (defect ..)]; simp [x, defect, mul_assoc, mul_sub, sub_mul]

omit [IsRich L] in
theorem defect_le {J : Type} {G : Letters (Op L) J α Bool} {δ} (h : OpRelation S G δ) (t : ∀ l, G.τ l true = false) {o} (one : ∀ a, G.u o a true = 1) :
    (1 - δ) * h.σ ≤ ‖h.φ true‖ ∧ ∀ l, ‖defect h.q (h.φ true) (G.u l · true)‖ ≤ 4 * δ * h.σ := by
  classical
  have mean (f : Bool → ℝ) : 𝔼 b, f b = (f true + f false) / 2 := by simp [expect_eq_sum_div_card]
  have comm (l) : ‖h.φ true * ∑ a, G.u l a true * h.q true a - (∑ a, G.u l a true * h.q false a) * h.φ false‖ ≤ 2 * (δ * h.σ) := by
    have := h.comm l
    rw [mean, div_le_iff₀' two_pos, t] at this; exact (le_add_of_nonneg_right (norm_nonneg _)).trans this
  have j (b) := ((h.idem b).isIdempotentElem_sum (s := univ)).eq
  have same := comm o
  simp only [one, one_mul] at same
  rw [← h.corner true, ← h.corner false, mul_assoc _ (∑ a, _), j, ← mul_assoc, ← mul_assoc, j, h.corner, h.corner] at same
  refine ⟨?_, fun l => ?_⟩
  · have a := (OpField.rank_mul_le_right ((∑ a, h.q false a) * h.φ false) _).trans ((norm_sum_le _ _).trans (h.sum true).le)
    have b := h.large
    rw [h.corner] at a; rw [mean] at b; linarith only [a, b]
  · have := norm_sub_le_of_le (comm l) ((OpField.rank_mul_le_right (∑ a, G.u l a true * h.q false a) _).trans same)
    rw [mul_sub, sub_sub_sub_cancel_right] at this; exact this.trans_eq (by ring)

omit [IsRich L] in
theorem norm_defect_le (p : Bool → α → Op L) (θ φ : Op L) (u v : α → Op L) :
    ‖defect p θ fun a => u a - v a‖ ≤ ‖θ - φ‖ + ‖θ - φ‖ + (‖defect p φ u‖ + ‖defect p φ v‖) := by
  have k : defect p θ (fun a => u a - v a) = defect p (θ - φ) (fun a => u a - v a) + (defect p φ u - defect p φ v) := by
    simp only [defect, sub_mul, sum_sub_distrib, mul_sub]; abel
  rw [k]; exact norm_add_le_of_le (norm_sub_le_of_le (OpField.rank_mul_le_left ..) (OpField.rank_mul_le_right ..)) (norm_sub_le ..)

theorem exists_conjugating (sep : HardSubspace₂.Separating (⊤ : Class L)) (J : Type) [Finite J] {η : ℝ} (pos : 0 < η) :
    ∃ R, ∀ {S : Set Site} (x : J → Fin R → Op L), S.Countable → ∃ (p : Bool → Fin R → Op L) (φ : Op L), (∀ b, CompleteOrthogonalIdempotents (p b)) ∧
      (∀ b a, Lies Sᶜ (p b a)) ∧ (∀ a, p true a = 0 ∨ p false a = 0) ∧ IsUnit φ ∧ ∀ l, ‖defect p φ (x l)‖ ≤ η := by
  have := Fintype.ofFinite J
  obtain ⟨R, H⟩ := exists_opRelation sep (Option (J ⊕ J)) (η := η / 10) (by positivity)
  refine ⟨R, fun {S} x cS => ?_⟩
  obtain ⟨G, t, one, e⟩ : ∃ G : Letters (Op L) (Option (J ⊕ J)) (Fin R) Bool, (∀ l, G.τ l true = false) ∧ (∀ a, G.u none a true = 1) ∧
      ∀ l a, G.u (some (.inl l)) a true - G.u (some (.inr l)) a true = x l a := by
    choose u v e using fun l a => exists_units (x l a)
    exact ⟨⟨fun _ => not, by simp, fun l a b => (cond b (l.elim 1 (Sum.elim u v) a) (l.elim 1 (Sum.elim u v) a)⁻¹ : (Op L)ˣ),
      fun _ _ => Bool.rec (Units.inv_mul _) (Units.mul_inv _)⟩, fun _ => rfl, fun _ => rfl, e⟩
  choose A cA oA using fun t : _ × _ × _ => exists_lies (G.u t.1 t.2.1 t.2.2)
  have c := cS.union (Set.countable_iUnion cA)
  have o (l a b) : Lies (S ∪ ⋃ t, A t) (G.u l a b) := (oA (l, a, b)).mono ((Set.subset_iUnion A _).trans Set.subset_union_right)
  obtain ⟨δ, le, ⟨h⟩⟩ := H G c o
  obtain ⟨p, φ, i, off, d, n, small⟩ := exists_whole h c true
  obtain ⟨θ, unit, near⟩ := exists_unit_near φ
  obtain ⟨large, comm⟩ := defect_le h t one
  refine ⟨p, θ, i, fun b a => (off b a).mono (by simp), d, unit, fun l => ?_⟩
  have each (l) := (small _ fun a => o l a true).trans ((div_le_iff₀ h.pos).2 (comm l))
  rw [← le_div_iff₀ h.pos, ← n] at large
  rw [← funext (e l)]
  exact (norm_defect_le p θ φ ..).trans (by linarith only [each (some (.inl l)), each (some (.inr l)), large, near, le])

end SteinbergForms.Descent.Transport
