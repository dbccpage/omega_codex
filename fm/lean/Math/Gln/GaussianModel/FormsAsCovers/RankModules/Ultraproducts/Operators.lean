import Gln.GaussianModel.FormsAsCovers.RankModules.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Main
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open Maass (FieldUltraproduct ulim tendsto_rk_ultralimit tendsto_exc_ultralimit tendsto_dist_ultralimit)

local notation "𝒰" => hyperfilter ℕ

variable {K K' : ℕ → Lin} [∀ n, Tensor (K n)] [∀ n, Tensor (K' n)] {S T : Set Site} {ι : Type}

theorem tendsto_one_div_add_one_ultrafilter : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) 𝒰 (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

open Galois (turn) in
instance instProductsUProdNatHyperfilter [∀ n, Products (K n)] : Products (FieldUltraproduct 𝒰 K) := by
  refine ⟨fun ι _ _ => ?_, fun g R ι _ Y c f _ => ?_⟩
  · choose Φ p _ using fun n => (Products.out (L := K n)).packings ι
    exact ⟨_, Maass.isPacking_ultralimit p, trivial⟩
  choose X _ e using fun m => Maass.exists_ultralimit_eq (Y m)
  choose Θ _ o p h using fun n => (Products.out (L := K n)).swaps g R (X · n) c f fun _ => trivial
  refine ⟨ulim 𝒰 Θ, trivial, Maass.on_ultralimit (.of_forall o), Maass.isPacking_ultralimit p, fun m => ?_⟩
  rw [← e, ← Maass.ultralimit_turn, ← Maass.ultralimit_perm]; simp only [h]

theorem closed_uprod [∀ n, Complete (K n)] [∀ n, Products (K n)] (h : ∀ n, SeparablyClosed (K n)) : SeparablyClosed (FieldUltraproduct 𝒰 K) :=
  Nullstellensatz.theorem89Closed 𝒰 K (fun _ => Products.out.rich) _ (FieldUltraproduct.ultra 𝒰 K) h

def embLim {L : Lin} [Ranked L] (e : ∀ n, Emb L (K n)) : Emb L (FieldUltraproduct 𝒰 K) :=
  ⟨.mk' (fun X => ulim 𝒰 fun n => e n X) (by simp) (by simp) (by simp), fun X => Maass.rk_ultralimit_eq (X := fun n => e n X) (by simp)⟩

variable (K) in
theorem exists_ultralimitOperator : ∃ φ : (∀ n, Op (K n)) →+* Op (FieldUltraproduct 𝒰 K), ∀ a, (φ a).graph = ulim 𝒰 fun n => (a n).graph := by
  have (a : ∀ n, Op (K n)) : ∃ b : Op _, b.graph = ulim 𝒰 fun n => (a n).graph :=
    Op.exists_graph.2 (by rw [← Maass.ultralimit_map₂, ← Maass.ultralimit_comap]; simp)
  choose φ e using this
  refine ⟨.mk' ⟨⟨φ, Op.graph_inj.1 ?_⟩, fun a b => Op.graph_inj.1 ?_⟩ fun a b => Op.graph_inj.1 ?_, e⟩
  · simpa [e, Op.graph_one] using (Maass.ultralimit_natural₂ 𝒰 (K := K) (ι := Unit) (κ := Unit) (fun _ => ⊤) (fun _ => ⊤)
      (fun _ _ => relOfMat (1 : Mat Unit Unit)) (by simp)).2
  · simp only [e, Op.graph_mul, Pi.mul_apply]
    exact (Maass.ultralimit_natural₂ 𝒰 _ _ relComp (by simp)).2
  · change (φ _).graph = (φ a + φ b).graph
    simp only [e, Op.graph_add, Pi.add_apply]
    have := (Maass.ultralimit_natural₂ 𝒰 (fun n => (a n).graph) (fun n => (b n).graph)
      (fun X Y => (relOfMat (.fst + .snd : Mat (Unit ⊕ Unit) Unit)).relComp ((X.relProd Y).relComp (relOfMat (.pair 1 1 : Mat Unit _)))) (by simp)).2
    exact this

def ultralimitOperator : (∀ n, Op (K n)) →+* Op (FieldUltraproduct 𝒰 K) := (exists_ultralimitOperator K).choose

section
variable (a : ∀ n, Op (K n)) (X : ∀ n, (K n).Sub Unit)

theorem graph_ultralimitOperator : (ultralimitOperator a).graph = ulim 𝒰 fun n => (a n).graph := (exists_ultralimitOperator K).choose_spec a
theorem img_ultralimitOperator : img (ultralimitOperator a) (ulim 𝒰 X) = ulim 𝒰 fun n => img (a n) (X n) := by
  simp only [img, graph_ultralimitOperator, Maass.ultralimit_map₂, Maass.ultralimit_inf, Maass.ultralimit_comap]
theorem pre_ultralimitOperator : pre (ultralimitOperator a) (ulim 𝒰 X) = ulim 𝒰 fun n => pre (a n) (X n) := by
  simp only [pre, graph_ultralimitOperator, Maass.ultralimit_map₂, Maass.ultralimit_inf, Maass.ultralimit_comap]
theorem range_ultralimitOperator : (ultralimitOperator a).range = ulim 𝒰 fun n => (a n).range := by simp only [Op.range, graph_ultralimitOperator, Maass.ultralimit_map₂]
theorem smul_ultralimitOperator (g : Laurent.Sym) : g • ultralimitOperator a = ultralimitOperator fun n => g • a n := Op.graph_inj.1 (by simp [graph_ultralimitOperator])
theorem up_ultralimitOperator (j : ∀ n, SitedFieldEmbedding (K n) (K' n)) [∀ n, Complete (K n)] [∀ n, Products (K n)] [∀ n, Complete (K' n)] [∀ n, Products (K' n)] :
    up (.uprod 𝒰 j) (ultralimitOperator a) = ultralimitOperator fun n => up (j n) (a n) := Op.graph_inj.1 <| by
  refine (Op.graph_map _ _).trans ?_
  rw [graph_ultralimitOperator, graph_ultralimitOperator]
  exact (SitedFieldEmbedding.uprod_ultralimit ..).trans (congrArg _ (funext fun n => (Op.graph_map _ _).symm))
theorem tendsto_norm_ultralimitOperator : Tendsto (fun n => ‖a n‖) 𝒰 (𝓝 ‖ultralimitOperator a‖) := by
  rw [← Op.rk_range, range_ultralimitOperator]; exact tendsto_rk_ultralimit 𝒰 fun n => (a n).range
variable {a} in
theorem lies_ultralimitOperator (h : ∀ n, Lies S (a n)) : Lies S (ultralimitOperator a) :=
  Op.lies_iff.2 (graph_ultralimitOperator a ▸ Maass.on_ultralimit (.of_forall fun n => Op.lies_iff.1 (h n)))
variable {a X} in
theorem keeps_ultralimitOperator (h : ∀ n, Keeps (a n) (X n)) : Keeps (ultralimitOperator a) (ulim 𝒰 X) := (img_ultralimitOperator a X).trans_le (Maass.ultralimit_mono₄ (.of_forall h))
end

theorem isClosed_setOf_ulim [Finite ι] {𝒟 : ∀ n, Set ((K n).Sub ι)} (ne : ∀ n, (𝒟 n).Nonempty) :
    IsClosed {Y | ∃ D : ∀ n, (K n).Sub ι, (∀ n, D n ∈ 𝒟 n) ∧ ulim 𝒰 D = Y} := isClosed_of_closure_subset fun Y m => by
  obtain ⟨X, -, rfl⟩ := Maass.exists_ultralimit_eq Y
  choose D d l using fun n : ℕ => (Metric.infDist_lt_iff (x := X n) (ne n)).1 (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := n)))
  refine ⟨D, d, (eq_of_forall_dist_le fun ε p => ?_).symm⟩
  obtain ⟨_, ⟨E, e, rfl⟩, near⟩ := Metric.mem_closure_iff.1 m ε p
  refine (le_of_tendsto_of_tendsto' (tendsto_dist_ultralimit 𝒰 X D) ((tendsto_dist_ultralimit 𝒰 X E).add tendsto_one_div_add_one_ultrafilter) fun n => ?_).trans (by linarith)
  linarith [l n, Metric.infDist_le_dist_of_mem (x := X n) (e n)]

theorem exists_definable_terms {A : Set (Op (FieldUltraproduct 𝒰 K))} {B : ∀ n, Set (Op (K n))} {Y}
    (l : ∀ a ∈ A, ∃ x : ∀ n, Op (K n), (∀ n, x n ∈ B n) ∧ ultralimitOperator x = a) (h : Definable A Y) :
    ∃ D : ∀ n, (K n).Sub Unit, (∀ n, Definable (B n) (D n)) ∧ ulim 𝒰 D = Y := by
  induction h with
  | bot => exact ⟨_, fun _ => .bot, Maass.ultralimit_bot⟩
  | top => exact ⟨_, fun _ => .top, Maass.ultralimit_top₂⟩
  | img m _ h => obtain ⟨D, d, rfl⟩ := h; obtain ⟨x, b, rfl⟩ := l _ m; exact ⟨_, fun n => (d n).img (b n), (img_ultralimitOperator ..).symm⟩
  | pre m _ h => obtain ⟨D, d, rfl⟩ := h; obtain ⟨x, b, rfl⟩ := l _ m; exact ⟨_, fun n => (d n).pre (b n), (pre_ultralimitOperator ..).symm⟩
  | sup _ _ h k => obtain ⟨D, d, rfl⟩ := h; obtain ⟨E, e, rfl⟩ := k; exact ⟨_, fun n => (d n).sup (e n), Maass.ultralimit_sup ..⟩
  | inf _ _ h k => obtain ⟨D, d, rfl⟩ := h; obtain ⟨E, e, rfl⟩ := k; exact ⟨_, fun n => (d n).inf (e n), Maass.ultralimit_inf ..⟩
  | lim _ t h => exact (isClosed_setOf_ulim (𝒟 := fun n => {D | Definable (B n) D}) fun _ => ⟨⊥, Definable.bot⟩).mem_of_tendsto t (.of_forall h)

section
variable {L : Lin} [Tensor L] [Complete L] [Products L]

theorem exists_near_graph (Γ : L.Sub (Unit ⊕ Unit)) : ∃ x : Op L, exc Γ x.graph ≤ rk (Γ ⊓ ker .fst) := by
  have : ComplementedLattice (L.Sub (Unit ⊕ Unit)) := ⟨exists_isCompl_of_richOperatorField Products.out.rich⟩
  obtain ⟨C, c⟩ := exists_isCompl (Γ ⊓ ker .fst)
  obtain ⟨Z, l, z⟩ := Disjoint.exists_isCompl (a := Γ ⊓ C) (b := ker .fst) (by rw [disjoint_iff, inf_right_comm]; exact c.inf_eq_bot)
  obtain ⟨x, rfl⟩ : ∃ x : Op L, x.graph = Z := Op.exists_graph.2 <| by
    refine ⟨eq_of_le_of_rk_le le_top ?_, bot_unique fun v m => ?_⟩
    · have a := rk_exact .fst Z; have b := rk_exact .fst (⊤ : L.Sub (Unit ⊕ Unit)); have d := rk_sup_add_inf Z (ker .fst)
      have e : (⊤ : L.Sub (Unit ⊕ Unit)).map .fst = ⊤ := top_unique ((Op.graph_fst (x := 1)).ge.trans (Lin.Sub.map_mono _ le_top))
      simp [z.inf_eq_bot, z.sup_eq_top, rk_bot, e] at a b d ⊢; linarith
    · have := z.inf_eq_bot.le (show Mat.inr.app v ∈ Z ⊓ ker .fst from ⟨m, by simp [funext_iff]⟩)
      simpa [funext_iff] using this
  have a := rk_sup_add_inf (Γ ⊓ ker .fst) C
  rw [c.inf_eq_bot, c.sup_eq_top, rk_bot] at a
  exact ⟨x, by linarith [excess_eq_rank_sub_rank_inf₂ Γ x.graph, rk_mono (le_inf inf_le_left l), rk_sup_add_inf Γ C, rk_mono (le_top (a := Γ ⊔ C))]⟩

theorem exists_near_idem (a : Op L) : ∃ f, IsIdempotentElem (a * f * a) ∧ ‖a - a * f * a‖ ≤ ‖a - a * a‖ := by
  obtain ⟨y, h⟩ := OpField.regular (1 - a)
  obtain ⟨f, d⟩ : ∃ f, f = 1 - y * (1 - a) := ⟨_, rfl⟩
  have z : (1 - a) * f = 0 := by rw [d, mul_sub _ 1, ← mul_assoc, h, mul_one, sub_self]
  have e : a * f = f := by rw [sub_mul, one_mul, sub_eq_zero] at z; exact z.symm
  have i : f * f = f := by nth_rw 1 [d]; rw [sub_mul, mul_assoc, z]; simp
  refine ⟨f, ?_, le_trans (congrArg norm ?_).le (rank_mul_le_right y _)⟩
  · rw [e, IsIdempotentElem, ← mul_assoc, mul_assoc f, e, i]
  · rw [e, d]; noncomm_ring
end

variable [∀ n, Complete (K n)] [∀ n, Products (K n)]

theorem ultralimitOperator_surjective : Function.Surjective (ultralimitOperator (K := K)) := fun a => by
  obtain ⟨Γ, -, e⟩ := Maass.exists_ultralimit_eq a.graph
  choose x l using fun n => exists_near_graph (Γ n)
  refine ⟨x, (Op.eq_of_graph_le ?_).symm⟩
  rw [graph_ultralimitOperator, ← e, Maass.ultralimit_le_iff]
  have t := tendsto_rk_ultralimit 𝒰 fun n => Γ n ⊓ ker .fst
  have v : ulim 𝒰 (fun n => (ker .fst : (K n).Sub (Unit ⊕ Unit))) = ker .fst := by
    simpa using (Maass.ultralimit_comap (fun n => (⊥ : (K n).Sub Unit)) (.fst : Mat (Unit ⊕ Unit) Unit) : ulim 𝒰 _ = _)
  have z : rk (a.graph ⊓ ker .fst) = 0 := by simpa [Op.graph_fst, Op.rk_graph] using rk_exact .fst a.graph
  rw [Maass.ultralimit_inf, e, v, z] at t
  exact squeeze_zero (fun _ => exc_nonneg ..) l t

theorem exists_terms_off {a : ∀ n, Op (K n)} (l : Lies Tᶜ (ultralimitOperator a)) (s : S.Countable) (t : T.Countable) (d : Disjoint S T) :
    ∃ g : Laurent.Sym, (∀ s ∈ S, g s = s) ∧ (∀ n, Lies Tᶜ (g • a n)) ∧ ultralimitOperator (fun n => g • a n) = ultralimitOperator a := by
  obtain ⟨R, r, c, l⟩ := l.exists_countable
  choose U u o using fun n => exists_lies (a n)
  obtain ⟨g, f, e⟩ := GaussianFoundations.exists_copy (s.union c) ((Set.countable_iUnion u).mono (Set.sdiff_subset (t := S ∪ R))) t Set.disjoint_sdiff_right
  refine ⟨g, fun _ m => f _ (.inl m), fun n => ((o n).image g).mono ?_, by rw [← smul_ultralimitOperator, l.fixed fun _ m => f _ (.inr m)]⟩
  rintro _ ⟨x, m, rfl⟩
  by_cases h : x ∈ S ∪ R
  · rw [f x h]; exact h.elim (d.notMem_of_mem_left ·) (r ·)
  · exact e.notMem_of_mem_right ⟨x, ⟨Set.mem_iUnion.2 ⟨n, m⟩, h⟩, rfl⟩

theorem exists_ultralimitOperator_off {a : Op (FieldUltraproduct 𝒰 K)} (l : Lies Tᶜ a) (t : T.Countable) : ∃ x : ∀ n, Op (K n), (∀ n, Lies Tᶜ (x n)) ∧ ultralimitOperator x = a := by
  obtain ⟨a, rfl⟩ := ultralimitOperator_surjective a
  obtain ⟨g, -, h⟩ := exists_terms_off l Set.countable_empty t (by simp)
  exact ⟨_, h⟩

open Finset in
theorem exists_orthogonal_terms {E : ℕ → Op (FieldUltraproduct 𝒰 K)} (h : OrthogonalIdempotents E) (m : ℕ) :
    ∃ e : ℕ → ∀ n, Op (K n), OrthogonalIdempotents e ∧ (∀ i, m ≤ i → e i = 0) ∧ ∀ i < m, ultralimitOperator (e i) = E i := by
  induction m with
  | zero => exact ⟨0, ⟨fun _ => .zero, fun _ _ _ => by simp⟩, by simp, by simp⟩
  | succ m k =>
    obtain ⟨e, o, z, l⟩ := k
    obtain ⟨a, r, u, v⟩ : ∃ a, ultralimitOperator a = E m ∧ (∀ i, e i * a = 0) ∧ ∀ i, a * e i = 0 := by
      obtain ⟨b, r⟩ := ultralimitOperator_surjective (E m)
      refine ⟨(1 - ∑ i ∈ range m, e i) * b * (1 - ∑ i ∈ range m, e i), ?_, fun i => ?_, fun i => ?_⟩
      · simp only [map_mul, map_sub, _root_.map_one, map_sum, r, sum_congr rfl fun i n => l i (mem_range.1 n)]
        simp [sub_mul, mul_sub, sum_mul, mul_sum, h.mul_eq]
      · obtain c | c := le_or_gt m i
        · simp [z i c]
        · have : e i * (1 - ∑ i ∈ range m, e i) = 0 := by simp [mul_sub, mul_sum, o.mul_eq, c]
          simp only [← mul_assoc, this, zero_mul]
      · obtain c | c := le_or_gt m i
        · simp [z i c]
        · have : (1 - ∑ i ∈ range m, e i) * e i = 0 := by simp [sub_mul, sum_mul, o.mul_eq, c]
          simp only [mul_assoc, this, mul_zero]
    choose f i near using fun n => exists_near_idem (a n)
    have q : ultralimitOperator (a * f * a) = E m := by
      have := le_of_tendsto_of_tendsto' (tendsto_norm_ultralimitOperator (a - a * f * a)) (tendsto_norm_ultralimitOperator (a - a * a)) near
      rwa [map_sub _ a (a * a), map_mul _ a a, map_sub, r, (h.idem m).eq, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero, eq_comm] at this
    refine ⟨fun i => if i = m then a * f * a else e i, ⟨fun x => ?_, fun x y n => ?_⟩, by grind, by grind⟩
    · split; exacts [funext i, o.idem x]
    · dsimp only; split_ifs
      exacts [by omega, by rw [mul_assoc, v, mul_zero], by simp only [← mul_assoc, u, zero_mul], o.ortho n]

structure GradingLim {Q : (FieldUltraproduct 𝒰 K).Sub Unit} (G : Grading ∅ Q) where
  space (n) : (K n).Sub Unit
  term (n) : Grading ∅ (space n)
  n_eq (n) : (term n).n = G.n
  e_eq (i) : ultralimitOperator (fun n => (term n).e i) = G.e i

namespace GradingLim
variable {Q Q' : (FieldUltraproduct 𝒰 K).Sub Unit} {G : Grading ∅ Q} {G' : Grading ∅ Q'}

instance instNonempty : Nonempty (GradingLim G) := by
  obtain ⟨e, o, z, l⟩ := exists_orthogonal_terms G.orth G.n
  refine ⟨_, fun n => ⟨G.n, (e · n), o.map (Pi.evalRingHom (fun n => Op (K n)) n), fun h => congrFun (z _ h) n, rfl, by simp⟩, fun _ => rfl, fun i => ?_⟩
  obtain c | c := le_or_gt G.n i
  · change ultralimitOperator (e i) = _; rw [z i c, G.zero c, map_zero]
  · exact l i c

variable (F : GradingLim G) (F' : GradingLim G')
omit [∀ n, Complete (K n)] [∀ n, Products (K n)]

theorem step_eq (l) : ulim 𝒰 (fun n => (F.term n).step l) = G.step l := by
  simp only [Grading.step, ← F.e_eq, ← map_sum, range_ultralimitOperator, Finset.sum_apply]
theorem space_eq : ulim 𝒰 F.space = Q := by
  simpa only [fun n => (F.term n).step_of_le (F.n_eq n).le, G.step_of_le le_rfl] using F.step_eq G.n
theorem gr_eq (a : ∀ n, Op (K n)) : ultralimitOperator (fun n => (F.term n).gr (a n)) = G.gr (ultralimitOperator a) := by
  simp only [Grading.gr, ← F.e_eq, ← map_mul, ← map_sum, F.n_eq]; congr 1; ext1; simp
theorem total_eq : ultralimitOperator (fun n => (F.term n).total) = G.total := by simpa using F.gr_eq 1
end GradingLim

theorem eventually_nearIso [Fintype ι] {η η' : ℝ} {p p' : ∀ n, Op (K n)} {x x' : ι → ∀ n, Op (K n)} (i : ∀ n, p n * p n = p n)
    (i' : ∀ n, p' n * p' n = p' n) (h : NearIso η (ultralimitOperator p) (ultralimitOperator p') (fun i => ultralimitOperator (x i)) fun i => ultralimitOperator (x' i)) (l : η < η') :
    ∀ᶠ n in 𝒰, NearIso η' (p n) (p' n) (x · n) (x' · n) := by
  obtain ⟨θ, e, h⟩ := h
  obtain ⟨θ, rfl⟩ := ultralimitOperator_surjective θ
  rw [← e] at h; simp only [← map_mul, ← map_sub] at h
  have t := tendsto_norm_ultralimitOperator (K := K)
  filter_upwards [((((t _).sub (t _)).add ((t _).sub (t _))).add (tendsto_finsetSum _ fun _ _ => t _)).eventually_le_const (h.trans_lt l)] with n h
  exact ⟨p' n * θ n * p n, by simp only [← mul_assoc, i']; simp only [mul_assoc, i], h⟩

theorem GradingLim.nearIso [Fintype ι] {Q Q' : (FieldUltraproduct 𝒰 K).Sub Unit} {G : Grading ∅ Q} {G' : Grading ∅ Q'} (F : GradingLim G) (F' : GradingLim G')
    {η η' : ℝ} {a : ι → ∀ n, Op (K n)} (h : NearIso η G.total G'.total (fun i => G.gr (ultralimitOperator (a i))) fun i => G'.gr (ultralimitOperator (a i))) (l : η < η') :
    ∀ᶠ n in 𝒰, NearIso η' (F.term n).total (F'.term n).total (fun i => (F.term n).gr (a i n)) fun i => (F'.term n).gr (a i n) :=
  eventually_nearIso (x := fun i n => (F.term n).gr (a i n)) (x' := fun i n => (F'.term n).gr (a i n)) (fun n => (F.term n).total_idem)
    (fun n => (F'.term n).total_idem) (by simpa only [GradingLim.total_eq, GradingLim.gr_eq] using h) l

end FormsAsCovers.Labels
