import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Stack
import Gln.GaussianModel.Foundations.Galois.Defs
import Gln.GaussianModel.Foundations.Sites.Main

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ProbabilityTheory Galois Lin.Sub
variable {L : Lin} [World L] {I : Type*} {S : Set Site} {ε : ℝ}

theorem exists_neutral_law (L : Lin) [World L] (c : S.Countable) (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : MemLp id 2 μ) :
    ∃ z : L.SubspaceFlag, z.law = μ ∧ (∀ t, Neutral (z t)) ∧ ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ ∀ t, On T (z t) := by
  have : (Neutral : Class L).Ample := ⟨⟨closed_neutral, fun g _ => (neutral_perm g).2⟩, World.exists_packing⟩
  obtain ⟨F, s, n, T, c, d, o⟩ := this.exists_scale c
  exact ⟨ofVar (fun t => F (μ.real (Ici t))) (fun _ _ l => s.mono (measureReal_mono (Ici_subset_Ici.2 l))) m (by simp)
    fun t => (s.rk_eq measureReal_nonneg measureReal_le_one).symm, (law_ofVar ..).trans Measure.map_id, fun _ => n _, T, c, d, fun _ => o _⟩

theorem exists_parts (L : Lin) [World L] (c : S.Countable) :
    ∃ Q : ℕ → L.Sub Unit, (∀ s : Finset ℕ, s.SupIndep Q) ∧ ∀ n, Neutral (Q n) ∧ On Sᶜ (Q n) ∧ Q n ≠ ⊥ := by
  obtain ⟨Φ, h, b, z, o⟩ := exists_fresh_packing L (Unit ⊕ Unit) c
  obtain ⟨T, -, cT, o⟩ := On.exists_countable o
  obtain ⟨g, k, d⟩ := exists_copies ℕ countable_empty cT c (empty_disjoint T)
  obtain ⟨A, B, m, e, rA, rB⟩ : ∃ A B : L.Sub Unit, (∀ P : Class L, P Φ → P A ∧ P B) ∧ A ⊓ B = ⊥ ∧ rk A ≠ 0 ∧ rk B ≠ 0 := by
    refine ⟨pack Φ (.prod ⊤ ⊥), pack Φ (.prod ⊥ ⊤), fun P m => ⟨P.pack m (by in_class), P.pack m (by in_class)⟩, ?_, ?_, ?_⟩
    · rw [← h.packs.pack_inf]; convert h.packs.pack_bot; ext; simp [funext_iff, and_comm]
    all_goals rw [h.rk_pack (by indep)]; simp
  have mem (P : Class L) (h : ∀ i, P (perm (g i) A) ∧ P (perm (g i) B)) n : P (perm (g n) A ⊓ (Finset.range n).inf fun i => perm (g i) B) :=
    P.inf (h n).1 (P.finsetInf fun i _ => (h i).2)
  obtain ⟨oA, oB⟩ := m _ o
  refine ⟨_, fun s => ?_, fun n => ⟨mem _ (by simpa using m Neutral ⟨b, z⟩) n,
    mem _ (fun i => ⟨On.compl (On.image oA _) (d i), On.compl (On.image oB _) (d i)⟩) n, ?_⟩⟩
  · induction s using Finset.induction_on_min with
    | empty => simp
    | insert n s l ih =>
      refine ih.insert (Disjoint.mono inf_le_left (Finset.sup_le fun j m => inf_le_of_right_le (Finset.inf_le (Finset.mem_range.2 (l j m)))) ?_)
      rw [_root_.disjoint_iff, ← Hom.map_inf, e, Lax.map_bot]
  · rw [Ne, ← rk_eq_zero, (Indep.finsetInf fun i m => k.indep oB oA (Finset.mem_range.1 m).ne).symm.rk_inf, rk_finsetInf_indep ((k.indep oB oB).set_pairwise _)]
    exact mul_ne_zero (by rwa [Emb.rk_eq]) (Finset.prod_ne_zero_iff.2 fun _ _ => by rwa [Emb.rk_eq])

theorem IndependentSpectators.nonempty (L : Lin) [World L] (c : S.Countable) (I : Type*) [Countable I] : Nonempty (IndependentSpectators L S I) := by
  obtain ⟨z, e, n, T, cT, d, o⟩ := exists_neutral_law L c (gaussianReal 0 1) (memLp_id_gaussianReal 2)
  obtain ⟨Q, i, h⟩ := exists_parts L (c.union cT)
  obtain ⟨f⟩ := nonempty_embedding_nat I
  exact ⟨z, Q ∘ f, T, e, n, fun _ => (h _).1, fun _ => (h _).2.2, fun _ => Finset.supIndep_map.1 (i _), c.union cT, d, o, fun _ => (h _).2.1⟩

theorem exists_sorted (c : S.Countable) {A B : L.Sub Unit} (a : On Sᶜ A) (b : On Sᶜ B) (l : rk B < rk A) (p : 0 < ε) :
    ∃ (g : ℕ → Equiv.Perm Site) (m k : ℕ), ∀ {X X' U : L.Sub Unit}, On S X → On S X' → X ⊓ A ≤ U → U ≤ X' ⊔ B →
      dist (sorted (fun i => perm (g i) U) m k) X ≤ dist X' X + ε := by
  obtain ⟨T, d, cT, o⟩ := On.exists_countable_family (X := fun i : Bool => cond i A B) (Bool.forall_bool.2 ⟨b, a⟩)
  replace a : On T A := o true; replace b : On T B := o false
  obtain ⟨g, h, -⟩ := exists_copies ℕ c cT c (subset_compl_iff_disjoint_left.1 d)
  obtain ⟨t, tB, tA⟩ := exists_between l
  have pos := (rk_nonneg B).trans_lt tB
  have one := tendsto_binTail_one (rk_nonneg A) (rk_le_one A) (k := fun m => ⌊t * m⌋₊ + 1) tA (.of_forall fun m => by simpa using Nat.floor_le (by positivity))
  have zero := tendsto_binTail_zero (rk_nonneg B) (rk_le_one B) (k := fun m => ⌊t * m⌋₊ + 1) tB (.of_forall fun m => by simpa using (Nat.lt_floor_add_one _).le)
  obtain ⟨m, small⟩ := (((one.const_sub 1).add zero).eventually_lt_const (u := ε) (by simpa)).exists
  generalize ⌊t * m⌋₊ = k at small
  refine ⟨g, m, k + 1, fun {X X' U} x x' up down => ?_⟩
  have unit (Y : L.Sub Unit) : Y.pow Unit = Y := by ext x; exact mem_pow.trans ⟨fun h => h (), fun h _ => h⟩
  have lo := sorted_inf_pow (j := m) (fun i _ => h.indep_shared x a i) k.succ_pos
  simp only [unit] at lo
  replace lo := lo.ge.trans (sorted_mono (Y := fun i => perm (g i) U) (fun i _ => by simpa only [Hom.map_inf, On.fixed x (h.fix i)] using (perm (g i)).mono up) _)
  have hi : sorted (fun i => perm (g i) U) m (k + 1) ≤ X' ⊔ sorted (fun i => perm (g i) B) m (k + 1) := by
    obtain n | n := lt_or_ge m (k + 1)
    · simp [sorted_eq_bot _ n]
    have := sorted_sup_pow (fun i _ => h.indep_shared x' b i) n
    simp only [unit] at this
    exact this ▸ sorted_mono (fun i _ => by simpa only [Hom.map_sup, On.fixed x' (h.fix i)] using (perm (g i)).mono down) _
  rw [← h.rk_sorted a, ← h.rk_sorted b] at small
  rw [dist_eq_excess_add_excess]; grw [excess_mono₃ hi le_rfl, excess_mono₃ le_rfl lo, excess_sup_le₂, excess_inf_le₂, excess_le_dist₂ X', excess_le_rk₂ (sorted ..), excess_self₃,
    excess_mono₃ le_top le_rfl, excess_of_ge₂ le_top]
  simp only [rk_top, Nat.card_unique, Nat.cast_one]; linarith

variable {N : SubField L} (σ : PartialFieldEmb N L)

theorem recover_of_sorted {U X Y : L.Sub Unit} (u : N U) (h : ∀ ε > 0, ∃ (g : ℕ → Equiv.Perm Site) (m k : ℕ),
    dist (sorted (fun i => perm (g i) U) m k) X ≤ ε ∧ dist (sorted (fun i => perm (g i) (σ U)) m k) Y ≤ ε) : N X ∧ σ X = Y := by
  have key ε (p : 0 < ε) : ∃ V, N V ∧ dist V X ≤ ε / 2 ∧ dist (σ V) Y ≤ ε / 2 := by
    obtain ⟨g, m, k, a, b⟩ := h _ (half_pos p)
    obtain ⟨n, e⟩ := sorted_rel (fun V V' : L.Sub Unit => N V ∧ σ V = V') (j := m) (by simp) (by simp)
      (fun a b => ⟨N.toClass.sup a.1 b.1, by simp [a, b]⟩) (fun a b => ⟨N.toClass.inf a.1 b.1, by simp [a, b]⟩)
      (fun i _ => ⟨N.perm_mem (g i) u, σ.map_perm (g i) u⟩) k
    exact ⟨_, n, a, e ▸ b⟩
  have x : N X := (N.closed Unit).closure_subset <| Metric.mem_closure_iff.2 fun ε p =>
    let ⟨V, n, d, _⟩ := key ε p; ⟨V, n, by linarith [dist_comm V X]⟩
  exact ⟨x, eq_of_forall_dist_le fun ε p => let ⟨V, n, a, b⟩ := key ε p; by linarith [dist_triangle_left (σ X) Y (σ V), σ.dist_eq n x]⟩

namespace IndependentSpectators
variable (K : IndependentSpectators L S I)

theorem recover_stack {y y' : L.SubspaceFlag} (a : y.In fun X => On S X) (a' : y'.In fun X => On S X) (n : N (stack K.gauss y))
    (e : σ (stack K.gauss y) = stack K.gauss y') (t) : N (y t) ∧ σ (y t) = y' t := recover_of_sorted σ n fun ε p => by
  have near (y : L.SubspaceFlag) := Metric.tendsto_nhds.1 (y.tendsto_lt t) _ (half_pos p)
  obtain ⟨s, ⟨d, d'⟩, l : s < t⟩ := (((near y).and (near y')).and self_mem_nhdsWithin).exists
  have : rk (K.gauss (-s)) < rk (K.gauss (-t)) := by
    rw [← sub_pos, ← law_Ico _ (neg_le_neg l.le), K.law_gauss]
    exact ENNReal.toReal_pos (mt (@gaussianReal_absolutelyContinuous' 0 1 one_ne_zero _) (by simpa)) (by finiteness)
  obtain ⟨g, m, k, h⟩ := exists_sorted (K.countable.mono subset_union_left) (On.compl (K.on_gauss _) K.disjoint) (On.compl (K.on_gauss _) K.disjoint) this (half_pos p)
  exact ⟨g, m, k, (h (a t) (a s) (inf_le_stack ..) (stack_le_sup ..)).trans (by linarith),
    e ▸ (h (a' t) (a' s) (inf_le_stack ..) (stack_le_sup ..)).trans (by linarith)⟩

theorem recover (c : ∀ X : L.Sub Unit, Neutral X → N X ∧ σ X = X) {y y' : I → L.SubspaceFlag} (a : ∀ i, (y i).In fun X => On S X)
    (a' : ∀ i, (y' i).In fun X => On S X) (n : N (K.sum y)) (e : σ (K.sum y) = K.sum y') (i t) : N (y i t) ∧ σ (y i t) = y' i t := by
  obtain ⟨q, f⟩ := c _ (K.neutral_part i)
  refine And.elim (K.recover_stack σ (a i) (a' i) · · t) (recover_of_sorted σ (N.toClass.inf n q) fun ε p => ?_)
  obtain ⟨g, m, k, h⟩ := exists_sorted K.countable (K.on_part i) (On _).bot (rk_strictMono (K.part_ne_bot i).bot_lt) p
  rw [σ.map_inf n q, e, f]; simp only [sum, directSum_inf K.supIndep]
  have r {y : L.SubspaceFlag} (a : y.In fun X => On S X) := h (K.on_stack a) (K.on_stack a) le_rfl (by simp)
  exact ⟨g, m, k, by simpa using r (a i), by simpa using r (a' i)⟩

end IndependentSpectators
end GaussianFoundations.Flag
