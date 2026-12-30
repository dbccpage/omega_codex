import Gln.GaussianModel.RankTwo.Multipliers.Balls.Matrix.FunctionVariation
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Matrix.RandomWalk
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Gauss.GaussianStack

namespace RankTwoForms.Layered
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (p : Layered k F) {Y G : Ω.Sub Unit} {d : ℕ} {ρ : ℝ}

noncomputable def drift (Y : Ω.Sub Unit) : ℝ := exc (p.ψ.base (p.centre Y)) (p.ψ (p.moving Y))

theorem drift_sup_le {α : Type} {s : Finset α} {X : α → Ω.Sub Unit} (x : ∀ a, F (X a)) (o : ∀ a, On p.layers.sitesᶜ (X a)) : p.drift (s.sup X) ≤ ∑ a ∈ s, p.drift (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp [drift]
  | cons a s _ h =>
    have y : F (s.sup X) := Class.finsetSup _ fun a _ => x a
    rw [sum_cons, sup_cons, drift, p.centre.map_sup (x a) y, p.moving.map_sup (x a) y, p.ψ.base.map_sup (p.const (x a)) (p.const y)]
    exact ((excess_mono₃ le_rfl (p.ψ.spec.sup_le (p.mem_moving (x a) (o a)) (p.mem_moving y (Class.finsetSup _ fun a _ => o a)))).trans (excess_sup_sup ..)).trans (add_le_add le_rfl h)

theorem drift_inf {Q} (l : k ≤ F) (y : F Y) (q : k Q) (o : On p.layers.sitesᶜ Y) (o' : On p.layers.sitesᶜ Q) (i : Indep Y Q) : p.drift (Y ⊓ Q) = p.drift Y * rk Q := by
  have a := p.mem_moving y o
  have b := p.mem_moving (l q) o'
  rw [drift, p.centre.map_inf y (l q), p.moving.map_inf y (l q), p.ψ.base.map_inf (p.const y) (p.const (l q)),
    p.ψ.map_inf_of_indep a.1 b.1 a.2 b.2 (p.moving.toPPoint.indep y (l q) i), ← p.eq q, inf_comm (p.ψ _), ← p.value_centre (l q) o', Hulls.excess_inf_right_of_le₂ inf_le_right,
    ← p.centre.rk_eq (l q)]
  obtain ⟨U, u, u'⟩ := i
  have := p.layers.subset
  exact (Spot.keeps_of_off (p.ψ.base.toPPoint.on (p.const y) (p.centre.toPPoint.on y u)) (p.ψ.base.toPPoint.on (p.const y) (p.centre.toPPoint.on y (by sites)))).excess_inf_value_eq_mul_rank
    (Spot.keeps_value a.1 a.2 (p.moving.toPPoint.on y u)) (p.ψ.le (p.const (l q))) (p.centre.toPPoint.on (l q) (by sites))

theorem sum_drift_le {g : ℕ → Perm Site} {T : ℕ → Set Site} (y : F Y) (t : Pairwise fun i j => Disjoint (T i) (T j)) (u : ∀ i, Disjoint p.layers.sites (T i))
    (o : ∀ i, On (T i) (perm (g i) Y)) (K d N : ℕ) : K * (∑ j ∈ range N, p.drift (sorted (fun i => perm (g i) Y) d j) - (K + p.layers.length)) ≤ d * p.motion Y := by
  have x (i) := F.perm_mem (g i) y
  have off (i) := On.compl (o i) (u i)
  have key := Spot.sum_excess_sorted_le (δ := p.motion Y * (1 - rk p.layers.kernel)) t (fun i => (u i).mono_left (Set.union_subset subset_rfl p.layers.subset))
    (fun i => p.ψ.le (p.const (x i))) (fun i => p.field (x i)) (fun i => p.centre.toPPoint.on (x i) (o i)) (fun i => p.moving.toPPoint.on (x i) (o i))
    (fun i => (p.centre.rk_eq (x i)).trans (p.moving.rk_eq (x i)).symm) p.layers.keeps p.layers.anti p.layers.top
    (fun i N => by rw [p.motion_eq y (off i)]; exact p.layers.sum_excess_step_le_layerExcess ..) p.layers.mem (On.mono p.layers.on fun _ h => h.2) (On.mono p.layers.on fun _ h => h.1)
    (p.layers.last le_rfl) K d N
  rw [mul_right_comm, ← mul_assoc] at key
  refine le_trans ?_ (le_of_mul_le_mul_right key p.layers.pos)
  gcongr with j
  refine excess_mono₃ (sorted_rel (fun X b => F X ∧ p.ψ.base (p.centre X) = b) ⟨F.top, by simp⟩ ⟨Class.bot _, by simp⟩ ?_ ?_
    (fun i _ => ⟨x i, (p.value_centre (x i) (off i)).symm⟩) j).2.le ?_
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨Class.sup _ a b, by rw [p.centre.map_sup a b, p.ψ.base.map_sup (p.const a) (p.const b)]⟩
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨F.inf a b, by rw [p.centre.map_inf a b, p.ψ.base.map_inf (p.const a) (p.const b)]⟩
  clear key ‹j ∈ _›
  induction d generalizing j with
  | zero => cases j <;> simp
  | succ d h =>
    obtain _ | j := j
    · simp
    have s (j) : F (sorted (fun i => perm (g i) Y) d j) := Class.sorted _ fun i _ => x i
    have m (j) := p.mem_moving (s j) (Class.sorted _ fun i _ => off i)
    have m' := p.mem_moving (x d) (off d)
    rw [sorted_succ, sorted_succ, p.moving.map_sup (s _) (F.inf (s j) (x d)), p.moving.map_inf (s j) (x d)]
    refine le_trans ?_ (p.ψ.spec.sup_le (m _) (Class.inf _ (m j) m'))
    rw [p.ψ.map_inf_of_indep (m j).1 m'.1 (m j).2 m'.2 (p.moving.toPPoint.indep (s j) (x d) (.sorted fun i l => On.indep (o i) (o d) (t l.ne)))]
    exact sup_le_sup (h _) (inf_le_inf_right _ (h j))

theorem exists_drift_le [Complete Ω] (l : k ≤ F) (y : F Y) (h : IsGauss k (.ind Y) d ρ G) (r : 0 ≤ ρ) (K : ℕ) :
    ∃ s, On p.layers.sitesᶜ (perm s G) ∧ K * (p.drift (perm s G) * (2 * ρ * √d) - (K + p.layers.length)) ≤ d * p.motion Y := by
  obtain ⟨g, T, Q, c, ct, o, q, ind, rfl, small⟩ := h.exists_mix r
  obtain ⟨R, cr, oq⟩ := exists_on_family fun j => Q j
  obtain ⟨s, dis⟩ := Site.exists_disjoint (cr.union (Set.countable_iUnion fun i => ct.image (g i))) p.layers.countable
  simp only [Set.image_union, Set.image_iUnion, Set.disjoint_union_right, Set.disjoint_iUnion_right] at dis
  have oy (i) : On (s '' (g i '' T)) (perm (s * g i) Y) := by simpa [perm_mul]
  have key := p.sum_drift_le y (fun i j n => (Set.disjoint_image_iff s.injective).2 (c.pairwise n)) dis.2 oy K d (d + 2)
  have x (j) : F (sorted (fun i => perm (s * g i) Y) d j) := Class.sorted _ fun i _ => F.perm_mem _ y
  have ox (j) : On p.layers.sitesᶜ (sorted (fun i => perm (s * g i) Y) d j) := Class.sorted _ fun i _ => On.compl (oy i) (dis.2 i)
  have oq (j) := On.compl (On.image (oq j) s) dis.1
  have q (j) := k.perm_mem s (q j)
  have e : perm s (Q.mix fun j => sorted (fun i => perm (g i) Y) d j) = univ.sup fun j : Fin (d + 2) => sorted (fun i => perm (s * g i) Y) d j ⊓ perm s (Q j) := by
    have (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext x; simp
    simp [Partition.mix, this, perm_mul, Function.comp_def]
  refine ⟨s, e ▸ Class.finsetSup _ fun j _ => Class.inf _ (ox j) (oq j), le_trans ?_ key⟩
  gcongr
  rw [e, ← Fin.sum_univ_eq_sum_range]
  refine (mul_le_mul_of_nonneg_right (p.drift_sup_le (fun j => F.inf (x _) (l (q j))) fun j => Class.inf _ (ox _) (oq j)) (by positivity)).trans ?_
  refine (sum_mul ..).trans_le (sum_le_sum fun j _ => ?_)
  rw [p.drift_inf l (x _) (q j) (ox _) (oq j) (by simpa [perm_mul] using (ind j).perm s), mul_assoc]
  obtain z | z := eq_or_ne j.1 0
  · simp [z, drift]
  obtain b | b := lt_or_ge d j
  · simp [sorted_eq_bot _ b, drift]
  · exact mul_le_of_le_one_right (exc_nonneg ..) (by simpa using small j z b)

end RankTwoForms.Layered
