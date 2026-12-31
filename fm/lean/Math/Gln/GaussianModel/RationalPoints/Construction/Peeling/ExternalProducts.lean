import Gln.GaussianModel.RationalPoints.Construction.Peeling.SectionDegrees
import Gln.GaussianModel.RationalPoints.Construction.Peeling.LongGrid

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {A X Y T : L.Sub ι} {S : Set Site}

variable (c) in
structure Spectator where
  vars : Vars c
  sites : Set Site
  (lo hi : L.Sub Unit)
  countable : sites.Countable
  sub : vars.sites ⊆ sites
  lt : lo < hi
  on_lo : On sites lo
  on_hi : On sites hi
  sh_lo : vars.SubsheafClass lo
  sh_hi : vars.SubsheafClass hi
  le_ambient_pow : hi ≤ vars.amb

namespace Spectator
variable (p q : Spectator c)

def ε : ℝ := rk p.hi - rk p.lo

theorem pos : 0 < p.ε := sub_pos.2 (rk_strictMono p.lt)

def times (A Y : L.Sub ι) : L.Sub ι := Y ⊓ p.hi.pow ι ⊔ A ⊓ p.lo.pow ι

theorem pow_le : p.lo.pow ι ≤ p.hi.pow ι := fun _ m => mem_pow.2 fun i => p.lt.le (mem_pow.1 m i)
theorem indep_lo (o : On p.sitesᶜ A) : Indep A p.lo := (On.indep_compl p.on_lo o).symm
theorem indep_hi (o : On p.sitesᶜ A) : Indep A p.hi := (On.indep_compl p.on_hi o).symm
@[gcongr] theorem times_mono (l : X ≤ Y) : p.times A X ≤ p.times A Y := by unfold times; gcongr
theorem times_self : p.times A A = A ⊓ p.hi.pow ι := sup_eq_left.2 (inf_le_inf_left _ p.pow_le)
theorem times_bot : p.times A ⊥ = A ⊓ p.lo.pow ι := by simp [times]
theorem times_le (l : Y ≤ A) : p.times A Y ≤ A ⊓ p.hi.pow ι := p.times_self (A := A) ▸ p.times_mono l
theorem times_eq (l : Y ≤ A) : p.times A Y = (p.lo.pow ι ⊔ Y ⊓ p.hi.pow ι) ⊓ A := by rw [sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans l), times, inf_comm A]
theorem sup_times : p.lo.pow ι ⊔ p.times A Y = p.lo.pow ι ⊔ Y ⊓ p.hi.pow ι := by unfold times; order

theorem on_times (l : p.sites ⊆ S) (a : On S A) (y : On S Y) : On S (p.times A Y) := by
  have := On.mono p.on_lo l; have := On.mono p.on_hi l; unfold times; in_class

theorem times_sup (x : On p.sitesᶜ X) (y : On p.sitesᶜ Y) : p.times A (X ⊔ Y) = p.times A X ⊔ p.times A Y := by
  rw [times, sup_inf_pow (p.indep_hi x) (p.indep_hi y), sup_sup_distrib_right]; rfl

theorem times_inf (x : On p.sitesᶜ X) (y : On p.sitesᶜ Y) (l : X ≤ A) (k : Y ≤ A) : p.times A (X ⊓ Y) = p.times A X ⊓ p.times A Y := by
  rw [p.times_eq l, p.times_eq k, p.times_eq (inf_le_left.trans l), layer_pow_inf (p.indep_hi x) (p.indep_lo x) (p.indep_hi y) (p.indep_lo y) p.lt.le,
    inf_inf_distrib_right]

theorem rk_times (a : On p.sitesᶜ A) (y : On p.sitesᶜ Y) (l : Y ≤ A) : rk (p.times A Y) = rk A * rk p.lo + p.ε * rk Y := by
  have h := rk_sup_add_inf (Y ⊓ p.hi.pow ι) (A ⊓ p.lo.pow ι)
  rw [inf_inf_inf_comm, inf_eq_left.2 l, inf_eq_right.2 (p.pow_le (ι := ι)), rk_inf_pow (p.indep_hi y), rk_inf_pow (p.indep_lo y), rk_inf_pow (p.indep_lo a)] at h
  unfold times ε; linarith

theorem dist_times (a : On p.sitesᶜ A) (x : On p.sitesᶜ X) (y : On p.sitesᶜ Y) (l : X ≤ A) (k : Y ≤ A) : dist (p.times A X) (p.times A Y) = p.ε * dist X Y := by
  rw [dist_eq_rk, dist_eq_rk, ← p.times_sup x y, ← p.times_inf x y l k, p.rk_times a (by in_class) (by order), p.rk_times a (by in_class) (by order)]; ring

variable [c.Spectral] [c.spectrum.Growth]

@[simps] def mul (d : Disjoint p.sites q.sites) : Spectator c :=
  have u : p.vars.IsUnion q.vars (p.vars.union q.vars (d.mono p.sub q.sub)) p.sites := Vars.isUnion _ p.sub (q.sub.trans d.subset_compl_left)
  have o {Q : L.Sub Unit} (h : On p.sites Q) : On q.sitesᶜ Q := On.compl h d.symm
  have s {Q} (h : p.vars.SubsheafClass Q) (o : On p.sites Q) : (p.vars.union q.vars (d.mono p.sub q.sub)).SubsheafClass (q.times p.hi Q) :=
    Class.sup _ (Class.inf _ (u.sh h o) (Class.pow _ (u.symm.sh q.sh_hi (On.compl q.on_hi d))))
      (Class.inf _ (u.sh p.sh_hi p.on_hi) (Class.pow _ (u.symm.sh q.sh_lo (On.compl q.on_lo d))))
  { vars := p.vars.union q.vars (d.mono p.sub q.sub)
    sites := p.sites ∪ q.sites
    lo := q.times p.hi p.lo
    hi := q.times p.hi p.hi
    countable := p.countable.union q.countable
    sub := (Vars.union_sites _).trans_subset (Set.union_subset_union p.sub q.sub)
    lt := (q.times_mono p.lt.le).lt_of_ne (dist_pos.1 (by
      rw [q.dist_times (o p.on_hi) (o p.on_lo) (o p.on_hi) p.lt.le le_rfl]; exact mul_pos q.pos (dist_pos.2 p.lt.ne)))
    on_lo := q.on_times Set.subset_union_right (On.inl p.on_hi) (On.inl p.on_lo)
    on_hi := q.on_times Set.subset_union_right (On.inl p.on_hi) (On.inl p.on_hi)
    sh_lo := s p.sh_lo p.on_lo
    sh_hi := s p.sh_hi p.on_hi
    le_ambient_pow := by simpa only [times_self, pow_unit, u.amb] using inf_le_inf p.le_ambient_pow q.le_ambient_pow }

variable {p q}

theorem mul_ε (d : Disjoint p.sites q.sites) : (p.mul q d).ε = p.ε * q.ε := by
  have o := On.compl p.on_hi d.symm
  rw [ε, mul_hi, mul_lo, q.rk_times o o le_rfl, q.rk_times o (On.compl p.on_lo d.symm) p.lt.le, ε.eq_def p]; ring

theorem times_times (d : Disjoint p.sites q.sites) (a : On q.sitesᶜ A) (y : On q.sitesᶜ Y) :
    q.times (A ⊓ p.hi.pow ι) (p.times A Y) = Y ⊓ p.hi.pow ι ⊓ q.hi.pow ι ⊔ A ⊓ p.lo.pow ι ⊓ q.hi.pow ι ⊔ A ⊓ p.hi.pow ι ⊓ q.lo.pow ι := by
  have := On.compl p.on_hi d.symm; have := On.compl p.on_lo d.symm
  rw [times, times, sup_inf_pow (q.indep_hi (by in_class)) (q.indep_hi (by in_class))]

theorem times_comm (d : Disjoint p.sites q.sites) (a : On p.sitesᶜ A) (a' : On q.sitesᶜ A) (y : On p.sitesᶜ Y) (y' : On q.sitesᶜ Y) :
    q.times (A ⊓ p.hi.pow ι) (p.times A Y) = p.times (A ⊓ q.hi.pow ι) (q.times A Y) := by rw [times_times d a' y', times_times d.symm a y]; ac_rfl

theorem mul_times (d : Disjoint p.sites q.sites) (a : On p.sitesᶜ A) (a' : On q.sitesᶜ A) (y : On q.sitesᶜ Y) :
    (p.mul q d).times A Y = q.times (A ⊓ p.hi.pow ι) (p.times A Y) := by
  have i {Q R : L.Sub Unit} (h : On p.sites Q) (k : On q.sites R) : Indep A (Q ⊓ R) :=
    (On.indep_compl (Class.inf _ (On.inl h) (On.inr k)) (Set.compl_union .. ▸ On.inter a a')).symm
  rw [times_times d a' y, times, mul_hi, mul_lo, times_self, times, pow_unit, pow_unit, inf_pow_sup (i p.on_lo q.on_hi) (i p.on_hi q.on_lo)]
  simp only [pow_inf]; ac_rfl

theorem exists_thresholds {a b δ : ℝ} (h : 0 ≤ a) (l : a ≤ b) (k : b ≤ 1) (pos : 0 < δ) :
    ∃ N : ℕ, ∃ s ⊆ Finset.range N, 0 < N ∧ N * (b - a - δ) ≤ s.card ∧ ∀ r ∈ s, binTail a N (r + 1) ≤ δ ∧ 1 - δ ≤ binTail b N (r + 1) := by
  obtain e | e := le_or_gt (b - a) δ
  · exact ⟨1, ∅, by simp, one_pos, by simpa using e, by simp⟩
  have t := tendsto_binTail_zero h (l.trans k) (show a < a + δ / 3 by linarith) (.of_forall fun j => Nat.le_ceil _)
  have t' := tendsto_binTail_one (h.trans l) k (show b - δ / 3 < b by linarith) (k := fun j => ⌈(b - δ / 3) * j⌉₊)
    (.of_forall fun j => (Nat.ceil_lt_add_one (mul_nonneg (by linarith) j.cast_nonneg)).le)
  obtain ⟨N, x, y, z, w⟩ := ((t.eventually_le_const pos).and <| (t'.eventually_const_le (sub_lt_self 1 pos)).and <|
    (eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop 3)).exists
  refine ⟨N, .Ico ⌈(a + δ / 3) * N⌉₊ ⌈(b - δ / 3) * N⌉₊, fun r m => Finset.mem_range.2 ((Finset.mem_Ico.1 m).2.trans_le
    (Nat.ceil_le.2 (mul_le_of_le_one_left N.cast_nonneg (by linarith)))), z, ?_, fun r m => ?_⟩
  · have : (⌈(b - δ / 3) * N⌉₊ : ℝ) ≤ (Finset.Ico ⌈(a + δ / 3) * N⌉₊ ⌈(b - δ / 3) * N⌉₊).card + ⌈(a + δ / 3) * N⌉₊ := by norm_cast; rw [Nat.card_Ico]; omega
    linarith [Nat.le_ceil ((b - δ / 3) * N), Nat.ceil_lt_add_one (show 0 ≤ (a + δ / 3) * N by positivity)]
  · rw [Finset.mem_Ico] at m
    exact ⟨(binTail_antitone h (l.trans k) N (by omega)).trans x, y.trans (binTail_antitone (h.trans l) k N m.2)⟩

theorem freeze {g : ℕ → Equiv.Perm Site} (k : Copies (S ∪ q.sites) p.sites g) (e : Disjoint S q.sites) (a : On S A) (t : On (S ∪ p.sites) T)
    (le : T ≤ A) (x : On (S ∪ q.sites) X) (lo : q.times A ⊥ ≤ X) (hi : X ≤ A ⊓ q.hi.pow ι) {η : ℝ}
    (h : dist (q.times (A ⊓ p.hi.pow ι) T) (p.times (A ⊓ q.hi.pow ι) X) < p.ε * η) :
    ∃ N r, r < N ∧ dist (q.times A (sorted (fun i => perm (g i) T) N (r + 1))) X < η := by
  set d := dist (q.times (A ⊓ p.hi.pow ι) T) (p.times (A ⊓ q.hi.pow ι) X)
  have z : 0 < η := pos_of_mul_pos_right (dist_nonneg.trans_lt h) p.pos.le
  obtain ⟨δ, pos, e₁, e₂⟩ := exists_pos ((eventually_mul_le (2 * Nat.card ι) z).and (eventually_mul_le (η + 2 * Nat.card ι * p.ε + 1) (sub_pos.2 h)))
  obtain ⟨N, s, sub, n, card, good⟩ := exists_thresholds (rk_nonneg p.lo) (rk_mono p.lt.le) (rk_le_one _) pos
  have o₁ : On (S ∪ q.sites) A := On.inl a
  have o₂ : On (S ∪ q.sites) q.lo := On.inr q.on_lo
  have o₃ : On (S ∪ q.sites) q.hi := On.inr q.on_hi
  let I (i) := perm (g i) (q.times A ⊥ ⊔ p.times (A ⊓ q.hi.pow ι) X)
  have eI (i) : I i = A ⊓ q.lo.pow ι ⊔ (X ⊓ (perm (g i) p.hi).pow ι ⊔ A ⊓ q.hi.pow ι ⊓ (perm (g i) p.lo).pow ι) := by
    simp [I, times, On.fixed o₁ (k.fix i), On.fixed o₂ (k.fix i), On.fixed o₃ (k.fix i), On.fixed x (k.fix i)]
  have near (i) : dist (q.times A (perm (g i) T)) (I i) ≤ d := by
    have : q.times A (perm (g i) T) = perm (g i) (q.times A ⊥ ⊔ q.times (A ⊓ p.hi.pow ι) T) := by
      simp only [times, Hom.map_sup, Hom.map_inf, Lax.map_pow, Lax.map_bot, On.fixed o₁ (k.fix i), On.fixed o₂ (k.fix i), On.fixed o₃ (k.fix i)]; order
    grw [this, Emb.dist_eq, dist_sup_sup, dist_self, zero_add]
  by_contra! far
  have each (r) (m : r ∈ s) : η - 2 * Nat.card ι * δ ≤ dist (sorted (fun i => q.times A (perm (g i) T)) N (r + 1)) (sorted I N (r + 1)) := by
    have l := Finset.mem_range.1 (sub m)
    have f := far N r l
    rw [(sorted_rel' (fun X Y : L.Sub ι => q.times A X = Y ∧ On q.sitesᶜ X ∧ X ≤ A)
      (fun a b => ⟨by rw [q.times_sup a.2.1 b.2.1, a.1, b.1], Class.sup _ a.2.1 b.2.1, sup_le a.2.2 b.2.2⟩)
      (fun a b => ⟨by rw [q.times_inf a.2.1 b.2.1 a.2.2 b.2.2, a.1, b.1], Class.inf _ a.2.1 b.2.1, inf_le_left.trans a.2.2⟩)
      (fun i _ => ⟨rfl, On.compl (On.copy t fun s m => k.fix i s (.inl m)) (e.symm.union_right ((k.shared i).mono_left Set.subset_union_right)),
        ((perm _).mono le).trans (On.fixed o₁ (k.fix i)).le⟩) r.succ_pos l).1] at f
    have up : exc (sorted I N (r + 1)) X ≤ Nat.card ι * δ := by
      grw [sorted_mono (Y := fun i => X ⊔ (perm (g i) p.lo).pow ι) fun i _ => by rw [eI]; rw [times_bot] at lo; order,
        sorted_sup_pow (fun i _ => k.indep_shared x p.on_lo i) l, excess_sup_le₂, excess_self₃, zero_add, excess_le_rk₂, rk_pow, k.rk_sorted p.on_lo, (good r m).1]
    have down : exc X (sorted I N (r + 1)) ≤ Nat.card ι * δ := by
      refine (excess_mono₃ le_rfl (sorted_mono (X := fun i => X ⊓ (perm (g i) p.hi).pow ι) (fun i _ => by rw [eI]; order) _)).trans ?_
      grw [sorted_inf_pow (fun i _ => k.indep_shared x p.on_hi i) r.succ_pos, excess_inf_le₂, excess_self₃, zero_add, excess_mono₃ le_top le_rfl, excess_of_ge₂ le_top,
        rk_top, rk_pow, k.rk_sorted p.on_hi, ← (good r m).2]; linarith
    grw [dist_triangle _ (sorted I N (r + 1)) X, dist_eq_excess_add_excess _ X] at f; linarith
  have total := ((Finset.card_nsmul_le_sum _ _ _ each).trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => dist_nonneg)).trans
    ((sum_dist_sorted_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => near i))
  simp only [nsmul_eq_mul, Finset.card_range] at total
  have := le_of_mul_le_mul_left ((mul_assoc ..).ge.trans ((mul_le_mul_of_nonneg_right card (sub_nonneg.2 e₁)).trans total)) (Nat.cast_pos.2 n)
  unfold ε at e₂; linarith [show 0 ≤ Nat.card ι * δ * δ by positivity]

end Spectator
end GaussianFoundations.Points.Construction.Peel
