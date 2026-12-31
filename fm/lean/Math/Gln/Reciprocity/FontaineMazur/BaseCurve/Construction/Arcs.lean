import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.CompactSupportReduction
import Gln.Reciprocity.FontaineMazur.BaseCurve.Defs02

noncomputable section

open Real Filter Topology MetricLattice

namespace FontaineMazurTheory.BaseCurve

open Weil FirstCurve Bundle.Sub

variable {Λ : DepthSpace} {E : Bundle Λ} {S : (ℝ → ℝ) → E.Sub} {L D D' G M : ℝ → ℝ} {ϖ : Λ} {a b w h δ : ℝ} {p : ℕ}
  {j k m : ℤ}

def foldCap (p : ℕ) : ℝ := 1 / (3 * log p)

theorem foldCap_pos (hp : p.Prime) : 0 < foldCap p := by have := log_prime_pos hp; unfold foldCap; positivity

theorem foldCap_le (hp : p.Prime) : foldCap p ≤ 1 / 2 := by
  have : log 2 ≤ log p := log_le_log two_pos (by exact_mod_cast hp.two_le)
  exact one_div_le_one_div_of_le two_pos (by linarith [log_two_gt_d9])

theorem smul_block_le (h0 : 0 ≤ w) (a b u : ℝ) : (w • block a b) u ≤ w := by
  rw [Pi.smul_apply, block_apply]; split_ifs <;> simp [h0]

theorem isLowStep_block (h0 : 0 ≤ w) (le : w ≤ 1 / 2) (a b : ℝ) : IsLowStep (w • block a b) :=
  ⟨(IsStep.block a b).smul w, smul_nonneg h0 (block_nonneg a b), fun u => (smul_block_le h0 a b u).trans le⟩

theorem isDivisor_of_isLowStep (h : IsLowStep D) : IsDivisor D := .of_regular h.isStep.regular h.nonneg

inductive OnArc (p : ℕ) (a b : ℝ) : ℝ → (ℝ → ℝ) → Prop
  | zero : OnArc p a b 0 0
  | add {w : ℝ} {L : ℝ → ℝ} (h : OnArc p a b w L) {s : ℝ} (h0 : 0 ≤ s) (i : ℤ) : OnArc p a b (w + s) (L + s • cell p a b i)

namespace OnArc

theorem add_sum (hL : OnArc p a b w L) {I : Finset ℤ} {s : ℤ → ℝ} (h0 : ∀ x ∈ I, 0 ≤ s x) (i : ℤ → ℤ) :
    OnArc p a b (w + ∑ x ∈ I, s x) (L + ∑ x ∈ I, s x • cell p a b (i x)) := by
  induction I using Finset.induction generalizing w L with
  | empty => simpa
  | insert x I new ih =>
    rw [Finset.forall_mem_insert] at h0
    simpa only [Finset.sum_insert new, add_assoc] using ih (hL.add h0.1 (i x)) h0.2

theorem isLowStep (hL : OnArc p a b w L) (le : w ≤ 1 / 2) : IsLowStep L := by
  suffices IsStep L ∧ 0 ≤ L ∧ ∀ u, L u ≤ w from ⟨this.1, this.2.1, fun u => (this.2.2 u).trans le⟩
  clear le
  induction hL with
  | zero => exact ⟨.zero, le_rfl, fun _ => le_rfl⟩
  | add _ h0 i ih => exact ⟨ih.1.add ((IsStep.block _ _).smul _),
      add_nonneg ih.2.1 (smul_nonneg h0 (block_nonneg _ _)), fun u => add_le_add (ih.2.2 u) (smul_block_le h0 _ _ u)⟩

theorem exists_sum (hL : OnArc p a b w L) :
    ∃ (I : Finset ℤ) (d : ℤ → ℝ), 0 ≤ d ∧ w = ∑ j ∈ I, d j ∧ L = ∑ j ∈ I, d j • cell p a b j := by
  obtain ⟨d, h⟩ : ∃ d : ℤ →₀ ℝ, 0 ≤ d ∧ w = d.sum (fun _ x => x) ∧ L = d.sum fun j x => x • cell p a b j := by
    induction hL with
    | zero => exact ⟨0, by simp⟩
    | @add _ _ _ s h0 i ih =>
      obtain ⟨d, hd, rfl, rfl⟩ := ih
      exact ⟨d + .single i s, add_nonneg hd (by simpa), by simp [Finsupp.sum_add_index', add_smul]⟩
  exact ⟨d.support, d, h⟩

end OnArc

open Classical in
def arcPart (h : ℝ) (m : ℤ) (s : Set ℤ) (G : ℝ → ℝ) (u : ℝ) : ℝ := if (⌈u / h⌉ - 1) % m ∈ s then G u else 0

theorem arcPart_le (h0 : 0 ≤ G) {s : Set ℤ} : arcPart h m s G ≤ G := fun u => by
  unfold arcPart; split_ifs; exacts [le_rfl, h0 u]

theorem arcPart_add (s : Set ℤ) : arcPart h m s (L + D) = arcPart h m s L + arcPart h m s D := by
  ext u; simp only [arcPart, Pi.add_apply]; split_ifs <;> simp

theorem arcs_pos (hp : p.Prime) (pos : 0 < h) (hm : m * h = log p) : 0 < m := by
  exact_mod_cast pos_of_mul_pos_left (hm ▸ log_prime_pos hp) pos.le

theorem ceil_right_end (pos : 0 < h) (k : ℤ) : ⌈(k + 1) * h / h⌉ = k + 1 := by simp [pos.ne']

namespace IsGridDivisor

variable (hG : IsGridDivisor h G)

include hG

theorem part (m : ℤ) (s : Set ℤ) : IsGridDivisor h (arcPart h m s G) :=
  hG.of_le (fun u => by unfold arcPart; split_ifs; exacts [hG.nonneg u, le_rfl]) (arcPart_le hG.nonneg)
    fun u v e => by rw [arcPart, arcPart, e, hG.eq u v e]

theorem le_half (hp : p.Prime) (thin : ∀ u, fold p G u < foldCap p) : G ≤ fun _ => 1 / 2 := fun u =>
  (le_fold hG.regular hG.nonneg hp.two_le u).trans ((thin u).le.trans (foldCap_le hp))

theorem eventually_part_eq (hp : p.Prime) (hm : m * h = log p) (hk : k ∈ Set.Ico 0 m) : ∀ᶠ I : Finset ℤ in atTop,
    arcPart h m {k} G = ∑ x ∈ I, G ((k + 1) * h + x * log p) • cell p (k * h) ((k + 1) * h) x := by
  obtain ⟨s, zero⟩ := exists_finset_fold hG.hasCompactSupport hp.two_le ((k + 1) * h) ((k + 1) * h)
  filter_upwards [eventually_ge_atTop s] with I le
  ext u
  have cell_eq (x : ℤ) : cell p (k * h) ((k + 1) * h) x u = if ⌈u / h⌉ = k + 1 + x * m then 1 else 0 := by
    refine (block_apply ..).trans (if_congr ?_ rfl rfl)
    rw [ceil_div_eq_iff hG.pos, ← hm]; push_cast; ring_nf
  simp only [arcPart, Finset.sum_apply, Pi.smul_apply, cell_eq, Set.mem_singleton_iff]
  split_ifs with mod
  · obtain ⟨x, hx⟩ : ∃ x, ⌈u / h⌉ = k + 1 + x * m :=
      ⟨(⌈u / h⌉ - 1) / m, by linarith [Int.emod_add_ediv_mul (⌈u / h⌉ - 1) m]⟩
    rw [hG.eq u ((k + 1) * h + x * log p) (by rw [ceil_add_period hG.pos hm, ceil_right_end hG.pos, hx])]
    simpa [hx, (arcs_pos hp hG.pos hm).ne'] using fun out : x ∉ I => zero _ ⟨le_rfl, le_rfl⟩ x fun mem => out (le mem)
  · refine (Finset.sum_eq_zero fun x _ => ?_).symm
    rw [if_neg fun e => mod (by
      rw [e, show k + 1 + x * m - 1 = k + x * m by ring, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hk.1 hk.2]),
      smul_zero]

theorem sum_cell_le (hp : p.Prime) (hm : m * h = log p) (hk : k ∈ Set.Ico 0 m) (I : Finset ℤ) :
    ∑ x ∈ I, G ((k + 1) * h + x * log p) • cell p (k * h) ((k + 1) * h) x ≤ G := by
  obtain ⟨J, eq, le⟩ := ((hG.eventually_part_eq hp hm hk).and (eventually_ge_atTop I)).exists
  exact (Finset.sum_le_sum_of_subset_of_nonneg le fun _ _ _ =>
    smul_nonneg (hG.isDivisor.apply_nonneg _) (block_nonneg _ _)).trans (eq.ge.trans (arcPart_le hG.nonneg))

end IsGridDivisor

theorem Dominates.left_end (dom : Dominates (j * log p) δ D D') (hD : IsGridDivisor h D) (hD' : IsGridDivisor h D')
    (hm : m * h = log p) {x : ℤ} (pos : 0 < D' ((k + 1) * h + x * log p)) :
    δ ≤ (D ((k + 1) * h + (x + j : ℤ) * log p) - D' ((k + 1) * h + x * log p)) *
      min (exp (k * h + x * log p)) (exp (k * h + (x + j : ℤ) * log p)) := by
  have cont : Continuous fun u => min (exp (u + x * log p)) (exp (u + (x + j : ℤ) * log p)) := by fun_prop
  refine ge_of_tendsto (x := 𝓝[>] (k * h)) (cont.continuousWithinAt.tendsto.const_mul _) ?_
  filter_upwards [Ioc_mem_nhdsGT (show k * h < (k + 1) * h by linarith [hD.pos])] with u hu
  have e : ⌈(k + 1) * h / h⌉ = ⌈u / h⌉ := by
    rw [ceil_right_end hD.pos, eq_comm, ceil_div_eq_iff hD.pos]; simpa using hu
  rw [hD'.eq_shift hm e] at pos ⊢
  rw [hD.eq_shift hm e, ← div_le_iff₀ (by positivity), le_sub_iff_add_le', Int.cast_add, add_mul, ← add_assoc]
  exact dom _ pos

structure OnCells (ϖ : Λ) (p : ℕ) (S : (ℝ → ℝ) → E.Sub) : Prop where
  prime : p.Prime
  nonneg : 0 ≤ ϖ
  dim_eq : E.dim = 1
  roch : RochBelow S fun _ => 1 / 2
  move : ∀ {a b w s s' δ : ℝ} {L} {i i' : ℤ}, a < b → b ≤ a + 1 / 2 → OnArc p a b w L → 0 ≤ s' → 0 < δ →
    δ ≤ (s - s') * min (exp (a + i' * log p)) (exp (a + i * log p)) → w + s ≤ foldCap p →
    (S (L + s • cell p a b i)).red (δ • ϖ) ≤ (S (L + s' • cell p a b i')).red (δ • ϖ)
  period : ∀ {b δ : ℝ}, 0 < b → b < log p → 0 < δ →
    contact (δ • ϖ) (S (foldCap p • block 0 b)) (S (foldCap p • block b (log p))) = 0

namespace OnCells

variable (hS : OnCells ϖ p S)

include hS

theorem move_sum (lt : a < b) (short : b ≤ a + 1 / 2) (hδ : 0 < δ) (hL : OnArc p a b w L) {I : Finset ℤ}
    {s s' : ℤ → ℝ} (i : ℤ → ℤ) (h0 : ∀ x, 0 ≤ s' x)
    (deep : ∀ x ∈ I, δ ≤ (s x - s' x) * min (exp (a + x * log p)) (exp (a + i x * log p)))
    (thin : w + ∑ x ∈ I, s x ≤ foldCap p) :
    (S (L + ∑ x ∈ I, s x • cell p a b (i x))).red (δ • ϖ) ≤ (S (L + ∑ x ∈ I, s' x • cell p a b x)).red (δ • ϖ) := by
  have le (x : ℤ) (mem : x ∈ I) : s' x ≤ s x :=
    (sub_pos.1 (pos_of_mul_pos_left (hδ.trans_le (deep x mem)) (by positivity))).le
  induction I using Finset.induction generalizing w L with
  | empty => simp
  | insert x I new ih =>
    rw [Finset.forall_mem_insert] at deep le
    simp only [Finset.sum_insert new, ← add_assoc] at thin ⊢
    refine le_trans ?_ (ih (hL.add (h0 x) x) deep.2 (by linarith [le.1]) le.2)
    rw [add_right_comm L, add_right_comm L (s' x • _)]
    exact hS.move lt short (hL.add_sum (fun y mem => (h0 y).trans (le.2 y mem)) i) (h0 x) hδ deep.1 (by linarith)

theorem block_anti {a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    S (foldCap p • block a' b') ≤ S (foldCap p • block a b) :=
  have low := isLowStep_block (foldCap_pos hS.prime).le (foldCap_le hS.prime)
  hS.roch.anti (isDivisor_of_isLowStep (low _ _)) (isDivisor_of_isLowStep (low _ _))
    (smul_le_smul_of_nonneg_left (block_mono ha hb) (foldCap_pos hS.prime).le) (low _ _).le

theorem red_inf {X Y : E.Sub} {η : ℝ} (pos : 0 < b) (lt : b < log p) (hη : 0 < η) (hδ : 0 ≤ δ)
    (hX : (S (foldCap p • block 0 b)).red (η • ϖ) ≤ X.red (η • ϖ))
    (hY : (S (foldCap p • block b (log p))).red (η • ϖ) ≤ Y.red (η • ϖ)) :
    (X ⊓ Y).red (δ • ϖ) = X.red (δ • ϖ) ⊓ Y.red (δ • ϖ) := by
  have low := isLowStep_block (foldCap_pos hS.prime).le (foldCap_le hS.prime)
  have η0 := smul_nonneg hη.le hS.nonneg
  have δ0 := smul_nonneg hδ hS.nonneg
  have top := hS.roch.sup_of_disjoint .zero (isDivisor_of_isLowStep (low 0 b)) (isDivisor_of_isLowStep (low b (log p)))
    fun u => by simp only [Pi.smul_apply, block_apply, smul_eq_mul]; grind
  simp only [zero_add, ← smul_add, block_add_block pos.le lt.le, hS.roch.map_zero fun _ => one_half_pos.le] at top
  replace top := top (low _ _).le <| by
    have := pos.trans lt
    rw [deg_smul, deg_block this.le, hS.dim_eq, foldCap, sub_zero]; field_simp; norm_num
  refine (contact_eq_zero_iff_inf δ0).1 <| contact_eq_zero_of_le_smul (a := δ / η) η0 δ0
    (by rw [smul_smul, div_mul_cancel₀ _ hη.ne']) <| (contact_eq_zero_iff_sup η0).2 <|
    le_antisymm ((red_mono le_top _).trans ?_) (sup_le (red_mono le_sup_left _) (red_mono le_sup_right _))
  rw [← top, (contact_eq_zero_iff_sup η0).1 (hS.period pos lt hη)]
  exact sup_le_sup hX hY

section Grid

variable (hm : m * h = log p) (short : h ≤ 1 / 2)

include hm short

theorem eventually_red_le_part (hG : IsGridDivisor h G) (thin : ∀ u, fold p G u < foldCap p) (hk : k ∈ Set.Ico 0 m) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      (S (foldCap p • block (k * h) ((k + 1) * h))).red (η • ϖ) ≤ (S (arcPart h m {k} G)).red (η • ϖ) := by
  obtain ⟨I, eq, le⟩ := ((hG.eventually_part_eq hS.prime hm hk).and (eventually_ge_atTop {0})).exists
  have card : (0 : ℝ) < I.card := by exact_mod_cast ((Finset.singleton_nonempty _).mono le).card_pos
  obtain ⟨ε, pos, sum⟩ : ∃ ε > 0, ∑ x ∈ I, (G ((k + 1) * h + x * log p) + ε) = foldCap p :=
    ⟨_, div_pos (sub_pos.2 ((sum_le_fold hG.regular hG.nonneg hS.prime.two_le I ((k + 1) * h)).trans_lt (thin _))) card,
      by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ card.ne', add_sub_cancel]⟩
  have deep : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x ∈ I, η ≤ ε * min (exp (k * h + x * log p)) (exp (k * h)) :=
    I.eventually_all.2 fun x _ => nhdsWithin_le_nhds (eventually_le_nhds (by positivity))
  filter_upwards [deep, self_mem_nhdsWithin] with η deep hη
  have := hS.move_sum (a := k * h) (b := (k + 1) * h) (by linarith [hG.pos]) (by linarith) hη .zero (fun _ => 0)
    (s' := fun x => G ((k + 1) * h + x * log p)) (fun _ => hG.isDivisor.apply_nonneg _) (by simpa using deep)
    ((zero_add _).trans sum).le
  rw [← eq, ← Finset.sum_smul, sum] at this
  simpa [cell] using this

theorem le_red_of_parts (hG : IsGridDivisor h G) (thin : ∀ u, fold p G u < foldCap p) (hδ : 0 ≤ δ) {Y : E.Lat}
    (le : ∀ k ∈ Set.Ico 0 m, Y ≤ (S (arcPart h m {k} G)).red (δ • ϖ)) : Y ≤ (S G).red (δ • ϖ) := by
  have pos := arcs_pos hS.prime hG.pos hm
  have h0 := hG.pos
  have half (s : Set ℤ) : arcPart h m s G ≤ fun _ => 1 / 2 := (arcPart_le hG.nonneg).trans (hG.le_half hS.prime thin)
  suffices ∀ k, 1 ≤ k → k ≤ m → Y ≤ (S (arcPart h m (Set.Ico 0 k) G)).red (δ • ϖ) ∧ ∀ᶠ η : ℝ in 𝓝[>] 0,
      (S (foldCap p • block 0 (k * h))).red (η • ϖ) ≤ (S (arcPart h m (Set.Ico 0 k) G)).red (η • ϖ) by
    have eq : arcPart h m (Set.Ico 0 m) G = G :=
      funext fun u => if_pos ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
    simpa only [eq] using (this m pos le_rfl).1
  intro k hk
  induction k, hk using Int.leInduction with
  | base =>
    rw [show Set.Ico (0 : ℤ) 1 = {0} by grind]
    exact fun _ => ⟨le 0 ⟨le_rfl, pos⟩, by simpa using hS.eventually_red_le_part hm short hG thin ⟨le_rfl, pos⟩⟩
  | succ k hk ih =>
    intro lt
    obtain ⟨ih, before⟩ := ih (by omega)
    have mem : k ∈ Set.Ico 0 m := ⟨by omega, lt⟩
    have last := hS.eventually_red_le_part hm short hG thin mem
    have left : 0 < k * h := mul_pos (Int.cast_pos.2 hk) h0
    have right : (k + 1) * h ≤ log p := hm ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast lt) h0.le
    have split {δ : ℝ} (hδ : 0 ≤ δ) : (S (arcPart h m (Set.Ico 0 (k + 1)) G)).red (δ • ϖ) =
        (S (arcPart h m (Set.Ico 0 k) G)).red (δ • ϖ) ⊓ (S (arcPart h m {k} G)).red (δ • ϖ) := by
      obtain ⟨η, ⟨h₁, h₂⟩, hη⟩ := ((before.and last).and self_mem_nhdsWithin).exists
      rw [← hS.red_inf left (by linarith) hη hδ h₁ ((red_mono (hS.block_anti le_rfl right) _).trans h₂),
        ← hS.roch.map_sup (hG.part _ _).isDivisor (hG.part _ _).isDivisor (half _) (half _)]
      congr 2 with u
      have := hG.isDivisor.apply_nonneg u
      simp only [arcPart, Pi.sup_apply]
      generalize (⌈u / h⌉ - 1) % m = z
      split_ifs <;> simp only [Set.mem_Ico, Set.mem_singleton_iff] at * <;> first | omega | simp [this]
    refine ⟨split hδ ▸ le_inf ih (le k mem), ?_⟩
    filter_upwards [before, last, self_mem_nhdsWithin] with η h₁ h₂ hη
    rw [split (le_of_lt hη), Int.cast_add, Int.cast_one]
    exact le_inf ((red_mono (hS.block_anti le_rfl (by linarith)) _).trans h₁)
      ((red_mono (hS.block_anti left.le le_rfl) _).trans h₂)

variable (hL : IsGridDivisor h L) (hD : IsGridDivisor h D) (hD' : IsGridDivisor h D') (hδ : 0 < δ)

include hL hD hD' hδ

theorem fermat_grid (thin : ∀ u, fold p (L + D) u < foldCap p) (thin' : ∀ u, fold p (L + D') u < foldCap p)
    (dom : Dominates (j * log p) δ D D') : (S (L + D)).red (δ • ϖ) ≤ (S (L + D')).red (δ • ϖ) := by
  have hp := hS.prime
  refine hS.le_red_of_parts hm short (hL.add hD') thin' hδ.le fun k hk => ?_
  obtain ⟨I, eq, eq'⟩ := ((hL.eventually_part_eq hp hm hk).and (hD'.eventually_part_eq hp hm hk)).exists
  set b := (k + 1) * h
  let J := I.filter fun x : ℤ => 0 < D' (b + x * log p)
  have arc : OnArc p (k * h) b (∑ x ∈ I, L (b + x * log p)) (arcPart h m {k} L) := by
    simpa [eq] using (OnArc.zero (p := p) (a := k * h) (b := b)).add_sum (I := I)
      (fun x _ => hL.isDivisor.apply_nonneg (b + x * log p)) id
  have mass : ∑ x ∈ I, L (b + x * log p) + ∑ x ∈ J, D (b + (x + j : ℤ) * log p) ≤ foldCap p := by
    refine le_trans ?_ (thin b).le
    rw [fold_add hL.regular hD.regular hp.two_le]
    exact add_le_add (sum_le_fold hL.regular hL.nonneg hp.two_le I b)
      (by simpa using sum_le_fold hD.regular hD.nonneg hp.two_le (J.map (addRightEmbedding j)) b)
  rw [arcPart_add, eq', ← Finset.sum_filter_of_ne (p := fun x : ℤ => 0 < D' (b + x * log p))
    fun x _ ne => (hD'.isDivisor.apply_nonneg _).lt_of_ne' (left_ne_zero_of_smul ne)]
  refine (red_mono ?_ _).trans (hS.move_sum (by linarith [hL.pos]) (by linarith) hδ arc (· + j)
    (fun _ => hD'.isDivisor.apply_nonneg _) (fun x mem => dom.left_end hD hD' hm (Finset.mem_filter.1 mem).2) mass)
  refine hS.roch.anti (isDivisor_of_isLowStep <| (arc.add_sum (fun _ _ => hD.isDivisor.apply_nonneg _) _).isLowStep
    (mass.trans (foldCap_le hp))) (hL.add hD).isDivisor (add_le_add (arcPart_le hL.nonneg) ?_)
    ((hL.add hD).le_half hp thin)
  exact (Finset.sum_map ..).ge.trans (hD.sum_cell_le hp hm hk (J.map (addRightEmbedding j)))

theorem unramified_grid (thin : ∀ u, fold p (L + D + D') u < foldCap p) (apart : Apart p D D') :
    contact (δ • ϖ) (S (L + D)) (S (L + D')) = 0 := by
  have hG := (hL.add hD).add hD'
  have half := hG.le_half hS.prime thin
  refine (contact_eq_zero_iff_inf (smul_nonneg hδ.le hS.nonneg)).2 <|
    (le_inf (red_mono inf_le_left _) (red_mono inf_le_right _)).antisymm ?_
  rw [hS.roch.inf_of_disjoint hL.isDivisor hD.isDivisor hD'.isDivisor apart.disjoint half]
  refine hS.le_red_of_parts hm short hG thin hδ.le fun k hk => ?_
  have side {A B} (hA : IsGridDivisor h A) (hB : IsGridDivisor h B) (sum : L + D + D' = A + B)
      (zero : ∀ x : ℤ, B ((k + 1) * h + x * log p) = 0) : S A ≤ S (arcPart h m {k} (L + D + D')) := by
    obtain ⟨I, eq⟩ := (hB.eventually_part_eq hS.prime hm hk).exists
    refine hS.roch.anti (hG.part _ _).isDivisor hA.isDivisor ?_ (hB.isDivisor.le_add_right.trans (sum ▸ half))
    simpa [sum, arcPart_add, eq, zero] using arcPart_le hA.nonneg
  by_cases! zero : ∀ x : ℤ, D ((k + 1) * h + x * log p) = 0
  · exact inf_le_of_right_le (red_mono (side (hL.add hD') hD (add_right_comm ..) zero) _)
  · obtain ⟨x, ne⟩ := zero
    refine inf_le_of_left_le (red_mono (side (hL.add hD) hD' rfl fun y => ?_) _)
    convert (apart _ (y - x)).resolve_left ne using 2; push_cast; ring

end Grid

theorem below (hM : Regular M) (thin : ∀ u, 3 * fold p M u < foldCap p) (half : ∀ u, 2 * M u ≤ 1 / 2) :
    FermatBelow ϖ p S M ∧ UnramifiedBelow ϖ p S M := by
  have hp := hS.prime
  have lim {A B L D} (hA : GridLimit p M A L) (hB : GridLimit p M B D) (le : L ≤ M) (le' : D ≤ M) :=
    (hA.mean.add hB.mean).tendsto_sub hS.roch
      (fun n u => show A n u + B n u ≤ 1 / 2 by linarith [hA.le n u, hB.le n u, half u])
      fun u => show L u + D u ≤ 1 / 2 by linarith [le u, le' u, half u]
  have folds {A B C L D D'} (hA : GridLimit p M A L) (hB : GridLimit p M B D) (hC : GridLimit p M C D') (n : ℕ)
      (u : ℝ) : fold p (A n + B n) u < foldCap p ∧ fold p (A n + B n + C n) u < foldCap p := by
    have le {A L} (hA : GridLimit p M A L) := fold_mono (hA.grid n).regular hM (hA.le n) hp.two_le u
    rw [fold_add ((hA.grid n).add (hB.grid n)).regular (hC.grid n).regular hp.two_le,
      fold_add (hA.grid n).regular (hB.grid n).regular hp.two_le]
    constructor <;> linarith [le hA, le hB, le hC, thin u, fold_nonneg (hC.grid n).nonneg p u]
  have short := (tendsto_mesh p).eventually_le_const one_half_pos
  constructor
  · intro L D D' j δ hL hD hD' le le' _ hδ dom
    have l := hD.le_add_right.trans le
    have d := hL.le_add_left.trans le
    have d' := hL.le_add_left.trans le'
    obtain ⟨A, hA⟩ := hL.exists_gridLimit hp hM l
    obtain ⟨B, hB⟩ := hD.exists_gridLimit hp hM d
    obtain ⟨C, hC⟩ := hD'.exists_gridLimit hp hM d'
    obtain ⟨C, hC, dom⟩ := hB.exists_dominates hC hp hδ.le dom
    exact red_le_of_tendsto (lim hA hB l d) (lim hA hC l d') <| short.mono fun n short =>
      hS.fermat_grid (mul_mesh p n) short (hA.grid n) (hB.grid n) (hC.grid n) hδ (fun u => (folds hA hB hC n u).1)
        (fun u => (folds hA hC hB n u).1) (dom n)
  · intro L D D' δ hL hD hD' le hδ apart
    have l := hD.le_add_right.trans (hD'.le_add_right.trans le)
    have d := hL.le_add_left.trans (hD'.le_add_right.trans le)
    have d' := (hL.add hD).le_add_left.trans le
    obtain ⟨A, hA⟩ := hL.exists_gridLimit hp hM l
    obtain ⟨B, hB⟩ := hD.exists_gridLimit hp hM d
    obtain ⟨C, hC⟩ := hD'.exists_gridLimit hp hM d'
    obtain ⟨B, C, hB, hC, apart⟩ := hB.exists_apart hC hp apart
    exact contact_eq_zero_of_tendsto (lim hA hB l d) (lim hA hC l d') <| short.mono fun n short =>
      hS.unramified_grid (mul_mesh p n) short (hA.grid n) (hB.grid n) (hC.grid n) hδ
        (fun u => (folds hA hB hC n u).2) (apart n)

end OnCells

end FontaineMazurTheory.BaseCurve
