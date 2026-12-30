import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.ConstantOnClosedOrbits
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Equation

namespace FormsAsCovers.Graph.Base
open GaussianFoundations GaussianFoundations.Crossings Rules Lin.Sub Places Graphs MeasureTheory Filter Topology Set Powers.Bands
open Real (exp log)
open GaussianFoundations.Motives.GaloisCurveConstruction (Divisible)
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {P f g φ χ α : Z → ℝ} {p : Nat.Primes} {v : L.Place} {a w : ℝ}

structure IsBump (f : Z → ℝ) : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f

def seen (z u : Z) (f : Z → ℝ) (y : Z) : ℝ := Z.exp u / Z.exp y * f (u * y⁻¹ * z⁻¹)

namespace IsBump
variable (b : IsBump f)
include b

theorem sub (k : IsBump g) : IsBump (f - g) := ⟨b.1.sub k.1, b.2.sub k.2⟩
theorem abs : IsBump fun z => |f z| := ⟨b.1.abs, b.2.abs⟩
theorem integrable : Integrable f := b.1.integrable_of_hasCompactSupport b.2

theorem flip (z u : Z) : IsBump fun y => f (u * y⁻¹ * z) :=
  ⟨b.1.comp (by fun_prop), b.2.comp_homeomorph (((Homeomorph.inv Z).trans (.mulLeft u)).trans (.mulRight z))⟩

theorem seen (z u : Z) : IsBump (seen z u f) :=
  ⟨(continuous_const.div Z.continuous_exp fun _ => (Z.exp_pos _).ne').mul (b.flip _ u).1, (b.flip _ u).2.mul_left⟩

theorem exists_le : ∃ r, ∀ y, f y ≠ 0 → |Z.pos y| ≤ r :=
  (b.2.exists_bound_of_continuousOn Z.continuous_pos.continuousOn).imp fun _ h _ z => h _ (subset_tsupport _ z)

theorem exists_primes : ∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ y, Z.pos y = log p → f y = 0 := by
  obtain ⟨r, h⟩ := b.exists_le
  refine ⟨(eventually_cofinite.1 (Integers.tendsto_log_prime.eventually_gt_atTop r)).toFinset, fun p m y e => by_contra fun z => m ?_⟩
  rw [Finite.mem_toFinset, mem_ofPred_eq, ← e]; exact (le_of_abs_le (h y z)).not_gt

theorem eventually_large {Q : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, Q p) (z) :
    ∀ᶠ u in comap Z.pos atTop, ∀ (p : Nat.Primes) y, Z.pos y = log p → Base.seen z u f y ≠ 0 → Q p := by
  obtain ⟨r, k⟩ := b.exists_le
  filter_upwards [(eventually_cofinite.1 h).eventually_all.2 fun p _ => tendsto_comap.eventually_gt_atTop (log (p : Nat.Primes) + r + Z.pos z)] with u l p y e n
  by_contra q
  have := le_of_abs_le (k _ (right_ne_zero_of_mul n)); simp at this; linarith [l p q]

end IsBump

variable (c) in
def node (p : Nat.Primes) (P : Z → ℝ) (v : L.Place) : ℝ := ∫ y in level Z (log p), P y ∂c.κ v

variable (c) in
def nodes (P : Z → ℝ) (v : L.Place) : ℝ := ∑' p, node c p P v

theorem node_eq (h : c.IsLocal v (c.κ v)) (e : ∀ y ∈ c.stab v, Z.pos y = log p → P y = a) : node c p P v = a * (log p * c.ord p v) := by
  rw [node, setIntegral_congr_ae (measurableSet_level _) (h.ae_mem.mono e), setIntegral_const, log_mul_ord, smul_eq_mul, mul_comm]

theorem abs_node_le (e : ∀ y, Z.pos y = log p → |P y| ≤ a) (v) : |node c p P v| ≤ a * (log p * c.ord p v) :=
  log_mul_ord c p v ▸ norm_setIntegral_le_of_norm_le_const (f := P) ((c.radon_κ v).level (log_pos p).ne').lt_top e

theorem nodes_eq {S : Finset Nat.Primes} (h : ∀ p ∉ S, ∀ y, Z.pos y = log p → P y = 0) (v) : nodes c P v = ∑ p ∈ S, node c p P v :=
  tsum_eq_sum fun p m => setIntegral_eq_zero_of_forall_eq_zero (h p m)

theorem nodes_nonneg (n : 0 ≤ P) (v) : 0 ≤ nodes c P v := tsum_nonneg fun _ => integral_nonneg n

theorem IsBump.integrableOn (b : IsBump f) (p : Nat.Primes) : IntegrableOn f (level Z (log p)) (c.κ v) :=
  b.1.continuousOn.integrableOn_of_subset_isCompact (isCompact_level _) (measurableSet_level _) le_rfl ((c.radon_κ v).level (log_pos p).ne')

theorem IsBump.nodes_sub (b : IsBump f) (k : IsBump g) : nodes c (f - g) v = nodes c f v - nodes c g v := by
  obtain ⟨S, s⟩ := b.exists_primes; obtain ⟨T, t⟩ := k.exists_primes
  classical
  rw [nodes_eq (S := S ∪ T) (by dsimp; grind), nodes_eq (S := S ∪ T) (by grind), nodes_eq (S := S ∪ T) (by grind), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => integral_sub (b.integrableOn p) (k.integrableOn p)

theorem IsBump.abs_nodes_sub (b : IsBump f) (k : IsBump g) (v) : |nodes c f v - nodes c g v| ≤ nodes c (fun y => |f y - g y|) v := by
  obtain ⟨S, s⟩ := b.exists_primes; obtain ⟨T, t⟩ := k.exists_primes
  classical
  rw [nodes_eq (S := S ∪ T) (by grind), nodes_eq (S := S ∪ T) (by grind), nodes_eq (S := S ∪ T) (by grind), ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun p _ => by rw [node, node, ← integral_sub (b.integrableOn p) (k.integrableOn p)]; exact abs_integral_le_integral_abs)

variable [Crossings.Arith c]

variable (c) in
theorem IsBump.integrable_level (b : IsBump P) (p : Nat.Primes) : Integrable ((level Z (log p)).indicator P) c.κTotal :=
  (integrable_indicator_iff (measurableSet_level _)).2 <| b.1.continuousOn.integrableOn_of_subset_isCompact (isCompact_level _) (measurableSet_level _) le_rfl
    (by rw [total_log c p.2.one_lt]; simp)

variable (c) in
theorem IsBump.integral_node (b : IsBump P) (p) : Integrable (node c p P) ∧ ∫ y in level Z (log p), P y ∂c.κTotal = ∫ v, node c p P v := by
  have := (integral_total (b.integrable_level c p)).2
  simp only [integral_indicator (measurableSet_level _)] at this; exact this

variable (c) in
theorem IsBump.integrable_nodes (b : IsBump P) : Integrable (nodes c P) := by
  obtain ⟨S, s⟩ := b.exists_primes
  rw [funext (nodes_eq s)]; exact integrable_finsetSum _ fun p _ => (b.integral_node c p).1

variable (c) in
theorem IsBump.divisible (b : IsBump P) (n : 0 ≤ P) : Divisible (nodes c P) := by
  obtain ⟨S, s⟩ := b.exists_primes
  rw [funext (nodes_eq s), ← Finset.sum_fn]
  refine .sum fun p t z => ?_
  have := c.regular_κ (P := fun y => t * (level Z (log p)).indicator P y) (fun y => mul_nonneg z (indicator_nonneg (fun y _ => n y) y))
    ((b.integrable_level c p).const_mul t)
  simp only [integral_const_mul, integral_indicator (measurableSet_level _)] at this
  exact this.imp fun _ h => h.2

variable (c) in
theorem IsBump.tendsto_nodes (b : IsBump f) (z) : Tendsto (fun u => (∫ v, nodes c (Base.seen z u f) v) / Z.exp u) (comap Z.pos atTop) (𝓝 (mass f)) := by
  convert tendsto_primes c (b.flip z⁻¹ 1).1 (b.flip z⁻¹ 1).2 using 2 with u
  swap; simp only [one_mul]; rw [integral_inv_eq_self (fun y => f (y * z⁻¹)), integral_mul_right_eq_self, mass]
  obtain ⟨S, s⟩ := (b.seen z u).exists_primes
  simp only [nodes_eq s]
  rw [integral_finsetSum _ fun p _ => ((b.seen z u).integral_node c p).1]
  simp only [← ((b.seen z u).integral_node c _).2]
  rw [← tsum_eq_sum (L := .unconditional _) (f := fun p : Nat.Primes => ∫ y in level Z (log p), Base.seen z u f y ∂c.κTotal)
    fun p m => setIntegral_eq_zero_of_forall_eq_zero (s p m), ← tsum_div_const]
  refine tsum_congr fun p => ?_
  rw [← integral_div, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_level _) fun y (e : _ = _) => ?_
  have := Z.exp_pos u
  simp only [Base.seen, Flow.shift, show Z.exp y = p from (congrArg exp e).trans (exp_log p), one_mul, mul_inv_rev, inv_inv]; field_simp

theorem eventually_vanishes (cyc : ∀ᶠ p in cofinite, IsCyclic c p) (b : IsBump φ) (n : 0 ≤ φ) (o : IsOpenProfile χ) (k : IsOpenProfile α)
    (room : ∀ x s, α x ≠ 0 → φ s ≠ 0 → α x + φ s / Z.exp x ≤ χ (x * s)) (z) :
    ∀ᶠ u in comap Z.pos atTop, ∀ᵐ v, c.Vanishes (Z.shift z χ) (Z.shift u α) v (nodes c (seen z u φ) v) := by
  filter_upwards [b.eventually_large cyc z] with u large
  filter_upwards [c.isLocal, ae_all_iff.2 (ae_over c), ae_all_iff.2 fun p => eventually_imp_distrib_left.2 (id : IsCyclic c p → _)] with v loc ov per
  by_cases! zero : ∀ p, node c p (seen z u φ) v = 0
  · simp [nodes, zero, Curve.Vanishes]
  have pos {p} (h : node c p (seen z u φ) v ≠ 0) : 0 < c.ord p v := (ord_nonneg ..).lt_of_ne' fun e => h <| by
    obtain ⟨a, l⟩ := (b.seen z u).1.bounded_above_of_compact_support (b.seen z u).2
    simpa [e] using abs_node_le (c := c) (p := p) (fun y _ => l y) v
  obtain ⟨p, ne⟩ := zero
  rw [nodes, tsum_eq_single p fun q h => by_contra fun e => h (prime_eq (n := 1) one_ne_zero (by
    simpa using hasLength_unique (ov q (pos e)).length (ov p (pos ne)).length))]
  obtain ⟨y, e, nz⟩ := exists_ne_zero_of_setIntegral_ne_zero ne
  obtain ⟨w, rfl, ℓ⟩ := per p (large p y e nz) (pos ne)
  have one y (m : y ∈ c.stab w.place) (e : Z.pos y = log p) : y = w.period := by
    obtain ⟨j, rfl⟩ := w.stab_eq.le m
    obtain rfl : j = 1 := Int.cast_eq_one.1 <| mul_right_cancel₀ (log_pos p).ne' (show (j : ℝ) * log p = 1 * log p by simpa [ℓ] using e)
    simp
  rw [node_eq loc fun y m e => congrArg _ (one y m e)] at ne ⊢
  have p0 := Integers.prime_pos p; have := Z.exp_pos u
  have q : 0 < c.ord p w.place := (ord_nonneg ..).lt_of_ne' (right_ne_zero_of_mul (right_ne_zero_of_mul ne))
  convert (ov p q).crosses (k.shift u) (o.shift z) (log_pos p).ne' (mul_nonneg this.le (n (u * w.period⁻¹ * z⁻¹))) fun y m e x h => ?_ using 1
  · rw [log_mul_ord, seen, Flow.exp.eq_1 Z w.period, ℓ]; ring
  have r := room _ _ h.ne' (right_ne_zero_of_mul (left_ne_zero_of_mul ne))
  have := Z.exp_pos x
  rw [one y m e]; simp only [Flow.shift]
  convert r using 2 <;> [(simp; field_simp); group]

theorem clean_K_T (F : Rules.Factor c.square) (p : IsProfile φ) (m : mass φ ≤ w) (z : 0 < w) (l : w ≤ F.width) (v) : Clean (F.K φ) (F.T w) v := by
  have k : IsClosed {X | Clean X (F.T w) v} := isClosed_le (by fun_prop) (by fun_prop)
  have key {φ} (p : IsProfile φ) (m : mass φ < w) : Clean (F.K φ) (F.T w) v := by
    obtain ⟨g, x, f⟩ := exists_approx c.square p
    exact k.mem_of_tendsto (x.K F) ((x.mass.eventually (gt_mem_nhds m)).mono fun n m => clean_T F (f n) m l v)
  refine k.mem_of_tendsto ((Approx.smul p (fun n => by positivity) (tendsto_natCast_div_add_atTop 1)).K F) (.of_forall fun n =>
    key (p.smul (by positivity)) ?_)
  grw [mass_smul, m]
  exact mul_lt_of_lt_one_left z ((div_lt_one (by positivity)).2 (by simp))

theorem excTo_K_T (F : Rules.Factor c.square) (h : c.Vanishes χ α v a) (p : IsProfile χ) (q : IsProfile α) (m : mass χ + mass α ≤ w) (z : 0 < w)
    (l : w ≤ F.width) : excessUpToDepth (F.K χ ⊓ F.T w) (F.K α ⊓ F.T w) v a = 0 := by
  replace m : mass (α ⊔ χ) ≤ w := by linarith [mass_sup_add_inf q p, Rules.mass_nonneg (q.inf p)]
  have e : F.K (α ⊔ χ) = F.K χ ⊓ F.K α := by rw [F.K_sup q p, inf_comm]
  rw [Clean.excTo_cut_eq (e ▸ clean_K_T F (q.sup p) m z l v) (by rw [← e, K_sup_T F (q.sup p) m l]), (vanishes_iff F q p (m.trans l)).1 h]

omit [World L] in
theorem eventually_room (w : Within φ χ) (o : IsOpenProfile χ) : ∀ᶠ δ in 𝓝[>] 0, ∀ α, Thin δ 1 α → ∀ x s, α x ≠ 0 → φ s ≠ 0 → α x + φ s / Z.exp x ≤ χ (x * s) := by
  have := w.continuous
  have k : Continuous fun q : (ℝ × Z) × Z => q.1.1 + φ q.2 / Z.exp q.1.2 := by fun_prop (disch := exact fun _ => (Z.exp_pos _).ne')
  have op := ((o.lsc.comp (show Continuous fun q : (ℝ × Z) × Z => q.1.2 * q.2 by fun_prop)).add k.neg.lowerSemicontinuous).isOpen_preimage 0
  obtain ⟨r, r0, h⟩ := Metric.eventually_nhds_iff.1 (IsCompact.eventually_forall_of_forall_eventually w.isOpen.compact (x₀ := ((0 : ℝ), (1 : Z)))
    (P := fun q s => q.1 + φ s / Z.exp q.2 < χ (q.2 * s)) fun s m => mem_of_superset (op.mem_nhds (by simpa using w.lt s m)) fun q h => by
      simp at h ⊢; linarith)
  filter_upwards [Ioo_mem_nhdsGT r0] with δ l α t x s a b
  exact (h (y := (α x, x)) (max_lt (by simpa [abs_of_nonneg (t.profile.nonneg x)] using (t.le x).trans_lt l.2) ((t.near a).trans_lt l.2)) s (subset_tsupport _ b)).le

end
end FormsAsCovers.Graph.Base
