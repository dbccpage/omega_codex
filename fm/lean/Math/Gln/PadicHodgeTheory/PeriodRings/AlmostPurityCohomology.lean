import Gln.PadicHodgeTheory.PeriodRings.AlmostPurityTrace

open WittVector NNReal Filter Topology Matrix
noncomputable section
namespace PeriodRingTheory

theorem norm_average_le {G A κ : Type} [Group G] [NormedCommRing A] [IsUltrametricDist A]
    [MulSemiringAction G A] (hG : ∀ (g : G) (x : A), ‖g • x‖ = ‖x‖) [Fintype κ] {s : κ → G}
    {V : Subgroup G} (hs : IsTr s V ⊤) {z t : A} (hz : ‖z‖ ≤ 1) (ht : ∀ g : G, g • t = t) {ρ M : ℝ}
    (h0 : 0 ≤ ρ * M) (h1 : ρ * M ≤ M) (hT : ‖∑ i, s i • z - t‖ ≤ ρ) {c : G → A}
    (hm : ∀ g g', c (g * g') = c g + g • c g') (hV : ∀ v ∈ V, ‖c v‖ ≤ ρ * M ∧ v • z = z)
    (hM : ∀ g, ‖c g‖ ≤ M) {y : κ → A} (hy : ∀ i, ‖c (s i) - t * y i‖ ≤ ρ * M) :
    ‖t * ∑ i, s i • z * y i‖ ≤ M ∧
      ∀ g, ‖t * (c g + (g • ∑ i, s i • z * y i - ∑ i, s i • z * y i))‖ ≤ ρ * M := by
  have hmul (g : G) (x : A) : ‖g • z * x‖ ≤ ‖x‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ((hG g z).trans_le hz))
  have hsum {f : κ → A} {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i, ‖f i‖ ≤ r) : ‖∑ i, s i • z * f i‖ ≤ r :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun i _ => (hmul _ _).trans (hf i)
  refine ⟨?_, fun g => ?_⟩
  · have := hsum (h0.trans h1) (f := fun i => t * y i) fun i => by
      simpa using (norm_sub_le_max _ _).trans (max_le (hM (s i)) ((hy i).trans h1))
    simpa [Finset.mul_sum, mul_left_comm] using this
  have h2 := (hs.mul_left (g := g) trivial).norm_sum_sub hs (f := fun x => x • z * c x) h0
    fun x v hv => by
      rw [mul_smul, (hV v hv).2, ← mul_sub, hm, add_sub_cancel_left]
      exact (hmul _ _).trans ((hG _ _).trans_le (hV v hv).1)
  have h3 : ‖g • (∑ i, s i • z - t) * c g‖ ≤ ρ * M := (norm_mul_le _ _).trans
    (mul_le_mul ((hG _ _).trans_le hT) (hM g) (norm_nonneg _) ((norm_nonneg _).trans hT))
  have h4 := hsum h0 hy
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_sub_le_max _ _).trans (max_le
    ((norm_sub_le_max _ _).trans (max_le h2 h3))
    ((norm_sub_le_max _ _).trans (max_le ((hG g _).trans_le h4) h4))))
  simp only [mul_smul, hm g, smul_sub, smul_mul', ht, Finset.smul_sum, mul_add, mul_sub, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_left_comm t]
  ring

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "R" => AlgClosureIntegers O K
local notation "C" => CompletedAlgebraicClosure O K
local notation "B" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)
local notation "ι" => ιb p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)
local notation "W𝔪" => WittMaximalIdealPart p (And.left (Exists.choose_spec (exists_tiltValuation p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K))))

theorem smul_ι_teich (g : GalK K) (x : PreTilt R p) :
    g • ι (teichmuller p x) = ι (teichmuller p (g • x)) := by
  rw [smul_ιb, WittVector.map_teichmuller]
  rfl

theorem mem_W𝔪 {T : Subring (PreTilt R p)} {a : Ainf p R} :
    a ∈ W𝔪 T ↔ ∀ n, a.coeff n ∈ T ∧ ‖sharp p R C (a.coeff n)‖ < 1 := by
  simp only [mem_wittMaximal_iff_coeff, (exists_tiltValuation p R C).choose_spec.2]
  rfl

theorem exists_digit {a : Ainf p R} (h : a ∈ W𝔪 ⊤) :
    ∃ b ∈ W𝔪 ⊤, a = teichmuller p (a.coeff 0) + b * p := by
  obtain ⟨b, e, hb⟩ := exists_cut 1 a
  refine ⟨b, (mem_Wm' (by simp)).2 fun n => hb n ▸ (mem_Wm' (by simp)).1 h _, ?_⟩
  simpa [WittGaussValuation.teichmullerCoeff] using e

theorem eventually_lt_norm_sharp_tiltRoot {ϖ : PreTilt R p} (h0 : ϖ ≠ 0) {r : ℝ} (hr : r < 1) :
    ∀ᶠ n in atTop, r < ‖sharp p R C (rt n ϖ)‖ := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right r 0) (max_lt hr one_pos)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)
  filter_upwards [h1.eventually_lt_const 
    (norm_pos_iff.2 ((sharp_eq_zero («C» := C)).not.2 h0))] with n hn
  rw [← tiltRoot_pow₃ n ϖ, map_pow, norm_pow] at hn
  exact (le_max_left r 0).trans_lt (lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) hn)

theorem eventually_near_mul {ϖ : PreTilt R p} (h0 : ϖ ≠ 0) (k : ℕ) {a : Ainf p R} (h : a ∈ W𝔪 ⊤) :
    ∀ᶠ n in atTop, ∃ b ∈ W𝔪 ⊤, ‖ι a - ι (teichmuller p (rt n ϖ)) * ι b‖ ≤ ‖(p : B)‖ ^ k := by
  induction k generalizing a with
  | zero => exact .of_forall fun n => ⟨0, zero_mem _, by simpa using norm_ιb_le a⟩
  | succ k ih =>
    obtain ⟨a', ha', e⟩ := exists_digit h
    filter_upwards [ih ha', eventually_lt_norm_sharp_tiltRoot h0 (mem_W𝔪.1 h 0).2] with n ⟨b, hb, hn⟩ hlt
    obtain ⟨s, hs⟩ := dvd_of_norm_sharp_le hlt.le
    have hs1 : ‖sharp p R C s‖ < 1 := by
      rw [hs, map_mul, norm_mul] at hlt
      exact (mul_lt_iff_lt_one_right (norm_pos_iff.2 ((sharp_eq_zero («C» := C)).not.2
        fun h => h0 (by rw [← tiltRoot_pow₃ n ϖ, h, zero_pow (NeZero.ne _)])))).1 hlt
    refine ⟨teichmuller p s + p • b, add_mem (mem_W𝔪.2 fun i => ?_) (nsmul_mem hb _), ?_⟩
    · cases i <;> simp [hs1, teichmuller_coeff_pos, sharp_zero]
    · have : ι a - ι (teichmuller p (rt n ϖ)) * ι (teichmuller p s + p • b) =
          p * (ι a' - ι (teichmuller p (rt n ϖ)) * ι b) := by
        rw [e, hs]
        simp only [map_add, map_mul, map_natCast, nsmul_eq_mul]
        ring
      rw [this, norm_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

variable {U : Subgroup (GalK K)} {ϖ : PreTilt (AlgClosureIntegers O K) p}
  {E : Polynomial (Ainf p (AlgClosureIntegers O K))} (hK : IsKummer U ϖ E)

local notation "H∞" => KummerTowerSubgroup U ϖ

include hK

theorem IsKummer.ne_zero' : ϖ ≠ 0 := fun h => hK.sharp_ne_zero (h ▸ sharp_zero)

theorem IsKummer.exists_small (c : GalK K → B) (hc : ContinuousOn c (H∞ : Subgroup (GalK K)))
    (hm : ∀ g ∈ H∞, ∀ g' ∈ H∞, c (g * g') = c g + g • c g') {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Subgroup (H∞ : Subgroup (GalK K))) (κ : Type) (_ : Fintype κ)
      (s : κ → (H∞ : Subgroup (GalK K))) (z : PreTilt R p), IsTr s V ⊤ ∧
      (∀ g ∈ V, ‖c g‖ ≤ ε ∧ g.1 • z = z) ∧ ∀ n, ∑ i, (s i).1 • rt n z = rt n ϖ := by
  have h1 : c 1 = 0 := by simpa using hm 1 (one_mem _) 1 (one_mem _)
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff K _ _).1 (eventually_nhdsWithin_iff.1
    ((hc 1 (one_mem _)).norm.eventually_lt_const (by simpa [h1] using hε)))
  obtain ⟨V, _, _, z, hz, htr⟩ := hK.exists_trace _ L.fixingSubgroup_isOpen 0
  refine ⟨V, _ ⧸ V, inferInstance, Quotient.out, z, ⟨fun _ => trivial, fun g _ =>
    ⟨g, QuotientGroup.eq.1 (by simp), fun q hq => by simpa using QuotientGroup.eq.2 hq⟩⟩,
    fun g hg => ⟨(hL (hz g hg).1 g.2).le, (hz g hg).2⟩, fun n => ?_⟩
  simp_rw [smul_tiltRoot]
  rw [← map_sum, htr, ← pow_one (rt 0 ϖ), ← pow_zero p, tiltRoot_pow₃]

variable {Z : AddSubgroup (BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K))}
  (hA : ∀ a, ∀ x ∈ Z, ιb p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) a * x ∈ Z)
  (hD : ∀ x ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ∃ y ∈ Z,
    ‖x - ιb p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) (teichmuller p (rt n ϖ)) * y‖ ≤ ε)

include hA hD in
theorem IsKummer.exists_step {l : ℝ} (h0 : 0 < l) (hl : l < 1) (c : GalK K → B)
    (hc : ContinuousOn c (H∞ : Subgroup (GalK K)))
    (hm : ∀ g ∈ H∞, ∀ g' ∈ H∞, c (g * g') = c g + g • c g') (hZ : ∀ g ∈ H∞, c g ∈ Z) {M : ℝ}
    (hM0 : 0 < M) (hM : ∀ g ∈ H∞, ‖c g‖ ≤ M) :
    ∃ y ∈ Z, ‖y‖ ≤ M / l ∧ ∀ g ∈ H∞, ‖c g + (g • y - y)‖ ≤ ‖(p : B)‖ * M / l := by
  have hρ : 0 < ‖(p : B)‖ := norm_p_tiltCompletion_pos
  obtain ⟨V, κ, _, s, z, hs, hV, htr⟩ := hK.exists_small c hc hm (mul_pos hρ hM0)
  obtain ⟨n, hn, hy⟩ := ((eventually_lt_norm_sharp_tiltRoot hK.ne_zero' hl).and (eventually_all.2 fun i =>
    hD _ (hZ _ (s i).2) _ (mul_pos hρ hM0))).exists
  choose y hy hcy using hy
  have hdiv {x : B} {r : ℝ} (h : ‖ι (teichmuller p (rt n ϖ)) * x‖ ≤ r) : ‖x‖ ≤ r / l := by
    rw [norm_mul, norm_ιb_teichmuller] at h
    rw [le_div_iff₀' h0]
    exact (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)).trans h
  obtain ⟨w, hw⟩ := exists_eq_teichmuller_add (∑ i, teichmuller p ((s i).1 • rt n z))
  have hT : ‖∑ i, s i • ι (teichmuller p (rt n z)) - ι (teichmuller p (rt n ϖ))‖ ≤ ‖(p : B)‖ := by
    have : (∑ i, teichmuller p ((s i).1 • rt n z)).coeff 0 = rt n ϖ := by
      rw [← constantCoeff_apply, map_sum, ← htr]
      simp
    simp_rw [Subgroup.smul_def, smul_ι_teich]
    rw [← map_sum, hw, this, map_add, map_mul, map_natCast, add_sub_cancel_left, norm_mul]
    exact mul_le_of_le_one_right hρ.le (norm_ιb_le _)
  obtain ⟨h1, h2⟩ := norm_average_le (fun g x => norm_smul_tiltCompletion g.1 x) hs (norm_ιb_le _)
    (fun g => by rw [Subgroup.smul_def, smul_ι_teich, smul_tiltRoot, g.2.2]) (mul_pos hρ hM0).le
    (mul_le_of_le_one_left hM0.le norm_p_tiltCompletion_lt_one.le) hT (c := fun g => c g)
    (fun g g' => hm _ g.2 _ g'.2)
    (fun v hv => ⟨(hV v hv).1, by rw [Subgroup.smul_def, smul_ι_teich, smul_tiltRoot, (hV v hv).2]⟩)
    (fun g => hM _ g.2) hcy
  refine ⟨_, sum_mem fun i _ => ?_, hdiv h1, fun g hg => hdiv (h2 ⟨g, hg⟩)⟩
  rw [Subgroup.smul_def, smul_ι_teich]
  exact hA _ _ (hy i)

theorem IsKummer.exists_split : ∃ κ : ℝ, ∀ Z : AddSubgroup B, IsClosed (Z : Set B) →
    (∀ g : GalK K, ∀ x ∈ Z, g • x ∈ Z) → (∀ a, ∀ x ∈ Z, ι a * x ∈ Z) →
    (∀ x ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ∃ y ∈ Z, ‖x - ι (teichmuller p (rt n ϖ)) * y‖ ≤ ε) →
    ∀ c : GalK K → B, ContinuousOn c (H∞ : Subgroup (GalK K)) →
    (∀ g ∈ H∞, ∀ g' ∈ H∞, c (g * g') = c g + g • c g') → (∀ g ∈ H∞, c g ∈ Z) →
    ∀ M > 0, (∀ g ∈ H∞, ‖c g‖ ≤ M) → ∃ y ∈ Z, ‖y‖ ≤ κ * M ∧ ∀ g ∈ H∞, c g = g • y - y := by
  have hρ : 0 < ‖(p : B)‖ := norm_p_tiltCompletion_pos
  obtain ⟨l, hl0, hl⟩ := exists_between (norm_p_tiltCompletion_lt_one : ‖(p : B)‖ < 1)
  have h0 := hρ.trans hl0
  have hδ : ‖(p : B)‖ / l < 1 := (div_lt_one h0).2 hl0
  refine ⟨l⁻¹ / (1 - ‖(p : B)‖ / l), fun Z hZ hG hA hD c hc hm hcZ M hM0 hM => ?_⟩
  have step (y : B) (N : ℝ) (h : 0 < N ∧ y ∈ Z ∧ ∀ g ∈ H∞, ‖c g + (g • y - y)‖ ≤ N) :
      ∃ y' ∈ Z, dist y y' ≤ N / l ∧ ∀ g ∈ H∞, ‖c g + (g • y' - y')‖ ≤ ‖(p : B)‖ * N / l := by
    obtain ⟨u, hu, h1, h2⟩ := hK.exists_step hA hD h0 hl (fun g => c g + (g • y - y))
      (hc.add ((continuous_galois_smul_tiltCompletion y).sub continuous_const).continuousOn)
      (fun g hg g' hg' => by
        rw [hm g hg g' hg', smul_add, smul_sub, mul_smul]
        abel)
      (fun g hg => add_mem (hcZ g hg) (sub_mem (hG g y h.2.1) h.2.1)) h.1 h.2.2
    refine ⟨y + u, add_mem h.2.1 hu, by simpa using h1, fun g hg => (congrArg _ ?_).trans_le (h2 g hg)⟩
    rw [smul_add]
    abel
  choose! F hFZ hF1 hF2 using step
  let u : ℕ → B := fun k => Nat.rec 0 (fun k y => F y (M * (‖(p : B)‖ / l) ^ k)) k
  have hu (k : ℕ) : 0 < M * (‖(p : B)‖ / l) ^ k ∧ u k ∈ Z ∧
      ∀ g ∈ H∞, ‖c g + (g • u k - u k)‖ ≤ M * (‖(p : B)‖ / l) ^ k := by
    induction k with
    | zero => exact ⟨by simpa, zero_mem _, by simpa [u] using hM⟩
    | succ k ih =>
      exact ⟨by positivity, hFZ _ _ ih, fun g hg => (hF2 _ _ ih g hg).trans_eq (by ring)⟩
  have hd (k : ℕ) : dist (u k) (u (k + 1)) ≤ M / l * (‖(p : B)‖ / l) ^ k :=
    (hF1 _ _ (hu k)).trans_eq (by ring)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hδ hd)
  refine ⟨-y, neg_mem (hZ.mem_of_tendsto hy (.of_forall fun k => (hu k).2.1)), ?_, fun g hg => ?_⟩
  · have := dist_le_of_le_geometric_of_tendsto₀ _ _ hδ hd hy
    rw [show u 0 = 0 from rfl, dist_zero_left] at this
    exact (norm_neg y).trans_le (this.trans_eq (by ring))
  · have h1 := ((((continuous_const_smul_tiltCompletion g).tendsto y).comp hy).sub hy).const_add (c g) |>.norm
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hδ).const_mul M
    have := le_of_tendsto_of_tendsto' h1 h2 fun k => (hu k).2.2 g hg
    rw [mul_zero, norm_le_zero_iff] at this
    rw [smul_neg]
    linear_combination this

theorem IsKummer.exists_split_closure : ∃ κ : ℝ, ∀ Y : AddSubgroup B,
    (∀ g : GalK K, ∀ x ∈ Y, g • x ∈ Y) → (∀ a, ∀ x ∈ Y, ι a * x ∈ Y) →
    (∀ x ∈ Y, ∀ ε > 0, ∀ᶠ n in atTop, ∃ y ∈ Y, ‖x - ι (teichmuller p (rt n ϖ)) * y‖ ≤ ε) →
    ∀ c : GalK K → B, ContinuousOn c (H∞ : Subgroup (GalK K)) →
    (∀ g ∈ H∞, ∀ g' ∈ H∞, c (g * g') = c g + g • c g') → (∀ g ∈ H∞, c g ∈ Y.topologicalClosure) →
    ∀ M > 0, (∀ g ∈ H∞, ‖c g‖ ≤ M) →
      ∃ y ∈ Y.topologicalClosure, ‖y‖ ≤ κ * M ∧ ∀ g ∈ H∞, c g = g • y - y := by
  obtain ⟨κ, h⟩ := hK.exists_split
  refine ⟨κ, fun Y hG hA hD => h _ Y.isClosed_topologicalClosure
    (fun g x hx => map_mem_closure (continuous_const_smul_tiltCompletion g) hx (hG g))
    (fun a x hx => map_mem_closure (continuous_const_mul _) hx (hA a)) fun x hx ε hε => ?_⟩
  obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 hx ε hε
  filter_upwards [hD x' hx' ε hε] with n ⟨y, hy, hn⟩
  refine ⟨y, Y.le_topologicalClosure hy, ?_⟩
  rw [← sub_add_sub_cancel x x']
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (dist_eq_norm x x' ▸ hd.le) hn)

omit hK

theorem map_mem_W𝔪 (g : GalK K) {a : Ainf p R} (h : a ∈ W𝔪 ⊤) :
    WittVector.map (MulSemiringAction.toRingHom _ _ g) a ∈ W𝔪 ⊤ :=
  mem_W𝔪.2 fun n => ⟨trivial, by simpa [sharp_smul, norm_gal] using (mem_W𝔪.1 h n).2⟩

theorem mul_mem_W𝔪 (a : Ainf p R) {b : Ainf p R} (h : b ∈ W𝔪 ⊤) : a * b ∈ W𝔪 ⊤ :=
  ⟨⟨WittVector.mk p fun n => ⟨_, trivial⟩, rfl⟩, Ideal.mul_mem_left _ a h.2⟩

theorem norm_sharp_coeff_le (a : Ainf p R) : ‖sharp p R C (a.coeff 0)‖ ≤ ‖ι a‖ := by
  obtain ⟨b, hb⟩ := exists_eq_teichmuller_add a
  conv_rhs => rw [hb, mul_comm, norm_ιb_add_mul]
  exact le_max_left _ _

local notation "Y₀" => AddSubgroup.topologicalClosure
  (AddSubgroup.map (RingHom.toAddMonoidHom ι) (W𝔪 ⊤))

theorem exists_fixed_digit {J : Subgroup (GalK K)} {x : B} (hx : x ∈ Y₀) (h : ∀ g ∈ J, g • x = x) :
    ∃ (s : PreTilt R p) (x' : B), (∀ g ∈ J, g • s = s) ∧ ‖sharp p R C s‖ < 1 ∧ x' ∈ Y₀ ∧
      (∀ g ∈ J, g • x' = x') ∧ x = ι (teichmuller p s) + p * x' := by
  have hρ : 0 < ‖(p : B)‖ := norm_p_tiltCompletion_pos
  have hρ1 : ‖(p : B)‖ < 1 := norm_p_tiltCompletion_lt_one
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1
  have hanti : Antitone fun k : ℕ => ‖(p : B)‖ ^ k := fun _ _ => pow_le_pow_of_le_one hρ.le hρ1.le
  have (k : ℕ) : ∃ a ∈ W𝔪 ⊤, ‖x - ι a‖ ≤ ‖(p : B)‖ ^ k := by
    obtain ⟨_, ⟨a, ha, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hx _ (pow_pos hρ k)
    exact ⟨a, ha, dist_eq_norm x _ ▸ hd.le⟩
  choose a ha hxa using this
  have hsub (a b : Ainf p R) : ‖sharp p R C (a.coeff 0 - b.coeff 0)‖ ≤ ‖ι a - ι b‖ := by
    simpa [← constantCoeff_apply] using norm_sharp_coeff_le (a - b)
  obtain ⟨s, hs⟩ := exists_tilt_lim («C» := C) (fun k => (a k).coeff 0) _ hanti hlim fun k => by
    refine (hsub _ _).trans ?_
    rw [← sub_sub_sub_cancel_left _ _ x]
    exact (norm_sub_le_max _ _).trans (max_le (hxa k) ((hxa _).trans (hanti k.le_succ)))
  have hs' (k) : ‖sharp p R C ((a k).coeff 0 - s)‖ ≤ ‖(p : B)‖ ^ k := by
    rw [← norm_sharp_neg, neg_sub]
    exact hs k
  have hs1 : ‖sharp p R C s‖ < 1 := by
    have := norm_sharp_add_le («C» := C) (s - (a 1).coeff 0) ((a 1).coeff 0)
    rw [sub_add_cancel] at this
    exact this.trans_lt (max_lt ((hs 1).trans_lt (by simpa)) (mem_W𝔪.1 (ha 1) 0).2)
  have hfix (g) (hg : g ∈ J) : g • s = s := by
    refine sub_eq_zero.1 ((sharp_eq_zero («C» := C)).1 (norm_le_zero_iff.1
      (ge_of_tendsto' hlim fun k => ?_)))
    refine norm_sharp_sub_le_of (y := g • (a k).coeff 0) ?_ (norm_sharp_sub_le_of ?_ (hs' k))
    · rw [← smul_sub, sharp_smul, norm_gal]
      exact hs k
    · refine (hsub (WittVector.map (MulSemiringAction.toRingHom _ _ g) (a k)) (a k)).trans ?_
      rw [← smul_ιb, ← sub_sub_sub_cancel_left _ _ x]
      refine (norm_sub_le_max _ _).trans (max_le (hxa k) ?_)
      conv_lhs => rw [← h g hg, ← smul_sub, norm_smul_tiltCompletion]
      exact hxa k
  obtain ⟨x', hx'⟩ : ∃ x', x - ι (teichmuller p s) = p * x' := (isUnit_p_gaussCompletion p _ _).dvd
  refine ⟨s, x', hfix, hs1, Metric.mem_closure_iff.2 fun ε hε => ?_, fun g hg => ?_,
    eq_add_of_sub_eq' hx'⟩
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hρ1
    obtain ⟨b, hb, e⟩ := exists_digit (sub_mem (ha (k + 1)) (show teichmuller p s ∈ W𝔪 ⊤ from
      mem_W𝔪.2 fun i => by cases i <;> simp [hs1, teichmuller_coeff_pos, sharp_zero]))
    have h0 : (a (k + 1) - teichmuller p s).coeff 0 = (a (k + 1)).coeff 0 - s := by
      rw [← constantCoeff_apply, map_sub]
      simp
    have : p * (x' - ι b) = x - ι (a (k + 1)) + ι (teichmuller p ((a (k + 1)).coeff 0 - s)) := by
      have := congrArg ι e
      rw [h0, map_sub, map_add, map_mul, map_natCast] at this
      linear_combination this - hx'
    refine ⟨_, ⟨b, hb, rfl⟩, (dist_eq_norm x' (ι b)).trans_lt (lt_of_le_of_lt
      (le_of_mul_le_mul_left ?_ hρ) hk)⟩
    rw [← norm_mul, this, ← pow_succ']
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hxa _) ((norm_ιb_teichmuller _).trans_le (hs' _)))
  · refine mul_left_cancel₀ (norm_pos_iff.1 hρ) ?_
    rw [← hx', ← map_natCast (MulSemiringAction.toRingHom _ B g), MulSemiringAction.toRingHom_apply,
      ← smul_mul', ← hx', smul_sub, h g hg, smul_ι_teich, hfix g hg]

theorem mem_Bpp_of_fixed {J : Subgroup (GalK K)} {x : B} (hx : x ∈ Y₀) (h : ∀ g ∈ J, g • x = x) :
    x ∈ Bpp p _ _ (FixedPoints.subring (PreTilt R p) J) := by
  have key (k : ℕ) : ∃ y ∈ WittMaximalIdealSubgroup p _ _ (FixedPoints.subring (PreTilt R p) J),
      ‖x - y‖ ≤ ‖(p : B)‖ ^ k := by
    induction k generalizing x with
    | zero =>
      refine ⟨0, zero_mem _, closure_minimal (t := {x | ‖x - 0‖ ≤ _}) ?_
        (isClosed_le (by fun_prop) continuous_const) hx⟩
      rintro _ ⟨a, -, rfl⟩
      simpa using norm_ιb_le a
    | succ k ih =>
      obtain ⟨s, x', hs, hs1, hx', h', rfl⟩ := exists_fixed_digit hx h
      obtain ⟨y, hy, hd⟩ := ih hx' h'
      refine ⟨ι (teichmuller p s) + p • y, add_mem ⟨0, teichmuller p s, mem_W𝔪.2 fun i => ?_,
        by simp⟩
        (nsmul_mem hy p), ?_⟩
      · cases i
        · exact ⟨fun g => hs g g.2, hs1⟩
        · simp [teichmuller_coeff_pos, sharp_zero]
      · rw [add_sub_add_left_eq_sub, nsmul_eq_mul, ← mul_sub, norm_mul, pow_succ']
        exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  refine mem_Bpp.2 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_tiltCompletion_lt_one : ‖(p : B)‖ < 1)
  obtain ⟨y, hy, hd⟩ := key k
  exact ⟨y, hy, (dist_eq_norm x y).trans_lt (hd.trans_lt hk)⟩

theorem tendsto_fr_of_eq {h a : ℕ} (hh : 0 < h) (ha : 0 < a) {x : B} (hx : fr^[h] x = p ^ a * x) :
    Tendsto (fun n => fr^[n] x) atTop (𝓝 0) := by
  have key (k : ℕ) : fr^[h * k] x = p ^ (a * k) * x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, Function.iterate_add_apply, hx, fr_iterate_p_mul, ih]
      ring
  have h1 := ((_root_.tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (pow_lt_one₀ (norm_nonneg _) (norm_p_tiltCompletion_lt_one : ‖(p : B)‖ < 1) ha.ne')).mul_const ‖x‖).comp
    (Nat.tendsto_div_const_atTop hh.ne')
  refine squeeze_zero_norm (fun n => ?_) (by simpa using h1)
  conv_lhs => rw [← Nat.mod_add_div n h, Function.iterate_add_apply, key]
  simpa [pow_mul] using norm_fr_iterate_le (n % h) ((p : B) ^ (a * (n / h)) * x)

theorem mem_Bpp_of_pow_mul {T : Subring (PreTilt R p)} {x : B} {k : ℕ}
    (h : (p : B) ^ k * x ∈ Bpp p _ _ T) : x ∈ Bpp p _ _ T := by
  obtain ⟨u, hu⟩ : ∃ u : B, u * p ^ k = 1 := ((isUnit_p_gaussCompletion p _ _).pow k).exists_left_inv
  rw [← one_mul x, ← hu, mul_assoc]
  refine map_mem_closure (continuous_const_mul u) h ?_
  rintro z ⟨l, b, hb, e⟩
  exact ⟨l + k, b, hb, by rw [← e]; linear_combination (p ^ l * z) * hu⟩

include hK

theorem IsKummer.exists_split_witt : ∃ κ : ℝ, ∀ x ∈ Y₀, ∀ M > 0,
    (∀ g ∈ H∞, ‖g • x - x‖ ≤ M) → ∃ y : B, ‖y‖ ≤ κ * M ∧
      x - y ∈ Bpp p _ _ (FixedPoints.subring (PreTilt R p) (H∞ : Subgroup (GalK K))) := by
  obtain ⟨κ, hκ⟩ := hK.exists_split_closure
  refine ⟨κ, fun x hx M hM0 hM => ?_⟩
  have hG (g : GalK K) : ∀ x ∈ (W𝔪 ⊤).map (RingHom.toAddMonoidHom ι),
      g • x ∈ (W𝔪 ⊤).map (RingHom.toAddMonoidHom ι) := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨_, map_mem_W𝔪 g hb, (smul_ιb g b).symm⟩
  have hA (a) : ∀ x ∈ (W𝔪 ⊤).map (RingHom.toAddMonoidHom ι),
      ι a * x ∈ (W𝔪 ⊤).map (RingHom.toAddMonoidHom ι) := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨_, mul_mem_W𝔪 a hb, map_mul ι a b⟩
  obtain ⟨y, hy, hy1, hy2⟩ := hκ _ hG hA (by
      rintro _ ⟨a, ha, rfl⟩ ε hε
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_tiltCompletion_lt_one : ‖(p : B)‖ < 1)
      filter_upwards [eventually_near_mul hK.ne_zero' k ha] with n ⟨b, hb, hn⟩
      exact ⟨ι b, ⟨b, hb, rfl⟩, hn.trans hk.le⟩) (fun g => g • x - x)
    ((continuous_galois_smul_tiltCompletion x).sub continuous_const).continuousOn
    (fun g _ g' _ => by simp only [smul_sub, mul_smul, sub_add_sub_cancel'])
    (fun g _ => sub_mem (map_mem_closure (continuous_const_smul_tiltCompletion g) hx (hG g)) hx) M hM0 hM
  refine ⟨y, hy1, mem_Bpp_of_fixed (sub_mem hx hy) fun g hg => ?_⟩
  rw [smul_sub]
  linear_combination hy2 g hg

theorem IsKummer.h0 {x : B} (hx : x ∈ Bpp p _ _ ⊤) (h : ∀ g ∈ H∞, g • x = x) :
    x ∈ Bpp p _ _ (FixedPoints.subring (PreTilt R p) (H∞ : Subgroup (GalK K))) := by
  have hρ : 0 < ‖(p : B)‖ := norm_p_tiltCompletion_pos
  obtain ⟨κ, hκ⟩ := hK.exists_split_witt
  refine isClosed_closure.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨x', ⟨k, a, ha, e⟩, hd⟩ := Metric.mem_closure_iff.1 (mem_Bpp.1 hx) (ε / (|κ| + 2))
    (by positivity)
  rw [dist_eq_norm] at hd
  obtain ⟨y, hy1, hy2⟩ := hκ (ι a) (AddSubgroup.le_topologicalClosure _ ⟨a, ha, rfl⟩)
      (‖(p : B)‖ ^ k * (ε / (|κ| + 2))) (by positivity) fun g hg => by
    rw [← e, smul_p_pow_mul, ← mul_sub, norm_mul, norm_pow, ← sub_sub_sub_cancel_left _ _ x]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le_max _ _).trans (max_le hd.le ?_)) (by positivity)
    conv_lhs => rw [← h g hg, ← smul_sub, norm_smul_tiltCompletion]
    exact hd.le
  obtain ⟨y', rfl⟩ : ∃ y', y = p ^ k * y' := ((isUnit_p_gaussCompletion p _ _).pow k).dvd
  refine ⟨x' - y', mem_Bpp_of_pow_mul (k := k) ?_, ?_⟩
  · rwa [mul_sub, e]
  · rw [norm_mul, norm_pow, mul_left_comm, mul_le_mul_iff_right₀ (by positivity)] at hy1
    have h1 : ε / (|κ| + 2) * (|κ| + 2) = ε := div_mul_cancel₀ _ (by positivity)
    have h2 : 0 < ε / (|κ| + 2) := by positivity
    rw [dist_eq_norm, ← sub_add]
    exact (norm_add_le _ _).trans_lt (by nlinarith [le_abs_self κ])

theorem IsKummer.h1 (c : GalK K → B) (hc : ContinuousOn c (H∞ : Subgroup (GalK K)))
    (hm : ∀ g ∈ H∞, ∀ g' ∈ H∞, c (g * g') = c g + g • c g') (hp : ∀ g ∈ H∞, c g ∈ Bpp p _ _ ⊤) :
    ∃ y ∈ Bpp p _ _ ⊤, ∀ g ∈ H∞, c g = g • y - y := by
  have hρ : 0 < ‖(p : B)‖ := norm_p_tiltCompletion_pos
  obtain ⟨κ, hκ⟩ := hK.exists_split_closure
  obtain ⟨V, _, _, s, z, hs, hV, -⟩ := hK.exists_small c hc hm one_pos
  obtain ⟨y, hy, -, h⟩ := hκ (WittMaximalIdealSubgroup p _ _ ⊤)
    (fun g x ⟨k, a, ha, e⟩ => ⟨k, _, map_mem_W𝔪 g ha, by rw [← smul_p_pow_mul, e, smul_ιb]⟩)
    (fun b x ⟨k, a, ha, e⟩ => ⟨k, _, mul_mem_W𝔪 b ha, by rw [mul_left_comm, e, map_mul]⟩)
    (fun x ⟨k, a, ha, e⟩ ε hε => by
      obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hε (norm_p_tiltCompletion_lt_one : ‖(p : B)‖ < 1)
      filter_upwards [eventually_near_mul hK.ne_zero' (k + l) ha] with n ⟨b, hb, hn⟩
      obtain ⟨y, hy⟩ : ∃ y, ι b = p ^ k * y := ((isUnit_p_gaussCompletion p _ _).pow k).dvd
      rw [← e, hy, mul_left_comm, ← mul_sub, norm_mul, norm_pow, pow_add,
        mul_le_mul_iff_right₀ (by positivity)] at hn
      exact ⟨y, ⟨k, b, hb, hy.symm⟩, hn.trans hl.le⟩)
    c hc hm (fun g hg => mem_Bpp.1 (hp g hg)) (∑ i, ‖c (s i)‖ + 1) (by positivity) fun g hg => by
      obtain ⟨i, hi, -⟩ := hs.2 ⟨g, hg⟩ trivial
      have := hm _ (s i).2 _ ((s i)⁻¹ * ⟨g, hg⟩).2
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] at this
      exact this ▸ norm_add_le_of_le (Finset.single_le_sum (f := fun i => ‖c (s i)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) ((norm_smul_tiltCompletion _ _).trans_le (hV _ hi).1)
  exact ⟨y, mem_Bpp.2 hy, h⟩

theorem IsKummer.h1_eig {h : ℕ} (hh : 0 < h) {a : ℤ} (ha : 0 < a) (c : GalK K → B)
    (hc : ContinuousOn c (H∞ : Subgroup (GalK K)))
    (hm : ∀ g ∈ H∞, ∀ g' ∈ H∞, c (g * g') = c g + g • c g') (hp : ∀ g ∈ H∞, Eig h a (c g)) :
    ∃ y, Eig h a y ∧ ∀ g ∈ H∞, c g = g • y - y := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
  have heig {x : B} : Eig h a x ↔ fr^[h] x = p ^ a * x := by simp [Eig]
  have hfr (g : GalK K) (x : B) : fr^[h] (g • x) = g • fr^[h] x :=
    (Function.Commute.iterate_left (f := fr) (g := (g • ·)) (fr_smul g) h) x
  have htend {x : B} (hx : Tendsto (fun n => fr^[n] x) atTop (𝓝 0)) :
      Tendsto (fun n => fr^[n] ((p : B) ^ a * x - fr^[h] x)) atTop (𝓝 0) := by
    simp_rw [iterate_map_sub, fr_iterate_p_mul, ← Function.iterate_add_apply]
    simpa using (hx.const_mul _).sub (hx.comp (tendsto_add_atTop_nat h))
  obtain ⟨y, hy, hcy⟩ := hK.h1 c hc hm fun g hg =>
    mem_Bpp_top.2 (tendsto_fr_of_eq hh (Int.natCast_pos.1 ha) (heig.1 (hp g hg)))
  obtain ⟨_, hs⟩ := exists_solve (p := p) (hv := (exists_tiltValuation p R C).choose_spec.1)
    (ρ := rad p R C) hh a 0
  obtain ⟨u, hu, e, -⟩ := hs (FixedPoints.subring (PreTilt R p) (H∞ : Subgroup (GalK K)))
    (fun x hx g => frobenius_inj (PreTilt R p) p (by
    rw [frobenius_def, frobenius_def, ← smul_pow', hx g])) _
    (hK.h0 (mem_Bpp_top.2 (htend (mem_Bpp_top.1 hy))) fun g hg => by
      have := heig.1 (hp g hg)
      rw [hcy g hg, iterate_map_sub, hfr] at this
      rw [smul_sub, smul_p_pow_mul, ← hfr, hfr]
      linear_combination -this)
  refine ⟨y - u, heig.2 ?_, fun g hg => ?_⟩
  · rw [iterate_map_sub]
    linear_combination e
  · have : g • u = u := by
      refine closure_minimal ?_ (isClosed_eq (continuous_const_smul_tiltCompletion g) continuous_id) hu
      rintro z ⟨k, b, hb, e⟩
      refine mul_left_cancel₀ ((isUnit_p_gaussCompletion p _ _).pow k).ne_zero ?_
      rw [← smul_p_pow_mul, id, e, smul_ιb]
      exact congrArg _ (WittVector.ext fun n => (hb n).1 ⟨g, hg⟩)
    rw [smul_sub, this, hcy g hg]
    ring

end PeriodRingTheory
