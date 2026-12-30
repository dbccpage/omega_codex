import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.SheetsAndForm

noncomputable section

open Function Filter Topology MeasureTheory Real NumberField FontaineMazurTheory.Boxes FontaineMazurTheory.Registers FontaineMazurTheory.Monodromy FontaineMazurTheory.Character FontaineMazurTheory.Traces
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Fine

def precision (j : ℕ) : ℝ := (1 / 2) ^ j

theorem precision_pos (j : ℕ) : 0 < precision j := by unfold precision; positivity

theorem summable_precision : Summable precision := summable_geometric_two

theorem tendsto_precision (C : ℝ) : Tendsto (fun j => C * precision j) atTop (𝓝 0) := by
  simpa using summable_precision.tendsto_atTop_zero.const_mul C

theorem eventually_precision_le {ε : ℝ} (pos : 0 < ε) : ∀ᶠ j in atTop, precision j ≤ ε :=
  summable_precision.tendsto_atTop_zero.eventually_le_const pos

theorem tendsto_inv_precision : Tendsto (fun j => (precision j)⁻¹) atTop atTop := by
  simpa [precision] using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))

theorem sum_precision_le (s : Finset ℕ) (J : ℕ) : ∑ j ∈ s, precision (j + J) ≤ 2 * precision J := by
  simp only [precision, pow_add, ← Finset.sum_mul]
  gcongr; exact sum_le_hasSum s (fun _ _ => by positivity) hasSum_geometric_two

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {Λ : DepthSpace} {G : Ground Λ} [Registers G]
  {V : Places Λ} {p : ℕ} {K : Type} [Group K] [CompactGroup K] {F : Frobenius V.primes K} {𝓠 : Filter ℕ}
  {B : Base} {W : FrobeniusSetting Gal(Ω/ℚ)} {T : Member B W} {w : InfinitePlace B.E} {Cov : Set (K → ℝ → RealFiltration G.Sub)}
  {proj : ∀ U : OpenNormalSubgroup Gal(Ω/ℚ), K →* Gal(Ω/ℚ) ⧸ U.toSubgroup}
  (R : ∀ j, Probe bad V T w Cov (precision j))

namespace TraceFunctionExistence

variable (proj) in
def Accepts (l : Filter ℕ) (u : ℕ → ℝ) (k : K) (b : ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ j in l, (R j).error proj (u j) k b ≤ ε * (R j).t

variable (S : IsSteadyCoverFamily bad Cov F proj) (frob : W.IsFrob = IsGoodFrobenius bad)
include S

include frob in
theorem exists_compact (u : ℕ → ℝ) (J : ℕ) : ∃ Z : Set (K × ℂ), IsCompact Z ∧
    (∀ {k b}, (k, b) ∈ Z → ‖b‖ ≤ T.bound ∧ Accepts proj R atTop u k b ∧ Accepts proj R atTop 0 k b) ∧
    ∀ O, IsOpen O → Z ⊆ O → Usually bad F atTop (8 * precision J) fun p k φ => (k, T.normalised w p 1 φ) ∈ O := by
  obtain ⟨C, -, near⟩ := Probe.exists_error_le (T := T) (w := w) S
  let A (u : ℕ → ℝ) (j) := closure {x : K × ℂ | (R j).error proj (u j) x.1 x.2 ≤ precision j * (R j).t}
  have closed (j) : IsClosed (A u (j + J) ∩ A 0 (j + J)) := isClosed_closure.inter isClosed_closure
  have box := (isCompact_univ (X := K)).prod (isCompact_closedBall (0 : ℂ) T.bound)
  have accepts {u k b} (h : ∀ j, (k, b) ∈ A u (j + J)) : Accepts proj R atTop u k b := fun ε pos => by
    filter_upwards [eventually_ge_atTop J, (tendsto_precision C).eventually_le_const pos] with j le small
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' le
    exact (near _ _ _ (h j)).trans (by grw [← mul_assoc, small])
  have usually (u j) : Usually bad F atTop (2 * precision j) fun p k φ => (k, T.normalised w p 1 φ) ∈ A u j :=
    ((R j).usually (u j) S frob S.large (i := 1) (mod_cast (R j).one_le_inv)).mono (two_mul _).ge fun p k φ _ h =>
      subset_closure (by simpa using h.2 le_rfl)
  refine ⟨_, box.inter_right (isClosed_iInter closed), fun h => ⟨by simpa using h.1.2,
    accepts fun j => (Set.mem_iInter.1 h.2 j).1, accepts fun j => (Set.mem_iInter.1 h.2 j).2⟩, fun O op sub => ?_⟩
  obtain ⟨s, hs⟩ := (box.diff op).elim_finite_subfamily_closed _ closed
    (Set.disjoint_iff_inter_eq_empty.2 <| Set.eq_empty_of_forall_notMem fun x h => h.1.2 (sub ⟨h.1.1, h.2⟩))
  refine (Usually.all s fun j _ => (usually u (j + J)).and (usually 0 (j + J))).mono ?_ fun p k φ hφ h => ?_
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith [sum_precision_le s J]
  · by_contra out
    exact hs.inter_eq.subset ⟨⟨⟨trivial, by simpa using T.norm_normalised_le (frob ▸ hφ) 1⟩, out⟩, Set.mem_iInter₂.2 h⟩

variable (big : T.rank * B.unit < (T.rank + 1) * (2 * log ‖B.radix w‖))

include big in
theorem exists_along (u : ℕ → ℝ) (U : Ultrafilter ℕ) (le : (U : Filter ℕ) ≤ atTop) {Z : ℕ → Set (K × ℂ)}
    (compact : ∀ J, IsCompact (Z J)) (accepts : ∀ {J k b}, (k, b) ∈ Z J → Accepts proj R U u k b ∧ ‖b‖ ≤ T.bound)
    (ae : ∀ᵐ k, ∃ J b, (k, b) ∈ Z J) :
    ∃ f : K → ℂ, Continuous f ∧ Module.rank ℂ (translates f) ≤ T.rank ∧ ∀ k b, Accepts proj R U u k b ↔ b = f k := by
  have top := (tendsto_atTop_mono (fun j => (R j).large) tendsto_inv_precision).mono_left le
  let 𝒪 := Scale.littleO U _ (fun j => (R j).t_pos.le) top
  obtain ⟨E, detects⟩ := Scale.exists_elements_littleO (fun _ => G.points.innerPairing) U _ (fun j => (R j).t_pos.le) top
  have card (j) : log (Nat.card (T.Reg (R j).t)) = T.rank * B.unit * (R j).t := by rw [B.log_card_level, AdicRep.rank]; ring
  have : 𝒪.Moderate fun j => T.Reg (R j).t := ⟨inferInstance, Scale.bounded_of_le _ fun j => (card j).le⟩
  have : 𝒪.Moderate fun j => B.Digits (R j).t :=
    ⟨inferInstance, Scale.bounded_of_le B.unit fun j => ((B.log_card_digits _).trans (mul_comm ..)).le⟩
  obtain ⟨M, m, rank⟩ := exists_multiplies B w (fun j => (R j).t) E
  obtain ⟨𝒮, steady, all⟩ := S.steady
  refine m.exists_reading_matrixCoefficient (A := fun j => T.Reg (R j).t) (ι := fun j => B.shift (R j).t (R j).n) (ε := 1)
    (Y := fun k j => (R j).X k⁻¹ (u j)) (l := fun j => (R j).l (u j)) (e := fun j => (R j).e) (σ := fun j => (R j).act proj)
    (D := fun k b j => (R j).error proj (u j) k b) detects (fun f h ε pos => ?_) ?_ steady
    (fun j => ⟨_, all _ (R j).mem (u j), fun k => (R j).near _ _⟩) (fun ε pos => ?_) (fun j => B.shift_injective (R j).le)
    (fun j a => by rw [(R j).act_eq_id (map_one _)]; rfl) (fun j => (R j).act_act)
    (fun j => by rw [inv_one]; exact (R j).reads.vector (u j)) (fun j => (R j).reads.form (u j))
    (fun j => by rw [inv_one]; exact ((R j).generic_pole_le (u j)).1) (fun j => ((R j).generic_pole_le (u j)).2)
    (fun _ _ => rfl) compact accepts ae
  · obtain ⟨n, hn⟩ := exists_nat_gt ((T.rank * B.unit + 1) / ε)
    filter_upwards [h n 1 one_pos] with j h
    rw [card] at h
    refine le_of_mul_le_mul_left ?_ (hn.trans' (by have := B.unit_pos; positivity))
    nlinarith [(div_lt_iff₀ pos).1 hn, (R j).t_pos]
  · have pos : 0 < E.value fun j => ((R j).t : ℝ) := lt_of_not_ge fun h => by
      obtain ⟨j, hj⟩ := ((detects _).1 h (1 / 2) one_half_pos).exists
      linarith [(R j).t_pos]
    have := mul_lt_mul_of_pos_right (E.real_lt_real.2 big) pos
    rw [map_mul _ (_ + _), map_add, map_natCast, map_one] at this
    grw [← rank, Elements.entropy, funext card, E.value_const_mul, E.value_mul_const]
    linarith
  · filter_upwards [le (eventually_precision_le pos)] with j (h : precision j ≤ ε)
    grw [← h]; linarith [(R j).e_le, (R j).e_pos]

include frob big in
theorem exists_function (base : G.HasBaseCurve V.primes) (cover : F.IsCover G 𝓠) :
    ∃ f : K → ℂ, Continuous f ∧ Module.rank ℂ (translates f) ≤ T.rank ∧ f 1 = B.emb (T.trace 1) w ∧
      (∀ k, ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ u, (R j).error proj u k (f k) ≤ ε * (R j).t) ∧
      ∀ ε > 0, ∀ η > 0, Usually bad F atTop η fun p k φ => ‖f k - T.normalised w p 1 φ‖ ≤ ε := by
  choose Z compact accepts most using exists_compact R S frob
  have ae (u) : ∀ᵐ k, ∃ J b, (k, b) ∈ Z u J := by
    refine ae_iff.2 (nonpos_iff_eq_zero.1 ?_)
    rw [← ENNReal.ofReal_zero]
    refine ge_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_precision 8)) fun J => le_trans (measure_mono ?_) <|
      volume_compl_le (Ω := Ω) base cover ((compact u J).image continuous_fst).isClosed fun O op sub =>
        most u J _ (op.preimage continuous_fst) (Set.image_subset_iff.1 sub)
    rintro _ out ⟨x, h, rfl⟩
    exact out ⟨J, x.2, h⟩
  have along (u) (U : Ultrafilter ℕ) (le) := exists_along R S big u U le (compact u)
    (fun h => ⟨fun ε pos => le ((accepts _ _ h).2.1 ε pos), (accepts _ _ h).1⟩) (ae u)
  obtain ⟨f, cont, rank, iff⟩ := along 0 _ (Ultrafilter.of_le atTop)
  have graph {k b} (h : Accepts proj R atTop 0 k b) : b = f k := (iff k b).1 fun ε pos => Ultrafilter.of_le _ (h ε pos)
  refine ⟨f, cont, rank, (graph fun ε pos => ?_).symm, fun k ε pos => ?_, fun ε pos η hη => ?_⟩
  · filter_upwards [eventually_precision_le pos] with j h
    grw [← h, Probe.error_one_le]; linarith [(R j).e_le, (R j).e_pos]
  · choose u worst using fun j => not_forall_not.1 fun h : ∀ u, ¬((R j).error proj u k (f k) ≤ ε * (R j).t →
      ∀ v, (R j).error proj v k (f k) ≤ ε * (R j).t) => h 0 fun _ v => (Classical.not_imp.1 (h v)).1
    refine Eventually.mono (mem_iff_ultrafilter.2 fun U le => ?_) worst
    obtain ⟨g, cont', -, iff'⟩ := along u U le
    obtain rfl : f = g := (cont.ae_eq_iff_eq volume cont').1 <| (ae u).mono fun k ⟨J, b, h⟩ =>
      (graph (accepts _ _ h).2.2).symm.trans ((iff' k b).1 fun ε pos => le ((accepts _ _ h).2.1 ε pos))
    exact (iff' k _).2 rfl ε pos
  · obtain ⟨J, hJ⟩ := ((tendsto_precision 8).eventually_le_const hη).exists
    exact (most 0 J {x | ‖f x.1 - x.2‖ < ε} (isOpen_lt (by fun_prop) continuous_const)
      fun ⟨k, b⟩ h => by simpa [graph (accepts _ _ h).2.2]).mono hJ fun _ _ _ _ h => le_of_lt h

variable {f : K → ℂ} (reads : ∀ k, ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ u, (R j).error proj u k (f k) ≤ ε * (R j).t)
  (hp : p.Prime) (good : p ∉ bad)
include reads hp good

theorem separates : F.Separates G p {k | (∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → proj U k = 1) ∧
    f k⁻¹ ≠ B.emb (T.trace 1) w} := by
  have digit : 0 < log ‖B.radix w‖ := log_pos (one_lt_two.trans_le (B.two_le_norm_radix w))
  have (j : ℕ) (u : ℝ) : ∃ a z : RealFiltration G.Sub, |⟪a, z⟫| ≤ 2 * (R j).e ∧ ∀ δ, 0 < δ → pairing δ a z = size δ *
      (vectorPole (G.pairingAt δ) (B.shift (R j).t (R j).n) ((R j).X 1 u) + formPole (G.pairingAt δ) ((R j).l u)) := by
    obtain ⟨a, eq⟩ : ∃ a, ∀ β : G.points.Pairing, β.pair a (G.points.sum ((R j).X 1 u) ((R j).l u)) =
      vectorPole β (B.shift (R j).t (R j).n) ((R j).X 1 u) + formPole β ((R j).l u) := ⟨_, fun β => β.pair_sum ..⟩
    generalize G.points.sum ((R j).X 1 u) ((R j).l u) = z at eq
    refine ⟨a.filt, z.filt, ?_, fun δ pos => by rw [← eq, Ground.pairingAt_pair pos, mul_div_cancel₀ _ (size_pos pos).ne']⟩
    rw [Point.inner_filt, ← Points.innerPairing_pair (P := G.points), eq, abs_le]
    constructor <;> linarith [(R j).generic_pole_le u, ((R j).sound u u).vector G.points.innerPairing,
      ((R j).sound u u).form G.points.innerPairing]
  choose a z inner eq using this
  refine S.separates a z hp (fun j => mul_pos (precision_pos j) (R j).t_pos) (fun j => (precision_pos j).le) summable_precision
    (fun j u θ hθ => ?_) fun k ⟨trivial, ne⟩ => Eventually.frequently ?_
  · rw [eq _ _ _ (smul_pos_depth hθ (V.primes.pos hp)), size_smul, V.primes.size_eq hp]
    exact mul_le_mul_of_nonneg_left (by linarith [(R j).pole_le u hp good hθ, abs_le.1 (inner j u), (R j).e_eq, (R j).e_pos])
      (by positivity)
  · filter_upwards [tendsto_inv_precision.eventually_ge_atTop ‖f k⁻¹‖,
      tendsto_inv_precision.eventually_ge_atTop ‖B.emb (T.trace 1) w‖, eventually_precision_le (norm_sub_pos_iff.2 ne.symm),
      (tendsto_precision 3).eventually_le_const digit, reads k⁻¹ _ digit] with j hc hb far small reads
    refine ⟨_, (R j).mem, fun u δ pos le => (R j).size_le_defect u pos (trivial _ (R j).inertia_le) hc hb far small (reads u) ?_⟩
    rw [eq _ _ _ pos] at le
    linarith [le_of_mul_le_mul_left le (size_pos pos), abs_le.1 (inner j u)]

include frob in
theorem ae_eq (separated : F.Separates G p {1}ᶜ) (i : ℕ) (U : OpenNormalSubgroup _) (hU : inertiaOutside Ω bad ≤ U.toSubgroup) :
    ∀ᵐ k ∂F.law p, ∃ φ, IsGoodFrobenius bad p φ ∧ proj U k = φ ∧ f (k ^ i) = T.normalised w p i φ := by
  have digit : 0 < log ‖B.radix w‖ := log_pos (one_lt_two.trans_le (B.two_le_norm_radix w))
  have acts := S.fixed hp good separated
  let A (j) := {k | i ≤ (precision j)⁻¹ → ∃ φ, IsGoodFrobenius bad p φ ∧ proj U k = φ ∧ ∀ c, ‖c‖ ≤ (precision j)⁻¹ →
    precision j ≤ ‖T.normalised w p i φ - c‖ →
    (R j).t * (2 * log ‖B.radix w‖) - precision j * (R j).t ≤ (R j).error proj 0 (k ^ i) c}
  have small (j) : F.law p (A j)ᶜ ≤ .ofReal (3 * precision j) := by
    by_cases le : i ≤ (precision j)⁻¹
    · have := eventually_pure.1 ((acts.above U hU _ (precision_pos j)).and ((R j).usually 0 S frob acts le)).law_le hp good
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal (((measureReal_mono (Set.compl_subset_compl.2 ?_)).trans this).trans_eq (by ring))
      exact fun k ⟨φ, a, b, c, _⟩ _ => ⟨φ, a, b, c⟩
    · simp [A, le]
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top (summable_precision.mul_left 3).tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum small))] with k mem
  have finite : {c | ∃ φ, IsGoodFrobenius bad p φ ∧ proj U k = φ ∧ c = T.normalised w p i φ}.Finite :=
    ((B.finite_ball _).image fun a => B.emb a w / (√p : ℝ) ^ (i * T.w)).subset fun _ ⟨φ, h, _, e⟩ =>
      ⟨_, (T.trace_pow_spec (p := p) (frob ▸ h) i).2, e.symm⟩
  refine finite.isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε pos => (eventually_const (f := atTop (α := ℕ))).1 ?_)
  filter_upwards [mem, tendsto_inv_precision.eventually_ge_atTop i, tendsto_inv_precision.eventually_ge_atTop ‖f (k ^ i)‖,
    eventually_precision_le pos, eventually_precision_le (half_pos digit), reads (k ^ i) _ digit] with j mem hi hc le small reads
  obtain ⟨φ, hφ, eq, far⟩ := not_not.1 mem hi
  refine ⟨_, ⟨φ, hφ, eq, rfl⟩, lt_of_not_ge fun h => ?_⟩
  nlinarith [far _ hc (le.trans (by rwa [← dist_eq_norm'])), reads 0, (R j).t_pos]

end TraceFunctionExistence

end FontaineMazurTheory.Fine
