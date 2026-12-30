import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.AlgebraicFamilyApproximation
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.FamiliesAtInfinity
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.FiniteGroupHomomorphism
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.RationalIntegral
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.HahnBadPlaces
import Gln.Reciprocity.FontaineMazur.Marks.Limit
import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Curve

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [SheetGroup Γ]
  {law : Cover.FrobeniusLaw Γ} {W : Cover.Places P law}

namespace Galois

variable {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K} {f : K →* Γ} {p : ℕ}

theorem exists_bad_contact {ι : Type*} [Fintype ι] {S : G.Sub} {T : ι → G.Sub} {a : Λ} {r m : ℝ} (ha : 0 ≤ a) (pos : 0 < r)
    (le : ∀ t > (0 : ℝ), ∑ i, contact (t • a) S (T i) ≤ t * r * m) :
    ∃ b ∈ Icc 0 a, size b ≤ m ∧ ∀ d ∈ Icc 0 (a - b), ∀ t > (0 : ℝ), ∑ i, contact (t • d) S (T i) ≤ r * size (t • d) := by
  refine FontaineMazurTheory.Fine.Hahn.exists_bad (F := fun δ => ∑ i, contact δ S (T i)) (C := ∑ i, 2 * relVal S (T i)) ha
    (Finset.sum_nonneg fun i _ => mul_nonneg zero_le_two (relVal_nonneg ..)) pos
    (fun _ _ h => by simp only [contact_add h, Finset.sum_add_distrib]) (fun δ η hδ hη => ?_)
    (fun _ h => Finset.sum_nonneg fun _ _ => contact_nonneg h ..) (fun δ hδ s (hs : 0 < s) t (ht : 0 < t) le => ?_) le
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [contact, contact, sub_sub_sub_comm, ← sub_mul, ← size_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (relVal_nonneg ..)]
    linarith [abs_lengthMod_depth_sub_le hδ hη S (T i), mul_le_mul_of_nonneg_right (abs_size_le (δ - η)) (relVal_nonneg S (T i))]
  · simp only [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => (div_le_div_iff₀ ht hs).2 ?_
    simp only [contact, size_smul]
    linarith [mul_lengthMod_smul_le hδ hs.le le S (T i)]

theorem separates_of_pullsBack (pull : ∀ ε > (0 : ℝ), ∀ n, PullsBack G W V f ε n) (good : law.Good p) :
    V.Separates G p {k | f k ≠ 1} := fun η hη => by
  have lp := log_prime_pos good.1
  obtain ⟨c, hc, eq⟩ : ∃ c > 0, (Fintype.card Γ : ℝ)⁻¹ = 6 * c := ⟨(Fintype.card Γ : ℝ)⁻¹ / 6, by positivity, by ring⟩
  obtain ⟨e, he, small⟩ := exists_pos_mul_lt (lt_min hc (mul_pos hc hη)) (Fintype.card Γ)
  rw [lt_min_iff] at small
  obtain ⟨-, h, M, marks, y, hy, near⟩ := pull e he p
  choose b mem few touch using fun u => exists_bad_contact (S := M 1 u) (T := (M · u)) (m := η * log p) (P.nonneg p) hc fun t ht => by
    refine (Finset.sum_le_card_nsmul _ _ (e * (t * log p)) fun γ _ => ?_).trans ?_
    · rcases eq_or_ne 1 γ with rfl | ne
      · rw [contact_of_le le_rfl]; positivity
      · exact marks.contact_le p good le_rfl u trivial t ht _ _ ne
    · rw [Finset.card_univ, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right small.2.le (mul_pos ht lp).le]
  refine ⟨fun u => P p - b u, fun u => ⟨⟨sub_nonneg.2 (mem u).2, sub_le_self _ (mem u).1⟩, ?_⟩, fun k hk => ⟨y, hy, c, hc, fun u t ht d hd => ?_⟩⟩
  · rw [size_sub, P.size_eq good.1]; linarith [few u]
  have hδ := smul_nonneg ht.le hd.1
  have touch := (Finset.single_le_sum (fun _ _ => contact_nonneg hδ ..) (Finset.mem_univ (f k))).trans (touch u d hd t ht)
  have apart : 2 * c + (dist (y 1 u) (M 1 u) + dist (y k u) (M (f k) u)) ≤ relVal (M 1 u) (M (f k) u) := by
    linarith [marks.le_relVal (u := u) trivial (Ne.symm hk), near k u, f.map_one ▸ near 1 u, le_mul_of_one_le_left he.le (one_le_card Γ)]
  rw [contact] at touch
  rw [dist_red, ← size_smul]
  linarith [(abs_le.1 (abs_lengthMod_sub_le hδ (y 1 u) (y k u) (M 1 u) (M (f k) u))).1, lengthMod_nonneg (t • d) (y k u) (y 1 u),
    mul_le_mul_of_nonneg_left apart (size_nonneg hδ)]

theorem HoldsMarks.exists_isOver (holds : HoldsMarks G W V) (base : G.HasBaseCurve P) (cover : V.IsExactCover G 𝓠) :
    ∃ f : K →* Γ, V.IsOver G W f := by
  obtain ⟨f, pull⟩ := holds.exists_hom base cover.isCover
  have cont := (pull 1 one_pos 0).1
  have key {n q} (which : q = atTop ∨ q = pure n) (congruent : ∀ y : K → ℝ → G.Sub, V.IsCoverFun y → V.Congruent q y) (γ : Γ)
      {ε : ℝ} (pos : 0 < ε) : ∀ᶠ p : ℕ in q, law.Good p → ‖V.above p (f ⁻¹' {γ}) - W.above p {γ}‖ / log p < ε := by
    obtain ⟨t, ht, small⟩ := exists_pos_mul_lt pos (Fintype.card Γ)
    obtain ⟨e, he, agrees⟩ := exists_agrees G W V ht
    exact ((agrees (pull e he n) which congruent).norm_le cont γ).mono fun p h good =>
      ((div_le_iff₀ (log_prime_pos good.1)).2 (h good)).trans_lt small
  have norm (p γ) : ‖W.above p {γ}‖ / log p = (law.measure p).real {γ} := by
    rw [norm_eq_size (place_nonneg W p γ), W.size_above p (measurableSet_singleton _)]
    by_cases good : law.Good p
    · exact mul_div_cancel_left₀ _ (log_prime_pos good.1).ne'
    · simp [law.measure_eq_zero good]
  have lim (γ) : Tendsto (fun p : ℕ => ‖V.above p (f ⁻¹' {γ}) - W.above p {γ}‖ / log p) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a h => .of_forall fun p => h.trans_le (by positivity), fun ε pos => ?_⟩
    filter_upwards [key (n := 0) (.inl rfl) (fun _ h => h.congruent) γ pos, eventually_good law] with p h good
    by_cases hp : p.Prime
    · exact h (good hp)
    · rw [V.above_of_not_prime hp (cont.measurable (measurableSet_singleton _)), zero_sub, norm_neg, norm,
        law.measure_eq_zero fun h => hp h.1]
      simpa
  refine ⟨f, cont, fun γ => by_contra fun out => not_tendsto_measure law γ ?_, lim, fun p => separates_of_pullsBack pull,
    fun p good separates γ => by_contra fun ne => ?_⟩
  · simpa only [preimage_singleton_eq_empty.2 out, V.above_empty, zero_sub, norm_neg, norm] using lim γ
  · obtain ⟨𝓜, moving, moves, exact⟩ := cover.marks
    obtain ⟨separated, here⟩ := exact p good.1 separates
    exact lt_irrefl _ (key (n := p) (.inr rfl) (fun y hy => (hy.integrates moving moves).congruent base moving separated here hy.continuous)
      γ (div_pos (norm_sub_pos_iff.2 ne) (log_prime_pos good.1)) good)

end Galois

theorem exists_isOver [IsThick 𝓠] (base : G.HasBaseCurve P) (marks : G.HasMarks W (Ici 0))
    (split : ∀ᶠ p in 𝓠, law.measure p {1}ᶜ = 0) :
    ∃ A : ℕ → Γ → ℝ → G.Sub, (∀ m γ, Algebraic P atTop 𝓠 (A m γ)) ∧
      ∀ {Λ' : DepthSpace} {G' : Ground Λ'} (Φ : Passage G G') {K : Type} [Group K] [CompactGroup K]
        (V : Frobenius (P.map Φ.depth) K), V.IsExactCover G' 𝓠 →
        (∀ m γ, ∃ y : K → ℝ → G'.Sub, V.IsCoverFun y ∧ ∀ u, y 1 u = G'.tensor.left (Φ.family (A m γ) u)) →
        ∃ f : K →* Γ, V.IsOver G' (W.map Φ.depth) f := by
  choose r N e h M small nonneg bound marks A hA near using fun m : ℕ =>
    Galois.exists_marks base marks split (by positivity : 0 < 1 / (m + 1 : ℝ)) m
  refine ⟨A, hA, fun {Λ' G'} Φ K _ _ V cover sheets =>
    Galois.HoldsMarks.exists_isOver (fun ε pos n => ?_) ((base.hasBaseCurve_of_isIteratedLimit Φ.limit.backports_of_isFar).extension Φ.extension) cover⟩
  obtain ⟨m, le, late⟩ := ((eventually_ge_atTop n).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos)).exists
  have large (u : ℝ) := (tendsto_far_frequency Φ.scales u).eventually_ge_atTop 0
  have carried : Cover.IsMarks (W.map Φ.depth) univ (N m) (e m) m (h m) fun u γ => Φ.family (M m · γ) u :=
    (Cover.IsMarks.limit (V := W) (φ := fun _ => .id Λ) (M := fun _ => M m) Φ.limit.toBundleLimit Φ.D.lim_hom (fun _ => marks m)
      isUpperSet_univ fun u _ => large u).baseChange Φ.extension.toBaseChange
  have k := ((Galois.isFiniteMarks (small m) carried isUpperSet_univ (nonneg m) ((bound m).trans late)).map
    (G'.rename IndexRelabelling.even)).map (G'.rename IndexRelabelling.even)
  refine ⟨h m, _, ⟨k.1, k.2, k.3, k.4, k.5, fun p good range => k.6 p good (range.imp_left (·.trans le)),
    fun p good range => k.7 p good (range.trans le)⟩, fun γ => (sheets m γ).imp fun y hy => ⟨hy.1, fun u => ?_⟩⟩
  have lim : Φ.limit.SubLim (fun i => M m (u + log (Φ.scales.factor i)) γ) (far Φ.limit (M m · γ) u) :=
    Scales.BundleLimit.HasLim.subLim <| .of_degGE (a := -(h m * exp u)) <| (large u).mono fun i hi => by
      simpa only [exp_far_frequency, neg_mul, mul_assoc] using
        (Galois.isFiniteMarks (small m) (marks m) (isUpperSet_Ici _) (nonneg m) le_rfl).degGE _ hi γ
  rw [hy.2, G'.left_eq, Embedding.dist_sub, ← G'.left_eq, Passage.family, Passage.family, ← Φ.extension.sub_left, Φ.extension.dist_sub]
  exact (le_of_tendsto (((hA m γ).subLim_far Φ.limit u).tendsto_dist (Φ.limit.tensor.left lim))
    ((tendsto_far_frequency Φ.scales u).eventually (near m γ))).trans late

end FontaineMazurTheory.Monodromy
