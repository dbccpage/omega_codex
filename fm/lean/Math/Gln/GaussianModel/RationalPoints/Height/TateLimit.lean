import Gln.GaussianModel.RationalPoints.Height.LinearSystemDegrees

noncomputable section
namespace GaussianFoundations.Points.Height
open Submodule Filter Topology
variable {k : Type} [Field k] {L : Lin} [World L] [Module k L.M] [Scalars k L] {P Q : Point k L} {φ : M k → M k} {n : ℕ}

def IsImage (φ : M k → M k) (P Q : Point k L) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃E : M k → Submodule k (ι → k)⦄, IsBundle E → Q E = P fun p => E (φ p)

def delta (P : Point k L) (j : ℕ) : ℝ := (plain k L).system P (binary k j)

theorem binary_succ (j) : (k ∙ s) * binary k j ⊔ (k ∙ t) * binary k j = binary k (j + 1) := by
  rw [← Submodule.sup_mul, ← span_insert, binary, binary, _root_.pow_succ']

theorem binary_two : binary k 2 = span k {s * s, s * t, t * t} := by
  rw [binary, sq, span_mul_span]; congr 1; ext; simp [Set.mem_mul, mul_comm t s, eq_comm]; tauto

theorem span_coord : span k (Set.range fun a (p : M k) => coord p a) = sections k 2 := by
  refine le_antisymm (span_le.2 (Set.range_subset_iff.2 coord_mem)) ?_
  simp only [sections, zero_add, binary_two, sup_le_iff]; rw [binary, pow_zero, mul_one]
  refine ⟨span_mono ?_, span_mono ?_⟩ <;> simp only [Set.insert_subset_iff, Set.singleton_subset_iff, coord_eq, sq]
  exacts [⟨⟨0, rfl⟩, ⟨1, rfl⟩, 2, rfl⟩, ⟨3, rfl⟩]

theorem concave_le {d : ℕ → ℝ} (h : ∀ j, d (j + 2) + d j ≤ d (j + 1) + d (j + 1)) (i j : ℕ) : d (i + j) ≤ d i + j * (d (i + 1) - d i) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih => rw [show i + (j + 1) = i + 1 + j by omega]; push_cast; nlinarith [ih (i + 1), h i, j.cast_nonneg (α := ℝ)]

theorem ray_congr {ι : Type} {σ τ : ι → M k → k} {p q} {c : k} (hc : c ≠ 0) (e : ∀ i, σ i p = c * τ i q) : ray σ p = ray τ q := by
  simp only [ray, e]; exact span_singleton_smul_eq hc.isUnit _

variable [Ground k]

theorem isBundle_nsmul {ι : Type} [Finite ι] {E : M k → Submodule k (ι → k)} (h : IsBundle E) (m : ℕ) : IsBundle fun p => E (m • p) :=
  isBundle_iff.2 ((isBundle_iff.1 h).comp _)

theorem isImage_nsmul (P : Point k L) (m : ℕ) : IsImage (m • ·) P (m • P) := fun _ _ _ h => P.nsmul_apply m (isBundle_iff.1 h)

theorem exists_image (P : Point k L) (m : ℕ) : ∃ Q, IsImage (m • ·) P Q := ⟨_, isImage_nsmul P m⟩

theorem isBundle_line : IsBundle (line (k := k)) := Free.isBundle (σ := fun a p => coord p a) (span_coord (k := k) ▸ free_sections 2)

variable (H : Gauge k L) (hP : Bdl (P line))
include hP

theorem IsImage.bundle_of_isImage (h : IsImage φ P Q) : Bdl (Q line) := h isBundle_line ▸ bundle_pull_of_line hP _

theorem Gauge.system_zero : H.system P (binary k 0) = H.toFun (⊤ : L.Sub Unit) := by
  rw [H.system_eq hP (σ := fun _ : Unit => 1) (free_binary 0) (by simp [binary, one_eq_span]), ← P.top]
  congr 2; ext p v; simpa [mem_ray] using ⟨v (), rfl⟩

theorem Gauge.concave (j) : H.system P (binary k (j + 2)) + H.system P (binary k j) ≤ H.system P (binary k (j + 1)) + H.system P (binary k (j + 1)) :=
  H.system_pencil hP (free_binary _) (free_binary _) (free_binary _) (free_binary _) (binary_succ _) (fun _ h => binary_mul t_mem h)
    fun _ h => binary_mul s_mem h

theorem Gauge.system_le (j : ℕ) : H.system P (binary k j) ≤ H.toFun (⊤ : L.Sub Unit) + j * (H.system P (binary k 1) - H.toFun (⊤ : L.Sub Unit)) := by
  simpa [H.system_zero hP] using concave_le (d := fun j => H.system P (binary k j)) (H.concave hP) 0 j

theorem IsImage.exists_pencil (h : IsImage φ P Q) (f : HasForms φ n) : ∃ S ∈ binary k (n + 1), ∃ T ∈ binary k (n + 1), (∀ p, S p ≠ 0 ∨ T p ≠ 0) ∧
    H.system Q (binary k 1) = H.system P (span k {S, T}) ∧ H.system Q (binary k 2) = H.system P (span k {S * S, S * T, T * T}) := by
  obtain ⟨S, hS, T, hT, g, -, e⟩ := f
  choose c hc e₁ e₂ _ using e
  have ne (p) : S p ≠ 0 ∨ T p ≠ 0 := by simpa [e₁, e₂, hc] using s_or_t (φ p)
  have r₂ (a b : M k → k) : span k (Set.range ![a, b]) = span k {a, b} := by congr 1; ext; simp; tauto
  have r₃ (a b c : M k → k) : span k (Set.range ![a, b, c]) = span k {a, b, c} := by congr 1; ext; simp; tauto
  have b₁ : _ = binary k 1 := (r₂ s t).trans (pow_one _).symm
  have b₂ := (r₃ ..).trans binary_two.symm
  refine ⟨S, hS, T, hT, ne, ?_, ?_⟩
  · rw [H.system_eq (h.bundle_of_isImage hP) (free_binary _) b₁, h (Free.isBundle (b₁ ▸ free_binary _)), H.system_eq hP _ (r₂ S T)]
    · congr 2; ext1 p; exact (ray_congr (hc p) (by simp [e₁, e₂])).symm
    · exact free_of_pair (.trans (span_le.2 (by simp [Set.insert_subset_iff, hS, hT])) (binary_le (n + 1))) (subset_span (by simp)) (subset_span (by simp)) ne
  · rw [H.system_eq (h.bundle_of_isImage hP) (free_binary _) b₂, h (Free.isBundle (b₂ ▸ free_binary _)), H.system_eq hP _ (r₃ ..)]
    · congr 2; ext1 p; exact (ray_congr (pow_ne_zero 2 (hc p)) fun i => by fin_cases i <;> simp [e₁, e₂] <;> ring).symm
    · refine free_of_pair (S := S * S) (T := T * T) (.trans (span_le.2 ?_) (binary_le (2 * n + 2))) (subset_span (by simp)) (subset_span (by simp)) (by simpa using ne)
      rintro _ (rfl | rfl | rfl) <;> exact binary_mul ‹_› ‹_›

theorem IsImage.system_le (h : IsImage φ P Q) (f : HasForms φ n) : H.system Q (binary k 1) ≤ H.system P (binary k (n + 1)) := by
  obtain ⟨S, hS, T, hT, ne, e, -⟩ := h.exists_pencil H hP f
  have l : span k {S, T} ≤ binary k (n + 1) := span_le.2 (by simp [Set.insert_subset_iff, hS, hT])
  exact e ▸ H.system_mono hP (free_of_pair (l.trans (binary_le _)) (subset_span (by simp)) (subset_span (by simp)) ne) (free_binary _) l

theorem system_nonneg (U) : 0 ≤ (plain k L).system P U := by
  unfold Gauge.system; split; exacts [ht_nonneg (bundle_pull_of_line hP _), le_rfl]

theorem delta_zero : delta P 0 = 0 := ((plain k L).system_zero hP).trans ht_top

theorem delta_le (j : ℕ) : delta P j ≤ j * delta P 1 := by
  simpa [delta_zero hP] using concave_le (d := delta P) ((plain k L).concave hP) 0 j

theorem system_two : (plain k L).system P (sections k 2) = 2 * P.naive := by
  rw [Gauge.system_eq _ hP (free_sections 2) span_coord, Point.naive, mul_div_cancel₀ _ two_ne_zero]; rfl

theorem delta_two_le : delta P 2 ≤ 2 * P.naive := system_two hP ▸ Gauge.system_mono _ hP (free_binary 2) (free_sections 2) (binary_le 2)

theorem IsImage.naive_le (h : IsImage φ P Q) (f : HasForms φ n) : Q.naive ≤ (n + 1) * delta P 1 + P.naive - delta P 2 / 2 := by
  obtain ⟨S, hS, T, hT, g, hg, e⟩ := f
  choose c hc e₁ e₂ e₃ using e
  let U := (k ∙ (1 : M k → k)) * binary k (2 * n + 2) ⊔ (k ∙ g) * sections k 2
  have l : binary k (2 * n + 2) ≤ U := le_sup_of_le_left (by rw [← one_eq_span, one_mul])
  have l' : U ≤ sections k (2 * n + 2) := sup_le (by rw [← one_eq_span, one_mul]; exact binary_le _) fun _ m => by
    obtain ⟨f, hf, rfl⟩ := mem_span_singleton_mul.1 m; exact sections_mul (binary_le _ hg) hf
  have m : span k (Set.range ![S * S, S * T, T * T, g * y]) ≤ U := span_le.2 <| Set.range_subset_iff.2 fun i => by
    fin_cases i
    exacts [l (binary_mul hS hS), l (binary_mul hS hT), l (binary_mul hT hT),
      mem_sup_right (mul_mem_mul (mem_span_singleton_self _) (by simpa using y_mul_mem (k := k) one_mem))]
  have fr := free_of_pair (m.trans l') (subset_span ⟨0, rfl⟩) (subset_span ⟨2, rfl⟩) fun p => by simpa [e₁, e₂, hc] using s_or_t (φ p)
  have a := (plain k L).system_pencil hP (free_of_le l l') (free_binary _) (free_sections 2) (free_binary 2) rfl (fun _ h => binary_mul hg h)
    fun _ h => by simpa using binary_le _ h
  have b := (plain k L).system_mono hP fr (free_of_le l l') m
  have e : (plain k L).system P (span k (Set.range ![S * S, S * T, T * T, g * y])) = ht (Q line) := by
    rw [Gauge.system_eq _ hP fr rfl, h isBundle_line]
    refine congrArg (fun E => ht (P E)) (funext fun p => ray_congr (τ := fun a p => coord p a) (pow_ne_zero 2 (hc p)) fun i => ?_)
    fin_cases i <;> simp [coord_eq, e₁, e₂, ← e₃] <;> ring
  have d := delta_le hP (2 * n + 2)
  rw [system_two hP] at a; rw [Point.naive]; unfold delta at *; push_cast at d; linarith

theorem exists_limit : ∃ c, 0 ≤ c ∧ Tendsto P.tateHeightQuotient atTop (𝓝 c) ∧ ∀ r Q, IsImage (2 ^ r • ·) P Q → ∀ j, delta Q j + 4 ^ r * c ≤ delta Q (j + 1) := by
  choose R hR using fun r => exists_image P (2 ^ r)
  have comp {r Q} (h : IsImage (2 ^ r • ·) P Q) (r') : IsImage (2 ^ r' • ·) Q (R (r + r')) := fun ι _ E hE => by
    rw [hR _ hE, h (isBundle_nsmul hE _)]; simp only [smul_smul, pow_add, mul_comm]
  have pos r : 0 ≤ delta (R r) 1 / 4 ^ r := div_nonneg (system_nonneg ((hR r).bundle_of_isImage hP) _) (by positivity)
  let c := ⨅ r, delta (R r) 1 / 4 ^ r
  have low r : 4 ^ r * c ≤ delta (R r) 1 := (le_div_iff₀' (by positivity)).1 (ciInf_le ⟨0, Set.forall_mem_range.2 pos⟩ r)
  have small (a b : ℝ) : Tendsto (fun r : ℕ => a + b / 4 ^ r) atTop (𝓝 a) := by
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt (r := (4 : ℝ)) (by norm_num)).const_div_atTop b).const_add a
  have inc r Q (h : IsImage (2 ^ r • ·) P Q) (j) : delta Q j + 4 ^ r * c ≤ delta Q (j + 1) := by
    refine le_sub_iff_add_le'.1 (ge_of_tendsto (small _ (delta Q j - j * (delta Q (j + 1) - delta Q j))) ?_)
    filter_upwards [eventually_ge_atTop j] with r' hr
    obtain ⟨n, e, f⟩ := hasForms_pow (k := k) r'
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (hr.trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le)
    have a : delta _ 1 ≤ delta Q _ := (comp h r').system_le (plain k L) (h.bundle_of_isImage hP) f
    have b := concave_le (d := delta Q) ((plain k L).concave (h.bundle_of_isImage hP)) j i
    have d := low (r + r')
    rw [e, hi] at a; rw [pow_add] at d; rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    rify at hi; rw [hi] at d ⊢; linarith
  refine ⟨c, le_ciInf pos, ?_, inc⟩
  have e r : P.tateHeightQuotient r = (R r).naive / 4 ^ r := by rw [Point.naive, hR r isBundle_line]; rfl
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun r => ha.trans_le ?_, fun a ha => ?_⟩
  · rw [e, le_div_iff₀' (by positivity)]
    linarith [inc r _ (hR r) 0, inc r _ (hR r) 1, delta_zero ((hR r).bundle_of_isImage hP), delta_two_le ((hR r).bundle_of_isImage hP)]
  obtain ⟨r, hr⟩ := exists_lt_of_ciInf_lt ha
  rw [← map_add_atTop_eq_nat r, eventually_map]
  filter_upwards [(small _ ((R r).naive / 4 ^ r)).eventually (gt_mem_nhds hr)] with r' h
  obtain ⟨n, q, f⟩ := hasForms_pow (k := k) r'
  have b := (comp (hR r) r').naive_le ((hR r).bundle_of_isImage hP) f
  have : 0 ≤ delta (R r) 2 := system_nonneg ((hR r).bundle_of_isImage hP) _
  rify at q; rw [q] at b
  refine lt_of_le_of_lt ?_ h
  rw [e, add_comm r', pow_add]; field_simp; linarith

theorem _root_.GaussianFoundations.Points.Point.tendsto_tate : Tendsto P.tateHeightQuotient atTop (𝓝 P.canonical) :=
  tendsto_nhds_limUnder ((exists_limit hP).imp fun _ h => h.2.1)

theorem _root_.GaussianFoundations.Points.Point.canonical_nonneg : 0 ≤ P.canonical := let ⟨_, h, l, _⟩ := exists_limit hP; h.trans l.limUnder_eq.ge

theorem IsImage.delta_succ {r} (h : IsImage (2 ^ r • ·) P Q) (j) : delta Q j + 4 ^ r * P.canonical ≤ delta Q (j + 1) := by
  obtain ⟨c, -, l, i⟩ := exists_limit hP
  rw [Point.canonical, l.limUnder_eq]; exact i r Q h j

theorem delta_succ (j) : delta P j + P.canonical ≤ delta P (j + 1) := by
  simpa using IsImage.delta_succ hP (r := 0) (Q := P) (fun _ _ _ _ => by simp) j

theorem canonical_le_delta : P.canonical ≤ delta P 1 := by simpa [delta_zero hP] using delta_succ hP 0

theorem delta_one_le : delta P 1 ≤ 2 * P.naive - P.canonical := by linarith [delta_succ hP 1, delta_two_le hP]

end GaussianFoundations.Points.Height
