import Gln.Reciprocity.FontaineMazur.Marks.FiltrationSubspaces
import Gln.Reciprocity.FontaineMazur.Marks.IndependentSubspaces
import Gln.Reciprocity.FontaineMazur.Cover.Marks
import Gln.Reciprocity.FontaineMazur.Cover.SheetGroup

open Real Filter Finset MetricLattice

namespace FontaineMazurTheory.Windows

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [Fintype K] {V : ℕ → K → Λ} {s : Finset ℕ}
  {x : ℝ → K → RealFiltration G.Sub} {ε : ℝ}

structure IsSheets (P : PrimeDepths Λ) (V : ℕ → K → Λ) (s : Finset ℕ) (ε h : ℝ) (M : ℝ → K → G.Sub) : Prop where
  pos : 0 < h
  val_le : ∀ u τ, val (M u τ) ≤ (Fintype.card K : ℝ)⁻¹
  degGE : ∀ u τ, (M u τ).DegGE (-(h * exp u))
  dist_le : ∀ u v τ, |u - v| ≤ h⁻¹ → dist (M u τ) (M v τ) ≤ ε
  fermat : ∀ p, p ∈ s ∨ h ≤ p → ∀ g u τ,
    lengthMod (exp u • V p g) (M u τ) (M (u + log p) (g * τ)) ≤ ε * size (exp u • V p g)
  spans : ∀ u, ∀ δ ≥ 0, Spans δ (ε * size δ + h * exp u) (M u)
  spans_prime : ∀ p ∈ s, ∀ u, ∀ t ≥ (0 : ℝ), ∀ δ ≥ 0, δ ≤ t • P p → Spans δ (ε * size (t • P p)) (M u)

theorem IsFamily.exists_sheets (hx : IsFamily P V s x) (hV : ∀ p g, 0 ≤ V p g) (hε : 0 < ε) :
    ∃ (h : ℝ) (M : ℝ → K → G.Sub), IsSheets P V s ε h M := by
  obtain ⟨c, hc, coarse⟩ := hx.exists_coarse P.nonneg hV
  obtain ⟨C, Φ, hΦ⟩ := exists_separates G K hc (half_pos hε)
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (half_pos hε) (max C (Fintype.card K * C))
  rw [max_mul_of_nonneg _ _ hη.le, max_lt_iff] at small
  obtain ⟨k, A, hA⟩ := coarse η hη
  obtain ⟨h, h₁, h₂, h₃⟩ := ((eventually_ge_atTop k).and <| (eventually_ge_atTop (C * k)).and
    (eventually_ge_atTop (Fintype.card K * C * (2 * k)))).exists
  have hC := hΦ.nonneg
  have hk := one_pos.trans_le hA.one_le
  refine ⟨h, fun u τ => Φ (A u τ), hk.trans_le h₁, fun _ _ => hΦ.val_le _,
    fun u τ => (hΦ.degGE (hA.degGE u τ)).mono (by grw [← h₂]; linarith), fun u v τ le => ?_, fun p hp g u τ => ?_,
    fun u δ hδ => ?_, fun p mem u t ht δ hδ le => ?_⟩
  · grw [hΦ.dist_le, hA.dist_le u v τ (le.trans (inv_anti₀ hk h₁))]
    linarith
  · have hδ := smul_nonneg (exp_nonneg u) (hV p g)
    grw [hΦ.lengthMod_le hδ, hA.fermat p (hp.imp_right h₁.trans)]
    nlinarith [size_nonneg hδ]
  · refine (hΦ.spans hδ fun σ τ ne => ⟨hA.distinct u σ τ ne, contact_le_of_degGE hδ (hA.degGE u σ) (hA.degGE u τ)⟩).mono ?_
    grw [← h₃]
    nlinarith [size_nonneg hδ]
  · refine (hΦ.spans hδ fun σ τ ne => ⟨hA.distinct u σ τ ne, (contact_mono hδ le ..).trans (hA.apart p mem u σ τ ne t ht)⟩).mono ?_
    grw [size_mono le]
    nlinarith [size_nonneg (hδ.trans le)]

open Cover in
theorem IsFamily.exists_marks (hx : IsFamily P V s x) (apart : ∀ p t, Depth.Apart t (V p)) (below : ∀ p g, V p g ≤ P p)
    {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q] [SheetGroup Q] {law : FrobeniusLaw Q} {U : Cover.Places P law}
    {f : K →* Q} (onto : Function.Surjective f) {n N : ℕ} (given : ∀ p, law.Good p → p ≤ n → p ∈ s)
    (places : ∀ p, p ∈ s ∨ N ≤ p → ∀ g, U.above p {g} = ∑ k with f k = g, V p k) {r : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ (h : ℝ) (M : ℝ → Q → G.Sub), IsMarks U .univ (.ofFinite hr) ε n h M := by
  have hV (p g) : 0 ≤ V p g := (apart p univ).nonneg g (mem_univ g)
  obtain ⟨m, one, count⟩ : ∃ m ≥ (1 : ℝ), ∀ (t : Finset K) (a : K → ℝ), ∀ b ≥ 0, (∀ i ∈ t, a i ≤ b) → ∑ i ∈ t, a i ≤ m * b :=
    ⟨Fintype.card K, mod_cast Fintype.card_pos, fun t a b hb le => by grw [sum_le_card_nsmul t a b le, nsmul_eq_mul, card_le_univ]⟩
  obtain ⟨e, he, small⟩ := exists_pos_mul_lt hε (m * (m + 2))
  have twice : 2 * (m * e) ≤ ε := by nlinarith [mul_nonneg (sq_nonneg m) he.le]
  have once : e ≤ m * e := le_mul_of_one_le_left he.le one
  obtain ⟨k, M, hM⟩ := hx.exists_sheets hV he
  have hk := hM.pos
  obtain ⟨h, h₀, h₁, h₂, h₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and <| (eventually_ge_atTop (m * k)).and <|
    (eventually_ge_atTop (N : ℝ)).and (tendsto_log_atTop.eventually_ge_atTop (k / e))).exists
  have h₄ : k ≤ h := (le_mul_of_one_le_left hk.le one).trans h₁
  have inside (u τ) : M u τ ≤ ({σ | f σ = f τ} : Finset K).sup (M u) := le_sup (by simp)
  refine ⟨h, fun u κ => ({σ | f σ = κ} : Finset K).sup (M u), h₀, fun u _ κ _ => ?_, fun u _ => ?_, fun u _ κ _ => ?_,
    fun u _ v _ near κ _ => ?_, fun p good hp u _ g _ κ _ => ?_, fun p good hp u _ t ht Y hY => ?_⟩
  · have card : Fintype.card K = Fintype.card Q * #{σ | f σ = κ} :=
      (card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp)).trans
        (sum_const_nat fun κ' _ => MonoidHom.card_fiber_eq_of_mem_range f (onto κ') (onto κ))
    grw [val_sup_le_card_mul _ (hM.val_le u), Net.cell_ofFinite, SheetGroup.volume_real_singleton, ← hε, card, Nat.cast_mul,
      mul_inv_rev, ← mul_assoc, mul_inv_le_one]
    simp
  · obtain ⟨δ, hδ, eq⟩ := exists_size_eq Λ (a := k * exp u / e) (by positivity)
    have := (hM.spans u δ hδ).relVal_le fun τ => Bundle.Sub.red_mono
      (le_sup_of_le (f := fun κ => ({σ | f σ = κ} : Finset K).sup (M u)) (mem_univ (f τ)) (inside u τ)) δ
    rw [relVal_o_red hδ, show e * size δ + k * exp u = size δ * (2 * e) by rw [eq]; field] at this
    have := le_of_mul_le_mul_left this (by rw [eq]; positivity)
    rw [Net.ofFinite_points]
    linarith
  · refine (Bundle.Sub.DegGE.finsetSup fun τ _ => hM.degGE u τ).mono ?_
    grw [sum_neg_distrib, count _ _ (k * exp u) (by positivity) fun _ _ => le_rfl, ← h₁, mul_assoc]
  · have sums (t : Finset K) : dist (t.sup (M u)) (t.sup (M v)) ≤ ∑ τ ∈ t, dist (M u τ) (M v τ) := by
      induction t using cons_induction with
      | empty => simp
      | cons _ _ _ ih => grw [sup_cons, sup_cons, sum_cons, dist_sup_sup_le_add, ih]
    grw [sums, count _ _ e he.le fun τ _ => hM.dist_le u v τ (near.trans (inv_anti₀ hk h₄))]
    linarith
  · replace hp := hp.imp_left (given p good)
    have whole : size (exp u • P p) = exp u * log p := by rw [size_smul, P.size_eq good.1]
    rw [Net.cell_ofFinite, places p (hp.imp_right fun le => mod_cast h₂.trans le), smul_sum,
      lengthMod_sum ((apart p _).smul fun _ _ => exp_nonneg u)]
    refine (count _ _ (m * (e * (exp u * log p)) + 2 * e * (exp u * log p)) (by positivity) fun σ hσ => ?_).trans
      (by grw [← small]; linarith)
    have hδ := smul_nonneg (exp_nonneg u) (hV p σ)
    have le := smul_le_smul_of_nonneg_left (below p σ) (exp_nonneg u)
    have spans : Spans (exp u • V p σ) (2 * e * (exp u * log p)) (M u) := by
      obtain mem | large := hp
      · exact (hM.spans_prime p mem u _ (exp_nonneg u) _ hδ le).mono (by rw [whole]; gcongr; linarith)
      · refine (hM.spans u _ hδ).mono ?_
        grw [size_mono le, whole, (div_le_iff₀ he).1 (h₃.trans (log_le_log (by positivity) large))]
        linarith
    refine (spans.lengthMod_sup_le hδ (hM.val_le u) ..).trans (add_le_add_left (count _ _ _ (by positivity) fun τ hτ => ?_) _)
    grw [← whole, ← size_mono le, ← hM.fermat p (hp.imp_right h₄.trans) σ u τ]
    exact lengthMod_mono le_rfl le_rfl (le_sup_of_le (b := f (σ * τ))
      (by simpa [(mem_filter.1 hσ).2, (mem_filter.1 hτ).2] using hr) (inside ..))
  · refine ((hM.spans_prime p (given p good hp) u t ht.le _ (smul_nonneg ht.le (P.nonneg p)) le_rfl).relVal_le fun τ =>
      (Bundle.Sub.red_mono (inside u τ) _).trans (hY _ (mem_univ _))).trans ?_
    rw [size_smul, P.size_eq good.1]
    gcongr
    linarith

end FontaineMazurTheory.Windows
