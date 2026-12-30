import Gln.Reciprocity.FontaineMazur.Fibres.Curve.SheetDivisors
import Gln.Reciprocity.FontaineMazur.BaseCurve.ExactHeights
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact
import Gln.Reciprocity.FontaineMazur.WeilPairing.ExplicitFormula

noncomputable section

open MeasureTheory Real Set MetricLattice

namespace FontaineMazurTheory.Fibres

open Cover Bundle

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] [SheetGroup K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {Q : Form K} {E : Bundle Λ} {b : ℝ} {S : (Pt K → ℝ) → E.Sub}
  {L D D' : Pt K → ℝ}

variable (V Q b S) in
structure Scaled : Prop where
  pos : 0 < b
  val_eq : ∀ {D}, IsDivisor D → val (S D) = max (1 - deg D) 0
  map_sup : ∀ {D D'}, IsDivisor D → IsDivisor D' → S (D ⊔ D') = S D ⊓ S D'
  fermat : ∀ {p : ℕ} {g : K} {j : ℤ} {δ : ℝ} {L D D'}, j ≠ 0 → 0 ≤ δ → IsDivisor L → IsDivisor D → IsDivisor D' →
    Admissible 1 (L + D') → Dominates (Pt.frob p g ^ j) δ D D' →
    (S (L + D)).red ((b * δ) • V p g) ≤ (S (L + D')).red ((b * δ) • V p g)
  slopesLE : ∀ {L D} {a : ℝ}, IsTestDivisor L → IsTestDivisor D → Admissible 1 (L + D) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → x.freq - (Q L x + t * Q D x) ≤ a) →
    SlopesLE Sub.deg (S (L + D)) (S L) (b * a)
  slopesLE_base : ∀ {N}, Weil.Regular N → 0 ≤ N → SlopesLE Sub.deg ⊥ (S (base N)) (-(b * Weil.wt N))
  le_deg_base : ∀ {N}, Weil.Regular N → 0 ≤ N → Weil.deg N ≤ 1 →
    -(b * ((1 - Weil.deg N) * Weil.wt N + Weil.Q N)) ≤ (S (base N)).deg

theorem scaled_of_isCurve {μ : FrobeniusLaw K} {U : Cover.Places P μ} (h : IsCurve U Q 1 S)
    (eq : ∀ p g, V p g = U.above p {g}) (pos : 0 < b) :
    Scaled V Q b fun D => S (left (.central (log b)) D) := by
  set c : Pt K := .central (log b) with hc
  have freq : c.freq = b := exp_log pos
  have left_base (N : ℝ → ℝ) : left c (base N) = base (translate (log b) N) := by
    ext x; simp [left, base, hc, neg_add_eq_sub]
  have adm {D : Pt K → ℝ} : Admissible 1 D → Admissible 1 (left c D) := fun ⟨N, int, le, lt⟩ =>
    ⟨translate (log b) N, int.comp_sub_right _, left_base N ▸ fun x => le _, by rwa [Weil.deg_translate]⟩
  have left_mul (D : Pt K → ℝ) (x : Pt K) : left c D (c * x) = D x := by simp [left]
  refine ⟨pos, fun {D} hD => ?_, fun hD hD' => h.map_sup (divisor_left hD c) (divisor_left hD' c), ?_, ?_,
    fun hN h0 => ?_, fun {N} hN h0 le => ?_⟩
  · have : deg (left c D) = deg D := integral_mul_left_eq_self D c⁻¹
    simpa [this] using h.val_eq (divisor_left hD c)
  · intro p g j δ L D D' hj hδ hL hD hD' ha dom
    obtain rfl | hδ := hδ.eq_or_lt
    · simp
    by_cases good : μ.Good p
    · rw [eq]
      refine h.fermat good hj (mul_pos pos hδ) (measurableSet_singleton g) (divisor_left hL c)
        (divisor_left hD c) (divisor_left hD' c) (adm ha) ?_
      rintro g rfl y
      obtain ⟨x, rfl⟩ := mul_left_surjective c y
      dsimp only
      rw [← mul_assoc (_ ^ j), ← Pt.central_mul_comm, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left, Pt.frequency_mul c, Pt.frequency_mul c, freq,
        ← mul_min_of_nonneg _ _ pos.le, mul_div_mul_left _ _ pos.ne']
      exact dom x
    · have : 0 = V p g := Depth.eq_of_le_of_size_le (V.nonneg p g) (by
        simp [eq, U.size_above p (measurableSet_singleton g), μ.measure_eq_zero good])
      simp [← this]
  · intro L D a hL hD ha le
    refine h.slopesLE (L := left c L) (D := left c D) ⟨test_left hL.1 c, fun x => hL.2 (c⁻¹ * x)⟩
      ⟨test_left hD.1 c, fun x => hD.2 (c⁻¹ * x)⟩ (adm ha) fun t ht y => ?_
    obtain ⟨x, rfl⟩ := mul_left_surjective c y
    dsimp only
    rw [left_mul, Q.map_left hL.1, Q.map_left hD.1, Pt.frequency_mul, freq]
    intro hx
    nlinarith [le t ht x hx]
  · simpa [left_base, Weil.wt_translate, exp_log pos] using
      h.slopesLE_sections_base (hN.translate (log b)) fun u => h0 (u - log b)
  · have := (h.isBaseCurve.degGE (hN.translate (log b)) (fun u => h0 (u - log b)) (by rwa [h.dim_eq, Weil.deg_translate])).le
    have one (N : ℝ → ℝ) : right (.central (log 1) : Pt K) (base N) = base N := by ext x; simp [right, base]
    simp only [one, BaseCurve.exactHeight, h.dim_eq, Weil.deg_translate, Weil.wt_translate, Weil.Q_translate,
      exp_log pos] at this
    simp only [left_base]
    linarith

namespace Scaled

variable (h : Scaled V Q b S)
include h

theorem anti (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ D') : S D' ≤ S D := by
  rw [← sup_eq_right.2 le, h.map_sup hD hD']; exact inf_le_left

theorem relVal_le (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ D') :
    relVal (S D) (S D') ≤ deg D' - deg D := by
  have : deg D ≤ deg D' := integral_mono hD.2 hD'.2 le
  rw [relVal_of_ge (h.anti hD hD' le), h.val_eq hD, h.val_eq hD']
  grind

theorem inf_le {ι : Type*} (s : Finset ι) {F : ι → Pt K → ℝ} (hF : ∀ i, IsDivisor (F i)) (hL : IsDivisor L)
    (hD : IsDivisor D) (le : ∀ x, D x ≤ L x ∨ ∃ i ∈ s, D x ≤ F i x) : S L ⊓ s.inf (fun i => S (F i)) ≤ S D := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty => exact inf_le_left.trans (h.anti hD hL fun x => by simpa using le x)
  | insert i s _ ih =>
    rw [Finset.inf_insert, ← inf_assoc, ← h.map_sup hL (hF i)]
    exact ih (divisor_sup hL (hF i)) fun x => by simpa [or_assoc] using le x

theorem add_eq_inf (hD : IsDivisor D) (hD' : IsDivisor D') (apart : ∀ x, D x = 0 ∨ D' x = 0) :
    S (D + D') = S D ⊓ S D' := by
  rw [← h.map_sup hD hD']
  congr 1; ext x
  obtain e | e := apart x
  · simpa [e] using hD'.1 x
  · simpa [e] using hD.1 x

end Scaled

end FontaineMazurTheory.Fibres
