import Gln.Reciprocity.FontaineMazur.Cover.Square.Dimension
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.PositiveNullDivisor
import Gln.Reciprocity.FontaineMazur.Cover.Square.QuotientSlopeEstimates
import Gln.Reciprocity.FontaineMazur.Cover.Square.Diagonal
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Shift

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ}

theorem IsWeakCurve.exists_slopeDeficit_square_le {E E' T : Bundle Λ} {d d' e c s M : ℝ} {S S'} {D Δ : Pt K → ℝ}
    (h : IsWeakCurve V d S) (h' : IsWeakCurve V d' S') (t : Tensor E E' T) (hΔ : IsBump Δ) (hD : IsDivisor D)
    (le : deg D + deg Δ ≤ d') (fin : (t.square S S' Δ).FinDeg) (finD : (S' D).FinDeg) (pos : 0 < e) (hc : 0 ≤ c)
    (hM : s - c ≤ -M + -M) :
    ∃ θ > 0, ∀ x L ψ, IsDivisor L → IsBump ψ → (∀ y, ψ y ≤ θ) → (∀ y, ψ y ≠ 0 → dist y x ≤ θ) → deg (L + ψ) ≤ d →
      SlopesGE Bundle.Sub.deg ⊥ (S L) (-M) → (S (L + ψ)).FinDeg →
      (∀ y, ψ y ≠ 0 → SlopesGE Bundle.Sub.deg ⊥ (S' (D + left x Δ)) (-M)) →
      slopeDeficit Bundle.Sub.deg (t.square S S' Δ ⊔ t.left (S (L + ψ)) ⊓ t.right (S' D))
          (t.square S S' Δ ⊔ t.left (S L) ⊓ t.right (S' D)) s ≤
        t.productDeficit (S (L + ψ)) (S L) (S' (D + left x Δ)) (S' D) s +
          (c * (val (t.square S S' Δ ⊔ t.left (S L) ⊓ t.right (S' D)) - val (S L) * (deg Δ / d' - e)) -
          c * (val (t.square S S' Δ ⊔ t.left (S (L + ψ)) ⊓ t.right (S' D)) - val (S (L + ψ)) * (deg Δ / d' - e))) := by
  obtain ⟨θ, hθ, leading⟩ := h.exists_relVal_square_le h' t hΔ (div_pos pos h.pos)
  refine ⟨θ, hθ, fun x L ψ hL hψ low close room ge finL ge' => ?_⟩
  obtain rfl | ne := eq_or_ne ψ 0
  · simp only [add_zero, sub_self, slopeDeficit_self, slopeDeficit_nonneg]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 ne
  have hx := (hΔ.left x).isDivisor
  have degD : deg (D + left x Δ) = deg D + deg Δ := by rw [hD.deg_add hx, deg_left]
  have degL := hL.deg_add hψ.isDivisor
  refine (t.slopeDeficit_slab_quotient_le fin ⟨h.add_le_left hL hψ.isDivisor, finL, ge.finDeg_right⟩
    ⟨h'.add_le_left hD hx, (ge' y hy).finDeg_right, finD⟩ hc ((t.slopesGE_bot ge (ge' y hy)).mono hM)).trans ?_
  grw [leading x ψ hψ low close L D hL hD]
  rw [h.val_eq_div (hL.add hψ.isDivisor) room, h.val_eq_div hL (by linarith [hψ.isDivisor.deg_nonneg]),
    h'.val_eq_div (hD.add hx) (by linarith), h'.val_eq_div hD (by linarith [hΔ.isDivisor.deg_nonneg]), degD, degL]
  exact le_of_eq (by ring)

theorem HasBoundedSlopes.slopeDeficit_jets_le (bounded : HasBoundedSlopes G V) (R : ℝ) :
    ∃ C > 0, ∀ {E E' T : Bundle Λ} (t : Tensor E E' T) {d d' S S'}, IsWeakCurveIn G V d S → IsWeakCurveIn G V d' S' →
    ∀ {u τ τ'} {A B D : Pt K → ℝ}, 0 < τ → 0 < τ' → IsSmall u R τ A → IsSmall u R τ B → IsSmall u R τ' D →
    C * τ' < d' → d' + C * (τ + τ') < d → ∀ s, ∀ ε > 0, ∀ᶠ v in atBot, ∀ᶠ Δ in thin K, IsTest Δ → ∃ θ > 0,
    ∀ (n : ℕ) (L : ℕ → Pt K → ℝ) (x : ℕ → Pt K), L 0 = A → L n = B → (∀ i ≤ n, IsSmall u R τ (L i)) →
      (∀ i < n, L i ≤ L (i + 1)) → (∀ i < n, ∀ y, L (i + 1) y - L i y ≤ θ) →
      (∀ i < n, ∀ y, L (i + 1) y - L i y ≠ 0 → dist y (x i) ≤ θ) →
      slopeDeficit Bundle.Sub.deg (S (B + D)) (S (A + D)) s ≤ ε + d' / deg Δ * ∑ i ∈ .range n,
        t.productDeficit (S (base (d' • translate v Weil.bell) + L (i + 1))) (S (base (d' • translate v Weil.bell) + L i))
          (S' (D + left (x i) Δ)) (S' D) s := by
  obtain ⟨X, _, _⟩ := law.exists_along
  obtain ⟨C, hC, bound⟩ := bounded (|R| + 2)
  have hR : R ≤ |R| + 2 := by linarith [le_abs_self R]
  refine ⟨2 * C + 2 * |R|, by positivity, fun {E E' T} t {d d' S S'} h h' {u τ τ' A B D} hτ hτ' hA hB hD lt' lt s ε pos => ?_⟩
  have hd := h.pos
  have hd' := h'.pos
  have := h.isSpace
  have := h'.isSpace
  have p₁ := mul_pos hC hτ
  have p₂ := mul_pos hC hτ'
  have p₃ := mul_nonneg (abs_nonneg R) hτ.le
  have p₄ := mul_nonneg (abs_nonneg R) hτ'.le
  by_cases le : A ≤ B
  swap
  · refine .of_forall fun _ => .of_forall fun _ _ => ⟨1, one_pos, fun n L _ e₀ eₙ _ mono _ _ => (le ?_).elim⟩
    rw [← e₀, ← eₙ, ← sub_nonneg, ← Finset.sum_range_sub]
    exact Finset.sum_nonneg fun i hi => sub_nonneg.2 (mono i (Finset.mem_range.1 hi))
  have adm {L} (hL : IsSmall u R τ L) : Admissible (d - d') (L + D) :=
    ((hL.add hD).mono (le_abs_self R) le_rfl).admissible (abs_nonneg R) (by linarith)
  have room {L : Pt K → ℝ} (hL : IsSmall u R τ L) : deg L + deg D < d - d' :=
    hL.isDivisor.deg_add hD.isDivisor ▸ (adm hL).deg_lt (hL.add hD).isDivisor.integrable
  have D0 := hD.isDivisor.deg_nonneg
  have ltD : deg D < d' := ((hD.mono (le_abs_self R) le_rfl).deg_le (abs_nonneg R)).trans_lt (by linarith)
  have fin {L} (hL : IsSmall u R τ L) : (S (L + D)).FinDeg :=
    (bound h (add_pos hτ hτ') ((hL.add hD).mono hR le_rfl) (by linarith)).1.finDeg_right
  obtain ⟨M, hM, M₁, M₂⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop (C * τ * exp u + 1)).and
    (eventually_ge_atTop (C * (τ' + τ') * exp u)))).exists
  have ge' {F} (hF : IsSmall u (|R| + 2) (τ' + τ') F) : SlopesGE Bundle.Sub.deg ⊥ (S' F) (-M) :=
    (bound h' (add_pos hτ' hτ') hF (by linarith)).1.mono (neg_le_neg M₂)
  have geD := ge' (hD.mono hR (by linarith))
  have jets : FinLE (S (B + D)) (S (A + D)) :=
    ⟨h.anti (hA.add hD).isDivisor (hB.add hD).isDivisor (add_le_add le le_rfl), fin hB, fin hA⟩
  obtain ⟨C', transfer⟩ := t.exists_mul_slopeDeficit_le jets s (add_nonneg hM hM) (half_pos pos)
  obtain ⟨c, hc, large⟩ := exists_ge_ge 0 (s + M + M)
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (half_pos pos) (C' + 3 * c)
  filter_upwards [(tendsto_exp_atBot.const_mul d').eventually_le_const (u := min η 1) (by simpa)] with v low
  rw [le_min_iff] at low
  have null := Weil.isNullDivisor_bell.translate v
  have one : Weil.deg (translate v Weil.bell) = 1 := by rw [Weil.deg_translate, Weil.deg_bell]
  have weight (r : ℝ) : Weil.wt (r • translate v Weil.bell) = r * exp v := by
    rw [Weil.wt_smul, Weil.wt_translate, Weil.wt_bell, mul_one]
  generalize translate v Weil.bell = b at *
  have hb : BaseCurve.IsDivisor b := ⟨null.nonneg, null.isNull.regular.integrable⟩
  have div {r : ℝ} (hr : 0 ≤ r) : IsDivisor (base (r • b) : Pt K → ℝ) := hb.base.smul hr
  have degree (r : ℝ) : Weil.deg (r • b) = r := by rw [Weil.deg_smul, one, mul_one]
  have ge {L} (hL : IsSmall u R τ L) : SlopesGE Bundle.Sub.deg ⊥ (S (base (d' • b) + L)) (-M) := by
    obtain ⟨_, _, _, shift, weak⟩ := h.exists_shift (null.smul hd'.le) (by rw [degree]; linarith)
    exact ((shift.slopesGE_bot_iff hL.isDivisor).1 (bound weak hτ (hL.mono hR le_rfl) (by rw [degree]; linarith)).1).mono
      (by rw [weight]; linarith)
  have degL {L : Pt K → ℝ} (hL : IsSmall u R τ L) : deg (base (d' • b) + L) = d' + deg L := by
    rw [(div hd'.le).deg_add hL.isDivisor, deg_base, degree]
  have valL {L} (hL : IsSmall u R τ L) : val (S (base (d' • b) + L)) = val (S (L + D)) + (deg D - d') / d := by
    have e := hL.isDivisor.deg_add hD.isDivisor
    rw [h.val_eq_div ((div hd'.le).add hL.isDivisor) (by linarith [degL hL, room hL]),
      h.val_eq_div (hL.add hD).isDivisor (by linarith [room hL]), degL hL, e]
    ring
  have near {L} (hL : IsSmall u R τ L) :=
    bounded.eventually_dist_square_sup_le h.1 h' t hb one hL.isDivisor hD.isDivisor (adm hL) ltD hη
  filter_upwards [near hA, near hB, bounded.eventually_isDiagonal_square h.1 h' t X one_pos, thin_isBump, thin_deg_pos,
    thin_deg_lt (sub_pos.2 ltD), thin_isSmall one_pos hτ'] with Δ nearA nearB diagonal hΔ posΔ ltΔ isSmall test
  have hU := (diagonal test).1
  have hζ : 0 < deg Δ / d' := by positivity
  obtain ⟨θ, hθ, slab⟩ := h.exists_slopeDeficit_square_le h'.1 t hΔ hD.isDivisor (by linarith) hU.1 geD.finDeg_right
    (mul_pos hη hζ) hc (s := s) (M := M) (by linarith)
  refine ⟨min θ 1, by positivity, fun n L x e₀ eₙ hL mono thin close => ?_⟩
  have flag {L L'} (hL : IsSmall u R τ L) (hL' : IsSmall u R τ L') (le : L ≤ L') := t.finLE_sup_inf hU.1
    ⟨h.anti ((div hd'.le).add hL.isDivisor) ((div hd'.le).add hL'.isDivisor) (add_le_add le_rfl le),
      (ge hL').finDeg_right, (ge hL).finDeg_right⟩ geD.finDeg_right
  let N (L : Pt K → ℝ) := t.square S S' Δ ⊔ t.left (S (base (d' • b) + L)) ⊓ t.right (S' D)
  let f (L : Pt K → ℝ) := c * (val (N L) - val (S (base (d' • b) + L)) * (deg Δ / d' - η * (deg Δ / d')))
  have step (i) (hi : i < n) : slopeDeficit Bundle.Sub.deg (N (L (i + 1))) (N (L i)) s ≤
      t.productDeficit (S (base (d' • b) + L (i + 1))) (S (base (d' • b) + L i)) (S' (D + left (x i) Δ)) (S' D) s +
        (f (L i) - f (L (i + 1))) := by
    have hψ := (hL _ hi).sub (hL i hi.le) (mono i hi)
    have := slab (x i) _ _ ((div hd'.le).add (hL i hi.le).isDivisor) hψ.isBump
      (fun y => (thin i hi y).trans (min_le_left ..)) fun y hy => (close i hi y hy).trans (min_le_left ..)
    rw [add_add_sub_cancel] at this
    refine this (by linarith [degL (hL (i + 1) hi), room (hL (i + 1) hi)]) (ge (hL i hi.le)) (ge (hL _ hi)).finDeg_right
      fun y hy => ge' ((hD.mono hR le_rfl).add ((((isSmall test).left (x i)).recentre u).mono ?_ le_rfl))
    rw [add_zero]
    linarith [hψ.livesNear y hy, (Pt.abs_u_sub_le ..).trans ((close i hi y hy).trans (min_le_right ..)),
      abs_sub_le (x i).u y.u u, abs_sub_comm (x i).u y.u, le_abs_self R]
  have sum := (slopeDeficit_le_sum Bundle.Sub.deg (A := fun i => N (L i))
    (fun i hi => flag (hL i hi.le) (hL _ hi) (mono i hi)) s).trans
      (Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi))
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' fun i => f (L i)] at sum
  simp only [e₀, eₙ] at sum
  have spare : 0 ≤ d' - deg Δ := by linarith
  have valZ : val (S' (base ((d' - deg Δ) • b))) = deg Δ / d' := by
    rw [h'.val_eq_div (div spare) (by rw [deg_base, degree]; linarith), deg_base, degree, sub_sub_cancel]
  have apart := h.disjoint_square h'.1 t hΔ (div spare) (by rw [deg_base, degree, sub_add_cancel])
  have key := transfer hU (((h'.slopesGE_null (null.smul spare)).mono (b := -η)
      (by rw [weight]; linarith [mul_pos posΔ (exp_pos v)])).degGE.mono (by rw [valZ, neg_mul]))
    (valZ ▸ hζ) apart ((t.slopesGE_bot (ge hB) geD).mono (neg_add ..).le) (flag hA hB le) (nearB test) (nearA test)
  have ends : f A - f B ≤ c * (3 * (η * (deg Δ / d'))) := by
    have vA := (abs_le.1 ((abs_val_sub_val_le ..).trans (nearA test))).2
    have vB := (abs_le.1 ((abs_val_sub_val_le ..).trans (nearB test))).1
    rw [t.val_sup_inf_of_disjoint apart, valZ] at vA vB
    have : val (S (A + D)) - val (S (B + D)) ≤ 1 :=
      (sub_le_self _ (CompleteMetricLattice.val_nonneg _)).trans ((val_mono le_top).trans h.dim_eq.le)
    simp only [f, N, valL hA, valL hB, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right this (mul_pos hη hζ).le]) hc
  rw [valZ] at key
  refine le_of_mul_le_mul_left ?_ hζ
  rw [mul_add, ← inv_div (deg Δ) d', mul_inv_cancel_left₀ hζ.ne']
  linarith [mul_le_mul_of_nonneg_right small.le hζ.le]

end FontaineMazurTheory.Cover
