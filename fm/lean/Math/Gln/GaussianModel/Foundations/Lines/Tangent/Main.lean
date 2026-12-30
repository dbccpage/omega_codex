import Gln.GaussianModel.Foundations.Lines.Frobenius.MainResults
import Gln.GaussianModel.Foundations.Lines.Tangent.NewtonPolygonEdge

namespace GaussianFoundations.Lines.Line
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} {A : Line L r} {A' : Line L r'}

theorem exists_good [Infinite A.Point] [Infinite A'.Point] (sat : A.Saturated A') {Y : L} {w ε : ℝ} {a : ℕ → A.Point} {b : ℕ → A'.Point}
    (hY : Lies {(r, 0), (r', 1)} Y) (ne : Y ≠ ⊥) (l : Y ≤ (A.tripod 0).deg w ⊓ (A'.tripod 1).deg w) (ha : a.Injective) (hb : b.Injective)
    (hε : 0 < ε) (zero : ∀ n, Y ≤ (a n).step 0 ε ⊔ (b n).step 1 ε) : ∃ q hq, ∃ c > 0, A.Good (A'.rescale q hq) c := by
  obtain ⟨x, x', hx, y, y', hy, ⟨C⟩⟩ := Tangent.exists_curve sat hY ne l ha hb hε zero
  obtain ⟨q, hq, c, hc, H⟩ := C.exists_edge
  refine ⟨q, hq, c, hc, Good.congr (good_of (k := 0) (l := 1) (by decide) fun η hη => ?_) (A.hasGraph_about x x' hx)
    (HasGraph.rescale (A'.hasGraph_about y y' hy) q hq)⟩
  obtain ⟨Z, -, ne, terms, deep⟩ := H η hη
  generalize A.about x x' hx = B, A'.about y y' hy = B' at terms deep ⊢
  have h : (r, (0 : Fin 8)) ≠ (r', 1) := by legs
  refine ne_bot_of_le_ne_bot ne (le_inf (le_trans (le_iInf fun u => ?_)
    ((B.tripod 0).flip.total_x_eq_iInf ((B'.tripod 1).rescale q hq).flip.1 h _).ge) ?_)
  · exact deep u ((c - η - u) / q) (by rw [mul_div_cancel₀ _ hq.ne']; linarith)
  · rw [rescale_tripod, Graded.strip, ← Graded.plane_total_deg _ _ h, ← Graded.plane_total_x _ _ h]
    have e := (B.tripod 0).plane_le_eq_lt ((B'.tripod 1).rescale q hq).1 h (a := 1) (b := 1) (.inl one_ne_zero) (c + η)
    simp only [one_mul] at e
    have m := (B'.tripod 1).maps_rescale_snd (B.tripod 0).1 h hq
    rw [← e, ← Grading.inter _ _ _, m.eq _]
    refine Grading.le_of_terms _ fun p hp => ?_
    obtain ⟨h₁, h₂⟩ : c ≤ p.1 + q * p.2 ∧ p.1 + q * p.2 ≤ c + η := terms p hp
    exact ⟨show p.1 + p.2 * q ≤ _ by linarith, show _ ≤ p.1 + p.2 * q by linarith⟩

theorem exists_hasGraph_rescale [A.Closed] [A'.Closed] (hr : r ≠ r') (sat : A.Saturated A') {p : ℕ} (hp : p.Prime) [CharP A.Point p]
    [CharP A'.Point p] : ∃ q hq, A.HasGraph (A'.rescale q hq) := by
  have := Fact.mk hp
  have := Fintype.ofFinite (GaloisField p 6)
  have f (K : Type) [Field K] [IsAlgClosed K] [CharP K p] : GaloisField p 6 →+* K :=
    let _ := ZMod.algebra K p
    (IsAlgClosed.lift : GaloisField p 6 →ₐ[ZMod p] K)
  obtain ⟨ε, hε, Y, w, hY, ne, l, a, b, ha, hb, zero⟩ := Product.exists_curve hr (k := 0) (l := 1) (by decide)
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card p 6 (by decide)]; exact le_trans (by decide) (Nat.pow_le_pow_left hp.two_le 6))
    (f A.Point) (f A'.Point)
  obtain ⟨q, hq, c, hc, g⟩ := exists_good sat hY ne l ha hb hε zero
  have p₀ : (0 : ℝ) < p := mod_cast hp.pos
  have e : (A'.rescale p p₀).rescale q hq = (A'.rescale q hq).rescale p p₀ := by
    simp only [rescale, Tripod.rescale, div_right_comm _ q]
  refine ⟨q, hq, g.hasGraph hc (mod_cast hp.one_lt) (A.hasGraph_of_charP hp p₀ (pow_one _).symm) ?_⟩
  rw [← e]
  exact HasGraph.rescale (A'.hasGraph_of_charP hp p₀ (pow_one _).symm) q hq

end GaussianFoundations.Lines.Line
