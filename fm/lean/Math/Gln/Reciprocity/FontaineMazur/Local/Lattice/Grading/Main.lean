import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.Defs
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.Bases
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.BarycentreAverager

open Real FontaineMazurTheory.Fine FontaineMazurTheory.Traces
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice

variable {Λ : DepthSpace} (G : Ground Λ) [Registers G] {I ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Scale I}
  {R A V : I → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, Fintype (V i)] {M : I → ℕ} [∀ i, NeZero (M i)]

theorem IsDigitSet.exists_isGraded {D : ∀ i, Set (Digit (R i) (M i))} {N} (h : IsDigitSet S D N) (kind : Bool)
    {ϖ d : ∀ i, R i} (nil : ∀ i, IsNilpotent (ϖ i)) (small : S.Small fun i => log (Nat.card (R i ⧸ Ideal.span {d i})))
    {b : ∀ i, ι × ι → Matrix ι ι (R i)} (spans : ∀ i (m : Matrix ι ι (R i)), d i • m ∈ Submodule.span (R i) (Set.range (b i)))
    {a : ∀ i, V i → Mat ι (R i)} (mild : MildMat (S.comap Sigma.fst) fun j : Σ i, V i => a j.1 j.2)
    {cls : ∀ i, V i → ι × ι} (near : ∀ i k, ∃ m : Matrix ι ι (R i), (a i k).map Prod.fst = b i (cls i k) + (ϖ i * d i) • m) :
    ∃ κ, IsGraded G S kind D (N kind) a cls κ := by
  choose ψ axis eq using fun j : Σ i, V i => Grading.exists_isAxis (b j.1) (nil j.1) (spans j.1) (near j.1 j.2)
  obtain ⟨e, short, κ, gauge, sharp, deg⟩ := Grading.exists_coordinates G.points small spans h.approx (h.complement kind)
    Sigma.fst mild (fun j => (axis j).unit) eq
  have size := ((h.complement kind).size h.approx).const_mul (Fintype.card (ι × ι))
  refine ⟨fun i k => κ ⟨i, k⟩, gauge, fun _ => sharp, (size.comap _).mono fun ⟨i, k⟩ => ?_,
    _, (size.add (S.small_const (2 * Fintype.card (ι × ι)))).add short.small, fun i d apart bal η hη => ?_⟩
  · rw [← Grading.relabel_datum G.points (e i), Points.mass_relabel, (deg ⟨i, k⟩).mass, Grading.logIndex_layer, neg_add_eq_sub, ← mul_sub,
      abs_mul, Nat.abs_cast, abs_sub_comm]
  · obtain ⟨m, w, bar⟩ := Grading.exists_barycentreData G (Reg ι (R i) (M i)) apart bal.1 (Fintype.card (ι × ι))
    have key := (m.comap (e i)).graded (N := N kind i) (ε := (1 + log (Nat.card (Reg ι (R i) (M i))))⁻¹) (nil i) (fun k => axis ⟨i, k⟩)
      (fun j => by simp only [Grading.BarycentreData.comap_w, w, ← Finset.mul_sum, NNReal.coe_natCast]; convert bal.2 j)
      (fun k => deg ⟨i, k⟩) (η := G.points.relabel (e i).symm η) (by
        rw [Grading.BarycentreData.comap_bar, bar, hη]
        refine congrArg _ (congrArg _ (funext fun k => ?_))
        rw [Points.relabel_smul, Grading.relabel_datum, smul_inv_smul₀ (by simp)])
    rw [Nat.card_congr (e i), mul_assoc] at key
    refine (Grading.norm_sq_add_le G.points (e i) η _ (key.trans (mul_le_of_le_one_right (by positivity)
      (inv_mul_le_one_of_le₀ (by simp) (by positivity))))).trans ?_
    rw [Points.norm_infoMod_sq, Grading.logIndex_layer]
    grw [← le_abs_self]
    linarith

theorem IsSharp.small_inner (P : Points) {κ κ' : ∀ i, A i → ℕ} {K : ∀ i, Set (A i)} (h : IsSharp S κ K)
    (uniform : ∀ i, IsUniform (κ i)) (h' : S.IsGauge κ' K) :
    S.Small fun i => -⟪P.noise (κ i), P.info (κ' i)⟫ := Grading.small_inner P h uniform h'

end FontaineMazurTheory.Local.Lattice
