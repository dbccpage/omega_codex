import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase.Tensor
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Defs

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Phase
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {n p₀ q : ℕ} {ψ : AddChar (Adele k) Circle}
  {v w : Place k} {a b : G k n}

theorem sub_one_apply (a : G k n) (i j) (v : Place k) : ((a.1 - 1) i j).2 v = (a i j).2 v - ((1 : G k n) i j).2 v := rfl

def IwahoriAt (p₀ q : ℕ) (a : G k n) (v : Place k) : Prop := HasOrder a v 0 ∧ ∀ i j : Fin n,
  Valued.v (((a.1 - 1) i j).2 v) ≤ Valued.v (((1 : ℕ) : Adele k).2 v) ∧
  (j ≤ i → Valued.v (((a.1 - 1) i j).2 v) ≤ Valued.v ((p₀ : Adele k).2 v)) ∧
  (i.1 + 1 = n → Valued.v (((a.1 - 1) i j).2 v) ≤ Valued.v ((q : Adele k).2 v))

theorem mem_iwahori_iff : a ∈ iwahori k n p₀ q ↔ Agree a 1 none ∧ ∀ v, IwahoriAt p₀ q a v := by
  rw [agree_none_iff, map_one]
  exact ⟨fun h => ⟨h.1.1, fun v => ⟨h.1.2.1 v, fun i j => ⟨h.1.2.2 i j v, fun e => h.2.1 i j e v, fun e => h.2.2 i j e v⟩⟩⟩,
    fun h => ⟨⟨h.1, fun v => (h.2 v).1, fun i j v => ((h.2 v).2 i j).1⟩, fun i j e v => ((h.2 v).2 i j).2.1 e,
      fun i j e v => ((h.2 v).2 i j).2.2 e⟩⟩

theorem IwahoriAt.of_agree (h : IwahoriAt p₀ q a v) (e : Agree b a (some v)) : IwahoriAt p₀ q b v :=
  ⟨h.1.of_agree e, fun i j => by simpa only [sub_one_apply, e i j] using h.2 i j⟩

theorem iwahoriAt_one : IwahoriAt p₀ q (1 : G k n) v := ⟨hasOrder_one v, fun i j => by simp⟩

theorem part_mem_iwahori (S) (h : a ∈ iwahori k n p₀ q) : part S a ∈ iwahori k n p₀ q := by
  rw [mem_iwahori_iff] at h ⊢
  refine ⟨?_, fun v => ?_⟩
  · by_cases e : none ∈ S
    exacts [(agree_part e a).trans h.1, agree_part_one e a]
  · by_cases e : some v ∈ S
    exacts [(h.2 v).of_agree (agree_part e a), iwahoriAt_one.of_agree (agree_part_one e a)]

variable (n) in
def realAt (v : Place k) : Subgroup (G k n) := real k n ⊓ SubgroupAtPlaces k n {w | under w = below v}

variable [IsImaginaryQuadratic k]

theorem val_real_eq (hv : bar v ≠ v) (hw : below w = below v) {x : Adele k} (h : x ∈ realAdeles k) :
    Valued.v (x.2 w) = Valued.v (x.2 v) := by
  by_cases z : x.2 v = 0
  · simp [z, real_eq_zero h z hw]
  obtain ⟨l, hl⟩ := exists_real_ord h z
  have d := not_dvd_discr_of_split hv
  rw [hl w hw, hl v rfl, val_below_of_unramified d, ← hw, val_below_of_unramified (hw ▸ d)]

theorem entry_eq_of_realAt (ha : a ∈ realAt n v) (hb : b ∈ realAt n v) {i j} (h : (a i j).2 v = (b i j).2 v) : a i j = b i j := by
  have ne : (none : Option (Place k)) ∉ {w | under w = below v} := (prime_below v).ne_zero.symm
  refine adele_ext ((ha.2 none ne i j).trans (hb.2 none ne i j).symm) fun w => ?_
  by_cases e : below w = below v
  · exact sub_eq_zero.1 (real_eq_zero (sub_mem (mem_real_iff.1 ha.1 i j) (mem_real_iff.1 hb.1 i j)) (sub_eq_zero.2 h) e)
  · exact (ha.2 (some w) e i j).trans (hb.2 (some w) e i j).symm

theorem exists_realAt (hv : bar v ≠ v) (g : G k n) : ∃ a ∈ realAt n v, Agree a g (some v) := by
  classical
  obtain ⟨f, -, hf, hf'⟩ := exists_realLift hv
  have loc (x) : f x = idem {w | under w = below v} * f x := by rw [← hf' _ (hf x).1, (hf x).2]
  let L : Matrix (Fin n) (Fin n) (v.adicCompletion k) →* Matrix (Fin n) (Fin n) (Adele k) :=
    { toFun x := 1 + (x - 1).map f
      map_one' := by simp
      map_mul' x y := by
        have : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by noncomm_ring
        rw [this, Matrix.map_add _ (map_add f), Matrix.map_add _ (map_add f), Matrix.map_mul]
        noncomm_ring }
  have hL (i j) : Units.map L (locPart v g) i j = (1 : G k n) i j + f ((g i j).2 v - ((1 : G k n) i j).2 v) := by
    by_cases e : i = j <;> simp [L, e]
  refine ⟨Units.map L (locPart v g), ⟨mem_real_iff.2 fun i j => ?_, fun w hw => ?_⟩, fun i j => ?_⟩
  · exact hL i j ▸ add_mem (mem_real_iff.1 (one_mem _) i j) (hf _).1
  · cases w <;> intro i j <;> rw [hL, loc]
    · rw [Prod.fst_add, Prod.fst_mul, idem_fst, ite_eq_right hw, zero_mul, add_zero]
    · rw [Prod.snd_add, Prod.snd_mul, fin_add_apply, fin_mul_apply, idem_snd, ite_eq_right hw, zero_mul, add_zero]
  · rw [hL, Prod.snd_add, fin_add_apply, (hf _).2, add_sub_cancel]

theorem mem_iwahori_of_realAt (hv : bar v ≠ v) (ha : a ∈ realAt n v) (h : IwahoriAt p₀ q a v) : a ∈ iwahori k n p₀ q := by
  refine mem_iwahori_iff.2 ⟨ha.2 none (prime_below v).ne_zero.symm, fun w => ?_⟩
  by_cases e : below w = below v
  swap; exact iwahoriAt_one.of_agree (ha.2 (some w) e)
  have r := mem_real_iff.1 ha.1
  have r1 (i j) : (a.1 - 1) i j ∈ realAdeles k := sub_mem (r i j) (mem_real_iff.1 (one_mem _) i j)
  have rd : a.1.det ∈ realAdeles k := by
    obtain ⟨b, rfl⟩ := ha.1
    exact (RingHom.map_det (realAdeles k).subtype b.1) ▸ b.1.det.2
  simpa only [IwahoriAt, HasOrder, Divides, val_real_eq hv e (r _ _), val_real_eq hv e (r1 _ _), val_real_eq hv e rd,
    val_real_eq hv e (natCast_mem _ _)] using h

theorem affine_of_real (hψ : IsChar p₀ ψ) (ha : a ∈ real k n) : affine ψ p₀ a = 1 := by
  rw [affine, generic_of_real hψ ha, hψ.real, Circle.coe_one, one_mul]
  exact mul_mem (by simpa using ratCast_mem_realAdeles (k := k) (p₀ : ℚ)⁻¹)
    (sum_mem fun i _ => sum_mem fun j _ => mem_real_iff.1 ha i j)

theorem bijOn_part (hv : bar v ≠ v) (P : Fin n → Fin n → Prop) :
    Set.BijOn (part {some v}) ({g : G k n | ∀ i j, P i j → g i j = (1 : G k n) i j} ∩ realAt n v)
      ({g : G k n | ∀ i j, P i j → g i j = (1 : G k n) i j} ∩ SubgroupAtPlaces k n {some v}) := by
  have ag (g : G k n) := agree_part (S := {some v}) rfl g
  refine ⟨fun g hg => ⟨fun i j h => ?_, part_mem_At _ _⟩, fun a ha b hb e => ?_, fun g hg => ?_⟩
  · simp [coe_part, hg.1 i j h]
  · exact Units.ext (Matrix.ext fun i j => entry_eq_of_realAt ha.2 hb.2 (by rw [← ag a i j, ← ag b i j, e]))
  obtain ⟨a, ha, e⟩ := exists_realAt hv g
  refine ⟨a, ⟨fun i j h => entry_eq_of_realAt ha (one_mem _) (by rw [e i j, hg.1 i j h]), ha⟩, ext_agree fun w => ?_⟩
  rcases eq_or_ne w (some v) with rfl | ne
  exacts [(ag a).trans e, (agree_part_one (S := {some v}) ne a).trans (hg.2 w ne).symm]

theorem exists_period_eq_inner (hv : bar v ≠ v) : ∃ c : ℝ, 0 ≤ c ∧ ∀ Φ : G k n → ℂ, Continuous Φ → IsLocal (some v) Φ →
    LeftInv (unipotent k n ∩ atPlaces n {some v}) Φ →
    ∫ g, Φ g ∂periodMeasure (below v) = c * ∫ g, Φ g ∂innerMeasure (some v) := by
  have closed : IsClosed (corner k n ∩ atPlaces n {some v}) := isClosed_Corner.inter (isClosed_At _)
  have shape (S : Set (G k n)) : unipotent k n ∩ (corner k n ∩ S) =
      {g : G k n | ∀ i j : Fin n, j ≤ i ∨ (i.1 + 1 = n ∨ j.1 + 1 = n) → g i j = (1 : G k n) i j} ∩ S :=
    Set.ext fun g => ⟨fun h => ⟨fun i j e => e.elim (h.1 i j) (h.2.1 i j), h.2.2⟩,
      fun h => ⟨fun i j e => h.1 i j (.inl e), fun i j e => h.1 i j (.inr e), h.2⟩⟩
  have Q := (isQuot_kirillov_real n {w : Option (Place k) | under w = below v}).map (part {some v}) (continuous_part _)
    (H₁ := unipotent k n ∩ (corner k n ∩ atPlaces n {some v})) (isClosed_Uni.inter closed) closed
    (by rw [shape, shape]; exact (bijOn_part hv _).image_eq) (bijOn_part hv _)
  obtain ⟨c, -, same⟩ := Q.unique (isQuot_kirillov n {some v})
  refine ⟨c, c.2, fun Φ cont loc inv => ?_⟩
  have := same.integral cont.measurable fun u hu => inv u ⟨hu.1, hu.2.2⟩
  rw [integral_map (continuous_part _).aemeasurable cont.aestronglyMeasurable, integral_smul_nnreal_measure] at this
  simpa [local_part (S := {some v}) loc rfl, NNReal.smul_def, periodMeasure, innerMeasure] using this

end AutomorphicGLn.Family.Spectral.Phase
