import Gln.Reciprocity.FontaineMazur.WittVectors.LinearEquationWindows
import Gln.Reciprocity.FontaineMazur.WittVectors.PeriodShift
import Gln.Reciprocity.FontaineMazur.WittVectors.TeichmullerContact
import Gln.Reciprocity.FontaineMazur.WittVectors.Vectors

noncomputable section

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Filter Topology
  Module LatticeBox FiltrationCone LocalFrame ResiduePoint
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

open FontaineMazurTheory.Window IsDedekindDomain

variable {F O : Type} [Field F] [NumberField F] [CommRing O] {X : FiltrationCone F} {σ : O →+* 𝓞 F} {k N : ℕ} {u e : ℝ}
  {J J' : Ideal O} {δ : ℝ≥0} {c : ℤ}

variable (X σ) in
def graphAt (p : ℕ) (u : ℝ) (b : Fin k → O) (E : SampleSpace → Fin 2 → ZMod N) : X :=
  X.digitPoint (periods p k Unit u) (forms σ (graphRow b) ∘ E)

def lineValue (c : ℤ) (v : Fin 2 → ZMod N) : ℤ := (v 1).val - c * (v 0).val

variable (σ) in
def slope (b : Fin k → O) (v : Fin 2 → ZMod N) : Fin k → 𝓞 F := -((v 0).val • (σ ∘ b))

theorem graphAt_eq {p : ℕ} {E : SampleSpace → Fin 2 → ZMod N} (hE : Uniform E) (c : ℤ) (b : Fin k → O) :
    graphAt X σ p u b E = stack X p (expFrequency u) (diag F k (lineValue c ∘ E) + slope σ (b - (c : Fin k → O)) ∘ E) := by
  rw [graphAt, ← X.digitPoint_comp (Equiv.punitProd (Fin k)).symm.toEmbedding (hE.isLocal.comp _) (by simp)]
  congr 1
  funext o j
  simp [forms, graphRow, diag, lineValue, slope]
  ring

theorem coordMod_lineValue [NeZero N] (c : ℤ) : coordMod one N ∘ lineValue (N := N) c = const Unit ∘ line N c := by
  ext v
  simp [coordMod, lineValue]

theorem uniformMod_lineValue [NeZero N] {E : SampleSpace → Fin 2 → ZMod N} (hE : Uniform E) (c : ℤ) :
    UniformMod one N (lineValue c ∘ E) := by
  refine ⟨hE.isLocal.comp _, ?_, ((hE.isLocal.comp _).comp _).independent_unit⟩
  rw [← comp_assoc, coordMod_lineValue]
  exact hE.comp ((IsBalanced.of_bijective (Equiv.funUnique Unit _).symm.bijective).comp
    (.of_surjective_addMonoidHom _ fun a => ⟨![0, a], by simp⟩))

variable (σ) in
structure Reaches (p : ℕ) (J : Ideal O) (𝔓 : HeightOneSpectrum (𝓞 F)) (e : ℝ) : Prop where
  pos : 0 < e
  mem : (p : O) ∈ J
  le : ∀ a ∈ J, σ a ≠ 0 → e ≤ 𝔓.ord (σ a : F)

section Point
variable {P : ResiduePoint (𝓞 F)} {x y : WittVector P.p O} (roots : HasRoots P.p k σ) (hJ : Reaches σ P.p J P.ideal e)
  (le : δ ≤ Real.exp u * e)
include roots hJ le

theorem HasRoots.mem_deep (h : Vanishes k J x) : σ ∘ entries k x ∈ deep P (expFrequency u) k δ := by
  refine (Submodule.span_le (p := ((deep P (expFrequency u) k δ).comap (σ.toAddMonoidHom.compLeft _)).toIntSubmodule)).2 ?_ (roots.mem x)
  rintro _ ⟨y, hy, rfl⟩
  show σ ∘ entries k y ∈ deep P (expFrequency u) k δ
  rw [← entries_map]
  refine ghost_mem roots.unity.choose_spec fun i hi => ⟨(hy i hi).2, fun ne => ?_⟩
  grw [le, hJ.le _ (h.congr (fun i hi => J.mem_of_dvd (hy i hi).1 hJ.mem) i hi) (map_pow σ .. ▸ pow_ne_zero _ ne)]
  exact le_of_eq (by simp; ring)

theorem HasRoots.pow_mem_deep : (P.p ^ k : Fin k → 𝓞 F) ∈ deep P (expFrequency u) k δ := by
  convert roots.mem_deep hJ le (vanishes_of_mem (pow_mem_inside hJ.mem)) using 1
  funext j
  simp

variable (X) in
theorem HasRoots.negligible (hδ : δ ≠ 0) (h : Vanishes k J x) {E : SampleSpace → Fin 2 → ZMod N} (hE : Uniform E) :
    Negligible (expFrequency u) (slope σ (entries k x) ∘ E) (P.scaledPairing X hδ) :=
  Witt.negligible X (expFrequency_pos u) hδ (hE.isLocal.comp _) fun _ => neg_mem (nsmul_mem (roots.mem_deep hJ le h) _)

variable (hδ : δ ≠ 0) {E : SampleSpace → Fin 2 → ZMod (P.p ^ k)} (hE : Uniform E)
include hE

theorem samePairing_graph_info (h : Vanishes k J (x - c : WittVector P.p O)) :
    (P.scaledPairing X hδ).SamePairing (graphAt X σ P.p u (entries k x) E) (info X (line _ c ∘ E)) := fun z => by
  have hV := uniformMod_lineValue hE c
  rw [graphAt_eq hE c, ← map_intCast (entries (p := P.p) (O := O) k), ← map_sub, ((roots.negligible X hJ le hδ h hE).agree hV).same z,
    samePairing_info X (expFrequency_pos u) hV hδ (roots.pow_mem_deep hJ le) z, ← comp_assoc, coordMod_lineValue, comp_assoc,
    info_comp_of_injective const_injective]

theorem samePairing_graph_frobenius {e' : ℝ} (roots' : HasRoots P.p (k + 1) σ) (hJ' : Reaches σ P.p J' P.ideal e')
    (h : x - c ∈ inside P.p k J') : (P.scaledPairing X hδ).SamePairing
      (graphAt X σ P.p (u + Real.log P.p) (entries k x) E) (graphAt X σ P.p u (entries k x.frobenius) E) := fun z => by
  have hV := uniformMod_lineValue hE c
  obtain ⟨y, same, hy⟩ : ∃ y : WittVector P.p O, (∀ i < k, (x - c).coeff i = y.coeff i) ∧ ∀ i, y.coeff i ∈ J' :=
    ⟨.mk _ fun i => if i < k then (x - c).coeff i else 0, fun _ hi => (if_pos hi).symm, fun i => by
      by_cases hi : i < k <;> simp [hi, mem_inside.1 h]⟩
  obtain ⟨ε, hε, small⟩ : ∃ ε : ℝ≥0, ε ≠ 0 ∧ ε ≤ Real.exp u * e' :=
    have pos := mul_pos (Real.exp_pos u) hJ'.pos
    ⟨_, (Real.toNNReal_pos.2 pos).ne', (Real.coe_toNNReal _ pos.le).le⟩
  have shift := samePairing_shift (expFrequency_pos u) hV hδ (roots.pow_mem_deep hJ le)
    (roots'.negligible X hJ' small hε (vanishes_of_mem (mem_inside.2 fun i _ => hy i)) hE) z
  have move := ((roots.negligible X hJ le hδ (vanishes_of_mem (frobenius_mem_inside (x := (x - c - y : WittVector P.p O)) hJ.mem
    (sub_mem_inside.2 fun i hi => by simp [same i hi]))) hE).agree_add (expFrequency_pos u)
    (roots.negligible X hJ' small hε (vanishes_of_mem (frobenius_mem_inside hJ'.mem (mem_inside.2 fun i _ => hy i))) hE) hV).same z
  have up : expFrequency (u + Real.log P.p) = P.p * expFrequency u := by
    ext
    simp [Real.exp_add, Real.exp_log (Nat.cast_pos.2 P.prime.out.pos), mul_comm]
  rw [graphAt_eq hE c, graphAt_eq hE c, up, show entries k x - c = entries k y by simp [← entries_congr same]]
  refine Eq.trans ?_ (shift.trans (Eq.trans ?_ (move.symm.trans ?_))) <;> refine congrArg (fun T => (P.scaledPairing X hδ).pair z (stack X P.p _ T)) ?_ <;> funext o j <;>
    simp [slope, entries_succ, entries_castSucc, -ZMod.natCast_val]
  ring

end Point

variable {p : ℕ} [hp : Fact p.Prime] {𝔓 : HeightOneSpectrum (𝓞 F)} {x : WittVector p O}

theorem Reaches.exists_point (h : Reaches σ p J 𝔓 e) : ∃ P : ResiduePoint (𝓞 F), P.ideal = 𝔓 ∧ P.p = p := by
  obtain ⟨P, rfl⟩ : ∃ P : ResiduePoint (𝓞 F), P.ideal = 𝔓 := ⟨_, 𝔓.ideal_point⟩
  have ne : σ p ≠ 0 := by simp [hp.out.ne_zero]
  have zero : P.toResidue (σ p) = 0 := (P.ideal.one_le_ord_algebraMap_iff (K := F) ne).1
    (Int.cast_pos.1 (h.pos.trans_le (h.le _ h.mem ne)))
  rw [map_natCast, map_natCast, CharP.cast_eq_zero_iff _ P.p, Nat.prime_dvd_prime_iff_eq P.prime.out hp.out] at zero
  exact ⟨P, rfl, zero⟩

theorem conePairing_eq {P : ResiduePoint (𝓞 F)} {s : ℝ} (pos : 0 < s) {x y : X}
    (h : ∀ δ : ℝ≥0, δ ≤ s → ∀ hδ : δ ≠ 0, (P.scaledPairing X hδ).SamePairing x y) (z : X) :
    conePairing P.ideal s z x = conePairing P.ideal s z y := by
  have ne := (Real.toNNReal_pos.2 pos).ne'
  have := h _ (Real.coe_toNNReal _ pos.le).le ne z
  rw [P.scaledPairing_pair, P.scaledPairing_pair, mul_right_inj' (inv_ne_zero (NNReal.coe_ne_zero.2 ne))] at this
  rw [conePairing, this, conePairing]

variable {E : SampleSpace → Fin 2 → ZMod (p ^ k)} (hE : Uniform E)
include hE

theorem conePairing_graph_info (roots : HasRoots p k σ) (hJ : Reaches σ p J 𝔓 e) (h : Vanishes k J (x - c : WittVector p O)) (z : X) :
    conePairing 𝔓 (Real.exp u * e) z (graphAt X σ p u (entries k x) E) = conePairing 𝔓 (Real.exp u * e) z (info X (line _ c ∘ E)) := by
  obtain ⟨P, rfl, rfl⟩ := hJ.exists_point
  exact conePairing_eq (mul_pos (Real.exp_pos u) hJ.pos) (fun δ le hδ => samePairing_graph_info roots hJ le hδ hE h) z

theorem conePairing_graph_frobenius {e' : ℝ} (roots : HasRoots p k σ) (roots' : HasRoots p (k + 1) σ) (hJ : Reaches σ p J 𝔓 e)
    (hJ' : Reaches σ p J' 𝔓 e') (h : x ∈ admissible p k J') (z : X) :
    conePairing 𝔓 (Real.exp u * e) z (graphAt X σ p (u + Real.log p) (entries k x) E) =
      conePairing 𝔓 (Real.exp u * e) z (graphAt X σ p u (entries k x.frobenius) E) := by
  obtain ⟨P, rfl, rfl⟩ := hJ.exists_point
  exact conePairing_eq (mul_pos (Real.exp_pos u) hJ.pos)
    (fun δ le hδ => samePairing_graph_frobenius roots hJ le hδ hE roots' hJ' (mem_admissible.1 h).choose_spec) z

theorem sum_conePairing_le {s : O} {m : ℕ} (root : s ^ m = p) (hk : 0 < k) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ 𝔭 ∈ primeSupport (p : 𝓞 F), conePairing 𝔭 (δ * 𝔭.ord (p : F))
      (graphAt X σ p u (entries k (WittVector.teichmuller p s)) E) (info X (E · 1)) ≤
      Real.log p * (4 * δ * √(k * Real.log p) + 224 * p ^ 6 * k ^ 7 * Real.log p * (Real.exp u * (p ^ (k - 1) / m))) := by
  lift δ to ℝ≥0 using hδ
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.out.pos
  have k1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  replace root : (σ s : F) ^ m = p := by simpa using congrArg (fun a => (σ a : F)) root
  have hm : m ≠ 0 := by rintro rfl; exact hp.out.ne_one (by simpa using root.symm)
  have both : Uniform (pair (fun o (_ : Unit) => E o 1) fun o (_ : Unit) => E o 0) :=
    hE.comp (f := fun v => (fun _ => v 1, fun _ => v 0)) (.of_bijective (bijective_iff_has_inverse.2
      ⟨fun w => ![w.2 (), w.1 ()], fun v => by ext i; fin_cases i <;> rfl, fun _ => rfl⟩))
  have bound := contact X (s := σ s) (H := expFrequency (Real.log p / m)) (K := 2 * p ^ 2 * k ^ 2) (ε := (k : ℝ)⁻¹) hp.out (expFrequency_pos u) both
    (fun 𝔭 mem => (𝔭.ord_algebraMap_nonneg _).lt_of_ne' fun zero => mem_primeSupport.1 mem (by
      rw [show ((p : 𝓞 F) : F) = p from rfl, ← root, 𝔭.ord_pow]; exact mul_eq_zero_of_right _ zero))
    (by rw [← NNReal.coe_le_coe, coe_freq_eq_exp]; exact Real.one_le_exp (by positivity))
    ((pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun φ => le_of_pow_le_pow_left₀ hm (NNReal.coe_nonneg _) (by
      rw [canonicalEmbedding.apply_at, ← norm_pow, ← map_pow, root, coe_freq_eq_exp, ← Real.exp_nat_mul,
        mul_div_cancel₀ _ (by positivity), Real.exp_log (by positivity)]
      simp))
    (by have := hp.out.pos; positivity) (by positivity)
    (by push_cast; field_simp; exact Real.log_le_self p.cast_nonneg) δ
  refine le_of_eq_of_le (Finset.sum_congr rfl fun 𝔭 _ => ?_) (bound.trans ?_)
  · show _ = 𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair _ (𝔭.nnord p • _)
    rw [conePairing, smul_smul, graphAt_eq hE 0, graph, ← info_comp_of_injective (const_injective (α := Unit))]
    congr 3
    · funext o j
      simp only [Pi.add_apply, comp_apply, slope, Pi.neg_apply, Pi.smul_apply]
      simp [diag, lineValue, entries_teichmuller, teich, boxRep, mul_comm]
    · rw [← Real.toNNReal_coe (r := _ * δ)]
      simp [mul_comm, HeightOneSpectrum.coe_nnord]
  have norm : ‖info X fun o (_ : Unit) => E o 1‖ = √(k * Real.log p) := by
    rw [← Real.sqrt_sq (EuclideanCone.norm_nonneg _), both.fst.norm_info_sq]
    simp
  have cube (K : ℝ) (h : 1 ≤ K) : (K + 1) ^ 2 + 3 ≤ 7 * K ^ 2 := by nlinarith
  rw [norm, coe_freq_eq_exp, coe_freq_eq_exp, Real.log_exp]
  grw [cube _ (Nat.one_le_cast.2 (by have := hp.out.pos; exact Nat.pos_of_ne_zero (by positivity)))]
  exact le_of_eq (by push_cast; field_simp; ring)

end FontaineMazurTheory.Witt
