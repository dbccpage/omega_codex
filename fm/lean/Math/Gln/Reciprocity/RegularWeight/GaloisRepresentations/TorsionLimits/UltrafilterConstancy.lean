import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.UltralimitUniformity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.ResiduesSeparateBlocks
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace UltrafilterConstancyTraces
open IntegralIdealPowers SequenceRepInverseIntegrality
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem reps (D H : Subgroup G) [H.FiniteIndex] : ∃ (α : Type) (_ : Finite α) (c : G → α) (o : α → G),
    (∀ z, o z ∈ D) ∧ ∀ g ∈ D, (o (c g))⁻¹ * g ∈ H := by
  refine ⟨D ⧸ H.subgroupOf D, inferInstance, fun g => if hg : g ∈ D then QuotientGroup.mk ⟨g, hg⟩ else QuotientGroup.mk 1,
    fun z => ((Quotient.out z : D) : G), fun z => (Quotient.out z).2, fun g hg => ?_⟩
  simp only [dif_pos hg]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf D) (⟨g, hg⟩ : D)
  rw [hh]
  simp only [Subgroup.coe_mul, mul_inv_rev, inv_mul_cancel_right]
  exact H.inv_mem h.2

theorem ultra_const {α : Type} [Finite α] (U : Ultrafilter ℕ) (c : ℕ → α) : ∃ z, ∀ᶠ n in (U : Filter ℕ), c n = z := by
  by_contra h
  have h' : ∀ z, ∀ᶠ n in (U : Filter ℕ), c n ≠ z := fun z =>
    Ultrafilter.eventually_not.2 fun hz => h ⟨z, hz⟩
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 h').exists
  exact hn (c n) rfl

theorem tr_near {L : Fld} {r : (ℕ → G) → GL (Fin N) (Ql l)} {t : (ℕ → G) → Ql l}
    (hmul : ∀ a b, (∀ n, a n ∈ Gal L) → (∀ n, b n ∈ Gal L) → r (a * b) = r a * r b)
    (hfin : ∃ E : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ a, (∀ n, a n ∈ Gal L) → ∀ i j, (r a).val i j ∈ LocalLiftingRing.OE E)
    (htr : ∀ γ, (∀ n, γ n ∈ Gal L) → (r γ).val.trace = t γ) {K : ℕ} {a b c : ℕ → G}
    (ha : ∀ n, a n ∈ Gal L) (hb : ∀ n, b n ∈ Gal L) (hc : ∀ n, c n ∈ Gal L) (hb1 : FramedDeformation.CrystallineBox.Small K ((r b).val - 1)) :
    ‖t (a * b * c) - t (a * c)‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hab : ∀ n, (a * b) n ∈ Gal L := fun n => (Gal L).mul_mem (ha n) (hb n)
  rw [← htr (a * b * c) fun n => (Gal L).mul_mem (hab n) (hc n), ← htr (a * c) fun n => (Gal L).mul_mem (ha n) (hc n),
    hmul _ _ hab hc, hmul _ _ ha hb, hmul _ _ ha hc]
  refine tr_close ?_
  simp only [Units.val_mul]
  have : (r a).val * (r b).val * (r c).val - (r a).val * (r c).val = (r a).val * ((r b).val - 1) * (r c).val := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  rw [this]
  exact small_mul_right (small_mul_left (r_int hfin ha) hb1) (r_int hfin hc)
end UltrafilterConstancyTraces
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace UniformTraceApproximation
open IntegralIdealPowers SequenceRepInverseIntegrality UniformLevelTriviality UltrafilterConstancyTraces
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem unif_x (hLF : T.LocFin) {L : Fld} [NumberField L] {U : Ultrafilter ℕ} {S : ℕ → Set (AdelicSymplecticBasics.Pl L)}
    {r : (ℕ → G) → GL (Fin N) (Ql l)} (hS : IsInternalSequenceRep L U S r) {P : Ideal Zb} (hP : P.IsMaximal) {t : (ℕ → G) → Ql l}
    (htr : ∀ γ, (∀ n, γ n ∈ Gal L) → (r γ).val.trace = t γ) {x : ℕ → G → Ql l} {K : ℕ}
    (hx : ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ), ‖x n (γ n) - t γ‖ ≤ ‖(l : Ql l)‖ ^ K)
    {q : ℕ → G} (hq : ∀ n, q n ∈ Gal L) :
    ∀ᶠ n in (U : Filter ℕ), ∀ g ∈ loc L P, ‖x n (g * q n) - t ((fun _ => g) * q)‖ ≤ ‖(l : Ql l)‖ ^ K := by
  obtain ⟨N', hN'f, hN'⟩ := unif hLF hS hP K
  have := WeilDeligneTheory.gal_fi hN'f
  obtain ⟨α, hα, c, o, ho, hoc⟩ := reps (loc L P) (Gal N')
  refine los U (loc L P : Set G) (loc L P).one_mem _ fun a ha => ?_
  obtain ⟨z, hz⟩ := ultra_const U (fun n => c (a n))
  have hgal : ∀ g ∈ loc L P, g ∈ Gal L := fun g hg => hg.2
  let u : ℕ → G := fun n => if (o z)⁻¹ * a n ∈ Gal N' then (o z)⁻¹ * a n else 1
  have huD : ∀ n, u n ∈ loc L P ⊓ Gal N' := fun n => by
    simp only [u]; split_ifs with h
    · exact ⟨(loc L P).mul_mem ((loc L P).inv_mem (ho z)) (ha n), h⟩
    · exact (loc L P ⊓ Gal N').one_mem
  have hρ : ∀ n, (fun _ : ℕ => o z) n ∈ Gal L := fun _ => hgal _ (ho z)
  have huL : ∀ n, u n ∈ Gal L := fun n => hgal _ (huD n).1
  let γ : ℕ → G := (fun _ => o z) * u * q
  have h1 := hx γ (fun n => mul_mem (mul_mem (hρ n) (huL n)) (hq n))
  have h2 := tr_near hS.mul hS.fin htr hρ huL hq (hN' u huD)
  filter_upwards [h1, hz] with n hn hzn
  have hin : (o z)⁻¹ * a n ∈ Gal N' := by
    have := hoc (a n) (ha n); rwa [show c (a n) = z from hzn] at this
  have hun : u n = (o z)⁻¹ * a n := by simp only [u, if_pos hin]
  have hau : a n = o z * u n := by rw [hun, mul_inv_cancel_left]
  have h3 := tr_near hS.mul hS.fin htr hρ (fun _ => huL n) hq (hN' (fun _ => u n) fun _ => huD n)
  have ecs : (fun _ : ℕ => a n) = (fun _ : ℕ => o z) * (fun _ : ℕ => u n) := funext fun _ => hau
  have exn : x n (a n * q n) = x n (γ n) := by
    simp only [γ, Pi.mul_apply]; rw [hau]
  rw [ecs, exn]
  have e : x n (γ n) - t ((fun _ : ℕ => o z) * (fun _ : ℕ => u n) * q) =
      (x n (γ n) - t γ) +
      (t γ - t ((fun _ => o z) * q)) +
      -(t ((fun _ : ℕ => o z) * (fun _ : ℕ => u n) * q) - t ((fun _ => o z) * q)) := by ring
  rw [e]
  exact UltrametricLinearApproximation.norm_add_le_of_le₂ (UltrametricLinearApproximation.norm_add_le_of_le₂ hn h2) (by rw [norm_neg]; exact h3)
end UniformTraceApproximation
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace PolynomialValueCloseness
open IntegralIdealPowers
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem norm_finsupp_sum_le {α : Type} (c : α →₀ Ql l) (F : α → Ql l → Ql l) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z ∈ c.support, ‖F z (c z)‖ ≤ ε) : ‖c.sum F‖ ≤ ε :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε h

theorem norm_monomialValue_le_one {b : ℕ → Ql l} (hb : ∀ i, ‖b i‖ ≤ 1) (e : ℕ →₀ ℕ) : ‖monomialValue₃ b e‖ ≤ 1 := by
  rw [monomialValue₃, Finsupp.prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb i)

def mon {V : Type} (e : ℕ →₀ ℕ) : MvPolynomial (V ⊕ ℕ) (Ol l) := e.prod fun k m => MvPolynomial.X (Sum.inr k) ^ m

theorem aeval_mon {V : Type} (f : V → Ql l) (b : ℕ → Ql l) (e : ℕ →₀ ℕ) :
    MvPolynomial.aeval (Sum.elim f b) (mon (l := l) (V := V) e) = monomialValue₃ b e := by
  simp [mon, monomialValue₃, Finsupp.prod, map_prod]

theorem sum_swap {α : Type} {s : ℕ} (c : α →₀ Ql l) (f : α → Ql l) (M : α → Fin s → Ql l)
    (C : Fin s → Matrix (Fin N) (Fin N) (Ql l)) :
    (c.sum fun z y => (y * f z) • ∑ i, M z i • C i) = ∑ i, (c.sum fun z y => y * f z * M z i) • C i := by
  simp only [Finsupp.sum, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem norm_int_le (a : ℤ) : ‖(a : Ql l)‖ ≤ 1 := by
  have : (a : Ql l) = algebraMap ℚ_[l] (Ql l) (a : ℚ_[l]) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_int_le_one a

theorem poly_close (P : MvPolynomial ℕ ℤ) {u v : ℕ → Ql l} {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ k, ‖u k‖ ≤ 1)
    (hv : ∀ k, ‖v k‖ ≤ 1) (h : ∀ k, ‖u k - v k‖ ≤ δ) :
    ‖MvPolynomial.aeval u P‖ ≤ 1 ∧ ‖MvPolynomial.aeval v P‖ ≤ 1 ∧
      ‖MvPolynomial.aeval u P - MvPolynomial.aeval v P‖ ≤ δ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, sub_self, norm_zero]
    exact ⟨by simpa using norm_int_le a, by simpa using norm_int_le a, hδ⟩
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨UltrametricLinearApproximation.norm_add_le_of_le₂ hp.1 hq.1, UltrametricLinearApproximation.norm_add_le_of_le₂ hp.2.1 hq.2.1, ?_⟩
    rw [add_sub_add_comm]; exact UltrametricLinearApproximation.norm_add_le_of_le₂ hp.2.2 hq.2.2
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨by rw [norm_mul]; exact mul_le_one₀ hp.1 (norm_nonneg _) (hu k),
      by rw [norm_mul]; exact mul_le_one₀ hp.2.1 (norm_nonneg _) (hv k), ?_⟩
    have e : MvPolynomial.aeval u p * u k - MvPolynomial.aeval v p * v k =
        (MvPolynomial.aeval u p - MvPolynomial.aeval v p) * u k + MvPolynomial.aeval v p * (u k - v k) := by ring
    rw [e]
    refine UltrametricLinearApproximation.norm_add_le_of_le₂ ?_ ?_
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hu k)).trans hp.2.2
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hp.2.1).trans (h k)
end PolynomialValueCloseness
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace TraceRelationEvaluation
open IntegralIdealPowers PolynomialValueCloseness
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

def var {L : Fld} (g : G) : MvPolynomial (Gal L ⊕ ℕ) (Ol l) :=
  if h : g ∈ Gal L then MvPolynomial.X (Sum.inl ⟨g, h⟩) else 0

theorem aeval_var {L : Fld} {g : G} (h : g ∈ Gal L) (f : Gal L → Ql l) (b : ℕ → Ql l) :
    MvPolynomial.aeval (Sum.elim f b) (var (l := l) (L := L) g) = f ⟨g, h⟩ := by
  simp [var, dif_pos h]

theorem aeval_sum {α V : Type} (c : α →₀ Ql l) (F : α → Ql l → MvPolynomial V (Ol l)) (f : V → Ql l) :
    MvPolynomial.aeval f (c.sum F) = c.sum fun z y => MvPolynomial.aeval f (F z y) := by
  simp only [Finsupp.sum, map_sum]

theorem rel_tr {L : Fld} {J : Type} [Fintype J] (σ : J → Rep N (Ol l)) (hσ : ∀ i, IsHom (Gal L) (σ i))
    (bb : J → ℕ → Ql l) (x0 : G → Ql l) (a : ℕ → Ql l) {ε : ℝ}
    (hQ : ∀ Q : MvPolynomial (Gal L ⊕ ℕ) (Ol l),
      (∀ i, MvPolynomial.aeval (Sum.elim (fun g : Gal L => (gen (σ i) g).val.trace) (bb i)) Q = 0) →
        ‖MvPolynomial.aeval (Sum.elim (fun g : Gal L => x0 g) a) Q‖ ≤ ε)
    {α : Type} (c : α →₀ Ql l) (w : α → G) (e : α → ℕ →₀ ℕ) (hc : ∀ z ∈ c.support, w z ∈ Gal L ∧ ‖c z‖ ≤ 1)
    {q : G} (hq : q ∈ Gal L)
    (hrel : ∀ i, (c.sum fun z y => (y * monomialValue₃ (bb i) (e z)) • (gen (σ i) (w z)).val) = 0) :
    ‖c.sum fun z y => y * monomialValue₃ a (e z) * x0 (w z * q)‖ ≤ ε := by
  let Q : MvPolynomial (Gal L ⊕ ℕ) (Ol l) :=
    c.sum fun z y => MvPolynomial.C (IntegralProjectionEntryBounds.prj y) * var (w z * q) * mon (e z)
  have hev : ∀ (F : G → Ql l) (b : ℕ → Ql l), MvPolynomial.aeval (Sum.elim (fun g : Gal L => F g) b) Q =
      c.sum fun z y => y * monomialValue₃ b (e z) * F (w z * q) := by
    intro F b
    simp only [Q, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [map_mul, map_mul, MvPolynomial.aeval_C, aeval_var ((Gal L).mul_mem (hc z hz).1 hq), aeval_mon]
    have : algebraMap (Ol l) (Ql l) (IntegralProjectionEntryBounds.prj (c z)) = c z := IntegralProjectionEntryBounds.prj_eq (hc z hz).2
    rw [this]; ring
  have h0 : ∀ i, MvPolynomial.aeval (Sum.elim (fun g : Gal L => (gen (σ i) g).val.trace) (bb i)) Q = 0 := by
    intro i
    rw [hev (fun g => (gen (σ i) g).val.trace)]
    have e1 : (c.sum fun z y => y * monomialValue₃ (bb i) (e z) * (gen (σ i) (w z * q)).val.trace) =
        ((c.sum fun z y => (y * monomialValue₃ (bb i) (e z)) • (gen (σ i) (w z)).val) * (gen (σ i) q).val).trace := by
      simp only [Finsupp.sum, Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [TraceDifferenceLinearRelation.gen_mul (hσ i) (hc z hz).1 hq]
    rw [e1, hrel i, Matrix.zero_mul, Matrix.trace_zero]
  have := hQ Q h0
  rwa [hev x0] at this
end TraceRelationEvaluation
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace DeterminantRelationEvaluation
open IntegralIdealPowers PolynomialValueCloseness TraceRelationEvaluation
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem hom_aeval {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (v : ℕ → A) (P : MvPolynomial ℕ ℤ) :
    ψ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun k => ψ (v k)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

theorem gen_pow {L : Fld} {σ : Rep N (Ol l)} (hσ : IsHom (Gal L) σ) {g : G} (hg : g ∈ Gal L) (k : ℕ) :
    (gen σ (g ^ k)).val = (gen σ g).val ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact IntegralProjectionEntryBounds.gen_eq_one (TraceDifferenceLinearRelation.hom_one hσ)
  | succ k ih => rw [pow_succ, pow_succ, TraceDifferenceLinearRelation.gen_mul hσ ((Gal L).pow_mem hg k) hg, ih]

theorem rel_det (P : MvPolynomial ℕ ℤ) (hP : ∀ A : Matrix (Fin N) (Fin N) (Ql l),
      MvPolynomial.aeval (fun k => (A ^ k).trace) P = (N.factorial : Ql l) * A.det)
    {L : Fld} {J : Type} [Fintype J] (σ : J → Rep N (Ol l)) (hσ : ∀ i, IsHom (Gal L) (σ i))
    (bb : J → ℕ → Ql l) (x0 : G → Ql l) (a : ℕ → Ql l) {ε : ℝ}
    (hQ : ∀ Q : MvPolynomial (Gal L ⊕ ℕ) (Ol l),
      (∀ i, MvPolynomial.aeval (Sum.elim (fun g : Gal L => (gen (σ i) g).val.trace) (bb i)) Q = 0) →
        ‖MvPolynomial.aeval (Sum.elim (fun g : Gal L => x0 g) a) Q‖ ≤ ε)
    {α : Type} (c : α →₀ Ql l) (w : α → G) (e : α → ℕ →₀ ℕ) (hc : ∀ z ∈ c.support, w z ∈ Gal L ∧ ‖c z‖ ≤ 1)
    (hrel : ∀ i, (c.sum fun z y => y * monomialValue₃ (bb i) (e z) * (gen (σ i) (w z)).val.det) = 0) :
    ‖c.sum fun z y => y * monomialValue₃ a (e z) * MvPolynomial.aeval (fun k => x0 (w z ^ k)) P‖ ≤ ε := by
  let Q : MvPolynomial (Gal L ⊕ ℕ) (Ol l) := c.sum fun z y =>
    MvPolynomial.C (IntegralProjectionEntryBounds.prj y) * MvPolynomial.aeval (fun k => var (l := l) (L := L) (w z ^ k)) P * mon (e z)
  have hev : ∀ (F : G → Ql l) (b : ℕ → Ql l), MvPolynomial.aeval (Sum.elim (fun g : Gal L => F g) b) Q =
      c.sum fun z y => y * monomialValue₃ b (e z) * MvPolynomial.aeval (fun k => F (w z ^ k)) P := by
    intro F b
    simp only [Q, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [map_mul, map_mul, MvPolynomial.aeval_C, aeval_mon]
    have e1 := hom_aeval (MvPolynomial.aeval (Sum.elim (fun g : Gal L => F g) b)).toRingHom
      (fun k => var (l := l) (L := L) (w z ^ k)) P
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1
    erw [e1]
    simp only [aeval_var ((Gal L).pow_mem (hc z hz).1 _)]
    have : algebraMap (Ol l) (Ql l) (IntegralProjectionEntryBounds.prj (c z)) = c z := IntegralProjectionEntryBounds.prj_eq (hc z hz).2
    rw [this, mul_right_comm]
    rfl
  have h0 : ∀ i, MvPolynomial.aeval (Sum.elim (fun g : Gal L => (gen (σ i) g).val.trace) (bb i)) Q = 0 := by
    intro i
    rw [hev (fun g => (gen (σ i) g).val.trace)]
    have e1 : (c.sum fun z y => y * monomialValue₃ (bb i) (e z) *
        MvPolynomial.aeval (fun k => (gen (σ i) (w z ^ k)).val.trace) P) =
        (N.factorial : Ql l) * c.sum fun z y => y * monomialValue₃ (bb i) (e z) * (gen (σ i) (w z)).val.det := by
      simp only [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [gen_pow (hσ i) (hc z hz).1]
      rw [hP]; ring
    rw [e1, hrel i, mul_zero]
  have := hQ Q h0
  rwa [hev x0] at this
end DeterminantRelationEvaluation
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace UltralimitTracePart
open IntegralIdealPowers SequenceRepInverseIntegrality PolynomialValueCloseness TraceRelationEvaluation
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem tr_part {L : Fld} {P : Ideal Zb} {r : (ℕ → G) → GL (Fin N) (Ql l)} {t : (ℕ → G) → Ql l} {s : ℕ}
    {g : Fin s → ℕ → G} {C : Fin s → Matrix (Fin N) (Fin N) (Ql l)}
    (hrC : ∀ γ, (∀ n, γ n ∈ Gal L) → (r γ).val = ∑ i, t (γ * g i) • C i) {B : ℝ} (hCB : ∀ i p q, ‖C i p q‖ ≤ B)
    {e K : ℕ} (he : ‖(l : Ql l)‖ ^ e * B ≤ 1) {a : ℕ → Ql l} (ha1 : ∀ i, ‖a i‖ ≤ 1)
    {J : Type} [Fintype J] (σ : J → Rep N (Ol l)) (hσ : ∀ i, IsHom (Gal L) (σ i)) (bb : J → ℕ → Ql l)
    (x0 : G → Ql l) (q : Fin s → G) (hq : ∀ i, q i ∈ Gal L)
    (hQ : ∀ Q : MvPolynomial (Gal L ⊕ ℕ) (Ol l),
      (∀ i, MvPolynomial.aeval (Sum.elim (fun g : Gal L => (gen (σ i) g).val.trace) (bb i)) Q = 0) →
        ‖MvPolynomial.aeval (Sum.elim (fun g : Gal L => x0 g) a) Q‖ ≤ ‖(l : Ql l)‖ ^ (K + e))
    (hU : ∀ i, ∀ g' ∈ loc L P, ‖x0 (g' * q i) - t ((fun _ => g') * g i)‖ ≤ ‖(l : Ql l)‖ ^ (K + e))
    {α : Type} (c : α →₀ Ql l) (w : α → G) (ee : α → ℕ →₀ ℕ) (hc : ∀ z ∈ c.support, w z ∈ loc L P ∧ ‖c z‖ ≤ 1)
    (hrel : ∀ i, (c.sum fun z y => (y * monomialValue₃ (bb i) (ee z)) • (gen (σ i) (w z)).val) = 0) (s0 t0 : Fin N) :
    ‖(c.sum fun z y => (y * monomialValue₃ a (ee z)) • (r fun _ => w z).val) s0 t0‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hc' : ∀ z ∈ c.support, w z ∈ Gal L ∧ ‖c z‖ ≤ 1 := fun z hz => ⟨(hc z hz).1.2, (hc z hz).2⟩
  have e1 : (c.sum fun z y => (y * monomialValue₃ a (ee z)) • (r fun _ => w z).val) =
      c.sum fun z y => (y * monomialValue₃ a (ee z)) • ∑ i, t ((fun _ => w z) * g i) • C i :=
    Finset.sum_congr rfl fun z hz => by simp only []; rw [hrC _ fun _ => (hc' z hz).1]
  rw [e1, sum_swap]
  refine IntegralProjectionEntryBounds.comb_le C hCB he _ (fun i => ?_) s0 t0
  have e2 : (c.sum fun z y => y * monomialValue₃ a (ee z) * t ((fun _ => w z) * g i)) =
      (c.sum fun z y => y * monomialValue₃ a (ee z) * x0 (w z * q i)) +
        c.sum fun z y => y * monomialValue₃ a (ee z) * (t ((fun _ => w z) * g i) - x0 (w z * q i)) := by
    simp only [Finsupp.sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e2]
  refine UltrametricLinearApproximation.norm_add_le_of_le₂ (rel_tr σ hσ bb x0 a hQ c w ee hc' (hq i) hrel) (norm_finsupp_sum_le _ _ (eps_nn _) fun z hz => ?_)
  rw [norm_mul, norm_mul, norm_sub_rev]
  calc ‖c z‖ * ‖monomialValue₃ a (ee z)‖ * ‖x0 (w z * q i) - t ((fun _ => w z) * g i)‖
      ≤ 1 * 1 * ‖(l : Ql l)‖ ^ (K + e) :=
        mul_le_mul ((mul_le_one₀ (hc z hz).2 (norm_nonneg _) (norm_monomialValue_le_one ha1 _)).trans (by norm_num)) (hU i (w z) (hc z hz).1)
          (norm_nonneg _) (by norm_num)
    _ = _ := by ring
end UltralimitTracePart
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace UltralimitDeterminantPart
open IntegralIdealPowers SequenceRepInverseIntegrality PolynomialValueCloseness TraceRelationEvaluation DeterminantRelationEvaluation
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem cs_pow {L : Fld} {r : (ℕ → G) → GL (Fin N) (Ql l)}
    (hmul : ∀ a b, (∀ n, a n ∈ Gal L) → (∀ n, b n ∈ Gal L) → r (a * b) = r a * r b) {g : G} (hg : g ∈ Gal L)
    (k : ℕ) : (r fun _ => g).val ^ k = (r fun _ => g ^ k).val := by
  induction k with
  | zero => rw [pow_zero, pow_zero, show (fun _ : ℕ => (1 : G)) = 1 from rfl, r_one hmul, Units.val_one]
  | succ k ih =>
    rw [pow_succ, ih, ← Units.val_mul, ← hmul _ _ (fun _ => (Gal L).pow_mem hg k) (fun _ => hg)]
    rfl

theorem det_part {L : Fld} {P : Ideal Zb} {r : (ℕ → G) → GL (Fin N) (Ql l)} {t : (ℕ → G) → Ql l}
    (hmul : ∀ a b, (∀ n, a n ∈ Gal L) → (∀ n, b n ∈ Gal L) → r (a * b) = r a * r b)
    (htr : ∀ γ, (∀ n, γ n ∈ Gal L) → (r γ).val.trace = t γ) (ht1 : ∀ γ, ‖t γ‖ ≤ 1)
    (P0 : MvPolynomial ℕ ℤ) (hP0 : ∀ A : Matrix (Fin N) (Fin N) (Ql l),
      MvPolynomial.aeval (fun k => (A ^ k).trace) P0 = (N.factorial : Ql l) * A.det)
    {e2 K : ℕ} (he2 : ‖(l : Ql l)‖ ^ e2 * ‖(N.factorial : Ql l)‖⁻¹ ≤ 1) {a : ℕ → Ql l} (ha1 : ∀ i, ‖a i‖ ≤ 1)
    {J : Type} [Fintype J] (σ : J → Rep N (Ol l)) (hσ : ∀ i, IsHom (Gal L) (σ i)) (bb : J → ℕ → Ql l)
    (x0 : G → Ql l)
    (hQ : ∀ Q : MvPolynomial (Gal L ⊕ ℕ) (Ol l),
      (∀ i, MvPolynomial.aeval (Sum.elim (fun g : Gal L => (gen (σ i) g).val.trace) (bb i)) Q = 0) →
        ‖MvPolynomial.aeval (Sum.elim (fun g : Gal L => x0 g) a) Q‖ ≤ ‖(l : Ql l)‖ ^ (K + e2))
    (hU : ∀ g' ∈ loc L P, ‖x0 g' - t (fun _ => g')‖ ≤ ‖(l : Ql l)‖ ^ (K + e2))
    {α : Type} (c : α →₀ Ql l) (w : α → G) (ee : α → ℕ →₀ ℕ) (hc : ∀ z ∈ c.support, w z ∈ loc L P ∧ ‖c z‖ ≤ 1)
    (hrel : ∀ i, (c.sum fun z y => y * monomialValue₃ (bb i) (ee z) * (gen (σ i) (w z)).val.det) = 0) :
    ‖c.sum fun z y => y * monomialValue₃ a (ee z) * (r fun _ => w z).val.det‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hc' : ∀ z ∈ c.support, w z ∈ Gal L ∧ ‖c z‖ ≤ 1 := fun z hz => ⟨(hc z hz).1.2, (hc z hz).2⟩
  have hS := rel_det P0 hP0 σ hσ bb x0 a hQ c w ee hc' hrel
  set δ := ‖(l : Ql l)‖ ^ (K + e2) with hδ
  have e1 : (N.factorial : Ql l) * (c.sum fun z y => y * monomialValue₃ a (ee z) * (r fun _ => w z).val.det) =
      c.sum fun z y => y * monomialValue₃ a (ee z) * MvPolynomial.aeval (fun k => t (fun _ => w z ^ k)) P0 := by
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have : (fun k => t (fun _ => w z ^ k)) = fun k => ((r fun _ => w z).val ^ k).trace := funext fun k => by
      rw [cs_pow hmul (hc' z hz).1, htr _ fun _ => (Gal L).pow_mem (hc' z hz).1 k]
    rw [this, hP0]; ring
  have hd : ‖(c.sum fun z y => y * monomialValue₃ a (ee z) * MvPolynomial.aeval (fun k => x0 (w z ^ k)) P0) -
      c.sum fun z y => y * monomialValue₃ a (ee z) * MvPolynomial.aeval (fun k => t (fun _ => w z ^ k)) P0‖ ≤ δ := by
    rw [← Finsupp.sum_sub]
    refine norm_finsupp_sum_le _ _ (eps_nn _) fun z hz => ?_
    have hv : ∀ k, ‖t (fun _ => w z ^ k)‖ ≤ 1 := fun k => ht1 _
    have hdk : ∀ k, ‖x0 (w z ^ k) - t (fun _ => w z ^ k)‖ ≤ δ := fun k => hU _ ((loc L P).pow_mem (hc z hz).1 k)
    have hu : ∀ k, ‖x0 (w z ^ k)‖ ≤ 1 := fun k => by
      have : x0 (w z ^ k) = t (fun _ => w z ^ k) + (x0 (w z ^ k) - t (fun _ => w z ^ k)) := by ring
      rw [this]; exact UltrametricLinearApproximation.norm_add_le_of_le₂ (hv k) ((hdk k).trans (eps_le _))
    have hp := (poly_close P0 (eps_nn (K + e2)) hu hv hdk).2.2
    rw [← mul_sub, norm_mul, norm_mul]
    calc ‖c z‖ * ‖monomialValue₃ a (ee z)‖ * _ ≤ 1 * 1 * δ :=
          mul_le_mul ((mul_le_one₀ (hc z hz).2 (norm_nonneg _) (norm_monomialValue_le_one ha1 _)).trans (by norm_num)) hp
            (norm_nonneg _) (by norm_num)
      _ = δ := by ring
  have h2 : ‖(N.factorial : Ql l) * (c.sum fun z y => y * monomialValue₃ a (ee z) * (r fun _ => w z).val.det)‖ ≤ δ := by
    rw [e1]
    have : (c.sum fun z y => y * monomialValue₃ a (ee z) * MvPolynomial.aeval (fun k => t (fun _ => w z ^ k)) P0) =
      (c.sum fun z y => y * monomialValue₃ a (ee z) * MvPolynomial.aeval (fun k => x0 (w z ^ k)) P0) -
      ((c.sum fun z y => y * monomialValue₃ a (ee z) * MvPolynomial.aeval (fun k => x0 (w z ^ k)) P0) -
        c.sum fun z y => y * monomialValue₃ a (ee z) * MvPolynomial.aeval (fun k => t (fun _ => w z ^ k)) P0) := by ring
    rw [this, sub_eq_add_neg]
    exact UltrametricLinearApproximation.norm_add_le_of_le₂ hS (by rw [norm_neg]; exact hd)
  have hNf : 0 < ‖(N.factorial : Ql l)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N))
  rw [norm_mul] at h2
  have h3 : ‖c.sum fun z y => y * monomialValue₃ a (ee z) * (r fun _ => w z).val.det‖ ≤ δ * ‖(N.factorial : Ql l)‖⁻¹ := by
    rw [le_mul_inv_iff₀ hNf, mul_comm]; exact h2
  calc _ ≤ δ * ‖(N.factorial : Ql l)‖⁻¹ := h3
    _ = ‖(l : Ql l)‖ ^ K * (‖(l : Ql l)‖ ^ e2 * ‖(N.factorial : Ql l)‖⁻¹) := by rw [hδ, pow_add]; ring
    _ ≤ ‖(l : Ql l)‖ ^ K * 1 := mul_le_mul_of_nonneg_left he2 (eps_nn K)
    _ = _ := mul_one _
end UltralimitDeterminantPart
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace ConstantSequenceRepresentation
open IntegralIdealPowers SequenceRepInverseIntegrality UniformLevelTriviality
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem cs_gal {L : Fld} {P : Ideal Zb} {j : Qb →+* Ql l} (hj : PadicHodge.Ind j P) {g : PadicHodge.Γ l} (hg : g ∈ PadicHodge.localGaloisComap j L P) :
    ∀ n, (fun _ : ℕ => PadicHodge.res j g) n ∈ Gal L := fun _ => (LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg

theorem cs_mul (j : Qb →+* Ql l) (a b : PadicHodge.Γ l) :
    (fun _ : ℕ => PadicHodge.res j (a * b)) = (fun _ : ℕ => PadicHodge.res j a) * (fun _ : ℕ => PadicHodge.res j b) :=
  funext fun _ => map_mul _ _ _

theorem cont (hLF : T.LocFin) {L : Fld} [NumberField L] {U : Ultrafilter ℕ} {S : ℕ → Set (AdelicSymplecticBasics.Pl L)}
    {r : (ℕ → G) → GL (Fin N) (Ql l)} (hS : IsInternalSequenceRep L U S r) {P : Ideal Zb} (hP : P.IsMaximal) {j : Qb →+* Ql l}
    (hj : PadicHodge.Ind j P) : ContinuousOn (fun g => (r fun _ => PadicHodge.res j g).val) (PadicHodge.localGaloisComap j L P : Set (PadicHodge.Γ l)) := by
  intro x0 hx0
  refine continuousWithinAt_pi.2 fun s => continuousWithinAt_pi.2 fun t => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (LocalLiftingRing.norm_l (l := l))
  obtain ⟨N', hN'f, hN'⟩ := unif hLF hS hP K
  have hW : IsOpen {g : PadicHodge.Γ l | PadicHodge.res j (x0⁻¹ * g) ∈ Gal N'} :=
    (isOpen_Gal N').preimage ((LarsenPink.res_cont j).comp (continuous_const.mul continuous_id))
  have hx0W : x0 ∈ {g : PadicHodge.Γ l | PadicHodge.res j (x0⁻¹ * g) ∈ Gal N'} := by
    simp only [Set.mem_setOf_eq, inv_mul_cancel, map_one]; exact (Gal N').one_mem
  refine eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem (hW.mem_nhds hx0W) fun g hgW hgH => ?_)
  have hu : x0⁻¹ * g ∈ PadicHodge.localGaloisComap j L P := (PadicHodge.localGaloisComap j L P).mul_mem ((PadicHodge.localGaloisComap j L P).inv_mem hx0) hgH
  have hsm := hN' (fun _ => PadicHodge.res j (x0⁻¹ * g)) fun _ => ⟨hu, hgW⟩
  have e : (r fun _ => PadicHodge.res j g).val = (r fun _ => PadicHodge.res j x0).val * (r fun _ => PadicHodge.res j (x0⁻¹ * g)).val := by
    rw [← Units.val_mul, ← hS.mul _ _ (cs_gal hj hx0) (cs_gal hj hu), ← cs_mul, mul_inv_cancel_left]
  have hd : FramedDeformation.CrystallineBox.Small K ((r fun _ => PadicHodge.res j g).val - (r fun _ => PadicHodge.res j x0).val) := by
    rw [e]
    have : (r fun _ => PadicHodge.res j x0).val * (r fun _ => PadicHodge.res j (x0⁻¹ * g)).val - (r fun _ => PadicHodge.res j x0).val =
        (r fun _ => PadicHodge.res j x0).val * ((r fun _ => PadicHodge.res j (x0⁻¹ * g)).val - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one]
    rw [this]; exact small_mul_left (r_int hS.fin (cs_gal hj hx0)) hsm
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (by simpa [Matrix.sub_apply] using hd s t) hK
theorem isIntegralRepOverFiniteExt_local (hLF : T.LocFin) {L : Fld} [NumberField L] {U : Ultrafilter ℕ} {S : ℕ → Set (AdelicSymplecticBasics.Pl L)}
    {r : (ℕ → G) → GL (Fin N) (Ql l)} (hS : IsInternalSequenceRep L U S r) {P : Ideal Zb} (hP : P.IsMaximal) {j : Qb →+* Ql l}
    (hj : PadicHodge.Ind j P) : IsIntegralRepOverFiniteExt (PadicHodge.localGaloisComap j L P) (fun g => r fun _ => PadicHodge.res j g) := by
  refine ⟨⟨LarsenPink.isOpen_localGaloisSubgroup hj L, fun a ha b hb => ?_, cont hLF hS hP hj⟩, fun g hg s t => ⟨?_, ?_⟩, ?_⟩
  · show (r fun _ => PadicHodge.res j (a * b)) = _
    rw [cs_mul]; exact hS.mul _ _ (cs_gal hj ha) (cs_gal hj hb)
  · exact r_int hS.fin (cs_gal hj hg) s t
  · rw [r_inv hS.mul (cs_gal hj hg)]
    exact r_int hS.fin (fun n => (Gal L).inv_mem (cs_gal hj hg n)) s t
  · obtain ⟨E, fd, hE⟩ := hS.fin
    exact ⟨E, fd, fun g hg s t => (LocalLiftingRing.mem_coefficientRing_iff.1 (hE _ (cs_gal hj hg) s t)).1⟩
end ConstantSequenceRepresentation
end Classicality
end
end
