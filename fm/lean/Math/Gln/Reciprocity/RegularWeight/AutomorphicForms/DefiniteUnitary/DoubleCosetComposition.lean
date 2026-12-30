import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.MaximumPrinciple
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.JointCharacters
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.InverseFrobeniusDensity
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
section

open scoped Classical

namespace NonPolarizableAndCovers.IwahoriDoubleCosetComposition
open UnitaryTraceComparison
variable {G Y : Type} [Group G] [AddCommGroup Y] (ρ : G →* AddMonoid.End Y) {I N : Subgroup G}

theorem rho_mul (a b : G) (y : Y) : ρ (a * b) y = ρ a (ρ b y) := by
  rw [map_mul]; rfl

theorem rep_eq {y : Y} (hy : ∀ k ∈ I, ρ k y = y) {a b : G} (h : (a : G ⧸ I) = b) : ρ a y = ρ b y := by
  have hk : a⁻¹ * b ∈ I := QuotientGroup.eq.1 h
  have e : b = a * (a⁻¹ * b) := by group
  rw [e, rho_mul, hy _ hk]

theorem out_eq {y : Y} (hy : ∀ k ∈ I, ρ k y = y) {c : G ⧸ I} {g : G} (h : (g : G ⧸ I) = c) :
    ρ c.out y = ρ g y :=
  rep_eq ρ hy (by rw [QuotientGroup.out_eq', h])

def Sec (I N : Subgroup G) (t : G) (f : G ⧸ I → G) : Prop :=
  ∀ c ∈ dc I t, f c ∈ N ∧ ((f c * t : G) : G ⧸ I) = c

theorem sec_exists {t : G} (hfac : ∀ u ∈ I, ∃ x ∈ N, t⁻¹ * (x⁻¹ * u) * t ∈ I) : ∃ f, Sec I N t f := by
  have h : ∀ c : G ⧸ I, ∃ x : G, c ∈ dc I t → x ∈ N ∧ ((x * t : G) : G ⧸ I) = c := by
    intro c
    by_cases hc : c ∈ dc I t
    · obtain ⟨u, hu, rfl⟩ := hc
      obtain ⟨x, hx, hk⟩ := hfac u hu
      refine ⟨x, fun _ => ⟨hx, QuotientGroup.eq.2 ?_⟩⟩
      have e : (x * t)⁻¹ * (u * t) = t⁻¹ * (x⁻¹ * u) * t := by group
      rw [e]; exact hk
    · exact ⟨1, fun h => absurd h hc⟩
  choose f hf using h
  exact ⟨f, fun c hc => hf c hc⟩

theorem smul_mem_doubleCoset {t u : G} (hu : u ∈ I) {c : G ⧸ I} (hc : c ∈ dc I t) : u • c ∈ dc I t := by
  obtain ⟨v, hv, rfl⟩ := hc
  exact ⟨u * v, I.mul_mem hu hv, by rw [MulAction.Quotient.smul_coe]; simp [mul_assoc]⟩

theorem sum_fixed {t : G} (hfin : (dc I t).Finite) {y : Y} (hy : ∀ k ∈ I, ρ k y = y) {u : G} (hu : u ∈ I) :
    ρ u (∑ᶠ c ∈ dc I t, ρ c.out y) = ∑ᶠ c ∈ dc I t, ρ c.out y := by
  have e1 : ρ u (∑ᶠ c ∈ dc I t, ρ c.out y) = ∑ᶠ c ∈ dc I t, ρ u (ρ c.out y) :=
    AddMonoidHom.map_finsum_mem _ (ρ u) hfin
  rw [e1]
  refine finsum_mem_eq_of_bijOn (fun c => u • c) ⟨fun c hc => smul_mem_doubleCoset hu hc, ?_, fun c hc => ?_⟩ ?_
  · intro c _ d _ e
    exact MulAction.injective u e
  · exact ⟨u⁻¹ • c, smul_mem_doubleCoset (I.inv_mem hu) hc, by simp⟩
  · intro c _
    rw [← rho_mul]
    refine (out_eq ρ hy ?_).symm
    exact (MulAction.Quotient.smul_coe I u c.out).symm.trans (congrArg (u • ·) (QuotientGroup.out_eq' c))

section comp
variable {t1 t2 : G} {f1 f2 : G ⧸ I → G}

theorem e_mem (hNI : N ≤ I) (hc1 : ∀ n ∈ N, t1 * n * t1⁻¹ ∈ N) (h1 : Sec I N t1 f1) (h2 : Sec I N t2 f2)
    {c d : G ⧸ I} (hc : c ∈ dc I t1) (hd : d ∈ dc I t2) :
    ((f1 c * t1 * f2 d * t2 : G) : G ⧸ I) ∈ dc I (t1 * t2) := by
  refine ⟨f1 c * (t1 * f2 d * t1⁻¹), hNI (N.mul_mem (h1 c hc).1 (hc1 _ (h2 d hd).1)), ?_⟩
  congr 1; group

theorem e_inj (hNI : N ≤ I) (hc1 : ∀ n ∈ N, t1 * n * t1⁻¹ ∈ N) (hc2 : ∀ n ∈ N, t2 * n * t2⁻¹ ∈ N)
    (h3 : ∀ n ∈ N, (t1 * t2)⁻¹ * n * (t1 * t2) ∈ I → (t1 * t2)⁻¹ * n * (t1 * t2) ∈ N)
    (h1 : Sec I N t1 f1) (h2 : Sec I N t2 f2) {c c' d d' : G ⧸ I} (hc : c ∈ dc I t1) (hc' : c' ∈ dc I t1)
    (hd : d ∈ dc I t2) (hd' : d' ∈ dc I t2)
    (e : ((f1 c * t1 * f2 d * t2 : G) : G ⧸ I) = ((f1 c' * t1 * f2 d' * t2 : G) : G ⧸ I)) :
    c = c' ∧ d = d' := by
  have hk := QuotientGroup.eq.1 e
  obtain ⟨x, hx⟩ : ∃ x, x = f1 c := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x, x = f1 c' := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = f2 d := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y, y = f2 d' := ⟨_, rfl⟩
  rw [← hx, ← hx', ← hy, ← hy'] at hk
  have xN : x ∈ N := hx ▸ (h1 c hc).1
  have xN' : x' ∈ N := hx' ▸ (h1 c' hc').1
  have yN : y ∈ N := hy ▸ (h2 d hd).1
  have yN' : y' ∈ N := hy' ▸ (h2 d' hd').1
  have wN : (x * (t1 * y * t1⁻¹))⁻¹ * (x' * (t1 * y' * t1⁻¹)) ∈ N :=
    N.mul_mem (N.inv_mem (N.mul_mem xN (hc1 _ yN))) (N.mul_mem xN' (hc1 _ yN'))
  have e0 : (t1 * t2)⁻¹ * ((x * (t1 * y * t1⁻¹))⁻¹ * (x' * (t1 * y' * t1⁻¹))) * (t1 * t2) =
      (x * t1 * y * t2)⁻¹ * (x' * t1 * y' * t2) := by group
  have hq := h3 _ wN (by rw [e0]; exact hk)
  rw [e0] at hq
  have hw : (x * t1)⁻¹ * (x' * t1) ∈ N := by
    have e1 : (x * t1)⁻¹ * (x' * t1) =
        y * (t2 * ((x * t1 * y * t2)⁻¹ * (x' * t1 * y' * t2)) * t2⁻¹) * y'⁻¹ := by group
    rw [e1]; exact N.mul_mem (N.mul_mem yN (hc2 _ hq)) (N.inv_mem yN')
  have ec : c = c' := by
    rw [← (h1 c hc).2, ← (h1 c' hc').2, ← hx, ← hx']
    exact QuotientGroup.eq.2 (hNI hw)
  refine ⟨ec, ?_⟩
  have exx : x = x' := by rw [hx, hx', ec]
  have hw2 : (y * t2)⁻¹ * (y' * t2) ∈ N := by
    have e1 : (y * t2)⁻¹ * (y' * t2) = (x * t1 * y * t2)⁻¹ * (x' * t1 * y' * t2) := by
      rw [exx]; group
    rw [e1]; exact hq
  rw [← (h2 d hd).2, ← (h2 d' hd').2, ← hy, ← hy']
  exact QuotientGroup.eq.2 (hNI hw2)

theorem e_surj (h1 : Sec I N t1 f1) (h2 : Sec I N t2 f2) {z : G ⧸ I} (hz : z ∈ dc I (t1 * t2)) :
    ∃ c ∈ dc I t1, ∃ d ∈ dc I t2, ((f1 c * t1 * f2 d * t2 : G) : G ⧸ I) = z := by
  obtain ⟨u, hu, rfl⟩ := hz
  have hc : ((u * t1 : G) : G ⧸ I) ∈ dc I t1 := ⟨u, hu, rfl⟩
  obtain ⟨c, hcc⟩ : ∃ c, c = ((u * t1 : G) : G ⧸ I) := ⟨_, rfl⟩
  rw [← hcc] at hc
  have hk : (f1 c * t1)⁻¹ * (u * t1) ∈ I := QuotientGroup.eq.1 ((h1 c hc).2.trans hcc)
  obtain ⟨k, hkk⟩ : ∃ k, k = (f1 c * t1)⁻¹ * (u * t1) := ⟨_, rfl⟩
  rw [← hkk] at hk
  have hd : ((k * t2 : G) : G ⧸ I) ∈ dc I t2 := ⟨k, hk, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = ((k * t2 : G) : G ⧸ I) := ⟨_, rfl⟩
  rw [← hdd] at hd
  have hm : (f2 d * t2)⁻¹ * (k * t2) ∈ I := QuotientGroup.eq.1 ((h2 d hd).2.trans hdd)
  refine ⟨c, hc, d, hd, QuotientGroup.eq.2 ?_⟩
  have e1 : (f1 c * t1 * f2 d * t2)⁻¹ * (u * (t1 * t2)) = (f2 d * t2)⁻¹ * (k * t2) := by
    rw [hkk]; group
  rw [e1]; exact hm

theorem comp (hNI : N ≤ I) (hc1 : ∀ n ∈ N, t1 * n * t1⁻¹ ∈ N) (hc2 : ∀ n ∈ N, t2 * n * t2⁻¹ ∈ N)
    (h3 : ∀ n ∈ N, (t1 * t2)⁻¹ * n * (t1 * t2) ∈ I → (t1 * t2)⁻¹ * n * (t1 * t2) ∈ N)
    (hf1 : (dc I t1).Finite) (hf2 : (dc I t2).Finite)
    (h1 : Sec I N t1 f1) (h2 : Sec I N t2 f2) {y : Y} (hy : ∀ k ∈ I, ρ k y = y) :
    ∑ᶠ c ∈ dc I t1, ρ c.out (∑ᶠ d ∈ dc I t2, ρ d.out y) = ∑ᶠ c ∈ dc I (t1 * t2), ρ c.out y := by
  have hz : ∀ k ∈ I, ρ k (∑ᶠ d ∈ dc I t2, ρ d.out y) = ∑ᶠ d ∈ dc I t2, ρ d.out y :=
    fun k hk => sum_fixed ρ hf2 hy hk
  let e : (G ⧸ I) × (G ⧸ I) → G ⧸ I := fun p => ((f1 p.1 * t1 * f2 p.2 * t2 : G) : G ⧸ I)
  have hb : Set.BijOn e (↑(hf1.toFinset ×ˢ hf2.toFinset)) (dc I (t1 * t2)) := by
    refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun z hz => ?_⟩
    · simp only [Finset.coe_product, Set.Finite.coe_toFinset, Set.mem_prod] at hp
      exact e_mem hNI hc1 h1 h2 hp.1 hp.2
    · simp only [Finset.coe_product, Set.Finite.coe_toFinset, Set.mem_prod] at hp hq
      obtain ⟨a, b⟩ := e_inj hNI hc1 hc2 h3 h1 h2 hp.1 hq.1 hp.2 hq.2 h
      exact Prod.ext a b
    · obtain ⟨c, hc, d, hd, r⟩ := e_surj h1 h2 hz
      exact ⟨(c, d), by simp [hc, hd], r⟩
  rw [← finsum_mem_eq_of_bijOn e hb (f := fun p => ρ (e p).out y) (g := fun c => ρ c.out y) (fun _ _ => rfl),
    finsum_mem_coe_finset, Finset.sum_product, finsum_mem_eq_finite_toFinset_sum _ hf1]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : c ∈ dc I t1 := hf1.mem_toFinset.1 hc
  rw [out_eq ρ hz (h1 c hc').2, finsum_mem_eq_finite_toFinset_sum _ hf2, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d ∈ dc I t2 := hf2.mem_toFinset.1 hd
  rw [out_eq ρ hy (h2 d hd').2, out_eq ρ hy (g := f1 c * t1 * f2 d * t2) rfl, ← rho_mul]
  congr 2; group
end comp
end NonPolarizableAndCovers.IwahoriDoubleCosetComposition
end
section

open scoped NumberField Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)

namespace NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation
open TameTaylorWilesSystems TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅ IwahoriDoubleCosetComposition
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem nle (x : TameTaylorWilesSystems.Fv w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem nlt (x : TameTaylorWilesSystems.Fv w) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff

theorem iwahori_le_iwahori₄ : AutomorphicRepresentationsGL.Iw w n ≤ TameTaylorWilesSystems.IwahoriSubgroup₃ w n :=
  (Subgroup.closure_le _).2 fun _ hg => Subgroup.subset_closure
    ⟨fun i j => ⟨(nle _).1 ((SymplecticTransfer.mem_integralGLSubgroup.1 hg.1).1 i j), (nle _).1 ((SymplecticTransfer.mem_integralGLSubgroup.1 hg.1).2 i j)⟩,
      fun i j h => (nlt _).1 (hg.2 i j h)⟩

theorem iwahori_ge_iwahori : TameTaylorWilesSystems.IwahoriSubgroup₃ w n ≤ AutomorphicRepresentationsGL.Iw w n :=
  (Subgroup.closure_le _).2 fun _ hg => Subgroup.subset_closure
    ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => (nle _).2 (hg.1 i j).1, fun i j => (nle _).2 (hg.1 i j).2⟩,
      fun i j h => (nlt _).2 (hg.2 i j h)⟩

theorem iwahori_eq_iwahori : AutomorphicRepresentationsGL.Iw w n = TameTaylorWilesSystems.IwahoriSubgroup₃ w n := le_antisymm iwahori_le_iwahori₄ iwahori_ge_iwahori

theorem torusElement_eq_diagonal_uniformiser (a : Fin n → ℤ) : SymplecticTransfer.tμ n w a = uniformiserDiagonal₂ (SymplecticTransfer.unif w) a := Units.ext rfl

theorem unif_chosen_uniformizer : Unif (SymplecticTransfer.unif w) := HilbertGaloisRepresentation.IsRamificationPair.valuation_uniformizer_eq_exp_neg_one

theorem iwahori_doubleCoset_finite (g : GLv (Fin n) w) : (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w n) g).Finite := by
  obtain ⟨h1, h2, -⟩ := SimpleTraceFormula.iwahoriBruhat E w n (SymplecticTransfer.unif w) (SymplecticTransfer.norm_unif w)
  exact UnitaryTraceComparison.Gl.finite_doubleCoset_of_compact_open h1 h2 g

theorem fac {a : Fin n → ℤ} (ha : Antitone a) : ∀ u ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w n, ∃ x ∈ (IntegralUnitriangularGroup : Subgroup (Gv w n)),
    (uniformiserDiagonal₂ (SymplecticTransfer.unif w) a)⁻¹ * (x⁻¹ * u) * uniformiserDiagonal₂ (SymplecticTransfer.unif w) a ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w n := fun u hu => by
  obtain ⟨x, hx, hl⟩ := ul finIdx hu
  exact ⟨x, hx, lower_conj finIdx unif_chosen_uniformizer ha ((TameTaylorWilesSystems.IwahoriSubgroup₃ w n).mul_mem ((TameTaylorWilesSystems.IwahoriSubgroup₃ w n).inv_mem (Nn_le finIdx hx)) hu) hl⟩

end NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation

namespace NonPolarizableAndCovers
open IwahoriDoubleCosetFactorisation in
theorem iwahoriOperatorsMultiply_holds : IwahoriOperatorsMultiply := fun E _ _ w n => by
  refine ⟨iwahori_doubleCoset_finite, fun Y _ ρ y hy a b ha hb => ?_⟩
  rw [iwahori_eq_iwahori] at hy ⊢
  have f : ∀ g, (UnitaryTraceComparison.dc (TameTaylorWilesSystems.IwahoriSubgroup₃ w n) g).Finite := fun g => iwahori_eq_iwahori (w := w) (n := n) ▸ iwahori_doubleCoset_finite g
  obtain ⟨f1, h1⟩ := IwahoriDoubleCosetComposition.sec_exists (fac (w := w) ha)
  obtain ⟨f2, h2⟩ := IwahoriDoubleCosetComposition.sec_exists (fac (w := w) hb)
  simp only [torusElement_eq_diagonal_uniformiser]
  rw [TameTaylorWilesSystems.IntegralUnitriangular₂.dia_add_eq_mul]
  refine IwahoriDoubleCosetComposition.comp ρ (TameTaylorWilesSystems.DoubleCosetRepresentatives₅.Nn_le TameTaylorWilesSystems.finIdx) (fun x hx => TameTaylorWilesSystems.DoubleCosetRepresentatives₅.conj_mem_unitriangular_of_antitone unif_chosen_uniformizer ha hx)
    (fun x hx => TameTaylorWilesSystems.DoubleCosetRepresentatives₅.conj_mem_unitriangular_of_antitone unif_chosen_uniformizer hb hx) (fun x hx h => ?_) (f _) (f _) h1 h2 hy
  rw [← TameTaylorWilesSystems.IntegralUnitriangular₂.dia_add_eq_mul] at h ⊢
  exact TameTaylorWilesSystems.DoubleCosetRepresentatives₅.conj_Nn TameTaylorWilesSystems.finIdx _ _ hx h
end NonPolarizableAndCovers
end
section
open NumberField Matrix MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula SimpleTraceFormula.Iw
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.IwahoriCharacterEigenvector
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem reps_I {a : Fin n → ℤ} {R : Finset (GLv (Fin n) v)} (ha : Antitone a) (h : Reps a R) :
    DefiniteUnitaryGroup.IsReps (AutomorphicRepresentationsGL.Iw v n) (tG v a) (R.image (· * tG v a)) := by
  constructor
  · intro j hj
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨r, N_I (h.1 r hr), 1, one_mem _, by group⟩
  · intro x hx y hy
    obtain ⟨u, u1, u2, l, l1, l2, rfl⟩ := fact hx
    obtain ⟨r, ⟨r1, r2⟩, r3⟩ := h.2 u ⟨u1, I_le u2⟩
    have k : ∀ s, (s * tG v a)⁻¹ * (u * l * tG v a * y) ∈ AutomorphicRepresentationsGL.Iw v n ↔
        (tG v a)⁻¹ * (s⁻¹ * u) * tG v a ∈ AutomorphicRepresentationsGL.Iw v n := fun s => by
      rw [← mul_mem_cancel_right (y := (tG v a)⁻¹ * (s⁻¹ * u) * tG v a) (mul_mem (low ha l1 l2) hy)]
      exact iff_of_eq (congrArg _ (by group))
    refine ⟨r * tG v a, ⟨Finset.mem_image_of_mem _ r1,
      (k r).2 (N_I ⟨tN (mul_mem (inv_mem (h.1 r r1).1) u1) a, mem_H.1 r2⟩)⟩, ?_⟩
    rintro j ⟨j1, j2⟩
    obtain ⟨s, s1, rfl⟩ := Finset.mem_image.1 j1
    rw [r3 s ⟨s1, mem_H.2 (I_le ((k s).1 j2))⟩]
theorem commute_iwahoriOperators {ρ : Rp (GLv (Fin n) v)} (hs : Smooth ρ.π) (a b : {a : Fin n → ℤ // Antitone a}) :
    Commute (IwahoriHeckeOperator₃ hs a.1) (IwahoriHeckeOperator₃ hs b.1) := by
  rw [Commute, SemiconjBy, ← iwahoriHeckeOperator_add _ a.2 b.2, ← iwahoriHeckeOperator_add _ b.2 a.2, add_comm]
variable [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ]
  {ρ : Rp (GLv (Fin n) v)} (O : SmoothOperatorCalculus) (hs : Smooth ρ.π)
include μ O
theorem mu_ne : (μ.real (AutomorphicRepresentationsGL.Iw v n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
  ⟨I_open.measure_ne_zero _ ⟨1, one_mem _⟩, I_cpt.measure_lt_top.ne⟩)
include hs
theorem hecke_eq_smul_iwahoriOperator {a : Fin n → ℤ} (ha : Antitone a) (y : fx ρ.π (AutomorphicRepresentationsGL.Iw v n)) :
    UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw v n) (tμ n v a) y.1 = ((qv v : ℂ) ^ SS' 0 (mu n) (mu n) a) • (IwahoriHeckeOperator₃ hs a y).1 := by
  obtain ⟨R, h⟩ := ex_reps (v := v) a
  have c := cnt ha h (mu n)
  rw [Finset.filter_true_of_mem fun r hr => ⟨r, h.1 r hr, rad_le_par (h.1 r hr).1, by simp⟩] at c
  have tm : tμ n v a = tG v a := Units.ext rfl
  have hy : ∀ k ∈ AutomorphicRepresentationsGL.Iw v n, ρ.π k y.1 = y.1 := fun k hk => y.2 k hk
  rw [tm, UnitaryTraceFormula.LocalRepresentationTraces.heckeOperator_eq_sum_reps ρ _ _ (UnitaryBaseChange.InertHeckeOperators.doubleCoset_cosets_finite I_open I_cpt _) (reps_I ha h) hy,
    Finset.sum_image fun _ _ _ _ e => mul_right_cancel e]
  have hm : ∑ r ∈ R, ρ.π (r * tG v a) y.1 ∈ fx ρ.π (AutomorphicRepresentationsGL.Iw v n) := by
    have := op_mem μ O hs (tG v a) y.1
    rw [op_val μ O hs ha h y.2] at this
    exact (Submodule.smul_mem_iff _ (mu_ne μ O)).1 this
  rw [← ej_eq_self_of_mem_fx hs I_cpt hm, map_sum, Finset.sum_congr rfl fun r hr => by rw [pi_mul, ej_apply_translate _ _ (N_I (h.1 r hr))],
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, ← Complex.ofReal_zpow, ← c, Complex.ofReal_natCast]
  rfl
theorem ev_of_char (y : fx ρ.π (AutomorphicRepresentationsGL.Iw v n)) (y0 : y ≠ 0) (χ : {a : Fin n → ℤ // Antitone a} → ℂ)
    (hχ : ∀ a, IwahoriHeckeOperator₃ hs a.1 y = χ a • y) : ∃ α, HasIwahoriEigenvector ρ α ∧ ∀ a : {a : Fin n → ℤ // Antitone a},
      (qv v : ℂ) ^ SS' 0 (mu n) (mu n) a.1 * χ a = refinementEigenvalue v α a.1 := by
  obtain ⟨α, α0, hα⟩ := CommutingJointCharacters.exists_refinement_of_character (v := v) χ
    (fun a e => y0 (UU_injective_of_antitone hs a.2 (by rw [hχ, e, zero_smul, map_zero])))
    fun a b => smul_left_injective ℂ y0 (by
      have e1 := hχ ⟨a.1 + b.1, a.2.add b.2⟩
      simp only at e1
      show χ _ • y = (χ a * χ b) • y
      rw [← e1, iwahoriHeckeOperator_add _ a.2 b.2, Module.End.mul_apply, hχ, map_smul, hχ, smul_smul, mul_comm])
  refine ⟨α, ⟨α0, y.1, fun e => y0 (Subtype.ext e), fun k => y.2 k.1 k.2, fun a ha => ?_⟩, hα⟩
  rw [hecke_eq_smul_iwahoriOperator μ O hs ha y, hχ ⟨a, ha⟩, Submodule.coe_smul, smul_smul, hα ⟨a, ha⟩]
theorem mem_M (g : ρ.Good) (M : Multiset (Fin n → ℂ)) (h0 : ∀ β ∈ M, ∀ i, β i ≠ 0)
    (htr : ∀ a : Fin n → ℤ, StrictAnti a → trR μ ρ (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) (tμ n v a)) = μ.real (AutomorphicRepresentationsGL.Iw v n) *
      (qv v : ℂ) ^ (∑ i, rhoB n i * a i) * (M.map fun α => ∏ i, α i ^ a i).sum) {α : Fin n → ℂ}
    (hα : HasIwahoriEigenvector ρ α) : α ∈ M := by
  have := fd_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v ρ.π g.1 g.2) (I_open (v := v) (n := n))
  obtain ⟨M', -, m2, m3, m4⟩ := CommutingJointCharacters.exists_jointCharacter_multiset _ (fx ρ.π (AutomorphicRepresentationsGL.Iw v n))
    (fun a : {a : Fin n → ℤ // Antitone a} => IwahoriHeckeOperator₃ hs a.1) (commute_iwahoriOperators hs) rfl
  have ex : ∀ χ, ∃ β : Fin n → ℂ, χ ∈ M' → (∀ i, β i ≠ 0) ∧ ∀ a : {a : Fin n → ℤ // Antitone a},
      (qv v : ℂ) ^ SS' 0 (mu n) (mu n) a.1 * χ a = refinementEigenvalue v β a.1 := fun χ => by
    by_cases h : χ ∈ M'
    · obtain ⟨l, l0, hl⟩ := m3 χ h
      obtain ⟨y, hy⟩ := not_forall.1 fun e => l0 (LinearMap.ext e)
      obtain ⟨β, b0, hb⟩ := CommutingJointCharacters.exists_refinement_of_character (v := v) χ (fun a e => l0 (LinearMap.ext fun x => by
        obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective (UU_injective_of_antitone hs a.2) x
        rw [hl, e, zero_mul]; rfl)) fun a b => mul_right_cancel₀ hy (by
          rw [← hl, iwahoriHeckeOperator_add _ a.2 b.2, Module.End.mul_apply, hl, hl, mul_assoc])
      exact ⟨β, fun _ => ⟨b0, hb⟩⟩
    · exact ⟨0, fun e => absurd e h⟩
  choose β hβ using ex
  have tm : ∀ a, tμ n v a = tG v a := fun a => Units.ext rfl
  have c0 : ∀ a, (qv v : ℂ) ^ SS' 0 (mu n) (mu n) a ≠ 0 := fun a => zpow_ne_zero _ q0
  have P0 : ∀ a : Fin n → ℤ, (qv v : ℂ) ^ (∑ i, rhoB n i * a i) ≠ 0 := fun a e =>
    c0 a (by rw [CommutingJointCharacters.cpow_eq_cpow_rho_mul_cpow_rho, e, zero_mul])
  have eM : M = M'.map β := by
    refine multiset_eq_of_character_sums_eq (fun γ hγ => ?_) fun a ha => mul_left_cancel₀ (mul_ne_zero (mu_ne μ O) (P0 a))
      ((htr a ha).symm.trans ?_)
    · rcases Multiset.mem_add.1 hγ with h | h
      · exact h0 γ h
      · obtain ⟨χ, h', rfl⟩ := Multiset.mem_map.1 h
        exact (hβ χ h').1
    · rw [tm, trace_doubleCoset_eq_trace_iwahoriHeckeOperator μ O hs ha.antitone, m2 ⟨a, ha.antitone⟩, Multiset.map_map, mul_assoc, mul_assoc,
        ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left,
        ← Multiset.sum_map_mul_left]
      refine congrArg _ (Multiset.map_congr rfl fun χ h => ?_)
      simp only [Function.comp]
      rw [(hβ χ h).2 ⟨a, ha.antitone⟩]; rfl
  obtain ⟨α0, y, y0, ym, hy⟩ := hα
  let y' : fx ρ.π (AutomorphicRepresentationsGL.Iw v n) := ⟨y, fun k hk => ym ⟨k, hk⟩⟩
  have hχ : ∀ a : {a : Fin n → ℤ // Antitone a}, IwahoriHeckeOperator₃ hs a.1 y' =
      (((qv v : ℂ) ^ SS' 0 (mu n) (mu n) a.1)⁻¹ * refinementEigenvalue v α a.1) • y' := fun a => Subtype.ext (by
    have := hecke_eq_smul_iwahoriOperator μ O hs a.2 y'
    rw [hy a.1 a.2] at this
    rw [Submodule.coe_smul, mul_smul, show y'.1 = y from rfl, this, inv_smul_smul₀ (c0 _)])
  have mem := m4 _ y' (fun e => y0 (congrArg Subtype.val e)) hχ
  have e1 := (hβ _ mem).2
  have nz : ∀ γ ∈ ({α} : Multiset (Fin n → ℂ)) + {β _}, ∀ i, γ i ≠ 0 := fun γ hγ => by
    rcases Multiset.mem_add.1 hγ with h | h <;> rw [Multiset.mem_singleton.1 h]
    · exact α0
    · exact (hβ _ mem).1
  have : α = β _ := Multiset.singleton_inj.1 (multiset_eq_of_character_sums_eq nz fun a ha => by
    have := e1 ⟨a, ha.antitone⟩
    rw [mul_inv_cancel_left₀ (c0 _)] at this
    simpa using mul_left_cancel₀ (P0 a) this)
  rw [this, eM]; exact Multiset.mem_map_of_mem _ mem
end NonPolarizableAndCovers.IwahoriCharacterEigenvector
end
end
section
open NumberField Matrix MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula SimpleTraceFormula.Iw
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone
theorem fundamentalCoweight_antitone₂ (N k : ℕ) : Antitone (fundamentalCoweight N k) := fun i j hij => by
  have := Fin.le_iff_val_le_val.1 hij
  simp only [fundamentalCoweight]; split_ifs <;> omega
theorem residueCard_cpow_neg_ne_zero {F : Type} [Field F] [NumberField F] {v : Pl F} (z : ℂ) : (qv v : ℂ) ^ (-z) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero q0]; exact Complex.exp_ne_zero _
end NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone
theorem NonPolarizableAndCovers.iwLoc_holds : NonPolarizableAndCovers.IwahoriRefinementsImplication := fun _ _ _ hT _ E _ w N ρ hN g => by
  let m : MeasurableSpace (GLv (Fin N) w) := borel _
  have : BorelSpace (GLv (Fin N) w) := ⟨rfl⟩
  have : LG (GLv (Fin N) w) := SimpleTraceFormula.locallyCompactGroup_generalLinear
  obtain ⟨μ, uμ⟩ := SimpleTraceFormula.exists_isTwoSidedHaarMeasure_generalLinear (v := w) (n := N)
  obtain ⟨M, h1, -, h3, -, h5⟩ := hT E w N μ hN ρ g
  have O := SimpleTraceFormula.operatorDatum
  have hs := g.1
  have h0 : ∀ β ∈ M, ∀ i, β i ≠ 0 := fun β hb i => by
    obtain ⟨z, hz, -⟩ := h1 β hb
    rw [hz i]; exact NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone.residueCard_cpow_neg_ne_zero _
  have memM : ∀ α, NonPolarizableAndCovers.HasIwahoriEigenvector ρ α → α ∈ M := fun α hα => NonPolarizableAndCovers.IwahoriCharacterEigenvector.mem_M μ O hs g M h0 h3 hα
  have := fd_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL w ρ.π g.1 g.2) (I_open (v := w) (n := N))
  refine ⟨fun hf => ?_, fun y hy y0 c hc => ?_, fun α hα => ⟨fun hu => (h5 α (memM α hα) hu).1, fun sph => ?_, fun ρ' e => ?_⟩⟩
  · obtain ⟨y, y0, hy⟩ := hf
    have : Nontrivial (fx ρ.π (AutomorphicRepresentationsGL.Iw w N)) := ⟨⟨⟨y, hy⟩, 0, fun e => y0 (congrArg Subtype.val e)⟩⟩
    obtain ⟨χ, x, x0, hx⟩ := SimpleTraceFormula.Iw.eig (V := fx ρ.π (AutomorphicRepresentationsGL.Iw w N))
      (fun a : {a : Fin N → ℤ // Antitone a} => IwahoriHeckeOperator₃ hs a.1) (NonPolarizableAndCovers.IwahoriCharacterEigenvector.commute_iwahoriOperators hs)
    obtain ⟨α, hα, -⟩ := NonPolarizableAndCovers.IwahoriCharacterEigenvector.ev_of_char μ O hs x x0 χ hx
    exact ⟨α, hα⟩
  · let y' : fx ρ.π (AutomorphicRepresentationsGL.Iw w N) := ⟨y, fun k hk => hy ⟨k, hk⟩⟩
    let W : Submodule ℂ (fx ρ.π (AutomorphicRepresentationsGL.Iw w N)) := ⨅ (k : ℕ) (_ : k ≤ N),
      Module.End.eigenspace (IwahoriHeckeOperator₃ hs (fundamentalCoweight N k)) (((qv w : ℂ) ^ SS' 0 (mu N) (mu N) (fundamentalCoweight N k))⁻¹ * c k)
    have mW : ∀ x, x ∈ W ↔ ∀ k ≤ N, IwahoriHeckeOperator₃ hs (fundamentalCoweight N k) x =
        (((qv w : ℂ) ^ SS' 0 (mu N) (mu N) (fundamentalCoweight N k))⁻¹ * c k) • x := fun x => by
      simp only [W, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    have yW : y' ∈ W := (mW y').2 fun k hk => Subtype.ext (by
      have := NonPolarizableAndCovers.IwahoriCharacterEigenvector.hecke_eq_smul_iwahoriOperator μ O hs (NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone.fundamentalCoweight_antitone₂ N k) y'
      rw [hc k hk] at this
      rw [Submodule.coe_smul, mul_smul, show y'.1 = y from rfl, this, inv_smul_smul₀ (zpow_ne_zero _ q0)])
    obtain ⟨χ, x, xW, x0, hx⟩ := NonPolarizableAndCovers.CommutingJointCharacters.eig_sub (fun a : {a : Fin N → ℤ // Antitone a} => IwahoriHeckeOperator₃ hs a.1)
      (NonPolarizableAndCovers.IwahoriCharacterEigenvector.commute_iwahoriOperators hs) W (fun a x hx => (mW _).2 fun k hk => by
        show IwahoriHeckeOperator₃ hs (fundamentalCoweight N k) (IwahoriHeckeOperator₃ hs a.1 x) = _ • IwahoriHeckeOperator₃ hs a.1 x
        rw [← Module.End.mul_apply, (NonPolarizableAndCovers.IwahoriCharacterEigenvector.commute_iwahoriOperators hs ⟨fundamentalCoweight N k, NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone.fundamentalCoweight_antitone₂ N k⟩ a).eq,
          Module.End.mul_apply, (mW x).1 hx k hk, map_smul])
      y' yW (fun e => y0 (congrArg Subtype.val e))
    obtain ⟨α, hα, he⟩ := NonPolarizableAndCovers.IwahoriCharacterEigenvector.ev_of_char μ O hs x x0 χ hx
    refine ⟨α, hα, fun k hk => ?_⟩
    have e2 : χ ⟨fundamentalCoweight N k, NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone.fundamentalCoweight_antitone₂ N k⟩ = ((qv w : ℂ) ^ SS' 0 (mu N) (mu N) (fundamentalCoweight N k))⁻¹ * c k :=
      smul_left_injective ℂ x0 ((hx ⟨fundamentalCoweight N k, NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone.fundamentalCoweight_antitone₂ N k⟩).symm.trans ((mW x).1 xW k hk))
    rw [← he ⟨fundamentalCoweight N k, NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone.fundamentalCoweight_antitone₂ N k⟩, e2, mul_inv_cancel_left₀ (zpow_ne_zero _ q0)]
  · obtain ⟨z, hz, hsub⟩ := h1 α (memM α hα)
    have hH : AutomorphicRepresentationsGL.HeckeM ρ α := ⟨sph, z, hsub, hz⟩
    have ex : ∃ t, ∃ β, AutomorphicRepresentationsGL.HeckeM ρ β ∧ t = AutomorphicRepresentationsGL.ms β := ⟨_, α, hH, rfl⟩
    obtain ⟨β, hβ, e⟩ := Classical.epsilon_spec ex
    have := RankinSelbergTheory.GammaVerticalStrips.satakeMultiset_twist_absDet hβ g.1 hH g.1 (LinearEquiv.refl ℂ _) 0 fun g y => by simp
    exact e.trans (by simpa using this)
  · obtain ⟨e, he⟩ := e
    obtain ⟨α0, y, y0, ym, hy⟩ := hα
    have fix : ∀ k ∈ AutomorphicRepresentationsGL.Iw w N, ρ.π k y = y := fun k hk => ym ⟨k, hk⟩
    have fix' : ∀ k ∈ AutomorphicRepresentationsGL.Iw w N, ρ'.π k (e y) = e y := fun k hk => (he k y).symm.trans (congrArg e (fix k hk))
    refine ⟨α0, e y, e.map_ne_zero_iff.2 y0, fun k => fix' k.1 k.2, fun a ha => ?_⟩
    have hf := UnitaryBaseChange.InertHeckeOperators.doubleCoset_cosets_finite I_open I_cpt (tμ N w a)
    have R := UnitaryTraceFormula.LocalRepresentationTraces.isReps_doubleCoset_out _ _ hf
    rw [UnitaryTraceFormula.LocalRepresentationTraces.heckeOperator_eq_sum_reps ρ' _ _ hf R fix', Finset.sum_congr rfl fun x _ => (he x y).symm, ← map_sum,
      ← UnitaryTraceFormula.LocalRepresentationTraces.heckeOperator_eq_sum_reps ρ _ _ hf R fix, hy a ha, map_smul]
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.TraceClosure

theorem trace_closure_holds : TrCl := by
  intro k _ _ p _ ι N S lam lam' b b' r r' ε hN hb hb' hr hr' hε g hg
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨B1, fB1, hB1⟩ : ∃ B1 : Set (Pl k), B1.Finite ∧ ∀ w ∉ B1, cP w ≠ w →
      ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (lam w)) :=
    ⟨_, Filter.eventually_cofinite.1 hr.2.2, fun w hw => not_not.1 hw⟩
  obtain ⟨B2, fB2, hB2⟩ : ∃ B2 : Set (Pl k), B2.Finite ∧ ∀ w ∉ B2, cP w ≠ w →
      ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r' (NormalizedHeckePolynomial (n + 1) w (lam' w)) :=
    ⟨_, Filter.eventually_cofinite.1 hr'.2.2, fun w hw => not_not.1 hw⟩
  have fB : ((S : Set (Pl k)) ∪ B1 ∪ B2).Finite := (S.finite_toSet.union fB1).union fB2
  have hc : ContinuousOn (fun x => ‖(gen r' x).val.trace - (gen r x).val.trace‖) (Gal k) :=
    ((continuous_id.matrix_trace.comp_continuousOn hr'.1.2).sub
      (continuous_id.matrix_trace.comp_continuousOn hr.1.2)).norm
  refine ContinuousWithinAt.closure_le (FramedDeformation.CrystallineBox.InverseFrobeniusTraces.gal_subset_closure_inverseFrobenii fB hg)
    ((hc g hg).mono FramedDeformation.CrystallineBox.InverseFrobeniusTraces.inverseFrobenii_subset_gal) continuousWithinAt_const ?_
  rintro _ ⟨u, v, φ, ⟨h1, h2⟩, h3, rfl⟩
  have hu : u ∉ S := fun h => h1 (Or.inl (Or.inl h))
  have u1 : u ∉ B1 := fun h => h1 (Or.inl (Or.inr h))
  have u2 : u ∉ B2 := fun h => h1 (Or.inr h)
  rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, FramedDeformation.CrystallineBox.InverseFrobeniusTraces.tr_frob ι hb v hu h2 h3 (hB1 u u1 h2 v),
    FramedDeformation.CrystallineBox.InverseFrobeniusTraces.tr_frob ι hb' v hu h2 h3 (hB2 u u2 h2 v)]
  exact hε _

end NonPolarizableAndCovers.TraceClosure
end
end
section
namespace NonPolarizableAndCovers

theorem trCl_holds : NonPolarizableAndCovers.TrCl := TraceClosure.trace_closure_holds

theorem slope_holds₂ : NonPolarizableAndCovers.Slp := SlopeNormRatio.slope_property_holds

end NonPolarizableAndCovers
end
