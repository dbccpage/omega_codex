import Mathlib
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenFinitenessStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusOnPeriodRings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
section

open Matrix

namespace PeriodModule.KernelMaximalMinors

def rowSubmatrix {R J : Type} {r : ℕ} (M : J → Fin r → R) (f : Fin r → J) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun k l => M (f k) l

def optionRowMatrix {R J : Type} [Zero R] {r : ℕ} (M : J → Fin r → R) (g : Fin r → Option J) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun k l => (g k).elim 0 fun j => M j l

theorem ker_det {R J : Type} [CommRing R] [IsDomain R] {r : ℕ} (M : J → Fin r → R) (v : Fin r → R)
    (hv : v ≠ 0) (hk : ∀ j, ∑ l, v l * M j l = 0) (f : Fin r → J) : (rowSubmatrix M f).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, funext fun k => ?_⟩
  simp only [mulVec, dotProduct, rowSubmatrix, of_apply, Pi.zero_apply]
  rw [← hk (f k)]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem field_det {K J : Type} [Field K] {r : ℕ} (M : J → Fin r → K)
    (hi : ∀ v : Fin r → K, (∀ j, ∑ l, v l * M j l = 0) → v = 0) :
    ∃ f : Fin r → J, (rowSubmatrix M f).det ≠ 0 := by
  classical
  have htop : Submodule.span K (Set.range M) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hmap⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    apply hφ
    have hv := hi (fun l => φ (Pi.single l 1)) (fun j => by
      have h1 : φ (M j) = 0 := by
        have : φ (M j) ∈ (Submodule.span K (Set.range M)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
        rw [hmap] at this
        exact this
      have e := (Pi.basisFun K (Fin r)).sum_repr (M j)
      simp only [Pi.basisFun_repr, Pi.basisFun_apply] at e
      have h2 : φ (M j) = ∑ l, M j l * φ (Pi.single l 1) := by
        conv_lhs => rw [← e]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
      calc ∑ l, φ (Pi.single l 1) * M j l = φ (M j) := by
            rw [h2]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = 0 := h1)
    exact (Pi.basisFun K (Fin r)).ext fun l => by simpa using congrFun hv l
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent K (Set.range M)
  have hfin : b.Finite := LinearIndependent.setFinite hbli
  have := hfin.fintype
  have hcard : Fintype.card b = r := by
    have := finrank_span_set_eq_card (R := K) (s := b) hbli
    rw [hbspan, htop, finrank_top, Module.finrank_fin_fun, Set.toFinset_card] at this
    exact this.symm
  let e : Fin r ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ k, ∃ j, M j = (e k : Fin r → K) := fun k => hbs (e k).2
  choose f hf using hmem
  refine ⟨f, ?_⟩
  have hli : LinearIndependent K (rowSubmatrix M f).row := by
    have : (rowSubmatrix M f).row = fun k => ((e k : b) : Fin r → K) := funext fun k => by
      ext l; simp [rowSubmatrix, Matrix.row, hf]
    rw [this]
    exact hbli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hli)).ne_zero


theorem dom_det {R J : Type} [CommRing R] [IsDomain R] {r : ℕ} (M : J → Fin r → R)
    (hi : ∀ v : Fin r → R, (∀ j, ∑ l, v l * M j l = 0) → v = 0) :
    ∃ f : Fin r → J, (rowSubmatrix M f).det ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := field_det (fun j l => algebraMap R (FractionRing R) (M j l)) (fun w hw => by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ w
    choose u hu using fun l => hb l (Finset.mem_univ l)
    have hu0 : u = 0 := hi u fun j => by
      apply IsFractionRing.injective R (FractionRing R)
      rw [map_zero, map_sum]
      simp only [map_mul, hu, smul_mul_assoc, ← Finset.smul_sum, hw j, smul_zero]
    have hb0 : algebraMap R (FractionRing R) (b : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    funext l
    have := hu l
    rw [hu0, Pi.zero_apply, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hb0)
  refine ⟨f, fun h => hf ?_⟩
  rw [show rowSubmatrix (fun j l => algebraMap R (FractionRing R) (M j l)) f =
    (algebraMap R (FractionRing R)).mapMatrix (rowSubmatrix M f) from rfl, ← RingHom.map_det, h, map_zero]

theorem det_lin {C : Type} [CommRing C] {r : ℕ} (B : Matrix (Fin r) (Fin r) C) (i : Fin r)
    (w : Fin r → C) : (B.updateRow i w).det = ∑ l, (B.updateRow i (Pi.single l 1)).det * w l := by
  have hw : w = ∑ l, w l • (Pi.single l 1 : Fin r → C) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [← Matrix.cramer_transpose_apply, map_sum, Finset.sum_apply]
  simp only [Matrix.cramer_transpose_apply, Matrix.det_updateRow_smul, mul_comm]

theorem row_ker {C J : Type} [CommRing C] {r : ℕ} (M : J → Fin r → C) (g : Fin r → Option J)
    (i : Fin r) (hg : ∀ k, k ≠ i → g k ≠ none) (j : J) :
    ∑ l, ((optionRowMatrix M g).updateRow i (Pi.single l 1)).det * M j l =
      (rowSubmatrix M fun k => if k = i then j else (g k).getD j).det := by
  classical
  rw [← det_lin]
  congr 1
  ext k l
  by_cases hk : k = i
  · subst hk; simp [rowSubmatrix]
  · obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 (hg k hk)
    simp [rowSubmatrix, optionRowMatrix, hk, hj']

theorem line_det {R J : Type} [CommRing R] [IsDomain R] {r : ℕ} (M : J → Fin r → R) (v : Fin r → R)
    (hv : v ≠ 0) (hk : ∀ j, ∑ l, v l * M j l = 0)
    (hl : ∀ w : Fin r → R, (∀ j, ∑ l, w l * M j l = 0) →
      ∃ a b : R, (a ≠ 0 ∨ b ≠ 0) ∧ a • w = b • v) :
    ∃ (g : Fin r → Option J) (i l₀ : Fin r), (∀ k, k ≠ i → g k ≠ none) ∧
      ((optionRowMatrix M g).updateRow i (Pi.single l₀ 1)).det ≠ 0 := by
  classical
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, v l₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  let M' : Option J → Fin r → R := fun o => o.elim (Pi.single l₀ 1) M
  obtain ⟨f, hf⟩ := dom_det M' (fun w hw => by
    obtain ⟨a, b, hab, he⟩ := hl w (fun j => hw (some j))
    have h0 : w l₀ = 0 := by
      have := hw none
      simpa [M', Pi.single_apply] using this
    have hb : b = 0 := by
      have := congrFun he l₀
      simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hl₀
    have ha : a ≠ 0 := hab.resolve_right (not_not.2 hb)
    funext l
    have := congrFun he l
    simp only [Pi.smul_apply, smul_eq_mul, hb, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left ha)
  obtain ⟨i, hi⟩ : ∃ i, f i = none := by
    by_contra h
    push Not at h
    choose g' hg' using fun k => Option.ne_none_iff_exists'.1 (h k)
    apply hf
    rw [show rowSubmatrix M' f = rowSubmatrix M g' by ext k l; simp [rowSubmatrix, M', hg']]
    exact ker_det M v hv hk g'
  have hne : ∀ k, k ≠ i → f k ≠ none := fun k hki hk' => hf
    (Matrix.det_zero_of_row_eq hki (by ext l; simp [rowSubmatrix, hk', hi]))
  refine ⟨f, i, l₀, hne, ?_⟩
  convert hf using 2
  ext k l
  by_cases hki : k = i
  · subst hki; simp [rowSubmatrix, M', hi]
  · obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 (hne k hki)
    simp [rowSubmatrix, optionRowMatrix, M', hki, hj']

end PeriodModule.KernelMaximalMinors
end
section

open PadicHodge

namespace PeriodModule
namespace ContinuousHomModP
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def ContinuousHomZMod (G : Subgroup (Γ p)) : Set (G → ZMod p) :=
  {ψ | (∀ a b, ψ (a * b) = ψ a + ψ b) ∧
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g : G, g.1 ∈ U → ψ g = 0}

variable (p) in
def pTorsionAddSubgroup (T : Type) [AddCommGroup T] : AddSubgroup T where
  carrier := {t | p • t = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [nsmul_add, ha, hb, add_zero]
  zero_mem' := nsmul_zero p
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, ha, neg_zero]

theorem exists_fun {M : Type} [AddCommGroup M] (hM : ∀ x : M, p • x = 0) {x : M} (hx : x ≠ 0) :
    ∃ φ : M →+ ZMod p, φ x ≠ 0 := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod p) M) := ⟨AddCommGroup.zmodModule hM⟩
  have hF : Module.Free (ZMod p) M := by exact Module.Free.of_divisionRing (ZMod p) M
  let b := Module.Free.chooseBasis (ZMod p) M
  have h0 : b.repr x ≠ 0 := b.repr.map_ne_zero_iff.2 hx
  obtain ⟨j, hj⟩ := not_forall.1 fun h => h0 (Finsupp.ext h)
  exact ⟨(b.coord j).toAddMonoidHom, hj⟩

theorem core {G : Subgroup (Γ p)} {T : Type} [AddCommGroup T] (f : G → T)
    (hf : ∀ a b, f (a * b) = f a + f b) (hp : ∀ g, p • f g = 0) (B : ℕ → AddSubgroup T)
    (hB : Antitone B) (hsep : ∀ t, (∀ K, t ∈ B K) → t = 0)
    (hc : ∀ K, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g : G, g.1 ∈ U → f g ∈ B K)
    (hX : (ContinuousHomZMod p G).Finite) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g : G, g.1 ∈ U → f g = 0 := by
  let f' : G → pTorsionAddSubgroup p T := fun g => ⟨f g, hp g⟩
  let B' : ℕ → AddSubgroup (pTorsionAddSubgroup p T) := fun K => (B K).comap (pTorsionAddSubgroup p T).subtype
  let D : ℕ → Set (G → ZMod p) := fun K =>
    {ψ | ∃ φ : pTorsionAddSubgroup p T →+ ZMod p, (∀ t ∈ B' K, φ t = 0) ∧ ψ = fun g => φ (f' g)}
  have hDX : ∀ K, D K ⊆ ContinuousHomZMod p G := by
    rintro K _ ⟨φ, hφ, rfl⟩
    refine ⟨fun a b => ?_, ?_⟩
    · have : f' (a * b) = f' a + f' b := Subtype.ext (hf a b)
      simp only [this, map_add]
    · obtain ⟨U, hU, hUB⟩ := hc K
      exact ⟨U, hU, fun g hg => hφ _ (hUB g hg)⟩
  have hDm : Monotone D := by
    rintro K K' hK _ ⟨φ, hφ, rfl⟩
    exact ⟨φ, fun t ht => hφ t (hB hK ht), rfl⟩
  have hfin : (Set.range D).Finite :=
    hX.finite_subsets.subset (by rintro _ ⟨K, rfl⟩; exact hDX K)
  obtain ⟨_, ⟨K0, rfl⟩, hmax⟩ := hfin.exists_maximal (Set.range_nonempty D)
  have hK0 : ∀ K, D K ⊆ D K0 := fun K =>
    (hDm (le_max_left K K0)).trans (hmax ⟨_, rfl⟩ (hDm (le_max_right K K0)))
  obtain ⟨U, hU, hUB⟩ := hc K0
  refine ⟨U, hU, fun g hg => ?_⟩
  by_contra ht
  obtain ⟨K1, hK1⟩ : ∃ K, f g ∉ B K := by
    by_contra h
    push Not at h
    exact ht (hsep _ h)
  have hK : f g ∉ B (max K0 K1) := fun h => hK1 (hB (le_max_right _ _) h)
  have hQ : ∀ x : pTorsionAddSubgroup p T ⧸ B' (max K0 K1), p • x = 0 := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      rw [← QuotientAddGroup.mk_nsmul]
      have : p • t = 0 := Subtype.ext t.2
      rw [this, QuotientAddGroup.mk_zero]
  have hne : (QuotientAddGroup.mk (f' g) : pTorsionAddSubgroup p T ⧸ B' (max K0 K1)) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]
    exact hK
  obtain ⟨φ, hφ⟩ := exists_fun hQ hne
  let φ' : pTorsionAddSubgroup p T →+ ZMod p := φ.comp (QuotientAddGroup.mk' (B' (max K0 K1)))
  have hmem : (fun g => φ' (f' g)) ∈ D (max K0 K1) := ⟨φ', fun t ht => by
    simp only [φ', AddMonoidHom.coe_comp, Function.comp_apply, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff t).2 ht, map_zero], rfl⟩
  obtain ⟨χ, hχ, he⟩ := hK0 _ hmem
  have h1 := congrFun he g
  have h2 : χ (f' g) = 0 := hχ (f' g) (hUB g hg)
  exact hφ (by simpa [φ', h2] using h1)

end ContinuousHomModP
end PeriodModule
end
section

open PadicHodge
open scoped Classical

namespace PeriodModule
namespace ContinuousHomFiniteness
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def FgModP (S : Type) [AddCommGroup S] : Prop :=
  ∃ F : Finset S, ∀ x : S, ∃ y ∈ AddSubgroup.closure (F : Set S), ∃ z : S, x = y + p • z

theorem fin_hom {S : Type} [AddCommGroup S] (h : FgModP p S) : Finite (S →+ ZMod p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨F, hF⟩ := h
  refine Finite.of_injective (fun φ : S →+ ZMod p => fun s : F => φ s) fun φ ψ he => ?_
  have hc : AddSubgroup.closure (F : Set S) ≤ (φ - ψ).ker := by
    rw [AddSubgroup.closure_le]
    intro s hs
    have := congrFun he ⟨s, hs⟩
    simp only at this
    simp [AddMonoidHom.mem_ker, this]
  ext x
  obtain ⟨y, hy, z, rfl⟩ := hF x
  have h1 := hc hy
  rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, sub_eq_zero] at h1
  simp [h1, nsmul_eq_mul]

omit [Fact p.Prime] in
theorem fgModP_of_surjective {L S : Type} [AddCommGroup L] [AddCommGroup S] (i : L →+ S) (hi : Function.Surjective i)
    (h : FgModP p L) : FgModP p S := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F.image i, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := hi x
  obtain ⟨y, hy, z, rfl⟩ := hF x
  refine ⟨i y, ?_, i z, by rw [map_add, map_nsmul]⟩
  have : (F.image i : Set S) = i '' F := by simp
  rw [this, ← AddMonoidHom.map_closure]
  exact AddSubgroup.mem_map_of_mem i hy

theorem fgModP_pi_padicInt (n : ℕ) : FgModP p (Fin n → ℤ_[p]) := by
  refine ⟨Finset.univ.image fun k => Pi.single k 1, fun v => ?_⟩
  have hw : ∀ k, ∃ w : ℤ_[p], v k = (PadicInt.appr (v k) 1 : ℤ_[p]) + p * w := fun k => by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec 1 (v k))
    exact ⟨w, by rw [pow_one] at hw; linear_combination -hw⟩
  choose w hw using hw
  refine ⟨∑ k, (PadicInt.appr (v k) 1) • Pi.single k 1, AddSubgroup.sum_mem _ fun k _ =>
    AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _, w, ?_⟩
  funext k
  simp [Finset.sum_apply, Pi.single_apply, nsmul_eq_mul]
  exact hw k


omit [Fact p.Prime] in
theorem fgModP_of_addSubgroup_of_finite_quotient {L : Type} [AddCommGroup L] (U : AddSubgroup L) (hU : FgModP p U)
    (hq : Module.Finite ℤ (L ⧸ U)) : FgModP p L := by
  obtain ⟨F, hF⟩ := hU
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := L ⧸ U)
  choose l hl using fun i => QuotientAddGroup.mk_surjective (s i)
  refine ⟨F.image U.subtype ∪ Finset.univ.image l, fun x => ?_⟩
  have hx : (x : L ⧸ U) ∈ Submodule.span ℤ (Set.range s) := by rw [hs]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  have hu : x - ∑ i, c i • l i ∈ U := by
    have : (QuotientAddGroup.mk' U) (x - ∑ i, c i • l i) = 0 := by
      simp only [map_sub, map_sum, map_zsmul, QuotientAddGroup.mk'_apply, hl, hc, sub_self]
    exact (QuotientAddGroup.eq_zero_iff _).1 this
  obtain ⟨y, hy, z, hz⟩ := hF ⟨_, hu⟩
  have hz' : x - ∑ i, c i • l i = (y : L) + p • (z : L) := congrArg Subtype.val hz
  refine ⟨∑ i, c i • l i + (y : L), AddSubgroup.add_mem _ (AddSubgroup.sum_mem _ fun i _ =>
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _) ?_, z, ?_⟩
  · have h1 : (y : L) ∈ AddSubgroup.closure ((U.subtype) '' (F : Set U)) := by
      rw [← AddMonoidHom.map_closure]
      exact AddSubgroup.mem_map_of_mem _ hy
    refine AddSubgroup.closure_mono ?_ h1
    intro a ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
  · rw [add_assoc, ← hz']
    abel

theorem fgModP_fixedUnits (h2 : PhiModuleTheory.X.Unt p) {N : Subgroup (Γ p)} (hN : IsOpen (N : Set (Γ p))) :
    FgModP p (Additive (PhiModuleTheory.X.fixedFieldUnits N)) := by
  obtain ⟨U, ⟨e⟩, hq, -⟩ := h2 N hN
  exact fgModP_of_addSubgroup_of_finite_quotient U (fgModP_of_surjective e.symm.toAddMonoidHom e.symm.surjective (fgModP_pi_padicInt _)) hq

theorem finite_continuousHomZMod (h1 : PhiModuleTheory.X.TateModuleOfLocalWeilGroup p) (h2 : PhiModuleTheory.X.Unt p) {G : Subgroup (Γ p)}
    (hG : IsOpen (G : Set (Γ p))) : (ContinuousHomModP.ContinuousHomZMod p G).Finite := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨S, _, ρ, i, -, -, -, ⟨e⟩, hF⟩ := h1 G G Unit 1 hG hG le_rfl
    (fun u => ⟨1, Subsingleton.elim _ _⟩) (fun g => ⟨fun _ => g.2, fun _ => rfl⟩)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)
  have hi : Function.Surjective i := fun x => by
    have : (x : S ⧸ i.range) = 0 := e.injective (funext fun k => absurd k.2 (by simp))
    exact (QuotientAddGroup.eq_zero_iff x).1 this
  have hS : Finite (S →+ ZMod p) := fin_hom (fgModP_of_surjective i hi (fgModP_fixedUnits h2 hG))
  have hH : Finite (PhiModuleTheory.X.EquivariantLinearMap ρ (1 : Representation ℤ Unit (ZMod p))) :=
    Finite.of_injective (fun f => f.1.toAddMonoidHom) fun a b h => Subtype.ext (LinearMap.ext fun x =>
      DFunLike.congr_fun h x)
  obtain ⟨F, hFi⟩ := hF (ZMod p) 1
  refine Set.finite_coe_iff.1 (Finite.of_injective (fun ψ : ContinuousHomModP.ContinuousHomZMod p G => F ⟨ψ.1, fun a b => by
    simp [ψ.2.1 a b], ψ.2.2⟩) fun a b h => Subtype.ext (congrArg Subtype.val (hFi h)))

end ContinuousHomFiniteness
end PeriodModule
end
section

open PadicHodge IsLocalRing

namespace PeriodModule
namespace HomFiltrationStep
variable {p : ℕ} [Fact p.Prime]

def maximalIdealPowMatrices (R : Type) [CommRing R] [IsLocalRing R] (J : Ideal R) (ι : Type) (K : ℕ) :
    AddSubgroup (ι → ι → R ⧸ J) where
  carrier := {t | ∀ a b, t a b ∈ (maximalIdeal R ^ K • ⊤ : Submodule R (R ⧸ J))}
  add_mem' hs ht a b := Submodule.add_mem _ (hs a b) (ht a b)
  zero_mem' _ _ := Submodule.zero_mem _
  neg_mem' ht a b := Submodule.neg_mem _ (ht a b)

theorem maximalIdealPowMatrices_antitone (R : Type) [CommRing R] [IsLocalRing R] (J : Ideal R) (ι : Type) : Antitone (maximalIdealPowMatrices R J ι) :=
  fun _ _ h _ ht a b => Submodule.smul_mono_left (Ideal.pow_le_pow_right h) (ht a b)

theorem eq_zero_of_forall_mem_maximalIdealPowMatrices (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (J : Ideal R) (ι : Type)
    (t : ι → ι → R ⧸ J) (ht : ∀ K, t ∈ maximalIdealPowMatrices R J ι K) : t = 0 := by
  have h0 := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J) (maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  funext a b
  have : t a b ∈ (⨅ i : ℕ, maximalIdeal R ^ i • ⊤ : Submodule R (R ⧸ J)) :=
    Submodule.mem_iInf _ |>.2 fun K => ht K a b
  rw [h0] at this
  exact this

theorem mk_mem (R : Type) [CommRing R] [IsLocalRing R] (J : Ideal R) {K : ℕ} {x : R}
    (hx : x ∈ maximalIdeal R ^ K) :
    Ideal.Quotient.mk J x ∈ (maximalIdeal R ^ K • ⊤ : Submodule R (R ⧸ J)) := by
  have : Ideal.Quotient.mk J x = x • (1 : R ⧸ J) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [this]
  exact Submodule.smul_mem_smul hx trivial


theorem step {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (H W : Subgroup (Γ p)) (V : Γ p → Matrix ι ι R) (w : R) (j : ℕ) (hj : 1 ≤ j)
    (hwp : w ∣ (p : R)) (hmul : ∀ a ∈ H, ∀ b ∈ H, V (a * b) = V a * V b)
    (hct : ∀ K : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ h ∈ H, h ∈ U → ∀ a b,
      (V h - 1) a b ∈ maximalIdeal R ^ K)
    (hWo : IsOpen (W : Set (Γ p))) (hX : (ContinuousHomModP.ContinuousHomZMod p (H ⊓ W)).Finite) (hW : ∀ g ∈ H, g ∈ W → ∀ a b, w ^ j ∣ (V g - 1) a b) :
    ∃ W' : Subgroup (Γ p), IsOpen (W' : Set (Γ p)) ∧
      ∀ g ∈ H, g ∈ W' → ∀ a b, w ^ (j + 1) ∣ (V g - 1) a b := by
  let J : Ideal R := Ideal.span {w ^ (j + 1)}
  let f : (H ⊓ W : Subgroup (Γ p)) → (ι → ι → R ⧸ J) := fun g a b =>
    Ideal.Quotient.mk J ((V g - 1) a b)
  have hG : ∀ g : (H ⊓ W : Subgroup (Γ p)), ∀ a b, w ^ j ∣ (V g - 1) a b := fun g =>
    hW g.1 (Subgroup.mem_inf.1 g.2).1 (Subgroup.mem_inf.1 g.2).2
  have hf : ∀ a b, f (a * b) = f a + f b := by
    intro g h
    have he : V (g * h : Γ p) - 1 = (V g - 1) + (V h - 1) + (V g - 1) * (V h - 1) := by
      rw [hmul _ (Subgroup.mem_inf.1 g.2).1 _ (Subgroup.mem_inf.1 h.2).1]
      noncomm_ring
    funext a b
    have hz : Ideal.Quotient.mk J (((V g - 1) * (V h - 1)) a b) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Matrix.mul_apply]
      refine Finset.dvd_sum fun l _ => ?_
      have h2 : w ^ (j + 1) ∣ w ^ j * w ^ j := by
        rw [← pow_add]
        exact pow_dvd_pow w (by omega)
      exact h2.trans (mul_dvd_mul (hG g a l) (hG h l b))
    simp only [f, Subgroup.coe_mul, he, Matrix.add_apply, map_add, hz, add_zero, Pi.add_apply]
  have hp : ∀ g, p • f g = 0 := by
    intro g
    funext a b
    simp only [f, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
    rw [show (p : R ⧸ J) = Ideal.Quotient.mk J (p : R) from (map_natCast _ p).symm, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_succ']
    exact mul_dvd_mul hwp (hG g a b)
  have hc : ∀ K, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g : (H ⊓ W : Subgroup (Γ p)), g.1 ∈ U → f g ∈ maximalIdealPowMatrices R J ι K := by
    intro K
    obtain ⟨U, hU, hUK⟩ := hct K
    exact ⟨U, hU, fun g hg a b => mk_mem R J (hUK g.1 (Subgroup.mem_inf.1 g.2).1 hg a b)⟩
  obtain ⟨U, hU, hU0⟩ := ContinuousHomModP.core f hf hp (maximalIdealPowMatrices R J ι) (maximalIdealPowMatrices_antitone R J ι) (eq_zero_of_forall_mem_maximalIdealPowMatrices R J ι) hc hX
  refine ⟨W ⊓ U, ?_, fun g hgH hgWU a b => ?_⟩
  · rw [Subgroup.coe_inf]
    exact hWo.inter hU
  · have h0 := congrFun (congrFun (hU0 ⟨g, Subgroup.mem_inf.2 ⟨hgH, (Subgroup.mem_inf.1 hgWU).1⟩⟩
      (Subgroup.mem_inf.1 hgWU).2) a) b
    simp only [f, Pi.zero_apply] at h0
    rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0

end HomFiltrationStep
end PeriodModule
end
section

open PadicHodge IsLocalRing

namespace PeriodModule
namespace ContinuousHomDivisibility
variable {p : ℕ} [Fact p.Prime]

theorem norm_p : ‖(p : Qp p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem mem_integers_of_norm_le_one₄ {E : PadicCoeffField p} {x : Qp p} (hE : x ∈ E) (h : ‖x‖ ≤ 1) : x ∈ LocalLiftingRing.OE E := by
  refine Subring.mem_inf.2 ⟨hE, ?_⟩
  simp only [ValuationSubring.mem_toSubring]
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simpa using h

theorem pow_dvd (E : PadicCoeffField p) (ϖ : LocalLiftingRing.OE E) (hϖ : ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ < 1) (k : ℕ) :
    ∃ m, (p : LocalLiftingRing.OE E) ^ k ∣ ϖ ^ m := by
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp0 : (0 : ℝ) < ‖(p : Qp p)‖ ^ k := pow_pos (norm_pos_iff.2 hp) k
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hp0 hϖ
  have hpk : (p : Qp p) ^ k ≠ 0 := pow_ne_zero _ hp
  have hE : ((ϖ : LocalLiftingRing.OE E) : Qp p) ∈ E := (Subring.mem_inf.1 ϖ.2).1
  refine ⟨m, ⟨⟨((ϖ : LocalLiftingRing.OE E) : Qp p) ^ m / (p : Qp p) ^ k,
    mem_integers_of_norm_le_one₄ (div_mem (pow_mem hE m) (pow_mem (natCast_mem E p) k)) ?_⟩, Subtype.ext ?_⟩⟩
  · rw [norm_div, norm_pow, norm_pow, div_le_one (norm_pow (p : Qp p) k ▸ hp0)]
    exact hm.le
  · simp [mul_div_cancel₀ _ hpk]

theorem main (h1 : PhiModuleTheory.X.TateModuleOfLocalWeilGroup p) (h2 : PhiModuleTheory.X.Unt p) : AdicFamilyPadicContinuity p := by
  intro E _ A ι _ _ H V ϖ c hH hc hϖ h1V hmul hct hV
  let w : A.R := algebraMap (LocalLiftingRing.OE E) A.R ϖ
  have hwp : w ∣ (p : A.R) := by
    have := hϖ.2 (p : LocalLiftingRing.OE E) (by simpa using norm_p)
    simpa [w] using map_dvd (algebraMap (LocalLiftingRing.OE E) A.R) this
  have hind : ∀ n, ∃ W : Subgroup (Γ p), IsOpen (W : Set (Γ p)) ∧
      ∀ g ∈ H, g ∈ W → ∀ a b, w ^ (c + n) ∣ (V g - 1) a b := by
    intro n
    induction n with
    | zero => exact ⟨⊤, by simp, fun g hg _ a b => by
        simpa [w] using Ideal.mem_span_singleton.1 (hV g hg a b)⟩
    | succ n ih =>
      obtain ⟨W, hW, hWV⟩ := ih
      exact HomFiltrationStep.step H W V w (c + n) (by omega) hwp hmul hct hW
        (ContinuousHomFiniteness.finite_continuousHomZMod h1 h2 (by rw [Subgroup.coe_inf]; exact hH.inter hW)) hWV
  refine ⟨hH, h1V, hmul, fun k => ?_⟩
  obtain ⟨m, hm⟩ := pow_dvd E ϖ hϖ.1 k
  obtain ⟨W, hW, hWV⟩ := hind m
  refine ⟨W, hW, fun g hgW hgH a b => ?_⟩
  have h3 : (p : A.R) ^ k ∣ w ^ m := by simpa [w] using map_dvd (algebraMap (LocalLiftingRing.OE E) A.R) hm
  exact h3.trans ((pow_dvd_pow w (Nat.le_add_left m c)).trans (hWV g hgH hgW a b))

end ContinuousHomDivisibility

theorem cntP (p : ℕ) [Fact p.Prime] (h1 : PhiModuleTheory.X.TateModuleOfLocalWeilGroup p) (h2 : PhiModuleTheory.X.Unt p) : AdicFamilyPadicContinuity p :=
  ContinuousHomDivisibility.main h1 h2

end PeriodModule
end
section

open Matrix Finset

namespace PeriodModule
namespace CauchyBinetCompoundMatrix

variable {R : Type} [CommRing R] {m i : ℕ}

abbrev subsetOrderEnum (s : Sub m i) : Fin i → Fin m := fun a => s.1.orderEmbOfFin s.2 a

theorem cmp_eq (M : Matrix (Fin m) (Fin m) R) (s u : Sub m i) :
    cmp i M s u = (M.submatrix (subsetOrderEnum s) (subsetOrderEnum u)).det := rfl

theorem subsetOrderEnum_injective (s : Sub m i) : Function.Injective (subsetOrderEnum s) :=
  (s.1.orderEmbOfFin s.2).injective

theorem image_univ_subsetOrderEnum (s : Sub m i) : univ.image (subsetOrderEnum s) = s.1 :=
  image_orderEmbOfFin_univ s.1 s.2

theorem det_mul_expand (X : Matrix (Fin i) (Fin m) R) (B : Matrix (Fin m) (Fin i) R) :
    (X * B).det = ∑ f : Fin i → Fin m, (∏ j, B (f j) j) * (X.submatrix id f).det := by
  classical
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem det_sub_noninj (X : Matrix (Fin i) (Fin m) R) (f : Fin i → Fin m)
    (hf : ¬ Function.Injective f) : (X.submatrix id f).det = 0 := by
  obtain ⟨a, b, e, ab⟩ := Function.not_injective_iff.1 hf
  exact det_zero_of_column_eq ab (fun k => by simp [e])


theorem image_comp_perm (t : Sub m i) (σ : Equiv.Perm (Fin i)) :
    univ.image (subsetOrderEnum t ∘ σ) = t.1 := by
  rw [← image_image, image_univ_equiv, image_univ_subsetOrderEnum]

theorem sum_regroup (T : (Fin i → Fin m) → R) (hT : ∀ f, ¬ Function.Injective f → T f = 0) :
    ∑ f, T f = ∑ t : Sub m i, ∑ σ : Equiv.Perm (Fin i), T (subsetOrderEnum t ∘ σ) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => subsetOrderEnum x.1 ∘ x.2) (fun _ _ _ => mem_univ _) ?_ ?_
    (fun _ _ _ => rfl)
  · rintro ⟨t, σ⟩ _ _ ⟨t', σ'⟩ _ _ h
    have ht : t = t' := Subtype.ext (by
      rw [← image_comp_perm t σ, ← image_comp_perm t' σ']
      exact congrArg (fun g => univ.image g) h)
    subst ht
    exact Prod.ext rfl (Equiv.ext fun j => subsetOrderEnum_injective t (congrFun h j))
  · intro f _ hf
    have hinj : Function.Injective f := by
      by_contra h; exact hf (hT f h)
    let t : Sub m i := ⟨univ.image f, by rw [card_image_of_injective _ hinj]; simp⟩
    have hm : ∀ j, ∃ k, subsetOrderEnum t k = f j := fun j => by
      have : f j ∈ (t.1 : Set (Fin m)) := by simp [t]
      rw [← range_orderEmbOfFin t.1 t.2] at this
      exact this
    choose g hg using hm
    have gi : Function.Injective g := fun a b h => hinj (by rw [← hg a, ← hg b, h])
    let σ : Equiv.Perm (Fin i) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi)
    have e : subsetOrderEnum t ∘ σ = f := funext fun j => hg j
    exact ⟨(t, σ), mem_univ _, by show T (subsetOrderEnum t ∘ σ) ≠ 0; rw [e]; exact hf, e⟩

theorem cmp_mul (M N : Matrix (Fin m) (Fin m) R) : cmp i (M * N) = cmp i M * cmp i N := by
  ext s u
  rw [cmp_eq, submatrix_mul M N (subsetOrderEnum s) id (subsetOrderEnum u) Function.bijective_id, det_mul_expand, mul_apply]
  rw [sum_regroup _ (fun f hf => by rw [det_sub_noninj _ f hf, mul_zero])]
  refine sum_congr rfl fun t _ => ?_
  have e1 : ∀ σ : Equiv.Perm (Fin i),
      ((M.submatrix (subsetOrderEnum s) id).submatrix id (subsetOrderEnum t ∘ σ)).det = Equiv.Perm.sign σ * cmp i M s t :=
    fun σ => by rw [cmp_eq, ← det_permute']; rfl
  simp only [e1]
  rw [cmp_eq N t u, det_apply', Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, Function.comp_apply, id]
  ring

end CauchyBinetCompoundMatrix
end PeriodModule
end
section

open PadicHodge PadicHodge.W
open scoped TensorProduct

namespace PeriodModule.TowerBasisCoordinates
noncomputable section

section gen
variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L]
  [IsScalarTower K F L] {d m : Type} [Fintype d]

theorem tower_repr (b : Module.Basis d K F) (c : Module.Basis m F L) (a : F) (z : L) (k : d) (j : m) :
    (b.smulTower c).repr (algebraMap F L a * z) (k, j) =
      ∑ l, b.repr (a * b l) k * (b.smulTower c).repr z (l, j) := by
  simp only [Module.Basis.smulTower_repr]
  rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  conv_lhs => rw [← b.sum_repr (c.repr z j), Finset.mul_sum]
  simp only [mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _
end gen

section loc
variable {p : ℕ} [Fact p.Prime] (E : PadicCoeffField p)
def oInc : OE E →+* E := (OE E).val.toRingHom.codRestrict E fun a => a.2.1
theorem oInc_val (a : OE E) : ((oInc E a : E) : Qp p) = (a : Qp p) := rfl
abbrev integersAlgebraField : Algebra (OE E) E := (oInc E).toAlgebra
attribute [local instance] integersAlgebraField
theorem isScalarTower_padicInt_integers : IsScalarTower ℤ_[p] (OE E) E := .of_algebraMap_eq fun _ => rfl
attribute [local instance] isScalarTower_padicInt_integers
theorem locO : IsLocalization (Algebra.algebraMapSubmonoid (OE E) (nonZeroDivisors ℤ_[p])) E := by
  refine (isLocalization_iff _ E).2 ⟨?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, s, hs, rfl⟩
    refine IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hs ?_
    have h1 := congrArg (fun w : E => (w : Qp p)) h0
    simp only [ZeroMemClass.coe_zero] at h1
    exact (injective_iff_map_eq_zero _).1 (FaithfulSMul.algebraMap_injective ℤ_[p] (Qp p)) s h1
  · obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (norm_p_lt (p := p))).const_mul ‖(z : Qp p)‖).eventually (ge_mem_nhds (by simp : _ < (1 : ℝ))) |>.exists
    refine ⟨(⟨z * p ^ n, mul_mem z.2 (pow_mem (natCast_mem _ _) _), by
      rwa [norm_mul, norm_pow, npQ]⟩, ⟨_, (p : ℤ_[p]) ^ n, pow_mem (mem_nonZeroDivisors_of_ne_zero
        (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) _, rfl⟩), Subtype.ext ?_⟩
    simp [oInc, RingHom.algebraMap_toAlgebra]
  · have : x = y := Subtype.ext (congrArg (fun w : E => (w : Qp p)) h)
    rw [this]

def fractionFieldBasisOfIntegral {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) : Module.Basis (Fin d) ℚ_[p] E :=
  haveI := locO E; e.localizationLocalization ℚ_[p] (nonZeroDivisors ℤ_[p]) E
theorem bQp_apply {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) (k : Fin d) :
    ((fractionFieldBasisOfIntegral E e k : E) : Qp p) = (e k : Qp p) := by
  have := locO E
  simp only [fractionFieldBasisOfIntegral, Module.Basis.localizationLocalization_apply]
  rfl
theorem bQp_repr {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) (a : OE E) (k : Fin d) :
    (fractionFieldBasisOfIntegral E e).repr (oInc E a) k = algebraMap ℤ_[p] ℚ_[p] (e.repr a k) := by
  have := locO E
  exact Module.Basis.localizationLocalization_repr_algebraMap ℚ_[p] (nonZeroDivisors ℤ_[p]) E e a k
end loc

section tower
variable {p : ℕ} [Fact p.Prime] {E E' : PadicCoeffField p} (h : E ≤ E')
abbrev algE : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
theorem isScalarTower_padic_fieldExtension : @IsScalarTower ℚ_[p] E E' _ (algE h).toSMul _ := by
  let _ := algE h
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl
def degE : ℕ := letI := algE h; Module.finrank E E'
def tBas [FiniteDimensional ℚ_[p] E'] {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) :
    Module.Basis (Fin d × Fin (degE h)) ℚ_[p] E' :=
  letI := algE h
  haveI := isScalarTower_padic_fieldExtension h
  haveI : FiniteDimensional E E' := Module.Finite.of_restrictScalars_finite ℚ_[p] E E'
  haveI : Module.Free E E' := Module.Free.of_divisionRing _ _
  (fractionFieldBasisOfIntegral E e).smulTower (Module.finBasis E E')
theorem co_mul [FiniteDimensional ℚ_[p] E'] {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E))
    (a : OE E) (z : E') (k : Fin d) (j : Fin (degE h)) :
    (tBas h e).repr (⟨a, h a.2.1⟩ * z) (k, j) =
      ∑ l, algebraMap ℤ_[p] ℚ_[p] (e.repr (a * e l) k) * (tBas h e).repr z (l, j) := by
  let _ := algE h
  have := isScalarTower_padic_fieldExtension h
  have e1 : (⟨a, h a.2.1⟩ : E') = algebraMap E E' (oInc E a) := rfl
  rw [e1]
  refine (tower_repr (fractionFieldBasisOfIntegral E e) _ (oInc E a) z k j).trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [show oInc E a * fractionFieldBasisOfIntegral E e l = oInc E (a * e l) from Subtype.ext (by simp [oInc_val, bQp_apply]), bQp_repr]
  rfl
end tower

end
end PeriodModule.TowerBasisCoordinates
end
section

open PadicHodge PadicHodge.W PadicHodge.Z
open scoped TensorProduct

namespace PeriodModule.MaxPeriodRingSpan
noncomputable section
variable {p : ℕ} [Fact p.Prime] {L : Type} [CommRing L] [Algebra ℤ_[p] L] {ι : Type}

def qMax : ℚ_[p] →+* B1 p := (bT p ℤ_[p]).comp padicToBmaxPlus
theorem qMax_z (s : ℤ_[p]) : qMax (algebraMap ℤ_[p] ℚ_[p] s) = algebraMap ℤ_[p] (B1 p) s :=
  congrArg (bT p ℤ_[p]) (qB_coe_eq_zB s)
theorem σT_qMax (g : Γ p) (q : ℚ_[p]) : σT ℤ_[p] g (qMax q) = qMax q :=
  (σT_b g _).trans (congrArg (bT p ℤ_[p]) (mor_q _ q))
theorem φT_qMax (q : ℚ_[p]) : φT (qMax q) = qMax q :=
  (φT_b _).trans (congrArg (bT p ℤ_[p]) (mor_q _ q))

def cMax (μ : L →ₗ[ℤ_[p]] ℚ_[p]) : L ⊗[ℤ_[p]] Bcris p →ₗ[ℤ_[p]] B1 p :=
  TensorProduct.lift (LinearMap.mk₂ ℤ_[p] (fun a b => qMax (μ a) * βT ℤ_[p] b)
    (fun a a' b => by rw [map_add, map_add, add_mul])
    (fun s a b => by rw [map_smul, Algebra.smul_def, map_mul, qMax_z, mul_assoc, Algebra.smul_def])
    (fun a b b' => by rw [map_add, mul_add])
    (fun s a b => by rw [map_smul, Algebra.smul_def, Algebra.smul_def, mul_left_comm]))
theorem cMax_tmul (μ : L →ₗ[ℤ_[p]] ℚ_[p]) (a : L) (b : Bcris p) : cMax μ (a ⊗ₜ b) = qMax (μ a) * βT ℤ_[p] b := rfl

theorem cMax_σ (μ : L →ₗ[ℤ_[p]] ℚ_[p]) (g : Γ p) (z : L ⊗[ℤ_[p]] Bcris p) :
    cMax μ (Algebra.TensorProduct.map (AlgHom.id ℤ_[p] L) (σB g) z) = σT ℤ_[p] g (cMax μ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [cMax_tmul, βT_σ, σT_qMax]
  | add a b h h' => simp only [map_add, h, h']
theorem cMax_φ (μ : L →ₗ[ℤ_[p]] ℚ_[p]) (z : L ⊗[ℤ_[p]] Bcris p) :
    cMax μ (Algebra.TensorProduct.map (AlgHom.id ℤ_[p] L) φB z) = φT (cMax μ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [cMax_tmul, βT_φ, φT_qMax]
  | add a b h h' => simp only [map_add, h, h']
theorem cMax_mul (μ : L →ₗ[ℤ_[p]] ℚ_[p]) (a : L) (z : L ⊗[ℤ_[p]] Bcris p) :
    cMax μ ((a ⊗ₜ 1) * z) = cMax (μ ∘ₗ LinearMap.mulLeft ℤ_[p] a) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a' b => simp [cMax_tmul]
  | add x y h h' => simp only [mul_add, map_add, h, h']
theorem cMax_sum {ι : Type} [Fintype ι] (μ : L →ₗ[ℤ_[p]] ℚ_[p]) (ν : ι → L →ₗ[ℤ_[p]] ℚ_[p]) (s : ι → ℤ_[p])
    (h : ∀ a, μ a = ∑ l, algebraMap ℤ_[p] ℚ_[p] (s l) * ν l a) (z : L ⊗[ℤ_[p]] Bcris p) :
    cMax μ z = ∑ l, algebraMap ℤ_[p] (B1 p) (s l) * cMax (ν l) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [cMax_tmul, h, map_sum, map_mul, qMax_z, Finset.sum_mul, mul_assoc]
  | add x y h1 h2 => simp only [map_add, h1, h2, mul_add, Finset.sum_add_distrib]

theorem unit_z {t : ℤ_[p]} (ht : t ≠ 0) : IsUnit (algebraMap ℤ_[p] (Bcris p) t) := by
  rw [PadicInt.unitCoeff_spec ht, map_mul, map_pow, map_natCast]
  exact ((PadicInt.unitCoeff ht).isUnit.map _).mul (PeriodModulesAndTowers.PeriodRingRegularity.isUnit_p_bcris.pow _)

section span
variable [Module ℚ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
theorem move (q : ℚ_[p]) (x : L) (b : Bcris p) : ∃ b', (q • x) ⊗ₜ[ℤ_[p]] b = x ⊗ₜ b' := by
  obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) q
  obtain ⟨u, rfl⟩ : ∃ u, b = algebraMap ℤ_[p] (Bcris p) t * u :=
    ⟨(unit_z (nonZeroDivisors.ne_zero t.2)).unit⁻¹ * b, by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  refine ⟨s • u, ?_⟩
  rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, ← algebraMap_smul ℚ_[p], smul_smul,
    mul_comm, hst, algebraMap_smul, TensorProduct.smul_tmul]
theorem span (g : Module.Basis ι ℚ_[p] L) [Fintype ι] (z : L ⊗[ℤ_[p]] Bcris p) :
    ∃ β : ι → Bcris p, z = ∑ j, g j ⊗ₜ β j := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a b =>
    choose β hβ using fun j => move (g.repr a j) (g j) b
    refine ⟨β, ?_⟩
    conv_lhs => rw [← g.sum_repr a]
    rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun j _ => hβ j
  | add x y h h' =>
    obtain ⟨β, rfl⟩ := h; obtain ⟨β', rfl⟩ := h'
    exact ⟨β + β', by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
theorem cMax_zero (g : Module.Basis ι ℚ_[p] L) [Fintype ι] (z : L ⊗[ℤ_[p]] Bcris p)
    (h : ∀ j, cMax ((g.coord j).restrictScalars ℤ_[p]) z = 0) : z = 0 := by
  obtain ⟨β, rfl⟩ := span g z
  have : ∀ j, β j = 0 := fun j => by
    have := h j
    classical
    simp only [map_sum, cMax_tmul, LinearMap.restrictScalars_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply] at this
    rw [Finset.sum_eq_single j (fun j' _ hj => by simp [hj]) (by simp)] at this
    simpa [qMax] using (map_eq_zero_iff _ PeriodModulesAndTowers.PeriodRingRegularity.βT_inj).1 (by simpa [qMax] using this)
  simp [this]
end span

end
end PeriodModule.MaxPeriodRingSpan
end
section

open PadicHodge PadicHodge.W PadicHodge.Z BreuilKisin.LimitsOfData
open scoped TensorProduct Matrix

namespace PeriodModule.PeriodBasisRepresentation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem piBasis_repr_finProdFinEquiv {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (x : Fin n → A) (i : Fin n) (k : Fin d) : (bb n e).repr x (finProdFinEquiv (i, k)) = e.repr (x i) k := by
  have h : (bb n e).coord (finProdFinEquiv (i, k)) = (e.coord k).comp (LinearMap.proj i) := by
    refine (bb n e).ext fun m => ?_
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective m
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, bb_finProdFinEquiv_eq_single, LinearMap.comp_apply,
      LinearMap.proj_apply, Module.Basis.coord_apply, Finsupp.single_apply]
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and]
    · rw [Pi.single_eq_of_ne (Ne.symm hj), map_zero, Finsupp.zero_apply, if_neg]
      exact fun h => hj (congrArg Prod.fst (finProdFinEquiv.injective h))
  exact LinearMap.congr_fun h x

theorem restrictScalarsMatrix_apply₅ {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (a : Matrix (Fin n) (Fin n) A) (i j : Fin n) (k l : Fin d) :
    rM e a (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = e.repr (a i j * e l) k := by
  rw [rM, LinearMap.toMatrix_apply, bb_finProdFinEquiv_eq_single, LinearMap.restrictScalars_apply, Matrix.toLin'_apply,
    Matrix.mulVec_single, piBasis_repr_finProdFinEquiv]
  simp

section
variable {E' : PadicCoeffField p}
abbrev sMap (E' : PadicCoeffField p) (f : Bcris p →ₐ[ℤ_[p]] Bcris p) : E' ⊗[ℤ_[p]] Bcris p →ₐ[ℤ_[p]] E' ⊗[ℤ_[p]] Bcris p :=
  Algebra.TensorProduct.map (AlgHom.id ℤ_[p] E') f
theorem eQ_s (f : Bcris p →ₐ[ℤ_[p]] Bcris p) (x : E' ⊗[ℤ_[p]] Bcris p) :
    eQ E' (sMap E' f x) = algClosureTensorMap f (eQ E' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b h h' => simp only [map_add, h, h']
theorem eQ_c (f : Bcris p →ₐ[ℤ_[p]] Bcris p) (x : E' ⊗[ℤ_[p]] Bcris p) :
    eQ E' (sMap E' f x) = coeffTensorMap (Qp p) f (eQ E' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b h h' => simp only [map_add, h, h']
theorem eQ_a (a : E') : eQ E' (a ⊗ₜ[ℤ_[p]] (1 : Bcris p)) = algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a : Qp p) := rfl

theorem inv_E {E : PadicCoeffField p} (le : E ≤ E') {n : ℕ} (ρ : Γ p → GL (Fin n) (OE E)) (g : Γ p)
    (y : Fin n → E' ⊗[ℤ_[p]] Bcris p) (v : Fin n → EichlerShimuraIwahori.BQ p) (hy : ∀ i, eQ E' (y i) = v i)
    (hv : (toL ρ g).val.map (algebraMap _ (EichlerShimuraIwahori.BQ p)) *ᵥ (fun l => algClosureTensorMap (σB g) (v l)) = v) (i : Fin n) :
    ∑ j, ((⟨((ρ g).val i j : Qp p), le ((ρ g).val i j).2.1⟩ : E') ⊗ₜ[ℤ_[p]] (1 : Bcris p)) * sMap E' (σB g) (y j) = y i := by
  refine eQ_inj E' ?_
  rw [map_sum, hy, ← congrFun hv i]
  simp only [map_mul, eQ_a, eQ_s, hy, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rfl
theorem phi_E (f : ℕ) (y : E' ⊗[ℤ_[p]] Bcris p) (v : EichlerShimuraIwahori.BQ p) (hy : eQ E' y = v)
    (hv : (coeffTensorMap (Qp p) (φB (p := p)))^[f] v = v) : (sMap E' φB)^[f] y = y := by
  refine eQ_inj E' ?_
  rw [(Function.Semiconj.iterate_right (f := eQ E') (fun x => eQ_c φB x) f) y, hy, hv]
end

section co
open PeriodModule.TowerBasisCoordinates PeriodModule.MaxPeriodRingSpan
variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (le : E ≤ E') {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E))
def cForm (j : Fin d × Fin (degE le)) : E' →ₗ[ℤ_[p]] ℚ_[p] := ((tBas le e).coord j).restrictScalars ℤ_[p]
def periodCoordinate (y : Fin n → E' ⊗[ℤ_[p]] Bcris p) (b : Fin (degE le)) (c : Fin (n * d)) : B1 p :=
  cMax (cForm le e ((finProdFinEquiv.symm c).2, b)) (y (finProdFinEquiv.symm c).1)
theorem uCo_app (y : Fin n → E' ⊗[ℤ_[p]] Bcris p) (b : Fin (degE le)) (i : Fin n) (k : Fin d) :
    periodCoordinate le e y b (finProdFinEquiv (i, k)) = cMax (cForm le e (k, b)) (y i) := by
  simp [periodCoordinate]

theorem uCo_inv (ρ : Γ p → GL (Fin n) (OE E)) (y : Fin n → E' ⊗[ℤ_[p]] Bcris p) (b : Fin (degE le)) (g : Γ p)
    (hg : ∀ i, ∑ j, ((⟨((ρ g).val i j : Qp p), le ((ρ g).val i j).2.1⟩ : E') ⊗ₜ[ℤ_[p]] (1 : Bcris p)) *
      sMap E' (σB g) (y j) = y i) (c : Fin (n * d)) :
    ∑ c', algebraMap ℤ_[p] (B1 p) (rM e (ρ g).val c c') * σT ℤ_[p] g (periodCoordinate le e y b c') = periodCoordinate le e y b c := by
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective c
  rw [uCo_app, ← hg i, map_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cMax_mul, cMax_sum _ (fun l => cForm le e (l, b)) (fun l => e.repr ((ρ g).val i j * e l) k) (fun a => ?_)]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [restrictScalarsMatrix_apply₅, uCo_app, cMax_σ]
  · simp only [cForm, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.restrictScalars_apply,
      Module.Basis.coord_apply]
    exact co_mul le e _ a k b

theorem uCo_phi (y : Fin n → E' ⊗[ℤ_[p]] Bcris p) (b : Fin (degE le)) (f : ℕ)
    (hy : ∀ i, (sMap E' φB)^[f] (y i) = y i) (c : Fin (n * d)) : (φT (p := p))^[f] (periodCoordinate le e y b c) = periodCoordinate le e y b c := by
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective c
  rw [uCo_app, ← (Function.Semiconj.iterate_right (f := cMax (cForm le e (k, b))) (fun x => cMax_φ _ x) f) (y i), hy]
theorem uCo_ne (y : Fin n → E' ⊗[ℤ_[p]] Bcris p) (hy : y ≠ 0) : ∃ b, periodCoordinate le e y b ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  by_contra hc
  push Not at hc
  exact hi (cMax_zero (tBas le e) (y i) fun ⟨k, b⟩ => by
    have := congrFun (hc b) (finProdFinEquiv (i, k))
    rwa [uCo_app] at this)
end co

theorem exists_padicInt_period_transfer (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (n f : ℕ) (ρ : Γ p → GL (Fin n) (OE E))
    {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) (v : Fin n → EichlerShimuraIwahori.BQ p) (hv : v ≠ 0)
    (hi : ∀ h ∈ H, (toL ρ h).val.map (algebraMap _ (EichlerShimuraIwahori.BQ p)) *ᵥ (fun l => algClosureTensorMap (σB h) (v l)) = v)
    (hf : EichlerShimuraIwahori.phi f v = v) : ∃ u : Fin (n * d) → B1 p, u ≠ 0 ∧
      (∀ g ∈ H, ∀ c, ∑ c', algebraMap ℤ_[p] (B1 p) (rM e (ρ g).val c c') * σT ℤ_[p] g (u c') = u c) ∧
      ∀ c, (φT (p := p))^[f] (u c) = u c := by
  obtain ⟨E', le, fd, y, hy⟩ := eQ_fin (B := Bcris p) v E
  have y0 : y ≠ 0 := fun h0 => hv (funext fun i => by rw [← hy i, h0, Pi.zero_apply, map_zero, Pi.zero_apply])
  obtain ⟨b, hb⟩ := uCo_ne le e y y0
  exact ⟨periodCoordinate le e y b, hb, fun g hg => uCo_inv le e ρ y b g (inv_E le ρ g y v hy (hi g hg)),
    uCo_phi le e y b f fun i => phi_E f (y i) (v i) (hy i) (congrFun hf i)⟩

end
end PeriodModule.PeriodBasisRepresentation
end
section

open PadicHodge PadicHodge.W PadicHodge.Z BreuilKisin.LimitsOfData
open scoped Matrix

namespace PeriodModule.PeriodCoefficientTransfer₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem aB_z (s : ℤ_[p]) : bT p ℤ_[p] (BreuilKisin.aB ℤ_[p] s) = algebraMap ℤ_[p] (B1 p) s :=
  congrArg (bT p ℤ_[p]) (BreuilKisin.CoefficientPeriodRings.aB_alg (A := ℤ_[p]) s)
theorem periodFrobenius_iter (f : ℕ) : (BreuilKisin.fB (p := p) ℤ_[p])^[f] (tB p ℤ_[p]) = (p : B0 p) ^ f * tB p ℤ_[p] := by
  induction f with
  | zero => simp
  | succ f ih => rw [Function.iterate_succ_apply', ih, map_mul, BreuilKisin.fB, t_phi, map_pow, map_natCast, pow_succ]; ring

theorem toB0 {m : ℕ} (H : Subgroup (Γ p)) (M : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) (f : ℕ) (u : Fin m → B1 p) (hu : u ≠ 0)
    (hi : ∀ g ∈ H, ∀ c, ∑ c', algebraMap ℤ_[p] (B1 p) (M g c c') * σT ℤ_[p] g (u c') = u c)
    (hf : ∀ c, (φT (p := p))^[f] (u c) = u c) : ∃ (N : ℕ) (x : Fin m → B0 p), x ≠ 0 ∧
      (∀ g ∈ H, (M g).map (BreuilKisin.aB ℤ_[p]) *ᵥ (fun c => BreuilKisin.gB ℤ_[p] g (x c)) = W.zB p ℤ_[p] (chi g) ^ N • x) ∧
      ∀ c, (BreuilKisin.fB (p := p) ℤ_[p])^[f] (x c) = (p : B0 p) ^ (f * N) * x c := by
  obtain ⟨N, x, hx⟩ := clear u
  have inj := bT_injective (p := p) (A := ℤ_[p]) PadicHodge.G.coef_padicInt₂
  refine ⟨N, x, fun h0 => hu (funext fun c => ?_), fun g hg => funext fun c => inj ?_, fun c => inj ?_⟩
  · have := hx c
    rw [h0, Pi.zero_apply, map_zero, eq_comm] at this
    exact (tT_unit.pow N).mul_right_eq_zero.1 this
  · have key : ∀ c', bT p _ ((mσ ℤ_[p] g).B (x c')) =
        bT p _ (zB p _ (chi g)) ^ N * bT p _ (tB p _) ^ N * σT ℤ_[p] g (u c') := fun c' => by
      rw [← σT_b, hx, map_mul, map_pow, σT_b, W.σ_t, map_mul, mul_pow]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, aB_z, Pi.smul_apply, smul_eq_mul,
      map_pow, hx, BreuilKisin.gB, key, ← hi g hg c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  · rw [← EichlerShimuraIwahori.FrobeniusIterateFixedPoints.φT_iter, hx, ← AlgHom.coe_pow, map_mul, map_pow, AlgHom.coe_pow,
      EichlerShimuraIwahori.FrobeniusIterateFixedPoints.φT_iter, periodFrobenius_iter, hf, map_mul, map_mul, map_pow, map_pow, map_natCast, hx, pow_mul, mul_pow]
    ring

end
end PeriodModule.PeriodCoefficientTransfer₂
end
section

open Nat Filter Topology

namespace PeriodModule.PadicNormLimits
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_padicAlgCl_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by
  have : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

theorem norm_p_padicAlgCl_pos : 0 < ‖(p : PadicAlgCl p)‖ :=
  norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem fac_norm (l : ℕ) (hl : l ≠ 0) : ‖(p : PadicAlgCl p)‖ ^ (l - 1) ≤ ‖((l ! : ℕ) : PadicAlgCl p)‖ := by
  have hp : p.Prime := Fact.out
  have e1 : ((l ! : ℕ) : PadicAlgCl p) = (((l ! : ℕ) : ℚ_[p]) : PadicAlgCl p) := by simp
  have e2 : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
  rw [e1, e2, PadicAlgCl.norm_extends, PadicAlgCl.norm_extends, ← Nat.ordProj_mul_ordCompl_eq_self (l !) p]
  push_cast
  rw [norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_ordCompl hp (factorial_ne_zero l))), mul_one]
  have hv : (l !).factorization p ≤ l - 1 := by
    rw [Nat.factorization_def _ hp]
    have := padicValNat_factorial_lt_of_ne_zero (p := p) hl
    omega
  have h1 : ‖(p : ℚ_[p])‖ ≤ 1 := by
    rw [Padic.norm_p]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  exact pow_le_pow_of_le_one (norm_nonneg _) h1 hv

theorem term_le {a s : PadicAlgCl p} {l : ℕ} (ha : ‖a‖ ≤ ‖(p : PadicAlgCl p)‖ ^ 2) (hl : 2 ≤ l)
    (hs : s * ((l ! : ℕ) : PadicAlgCl p) = a ^ l) : ‖s‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖a‖ := by
  set q := ‖(p : PadicAlgCl p)‖
  have hq := norm_p_padicAlgCl_pos (p := p)
  have hf := fac_norm (p := p) l (by omega)
  have h1 : ‖s‖ * q ^ (l - 1) ≤ (‖a‖ * q ^ (l - 1)) * q ^ (l - 1) := by
    calc ‖s‖ * q ^ (l - 1) ≤ ‖s‖ * ‖((l ! : ℕ) : PadicAlgCl p)‖ := mul_le_mul_of_nonneg_left hf (norm_nonneg _)
      _ = ‖a‖ ^ l := by rw [← norm_mul, hs, norm_pow]
      _ = ‖a‖ * ‖a‖ ^ (l - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      _ ≤ ‖a‖ * (q ^ 2) ^ (l - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha _) (norm_nonneg _)
      _ = _ := by ring
  have h2 : ‖s‖ ≤ ‖a‖ * q ^ (l - 1) := le_of_mul_le_mul_right h1 (pow_pos hq _)
  have h3 : q ^ (l - 1) ≤ q ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) norm_p_padicAlgCl_lt_one.le (by omega)
  calc ‖s‖ ≤ ‖a‖ * q ^ (l - 1) := h2
    _ ≤ ‖a‖ * q ^ 1 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = q * ‖a‖ := by ring

theorem psum_le {a : PadicAlgCl p} (ha : ‖a‖ ≤ ‖(p : PadicAlgCl p)‖ ^ 2) (s : ℕ → PadicAlgCl p)
    (hs : ∀ l, s l * ((l ! : ℕ) : PadicAlgCl p) = a ^ l) (N : ℕ) (hN : 2 ≤ N) :
    ‖∑ l ∈ Finset.range N, s l - 1 - a‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖a‖ := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h0 : s 0 = 1 := by simpa using hs 0
    have h1 : s 1 = a := by simpa using hs 1
    simp [Finset.sum_range_succ, h0, h1]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have e : ∑ l ∈ Finset.range n, s l + s n - 1 - a = (∑ l ∈ Finset.range n, s l - 1 - a) + s n := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (term_le ha (by omega) (hs n)))

theorem lim_le {a : PadicAlgCl p} (ha : ‖a‖ ≤ ‖(p : PadicAlgCl p)‖ ^ 2) (s : ℕ → PadicAlgCl p)
    (hs : ∀ l, s l * ((l ! : ℕ) : PadicAlgCl p) = a ^ l) (L : PadicAlgCl p)
    (hL : Tendsto (fun n => L - ∑ l ∈ Finset.range n, s l) atTop (𝓝 0)) :
    ‖L - 1 - a‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖a‖ := by
  by_contra hc
  push Not at hc
  have hc0 : 0 < ‖L - 1 - a‖ := lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hL) _ hc0
  have h1 := hN (max N 2) (le_max_left _ _)
  rw [_root_.dist_zero_right] at h1
  have h2 := psum_le ha s hs (max N 2) (le_max_right _ _)
  have e : L - 1 - a = (L - ∑ l ∈ Finset.range (max N 2), s l) + (∑ l ∈ Finset.range (max N 2), s l - 1 - a) := by ring
  have h3 := IsUltrametricDist.norm_add_le_max (L - ∑ l ∈ Finset.range (max N 2), s l)
    (∑ l ∈ Finset.range (max N 2), s l - 1 - a)
  rw [← e] at h3
  rcases le_max_iff.1 h3 with h | h <;> linarith

theorem lim_norm {a : PadicAlgCl p} (ha : ‖a‖ ≤ ‖(p : PadicAlgCl p)‖ ^ 2) (s : ℕ → PadicAlgCl p)
    (hs : ∀ l, s l * ((l ! : ℕ) : PadicAlgCl p) = a ^ l) (L : PadicAlgCl p)
    (hL : Tendsto (fun n => L - ∑ l ∈ Finset.range n, s l) atTop (𝓝 0)) : ‖L - 1‖ = ‖a‖ := by
  have h := lim_le ha s hs L hL
  have hq := norm_p_padicAlgCl_lt_one (p := p)
  have hlt : ‖L - 1 - a‖ ≤ ‖a‖ := h.trans (mul_le_of_le_one_left (norm_nonneg _) hq.le)
  apply le_antisymm
  · have e : L - 1 = (L - 1 - a) + a := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlt le_rfl)
  · rcases eq_or_lt_of_le (norm_nonneg a) with h0 | h0
    · rw [← h0]; exact norm_nonneg _
    have hs' : ‖L - 1 - a‖ < ‖a‖ := lt_of_le_of_lt h (mul_lt_of_lt_one_left h0 hq)
    have e : a = (L - 1) + -(L - 1 - a) := by ring
    have h4 := IsUltrametricDist.norm_add_le_max (L - 1) (-(L - 1 - a))
    rw [← e, norm_neg] at h4
    rcases le_max_iff.1 h4 with h5 | h5
    · exact h5
    · linarith

end PeriodModule.PadicNormLimits
end
section

open Nat Filter Topology IsLocalRing PadicHodge

namespace PeriodModule.PointwiseSeriesValue
variable {p : ℕ} [Fact p.Prime]

def PtCl {R : Type} [CommRing R] (ex : R → R) : Prop :=
  ∀ (E' : PadicCoeffField p) (x : R →+* PadicHodge.OE E') (a : R), (p : R) ^ 2 ∣ a →
    ∃ s : ℕ → PadicHodge.OE E', Filter.Tendsto (fun n => ((x (ex a) - ∑ l ∈ Finset.range n, s l : PadicHodge.OE E') : Qp p))
      Filter.atTop (nhds 0) ∧ ∀ l, ((s l : PadicHodge.OE E') : Qp p) * (Nat.factorial l : Qp p) = ((x a : PadicHodge.OE E') : Qp p) ^ l

theorem coe_sub_sum {E' : PadicCoeffField p} (y : PadicHodge.OE E') (s : ℕ → PadicHodge.OE E') (n : ℕ) :
    ((y - ∑ l ∈ Finset.range n, s l : PadicHodge.OE E') : Qp p) = (y : Qp p) - ∑ l ∈ Finset.range n, (s l : Qp p) := by
  show (PadicHodge.OE E').val (y - ∑ l ∈ Finset.range n, s l) = _
  rw [map_sub, map_sum]; rfl

theorem serQ {R : Type} [CommRing R] {ex : R → R} (h : PtCl (p := p) ex) {E' : PadicCoeffField p} (x : R →+* PadicHodge.OE E') {a : R}
    (ha : (p : R) ^ 2 ∣ a) : ∃ s : ℕ → Qp p,
      Tendsto (fun n => ((x (ex a) : PadicHodge.OE E') : Qp p) - ∑ l ∈ Finset.range n, s l) atTop (𝓝 0) ∧
      ∀ l, s l * ((l ! : ℕ) : Qp p) = ((x a : PadicHodge.OE E') : Qp p) ^ l := by
  obtain ⟨s, h1, h2⟩ := h E' x a ha
  refine ⟨fun l => (s l : Qp p), ?_, h2⟩
  simpa only [coe_sub_sum] using h1

theorem lim_uniq {b L L' : Qp p} (s s' : ℕ → Qp p) (hs : ∀ l, s l * ((l ! : ℕ) : Qp p) = b ^ l)
    (hs' : ∀ l, s' l * ((l ! : ℕ) : Qp p) = b ^ l)
    (hL : Tendsto (fun n => L - ∑ l ∈ Finset.range n, s l) atTop (𝓝 0))
    (hL' : Tendsto (fun n => L' - ∑ l ∈ Finset.range n, s' l) atTop (𝓝 0)) : L = L' := by
  have e : s = s' := funext fun l => mul_right_cancel₀
    (Nat.cast_ne_zero.2 (factorial_ne_zero l) : ((l ! : ℕ) : Qp p) ≠ 0) ((hs l).trans (hs' l).symm)
  subst e
  have h := hL.sub hL'
  have e2 : (fun n => (L - ∑ l ∈ Finset.range n, s l) - (L' - ∑ l ∈ Finset.range n, s l)) = fun _ => L - L' := by
    funext n; ring
  rw [e2, sub_zero] at h
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h)

theorem pt_eq {R R' : Type} [CommRing R] [CommRing R'] {ex : R → R} {ex' : R' → R'} (h : PtCl (p := p) ex)
    (h' : PtCl (p := p) ex') {E₁ E₂ : PadicCoeffField p} (x : R →+* PadicHodge.OE E₁) (x' : R' →+* PadicHodge.OE E₂) {a : R} {a' : R'}
    (ha : (p : R) ^ 2 ∣ a) (ha' : (p : R') ^ 2 ∣ a') (hx : ((x a : PadicHodge.OE E₁) : Qp p) = ((x' a' : PadicHodge.OE E₂) : Qp p)) :
    ((x (ex a) : PadicHodge.OE E₁) : Qp p) = ((x' (ex' a') : PadicHodge.OE E₂) : Qp p) := by
  obtain ⟨s, h1, h2⟩ := serQ h x ha
  obtain ⟨s', h1', h2'⟩ := serQ h' x' ha'
  rw [hx] at h2
  exact lim_uniq s s' h2 h2' h1 h1'

theorem pt_norm {R : Type} [CommRing R] {ex : R → R} (h : PtCl (p := p) ex) {E' : PadicCoeffField p} (x : R →+* PadicHodge.OE E')
    {a : R} (ha : (p : R) ^ 2 ∣ a) :
    ‖((x (ex a) : PadicHodge.OE E') : Qp p) - 1‖ = ‖((x a : PadicHodge.OE E') : Qp p)‖ := by
  obtain ⟨s, h1, h2⟩ := serQ h x ha
  refine PadicNormLimits.lim_norm ?_ s h2 _ h1
  obtain ⟨c, hc⟩ := ha
  have : ((x a : PadicHodge.OE E') : Qp p) = (p : Qp p) ^ 2 * ((x c : PadicHodge.OE E') : Qp p) := by
    rw [hc, map_mul, map_pow, map_natCast]; push_cast; rfl
  rw [this, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (x c).2.2

end PeriodModule.PointwiseSeriesValue
end
section

open Nat Filter Topology IsLocalRing PadicHodge
open scoped Classical

namespace PeriodModule.PadicLogarithmUnits
variable {p : ℕ} [Fact p.Prime]

noncomputable def integerRingComparison (E : PadicCoeffField p) : LocalLiftingRing.OE E →+* PadicHodge.OE E where
  toFun o := ⟨(o : Qp p), (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).1, LocalLiftingRing.nle o⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coe_toPH_eq (E : PadicCoeffField p) (o : LocalLiftingRing.OE E) : ((integerRingComparison E o : PadicHodge.OE E) : Qp p) = (o : Qp p) := rfl

theorem dvd_norm {E : PadicCoeffField p} {a : LocalLiftingRing.OE E} (ha : (p : LocalLiftingRing.OE E) ^ 2 ∣ a) :
    ‖(a : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ 2 := by
  have := LocalLiftingRing.norm_of_dvd ha
  simpa using this

theorem dvd_lt {E : PadicCoeffField p} {a : LocalLiftingRing.OE E} (ha : (p : LocalLiftingRing.OE E) ^ 2 ∣ a) : ‖(a : Qp p)‖ < 1 :=
  (dvd_norm ha).trans_lt (pow_lt_one₀ (norm_nonneg _) PadicNormLimits.norm_p_padicAlgCl_lt_one (by norm_num))

variable (h : CompleteLocalExpLog p) (E : PadicCoeffField p) [fd : FiniteDimensional ℚ_[p] E]

noncomputable def integersExp : LocalLiftingRing.OE E → LocalLiftingRing.OE E := (h E (LocalLiftingRing.integersCompleteLocal E fd)).choose

theorem integersExp_add {a b : LocalLiftingRing.OE E} (ha : (p : LocalLiftingRing.OE E) ^ 2 ∣ a) (hb : (p : LocalLiftingRing.OE E) ^ 2 ∣ b) :
    integersExp h E (a + b) = integersExp h E a * integersExp h E b := (h E (LocalLiftingRing.integersCompleteLocal E fd)).choose_spec.1 a b ha hb

theorem integersExp_pointwiseSeriesValue : PointwiseSeriesValue.PtCl (p := p) (integersExp h E) := (h E (LocalLiftingRing.integersCompleteLocal E fd)).choose_spec.2.2.2.2.1

theorem exists_integersExp_eq (u : LocalLiftingRing.OE E) (hu : (p : LocalLiftingRing.OE E) ^ 2 ∣ u - 1) :
    ∃ a : LocalLiftingRing.OE E, (p : LocalLiftingRing.OE E) ^ 2 ∣ a ∧ integersExp h E a = u :=
  (h E (LocalLiftingRing.integersCompleteLocal E fd)).choose_spec.2.2.2.2.2.2 u hu

theorem norm_integersExp_sub_one {a : LocalLiftingRing.OE E} (ha : (p : LocalLiftingRing.OE E) ^ 2 ∣ a) : ‖((integersExp h E a : LocalLiftingRing.OE E) : Qp p) - 1‖ = ‖(a : Qp p)‖ :=
  PointwiseSeriesValue.pt_norm (integersExp_pointwiseSeriesValue h E) (integerRingComparison E) ha

theorem eq_zero_of_integersExp_eq_one {a : LocalLiftingRing.OE E} (ha : (p : LocalLiftingRing.OE E) ^ 2 ∣ a) (h1 : integersExp h E a = 1) : a = 0 := by
  have := norm_integersExp_sub_one h E ha
  rw [h1] at this
  simp only [OneMemClass.coe_one, sub_self, norm_zero] at this
  exact Subtype.ext (by simpa using (norm_eq_zero.1 this.symm))

noncomputable def principalUnitLog (u : LocalLiftingRing.OE E) : LocalLiftingRing.OE E :=
  if hu : (p : LocalLiftingRing.OE E) ^ 2 ∣ u - 1 then (exists_integersExp_eq h E u hu).choose else 0

theorem p_sq_dvd_principalUnitLog (u : LocalLiftingRing.OE E) : (p : LocalLiftingRing.OE E) ^ 2 ∣ principalUnitLog h E u := by
  unfold principalUnitLog; split_ifs with hu
  · exact (exists_integersExp_eq h E u hu).choose_spec.1
  · exact dvd_zero _

theorem expO_principalUnitLog {u : LocalLiftingRing.OE E} (hu : (p : LocalLiftingRing.OE E) ^ 2 ∣ u - 1) : integersExp h E (principalUnitLog h E u) = u := by
  unfold principalUnitLog; rw [dif_pos hu]; exact (exists_integersExp_eq h E u hu).choose_spec.2

theorem norm_principalUnitLog₂ {u : LocalLiftingRing.OE E} (hu : (p : LocalLiftingRing.OE E) ^ 2 ∣ u - 1) : ‖(principalUnitLog h E u : Qp p)‖ = ‖(u : Qp p) - 1‖ := by
  have := norm_integersExp_sub_one h E (p_sq_dvd_principalUnitLog h E u)
  rw [expO_principalUnitLog h E hu] at this
  exact this.symm

omit fd in
theorem ne_zero_of {u : LocalLiftingRing.OE E} (hu : (p : LocalLiftingRing.OE E) ^ 2 ∣ u - 1) : u ≠ 0 := by
  intro h0
  have := dvd_lt hu
  rw [h0] at this
  simp at this

theorem principalUnitLog_mul₂ {u v : LocalLiftingRing.OE E} (hu : (p : LocalLiftingRing.OE E) ^ 2 ∣ u - 1) (hv : (p : LocalLiftingRing.OE E) ^ 2 ∣ v - 1) :
    principalUnitLog h E (u * v) = principalUnitLog h E u + principalUnitLog h E v := by
  have huv : (p : LocalLiftingRing.OE E) ^ 2 ∣ u * v - 1 := by
    have e : u * v - 1 = (u - 1) * v + (v - 1) := by ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_left hu _) hv
  set d := principalUnitLog h E (u * v) - (principalUnitLog h E u + principalUnitLog h E v)
  have hd : (p : LocalLiftingRing.OE E) ^ 2 ∣ d := dvd_sub (p_sq_dvd_principalUnitLog h E _) (dvd_add (p_sq_dvd_principalUnitLog h E _) (p_sq_dvd_principalUnitLog h E _))
  have e1 : principalUnitLog h E (u * v) = d + (principalUnitLog h E u + principalUnitLog h E v) := by ring
  have e2 := expO_principalUnitLog h E huv
  rw [e1, integersExp_add h E hd (dvd_add (p_sq_dvd_principalUnitLog h E _) (p_sq_dvd_principalUnitLog h E _)), integersExp_add h E (p_sq_dvd_principalUnitLog h E _) (p_sq_dvd_principalUnitLog h E _),
    expO_principalUnitLog h E hu, expO_principalUnitLog h E hv] at e2
  have hne : u * v ≠ 0 := mul_ne_zero (ne_zero_of E hu) (ne_zero_of E hv)
  have e3 : integersExp h E d = 1 := mul_right_cancel₀ hne (by rw [one_mul]; exact e2)
  have := eq_zero_of_integersExp_eq_one h E hd e3
  rw [e1, this, zero_add]

theorem p_pow_dvd_principalUnitLog {u : LocalLiftingRing.OE E} (hu : (p : LocalLiftingRing.OE E) ^ 2 ∣ u - 1) {K : ℕ} (hK : (p : LocalLiftingRing.OE E) ^ K ∣ u - 1) :
    (p : LocalLiftingRing.OE E) ^ K ∣ principalUnitLog h E u := by
  have h1 := LocalLiftingRing.norm_of_dvd hK
  refine LocalLiftingRing.dvd_of_norm ?_ ?_
  · simp [(Fact.out : p.Prime).ne_zero]
  · rw [norm_principalUnitLog₂ h E hu]; simpa using h1

end PeriodModule.PadicLogarithmUnits
end
section

namespace PeriodModule.ExponentialContinuity

theorem pow_p_step {R : Type} [CommRing R] (p : ℕ) {m : ℕ} (hm : 1 ≤ m) {z : R} (hz : (p : R) ^ m ∣ z - 1) :
    (p : R) ^ (m + 1) ∣ z ^ p - 1 := by
  have hg : (p : R) ∣ ∑ i ∈ Finset.range p, z ^ i := by
    have e : ∑ i ∈ Finset.range p, z ^ i = ∑ i ∈ Finset.range p, (z ^ i - 1) + p := by
      rw [Finset.sum_sub_distrib]; simp
    rw [e]
    refine dvd_add (Finset.dvd_sum fun i _ => ?_) dvd_rfl
    have h1 : z - 1 ∣ z ^ i - 1 := by simpa using sub_dvd_pow_sub_pow z 1 i
    exact (dvd_pow_self _ (by omega : m ≠ 0)).trans (hz.trans h1)
  rw [← geom_sum_mul, pow_succ']
  exact mul_dvd_mul hg hz

theorem pow_add_dvd_pow_p_pow_sub_one {R : Type} [CommRing R] (p : ℕ) {z : R} (hz : (p : R) ^ 2 ∣ z - 1) (j : ℕ) :
    (p : R) ^ (2 + j) ∣ z ^ (p ^ j) - 1 := by
  induction j with
  | zero => simpa using hz
  | succ j ih =>
    rw [pow_succ, pow_mul, ← add_assoc]
    exact pow_p_step p (by omega) ih

section
variable {R : Type} [CommRing R] (p : ℕ) (ex : R → R)
  (hadd : ∀ a b, (p : R) ^ 2 ∣ a → (p : R) ^ 2 ∣ b → ex (a + b) = ex a * ex b) (h0 : ex 0 = 1)

include hadd h0 in
theorem ex_nsmul {a : R} (ha : (p : R) ^ 2 ∣ a) (n : ℕ) : ex (n * a) = ex a ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ (dvd_mul_of_dvd_right ha _) ha, ih, pow_succ]

include hadd h0 in
theorem ex_cont (h1 : ∀ a, (p : R) ^ 2 ∣ a → (p : R) ^ 2 ∣ ex a - 1) {K : ℕ} {b : R} (hb : (p : R) ^ 2 ∣ b)
    (hK : (p : R) ^ K ∣ b) : (p : R) ^ K ∣ ex b - 1 := by
  rcases Nat.lt_or_ge K 2 with hk | hk
  · exact (pow_dvd_pow _ hk.le).trans (h1 b hb)
  obtain ⟨c, rfl⟩ := hK
  obtain ⟨j, rfl⟩ : ∃ j, K = 2 + j := ⟨K - 2, by omega⟩
  have e : (p : R) ^ (2 + j) * c = ((p ^ j : ℕ) : R) * ((p : R) ^ 2 * c) := by push_cast; ring
  rw [e, ex_nsmul p ex hadd h0 (dvd_mul_right _ _)]
  exact pow_add_dvd_pow_p_pow_sub_one p (h1 _ (dvd_mul_right _ _)) j
end

end PeriodModule.ExponentialContinuity
end
section

open Nat Filter Topology IsLocalRing PadicHodge

namespace PeriodModule

theorem etaFam (p : ℕ) [Fact p.Prime] (h : CompleteLocalExpLog p) : EtaFam p := by
  intro E fd A Gp _ D θ X hθ hθ2
  obtain ⟨ex, hadd, h0, h1, -, hpt, hder, -⟩ := h E A
  have hpA : ∀ o : LocalLiftingRing.OE E, (p : LocalLiftingRing.OE E) ^ 2 ∣ o → (p : A.R) ^ 2 ∣ algebraMap (LocalLiftingRing.OE E) A.R o := by
    intro o ho
    have := map_dvd (algebraMap (LocalLiftingRing.OE E) A.R) ho
    simpa using this
  have hpK : ∀ (K : ℕ) (o : LocalLiftingRing.OE E), (p : LocalLiftingRing.OE E) ^ K ∣ o → (p : A.R) ^ K ∣ algebraMap (LocalLiftingRing.OE E) A.R o := by
    intro K o ho
    have := map_dvd (algebraMap (LocalLiftingRing.OE E) A.R) ho
    simpa using this
  set L : Gp → A.R := fun g => X * algebraMap (LocalLiftingRing.OE E) A.R (PadicLogarithmUnits.principalUnitLog h E (θ g : LocalLiftingRing.OE E)) with hLdef
  have hL : ∀ g, (p : A.R) ^ 2 ∣ L g := fun g => dvd_mul_of_dvd_right (hpA _ (PadicLogarithmUnits.p_sq_dvd_principalUnitLog h E _)) _
  let θX : Gp → A.Rˣ := fun g => ⟨ex (L g), ex (-(L g)),
    by rw [← hadd _ _ (hL g) ((dvd_neg).2 (hL g)), add_neg_cancel, h0],
    by rw [← hadd _ _ ((dvd_neg).2 (hL g)) (hL g), neg_add_cancel, h0]⟩
  refine ⟨θX, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    apply Units.ext
    show ex (L (a * b)) = ex (L a) * ex (L b)
    have e : L (a * b) = L a + L b := by
      simp only [hLdef]
      rw [hθ a ha b hb, Units.val_mul, PadicLogarithmUnits.principalUnitLog_mul₂ h E (hθ2 a ha) (hθ2 b hb), map_add, mul_add]
    rw [e, hadd _ _ (hL a) (hL b)]
  · intro g _
    exact h1 _ (hL g)
  · intro K g hg hK
    show (p : A.R) ^ K ∣ ex (L g) - 1
    exact ExponentialContinuity.ex_cont p ex hadd h0 h1 (hL g)
      (dvd_mul_of_dvd_right (hpK K _ (PadicLogarithmUnits.p_pow_dvd_principalUnitLog h E (hθ2 g hg) hK)) _)
  · intro E' x n hx hxX g hg
    show (((x (ex (L g))) : PadicHodge.OE E') : Qp p) = _
    set ℓ := PadicLogarithmUnits.principalUnitLog h E (θ g : LocalLiftingRing.OE E)
    have hℓ : (p : LocalLiftingRing.OE E) ^ 2 ∣ ℓ := PadicLogarithmUnits.p_sq_dvd_principalUnitLog h E _
    have ha₁ := hpA ℓ hℓ
    have hna : (p : A.R) ^ 2 ∣ (n : A.R) * algebraMap (LocalLiftingRing.OE E) A.R ℓ := dvd_mul_of_dvd_right ha₁ _
    have s1 : (((x (ex (L g))) : PadicHodge.OE E') : Qp p) =
        (((x (ex ((n : A.R) * algebraMap (LocalLiftingRing.OE E) A.R ℓ))) : PadicHodge.OE E') : Qp p) := by
      refine PointwiseSeriesValue.pt_eq hpt hpt x x (hL g) hna ?_
      show (((x (X * algebraMap (LocalLiftingRing.OE E) A.R ℓ)) : PadicHodge.OE E') : Qp p) = _
      rw [map_mul, map_mul, hxX, map_natCast]
    have s2 : (((x (ex (algebraMap (LocalLiftingRing.OE E) A.R ℓ))) : PadicHodge.OE E') : Qp p) = ((θ g : LocalLiftingRing.OE E) : Qp p) := by
      have := PointwiseSeriesValue.pt_eq hpt (PadicLogarithmUnits.integersExp_pointwiseSeriesValue h E) x (PadicLogarithmUnits.integerRingComparison E) ha₁ hℓ (by rw [hx ℓ]; rfl)
      rw [this, PadicLogarithmUnits.coe_toPH_eq, PadicLogarithmUnits.expO_principalUnitLog h E (hθ2 g hg)]
    rw [s1, ExponentialContinuity.ex_nsmul p ex hadd h0 ha₁ n, map_pow]
    push_cast
    rw [s2]
  · intro Dv x hD hC hX g _
    show Dv (ex (L g)) = 0
    rw [hder Dv x hD hC _ (hL g)]
    have d1 : Dv 1 = 0 := by
      have := hD 1 1
      simpa using this
    have d2 : Dv (algebraMap (LocalLiftingRing.OE E) A.R (PadicLogarithmUnits.principalUnitLog h E (θ g : LocalLiftingRing.OE E))) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, d1, smul_zero]
    show x (ex (L g)) * Dv (X * _) = 0
    rw [hD, d2, hX]
    simp

end PeriodModule
end
section

open scoped Classical

namespace PeriodModule
namespace BaseCoefficientField
noncomputable section
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

section idem
variable {F F' : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] F'] (h : F ≤ F')

def rs (σ : Sg F') : Sg F := σ.comp (IntermediateField.inclusion h)

theorem xD_eS_eq_sum_fiber (τ : Sg F) :
    xD (inc h) (eS F τ) = ∑ σ ∈ Finset.univ.filter (fun σ : Sg F' => rs h σ = τ), eS F' σ := by
  refine PadicHodge.G.deRhamProj_ext fun ρ => ?_
  rw [PadicHodge.G.deRhamProj_coeffInclusion, PadicHodge.G.deRhamProj_embeddingIdempotent, map_sum]
  simp only [PadicHodge.G.deRhamProj_embeddingIdempotent]
  rw [Finset.sum_ite_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ ρ, h1⟩ :
      ρ ∈ Finset.univ.filter (fun σ : Sg F' => rs h σ = τ)) h2
  · exact absurd (Finset.mem_filter.1 h2).2 h1
  · rfl

theorem embeddingIdempotent_mul_baseChange (σ : Sg F') : eS F' σ * xD (inc h) (eS F (rs h σ)) = eS F' σ := by
  refine PadicHodge.G.deRhamProj_ext fun ρ => ?_
  rw [map_mul, PadicHodge.G.deRhamProj_coeffInclusion, PadicHodge.G.deRhamProj_embeddingIdempotent, PadicHodge.G.deRhamProj_embeddingIdempotent]
  by_cases e : ρ = σ
  · subst e; simp [rs]
  · simp [e]

variable {ι : Type} [Fintype ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE F')} {g : ℕ}
  {x : ι → BmaxPlusWithCoefficients p (OE F')}

theorem per_coarse (k : Sg F → ℕ) (k' : Sg F' → ℕ) (hk : ∀ σ, k' σ = k (rs h σ))
    (hx : Per H V (AlgHom.id ℤ_[p] (OE F')) g k' x) : Per H V (inc h) g k x := by
  obtain ⟨a, b, c⟩ := hx
  refine ⟨a, b, fun τ i => ?_⟩
  rw [xD_eS_eq_sum_fiber, Finset.sum_mul]
  refine Finset.dvd_sum fun σ hσ => ?_
  have := c σ i
  rw [xD_id_apply, hk, (Finset.mem_filter.1 hσ).2] at this
  exact this

theorem per_fine (k : Sg F → ℕ) (k' : Sg F' → ℕ) (hk : ∀ σ, k' σ = k (rs h σ))
    (hx : Per H V (inc h) g k x) : Per H V (AlgHom.id ℤ_[p] (OE F')) g k' x := by
  obtain ⟨a, b, c⟩ := hx
  refine ⟨a, b, fun σ i => ?_⟩
  rw [xD_id_apply, ← embeddingIdempotent_mul_baseChange h σ, mul_assoc, hk]
  exact Dvd.dvd.mul_left (c _ i) _

end idem

section wt
variable {H : Subgroup (Γ p)} (kf : Γ p → ℕ)

def kS (F : PadicCoeffField p) (σ : Sg F) : ℕ := kf (Classical.epsilon fun δ => Cmp δ σ)

theorem ex_cmp {F : PadicCoeffField p} (σ : Sg F) : ∃ δ : Γ p, Cmp δ σ := by
  obtain ⟨δ, hδ⟩ := PadicHodge.G.ex_ext σ
  exact ⟨δ⁻¹, fun a => by rw [inv_inv, hδ]⟩

theorem kS_eq_kS_rs {F F' : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] F'] (h : F ≤ F')
    (hB : Big H F) (hk : ∀ δ δ', (∀ a, (∀ h ∈ H, h a = a) → δ⁻¹ a = δ'⁻¹ a) → kf δ = kf δ') (σ : Sg F') :
    kS kf F' σ = kS kf F (rs h σ) := by
  obtain ⟨δ, hδ⟩ := ex_cmp σ
  have ha : Cmp (Classical.epsilon fun δ => Cmp δ σ) σ := Classical.epsilon_spec (p := fun δ : Γ p => Cmp δ σ) ⟨δ, hδ⟩
  have hb : Cmp (Classical.epsilon fun δ => Cmp δ (rs h σ)) (rs h σ) :=
    Classical.epsilon_spec (p := fun δ : Γ p => Cmp δ (rs h σ)) ⟨δ, fun a => hδ (IntermediateField.inclusion h a)⟩
  refine hk _ _ fun a hfix => ?_
  have haF : a ∈ F := by simpa using hB a hfix 1
  exact (ha ⟨a, h haF⟩).symm.trans (hb ⟨a, haF⟩)

end wt

section sub
variable (E : PadicCoeffField p) (F : ℕ → PadicCoeffField p)

def E0 : PadicCoeffField p := E ⊓ ⨅ n, F n

theorem commonSubfield_le_left : E0 E F ≤ E := inf_le_left

theorem commonSubfield_le_seq (n : ℕ) : E0 E F ≤ F n := inf_le_right.trans (iInf_le _ n)

theorem mem_commonSubfield {a : Qp p} (h1 : a ∈ E) (h2 : ∀ n, a ∈ F n) : a ∈ E0 E F :=
  IntermediateField.mem_inf.2 ⟨h1, by
    rw [← SetLike.mem_coe, IntermediateField.coe_iInf]; exact Set.mem_iInter.2 h2⟩

theorem big_commonSubfield {H : Subgroup (Γ p)} (hE : Big H E) (hF : ∀ n, Big H (F n)) : Big H (E0 E F) :=
  fun a ha γ => mem_commonSubfield E F (hE a ha γ) fun n => hF n a ha γ

theorem finiteDimensional_commonSubfield [FiniteDimensional ℚ_[p] E] : FiniteDimensional ℚ_[p] (E0 E F) :=
  Submodule.finiteDimensional_of_le
    (show (E0 E F).toSubalgebra.toSubmodule ≤ E.toSubalgebra.toSubmodule from commonSubfield_le_left E F)

end sub

end
end BaseCoefficientField
end PeriodModule
end
section

open PadicHodge PadicHodge.W
open scoped TensorProduct

namespace PeriodModule
namespace FrobeniusMatrixComparison
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem psi_phi (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∃ G : AmaxWithCoefficients p (OE E) →+* OE E ⊗[ℤ_[p]] Acris p,
    (∀ a, G (aM p _ (aR p _ a)) = a ⊗ₜ 1) ∧ (∀ b, G (aM p _ (iR p _ b)) = 1 ⊗ₜ aC (φA b)) ∧
    (∀ g z, G ((mσ _ g).M z) = coeffTensorMap _ (eA (good_σ g)) (G z)) ∧
    ∀ z, G ((mφ p _).M z) = coeffTensorMap _ (eA good_φ) (G z) := by
  obtain ⟨G, a1, a2, a3⟩ := ex_psi (p := p) E
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (acris_eq_zero_of_p_mul_eq_zero₂ (p := p))
  refine ⟨G, a1, a2, a3, fun z => M_ext E ht (fun _ => haus_dvd _) (G.comp (mφ p _).M)
    ((coeffTensorMap _ (eA good_φ)).toRingHom.comp G) (fun a => ?_) (fun b => ?_) z⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_coeff, a1, a1]; simp [coeffTensorMap, mφ]
  · rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_ainf, a2, a2]
    simp [coeffTensorMap, mφ, eA_aC_eq_aC_map]

theorem Psi_phi (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∃ G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p,
    (∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) ∧ IsUnit (G (tB p _)) ∧
    (∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) ∧ ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z) := by
  obtain ⟨G, a1, a2, a3, a4⟩ := psi_phi (p := p) E
  obtain ⟨o, ho⟩ : ∃ o : OE E ⊗[ℤ_[p]] Acris p →+* Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE E).val cB).toRingHom, fun _ _ => rfl⟩
  have h1 : ∀ g x, o (coeffTensorMap _ (eA (good_σ g)) x) = algClosureTensorMap (σB g) (o x) := fun g x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, σB, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  have h2 : ∀ x, o (coeffTensorMap _ (eA good_φ) x) = algClosureTensorMap φB (o x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, φB, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p, ∀ z, F (mB p _ z) = o (G z) :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE E)) (g := o.comp G) (by rw [map_natCast]; exact p_unit_T),
      IsLocalization.Away.lift_eq _ _⟩
  refine ⟨F, fun a => (hF (aM p _ (aR p _ a))).trans (by rw [a1, ho, map_one]; rfl), ?_, fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mσ _ g).B)
      (k := (algClosureTensorMap (σB g)).toRingHom.comp F) (RingHom.ext fun z => ?_)), RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mφ p _).B)
      (k := (algClosureTensorMap φB).toRingHom.comp F) (RingHom.ext fun z => ?_))⟩
  · rw [((t_mu (A := OE E)).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a3, h1]; rfl
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a4, h2]; rfl

theorem iter_u (u : EichlerShimuraIwahori.BQ p) (h : coeffTensorMap (Qp p) (φB (p := p)) u = p * u) (f : ℕ) :
    (coeffTensorMap (Qp p) (φB (p := p)))^[f] u = (p : EichlerShimuraIwahori.BQ p) ^ f * u := by
  induction f with
  | zero => simp
  | succ f ih => rw [Function.iterate_succ_apply', ih, map_mul, h, map_pow, map_natCast]; ring

theorem crystallineFrobenius_comparison (hX : EichlerShimuraIwahori.FixPhi p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f d : ℕ} {ψ : Γ p → (OE E)ˣ} {β : Qp p}
    (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hFm : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ) f (Matrix.scalar (Fin 1) β))
    (c : Γ p → EichlerShimuraIwahori.BQ p) (hc : ∀ g, IsUnit (c g)) (y u : EichlerShimuraIwahori.BQ p) (hu : IsUnit u)
    (hyσ : ∀ g ∈ H, algebraMap (Qp p) _ ((ψ g : OE E) : Qp p) * algClosureTensorMap (σB g) y = c g ^ d * y)
    (huσ : ∀ g ∈ H, algClosureTensorMap (σB g) u = c g * u) (huφ : coeffTensorMap (Qp p) (φB (p := p)) u = p * u) :
    (coeffTensorMap (Qp p) (φB (p := p)))^[f] y = algebraMap (Qp p) _ ((p : Qp p) ^ (f * d) * β) * y := by
  obtain ⟨W, hWσ, hWφ⟩ := hFm
  set w := W.val 0 0 with hwdef
  have hw : IsUnit w := by
    have h : w * W⁻¹.val 0 0 = 1 := by
      have := congrFun (congrFun W.mul_inv 0) 0
      simpa [Matrix.mul_apply] using this
    exact ⟨⟨w, W⁻¹.val 0 0, h, by rw [mul_comm]; exact h⟩, rfl⟩
  have e1 : ∀ g ∈ H, algebraMap (Qp p) _ ((ψ g : OE E) : Qp p) * algClosureTensorMap (σB g) w = w := fun g hg => by
    have := congrFun (congrFun (hWσ g hg) 0) 0
    simpa [act, Matrix.mul_apply, chL, dgL, hwdef] using this
  have e2 : (coeffTensorMap (Qp p) (φB (p := p)))^[f] w = w * algebraMap (Qp p) _ β := by
    have := congrFun (congrFun hWφ 0) 0
    simpa [Matrix.mul_apply, hwdef] using this
  set z := y * ((hu.unit⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) ^ d * ((hw.unit⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) with hz
  have ez : z * w * u ^ d = y := by
    have a : ((hu.unit⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) * u = 1 := hu.val_inv_mul
    have b : ((hw.unit⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) * w = 1 := hw.val_inv_mul
    calc z * w * u ^ d = y * (((hu.unit⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) * u) ^ d *
        (((hw.unit⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) * w) := by rw [hz]; ring
      _ = y := by rw [a, b]; ring
  have inv : ∀ g ∈ H, coeffTensorMap (Qp p) (σB g) z = z := fun g hg => by
    have h1 := hyσ g hg
    rw [← ez, map_mul, map_mul, map_pow, huσ g hg] at h1
    have h2 := e1 g hg
    refine (hw.mul (((hc g).pow d).mul (hu.pow d))).mul_right_cancel ?_
    change algClosureTensorMap (σB g) z * _ = _
    linear_combination h1 - (algClosureTensorMap (σB g) z * c g ^ d * u ^ d) * h2
  have fz := (hX H f hH hR).1 z inv
  rw [← ez, ← AlgHom.coe_pow, map_mul, map_mul, map_pow]
  simp only [AlgHom.coe_pow]
  rw [fz, e2,
    iter_u u huφ, map_mul, map_pow, map_natCast]
  ring

end
end FrobeniusMatrixComparison
end PeriodModule
end
section

open PadicHodge BreuilKisin
open scoped Matrix

namespace PeriodModule
namespace RankOnePeriodScalar
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gal_eq (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) :
    (IntermediateField.fixedField H).fixingSubgroup = H :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩

def rOne {E : PadicCoeffField p} (ψ : Γ p → (OE E)ˣ) : Γ p → GL (Fin 1) (OE E) :=
  fun g => Matrix.GeneralLinearGroup.scalar (Fin 1) (ψ g)

theorem toQpBarRep_rankOne_eq_character {E : PadicCoeffField p} (ψ : Γ p → (OE E)ˣ) : toL (rOne ψ) = chL ψ := by
  funext g; ext i j; fin_cases i; fin_cases j
  simp [rOne, toL, chL, dgL, Matrix.GeneralLinearGroup.scalar]

theorem hodgeTateSpace_eq_of_inv_agree {E : PadicCoeffField p} {H : Subgroup (Γ p)} {n : ℕ} (ρ : LRep p n) (hB : Big H E) (γ γ' : Γ p)
    (e : ∀ a ∈ E, γ⁻¹ a = γ'⁻¹ a) (i : ℤ) : HodgeTateSpace H ρ γ i = HodgeTateSpace H ρ γ' i := by
  have k : ∀ a : Qp p, (∀ g ∈ H, g a = a) → γ a = γ' a := fun a ha => by
    have := e _ (hB a ha γ)
    have h1 : γ⁻¹ (γ a) = a := by
      change (γ.symm (γ a)) = a; exact γ.symm_apply_apply a
    rw [h1] at this
    change a = γ'.symm (γ a) at this
    exact (γ'.eq_symm_apply.1 this).symm
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  refine and_congr Iff.rfl (forall_congr' fun a => imp_congr_right fun ha => ?_)
  rw [k a ha]

theorem sl_chr (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ} {w : Γ p → ℤ}
    (hc : Crys H (chL ψ)) (hw : ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) :
    BreuilKisin.PointClosedness.SL H H (fun γ => {w γ}) (chL ψ) :=
  ⟨hc, W.deRham_of_crystalline hc, fun γ => by simpa using (hD.hb 1 _ γ _ (hw γ)).has hc.1⟩

theorem per_mat (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)}
    {ψ : Γ p → (OE E)ˣ} {w : Γ p → ℤ} (hB : Big H E) (hc : Crys H (chL ψ))
    (hw : ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) :
    ∃ d : ℕ, IsCrystallineWithBasis H (tw (-(d : ℤ)) (rOne ψ)) (2 * d) := by
  have s := sl_chr hD hc hw
  obtain ⟨a, ha⟩ := BreuilKisin.PointClosedness.wt_bdd (M := fun γ => ({w γ} : Multiset ℤ)) (inferInstance : FiniteDimensional ℚ_[p] E)
    fun γ γ' e => by
      have h1 := s.2.2 γ; have h2 := s.2.2 γ'
      refine Multiset.ext.2 fun i => ?_
      rw [h1 i, h2 i, hodgeTateSpace_eq_of_inv_agree _ hB γ γ' e]
  rw [← toQpBarRep_rankOne_eq_character] at s
  have s' := (BreuilKisin.PointClosedness.SL.tw_iff (a := (a : ℤ)) (rOne ψ)).1 s
  refine ⟨a, BreuilKisin.PointClosedness.SL.adm (BreuilKisin.int' p) inferInstance s' le_rfl fun γ i hi => ?_⟩
  simp only [Multiset.map_singleton, Multiset.mem_singleton] at hi
  have := ha γ (w γ) (Multiset.mem_singleton_self _)
  omega

theorem zB_cyclotomic_zpow_neg_mul_pow (d : ℕ) (g : Γ p) {A : Type} [CommRing A] [Algebra ℤ_[p] A] :
    W.zB p A (cyclotomicCharacter (Qp p) p g.toRingEquiv ^ (-(d : ℤ))).val * W.zB p A (chi g) ^ d = 1 := by
  rw [← map_pow, ← map_mul, chi, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
    inv_mul_cancel, Units.val_one, map_one]

theorem per_sc (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)}
    {ψ : Γ p → (OE E)ˣ} {w : Γ p → ℤ} (hB : Big H E) (hc : Crys H (chL ψ))
    (hw : ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) :
    ∃ (d : ℕ) (P Q : Matrix (Fin 1) (Fin 1) (BmaxPlusWithCoefficients p (OE E))), Inv H (tw (-(d : ℤ)) (rOne ψ)) P ∧
      P * Q = tB p (OE E) ^ (2 * d) • (1 : Matrix (Fin 1) (Fin 1) (BmaxPlusWithCoefficients p (OE E))) ∧ P 0 0 * Q 0 0 = tB p _ ^ (2 * d) ∧
      ∀ h ∈ H, aB _ ((ψ h : (OE E)ˣ) : OE E) * gB _ h (P 0 0) = W.zB p _ (chi h) ^ d * P 0 0 := by
  obtain ⟨d, P, Q, hi, hPQ⟩ := per_mat hD hB hc hw
  refine ⟨d, P, Q, hi, hPQ, ?_, fun h hh => ?_⟩
  · have := congrFun (congrFun hPQ 0) 0
    simpa [Matrix.mul_apply] using this
  · have e := congrFun (congrFun (hi h hh) 0) 0
    rw [BreuilKisin.CoefficientPeriodRings.tw_val, Matrix.smul_mul] at e
    simp only [Matrix.smul_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.map_apply, smul_eq_mul] at e
    have e2 : ((rOne ψ h).val 0 0) = ((ψ h : (OE E)ˣ) : OE E) := by
      simp [rOne, Matrix.GeneralLinearGroup.scalar]
    rw [e2] at e
    calc aB _ ((ψ h : (OE E)ˣ) : OE E) * gB _ h (P 0 0)
        = W.zB p _ (chi h) ^ d * (W.zB p (OE E) (cyclotomicCharacter (Qp p) p h.toRingEquiv ^ (-(d : ℤ))).val *
          (aB _ ((ψ h : (OE E)ˣ) : OE E) * gB _ h (P 0 0))) := by
          rw [← mul_assoc, mul_comm (W.zB p _ (chi h) ^ d), zB_cyclotomic_zpow_neg_mul_pow, one_mul]
      _ = _ := congrArg _ e

end
end RankOnePeriodScalar
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin

namespace PeriodModule
namespace FrobeniusFixedPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem gB_mx_ofId_comm (g : Γ p) (y : BmaxPlusWithCoefficients p ℤ_[p]) :
    gB A g ((mx (Algebra.ofId ℤ_[p] A)).B y) = (mx (Algebra.ofId ℤ_[p] A)).B (gB ℤ_[p] g y) :=
  (Mor.sq (mx (Algebra.ofId ℤ_[p] A)) (mσ A g) (mσ ℤ_[p] g) (mx (Algebra.ofId ℤ_[p] A))
    (fun _ => rfl) (fun _ => rfl)).2.2.1 y
theorem frobenius_baseChange_ofId (y : BmaxPlusWithCoefficients p ℤ_[p]) :
    fB A ((mx (Algebra.ofId ℤ_[p] A)).B y) = (mx (Algebra.ofId ℤ_[p] A)).B (fB ℤ_[p] y) :=
  (Mor.sq (mx (Algebra.ofId ℤ_[p] A)) (mφ p A) (mφ p ℤ_[p]) (mx (Algebra.ofId ℤ_[p] A))
    (fun _ => rfl) (fun _ => rfl)).2.2.1 y
theorem galoisAction_coeff_eq (g : Γ p) (a : A) : gB A g (aB A a) = aB A a := σ_a g a

theorem f_iter_sum {d : ℕ} (e : Fin d → A) (b : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) (n : ℕ) :
    (fB A)^[n] (∑ i, aB A (e i) * (mx (Algebra.ofId ℤ_[p] A)).B (b i)) =
      ∑ i, aB A (e i) * (mx (Algebra.ofId ℤ_[p] A)).B ((fB ℤ_[p])^[n] (b i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient, frobenius_baseChange_ofId, Function.iterate_succ_apply']

theorem fix_f (hX : EichlerShimuraIwahori.FixPhi p) (hA : FF p A) {H : Subgroup (Γ p)} {f : ℕ} (hH : IsOpen (H : Set (Γ p)))
    (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (x : BmaxPlusWithCoefficients p A) (hx : ∀ g ∈ H, gB A g x = x) : (fB A)^[f] x = x := by
  have := hA.1; have := hA.2
  let e := Module.finBasis ℤ_[p] A
  have hF := ((BreuilKisin.fn p) A hA).2 _ e
  obtain ⟨b, rfl⟩ := hF.B.2 x
  have hb : ∀ i, ∀ g ∈ H, gB ℤ_[p] g (b i) = b i := fun i g hg => by
    have e1 : (fun b : Fin _ → BmaxPlusWithCoefficients p ℤ_[p] => ∑ i, aB A (e i) * (mx (Algebra.ofId ℤ_[p] A)).B (b i))
        (fun i => gB ℤ_[p] g (b i)) = (fun b : Fin _ → BmaxPlusWithCoefficients p ℤ_[p] => ∑ i, aB A (e i) *
          (mx (Algebra.ofId ℤ_[p] A)).B (b i)) b := by
      refine Eq.trans ?_ (hx g hg)
      simp only [map_sum, map_mul, galoisAction_coeff_eq, gB_mx_ofId_comm]
    exact congrFun (hF.B.1 e1) i
  change (fB A)^[f] (∑ i, aB A (e i) * (mx (Algebra.ofId ℤ_[p] A)).B (b i)) = _
  rw [f_iter_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [(hX H f hH hR).2 (b i) (hb i)]

end
end FrobeniusFixedPeriods
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin
open scoped Matrix

namespace PeriodModule
namespace RankOnePeriodDecomposition
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

omit [FiniteDimensional ℚ_[p] E] in
theorem aB_unit {a : OE E} (ha : a ≠ 0) : IsUnit (aB (p := p) (OE E) a) := by
  have h0 : ((G.toE E a : E) : Qp p) ≠ 0 := fun h => ha (Subtype.ext h)
  have h1 : (G.toE E a : E) ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨k, a', ha'⟩ := G.exists_OE_coe_eq_pow_mul (G.toE E a)⁻¹
  have e : a * a' = (p : OE E) ^ k := by
    apply Subtype.ext
    change (a : Qp p) * (a' : Qp p) = ((p : OE E) ^ k : OE E)
    rw [ha']
    have : ((G.toE E a)⁻¹ : E) = ((a : Qp p))⁻¹ := by
      rw [IntermediateField.coe_inv]; rfl
    rw [this, mul_left_comm, mul_inv_cancel₀ (show (a : Qp p) ≠ 0 from h0), mul_one]
    simp
  have : IsUnit (aB (p := p) (OE E) a * aB (OE E) a') := by
    rw [← map_mul, e, map_pow, map_natCast]; exact isUnit_p_bmaxPlusWithCoefficients.pow k
  exact isUnit_of_mul_isUnit_left this

theorem eq_zero_of_t_pow_mul_eq_zero₂ (n : ℕ) (y : BmaxPlusWithCoefficients p (OE E)) (h : tB p (OE E) ^ n * y = 0) : y = 0 := by
  induction n generalizing y with
  | zero => simpa using h
  | succ n ih => exact eq_zero_of_t_mul_eq_zero₂ (integers_isCoefficientRing E) _ (ih _ (by rw [← h]; ring))

theorem t_cancel (n : ℕ) {y y' : BmaxPlusWithCoefficients p (OE E)} (h : tB p (OE E) ^ n * y = tB p (OE E) ^ n * y') : y = y' :=
  sub_eq_zero.1 (eq_zero_of_t_pow_mul_eq_zero₂ n _ (by rw [mul_sub, h, sub_self]))

section
variable {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ} {d : ℕ} {P Q : BmaxPlusWithCoefficients p (OE E)}

omit [FiniteDimensional ℚ_[p] E] in
theorem isUnit_zB_chi (g : Γ p) : IsUnit (W.zB p (OE E) (chi g)) := isUnit_bmaxPlus_padicInt_of_ne_zero (chi_ne g)

theorem inv_Q (hPQ : P * Q = tB p _ ^ (2 * d))
    (hP : ∀ h ∈ H, aB _ ((ψ h : (OE E)ˣ) : OE E) * gB _ h P = W.zB p _ (chi h) ^ d * P) (h : Γ p) (hh : h ∈ H) :
    gB _ h Q = aB _ ((ψ h : (OE E)ˣ) : OE E) * W.zB p _ (chi h) ^ d * Q := by
  have e := congrArg (gB (OE E) h) hPQ
  rw [map_mul, map_pow] at e
  change gB (OE E) h P * gB (OE E) h Q = (mσ (OE E) h).B (tB p _) ^ (2 * d) at e
  rw [W.σ_t] at e
  have e2 : tB p (OE E) ^ (2 * d) * (W.zB p _ (chi h) ^ d * gB (OE E) h Q) =
      tB p (OE E) ^ (2 * d) * (W.zB p _ (chi h) ^ d * (aB _ ((ψ h : (OE E)ˣ) : OE E) * W.zB p _ (chi h) ^ d * Q)) := by
    calc _ = Q * (W.zB p _ (chi h) ^ d * P) * gB (OE E) h Q := by rw [← hPQ]; ring
      _ = Q * aB _ ((ψ h : (OE E)ˣ) : OE E) * (gB (OE E) h P * gB (OE E) h Q) := by rw [← hP h hh]; ring
      _ = _ := by rw [e]; ring
  exact ((isUnit_zB_chi h).pow d).mul_left_cancel (t_cancel _ e2)

theorem dec_t (hPQ : P * Q = tB p _ ^ (2 * d))
    (hP : ∀ h ∈ H, aB _ ((ψ h : (OE E)ˣ) : OE E) * gB _ h P = W.zB p _ (chi h) ^ d * P)
    (hK : (IntermediateField.fixedField H).fixingSubgroup = H)
    (hIv : T.PeriodRingInvariants p (OE E) (IntermediateField.fixedField H)) (g : ℕ) (z : BmaxPlusWithCoefficients p (OE E))
    (hz : IsTwistedInvariantPeriod p H ψ g z) : ∃ b ∈ K0 (OE E) (IntermediateField.fixedField H),
      tB p _ ^ d * z = tB p _ ^ g * P * b := by
  obtain ⟨b, hb, e⟩ := hIv.B (g + d) (z * Q) fun h hh => by
    rw [hK] at hh
    rw [map_mul, inv_Q hPQ hP h hh]
    calc _ = (aB _ ((ψ h : (OE E)ˣ) : OE E) * gB (OE E) h z) * W.zB p _ (chi h) ^ d * Q := by ring
      _ = _ := by rw [hz h hh]; ring
  refine ⟨b, hb, t_cancel d ?_⟩
  calc tB p (OE E) ^ d * (tB p _ ^ d * z) = z * (P * Q) := by rw [hPQ]; ring
    _ = P * tB p _ ^ (g + d) * b := by rw [← mul_assoc, mul_comm z P, mul_assoc, e]; ring
    _ = _ := by ring
end

end
end RankOnePeriodDecomposition
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin
open scoped Matrix TensorProduct

namespace PeriodModule
namespace RankOneFrobeniusIterate
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem iter_P (P α : BmaxPlusWithCoefficients p A) (h : fB A P = P * α) (n : ℕ) :
    (fB A)^[n] P = P * ∏ j ∈ Finset.range n, (fB A)^[j] α := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, h, map_prod, Finset.prod_range_succ' _ n]
    simp only [← Function.iterate_succ_apply' (fB A), Function.iterate_zero, id]
    ring

theorem cyc_N (x : BmaxPlusWithCoefficients p A) {f : ℕ} (hf : 0 < f) (h : (fB A)^[f] x = x) :
    fB A (∏ j ∈ Finset.range f, (fB A)^[j] x) = ∏ j ∈ Finset.range f, (fB A)^[j] x := by
  obtain ⟨m, rfl⟩ : ∃ m, f = m + 1 := ⟨f - 1, by omega⟩
  rw [map_prod, Finset.prod_range_succ, Finset.prod_range_succ' _ m]
  simp only [← Function.iterate_succ_apply' (fB A), Function.iterate_zero, id]
  rw [h]

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

omit [FiniteDimensional ℚ_[p] E] in
theorem G_iter (G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p) (a4 : ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z))
    (n : ℕ) (z : BmaxPlusWithCoefficients p (OE E)) : G ((fB (OE E))^[n] z) = (coeffTensorMap (Qp p) (φB (p := p)))^[n] (G z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; exact congrArg _ (a4 z)

theorem frob (hX : EichlerShimuraIwahori.FixPhi p) {H : Subgroup (Γ p)} {f d : ℕ} {ψ : Γ p → (OE E)ˣ} {β : Qp p}
    (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hFm : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ) f (Matrix.scalar (Fin 1) β))
    {Pm Qm : Matrix (Fin 1) (Fin 1) (BmaxPlusWithCoefficients p (OE E))} (hi : Inv H (tw (-(d : ℤ)) (RankOnePeriodScalar.rOne ψ)) Pm)
    (mul_eq_pow_smul_one : Pm * Qm = tB p (OE E) ^ (2 * d) • (1 : Matrix (Fin 1) (Fin 1) (BmaxPlusWithCoefficients p (OE E))))
    (hPQ : Pm 0 0 * Qm 0 0 = tB p _ ^ (2 * d))
    (hP : ∀ h ∈ H, aB _ ((ψ h : (OE E)ˣ) : OE E) * gB _ h (Pm 0 0) = W.zB p _ (chi h) ^ d * Pm 0 0) :
    ∃ (α α' : BmaxPlusWithCoefficients p (OE E)) (k : ℕ) (e : OE E), fB _ (Pm 0 0) = Pm 0 0 * α ∧ α * α' = 1 ∧
      (fB _)^[f] α = α ∧ (e : Qp p) = (p : Qp p) ^ (k + f * d) * β ∧
      (p : BmaxPlusWithCoefficients p (OE E)) ^ k * (fB _)^[f] (Pm 0 0) = aB _ e * Pm 0 0 := by
  have hK := RankOnePeriodScalar.gal_eq H hH
  have fdK := PadicHodge.fin_fixed H hH
  have hIv := BreuilKisin.iv' p (OE E) (IntermediateField.fixedField H) (BreuilKisin.PointClosedness.ffO inferInstance) fdK
  obtain ⟨a, ha1, ha2⟩ := hIv.phi 1 (2 * d) _ Pm Qm (by rw [hK]; exact hi) mul_eq_pow_smul_one
  have hα : fB _ (Pm 0 0) = Pm 0 0 * a.val 0 0 := by
    have := congrFun (congrFun ha1 0) 0
    simpa [Matrix.mul_apply] using this
  have hαα : a.val 0 0 * a⁻¹.val 0 0 = 1 := by
    have := congrFun (congrFun a.mul_inv 0) 0
    simpa [Matrix.mul_apply] using this
  have hαf : (fB (OE E))^[f] (a.val 0 0) = a.val 0 0 :=
    FrobeniusFixedPeriods.fix_f hX (BreuilKisin.PointClosedness.ffO inferInstance) hH hR _ fun g hg =>
      (hIv.fix _ (ha2 0 0).1).2.2 g (by rw [hK]; exact hg)
  have hN := cyc_N (a.val 0 0) hR.1 hαf
  obtain ⟨e, k, hk⟩ := fs2 (integers_isCoefficientRing E) 0 (∏ j ∈ Finset.range f, (fB (OE E))^[j] (a.val 0 0))
    (by rw [pow_zero, one_mul]; exact hN) (by simp)
  rw [pow_zero, one_mul] at hk
  obtain ⟨G, a1, a2, a3, a4⟩ := FrobeniusMatrixComparison.Psi_phi (p := p) E
  have cm := FrobeniusMatrixComparison.crystallineFrobenius_comparison hX hH hR hFm (fun g => G (W.zB p _ (chi g))) (fun g => (RankOnePeriodDecomposition.isUnit_zB_chi g).map G)
    (G (Pm 0 0)) (G (tB p _)) a2 (fun g hg => by
      have := congrArg G (hP g hg)
      rw [map_mul, map_mul, map_pow] at this
      rw [← this]
      exact congrArg₂ (· * ·) (a1 _).symm (a3 g _).symm)
    (fun g hg => by rw [← a3, W.σ_t, map_mul])
    (by change algClosureTensorMap φB (G (tB p _)) = _; rw [← a4, t_phi, map_mul, map_natCast])
  rw [← G_iter G a4, iter_P _ _ hα, map_mul] at cm
  have hu : IsUnit (G (Pm 0 0)) := by
    have : IsUnit (G (Pm 0 0) * G (Qm 0 0)) := by rw [← map_mul, hPQ, map_pow]; exact a2.pow _
    exact isUnit_of_mul_isUnit_left this
  have eN : G (∏ j ∈ Finset.range f, (fB (OE E))^[j] (a.val 0 0)) =
      algebraMap (Qp p) _ ((p : Qp p) ^ (f * d) * β) := hu.mul_left_cancel (by rw [cm]; ring)
  have ee := congrArg G hk
  rw [map_mul, map_pow, map_natCast, eN, a1, ← map_natCast (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p)),
    ← map_pow, ← map_mul] at ee
  have := PadicHodge.V.nontrivial_tens (p := p) |>.1
  refine ⟨a.val 0 0, a⁻¹.val 0 0, k, e, hα, hαα, hαf, ?_, ?_⟩
  · rw [← (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p)).injective ee, pow_add]; ring
  · rw [iter_P _ _ hα]
    change _ = rB p _ (aR p _ e) * _
    rw [← hk]; ring

end
end RankOneFrobeniusIterate
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin
open scoped Matrix

namespace PeriodModule
namespace RankOnePeriodData
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

structure Setup (H : Subgroup (Γ p)) (ψ : Γ p → (OE E)ˣ) (f : ℕ) (β : Qp p) where
  d : ℕ
  Pm : Matrix (Fin 1) (Fin 1) (BmaxPlusWithCoefficients p (OE E))
  Qm : Matrix (Fin 1) (Fin 1) (BmaxPlusWithCoefficients p (OE E))
  α : BmaxPlusWithCoefficients p (OE E)
  α' : BmaxPlusWithCoefficients p (OE E)
  k : ℕ
  e : OE E
  hi : Inv H (tw (-(d : ℤ)) (RankOnePeriodScalar.rOne ψ)) Pm
  mul_eq_pow_smul_one : Pm * Qm = tB p (OE E) ^ (2 * d) • (1 : Matrix (Fin 1) (Fin 1) (BmaxPlusWithCoefficients p (OE E)))
  hPQ : Pm 0 0 * Qm 0 0 = tB p _ ^ (2 * d)
  hP : ∀ h ∈ H, aB _ ((ψ h : (OE E)ˣ) : OE E) * gB _ h (Pm 0 0) = W.zB p _ (chi h) ^ d * Pm 0 0
  hα : fB _ (Pm 0 0) = Pm 0 0 * α
  hαα : α * α' = 1
  hαf : (fB _)^[f] α = α
  he : (e : Qp p) = (p : Qp p) ^ (k + f * d) * β
  hk : (p : BmaxPlusWithCoefficients p (OE E)) ^ k * (fB _)^[f] (Pm 0 0) = aB _ e * Pm 0 0

theorem setup (hX : EichlerShimuraIwahori.FixPhi p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {H : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → (OE E)ˣ} {β : Qp p}
    {w : Γ p → ℤ} (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hB : Big H E) (hc : Crys H (chL ψ))
    (hFm : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ) f (Matrix.scalar (Fin 1) β)) (hw : ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) :
    Nonempty (Setup H ψ f β) := by
  obtain ⟨d, Pm, Qm, hi, mul_eq_pow_smul_one, hPQ, hP⟩ := RankOnePeriodScalar.per_sc hD hB hc hw
  obtain ⟨α, α', k, e, hα, hαα, hαf, he, hk⟩ := RankOneFrobeniusIterate.frob hX hH hR hFm hi mul_eq_pow_smul_one hPQ hP
  exact ⟨⟨d, Pm, Qm, α, α', k, e, hi, mul_eq_pow_smul_one, hPQ, hP, hα, hαα, hαf, he, hk⟩⟩

omit [FiniteDimensional ℚ_[p] E] in
theorem fB_iterate_tB (n : ℕ) : (fB (OE E))^[n] (tB p (OE E)) = (p : BmaxPlusWithCoefficients p (OE E)) ^ n * tB p _ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_mul]
    change _ * (mφ p _).B _ = _
    rw [t_phi, map_pow, map_natCast]; ring

variable {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ} {f : ℕ} {β : Qp p}

theorem dec_t' (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) (g : ℕ) (z : BmaxPlusWithCoefficients p (OE E))
    (hz : IsTwistedInvariantPeriod p H ψ g z) : ∃ b, (∀ h ∈ H, gB _ h b = b) ∧
      tB p _ ^ S.d * z = tB p _ ^ g * S.Pm 0 0 * b := by
  have hK := RankOnePeriodScalar.gal_eq H hH
  have hIv := BreuilKisin.iv' p (OE E) (IntermediateField.fixedField H) (BreuilKisin.PointClosedness.ffO inferInstance) (PadicHodge.fin_fixed H hH)
  obtain ⟨b, hb, e⟩ := RankOnePeriodDecomposition.dec_t S.hPQ S.hP hK hIv g z hz
  exact ⟨b, fun h hh => (hIv.fix b hb).2.2 h (by rw [hK]; exact hh), e⟩

theorem phi_f (hX : EichlerShimuraIwahori.FixPhi p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (g : ℕ)
    (z : BmaxPlusWithCoefficients p (OE E)) (hz : IsTwistedInvariantPeriod p H ψ g z) :
    (p : BmaxPlusWithCoefficients p (OE E)) ^ (S.k + f * S.d) * (fB _)^[f] z = (p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * aB _ S.e * z := by
  obtain ⟨b, hbi, eb⟩ := dec_t' S hH g z hz
  have fb := FrobeniusFixedPeriods.fix_f hX (BreuilKisin.PointClosedness.ffO inferInstance) hH hR b hbi
  have e1 := congrArg (⇑((fB (p := p) (OE E)) ^ f)) eb
  have key : ∀ x, ((fB (p := p) (OE E)) ^ f) x = (fB (p := p) (OE E))^[f] x := fun x => by rw [RingHom.coe_pow]
  simp only [map_mul, map_pow] at e1
  simp only [key, fB_iterate_tB, fb] at e1
  refine RankOnePeriodDecomposition.t_cancel S.d ?_
  calc tB p (OE E) ^ S.d * ((p : BmaxPlusWithCoefficients p (OE E)) ^ (S.k + f * S.d) * (fB _)^[f] z)
      = (p : BmaxPlusWithCoefficients p (OE E)) ^ S.k * (((p : BmaxPlusWithCoefficients p (OE E)) ^ f * tB p _) ^ S.d * (fB _)^[f] z) := by ring
    _ = (p : BmaxPlusWithCoefficients p (OE E)) ^ S.k * (((p : BmaxPlusWithCoefficients p (OE E)) ^ f * tB p _) ^ g * (fB _)^[f] (S.Pm 0 0) * b) := by
        rw [e1]
    _ = (p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * tB p _ ^ g * ((p : BmaxPlusWithCoefficients p (OE E)) ^ S.k * (fB _)^[f] (S.Pm 0 0)) * b := by
        ring
    _ = (p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * aB _ S.e * (tB p _ ^ g * S.Pm 0 0 * b) := by rw [S.hk]; ring
    _ = _ := by rw [← eb]; ring

omit [FiniteDimensional ℚ_[p] E] in
theorem iter_g {g : ℕ} (z : BmaxPlusWithCoefficients p (OE E)) (h : fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z) (n : ℕ) :
    (fB (OE E))^[n] z = (p : BmaxPlusWithCoefficients p (OE E)) ^ (n * g) * z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, h, map_pow, map_natCast]; ring

omit [FiniteDimensional ℚ_[p] E] in
theorem aB_p (n : ℕ) : aB (p := p) (OE E) ((p : OE E) ^ n) = (p : BmaxPlusWithCoefficients p (OE E)) ^ n := by
  rw [map_pow, map_natCast]

omit [FiniteDimensional ℚ_[p] E] in
theorem e_eq (S : Setup H ψ f β) (h1 : β = 1) : S.e = (p : OE E) ^ (S.k + f * S.d) := by
  apply Subtype.ext
  rw [S.he]; simp [h1]

theorem cl_b (hX : EichlerShimuraIwahori.FixPhi p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    (h1 : β = 1) (g : ℕ) (z : BmaxPlusWithCoefficients p (OE E)) (hz : IsTwistedInvariantPeriod p H ψ g z) :
    (fB (OE E))^[f] z = (p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * z := by
  have := phi_f hX S hH hR g z hz
  rw [e_eq S h1, aB_p] at this
  exact (isUnit_p_bmaxPlusWithCoefficients.pow _).mul_left_cancel (by rw [this]; ring)

theorem cl_a (hX : EichlerShimuraIwahori.FixPhi p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    (h1 : β ≠ 1) (g : ℕ) (z : BmaxPlusWithCoefficients p (OE E)) (hz : IsTwistedInvariantPeriod p H ψ g z) (hφ : fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z) :
    z = 0 := by
  have e := phi_f hX S hH hR g z hz
  rw [iter_g z hφ] at e
  have hne : S.e - (p : OE E) ^ (S.k + f * S.d) ≠ 0 := fun h => h1 (by
    have h2 : (S.e : Qp p) = ((p : OE E) ^ (S.k + f * S.d) : OE E) := congrArg Subtype.val (sub_eq_zero.1 h)
    rw [S.he] at h2
    have h3 : ((p : Qp p)) ^ (S.k + f * S.d) ≠ 0 := pow_ne_zero _ G.natCast_p_ne_zero_algClosure
    refine mul_left_cancel₀ h3 (h2.trans ?_)
    simp)
  have e2 : (p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * (aB _ (S.e - (p : OE E) ^ (S.k + f * S.d)) * z) = 0 := by
    rw [map_sub, aB_p]; linear_combination -e
  have e3 := (isUnit_p_bmaxPlusWithCoefficients.pow (f * g)).mul_right_eq_zero.1 e2
  exact (RankOnePeriodDecomposition.aB_unit hne).mul_right_eq_zero.1 e3

end
end RankOnePeriodData
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods

namespace PeriodModule
namespace ExactPeriodOrder
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem eq_zero_of_forall_embeddingProj_eq_zero {x : BmaxPlusWithCoefficients p (OE E)} (h : ∀ σ : Sg E, pI σ x = 0) : x = 0 := by
  have : io (integers_isCoefficientRing E) x = io (integers_isCoefficientRing E) 0 := G.deRhamProj_ext fun σ => by
    rw [map_zero, map_zero]; exact h σ
  exact bmaxToDeRham_injective (integers_isCoefficientRing E) this

theorem red_B {x : BmaxPlusWithCoefficients p (OE E)} {n : ℕ} (h : x ^ n = 0) : x = 0 :=
  eq_zero_of_forall_embeddingProj_eq_zero fun σ => eq_zero_of_pow_eq_zero (by rw [← map_pow, h, map_zero])

omit [FiniteDimensional ℚ_[p] E] in
theorem deRham_t_ne_zero₂ : W.tD p ≠ 0 := tBdRPlus_associated_xi.ne_zero_iff.2 G.xB_ne_zero

theorem dvd_iff (σ : Sg E) (K : ℕ) (x : BmaxPlusWithCoefficients p (OE E)) :
    xiD p (OE E) ^ K ∣ xD (AlgHom.id ℤ_[p] (OE E)) (eS E σ) * iota p _ x ↔ W.tD p ^ K ∣ pI σ x := by
  rw [show xD (AlgHom.id ℤ_[p] (OE E)) (eS E σ) = eS E σ from Mor.D_id (mx (AlgHom.id ℤ_[p] (OE E)))
    (fun _ => rfl) (fun _ => rfl) _ _, ← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)]
  have ha : Associated (W.tD p ^ K) (G.xiBdRPlus p ^ K) := tBdRPlus_associated_xi.pow_pow
  rw [ha.dvd_iff_dvd_left]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨G.piD σ c, ?_⟩
    have := congrArg (G.piD σ) hc
    rw [map_mul, G.deRhamProj_embeddingIdempotent, if_pos rfl, one_mul, map_mul, map_pow, G.deRhamProj_xi] at this
    exact this
  · rintro ⟨c, hc⟩
    refine ⟨eS E σ * jD p _ c, G.deRhamProj_ext fun τ => ?_⟩
    simp only [map_mul, map_pow, G.deRhamProj_embeddingIdempotent, G.deRhamProj_xi, G.deRhamProj_inclusion]
    split_ifs with h
    · subst h; rw [one_mul, one_mul]; exact hc
    · ring

theorem ord_exact {R : Type} [CommRing R] [IsDomain R] {π y v : R} (hπ : π ≠ 0) (hπu : ¬ IsUnit π)
    (hv : IsUnit v) {d a : ℕ} (h : π ^ d * y = π ^ a * v) : d ≤ a ∧ π ^ (a - d) ∣ y ∧ ¬ π ^ (a - d + 1) ∣ y := by
  by_cases hda : d ≤ a
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hda
    have hy : y = π ^ m * v := mul_left_cancel₀ (pow_ne_zero d hπ) (by rw [h]; ring)
    refine ⟨hda, ⟨v, by rw [hy, Nat.add_sub_cancel_left]⟩, fun ⟨c, hc⟩ => hπu ?_⟩
    rw [Nat.add_sub_cancel_left, hy, pow_succ, mul_assoc] at hc
    have := mul_left_cancel₀ (pow_ne_zero m hπ) hc
    exact isUnit_of_dvd_unit (Dvd.intro _ this.symm) hv
  · exfalso
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (not_le.1 hda)
    have : π ^ (m + 1) * y = v := mul_left_cancel₀ (pow_ne_zero a hπ) (by rw [← h, hm]; ring)
    exact hπu (isUnit_of_dvd_unit (Dvd.intro (π ^ m * y) (by rw [← this]; ring)) hv)

end
end ExactPeriodOrder
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin
open scoped Matrix

namespace PeriodModule
namespace RankOneEigenperiod
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
  {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ} {f : ℕ} {β : Qp p}

open RankOnePeriodData

theorem eq_zero_of_period_mul_eq_zero (S : Setup H ψ f β) {y : BmaxPlusWithCoefficients p (OE E)} (h : S.Pm 0 0 * y = 0) : y = 0 :=
  RankOnePeriodDecomposition.eq_zero_of_t_pow_mul_eq_zero₂ (2 * S.d) y (by rw [← S.hPQ, mul_comm (S.Pm 0 0), mul_assoc, h, mul_zero])

theorem b_phi (S : Setup H ψ f β) (g : ℕ) (z b : BmaxPlusWithCoefficients p (OE E)) (hφ : fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z)
    (hb : tB p _ ^ S.d * z = tB p _ ^ g * S.Pm 0 0 * b) : fB _ b = (p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * S.α' * b := by
  have e := congrArg (fB (p := p) (OE E)) hb
  simp only [map_mul, map_pow] at e
  change (mφ p _).B (tB p _) ^ S.d * fB _ z = (mφ p _).B (tB p _) ^ g * fB _ (S.Pm 0 0) * fB _ b at e
  rw [t_phi, hφ, S.hα] at e
  have e2 : (p : BmaxPlusWithCoefficients p (OE E)) ^ g * (tB p _ ^ g * (S.Pm 0 0 * ((p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * b - S.α * fB _ b))) = 0 := by
    linear_combination e - (p : BmaxPlusWithCoefficients p (OE E)) ^ g * (p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * hb
  have e3 := eq_zero_of_period_mul_eq_zero S (RankOnePeriodDecomposition.eq_zero_of_t_pow_mul_eq_zero₂ g _ ((isUnit_p_bmaxPlusWithCoefficients.pow g).mul_right_eq_zero.1 e2))
  linear_combination -(fB _ b) * S.hαα - S.α' * e3

omit [FiniteDimensional ℚ_[p] E] in
theorem b_iter (S : Setup H ψ f β) (b : BmaxPlusWithCoefficients p (OE E)) (h : fB _ b = (p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * S.α' * b) (j : ℕ) :
    (fB (OE E))^[j] b = ((p : BmaxPlusWithCoefficients p (OE E)) ^ S.d) ^ j * (∏ i ∈ Finset.range j, (fB (OE E))^[i] S.α') * b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_mul, map_pow, map_prod, h, Finset.prod_range_succ' _ j]
    simp only [← Function.iterate_succ_apply' (fB (OE E)), Function.iterate_zero, id, map_pow, map_natCast]
    ring

omit [FiniteDimensional ℚ_[p] E] in
theorem a'_unit (S : Setup H ψ f β) (i : ℕ) : IsUnit ((fB (OE E))^[i] S.α') := by
  induction i with
  | zero => exact ⟨⟨S.α', S.α, by rw [mul_comm]; exact S.hαα, S.hαα⟩, rfl⟩
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.map _

theorem unit_or (S : Setup H ψ f β) (hf : 0 < f) (b : BmaxPlusWithCoefficients p (OE E))
    (h : fB _ b = (p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * S.α' * b) (hbf : (fB (OE E))^[f] b = b) : IsUnit b ∨ b ^ f = 0 := by
  have hN := RankOneFrobeniusIterate.cyc_N b hf hbf
  obtain ⟨e, m, hm⟩ := fs2 (integers_isCoefficientRing E) 0 (∏ j ∈ Finset.range f, (fB (OE E))^[j] b)
    (by rw [pow_zero, one_mul]; exact hN) (by simp)
  rw [pow_zero, one_mul] at hm
  have hV : IsUnit (∏ j ∈ Finset.range f, (((p : BmaxPlusWithCoefficients p (OE E)) ^ S.d) ^ j *
      ∏ i ∈ Finset.range j, (fB (OE E))^[i] S.α')) :=
    IsUnit.prod_iff.2 fun j _ => ((isUnit_p_bmaxPlusWithCoefficients.pow _).pow _).mul (IsUnit.prod_iff.2 fun i _ => a'_unit S i)
  have eN : ∏ j ∈ Finset.range f, (fB (OE E))^[j] b = (∏ j ∈ Finset.range f, (((p : BmaxPlusWithCoefficients p (OE E)) ^ S.d) ^ j *
      ∏ i ∈ Finset.range j, (fB (OE E))^[i] S.α')) * b ^ f := by
    rw [Finset.prod_congr rfl fun j _ => b_iter S b h j, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
  rw [eN] at hm
  by_cases he : e = 0
  · right
    rw [he, map_zero, map_zero] at hm
    exact hV.mul_right_eq_zero.1 ((isUnit_p_bmaxPlusWithCoefficients.pow m).mul_right_eq_zero.1 hm)
  · left
    have hu : IsUnit ((p : BmaxPlusWithCoefficients p (OE E)) ^ m * ((∏ j ∈ Finset.range f, (((p : BmaxPlusWithCoefficients p (OE E)) ^ S.d) ^ j *
        ∏ i ∈ Finset.range j, (fB (OE E))^[i] S.α')) * b ^ f)) := by
      rw [hm]; exact RankOnePeriodDecomposition.aB_unit he
    have hbf' : IsUnit (b ^ f) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu)
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
    rw [pow_succ] at hbf'
    exact isUnit_of_mul_isUnit_right hbf'

theorem eig_b (hX : EichlerShimuraIwahori.FixPhi p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (g : ℕ)
    (z : BmaxPlusWithCoefficients p (OE E)) (hz : IsTwistedInvariantPeriod p H ψ g z) (hφ : fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z) (hz0 : z ≠ 0) :
    ∃ b, IsUnit b ∧ tB p _ ^ S.d * z = tB p _ ^ g * S.Pm 0 0 * b ∧
      fB _ b = (p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * S.α' * b := by
  obtain ⟨b, hbi, hb⟩ := dec_t' S hH g z hz
  have fb := FrobeniusFixedPeriods.fix_f hX (BreuilKisin.PointClosedness.ffO inferInstance) hH hR b hbi
  have h := b_phi S g z b hφ hb
  refine ⟨b, (unit_or S hR.1 b h fb).resolve_right fun h0 => hz0 (ExactPeriodOrder.red_B (n := f) ?_), hb, h⟩
  refine RankOnePeriodDecomposition.eq_zero_of_t_pow_mul_eq_zero₂ (S.d * f) _ ?_
  rw [pow_mul, ← mul_pow, hb, mul_pow, h0, mul_zero]

theorem cl_c (hX : EichlerShimuraIwahori.FixPhi p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (g : ℕ)
    (z z' : BmaxPlusWithCoefficients p (OE E)) (hz : IsTwistedInvariantPeriod p H ψ g z) (hz' : IsTwistedInvariantPeriod p H ψ g z')
    (hφ : fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z) (hφ' : fB _ z' = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z') :
    ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ aB _ a * z = aB _ b * z' := by
  by_cases hz0 : z = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hz0, map_zero]; ring⟩
  obtain ⟨b, hu, hb, h⟩ := eig_b hX S hH hR g z hz hφ hz0
  obtain ⟨b', hbi', hb'⟩ := dec_t' S hH g z' hz'
  have h' := b_phi S g z' b' hφ' hb'
  set r := b' * ((hu.unit⁻¹ : (BmaxPlusWithCoefficients p (OE E))ˣ) : BmaxPlusWithCoefficients p (OE E)) with hr
  have rb : r * b = b' := by rw [hr, mul_assoc, hu.val_inv_mul, mul_one]
  have hα' : IsUnit S.α' := RankOneEigenperiod.a'_unit S 0
  have fr : fB _ r = (p : BmaxPlusWithCoefficients p (OE E)) ^ 0 * r := by
    rw [pow_zero, one_mul]
    have e := congrArg (fB (p := p) (OE E)) rb
    rw [map_mul, h, h', ← rb] at e
    exact (((isUnit_p_bmaxPlusWithCoefficients.pow S.d).mul hα').mul hu).mul_right_cancel (by linear_combination e)
  obtain ⟨e, m, hm⟩ := fs2 (integers_isCoefficientRing E) 0 r fr (by simp)
  rw [pow_zero, one_mul] at hm
  refine ⟨e, (p : OE E) ^ m, Or.inr (pow_ne_zero _ (fun h0 => G.natCast_p_ne_zero_algClosure (congrArg Subtype.val h0))), ?_⟩
  refine RankOnePeriodDecomposition.t_cancel S.d ?_
  rw [map_pow, map_natCast]
  change tB p (OE E) ^ S.d * (rB p _ (aR p _ e) * z) = _
  calc tB p (OE E) ^ S.d * (rB p _ (aR p _ e) * z) = tB p _ ^ g * S.Pm 0 0 * (rB p _ (aR p _ e) * b) := by
        rw [mul_left_comm, hb]; ring
    _ = tB p _ ^ g * S.Pm 0 0 * ((p : BmaxPlusWithCoefficients p (OE E)) ^ m * b') := by rw [← hm, ← rb]; ring
    _ = (p : BmaxPlusWithCoefficients p (OE E)) ^ m * (tB p _ ^ g * S.Pm 0 0 * b') := by ring
    _ = _ := by rw [← hb']; ring

end
end RankOneEigenperiod
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods
open scoped Matrix

namespace PeriodModule
namespace RankOnePeriodOrder
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
  {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ} {f : ℕ} {β : Qp p}

open RankOnePeriodData

omit [FiniteDimensional ℚ_[p] E] in
theorem inducedEmbedding_eq_of_compatible {δ : Γ p} {σ : Sg E} (h : Cmp δ σ) : sgI E δ = σ := AlgHom.ext fun a => (h a).symm

theorem not_isUnit_tD : ¬ IsUnit (W.tD p) := fun h => G.prime_xB.not_isUnit (tBdRPlus_associated_xi.isUnit_iff.1 h)

omit [FiniteDimensional ℚ_[p] E] in
theorem inv_h2 (S : Setup H ψ f β) (g : Γ p) (hg : g ∈ H) :
    (RankOnePeriodScalar.rOne ψ g).val.map (aB (OE E)) * S.Pm.map (gB (OE E) g) = W.zB p (OE E) (chi g) ^ S.d • S.Pm := by
  have e := S.hi g hg
  rw [BreuilKisin.CoefficientPeriodRings.tw_val, Matrix.smul_mul] at e
  conv_rhs => rw [← e]
  rw [smul_smul, mul_comm, RankOnePeriodScalar.zB_cyclotomic_zpow_neg_mul_pow, one_smul]

theorem exists_unit_proj_period_eq_t_pow_mul (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (S : Setup H ψ f β) {w : Γ p → ℤ} (hc : Crys H (chL ψ))
    (hw : ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) (δ : Γ p) :
    ∃ (L : ℕ) (x : BdRPlus p), IsUnit x ∧ (L : ℤ) - S.d = w δ ∧ pI (sgI E δ) (S.Pm 0 0) = W.tD p ^ L * x := by
  have hρ : IsRepL H (toL (RankOnePeriodScalar.rOne ψ)) := by rw [RankOnePeriodScalar.toQpBarRep_rankOne_eq_character]; exact hc.1
  obtain ⟨lam, h1, h2, h3, h4⟩ := shapeE hρ δ (isUnit_one (M := BmaxPlusWithCoefficients p (OE E))) (c := 2 * S.d) (d := S.d)
    (by rw [one_mul]; exact S.mul_eq_pow_smul_one) (inv_h2 S)
  have ht := (RankOnePeriodScalar.sl_chr hD hc hw).2.2 δ
  rw [← RankOnePeriodScalar.toQpBarRep_rankOne_eq_character] at ht
  have e := PadicHodge.W.hasHodgeTateWeights_unique h1 ht
  simp only [Fin.univ_val_map, List.ofFn_succ, List.ofFn_zero] at e
  obtain ⟨x, hx⟩ := h3 (lam 0) (fun l => by fin_cases l; exact le_rfl) 0 0
  obtain ⟨y, hy⟩ := h4 (2 * S.d - lam 0) (fun l => by fin_cases l; have := h2 0; simp; omega) 0 0
  have hxy : W.tD p ^ (2 * S.d) * (x * y) = W.tD p ^ (2 * S.d) * 1 := by
    have e2 := congrArg (pI (sgI E δ)) S.hPQ
    rw [map_mul, map_pow, pI_tB, hx, hy] at e2
    have hs : W.tD p ^ (2 * S.d) = W.tD p ^ lam 0 * W.tD p ^ (2 * S.d - lam 0) := by
      rw [← pow_add]; congr 1; have := h2 0; omega
    rw [mul_one]
    conv_rhs => rw [← e2]
    rw [hs]; ring
  have := mul_left_cancel₀ (pow_ne_zero _ ExactPeriodOrder.deRham_t_ne_zero₂) hxy
  refine ⟨lam 0, x, ⟨⟨x, y, this, by rw [mul_comm]; exact this⟩, rfl⟩, ?_, hx⟩
  simpa using e

theorem cl_d (hX : EichlerShimuraIwahori.FixPhi p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p)))
    (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) {w : Γ p → ℤ} (hc : Crys H (chL ψ)) (hw : ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) (g : ℕ)
    (z : BmaxPlusWithCoefficients p (OE E)) (hz0 : z ≠ 0) (hz : IsTwistedInvariantPeriod p H ψ g z) (hφ : fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z)
    (δ : Γ p) (σ : Sg E) (hδσ : Cmp δ σ) :
    0 ≤ (g : ℤ) + w δ ∧ xiD p (OE E) ^ ((g : ℤ) + w δ).toNat ∣ xD (AlgHom.id ℤ_[p] (OE E)) (eS E σ) * iota p _ z ∧
      ¬ xiD p (OE E) ^ (((g : ℤ) + w δ).toNat + 1) ∣ xD (AlgHom.id ℤ_[p] (OE E)) (eS E σ) * iota p _ z := by
  obtain ⟨b, hu, hb, -⟩ := RankOneEigenperiod.eig_b hX S hH hR g z hz hφ hz0
  obtain ⟨L, x, hx, hL, hP⟩ := exists_unit_proj_period_eq_t_pow_mul hD S hc hw δ
  have e := congrArg (pI (sgI E δ)) hb
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, pI_tB, hP] at e
  have e2 : W.tD p ^ S.d * pI (sgI E δ) z = W.tD p ^ (g + L) * (x * pI (sgI E δ) b) := by rw [e]; ring
  obtain ⟨h1, h2, h3⟩ := ExactPeriodOrder.ord_exact ExactPeriodOrder.deRham_t_ne_zero₂ not_isUnit_tD (hx.mul (hu.map _)) e2
  have hn : ((g : ℤ) + w δ).toNat = g + L - S.d := by omega
  rw [← inducedEmbedding_eq_of_compatible hδσ, ExactPeriodOrder.dvd_iff, ExactPeriodOrder.dvd_iff, hn]
  exact ⟨by omega, h2, h3⟩

end
end RankOnePeriodOrder
end PeriodModule
end
section

open PadicHodge BreuilKisin
open scoped Matrix

namespace PeriodModule
namespace CharacterMatrixEntry
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ}

theorem char_matrix_apply_zero_zero (g : Γ p) : (chL ψ g).val 0 0 = (((ψ g : (OE E)ˣ) : OE E) : Qp p) := by
  simp [chL, dgL]

theorem r1_val (g : Γ p) : (RankOnePeriodScalar.rOne ψ g).val = Matrix.diagonal fun _ => ((ψ g : (OE E)ˣ) : OE E) := by
  ext i j; fin_cases i; fin_cases j; simp [RankOnePeriodScalar.rOne, Matrix.GeneralLinearGroup.scalar]

theorem character_val_mul (hc : IsRepL H (chL ψ)) {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) :
    ((ψ (a * b) : (OE E)ˣ) : OE E) = ψ a * ψ b := by
  apply Subtype.ext
  have := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (hc.2.1 a ha b hb)
  simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    char_matrix_apply_zero_zero] at this
  simpa using this

theorem one_eq (hc : IsRepL H (chL ψ)) : ((ψ 1 : (OE E)ˣ) : OE E) = 1 := by
  have h := character_val_mul hc H.one_mem H.one_mem
  rw [mul_one] at h
  have hu := (ψ 1).isUnit
  exact hu.mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem inv_eq (hc : IsRepL H (chL ψ)) {a : Γ p} (ha : a ∈ H) :
    ((ψ a⁻¹ : (OE E)ˣ) : OE E) * ψ a = 1 := by
  rw [← character_val_mul hc (H.inv_mem ha) ha, inv_mul_cancel, one_eq hc]

theorem norm_le (g : Γ p) : ‖(((ψ g : (OE E)ˣ) : OE E) : Qp p)‖ ≤ 1 := (ψ g : OE E).2.2

theorem p_pos (k : ℕ) : 0 < ‖(p : Qp p)‖ ^ k := pow_pos (norm_pos_iff.2 G.natCast_p_ne_zero_algClosure) k

def characterCongruenceSubgroup₃ (hc : IsRepL H (chL ψ)) (k : ℕ) : Subgroup (Γ p) where
  carrier := {g | g ∈ H ∧ ‖(((ψ g : (OE E)ˣ) : OE E) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ k}
  one_mem' := ⟨H.one_mem, by rw [one_eq hc]; simp [(p_pos (p := p) k).le]⟩
  mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, by
    rw [character_val_mul hc ha.1 hb.1]
    have e : (((ψ a : (OE E)ˣ) : OE E) * ψ b : OE E) - (1 : Qp p) =
        (((ψ a : (OE E)ˣ) : OE E) : Qp p) * ((((ψ b : (OE E)ˣ) : OE E) : Qp p) - 1) +
          ((((ψ a : (OE E)ˣ) : OE E) : Qp p) - 1) := by push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ha.2)
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le a)).trans hb.2⟩
  inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, by
    have e' := congrArg Subtype.val (inv_eq hc ha.1)
    push_cast at e'
    have e : (((ψ a⁻¹ : (OE E)ˣ) : OE E) : Qp p) - 1 =
        -((((ψ a⁻¹ : (OE E)ˣ) : OE E) : Qp p) * ((((ψ a : (OE E)ˣ) : OE E) : Qp p) - 1)) := by
      linear_combination e'
    rw [e, norm_neg, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le _)).trans ha.2⟩

theorem isOpen_characterCongruenceSubgroup (hc : IsRepL H (chL ψ)) (k : ℕ) : IsOpen ((characterCongruenceSubgroup₃ hc k : Subgroup (Γ p)) : Set (Γ p)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.inter_mem (hc.1.mem_nhds H.one_mem) ?_)
  have h0 : Continuous fun M : Matrix (Fin 1) (Fin 1) (Qp p) => M 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  have hF : ContinuousAt (fun g => (chL ψ g).val 0 0) 1 :=
    h0.continuousAt.comp (f := fun g => (chL ψ g).val) (hc.2.2.continuousAt (hc.1.mem_nhds H.one_mem))
  have := hF.preimage_mem_nhds (Metric.closedBall_mem_nhds _ (p_pos (p := p) k))
  refine Filter.mem_of_superset this fun g hg => ?_
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, char_matrix_apply_zero_zero, one_eq hc] at hg
  simp only [OneMemClass.coe_one] at hg
  exact hg

theorem dvd_of (k : ℕ) (x : OE E) (h : ‖(x : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k) : (p : OE E) ^ k ∣ x := by
  have hp : (p : Qp p) ^ k ≠ 0 := pow_ne_zero _ G.natCast_p_ne_zero_algClosure
  have hm : (p : Qp p) ∈ E := by
    have := E.algebraMap_mem (p : ℚ_[p]); simpa using this
  refine ⟨⟨(x : Qp p) / (p : Qp p) ^ k, E.div_mem x.2.1 (pow_mem hm k), ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div, norm_pow, div_le_one (p_pos k), ← norm_pow]; rwa [norm_pow]
  · change (x : Qp p) = ((p : OE E) ^ k : OE E) * ((x : Qp p) / (p : Qp p) ^ k)
    push_cast; field_simp

theorem isContinuousRep_rankOne (hc : IsRepL H (chL ψ)) : Rp H (fun h => (RankOnePeriodScalar.rOne ψ h).val) where
  op := hc.1
  one := by rw [r1_val, one_eq hc]; exact Matrix.diagonal_one
  mul := fun a ha b hb => by rw [r1_val, r1_val, r1_val, character_val_mul hc ha hb, Matrix.diagonal_mul_diagonal]
  cts := fun k => ⟨characterCongruenceSubgroup₃ hc k, isOpen_characterCongruenceSubgroup hc k, fun g hg _ i j => by
    fin_cases i; fin_cases j
    simp only [r1_val, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    refine dvd_of k _ ?_
    simpa using hg.2⟩

end
end CharacterMatrixEntry
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace DiagonalRepCongruence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem diagonalCharacters_val {m : ℕ} (χ : Fin m → Γ p → (OE E)ˣ) (g : Γ p) :
    (dgG χ g).val = Matrix.diagonal fun l => ((χ l g : (OE E)ˣ) : OE E) := rfl

theorem p_dvd_diagonalCharacters_sub_one {m : ℕ} {H : Subgroup (Γ p)} {χ : Fin m → Γ p → (OE E)ˣ}
    (hc : ∀ h ∈ H, ∀ l : Fin m, (p : OE E) ∣ ((χ l h : (OE E)ˣ) : OE E) - 1) :
    ∀ h ∈ H, ∀ a b, (p : OE E) ∣ ((dgG χ h).val - 1) a b := by
  intro h hh a b
  by_cases hab : a = b
  · subst hab; simpa [diagonalCharacters_val] using hc h hh a
  · simp [diagonalCharacters_val, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

end
end DiagonalRepCongruence
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace DiagonalDeRhamWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem dbs_diagonal_characters (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (δ : Γ p) : ∀ (m : ℕ) (χ : Fin m → Γ p → (Qp p)ˣ) (w : Fin m → ℤ),
    (∀ l, PhiModuleTheory.T.DBs (dgL fun _ : Fin 1 => χ l) δ ![w l]) → PhiModuleTheory.T.DBs (dgL χ) δ w
  | 0, _, _, _ => ⟨⊤, 1, isOpen_univ, fun _ _ => Matrix.ext fun i => Fin.elim0 i⟩
  | m + 1, χ, w, h => by
    have hb : ∀ g ∈ (⊤ : Subgroup (Γ p)), (dgL χ g).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (dgL (fun l => χ (Fin.castSucc l)) g).val 0 0 (dgL (fun _ : Fin 1 => χ (Fin.last m)) g).val) := by
      intro g _
      simp only [dgL]
      rw [Matrix.fromBlocks_diagonal, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
      congr 1; funext l
      refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · simp; rfl
      · fin_cases i; simp; rfl
    have := hD.sum m 1 ⊤ (dgL χ) _ _ δ (fun l => w (Fin.castSucc l)) ![w (Fin.last m)] isOpen_univ hb
      (dbs_diagonal_characters hD δ m _ _ fun l => h _) (h _)
    convert this using 1
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp; rfl
    · fin_cases i; simp; rfl

end
end DiagonalDeRhamWeights
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace DiagonalRepCompatibleEmbedding
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem toQpBarRep_diagonalCharacters {m : ℕ} (χ : Fin m → Γ p → (OE E)ˣ) :
    toL (dgG χ) = dgL fun l g => Units.map (OE E).val.toMonoidHom (χ l g) := by
  funext g; apply Units.ext; ext a b
  by_cases hab : a = b
  · subst hab; simp [toL, dgG, dgL]
  · simp [toL, dgG, dgL, Matrix.diagonal_apply_ne _ hab]

theorem cmp_ex (σ : Sg E) : ∃ δ : Γ p, Cmp δ σ := by
  let τ : Γ p := AlgEquiv.ofBijective (σ.liftNormal (Qp p)) (AlgHom.normal_bijective _ _ _ _)
  refine ⟨τ⁻¹, fun a => ?_⟩
  rw [inv_inv]
  exact (σ.liftNormal_commutes (Qp p) a).symm

end
end DiagonalRepCompatibleEmbedding

theorem genB (p : ℕ) [Fact p.Prime] (hG : DiagonalPointGenericity p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) : DiagonalPointIsBasePoint p := by
  intro E _ H m g f IsB kB IsA lo hi χ α η wt ew hB hH hRD hχ hη hd hα hc hchi hmono hA hbox hz hkB hew
  have k1 : ∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (kB i σ : ℤ) ≤ g + partialWeightSum (wt δ) i - ew i δ := by
    intro i δ σ a b hδ
    by_cases hb : IsB σ
    · exact (hkB i δ σ a b hδ hb).le
    · rw [hz i σ hb]; have := hew i δ a b; push_cast; linarith
  have G1 := hG E H m g f χ α η wt ew kB hB hH hRD hχ hη hd hα k1 hew
  have hDR : DeR H (toL (dgG χ)) := by
    rw [DiagonalRepCompatibleEmbedding.toQpBarRep_diagonalCharacters]
    exact ((PadicHodge.local_admissibility_laws p).diag m H _ hH).2.1.2 fun l => (PadicHodge.local_admissibility_laws p).cris_dR 1 H _ (hχ l).2.1
  have hDB : ∀ δ, PhiModuleTheory.T.DBs (toL (dgG χ)) δ (wt δ) := by
    intro δ
    rw [DiagonalRepCompatibleEmbedding.toQpBarRep_diagonalCharacters]
    exact DiagonalDeRhamWeights.dbs_diagonal_characters hD δ m _ (wt δ) fun l => (hχ l).2.2.2 δ
  refine ⟨hDR, DiagonalRepCongruence.p_dvd_diagonalCharacters_sub_one hc, hchi, hDB, fun i δ => (hη i).2.2 δ, hmono, hA,
    fun δ hδ => ⟨hDR.1, wt δ, hbox δ hδ, hDB δ⟩, hz, hkB,
    fun i a b => (G1.1 i a b).1, ?_, fun i a b => (G1.1 i a b).2.2.1, fun i a b => (G1.1 i a b).2.1, G1.2⟩
  intro i σ a b hb
  obtain ⟨δ, hδ⟩ := DiagonalRepCompatibleEmbedding.cmp_ex σ
  exact (G1.1 i a b).2.2.2 δ σ hδ ((hmono δ σ hδ).1 hb) (hkB i δ σ a b hδ hb)

end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule.DualWedgeMap
noncomputable section

theorem cm_eps {R : Type} [CommRing R] (I : Ideal R) (f : R →+* R) (hf) (e : R) (he : ∀ x, e * f x = e * x)
    (z : AdicCompletion I R) : algebraMap R _ e * compMap I I f hf z = algebraMap R _ e * z := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [map_mul, map_mul, evalₐ_compMap, compLev, RingHom.comp_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((AdicCompletion.evalₐ I n).toRingHom z)
  rw [← hy]
  erw [← hy]
  simp [AdicCompletion.algebraMap_apply, ← map_mul, he]

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] (s : A →ₐ[ℤ_[p]] A) (e : A)
  (he : ∀ a, e * s a = e * a)
include he

theorem R_eps (r : AinfWithCoefficients p A) : aR p A e * (mx s).R r = aR p A e * r := by
  have h1 : ∀ t : A ⊗[ℤ_[p]] Ainf p, algebraMap A _ e * (Algebra.TensorProduct.map s (AlgHom.id ℤ_[p] (Ainf p))) t
      = algebraMap A _ e * t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.algebraMap_apply, he]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  exact cm_eps _ _ _ _ h1 r

theorem P_eps (y : RP p A) : algebraMap (AinfWithCoefficients p A) (RP p A) (aR p A e) * (mx s).P y =
    algebraMap (AinfWithCoefficients p A) (RP p A) (aR p A e) * y := by
  obtain ⟨⟨r, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers (p : AinfWithCoefficients p A)) y
  obtain ⟨n, hn⟩ := t.2
  have hR : (mx s).R t = t := by rw [← hn]; simp
  have hu := IsLocalization.map_units (RP p A) t
  refine hu.mul_left_injective ?_
  simp only at ht ⊢
  rw [mul_assoc, mul_assoc, ht, ← hR, ← Mor.P_alg, ← map_mul, ht, Mor.P_alg, ← map_mul, ← map_mul,
    R_eps s e he]

theorem M_eps (z : AmaxWithCoefficients p A) : algebraMap (AinfWithCoefficients p A) (AmaxWithCoefficients p A) (aR p A e) * (mx s).M z =
    algebraMap (AinfWithCoefficients p A) (AmaxWithCoefficients p A) (aR p A e) * z := by
  have h1 : ∀ y : M0 p A, algebraMap (AinfWithCoefficients p A) (M0 p A) (aR p A e) * ((mx s).P.restrict _ _ (mx s).P_mem) y =
      algebraMap (AinfWithCoefficients p A) (M0 p A) (aR p A e) * y := fun y => Subtype.ext (P_eps s e he y.1)
  exact cm_eps _ _ _ _ h1 z

theorem B_eps (x : BmaxPlusWithCoefficients p A) : BreuilKisin.aB A e * (mx s).B x = BreuilKisin.aB A e * x := by
  obtain ⟨⟨r, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers (p : AmaxWithCoefficients p A)) x
  obtain ⟨n, hn⟩ := t.2
  have hM : (mx s).M t = t := by rw [← hn]; simp
  have hu := IsLocalization.map_units (BmaxPlusWithCoefficients p A) t
  have ha : BreuilKisin.aB A e = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) (algebraMap (AinfWithCoefficients p A) (AmaxWithCoefficients p A) (aR p A e)) := rfl
  refine hu.mul_left_injective ?_
  simp only at ht ⊢
  rw [ha, mul_assoc, mul_assoc, ht, ← hM, ← Mor.B_alg, ← map_mul, ht, Mor.B_alg, ← map_mul, ← map_mul,
    M_eps s e he]

end

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem eps_red (x : BmaxPlusWithCoefficients p (IntegralDualNumber E)) : BreuilKisin.aB (IntegralDualNumber E) DualNumber.eps * (mx (inE E)).B ((mx (prE E)).B x) =
    BreuilKisin.aB (IntegralDualNumber E) DualNumber.eps * x := by
  rw [mx_B_mx_B_eq_comp]
  refine B_eps _ _ (fun a => ?_) x
  ext <;> simp

section bc
variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] (y : A →ₐ[ℤ_[p]] A')

theorem baseChange_coeff_eq (a : A) : (mx y).B (BreuilKisin.aB A a) = BreuilKisin.aB A' (y a) := by
  simp [BreuilKisin.aB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mx]

theorem baseChange_padicInt_eq (c : ℤ_[p]) : (mx y).B (PadicHodge.W.zB p A c) = PadicHodge.W.zB p A' c := by
  simp [PadicHodge.W.zB, Mor.morphism_map_toBmax, Mor.morphism_map_ainf, mx]

variable {ι : Type}

theorem frobenius_baseChangePeriodVector (g : ℕ) (x : ι → BmaxPlusWithCoefficients p A) (h : ∀ i, BreuilKisin.fB A (x i) = (p : BmaxPlusWithCoefficients p A) ^ g * x i) (i : ι) :
    BreuilKisin.fB A' (baseChangePeriodVector y x i) = (p : BmaxPlusWithCoefficients p A') ^ g * baseChangePeriodVector y x i := by
  simp only [baseChangePeriodVector, BreuilKisin.fB]
  rw [← coeffMap_frobenius_comm, h i, map_mul, map_pow, map_natCast]

variable [Fintype ι] in
theorem galois_baseChangePeriodVector (H : Subgroup (Γ p)) (g : ℕ) (V : Γ p → Matrix ι ι A) (V' : Γ p → Matrix ι ι A')
    (hV : ∀ h ∈ H, (V h).map y = V' h) (x : ι → BmaxPlusWithCoefficients p A)
    (hx : ∀ h ∈ H, (V h).map (BreuilKisin.aB A) *ᵥ (fun i => BreuilKisin.gB A h (x i)) = (PadicHodge.W.zB p A (chi h) ^ g) • x) :
    ∀ h ∈ H, (V' h).map (BreuilKisin.aB A') *ᵥ (fun i => BreuilKisin.gB A' h (baseChangePeriodVector y x i)) = (PadicHodge.W.zB p A' (chi h) ^ g) • baseChangePeriodVector y x := by
  intro h hh
  funext i
  have := congrArg (fun v => (mx y).B (v i)) (hx h hh)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    map_pow, baseChange_coeff_eq, baseChange_padicInt_eq] at this
  rw [← hV h hh]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, baseChangePeriodVector, BreuilKisin.gB]
  rw [← this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeffMap_galois_comm]

end bc

theorem aB_unit (b : OE E) (hb : b ≠ 0) : IsUnit (BreuilKisin.aB (p := p) (OE E) b) := by
  have hb' : (b : Qp p) ≠ 0 := fun h => hb (Subtype.ext h)
  have h0 : 0 < ‖(b : Qp p)‖ := norm_pos_iff.2 hb'
  have hp : ‖(p : Qp p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one h0 hp
  have hc : (p : Qp p) ^ N / b ∈ OE E := by
    refine ⟨div_mem (pow_mem (natCast_mem E p) N) b.2.1, ?_⟩
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ hN.le (norm_nonneg _)
  have e : b * ⟨_, hc⟩ = (p : OE E) ^ N := Subtype.ext (by
    change (b : Qp p) * ((p : Qp p) ^ N / b) = ((p : OE E) : Qp p) ^ N
    rw [mul_div_cancel₀ _ hb']
    simp)
  have hu : IsUnit (BreuilKisin.aB (p := p) (OE E) ((p : OE E) ^ N)) := by
    rw [map_pow, map_natCast]; exact isUnit_p_bmaxPlus.pow N
  rw [← e, map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem cmp_mapL {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (i : ℕ)
    (M : Matrix (Fin m) (Fin m) R) : cmp i (M.map f) = (cmp i M).map f := by
  ext s u
  simp only [cmp, Matrix.map_apply, RingHom.map_det]
  rfl

theorem exteriorPowerTwist_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (i : ℕ)
    (ρ : Γ p → Matrix (Fin m) (Fin m) R) (η : Γ p → Rˣ) (g : Γ p) :
    (twistedExteriorPower₂ i ρ η g).map f = twistedExteriorPower₂ i (fun g => (ρ g).map f) (fun g => Units.map (f : R →* S) (η g)) g := by
  ext s u
  simp [twistedExteriorPower₂, cmp_mapL]

end PeriodModule.DualWedgeMap
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule.DualNumberCombination
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem dn_split (w w' : IntegralDualNumber E) (h : w.fst = w'.fst) :
    w = w' + DualNumber.eps * inE E (w.snd - w'.snd) := by
  ext <;> simp [h]

theorem comb {T ι B : Type} [Fintype T] [Fintype ι] [CommRing B] (f : IntegralDualNumber E →+* B) (G : B →+* B)
    (hG : ∀ a, G (f a) = f a)
    (Wa : Matrix ι ι (IntegralDualNumber E)) (W : T → Matrix ι ι (IntegralDualNumber E)) (c : T → OE E) (hc : ∑ t, c t = 1)
    (y : T → ι → B) (s : B) (u : ι → B)
    (hfst : ∀ t l l', (W t l l').fst = (Wa l l').fst)
    (hsnd : ∀ l l', (Wa l l').snd = ∑ t, c t * (W t l l').snd)
    (hy : ∀ t, (W t).map f *ᵥ (fun l => G (y t l)) = s • y t)
    (hu : ∀ t l, f DualNumber.eps * G (y t l) = f DualNumber.eps * u l) :
    Wa.map f *ᵥ (fun l => G (∑ t, f (inE E (c t)) * y t l)) =
      s • fun l => ∑ t, f (inE E (c t)) * y t l := by
  funext l
  have key : ∀ t l', f (Wa l l') * G (y t l') = f (W t l l') * G (y t l') +
      f (inE E ((Wa l l').snd - (W t l l').snd)) * (f DualNumber.eps * u l') := by
    intro t l'
    have e := dn_split (Wa l l') (W t l l') (hfst t l l').symm
    calc f (Wa l l') * G (y t l') = f (W t l l' + DualNumber.eps * inE E ((Wa l l').snd - (W t l l').snd)) *
        G (y t l') := by rw [← e]
      _ = _ := by rw [RingHom.map_add f, RingHom.map_mul f, add_mul, mul_comm (f DualNumber.eps), mul_assoc, hu]
  have hyl : ∀ t, ∑ l', f (W t l l') * G (y t l') = s * y t l := fun t => by
    have := congrFun (hy t) l
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have e1 : ∀ t, ∑ l', f (Wa l l') * G (y t l') = s * y t l +
      ∑ l', f (inE E ((Wa l l').snd - (W t l l').snd)) * (f DualNumber.eps * u l') := by
    intro t
    simp_rw [key, Finset.sum_add_distrib, hyl]
  have h0 : ∀ l', ∑ t, f (inE E (c t)) * f (inE E ((Wa l l').snd - (W t l l').snd)) = 0 := by
    intro l'
    simp only [← map_mul, ← map_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc, one_mul, ← hsnd,
      sub_self, map_zero]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hG]
  calc ∑ l', f (Wa l l') * ∑ t, f (inE E (c t)) * G (y t l')
      = ∑ t, f (inE E (c t)) * ∑ l', f (Wa l l') * G (y t l') := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = s * ∑ t, f (inE E (c t)) * y t l +
        ∑ l', (∑ t, f (inE E (c t)) * f (inE E ((Wa l l').snd - (W t l l').snd))) *
          (f DualNumber.eps * u l') := by
        simp_rw [e1, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ (α := T))]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = s * ∑ t, f (inE E (c t)) * y t l := by simp only [h0, zero_mul, Finset.sum_const_zero, add_zero]

theorem comb2 {κ ι B : Type} [Fintype κ] [Fintype ι] [CommRing B] (f : IntegralDualNumber E →+* B) (G : B →+* B)
    (hG : ∀ a, G (f a) = f a)
    (Wa W0 : Matrix ι ι (IntegralDualNumber E)) (W : κ → Matrix ι ι (IntegralDualNumber E)) (c0 : OE E) (c : κ → OE E)
    (hc : c0 + ∑ j, c j = 1) (y0 : ι → B) (y : κ → ι → B) (s : B) (u : ι → B)
    (hfst0 : ∀ l l', (W0 l l').fst = (Wa l l').fst) (hfst : ∀ j l l', (W j l l').fst = (Wa l l').fst)
    (hsnd : ∀ l l', (Wa l l').snd = c0 * (W0 l l').snd + ∑ j, c j * (W j l l').snd)
    (hy0 : W0.map f *ᵥ (fun l => G (y0 l)) = s • y0)
    (hy : ∀ j, (W j).map f *ᵥ (fun l => G (y j l)) = s • y j)
    (hu0 : ∀ l, f DualNumber.eps * G (y0 l) = f DualNumber.eps * u l)
    (hu : ∀ j l, f DualNumber.eps * G (y j l) = f DualNumber.eps * u l) :
    Wa.map f *ᵥ (fun l => G (f (inE E c0) * y0 l + ∑ j, f (inE E (c j)) * y j l)) =
      s • fun l => f (inE E c0) * y0 l + ∑ j, f (inE E (c j)) * y j l := by
  have := comb f G hG Wa (fun t => Option.elim t W0 W) (fun t => Option.elim t c0 c)
    (by simpa [Fintype.sum_option] using hc) (fun t => Option.elim t y0 y) s u
    (fun t => by cases t <;> simp [hfst0, hfst]) (fun l l' => by simpa [Fintype.sum_option] using hsnd l l')
    (fun t => by cases t <;> simp [hy0, hy]) (fun t => by cases t <;> simp [hu0, hu])
  simpa [Fintype.sum_option] using this

section strick
variable {κ : Type} [Fintype κ] {m : ℕ}

def trivSqZeroExtToDualNumberComb (a : κ → OE E) : TrivSqZeroExt (OE E) (κ → OE E) →+* IntegralDualNumber E :=
  (TrivSqZeroExt.map (∑ j, a j • LinearMap.proj (R := OE E) (φ := fun _ : κ => OE E) j)).toRingHom
def trivSqZeroExtToDualNumberCoord (j : κ) : TrivSqZeroExt (OE E) (κ → OE E) →+* IntegralDualNumber E :=
  (TrivSqZeroExt.map (LinearMap.proj (R := OE E) (φ := fun _ : κ => OE E) j)).toRingHom

theorem trivSqZeroExtToDualNumberComb_fst (a : κ → OE E) (x : TrivSqZeroExt (OE E) (κ → OE E)) : (trivSqZeroExtToDualNumberComb a x).fst = x.fst :=
  TrivSqZeroExt.fst_map _ x
theorem trivSqZeroExtToDualNumberComb_snd (a : κ → OE E) (x : TrivSqZeroExt (OE E) (κ → OE E)) : (trivSqZeroExtToDualNumberComb a x).snd = ∑ j, a j * x.snd j := by
  simp [trivSqZeroExtToDualNumberComb]
omit [Fintype κ] in
theorem trivSqZeroExtToDualNumberCoord_fst (j : κ) (x : TrivSqZeroExt (OE E) (κ → OE E)) : (trivSqZeroExtToDualNumberCoord j x).fst = x.fst :=
  TrivSqZeroExt.fst_map _ x
omit [Fintype κ] in
theorem trivSqZeroExtToDualNumberCoord_snd (j : κ) (x : TrivSqZeroExt (OE E) (κ → OE E)) : (trivSqZeroExtToDualNumberCoord j x).snd = x.snd j := by
  simp [trivSqZeroExtToDualNumberCoord]

def multiDualNumberMatrix (Ma : Matrix (Fin m) (Fin m) (IntegralDualNumber E)) (M : κ → Matrix (Fin m) (Fin m) (IntegralDualNumber E)) :
    Matrix (Fin m) (Fin m) (TrivSqZeroExt (OE E) (κ → OE E)) := fun r s =>
  TrivSqZeroExt.inl (Ma r s).fst + TrivSqZeroExt.inr (fun j => (M j r s).snd)
def dualTupleElement (ua : IntegralDualNumber E) (u : κ → IntegralDualNumber E) : TrivSqZeroExt (OE E) (κ → OE E) :=
  TrivSqZeroExt.inl ua.fst + TrivSqZeroExt.inr (fun j => (u j).snd)

omit [Fintype κ] in
theorem dualTupleElement_unit (ua : (IntegralDualNumber E)ˣ) (u : κ → IntegralDualNumber E) : IsUnit (dualTupleElement (ua : IntegralDualNumber E) u) := by
  refine TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ?_
  have := ua.isUnit.map (TrivSqZeroExt.fstHom (OE E) (OE E) (OE E))
  simpa [dualTupleElement] using this

theorem wdg_const_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (i : ℕ)
    (M : Matrix (Fin m) (Fin m) R) (v : Rˣ) (w : Sˣ) (h : f v = w) (g : Γ p) :
    (twistedExteriorPower₂ i (fun _ => M) (fun _ => v) g).map f = twistedExteriorPower₂ i (fun _ => M.map f) (fun _ => w) g := by
  have hv : f ((v⁻¹ : Rˣ) : R) = ((w⁻¹ : Sˣ) : S) := by
    rw [← mul_one (f _), ← Units.mul_inv w, ← h, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  ext r s
  simp [twistedExteriorPower₂, DualWedgeMap.cmp_mapL, hv]

set_option synthInstance.maxHeartbeats 200000 in
theorem snd_wdg_eq_sum_linear (i : ℕ) (a : κ → OE E) (Ma : Matrix (Fin m) (Fin m) (IntegralDualNumber E)) (ua : (IntegralDualNumber E)ˣ)
    (M : κ → Matrix (Fin m) (Fin m) (IntegralDualNumber E)) (u : κ → (IntegralDualNumber E)ˣ)
    (hM1 : ∀ j r s, (M j r s).fst = (Ma r s).fst) (hM2 : ∀ r s, (Ma r s).snd = ∑ j, a j * (M j r s).snd)
    (hu1 : ∀ j, (u j : IntegralDualNumber E).fst = (ua : IntegralDualNumber E).fst) (hu2 : (ua : IntegralDualNumber E).snd = ∑ j, a j * (u j : IntegralDualNumber E).snd)
    (g : Γ p) (r s : Sub m i) :
    (twistedExteriorPower₂ i (fun _ => Ma) (fun _ => ua) g r s).snd =
      ∑ j, a j * (twistedExteriorPower₂ i (fun _ => M j) (fun _ => u j) g r s).snd := by
  have eMa : Ma = (multiDualNumberMatrix Ma M).map (trivSqZeroExtToDualNumberComb a) := Matrix.ext fun r s => TrivSqZeroExt.ext
    (by rw [Matrix.map_apply, trivSqZeroExtToDualNumberComb_fst]; simp [multiDualNumberMatrix]) (by rw [Matrix.map_apply, trivSqZeroExtToDualNumberComb_snd, hM2]; simp [multiDualNumberMatrix])
  have eM : ∀ j, M j = (multiDualNumberMatrix Ma M).map (trivSqZeroExtToDualNumberCoord j) := fun j => Matrix.ext fun r s => TrivSqZeroExt.ext
    (by rw [Matrix.map_apply, trivSqZeroExtToDualNumberCoord_fst]; simp [multiDualNumberMatrix, hM1]) (by rw [Matrix.map_apply, trivSqZeroExtToDualNumberCoord_snd]; simp [multiDualNumberMatrix])
  have hx := dualTupleElement_unit ua (fun j => (u j : IntegralDualNumber E))
  have eua : trivSqZeroExtToDualNumberComb a (hx.unit : TrivSqZeroExt (OE E) (κ → OE E)) = ua := TrivSqZeroExt.ext
    (by rw [trivSqZeroExtToDualNumberComb_fst, IsUnit.unit_spec]; simp [dualTupleElement])
    (by rw [trivSqZeroExtToDualNumberComb_snd, IsUnit.unit_spec, hu2]; simp [dualTupleElement])
  have eu : ∀ j, trivSqZeroExtToDualNumberCoord j (hx.unit : TrivSqZeroExt (OE E) (κ → OE E)) = u j := fun j => TrivSqZeroExt.ext
    (by rw [trivSqZeroExtToDualNumberCoord_fst, IsUnit.unit_spec]; simp [dualTupleElement, hu1])
    (by rw [trivSqZeroExtToDualNumberCoord_snd, IsUnit.unit_spec]; simp [dualTupleElement])
  have w1 : twistedExteriorPower₂ i (fun _ => Ma) (fun _ => ua) g =
      (twistedExteriorPower₂ i (fun _ => multiDualNumberMatrix Ma M) (fun _ => hx.unit) g).map (trivSqZeroExtToDualNumberComb a) := by
    rw [wdg_const_map _ i _ _ _ eua, ← eMa]
  have w2 : ∀ j, twistedExteriorPower₂ i (fun _ => M j) (fun _ => u j) g =
      (twistedExteriorPower₂ i (fun _ => multiDualNumberMatrix Ma M) (fun _ => hx.unit) g).map (trivSqZeroExtToDualNumberCoord j) := by
    intro j
    rw [wdg_const_map _ i _ _ _ (eu j), ← eM j]
  rw [w1, Matrix.map_apply, trivSqZeroExtToDualNumberComb_snd]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w2 j, Matrix.map_apply, trivSqZeroExtToDualNumberCoord_snd]

end strick

end
end PeriodModule.DualNumberCombination
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule.UnramifiedDeformationCombination
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem galoisAction_coeff {A : Type} [CommRing A] [Algebra ℤ_[p] A] (g : Γ p) (a : A) :
    BreuilKisin.gB A g (BreuilKisin.aB (p := p) A a) = BreuilKisin.aB A a := by
  simp [BreuilKisin.gB, BreuilKisin.aB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]

theorem frobenius_coeff {A : Type} [CommRing A] [Algebra ℤ_[p] A] (a : A) : BreuilKisin.fB A (BreuilKisin.aB (p := p) A a) = BreuilKisin.aB A a := by
  simp [BreuilKisin.fB, BreuilKisin.aB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mφ]

def dnUnit (u : (OE E)ˣ) (d : OE E) : (IntegralDualNumber E)ˣ :=
  (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by simp) :
    IsUnit (TrivSqZeroExt.inl (u : OE E) + TrivSqZeroExt.inr d : IntegralDualNumber E)).unit

theorem dnUnit_fst (u : (OE E)ˣ) (d : OE E) : ((dnUnit u d : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).fst = u := by
  simp [dnUnit]
theorem dnUnit_snd (u : (OE E)ˣ) (d : OE E) : ((dnUnit u d : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).snd = d := by
  simp [dnUnit]

theorem gal_smul {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] (g : Γ p)
    (V : Matrix ι ι A) (s : BmaxPlusWithCoefficients p A) (x : ι → BmaxPlusWithCoefficients p A) (c : A)
    (h : V.map (BreuilKisin.aB (p := p) A) *ᵥ (fun l => BreuilKisin.gB A g (x l)) = s • x) :
    V.map (BreuilKisin.aB (p := p) A) *ᵥ (fun l => BreuilKisin.gB A g (BreuilKisin.aB A c * x l)) = s • fun l => BreuilKisin.aB A c * x l := by
  have e : (fun l => BreuilKisin.gB A g (BreuilKisin.aB A c * x l)) = BreuilKisin.aB (p := p) A c • fun l => BreuilKisin.gB A g (x l) := by
    funext l; rw [map_mul, galoisAction_coeff]; rfl
  rw [e, Matrix.mulVec_smul, h]
  funext l
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem wdg_congr_apply {R : Type} [CommRing R] {m : ℕ} (i : ℕ) (ρ ρ' : Γ p → Matrix (Fin m) (Fin m) R)
    (η η' : Γ p → Rˣ) (g : Γ p) (h1 : ρ g = ρ' g) (h2 : η g = η' g) : twistedExteriorPower₂ i ρ η g = twistedExteriorPower₂ i ρ' η' g := by
  simp [twistedExteriorPower₂, h1, h2]

section comb
variable {κ : Type} [Fintype κ] (H : Subgroup (Γ p)) (η₀ : Γ p → (OE E)ˣ) (η : κ → Γ p → (IntegralDualNumber E)ˣ)

omit [Fintype κ] in
theorem eta_one {j : κ} (hU : IsUnramifiedDeformation H η₀ (η j)) : η j 1 = 1 := by
  have := congrFun (congrFun hU.2.2.2.one 0) 0
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at this
  exact Units.ext this

omit [Fintype κ] in
theorem eta_fst {j : κ} (hU : IsUnramifiedDeformation H η₀ (η j)) (h : Γ p) (hh : h ∈ H) : ((η j h : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).fst = η₀ h :=
  hU.1 h hh

def linearCombDualCharacter (a : κ → OE E) (h : Γ p) : (IntegralDualNumber E)ˣ := dnUnit (η₀ h) (∑ j, a j * ((η j h : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).snd)

theorem isUnramifiedDeformation_etaC (j0 : κ) (hU : ∀ j, IsUnramifiedDeformation H η₀ (η j)) (a : κ → OE E) : IsUnramifiedDeformation H η₀ (linearCombDualCharacter η₀ η a) := by
  have hm : ∀ j, ∀ x ∈ H, ∀ y ∈ H, ((η j (x * y) : (IntegralDualNumber E)ˣ) : IntegralDualNumber E) = (η j x : IntegralDualNumber E) * (η j y : IntegralDualNumber E) :=
    fun j x hx y hy => congrArg Units.val ((hU j).2.2.1 x hx y hy)
  have hom : ∀ x ∈ H, ∀ y ∈ H, linearCombDualCharacter η₀ η a (x * y) = linearCombDualCharacter η₀ η a x * linearCombDualCharacter η₀ η a y := by
    intro x hx y hy
    have h0 : η₀ (x * y) = η₀ x * η₀ y := by
      have := congrArg TrivSqZeroExt.fst (hm j0 x hx y hy)
      rw [TrivSqZeroExt.fst_mul, eta_fst H η₀ η (hU j0) _ (mul_mem hx hy), eta_fst H η₀ η (hU j0) _ hx,
        eta_fst H η₀ η (hU j0) _ hy] at this
      exact Units.ext this
    refine Units.ext (TrivSqZeroExt.ext ?_ ?_)
    · simp only [linearCombDualCharacter, Units.val_mul, TrivSqZeroExt.fst_mul, dnUnit_fst, h0]
    · simp only [linearCombDualCharacter, Units.val_mul, TrivSqZeroExt.snd_mul, dnUnit_fst, dnUnit_snd, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      have : ∀ j, ((η j (x * y) : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).snd =
          (η₀ x : OE E) * (η j y : IntegralDualNumber E).snd + (η j x : IntegralDualNumber E).snd * η₀ y := by
        intro j
        rw [hm j x hx y hy, TrivSqZeroExt.snd_mul, eta_fst H η₀ η (hU j) _ hx, eta_fst H η₀ η (hU j) _ hy]
        simp [smul_eq_mul, mul_comm]
      simp only [this, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have one : linearCombDualCharacter η₀ η a 1 = 1 := by
    have h1 : η₀ 1 = 1 := by
      have := eta_fst H η₀ η (hU j0) 1 H.one_mem
      rw [eta_one H η₀ η (hU j0)] at this
      exact (Units.ext this).symm
    refine Units.ext (TrivSqZeroExt.ext ?_ ?_)
    · simp [linearCombDualCharacter, dnUnit_fst, h1]
    · simp [linearCombDualCharacter, dnUnit_snd, fun j => eta_one H η₀ η (hU j)]
  refine ⟨fun h hh => dnUnit_fst _ _, fun h hh hd => ?_, hom, ?_⟩
  · refine TrivSqZeroExt.ext (dnUnit_fst _ _) ?_
    rw [linearCombDualCharacter, dnUnit_snd]
    simp [fun j => (hU j).2.1 h hh hd]
  refine ⟨(hU j0).2.2.2.op, by rw [one]; simp, fun x hx y hy => by rw [hom x hx y hy]; simp, fun k => ?_⟩
  choose U hUo hUd using fun j => (hU j).2.2.2.cts k
  refine ⟨⨅ j, U j, ?_, fun g hg hgH r s => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite hUo
  · have hg' : ∀ j, g ∈ U j := fun j => Subgroup.mem_iInf.1 hg j
    have hd : ∀ j, (p : IntegralDualNumber E) ^ k ∣ ((η j g : (IntegralDualNumber E)ˣ) : IntegralDualNumber E) - 1 := fun j => by
      have := hUd j g (hg' j) hgH 0 0
      simpa using this
    choose c hc using hd
    obtain rfl := Subsingleton.elim r 0
    obtain rfl := Subsingleton.elim s 0
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    refine ⟨TrivSqZeroExt.inl (c j0).fst + TrivSqZeroExt.inr (∑ j, a j * (c j).snd), TrivSqZeroExt.ext ?_ ?_⟩
    · have := congrArg TrivSqZeroExt.fst (hc j0)
      rw [TrivSqZeroExt.fst_sub, eta_fst H η₀ η (hU j0) g hgH] at this
      simp only [linearCombDualCharacter, TrivSqZeroExt.fst_sub]
      rw [show ((dnUnit (η₀ g) (∑ j, a j * ((η j g : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).snd) : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).fst = η₀ g from
        dnUnit_fst _ _]
      simpa using this
    · have : ∀ j, ((η j g : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).snd = (p : OE E) ^ k * (c j).snd := fun j => by
        have := congrArg TrivSqZeroExt.snd (hc j)
        simpa using this
      simp [linearCombDualCharacter, dnUnit_snd, this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

end comb

end
end PeriodModule.UnramifiedDeformationCombination
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule.DualNumberPeriodReduction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}
open DualWedgeMap DualNumberCombination UnramifiedDeformationCombination

theorem red_per [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) {m : ℕ} (i g : ℕ) (ρ₀ : Γ p → GL (Fin m) (OE E)) (η₀ : Γ p → (OE E)ˣ)
    (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E)) (η : Γ p → (IntegralDualNumber E)ˣ) (hD : IsFirstOrderDeformation H ρ₀ ρ) (hU : IsUnramifiedDeformation H η₀ η)
    (k : Sg E → ℕ) (x : Sub m i → BmaxPlusWithCoefficients p (IntegralDualNumber E)) (hx : Per H (twistedExteriorPower₂ i ρ η) (inE E) g k x) :
    Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀) (AlgHom.id ℤ_[p] (OE E)) g 0 (baseChangePeriodVector (prE E) x) := by
  refine ⟨frobenius_baseChangePeriodVector _ g x hx.1, galois_baseChangePeriodVector _ H g _ _ (fun h hh => ?_) x hx.2.1, fun σ l => by
    simp only [Pi.zero_apply, pow_zero, one_dvd]⟩
  have := exteriorPowerTwist_map (prE E).toRingHom i ρ η h
  refine this.trans (wdg_congr_apply i _ _ _ _ h (hD.2 h hh) (Units.ext (hU.1 h hh)))

theorem inc_per [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) {m : ℕ} (i g : ℕ) (ρ₀ : Γ p → GL (Fin m) (OE E)) (η₀ : Γ p → (OE E)ˣ)
    (r : Sub m i → BmaxPlusWithCoefficients p (OE E)) (hr : Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀) (AlgHom.id ℤ_[p] (OE E)) g 0 r) :
    Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val.map (inE E)) (fun h => Units.map (inE E).toMonoidHom (η₀ h)))
      (inE E) g 0 (baseChangePeriodVector (inE E) r) :=
  ⟨frobenius_baseChangePeriodVector _ g r hr.1, galois_baseChangePeriodVector _ H g _ _ (fun h _ => exteriorPowerTwist_map (inE E).toRingHom i _ _ h) r hr.2.1, fun σ l => by
    simp only [Pi.zero_apply, pow_zero, one_dvd]⟩

theorem baseChange_dualNumberInl_coeff (a : OE E) : (mx (inE E)).B (BreuilKisin.aB (p := p) (OE E) a) = BreuilKisin.aB (IntegralDualNumber E) (inE E a) :=
  baseChange_coeff_eq _ a


theorem phi_lin {B ι' : Type} [CommRing B] [Fintype ι'] (F : B →+* B) (q a0 b0 X0 : B) (a b x : ι' → B)
    (ha0 : F a0 = a0) (hb0 : F b0 = b0) (ha : ∀ j, F (a j) = a j) (hb : ∀ j, F (b j) = b j)
    (h0 : F X0 = q * X0) (h : ∀ j, F (x j) = q * x j) :
    F (a0 * (b0 * X0) + ∑ j, a j * (b j * x j)) = q * (a0 * (b0 * X0) + ∑ j, a j * (b j * x j)) := by
  simp only [map_add, map_sum, map_mul, ha0, hb0, ha, hb, h0, h, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem hom_eq {B : Type} [CommRing B] (G : B →+* B) (e y y' : B) (he : G e = e) (h : e * y = e * y') :
    e * G y = e * G y' := by
  rw [← he, ← map_mul, h, map_mul]

theorem red_lin {B ι' : Type} [CommRing B] [Fintype ι'] (φ : OE E →+* B) (c0 ν : OE E) (a μ : ι' → OE E)
    (R0 : B) (R : ι' → B) (hc : c0 + ∑ j, a j = 1) (hred : ∀ j, φ (μ j) * R j = φ ν * R0) :
    φ c0 * (φ ν * R0) + ∑ j, φ (a j) * (φ (μ j) * R j) = φ ν * R0 := by
  have : ∀ j, φ (a j) * (φ (μ j) * R j) = φ (a j) * (φ ν * R0) := fun j => by rw [hred]
  rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_mul, ← add_mul, ← map_sum, ← map_add, hc, map_one,
    one_mul]

theorem baseChange_dualNumberFst_coeff (d : IntegralDualNumber E) : (mx (prE E)).B (BreuilKisin.aB (p := p) (IntegralDualNumber E) d) = BreuilKisin.aB (OE E) (prE E d) :=
  baseChange_coeff_eq _ d

theorem baseChange_fst_baseChange_inl (t : BmaxPlusWithCoefficients p (OE E)) : (mx (prE E)).B ((mx (inE E)).B t) = t := by
  rw [mx_B_mx_B_eq_comp]
  exact coeffMap_id_apply t

end
end PeriodModule.DualNumberPeriodReduction
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule.CombinedPeriodVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}
open DualWedgeMap DualNumberCombination UnramifiedDeformationCombination DualNumberPeriodReduction

theorem zper [FiniteDimensional ℚ_[p] E] (H : Subgroup (_root_.PadicHodge.Γ p)) {m : ℕ} (g i : ℕ) (ρ₀ : _root_.PadicHodge.Γ p → GL (Fin m) (_root_.PadicHodge.OE E))
    (η₀ : _root_.PadicHodge.Γ p → (_root_.PadicHodge.OE E)ˣ) {κ : Type} [Fintype κ] (ρ : κ → _root_.PadicHodge.Γ p → Matrix (Fin m) (Fin m) (_root_.PeriodModule.IntegralDualNumber E))
    (η : κ → _root_.PadicHodge.Γ p → (_root_.PeriodModule.IntegralDualNumber E)ˣ) (k : _root_.PadicHodge.Sg E → ℕ) (hD : ∀ j, IsFirstOrderDeformation H ρ₀ (ρ j)) (hU : ∀ j, IsUnramifiedDeformation H η₀ (η j))
    (a : κ → _root_.PadicHodge.OE E) (ha : ∀ h ∈ H, ∑ j, a j • (ρ j h).map epsP = 0) (ν : _root_.PadicHodge.OE E) (μ : κ → _root_.PadicHodge.OE E)
    (X : _root_.PeriodModule.Sub m i → _root_.PadicHodge.BmaxPlusWithCoefficients p (_root_.PeriodModule.IntegralDualNumber E)) (x : κ → _root_.PeriodModule.Sub m i → _root_.PadicHodge.BmaxPlusWithCoefficients p (_root_.PeriodModule.IntegralDualNumber E))
    (hXP : _root_.PeriodModule.Per H (twistedExteriorPower₂ i (fun h => ((ρ₀ h).val).map (inE E)) (fun h => _root_.Units.map (inE E).toMonoidHom (η₀ h)))
      (inE E) g 0 X)
    (hxP : ∀ j, _root_.PeriodModule.Per H (twistedExteriorPower₂ i (ρ j) (η j)) (inE E) g k (x j))
    (key : ∀ j l, _root_.BreuilKisin.aB (p := p) (_root_.PeriodModule.IntegralDualNumber E) (_root_.DualNumber.eps : _root_.PeriodModule.IntegralDualNumber E) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (μ j)) * x j l) =
      _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (_root_.DualNumber.eps : _root_.PeriodModule.IntegralDualNumber E) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E ν) * X l)) :
    _root_.PeriodModule.Per H (twistedExteriorPower₂ i (fun h => ((ρ₀ h).val).map (inE E)) (_root_.PeriodModule.UnramifiedDeformationCombination.linearCombDualCharacter η₀ η a)) (inE E) g 0
      (fun l => _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (1 - ∑ j, a j)) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E ν) * X l) +
        ∑ j, _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (a j)) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (μ j)) * x j l)) := by
  have hc1 : (1 - ∑ j, a j) + ∑ j, a j = 1 := sub_add_cancel _ _
  have hf : ∀ M : Matrix (_root_.PeriodModule.Sub m i) (_root_.PeriodModule.Sub m i) (_root_.PeriodModule.IntegralDualNumber E), ∀ l l', (M l l').fst = (M.map (prE E)) l l' :=
    fun _ _ _ => _root_.rfl
  have hW0 : ∀ h ∈ H, (twistedExteriorPower₂ i (fun h => ((ρ₀ h).val).map (inE E)) (_root_.PeriodModule.UnramifiedDeformationCombination.linearCombDualCharacter η₀ η a) h).map (prE E) =
      twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀ h := fun h hh =>
    (exteriorPowerTwist_map (prE E).toRingHom i _ _ h).trans (wdg_congr_apply i _ _ _ _ h (_root_.Matrix.ext fun _ _ => _root_.rfl)
      (_root_.Units.ext (dnUnit_fst _ _)))
  have hWn : ∀ h ∈ H, (twistedExteriorPower₂ i (fun h => ((ρ₀ h).val).map (inE E)) (fun h => _root_.Units.map (inE E).toMonoidHom (η₀ h))
      h).map (prE E) = twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀ h := fun h hh =>
    (exteriorPowerTwist_map (prE E).toRingHom i _ _ h).trans (wdg_congr_apply i _ _ _ _ h (_root_.Matrix.ext fun _ _ => _root_.rfl) (_root_.Units.ext _root_.rfl))
  have hWj : ∀ j, ∀ h ∈ H, (twistedExteriorPower₂ i (ρ j) (η j) h).map (prE E) = twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀ h := fun j h hh =>
    (exteriorPowerTwist_map (prE E).toRingHom i _ _ h).trans (wdg_congr_apply i _ _ _ _ h ((hD j).2 h hh) (_root_.Units.ext ((hU j).1 h hh)))
  have hWs : ∀ h l l', ((twistedExteriorPower₂ i (fun h => ((ρ₀ h).val).map (inE E)) (fun h => _root_.Units.map (inE E).toMonoidHom (η₀ h))
      h) l l').snd = 0 := by
    intro h l l'
    exact (congrArg (fun M => (M l l').snd) (exteriorPowerTwist_map (inE E).toRingHom i (fun h => (ρ₀ h).val) η₀ h)).symm.trans _root_.rfl
  refine ⟨fun l => phi_lin _ _ _ _ _ _ _ _ (_root_.PeriodModule.UnramifiedDeformationCombination.frobenius_coeff _) (_root_.PeriodModule.UnramifiedDeformationCombination.frobenius_coeff _) (fun _ => _root_.PeriodModule.UnramifiedDeformationCombination.frobenius_coeff _) (fun _ => _root_.PeriodModule.UnramifiedDeformationCombination.frobenius_coeff _)
    (hXP.1 l) (fun j => (hxP j).1 l), fun h hh => ?_, fun σ l => by simp only [Pi.zero_apply, pow_zero, one_dvd]⟩
  refine _root_.PeriodModule.DualNumberCombination.comb2 (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E)) (_root_.BreuilKisin.gB (_root_.PeriodModule.IntegralDualNumber E) h) (_root_.PeriodModule.UnramifiedDeformationCombination.galoisAction_coeff h) (twistedExteriorPower₂ i (fun h => ((ρ₀ h).val).map (inE E)) (_root_.PeriodModule.UnramifiedDeformationCombination.linearCombDualCharacter η₀ η a) h)
    (twistedExteriorPower₂ i (fun h => ((ρ₀ h).val).map (inE E)) (fun h => _root_.Units.map (inE E).toMonoidHom (η₀ h)) h)
    (fun j => twistedExteriorPower₂ i (ρ j) (η j) h) (1 - ∑ j, a j) a hc1
    (fun l => _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E ν) * X l) (fun j l => _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (μ j)) * x j l) (PadicHodge.W.zB p (_root_.PeriodModule.IntegralDualNumber E) (_root_.PadicHodge.chi h) ^ g)
    (fun l => _root_.BreuilKisin.gB (_root_.PeriodModule.IntegralDualNumber E) h (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E ν) * X l))
    (fun l l' => by rw [hf, hf, hWn h hh, hW0 h hh]) (fun j l l' => by rw [hf, hf, hWj j h hh, hW0 h hh])
    (fun l l' => ?_) (gal_smul h _ _ X (inE E ν) (hXP.2.1 h hh))
    (fun j => gal_smul h _ _ (x j) (inE E (μ j)) ((hxP j).2.1 h hh)) (fun l => _root_.rfl)
    (fun j l => _root_.PeriodModule.DualNumberPeriodReduction.hom_eq _ _ _ _ (_root_.PeriodModule.UnramifiedDeformationCombination.galoisAction_coeff h _) (key j l))
  rw [hWs, mul_zero, zero_add]
  refine snd_wdg_eq_sum_linear i a ((ρ₀ h).val.map (inE E)) (_root_.PeriodModule.UnramifiedDeformationCombination.linearCombDualCharacter η₀ η a h) (fun j => ρ j h) (fun j => η j h)
    (fun j r s => ?_) (fun r s => ?_) (fun j => ?_) (dnUnit_snd _ _) h l l'
  · exact congrFun (congrFun ((hD j).2 h hh) r) s
  · have := congrFun (congrFun (ha h hh) r) s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.zero_apply] at this
    simpa [epsP] using this.symm
  · exact ((hU j).1 h hh).trans (dnUnit_fst _ _).symm


end
end PeriodModule.CombinedPeriodVanishing
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule.CombinedReductionVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}
open DualWedgeMap DualNumberCombination UnramifiedDeformationCombination DualNumberPeriodReduction CombinedPeriodVanishing

theorem reduction_combination_eq_zero {κ : Type} [Fintype κ] {ι : Type} (a : κ → _root_.PadicHodge.OE E) (ν : _root_.PadicHodge.OE E) (μ : κ → _root_.PadicHodge.OE E)
    (X : ι → _root_.PadicHodge.BmaxPlusWithCoefficients p (_root_.PeriodModule.IntegralDualNumber E)) (x : κ → ι → _root_.PadicHodge.BmaxPlusWithCoefficients p (_root_.PeriodModule.IntegralDualNumber E)) (R0 : _root_.PadicHodge.BmaxPlusWithCoefficients p (_root_.PadicHodge.OE E)) (R : κ → _root_.PadicHodge.BmaxPlusWithCoefficients p (_root_.PadicHodge.OE E)) (l : ι)
    (hX : (mx (prE E)).B (X l) = R0) (hx : ∀ j, (mx (prE E)).B (x j l) = R j)
    (hred : ∀ j, _root_.BreuilKisin.aB (p := p) (_root_.PadicHodge.OE E) (μ j) * R j = _root_.BreuilKisin.aB (_root_.PadicHodge.OE E) ν * R0) :
    (mx (prE E)).B (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (1 - ∑ j, a j)) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E ν) * X l) +
      ∑ j, _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (a j)) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (μ j)) * x j l)) = _root_.BreuilKisin.aB (p := p) (_root_.PadicHodge.OE E) ν * R0 := by
  rw [RingHom.map_add, map_sum, RingHom.map_mul, RingHom.map_mul, baseChange_dualNumberFst_coeff, baseChange_dualNumberFst_coeff, hX]
  simp only [RingHom.map_mul, baseChange_dualNumberFst_coeff, hx]
  exact red_lin (_root_.BreuilKisin.aB (_root_.PadicHodge.OE E)) _ ν a μ R0 R (sub_add_cancel _ _) hred

set_option maxHeartbeats 1000000 in
theorem eta_zero [FiniteDimensional ℚ_[p] E] (hTU : TangentKernelRigidity p) (H : Subgroup (_root_.PadicHodge.Γ p)) {m : ℕ} (g i : ℕ)
    (ρ₀ : _root_.PadicHodge.Γ p → GL (Fin m) (_root_.PadicHodge.OE E)) (η₀ : _root_.PadicHodge.Γ p → (_root_.PadicHodge.OE E)ˣ) {κ : Type} [Fintype κ]
    (ρ : κ → _root_.PadicHodge.Γ p → Matrix (Fin m) (Fin m) (_root_.PeriodModule.IntegralDualNumber E)) (η : κ → _root_.PadicHodge.Γ p → (_root_.PeriodModule.IntegralDualNumber E)ˣ) (k : _root_.PadicHodge.Sg E → ℕ) (hB : _root_.PeriodModule.Big H E)
    (hR : _root_.PeriodModule.Rp H (fun h => (ρ₀ h).val)) (hJ : ¬ IsFrobeniusJordanBlock H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀) g)
    (h0 : ∀ x x', _root_.PeriodModule.Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀) (AlgHom.id ℤ_[p] (_root_.PadicHodge.OE E)) g 0 x →
      _root_.PeriodModule.Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀) (AlgHom.id ℤ_[p] (_root_.PadicHodge.OE E)) g 0 x' →
      ∃ a b : _root_.PadicHodge.OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun j => _root_.BreuilKisin.aB _ a * x j) = fun j => _root_.BreuilKisin.aB _ b * x' j)
    (hD : ∀ j, IsFirstOrderDeformation H ρ₀ (ρ j)) (hU : ∀ j, IsUnramifiedDeformation H η₀ (η j))
    (hx : ∀ j, ∃ x, _root_.PeriodModule.Per H (twistedExteriorPower₂ i (ρ j) (η j)) (inE E) g k x ∧ baseChangePeriodVector (prE E) x ≠ 0)
    (a : κ → _root_.PadicHodge.OE E) (ha : ∀ h ∈ H, ∑ j, a j • (ρ j h).map epsP = 0) :
    ∀ h ∈ H, ∑ j, a j * epsP ((η j h : (_root_.PeriodModule.IntegralDualNumber E)ˣ) : _root_.PeriodModule.IntegralDualNumber E) = 0 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j0⟩⟩
  · intro h _; simp
  choose x hxP hx0 using hx
  obtain ⟨r, hr_def⟩ : ∃ r : κ → _root_.PeriodModule.Sub m i → _root_.PadicHodge.BmaxPlusWithCoefficients p (_root_.PadicHodge.OE E), r = fun j => baseChangePeriodVector (prE E) (x j) := ⟨_, _root_.rfl⟩
  have hr : ∀ j, _root_.PeriodModule.Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀) (AlgHom.id ℤ_[p] (_root_.PadicHodge.OE E)) g 0 (r j) :=
    fun j => hr_def ▸ red_per H i g ρ₀ η₀ (ρ j) (η j) (hD j) (hU j) k (x j) (hxP j)
  have tors : ∀ (b : _root_.PadicHodge.OE E) (v : _root_.PeriodModule.Sub m i → _root_.PadicHodge.BmaxPlusWithCoefficients p (_root_.PadicHodge.OE E)), b ≠ 0 → (fun l => _root_.BreuilKisin.aB _ b * v l) = 0 → v = 0 := by
    intro b v hb hv
    funext l
    exact ((_root_.PeriodModule.DualWedgeMap.aB_unit b hb).mul_right_eq_zero).1 (congrFun hv l)
  choose α β hαβ he using fun j => h0 _ _ (hr j) (hr j0)
  have hx0' : ∀ j, r j ≠ 0 := fun j => by rw [hr_def]; exact hx0 j
  have hne : ∀ j, α j ≠ 0 ∧ β j ≠ 0 := by
    intro j
    rcases hαβ j with h1 | h1
    · refine ⟨h1, fun h2 => hx0' j (tors _ (r j) h1 ?_)⟩
      rw [he j, h2]; funext l; simp
    · refine ⟨fun h2 => hx0' j0 (tors _ (r j0) h1 ?_), h1⟩
      rw [← he j, h2]; funext l; simp
  obtain ⟨ν, hν⟩ : ∃ ν : _root_.PadicHodge.OE E, ν = ∏ j, β j := ⟨_, _root_.rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : κ → _root_.PadicHodge.OE E, μ = fun j => α j * ∏ l ∈ _root_.Finset.univ.erase j, β l := ⟨_, _root_.rfl⟩
  have hν0 : ν ≠ 0 := hν ▸ Finset.prod_ne_zero_iff.2 fun j _ => (hne j).2
  have hred : ∀ j l, _root_.BreuilKisin.aB _ (μ j) * r j l = _root_.BreuilKisin.aB _ ν * r j0 l := by
    intro j l
    have e1 := congrFun (he j) l
    have e2 : ν = β j * ∏ l ∈ _root_.Finset.univ.erase j, β l :=
      hν ▸ (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    rw [e2, hμ]
    simp only [map_mul]
    rw [mul_comm (_root_.BreuilKisin.aB _ (α j)), mul_assoc, e1]
    ring
  obtain ⟨X, hX_def⟩ : ∃ X : _root_.PeriodModule.Sub m i → _root_.PadicHodge.BmaxPlusWithCoefficients p (_root_.PeriodModule.IntegralDualNumber E), X = baseChangePeriodVector (inE E) (r j0) := ⟨_, _root_.rfl⟩
  have hXP := hX_def ▸ inc_per H i g ρ₀ η₀ (r j0) (hr j0)
  have key : ∀ j l, _root_.BreuilKisin.aB (p := p) (_root_.PeriodModule.IntegralDualNumber E) (_root_.DualNumber.eps : _root_.PeriodModule.IntegralDualNumber E) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (μ j)) * x j l) =
      _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (_root_.DualNumber.eps : _root_.PeriodModule.IntegralDualNumber E) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E ν) * X l) := by
    intro j l
    have h1 : (mx (prE E)).B (x j l) = r j l := by rw [hr_def]; rfl
    have h2 : X l = (mx (inE E)).B (r j0 l) := by rw [hX_def]; rfl
    rw [h2]
    set ε := _root_.BreuilKisin.aB (p := p) (_root_.PeriodModule.IntegralDualNumber E) (_root_.DualNumber.eps : _root_.PeriodModule.IntegralDualNumber E)
    calc ε * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (μ j)) * x j l) = _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (μ j)) * (ε * x j l) :=
          mul_left_comm _ _ _
      _ = _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (μ j)) * (ε * (mx (inE E)).B (r j l)) := by rw [← h1, eps_red]
      _ = ε * ((mx (inE E)).B (_root_.BreuilKisin.aB _ (μ j)) * (mx (inE E)).B (r j l)) := by
        rw [baseChange_dualNumberInl_coeff]; exact mul_left_comm _ _ _
      _ = ε * (mx (inE E)).B (_root_.BreuilKisin.aB _ (μ j) * r j l) := by rw [RingHom.map_mul]
      _ = ε * (mx (inE E)).B (_root_.BreuilKisin.aB _ ν * r j0 l) := by rw [hred j l]
      _ = ε * ((mx (inE E)).B (_root_.BreuilKisin.aB _ ν) * (mx (inE E)).B (r j0 l)) := by rw [RingHom.map_mul]
      _ = ε * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E ν) * (mx (inE E)).B (r j0 l)) :=
        congrArg (fun t => ε * (t * (mx (inE E)).B (r j0 l))) (baseChange_dualNumberInl_coeff ν)
  have hzP := zper H g i ρ₀ η₀ ρ η k hD hU a ha ν μ X x hXP hxP key
  have hzr : ∀ l, (mx (prE E)).B (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (1 - ∑ j, a j)) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E ν) * X l) +
      ∑ j, _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (a j)) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (μ j)) * x j l)) = _root_.BreuilKisin.aB (_root_.PadicHodge.OE E) ν * r j0 l := by
    intro l
    have hX : (mx (prE E)).B (X l) = r j0 l := by rw [hX_def]; exact baseChange_fst_baseChange_inl _
    have hxj : ∀ j, (mx (prE E)).B (x j l) = r j l := fun j => by rw [hr_def]; rfl
    exact reduction_combination_eq_zero a ν μ X x (r j0 l) (fun j => r j l) l hX hxj (fun j => hred j l)
  have hz0 : baseChangePeriodVector (prE E) (fun l => _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (1 - ∑ j, a j)) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E ν) * X l) +
      ∑ j, _root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (a j)) * (_root_.BreuilKisin.aB (_root_.PeriodModule.IntegralDualNumber E) (inE E (μ j)) * x j l)) ≠ 0 := by
    intro hz
    refine hx0' j0 (tors ν (r j0) hν0 ?_)
    funext l
    rw [← hzr l]
    exact congrFun hz l
  have hT := hTU E H m g i ρ₀ η₀ (_root_.PeriodModule.UnramifiedDeformationCombination.linearCombDualCharacter η₀ η a) 0 _ hB hR (isUnramifiedDeformation_etaC H η₀ η j0 hU a) hzP hz0 hJ
  intro h hh
  have e := congrArg (fun u : (_root_.PeriodModule.IntegralDualNumber E)ˣ => (u : _root_.PeriodModule.IntegralDualNumber E).snd) (hT h hh)
  rw [show ((_root_.PeriodModule.UnramifiedDeformationCombination.linearCombDualCharacter η₀ η a h : (_root_.PeriodModule.IntegralDualNumber E)ˣ) : _root_.PeriodModule.IntegralDualNumber E).snd = ∑ j, a j * ((η j h : (_root_.PeriodModule.IntegralDualNumber E)ˣ) : _root_.PeriodModule.IntegralDualNumber E).snd from
    dnUnit_snd _ _] at e
  simpa [epsP] using e

end
end PeriodModule.CombinedReductionVanishing
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule.TangentBlockRepresentation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem ex_cmp (δ : Γ p) : ∃ σ : Sg E, Cmp δ σ :=
  ⟨(δ⁻¹ : Γ p).toAlgHom.comp (IntermediateField.val E), fun _ => rfl⟩

theorem deRhamBasis_comp_perm₂ {n : ℕ} (ρ : LRep p n) (δ : Γ p) (w : Fin n → ℤ) (π : Equiv.Perm (Fin n))
    (h : PhiModuleTheory.T.DBs ρ δ w) : PhiModuleTheory.T.DBs ρ δ (w ∘ π) := by
  obtain ⟨U, M, hU, hM⟩ := h
  let M' : GL (Fin n) (BdRPlus p) := ⟨M.val.submatrix id π, (M⁻¹ : GL (Fin n) (BdRPlus p)).val.submatrix π id,
    by rw [← Matrix.submatrix_mul _ _ _ _ _ π.bijective, Units.mul_inv, Matrix.submatrix_id_id],
    by rw [← Matrix.submatrix_mul _ _ _ _ _ (Function.bijective_id), Units.inv_mul, Matrix.submatrix_one_equiv]⟩
  refine ⟨U, M', hU, fun g hg => ?_⟩
  have e := hM g hg
  change _ * (M.val.submatrix id π).map (σDp g) * _ = M.val.submatrix id π
  conv_rhs => rw [← e]
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Function.comp]
  simp [Matrix.mul_apply]

section blk
variable (H : Subgroup (Γ p)) {m : ℕ} (ρ₀ : Γ p → GL (Fin m) (OE E)) (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E))

theorem dvd_parts (k : ℕ) (x : IntegralDualNumber E) (h : (p : IntegralDualNumber E) ^ k ∣ x) : (p : OE E) ^ k ∣ x.fst ∧ (p : OE E) ^ k ∣ x.snd := by
  obtain ⟨y, rfl⟩ := h
  have e : ((p : IntegralDualNumber E) ^ k) = TrivSqZeroExt.inl ((p : OE E) ^ k) := by
    rw [← TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_natCast]
  rw [e]
  exact ⟨⟨y.fst, by simp⟩, ⟨y.snd, by simp [smul_eq_mul]⟩⟩

theorem cocycle_and_isContinuousRep_fromBlocks (hD : IsFirstOrderDeformation H ρ₀ ρ) :
    (∀ a ∈ H, ∀ b ∈ H, (ρ (a * b)).map epsP = (ρ a).map epsP * (ρ₀ b).val + (ρ₀ a).val * (ρ b).map epsP) ∧
    Rp H (fun h => Matrix.fromBlocks (ρ₀ h).val ((ρ h).map epsP) 0 (ρ₀ h).val) := by
  have hf : ∀ h ∈ H, ∀ r s, (ρ h r s).fst = (ρ₀ h).val r s := fun h hh r s =>
    congrFun (congrFun (hD.2 h hh) r) s
  have coc : ∀ a ∈ H, ∀ b ∈ H, (ρ (a * b)).map epsP = (ρ a).map epsP * (ρ₀ b).val + (ρ₀ a).val * (ρ b).map epsP := by
    intro a ha b hb
    rw [hD.1.mul a ha b hb]
    refine Matrix.ext fun r s => ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, epsP, TrivSqZeroExt.snd_sum,
      TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hf a ha, hf b hb,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _
  have h1 : (ρ₀ 1).val = 1 := by rw [← hD.2 1 H.one_mem, hD.1.one]; simp
  have hmul : ∀ a ∈ H, ∀ b ∈ H, (ρ₀ (a * b)).val = (ρ₀ a).val * (ρ₀ b).val := by
    intro a ha b hb
    rw [← hD.2 _ (mul_mem ha hb), hD.1.mul a ha b hb, ← hD.2 a ha, ← hD.2 b hb, Matrix.map_mul]
  refine ⟨coc, hD.1.op, ?_, fun a ha b hb => ?_, fun k => ?_⟩
  · rw [h1, hD.1.one]
    have : (1 : Matrix (Fin m) (Fin m) (IntegralDualNumber E)).map epsP = 0 := by
      ext r s; by_cases e : r = s <;> simp [e, epsP]
    rw [this, Matrix.fromBlocks_one]
  · rw [Matrix.fromBlocks_multiply, hmul a ha b hb, coc a ha b hb]
    simp [add_comm]
  · obtain ⟨U, hU, hd⟩ := hD.1.cts k
    refine ⟨U, hU, fun g hg hgH r s => ?_⟩
    have hp := fun r s => dvd_parts k _ (hd g hg hgH r s)
    have e1 : ∀ r s : Fin m, ((1 : Matrix (Fin m) (Fin m) (IntegralDualNumber E)) r s).fst = (1 : Matrix (Fin m) (Fin m) (OE E)) r s :=
      fun r s => by by_cases e : r = s <;> simp [Matrix.one_apply, e]
    have e2 : ∀ r s : Fin m, ((1 : Matrix (Fin m) (Fin m) (IntegralDualNumber E)) r s).snd = 0 :=
      fun r s => by by_cases e : r = s <;> simp [Matrix.one_apply, e]
    rcases r with r | r <;> rcases s with s | s
    · have := (hp r s).1
      rw [Matrix.sub_apply, TrivSqZeroExt.fst_sub, hf g hgH, e1] at this
      simpa [Matrix.one_apply] using this
    · have := (hp r s).2
      simp only [Matrix.sub_apply, TrivSqZeroExt.snd_sub, e2, sub_zero] at this
      simpa [epsP] using this
    · simp
    · have := (hp r s).1
      rw [Matrix.sub_apply, TrivSqZeroExt.fst_sub, hf g hgH, e1] at this
      simpa [Matrix.one_apply] using this

end blk

end
end PeriodModule.TangentBlockRepresentation
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule

theorem tanK (p : ℕ) [Fact p.Prime] (h1 : TangentVaryingEmbedding p) (h2 : TangentKernelRigidity p) (h3 : TangentFixedEmbeddingDeRham p) (h4 : H1g p) : LocalTangentBound p := by
  intro E _ H m g IsB ρ₀ η₀ k wt ew lo hi κ _ ρ η Bk hB hR hDeR hρ1 hχ1 hDB hDBη hwt _ hk hex hJ hh0 hAd hD hU
    hx hBk hIsTauDeRham hLI
  classical
  have hDRc : ∀ j δ, DRc H ρ₀ δ (fun h => (ρ j h).map epsP) := by
    intro j δ
    obtain ⟨σ, hσ⟩ := TangentBlockRepresentation.ex_cmp (E := E) δ
    by_cases hb : IsB σ
    · exact h1 E H m g ρ₀ (ρ j) η₀ (η j) k δ σ (wt δ) (fun i => ew i δ) hB hR (hD j) (hU j) hσ (hDB δ)
        ((hwt δ σ hσ).1 hb) (fun i => hDBη i δ) (fun i hi1 hi2 => hk i δ σ hi1 hi2 hσ hb)
        (fun i hi1 hi2 => hx j i hi1 hi2) (fun i hi1 hi2 => hex i σ hi1 hi2 hb)
    · exact h3 E H m ρ₀ (ρ j) (Bk j) δ (lo δ) (hi δ) hR (hD j) hDeR.1 (hBk j) (hIsTauDeRham j δ σ hσ hb)
  have hW : ∀ δ, ∃ w : Fin m → ℤ, StrictMono w ∧ PhiModuleTheory.T.DBs (toL ρ₀) δ w := by
    intro δ
    obtain ⟨σ, hσ⟩ := TangentBlockRepresentation.ex_cmp (E := E) δ
    by_cases hb : IsB σ
    · exact ⟨wt δ, (hwt δ σ hσ).1 hb, hDB δ⟩
    · have hinj := (hwt δ σ hσ).2 hb
      exact ⟨wt δ ∘ Tuple.sort (wt δ), (Tuple.monotone_sort (wt δ)).strictMono_of_injective
        (hinj.comp (Tuple.sort (wt δ)).injective), TangentBlockRepresentation.deRhamBasis_comp_perm₂ _ δ _ _ (hDB δ)⟩
  have hblk := fun j => TangentBlockRepresentation.cocycle_and_isContinuousRep_fromBlocks H ρ₀ (ρ j) (hD j)
  have hLI' : LinearIndependent (OE E) (fun j (h : H) => (ρ j h).map epsP) := by
    rw [Fintype.linearIndependent_iff] at hLI ⊢
    intro a hsum j
    have ha : ∀ h ∈ H, ∑ j, a j • (ρ j h).map epsP = 0 := by
      intro h hh
      have := congrFun hsum ⟨h, hh⟩
      simpa [Finset.sum_apply] using this
    have hη : ∀ i : Fin m, ∀ h ∈ H, ∑ j, a j * epsP ((η j (i.val + 1) h : (IntegralDualNumber E)ˣ) : IntegralDualNumber E) = 0 := by
      intro i
      have hi1 : 1 ≤ i.val + 1 := by omega
      have hi2 : i.val + 1 ≤ m := i.isLt
      exact CombinedReductionVanishing.eta_zero h2 H g (i.val + 1) ρ₀ (η₀ (i.val + 1)) ρ (fun j => η j (i.val + 1)) (k (i.val + 1))
        hB hR (hJ _ hi1 hi2) (hh0 _ hi1 hi2) hD (fun j => hU j (i.val + 1)) (fun j => hx j (i.val + 1) hi1 hi2) a ha
    refine hLI a (Prod.ext ?_ ?_) j
    · simpa [Prod.fst_sum] using hsum
    · funext i h
      simpa [Prod.snd_sum, Finset.sum_apply] using hη i h h.2
  exact h4 E H m ρ₀ κ (fun j h => (ρ j h).map epsP) hB hR hDeR hW hAd (fun j => (hblk j).1) (fun j => (hblk j).2)
    hρ1 hχ1 hDRc hLI'

end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace CoefficientInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section inc
variable {E E' : PadicCoeffField p} (hE : E ≤ E')

theorem inc_inj : Function.Injective (inc hE) := fun a b h => Subtype.ext (congrArg (fun x : OE E' => (x : Qp p)) h)

theorem inc_val (a : OE E) : ((inc hE a : OE E') : Qp p) = a := rfl

theorem dvd_desc (a : OE E) (h : (p : OE E') ∣ inc hE a) : (p : OE E) ∣ a := by
  obtain ⟨b, hb⟩ := h
  have hv : (a : Qp p) = p * (b : Qp p) := by
    have := congrArg Subtype.val hb
    rw [inc_val] at this
    simpa using this
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hbE : (b : Qp p) ∈ E := by
    have : (b : Qp p) = (a : Qp p) / p := by rw [hv]; field_simp
    rw [this]; exact div_mem a.2.1 (natCast_mem E p)
  refine ⟨⟨b, hbE, b.2.2⟩, Subtype.ext ?_⟩
  simpa using hv

theorem toQpBarRep_eq_of_map_inclusion {H : Subgroup (Γ p)} {m : ℕ} (ρ : Γ p → GL (Fin m) (OE E)) (ρ' : Γ p → GL (Fin m) (OE E'))
    (h : ∀ g ∈ H, (ρ' g).val = (ρ g).val.map (inc hE)) : ∀ g ∈ H, toL ρ g = toL ρ' g := by
  intro g hg
  apply Units.ext
  ext a b
  change ((ρ g).val a b : Qp p) = ((ρ' g).val a b : Qp p)
  rw [h g hg]
  rfl

theorem qpBarCharacter_eq_of_inclusion {H : Subgroup (Γ p)} (η : Γ p → (OE E)ˣ) (η' : Γ p → (OE E')ˣ)
    (h : ∀ g ∈ H, ((η' g : (OE E')ˣ) : OE E') = inc hE ((η g : (OE E)ˣ) : OE E)) : ∀ g ∈ H, chL η g = chL η' g := by
  intro g hg
  apply Units.ext
  ext a b
  simp [chL, dgL, Matrix.diagonal_apply, h g hg, inc_val]

end inc

theorem deRhamBasis_congr_of_isOpen {n : ℕ} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {ρ ρ' : LRep p n}
    (hρ : ∀ g ∈ H, ρ g = ρ' g) {δ : Γ p} {w : Fin n → ℤ} (h : PhiModuleTheory.T.DBs ρ δ w) : PhiModuleTheory.T.DBs ρ' δ w := by
  obtain ⟨U, M, hU, hM⟩ := h
  refine ⟨U ⊓ H, M, ?_, fun g hg => ?_⟩
  · rw [Subgroup.coe_inf]; exact hU.inter hH
  · rw [← hρ g hg.2]; exact hM g hg.1

theorem deRham_congr₃ {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (hρ : ∀ g ∈ H, ρ g = ρ' g) (h : DeR H ρ) :
    DeR H ρ' := by
  obtain ⟨hR, W, hW⟩ := h
  refine ⟨DeRhamBoxCongruence.isRepL_congr H hρ hR, W, fun g hg => ?_⟩
  have := hW g hg
  simp only [act] at this ⊢
  rw [← hρ g hg]
  exact this

section emb
variable {E E' : PadicCoeffField p} (hE : E ≤ E')

theorem cmp_ext {δ : Γ p} {σ : Sg E} (h : Cmp δ σ) : ∃ σ' : Sg E', Cmp δ σ' ∧ BaseCoefficientField.rs hE σ' = σ := by
  refine ⟨(δ⁻¹ : Γ p).toAlgHom.comp E'.val, fun a => rfl, AlgHom.ext fun a => ?_⟩
  rw [h a]
  rfl

theorem exists_restrictEmbedding_eq (σ : Sg E) : ∃ σ' : Sg E', BaseCoefficientField.rs hE σ' = σ := by
  obtain ⟨δ, hδ⟩ := BaseCoefficientField.ex_cmp σ
  obtain ⟨σ', -, h⟩ := cmp_ext hE hδ
  exact ⟨σ', h⟩

end emb

end
end CoefficientInclusion
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin EichlerShimuraIwahori.LinearFormsTensorSeparate EichlerShimuraIwahori.CrystallineFrobeniusSpan EichlerShimuraIwahori.FrobeniusBmaxToBcris
open scoped TensorProduct

namespace PeriodModule
namespace IntegralDualBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_dual {d : ℕ} (v : Fin d → Qp p) (hv : LinearIndependent ℚ_[p] v) (j : Fin d) :
    ∃ l : Qp p →ₗ[ℚ_[p]] ℚ_[p], ∀ i, l (v i) = if i = j then 1 else 0 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hv).coord j)
  refine ⟨g, fun i => ?_⟩
  have e : (Module.Basis.span hv i : Submodule.span ℚ_[p] (Set.range v)) =
      ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ := by
    ext; simp [Module.Basis.span_apply]
  have := congrArg (fun f => f (Module.Basis.span hv i)) hg
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at this
  rw [e] at this
  change g (v i) = _ at this
  rw [this, ← e, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem linearIndependent_integral_basis (E : PadicCoeffField p) {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) :
    LinearIndependent ℚ_[p] fun i => ((e i : OE E) : Qp p) := by
  have h1 : LinearIndependent ℤ_[p] fun i => ((e i : OE E) : Qp p) := by
    have := e.linearIndependent.map' ((Algebra.linearMap (OE E) (Qp p)).restrictScalars ℤ_[p])
      (LinearMap.ker_eq_bot.2 (fun a b h => Subtype.ext h))
    exact this
  exact (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 h1

variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

theorem ex_G : ∃ G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p,
    (∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) ∧ IsUnit (G (tB p _)) ∧
    (∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) ∧ (∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z)) ∧
    Function.Injective G := by
  obtain ⟨G, a1, a2, a3, a4⟩ := FrobeniusMatrixComparison.psi_phi (p := p) E
  obtain ⟨o, ho⟩ : ∃ o : OE E ⊗[ℤ_[p]] Acris p →+* Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE E).val cB).toRingHom, fun _ _ => rfl⟩
  have h1 : ∀ g x, o (coeffTensorMap _ (eA (good_σ g)) x) = algClosureTensorMap (σB g) (o x) := fun g x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, σB, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  have h2 : ∀ x, o (coeffTensorMap _ (eA good_φ) x) = algClosureTensorMap φB (o x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, φB, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p, ∀ z, F (mB p _ z) = o (G z) :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE E)) (g := o.comp G) (by rw [map_natCast]; exact p_unit_T),
      IsLocalization.Away.lift_eq _ _⟩
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (acris_eq_zero_of_p_mul_eq_zero₂ (p := p))
  have hmx : ∀ z : AmaxWithCoefficients p ℤ_[p], G ((mx (Algebra.ofId ℤ_[p] (OE E))).M z) = 1 ⊗ₜ psM z := fun z =>
    amax_ringHom_ext ht (fun x hx => haus_dvd _ hx) (G.comp (mx (Algebra.ofId ℤ_[p] (OE E))).M)
      (Algebra.TensorProduct.includeRight.toRingHom.comp psM) (fun b => by
        simp only [RingHom.comp_apply]
        rw [Mor.M_alg, Mor.morphism_map_ainf, a2, frobeniusAmaxToAcris_ainf]
        rfl) z
  have hJ : ∀ y : BmaxPlusWithCoefficients p ℤ_[p], F ((mx (Algebra.ofId ℤ_[p] (OE E))).B y) = bcrisIncludeRight (psB y) := fun y =>
    RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p]))
      (j := F.comp (mx (Algebra.ofId ℤ_[p] (OE E))).B) (k := bcrisIncludeRight.comp psB) (RingHom.ext fun z => by
        simp only [RingHom.comp_apply]
        rw [Mor.B_alg, hF, hmx, ho, frobeniusBmaxToBcris_amax]
        rfl)) y
  refine ⟨F, fun a => (hF (aM p _ (aR p _ a))).trans (by rw [a1, ho, map_one]; rfl), ?_, fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mσ _ g).B)
      (k := (algClosureTensorMap (σB g)).toRingHom.comp F) (RingHom.ext fun z => ?_)), RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mφ p _).B)
      (k := (algClosureTensorMap φB).toRingHom.comp F) (RingHom.ext fun z => ?_)), ?_⟩
  · rw [((t_mu (A := OE E)).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a3, h1]; rfl
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a4, h2]; rfl
  · have hA : FF p (OE E) := BreuilKisin.PointClosedness.ffO inferInstance
    have := hA.1; have := hA.2
    let e := Module.finBasis ℤ_[p] (OE E)
    have hB := ((BreuilKisin.fn p) (OE E) hA).2 _ e
    refine (injective_iff_map_eq_zero F).2 fun x hx => ?_
    obtain ⟨b, rfl⟩ := hB.B.2 x
    have hp : IsUnit (p : Bcris p) := PeriodModulesAndTowers.PeriodRingRegularity.isUnit_p_bcris
    have hb : ∀ j, b j = 0 := fun j => by
      obtain ⟨l, hl⟩ := ex_dual _ (linearIndependent_integral_basis E e) j
      have := congrArg (L hp l) hx
      simp only [map_sum, map_mul, map_zero] at this
      have ee : ∀ i, L hp l (F (aB (OE E) (e i)) * F ((mx (Algebra.ofId ℤ_[p] (OE E))).B (b i))) =
          qm hp (l ((e i : OE E) : Qp p)) * psB (b i) := fun i => by
        rw [hJ]
        change L hp l (F (rB p _ (aR p _ (e i))) * _) = _
        have ea : F (rB p _ (aR p _ (e i))) = ((e i : OE E) : Qp p) ⊗ₜ[ℤ_[p]] (1 : Bcris p) :=
          (hF (aM p _ (aR p _ (e i)))).trans (by rw [a1, ho, map_one])
        rw [ea]
        change L hp l (_ * (1 ⊗ₜ[ℤ_[p]] psB (b i))) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, L_t]
      simp only [ee, hl] at this
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [if_neg hi, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ j) h), if_pos rfl, map_one, one_mul] at this
      exact frobeniusBmaxToBcris_injective (by rw [this, map_zero])
    have : b = 0 := funext hb
    subst this
    simp

end
end IntegralDualBasis
end PeriodModule
end
section

open PadicHodge BreuilKisin

namespace PeriodModule
namespace PeriodRingFixedPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_p_pow_mul_eq_of_invariant_of_frobenius_fixed {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (b : BmaxPlusWithCoefficients p ℤ_[p])
    (hg : ∀ g ∈ H, gB ℤ_[p] g b = b) (hf : fB ℤ_[p] b = b) :
    ∃ (c : ℕ) (z : ℤ_[p]), (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ c * b = aB ℤ_[p] z := by
  have hK := RankOnePeriodScalar.gal_eq H hH
  have hIv := BreuilKisin.iv' p ℤ_[p] (IntermediateField.fixedField H) BreuilKisin.GaloisInvariantsOfPeriods.padicInt_isFiniteFlatAlgebra (PadicHodge.fin_fixed H hH)
  obtain ⟨b', ⟨c, hc⟩, e⟩ := hIv.B 0 b fun g hg' => by
    rw [hK] at hg'; rw [pow_zero, one_mul]; exact hg g hg'
  rw [pow_zero, one_mul] at e
  subst e
  have key : ∀ y ∈ AddSubgroup.closure {y | ∃ a, ∃ w ∈ WittResidueFieldSet (IntermediateField.fixedField H),
      y = aB ℤ_[p] a * iB ℤ_[p] w}, ∃ w ∈ WittResidueFieldSet (IntermediateField.fixedField H), y = iB ℤ_[p] w := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, w, hw, rfl⟩ := hy
      refine ⟨algebraMap _ _ a * w, BreuilKisin.GaloisInvariantsOfPeriods.mem_wittSubring_iff.1 (mul_mem ?_ (BreuilKisin.GaloisInvariantsOfPeriods.mem_wittSubring_iff.2 hw)), ?_⟩
      · exact BreuilKisin.GaloisInvariantsOfPeriods.mem_wittSubring_iff.2 (BreuilKisin.ART.algebraMap_padicInt_mem_Wk _ a)
      · rw [map_mul, BreuilKisin.E.a_i]
    | zero => exact ⟨0, BreuilKisin.GaloisInvariantsOfPeriods.mem_wittSubring_iff.1 (zero_mem _), (map_zero _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨w', hw', rfl⟩ := hy
      exact ⟨w + w', BreuilKisin.GaloisInvariantsOfPeriods.mem_wittSubring_iff.1 (add_mem (BreuilKisin.GaloisInvariantsOfPeriods.mem_wittSubring_iff.2 hw) (BreuilKisin.GaloisInvariantsOfPeriods.mem_wittSubring_iff.2 hw')), (map_add _ _ _).symm⟩
    | neg x _ hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact ⟨-w, BreuilKisin.GaloisInvariantsOfPeriods.mem_wittSubring_iff.1 (neg_mem (BreuilKisin.GaloisInvariantsOfPeriods.mem_wittSubring_iff.2 hw)), (map_neg _ _).symm⟩
  obtain ⟨w, -, hw⟩ := key _ hc
  have hφ : φA w = w := by
    refine BreuilKisin.GaloisInvariantsOfPeriods.injective_iB ?_
    have := congrArg (fB ℤ_[p]) hw
    rw [map_mul, map_pow, map_natCast, hf, hw] at this
    rw [this]
    exact (BreuilKisin.GaloisInvariantsOfPeriods.B_i (mφ p ℤ_[p]) w).symm
  obtain ⟨z, rfl⟩ := (PadicHodge.ai (p := p)).fix w hφ
  exact ⟨c, z, by rw [hw, BreuilKisin.E.a_i]⟩

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem a_fix (hA : FF p A) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (y : BmaxPlusWithCoefficients p A)
    (hg : ∀ g ∈ H, gB A g y = y) (hf : fB A y = y) :
    ∃ (c : ℕ) (a : A), (p : BmaxPlusWithCoefficients p A) ^ c * y = aB A a := by
  have := hA.1; have := hA.2
  let e := Module.finBasis ℤ_[p] A
  have hF := ((BreuilKisin.fn p) A hA).2 _ e
  obtain ⟨b, rfl⟩ := hF.B.2 y
  have hb : ∀ i, ∀ g ∈ H, gB ℤ_[p] g (b i) = b i := fun i g hg' => by
    have e1 : (fun b : Fin _ → BmaxPlusWithCoefficients p ℤ_[p] => ∑ i, aB A (e i) * (mx (Algebra.ofId ℤ_[p] A)).B (b i))
        (fun i => gB ℤ_[p] g (b i)) = (fun b : Fin _ → BmaxPlusWithCoefficients p ℤ_[p] => ∑ i, aB A (e i) *
          (mx (Algebra.ofId ℤ_[p] A)).B (b i)) b := by
      refine Eq.trans ?_ (hg g hg')
      simp only [map_sum, map_mul, FrobeniusFixedPeriods.galoisAction_coeff_eq, FrobeniusFixedPeriods.gB_mx_ofId_comm]
    exact congrFun (hF.B.1 e1) i
  have hbf : ∀ i, fB ℤ_[p] (b i) = b i := fun i => by
    have e1 : (fun b : Fin _ → BmaxPlusWithCoefficients p ℤ_[p] => ∑ i, aB A (e i) * (mx (Algebra.ofId ℤ_[p] A)).B (b i))
        (fun i => fB ℤ_[p] (b i)) = (fun b : Fin _ → BmaxPlusWithCoefficients p ℤ_[p] => ∑ i, aB A (e i) *
          (mx (Algebra.ofId ℤ_[p] A)).B (b i)) b := by
      refine Eq.trans ?_ hf
      simp only [map_sum, map_mul, BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient, FrobeniusFixedPeriods.frobenius_baseChange_ofId]
    exact congrFun (hF.B.1 e1) i
  choose c z hcz using fun i => exists_p_pow_mul_eq_of_invariant_of_frobenius_fixed hH (b i) (hb i) (hbf i)
  have hle : ∀ i, c i ≤ ∑ j, c j := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
  have hpi : ∀ i, (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ (∑ j, c j) * b i = aB ℤ_[p] ((p : ℤ_[p]) ^ (∑ j, c j - c i) * z i) :=
    fun i => by
      rw [← Nat.sub_add_cancel (hle i), pow_add, mul_assoc, hcz i, map_mul, map_pow, map_natCast,
        Nat.add_sub_cancel]
  refine ⟨∑ j, c j, ∑ i, e i * algebraMap ℤ_[p] A ((p : ℤ_[p]) ^ (∑ j, c j - c i) * z i), ?_⟩
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrArg (mx (Algebra.ofId ℤ_[p] A)).B (hpi i)
  rw [map_mul, map_pow, map_natCast, BreuilKisin.GaloisInvariantsOfPeriods.B_a] at h1
  have h2 : (mx (Algebra.ofId ℤ_[p] A)).x ((p : ℤ_[p]) ^ (∑ j, c j - c i) * z i) =
      algebraMap ℤ_[p] A ((p : ℤ_[p]) ^ (∑ j, c j - c i) * z i) := rfl
  rw [h2] at h1
  rw [map_mul, ← h1]
  ring

end
end PeriodRingFixedPoints
end PeriodModule
end
