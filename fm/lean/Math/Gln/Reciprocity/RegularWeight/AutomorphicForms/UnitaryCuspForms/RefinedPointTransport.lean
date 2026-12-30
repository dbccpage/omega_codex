import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.WeylInvariantProducts
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
section

open Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal)
open AutomorphyLiftingStatement (Ql)
open scoped Classical

noncomputable section
namespace Classicality
namespace RankTransportTelescoping
def trG {K : Type} [CommRing K] {a b : ℕ} (h : a = b) (x : GL (Fin b) K) : GL (Fin a) K := by subst h; exact x

theorem trG_val_apply {K : Type} [CommRing K] {a b : ℕ} (h : a = b) (x : GL (Fin b) K) (i j : Fin a) :
    (trG h x).val i j = x.val (i.cast h) (j.cast h) := by subst h; rfl

theorem trG_trace {K : Type} [CommRing K] {a b : ℕ} (h : a = b) (x : GL (Fin b) K) :
    (trG h x).val.trace = x.val.trace := by subst h; rfl

theorem refPt_tr {p : ℕ} [Fact p.Prime] {H : Subgroup (PadicHodge.Γ p)} {f a b : ℕ} (h : a = b) {W : PadicHodge.Γ p → Fin b → ℤ}
    {α : Fin b → Ql p} {ρ : PadicHodge.LRep p b} (hR : IsRefinedCrystallinePoint H f W α ρ) :
    IsRefinedCrystallinePoint H f (fun δ i => W δ (i.cast h)) (fun i => α (i.cast h)) (fun g => trG h (ρ g)) := by
  subst h; exact hR

theorem seqG_transport {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] {U : Ultrafilter ℕ} {S : ℕ → Set (Pl L)} {a b : ℕ}
    (h : a = b) {r : (ℕ → G) → GL (Fin b) (Ql l)} (hr : IsInternalSequenceRep L U S r) : IsInternalSequenceRep L U S (fun γ => trG h (r γ)) := by
  subst h; exact hr

theorem trAt_tr {L : Fld} [NumberField L] [IsCMField L] {p : ℕ} [Fact p.Prime] {a b : ℕ} (h : a = b)
    {S : ℕ → Finset (Pl L)} {A : Set (Pl L)} {y : (∀ n, UnitaryTraceFormula.Ix b (S n)) → Ql p} {r : (ℕ → G) → GL (Fin b) (Ql p)}
    (hr : TrAt S A y r) :
    TrAt S A (fun w => y fun n => ((w n).1, (w n).2.cast (by rw [h]))) (fun γ => trG h (r γ)) := by
  subst h; exact hr

theorem sw_comp_cast {a b : ℕ} (h : a = b) (w : Fin b → ℤ) (i : ℕ) : PeriodModule.partialWeightSum (fun j : Fin a => w (j.cast h)) i = PeriodModule.partialWeightSum w i := by
  subst h; rfl

theorem prod_tr {K : Type} [CommMonoid K] {a b : ℕ} (h : a = b) (α : Fin b → K) (i : ℕ) :
    (∏ j : Fin a, if j.val < i then α (j.cast h) else 1) = ∏ j : Fin b, if j.val < i then α j else 1 := by
  subst h; rfl

theorem prod_range_ite {K : Type} [CommMonoid K] (g : ℕ → K) {i N : ℕ} (hi : i ≤ N) :
    (∏ j ∈ Finset.range N, if j < i then g j else 1) = ∏ j ∈ Finset.range i, g j := by
  rw [← Finset.prod_filter]
  congr 1
  ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem prod_range_div {K : Type} [Field K] (u : ℕ → K) (i : ℕ) (hu : ∀ j ≤ i, u j ≠ 0) :
    (∏ j ∈ Finset.range i, u (j + 1) / u j) = u i / u 0 := by
  induction i with
  | zero => simp [div_self (hu 0 le_rfl)]
  | succ i ih =>
    rw [Finset.prod_range_succ, ih fun j hj => hu j (by omega)]
    have : u i ≠ 0 := hu i (by omega)
    field_simp

theorem prod_ite_div_telescope {K : Type} [Field K] {N : ℕ} (u : ℕ → K) {i : ℕ} (hi : i ≤ N) (hu : ∀ j ≤ i, u j ≠ 0) :
    (∏ j : Fin N, if j.val < i then u (j.val + 1) / u j.val else 1) = u i / u 0 := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < i then u (j + 1) / u j else 1), prod_range_ite _ hi,
    prod_range_div u i hu]
end RankTransportTelescoping
end Classicality
end
end
section

open Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal Qb Zb)
open AutomorphyLiftingStatement (Ql)
open scoped Classical

noncomputable section
namespace Classicality
namespace PointKernelMembership
theorem htW_eq_of_sameK {L : Fld} [NumberField L] [IsCMField L] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ}
    (wt : (L →+* ℂ) → Fin N → ℤ) (j : Qb →+* Ql p) (P : Ideal Zb) {δ δ' : PadicHodge.Γ p}
    (h : SameFixedFieldEmbedding (PadicHodge.localGaloisComap j L P) δ δ') : htW ι wt j δ = htW ι wt j δ' := by
  have key : ∀ x : L, δ (j (algebraMap L Qb x)) = δ' (j (algebraMap L Qb x)) := by
    intro x
    apply h
    intro g hg
    have hgal : PadicHodge.res j g ∈ Gal L := (Subgroup.mem_comap.1 hg).2
    rw [← PadicHodge.res_spec]
    congr 1
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgal _ x.2
  have e : NonPolarizableAndCovers.emb ι L ((δ : Ql p →+* Ql p).comp j) = NonPolarizableAndCovers.emb ι L ((δ' : Ql p →+* Ql p).comp j) := by
    ext x
    simp only [NonPolarizableAndCovers.emb, RingHom.comp_apply]
    exact congrArg ι (key x)
  funext l
  simp only [htW, e]

theorem cusp_a {L : Fld} [NumberField L] [IsCMField L] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N : ℕ} {U : Ultrafilter ℕ}
    {S : ℕ → Finset (Pl L)} {v : Pl L} {wt : (L →+* ℂ) → Fin N → ℤ} {κ : Ql p} {y : (∀ n, UnitaryTraceFormula.Ix N (S n)) → Ql p}
    {a : ℕ → Ql p} (h : CuspLim ι U S v wt κ y a) (e : ℕ) : ‖a e‖ ≤ 1 := by
  obtain ⟨⟨E, -, -, ha⟩, -⟩ := h
  exact (LocalLiftingRing.mem_coefficientRing_iff.1 (ha e)).2

theorem ex_small {l : ℕ} [Fact l.Prime] (S : Finset (Ql l)) (hS : ∀ x ∈ S, x ≠ 0) :
    ∃ N₂ : ℕ, ∀ x ∈ S, ‖(l : Ql l)‖ ^ N₂ < ‖x‖ := by
  have h : ∀ x ∈ S, ∃ n : ℕ, ‖(l : Ql l)‖ ^ n < ‖x‖ := fun x hx =>
    exists_pow_lt_of_lt_one (norm_pos_iff.2 (hS x hx)) LocalLiftingRing.norm_l
  choose! n hn using h
  exact ⟨∑ x ∈ S, n x, fun x hx => lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx)) (hn x hx)⟩

theorem weights_eventually_regular (hS : T.SidonMultisetUnique) {N : ℕ} (s : Fin N → ℤ) (hs : StrictMono s)
    (hsid : ∀ n : Fin N → ℕ, ∑ i, n i = N → ∑ i, (n i : ℤ) * s i = ∑ i, s i → n = 1) (K : Finset (Fin N → ℤ)) :
    ∀ᶠ M' : ℕ in atTop, ∀ κ ∈ K, StrictMono (fun i => κ i + (M' : ℤ) * s i) ∧
      ∀ n : Fin N → ℕ, ∑ i, n i = N → ∑ i, (n i : ℤ) * (κ i + M' * s i) = ∑ i, (κ i + M' * s i) → n = 1 := by
  rw [Filter.eventually_all_finset]
  intro κ _
  have h2 : ∀ᶠ M' : ℕ in atTop, 2 * ∑ i, |κ i| < (M' : ℤ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [hS N κ s hsid, h2] with M' hM hB
  refine ⟨?_, fun n hn he => hM 0 (by simp) n hn (by rw [he]; simp)⟩
  intro i j hij
  have hsij : s i + 1 ≤ s j := hs hij
  have hi : |κ i| ≤ ∑ t, |κ t| := Finset.single_le_sum (f := fun t => |κ t|) (fun t _ => abs_nonneg _) (Finset.mem_univ i)
  have hj : |κ j| ≤ ∑ t, |κ t| := Finset.single_le_sum (f := fun t => |κ t|) (fun t _ => abs_nonneg _) (Finset.mem_univ j)
  have h0 : (0 : ℤ) ≤ M' := by positivity
  have a1 := neg_abs_le (κ j)
  have a2 := le_abs_self (κ i)
  have hs0 : (0 : ℤ) ≤ ∑ t, |κ t| := Finset.sum_nonneg fun t _ => abs_nonneg _
  have hm := mul_le_mul_of_nonneg_left hsij h0
  show κ i + (M' : ℤ) * s i < κ j + M' * s j
  linarith
theorem ker_sk {l : ℕ} [Fact l.Prime] {R T : Type} [CommRing R] [CommRing T] (α : R →+* T) (y : T →+* Ql l) (x : R)
    (k : ℕ) (hx : y (α x) = (l : Ql l) ^ k) : α (x - (l : R) ^ k) ∈ RingHom.ker y := by
  rw [RingHom.mem_ker, map_sub, map_sub, hx, map_pow, map_pow, map_natCast, map_natCast, sub_self]

theorem l_cyclotomicLogKernel {l : ℕ} [hl : Fact l.Prime] {T : Type} [CommRing T] (y : T →+* Ql l) : (l : T) ∉ RingHom.ker y := by
  rw [RingHom.mem_ker, map_natCast]; exact Nat.cast_ne_zero.2 hl.out.ne_zero
end PointKernelMembership
end Classicality
end
end
section

open NumberField Filter Polynomial
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SphericalHeckeProperties

def ThetaUnitRelations (L : Fld) [NumberField L] (v : Pl L) (N : ℕ)
    (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ)) : Prop :=
  (∀ i : Fin N, a.op ((MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin N ⊕ Fin N) ℚ) *
      (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin N ⊕ Fin N) ℚ)) - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal) ∧
  ∀ i ≤ N, a.op (∏ b : Fin N, if b.val < i then (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin N ⊕ Fin N) ℚ) else 1) -
      ((Ideal.absNorm v.asIdeal : ℚ) ^ (i * (i - 1) / 2)) • ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v N) (UnitaryTraceFormula.tk v N i) ∈
    (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal

def IwahoriHeckeActionExists : Prop := ∀ (L : Fld) [NumberField L] (v : Pl L) (N : ℕ), ∃ a, ThetaUnitRelations L v N a

def SymmetricFunctionsCentralModIdeal : Prop := ∀ (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) a, ThetaUnitRelations L v N a →
  ∀ i ≤ N, ∀ y ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke,
    a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) * y -
      y * a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) ∈
    (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal

def CentralMemSphericalIdealizer : Prop := ∀ (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) (z : MonoidAlgebra ℚ (GLv (Fin N) v)),
  z ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke →
  (∀ y ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke, z * y - y * z ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal) →
  z ∈ (ArithmeticGroupCohomology.Level.triv ℚ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))).hecke

def SphericalHeckeActsBySatake : Prop := ∀ (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) a, ThetaUnitRelations L v N a →
  ∀ i ≤ N, ∀ ρ : AutomorphicComparison.Rp (GLv (Fin N) v), ρ.Good → ρ.Sph → ∀ y, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), ρ.π k y = y) →
    ((a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i))).coeff.sum
        fun g c => (c : ℂ) • ρ.π g y) =
      (((AutomorphicTensorProduct.sat ρ).map fun α => (SymplecticTransfer.qv v : ℂ) ^ (((N : ℂ) - 1) / 2) * α).esymm i) • y

def TwistedDiscriminantPowMemSphericalIdeal : Prop := ∀ (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) a, ThetaUnitRelations L v N a →
  ∃ (r : ℕ) (h h' : Fin r → MonoidAlgebra ℚ (GLv (Fin N) v)) (e : ℕ),
    (∀ k, h k ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke ∧ h' k ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke) ∧
    a.op ((∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag,
        ((MvPolynomial.X (Sum.inl z.1) : MvPolynomial (Fin N ⊕ Fin N) ℚ) -
          (Ideal.absNorm v.asIdeal : ℚ) • (MvPolynomial.X (Sum.inl z.2) : MvPolynomial (Fin N ⊕ Fin N) ℚ))) ^ e) -
      ∑ k, h k * (∑ᶠ x ∈ {x : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N | x.out ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)}, MonoidAlgebra.single x.out (1 : ℚ)) * h' k ∈
      (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal

end SphericalHeckeProperties
end Classicality
end
end
section

open scoped Classical
open AdelicSymplecticBasics (Pl Fv)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralSphericalIdealizer
variable {G : Type} [Group G]

abbrev gk (k : G) : MonoidAlgebra ℚ G := MonoidAlgebra.single k 1 - 1

theorem gen_eq (H : Subgroup G) (k : H) :
    MonoidAlgebra.single k.1 (1 : ℚ) - MonoidAlgebra.single 1 ((ArithmeticGroupCohomology.Level.triv ℚ H).χ k).val = gk k.1 := by
  simp [ArithmeticGroupCohomology.Level.triv, gk, MonoidAlgebra.one_def]
  rfl

theorem gk_mem_ideal {H : Subgroup G} {k : G} (hk : k ∈ H) : gk k ∈ (ArithmeticGroupCohomology.Level.triv ℚ H).ideal := by
  rw [← gen_eq H ⟨k, hk⟩]
  exact Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩

theorem ideal_ind {H : Subgroup G} {P : MonoidAlgebra ℚ G → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ a, ∀ k ∈ H, P (a * gk k)) : ∀ x ∈ (ArithmeticGroupCohomology.Level.triv ℚ H).ideal, P x := by
  intro x hx
  suffices ∀ b, P (b * x) by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    intro b
    have := hgen b k.1 k.2
    rw [← gen_eq H k] at this
    exact this
  | zero => intro b; simpa using h0
  | add x y _ _ hx hy => intro b; rw [mul_add]; exact hadd _ _ (hx b) (hy b)
  | smul a x _ ih => intro b; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem ideal_mono {I K : Subgroup G} (hIK : I ≤ K) : (ArithmeticGroupCohomology.Level.triv ℚ I).ideal ≤ (ArithmeticGroupCohomology.Level.triv ℚ K).ideal :=
  fun x hx => ideal_ind (H := I) (Submodule.zero_mem _) (fun _ _ => add_mem)
    (fun a k hk => Ideal.mul_mem_left _ a (gk_mem_ideal (hIK hk))) x hx

theorem hecke_of {H : Subgroup G} {t : MonoidAlgebra ℚ G} (h : ∀ k ∈ H, gk k * t ∈ (ArithmeticGroupCohomology.Level.triv ℚ H).ideal) :
    t ∈ (ArithmeticGroupCohomology.Level.triv ℚ H).hecke := fun x hx =>
  ideal_ind (H := H) (P := fun x => x * t ∈ (ArithmeticGroupCohomology.Level.triv ℚ H).ideal) (by simp) (fun x y hx hy => by rw [add_mul]; exact add_mem hx hy)
    (fun a k hk => by rw [mul_assoc]; exact Ideal.mul_mem_left _ a (h k hk)) x hx


section avg
variable {I K : Subgroup G} [Finite (K ⧸ I.subgroupOf K)]

instance fintype_quotient_subgroupOf : Fintype (K ⧸ I.subgroupOf K) := Fintype.ofFinite _

def eAvg (I K : Subgroup G) [Finite (K ⧸ I.subgroupOf K)] : MonoidAlgebra ℚ G :=
  ∑ c : K ⧸ I.subgroupOf K, MonoidAlgebra.single ((Quotient.out c : K) : G) 1

theorem left_perm {k : G} (hk : k ∈ K) : gk k * eAvg I K ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  set k' : K := ⟨k, hk⟩
  have hperm : ∑ c : K ⧸ I.subgroupOf K, MonoidAlgebra.single ((Quotient.out (k' • c) : K) : G) (1 : ℚ) =
      ∑ c : K ⧸ I.subgroupOf K, MonoidAlgebra.single ((Quotient.out c : K) : G) 1 :=
    Fintype.sum_equiv (MulAction.toPerm k') _ _ (fun c => rfl)
  have e : gk k * eAvg I K = ∑ c : K ⧸ I.subgroupOf K, (MonoidAlgebra.single (k * ((Quotient.out c : K) : G)) (1 : ℚ) -
      MonoidAlgebra.single ((Quotient.out (k' • c) : K) : G) 1) := by
    rw [Finset.sum_sub_distrib, hperm, eAvg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [gk, sub_mul, MonoidAlgebra.single_mul_single]
  rw [e]
  refine Submodule.sum_mem _ fun c _ => ?_
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (I.subgroupOf K) (k' * Quotient.out c)
  have hc : k' • c = ((k' * Quotient.out c : K) : K ⧸ I.subgroupOf K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [hc, hh]
  have e2 : MonoidAlgebra.single (k * ((Quotient.out c : K) : G)) (1 : ℚ) -
      MonoidAlgebra.single (((k' * Quotient.out c * h : K)) : G) 1 =
      MonoidAlgebra.single (((k' * Quotient.out c * h : K)) : G) 1 * gk (((h⁻¹ : I.subgroupOf K) : K) : G) := by
    simp [gk, mul_sub, MonoidAlgebra.single_mul_single, mul_assoc, k']
  rw [e2]
  exact Ideal.mul_mem_left _ _ (gk_mem_ideal (Subgroup.mem_subgroupOf.1 (h⁻¹).2))

theorem eAvg_mem (hIK : I ≤ K) : eAvg I K ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke :=
  hecke_of fun k hk => left_perm (hIK hk)

theorem z_avg (z : MonoidAlgebra ℚ G) :
    z * eAvg I K - (Fintype.card (K ⧸ I.subgroupOf K) : ℚ) • z ∈ (ArithmeticGroupCohomology.Level.triv ℚ K).ideal := by
  have e : z * eAvg I K - (Fintype.card (K ⧸ I.subgroupOf K) : ℚ) • z =
      ∑ c : K ⧸ I.subgroupOf K, z * gk ((Quotient.out c : K) : G) := by
    simp only [eAvg, gk, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_one, Finset.sum_const,
      Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [e]
  exact Submodule.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (gk_mem_ideal (Quotient.out c).2)

theorem mem_hecke_of_central (hIK : I ≤ K) {z : MonoidAlgebra ℚ G} (hz : z ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke)
    (hc : ∀ y ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke, z * y - y * z ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) :
    z ∈ (ArithmeticGroupCohomology.Level.triv ℚ K).hecke := by
  refine hecke_of fun k hk => ?_
  set n : ℚ := (Fintype.card (K ⧸ I.subgroupOf K) : ℚ)
  have hn : n ≠ 0 := by
    have : 0 < Fintype.card (K ⧸ I.subgroupOf K) := Fintype.card_pos
    simp only [n]; positivity
  have e : n • (gk k * z) = gk k * (z * eAvg I K - eAvg I K * z) + (gk k * eAvg I K) * z -
      gk k * (z * eAvg I K - n • z) := by
    simp only [mul_sub, mul_smul_comm, mul_assoc]; abel
  have h1 : n • (gk k * z) ∈ (ArithmeticGroupCohomology.Level.triv ℚ K).ideal := by
    rw [e]
    refine sub_mem (add_mem ?_ ?_) (Ideal.mul_mem_left _ _ (z_avg z))
    · exact ideal_mono hIK (Ideal.mul_mem_left _ _ (hc _ (eAvg_mem hIK)))
    · exact ideal_mono hIK (hz _ (left_perm hk))
  have : gk k * z = n⁻¹ • (n • (gk k * z)) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [this, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ h1

end avg

theorem fin_idx {F : Type} [Field F] [NumberField F] (v : Pl F) (N : ℕ) :
    Finite (SymplecticTransfer.IntegralGLSubgroup v (Fin N) ⧸ (AutomorphicRepresentationsGL.Iw v N).subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) := by
  have : CompactSpace (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) := isCompact_iff_compactSpace.mp SymplecticTransfer.integralGLSubgroup_compact
  exact Subgroup.quotient_finite_of_isOpen _ (SimpleTraceFormula.Iw.I_open.preimage continuous_subtype_val)

theorem centralMemSphericalIdealizer_holds : SphericalHeckeProperties.CentralMemSphericalIdealizer := fun L _ v N z hz hc => by
  have := fin_idx v N
  exact mem_hecke_of_central SimpleTraceFormula.Iw.I_le hz hc


end CentralSphericalIdealizer
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace DoubleCosetElementConvolution
open EichlerShimuraIwahori.IwahoriHeckeStatements CentralSphericalIdealizer
variable {G : Type} [Group G] {I : Subgroup G}

def cosetSumElement (I : Subgroup G) (f : G → ℚ) : MonoidAlgebra ℚ G :=
  ∑ᶠ x : G ⧸ I, f (Quotient.out x) • MonoidAlgebra.single (Quotient.out x) (1 : ℚ)

def HasFiniteDoubleCosets (I : Subgroup G) : Prop := ∀ g : G, {c : G ⧸ I | ∃ u ∈ I, c = ((u * g : G) : G ⧸ I)}.Finite

theorem out_mk (x : G ⧸ I) : ((Quotient.out x : G) : G ⧸ I) = x := QuotientGroup.out_eq' x

theorem supp_fin (hI : HasFiniteDoubleCosets I) {f : G → ℚ} (hf : GoodK I f) : {x : G ⧸ I | f (Quotient.out x) ≠ 0}.Finite := by
  obtain ⟨-, S, hS⟩ := hf
  refine (S.finite_toSet.biUnion fun s _ => hI s).subset ?_
  intro x hx
  obtain ⟨s, hs, a, ha, b, hb, e⟩ := hS _ hx
  refine Set.mem_biUnion hs ⟨a, ha, ?_⟩
  calc x = ((Quotient.out x : G) : G ⧸ I) := (out_mk x).symm
    _ = ((a * s : G) : G ⧸ I) := by
      rw [e]
      exact QuotientGroup.eq.2 (by simpa [mul_assoc] using I.inv_mem hb)

def sup (hI : HasFiniteDoubleCosets I) {f : G → ℚ} (hf : GoodK I f) : Finset (G ⧸ I) := (supp_fin hI hf).toFinset

theorem cosetSumElement_eq_sum (hI : HasFiniteDoubleCosets I) {f : G → ℚ} (hf : GoodK I f) {T : Finset (G ⧸ I)} (hT : sup hI hf ⊆ T) :
    cosetSumElement I f = ∑ x ∈ T, f (Quotient.out x) • MonoidAlgebra.single (Quotient.out x) (1 : ℚ) := by
  refine finsum_eq_sum_of_support_subset _ fun x hx => hT ?_
  simp only [sup, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  intro h0
  exact hx (by simp [h0])

theorem cosetSumElement_eq_sum_of_support {f : G → ℚ} {T : Finset (G ⧸ I)} (hT : ∀ x, f (Quotient.out x) ≠ 0 → x ∈ T) :
    cosetSumElement I f = ∑ x ∈ T, f (Quotient.out x) • MonoidAlgebra.single (Quotient.out x) (1 : ℚ) := by
  refine finsum_eq_sum_of_support_subset _ fun x hx => hT x ?_
  intro h0
  exact hx (by simp [h0])

theorem mem_sup (hI : HasFiniteDoubleCosets I) {f : G → ℚ} (hf : GoodK I f) {x : G ⧸ I} (h : f (Quotient.out x) ≠ 0) :
    x ∈ sup hI hf := by
  simpa [sup] using h

theorem good_add {f g : G → ℚ} (hf : GoodK I f) (hg : GoodK I g) : GoodK I (f + g) := by
  obtain ⟨bf, Sf, hSf⟩ := hf
  obtain ⟨bg, Sg, hSg⟩ := hg
  refine ⟨fun a ha b hb x => by simp [bf a ha b hb, bg a ha b hb], Sf ∪ Sg, fun x hx => ?_⟩
  by_cases h : f x = 0
  · have : g x ≠ 0 := by simpa [h] using hx
    obtain ⟨s, hs, r⟩ := hSg x this
    exact ⟨s, Finset.mem_union_right _ hs, r⟩
  · obtain ⟨s, hs, r⟩ := hSf x h
    exact ⟨s, Finset.mem_union_left _ hs, r⟩

theorem good_smul (c : ℚ) {f : G → ℚ} (hf : GoodK I f) : GoodK I (c • f) := by
  obtain ⟨bf, Sf, hSf⟩ := hf
  refine ⟨fun a ha b hb x => by simp [bf a ha b hb], Sf, fun x hx => hSf x ?_⟩
  intro h0; exact hx (by simp [h0])

theorem good_one : GoodK I (doubleCosetIndicator₃ (A := ℚ) I 1) := by
  refine ⟨fun a ha b hb x => ?_, {1}, fun x hx => ?_⟩
  · simp only [doubleCosetIndicator₃]
    congr 1
    apply propext
    constructor
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a⁻¹ * a', I.mul_mem (I.inv_mem ha) ha', b' * b⁻¹, I.mul_mem hb' (I.inv_mem hb), by
        rw [show x = a⁻¹ * (a * x * b) * b⁻¹ by group, e]; group⟩
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a * a', I.mul_mem ha ha', b' * b, I.mul_mem hb' hb, by rw [e]; group⟩
  · have : ∃ a ∈ I, ∃ b ∈ I, x = a * 1 * b := by
      by_contra h; exact hx (by rw [doubleCosetIndicator₃, if_neg h])
    obtain ⟨a, ha, b, hb, e⟩ := this
    exact ⟨1, Finset.mem_singleton_self _, a, ha, b, hb, e⟩

theorem cosetSumElement_add (hI : HasFiniteDoubleCosets I) {f g : G → ℚ} (hf : GoodK I f) (hg : GoodK I g) :
    cosetSumElement I (f + g) = cosetSumElement I f + cosetSumElement I g := by
  have h1 : ∀ x, f (Quotient.out x) ≠ 0 → x ∈ sup hI hf ∪ sup hI hg := fun x h =>
    Finset.mem_union_left _ (mem_sup hI hf h)
  have h2 : ∀ x, g (Quotient.out x) ≠ 0 → x ∈ sup hI hf ∪ sup hI hg := fun x h =>
    Finset.mem_union_right _ (mem_sup hI hg h)
  have h3 : ∀ x, (f + g) (Quotient.out x) ≠ 0 → x ∈ sup hI hf ∪ sup hI hg := fun x h => by
    by_cases hx : f (Quotient.out x) = 0
    · exact h2 x (by simpa [hx] using h)
    · exact h1 x hx
  rw [cosetSumElement_eq_sum_of_support h1, cosetSumElement_eq_sum_of_support h2, cosetSumElement_eq_sum_of_support h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [add_smul]

theorem cosetSumElement_smul (c : ℚ) {f : G → ℚ} : cosetSumElement I (c • f) = c • cosetSumElement I f := by
  simp only [cosetSumElement, Pi.smul_apply, smul_eq_mul]
  rw [smul_finsum]
  simp [mul_smul]

theorem smul_mem_id {H : Subgroup G} (c : ℚ) {x : MonoidAlgebra ℚ G} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv ℚ H).ideal) :
    c • x ∈ (ArithmeticGroupCohomology.Level.triv ℚ H).ideal := by
  rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx

theorem smul_out (g : G) (x : G ⧸ I) : g • x = ((g * Quotient.out x : G) : G ⧸ I) := by
  conv_lhs => rw [← out_mk x]
  rfl

theorem shift {f : G → ℚ} (hr : ∀ x, ∀ b ∈ I, f (x * b) = f x) (T : Finset (G ⧸ I)) (g : G) :
    ∑ x ∈ T, f (Quotient.out x) • MonoidAlgebra.single (g * Quotient.out x) (1 : ℚ) -
      ∑ z ∈ T.map (MulAction.toPerm g : Equiv.Perm (G ⧸ I)).toEmbedding, f (g⁻¹ * Quotient.out z) • MonoidAlgebra.single (Quotient.out z) (1 : ℚ) ∈
    (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  rw [Finset.sum_map, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun x _ => ?_
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul I (g * Quotient.out x)
  simp only [Equiv.toEmbedding_apply, MulAction.toPerm_apply]
  rw [smul_out, hh, show g⁻¹ * (g * Quotient.out x * h) = Quotient.out x * h by group, hr _ _ h.2, ← smul_sub]
  refine smul_mem_id _ ?_
  have e : MonoidAlgebra.single (g * Quotient.out x) (1 : ℚ) - MonoidAlgebra.single (g * Quotient.out x * h) 1 =
      MonoidAlgebra.single (g * Quotient.out x * h) 1 * gk ((h : G)⁻¹) := by
    simp [gk, mul_sub, MonoidAlgebra.single_mul_single, mul_assoc]
  rw [e]
  exact Ideal.mul_mem_left _ _ (gk_mem_ideal (I.inv_mem h.2))

theorem left_mul (g : G) (f : G → ℚ) (T : Finset (G ⧸ I)) :
    MonoidAlgebra.single g (1 : ℚ) * ∑ x ∈ T, f (Quotient.out x) • MonoidAlgebra.single (Quotient.out x) (1 : ℚ) =
      ∑ x ∈ T, f (Quotient.out x) • MonoidAlgebra.single (g * Quotient.out x) (1 : ℚ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]

theorem cosetSumElement_mem_hecke (hI : HasFiniteDoubleCosets I) {f : G → ℚ} (hf : GoodK I f) : cosetSumElement I f ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke := by
  refine hecke_of fun i hi => ?_
  have hl : ∀ x, f (i⁻¹ * x) = f x := fun x => by simpa using hf.1 i⁻¹ (I.inv_mem hi) 1 I.one_mem x
  have hr : ∀ x, ∀ b ∈ I, f (x * b) = f x := fun x b hb => by simpa using hf.1 1 I.one_mem b hb x
  set T := sup hI hf
  have hS := shift hr T i
  have e2 : cosetSumElement I f = ∑ z ∈ T.map (MulAction.toPerm i : Equiv.Perm (G ⧸ I)).toEmbedding,
      f (i⁻¹ * Quotient.out z) • MonoidAlgebra.single (Quotient.out z) (1 : ℚ) := by
    simp only [hl]
    refine cosetSumElement_eq_sum_of_support fun (z : G ⧸ I) hz => Finset.mem_map.2 ⟨i⁻¹ • z, mem_sup hI hf ?_, smul_inv_smul i z⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul I (i⁻¹ * Quotient.out z)
    rwa [smul_out, hh, hr _ _ h.2, hl]
  have e1 : cosetSumElement I f = ∑ x ∈ T, f (Quotient.out x) • MonoidAlgebra.single (Quotient.out x) (1 : ℚ) :=
    cosetSumElement_eq_sum hI hf (subset_refl _)
  have : gk i * cosetSumElement I f = MonoidAlgebra.single i (1 : ℚ) * cosetSumElement I f - cosetSumElement I f := by
    simp [gk, sub_mul]
  rw [this]
  convert hS using 2
  · rw [e1, left_mul]

theorem mem_tr (hI : HasFiniteDoubleCosets I) {g : G → ℚ} (hg : GoodK I g) (x : G) {z : G ⧸ I}
    (hz : g (x⁻¹ * Quotient.out z) ≠ 0) : z ∈ (sup hI hg).map (MulAction.toPerm x : Equiv.Perm (G ⧸ I)).toEmbedding := by
  refine Finset.mem_map.2 ⟨x⁻¹ • z, mem_sup hI hg ?_, smul_inv_smul x z⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul I (x⁻¹ * Quotient.out z)
  rwa [smul_out, hh, (show ∀ y, g (y * h) = g y from fun y => by simpa using hg.1 1 I.one_mem h h.2 y)]

theorem cosetKernelConvolution_eq_sum (hI : HasFiniteDoubleCosets I) {f g : G → ℚ} (hf : GoodK I f) (w : G) :
    cosetKernelConvolution₂ I f g w = ∑ x ∈ sup hI hf, f (Quotient.out x) * g ((Quotient.out x)⁻¹ * w) := by
  refine finsum_eq_sum_of_support_subset _ fun x hx => mem_sup hI hf ?_
  intro h0; exact hx (by simp [h0])

theorem cosetSumElement_convolution_sub_mul_mem (hI : HasFiniteDoubleCosets I) {f g : G → ℚ} (hf : GoodK I f) (hg : GoodK I g) :
    cosetSumElement I (cosetKernelConvolution₂ I f g) - cosetSumElement I f * cosetSumElement I g ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  set Sf := sup hI hf
  set Sg := sup hI hg
  let Tx : G ⧸ I → Finset (G ⧸ I) := fun x => Sg.map (MulAction.toPerm (Quotient.out x) : Equiv.Perm (G ⧸ I)).toEmbedding
  set Tc := Sf.biUnion Tx
  have hB : cosetSumElement I (cosetKernelConvolution₂ I f g) = ∑ z ∈ Tc, cosetKernelConvolution₂ I f g (Quotient.out z) • MonoidAlgebra.single (Quotient.out z) (1 : ℚ) := by
    refine cosetSumElement_eq_sum_of_support fun z hz => ?_
    rw [cosetKernelConvolution_eq_sum hI hf] at hz
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact Finset.mem_biUnion.2 ⟨x, hx, mem_tr hI hg _ (right_ne_zero_of_mul hne)⟩
  have hD : ∀ x ∈ Sf, ∑ z ∈ Tc, g ((Quotient.out x)⁻¹ * Quotient.out z) • MonoidAlgebra.single (Quotient.out z) (1 : ℚ) =
      ∑ z ∈ Tx x, g ((Quotient.out x)⁻¹ * Quotient.out z) • MonoidAlgebra.single (Quotient.out z) (1 : ℚ) := by
    intro x hx
    refine (Finset.sum_subset (Finset.subset_biUnion_of_mem Tx hx) fun z _ hz => ?_).symm
    by_contra hne
    exact hz (mem_tr hI hg _ fun h0 => hne (by simp [h0]))
  have hC : cosetSumElement I (cosetKernelConvolution₂ I f g) = ∑ x ∈ Sf, f (Quotient.out x) •
      ∑ z ∈ Tx x, g ((Quotient.out x)⁻¹ * Quotient.out z) • MonoidAlgebra.single (Quotient.out z) (1 : ℚ) := by
    rw [hB]
    simp only [cosetKernelConvolution_eq_sum hI hf, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← hD x hx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_smul]
  have hE : cosetSumElement I f * cosetSumElement I g = ∑ x ∈ Sf, f (Quotient.out x) •
      ∑ y ∈ Sg, g (Quotient.out y) • MonoidAlgebra.single (Quotient.out x * Quotient.out y) (1 : ℚ) := by
    rw [cosetSumElement_eq_sum hI hf (subset_refl _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_mul_assoc, cosetSumElement_eq_sum hI hg (subset_refl _), left_mul]
  rw [hC, hE, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [← smul_sub]
  refine smul_mem_id _ ?_
  have := Submodule.neg_mem _ (shift (f := g) (fun y b hb => by simpa using hg.1 1 I.one_mem b hb y) Sg (Quotient.out x))
  rwa [neg_sub] at this

theorem cosetSumElement_indicator_one (hI : HasFiniteDoubleCosets I) : cosetSumElement I (doubleCosetIndicator₃ (A := ℚ) I 1) - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  set o : G := Quotient.out ((1 : G) : G ⧸ I)
  have ho : o ∈ I := by
    have := QuotientGroup.eq.1 (out_mk ((1 : G) : G ⧸ I))
    simpa [o] using this
  have hind : ∀ x : G, doubleCosetIndicator₃ (A := ℚ) I 1 x ≠ 0 → x ∈ I := fun x hx => by
    by_contra h
    refine hx (if_neg ?_)
    rintro ⟨a, ha, b, hb, rfl⟩
    exact h (by simpa using I.mul_mem ha hb)
  have e : cosetSumElement I (doubleCosetIndicator₃ (A := ℚ) I 1) = MonoidAlgebra.single o (1 : ℚ) := by
    rw [cosetSumElement_eq_sum_of_support (T := {((1 : G) : G ⧸ I)}) fun x hx => ?_]
    · rw [Finset.sum_singleton, doubleCosetIndicator₃, if_pos ⟨o, ho, 1, I.one_mem, by simp [o]⟩, one_smul]
    · have := hind _ hx
      rw [Finset.mem_singleton, ← out_mk x]
      exact QuotientGroup.eq.2 (by simpa using this)
  rw [e]
  exact gk_mem_ideal ho

end DoubleCosetElementConvolution
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IdealizerQuotientRepresentation
open EichlerShimuraIwahori.IwahoriHeckeStatements CentralSphericalIdealizer DoubleCosetElementConvolution
variable {G : Type} [Group G] (I : Subgroup G)

def idealInIdealizer : Submodule ℚ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke :=
  (((ArithmeticGroupCohomology.Level.triv ℚ I).ideal.restrictScalars ℚ)).comap (ArithmeticGroupCohomology.Level.triv ℚ I).hecke.val.toLinearMap

abbrev IdealizerModIdeal : Type := (ArithmeticGroupCohomology.Level.triv ℚ I).hecke ⧸ idealInIdealizer I

variable {I}
def lmul {e : MonoidAlgebra ℚ G} (he : e ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) :
    (ArithmeticGroupCohomology.Level.triv ℚ I).hecke →ₗ[ℚ] (ArithmeticGroupCohomology.Level.triv ℚ I).hecke where
  toFun y := ⟨e * y, Subalgebra.mul_mem _ he y.2⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' c a := Subtype.ext (mul_smul_comm _ _ _)

theorem lmul_le {e : MonoidAlgebra ℚ G} (he : e ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) : idealInIdealizer I ≤ (idealInIdealizer I).comap (lmul he) :=
  fun y hy => show e * (y : MonoidAlgebra ℚ G) ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal from Ideal.mul_mem_left _ e hy

def idealizerAction {e : MonoidAlgebra ℚ G} (he : e ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) : Module.End ℚ (IdealizerModIdeal I) :=
  Submodule.mapQ _ _ (lmul he) (lmul_le he)

theorem idealizerAction_mk {e : MonoidAlgebra ℚ G} (he : e ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) (y : (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) :
    idealizerAction he (Submodule.Quotient.mk y) = Submodule.Quotient.mk ⟨e * y, Subalgebra.mul_mem _ he y.2⟩ := rfl

theorem mk_eq {y w : (ArithmeticGroupCohomology.Level.triv ℚ I).hecke} (h : (y : MonoidAlgebra ℚ G) - w ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) :
    (Submodule.Quotient.mk y : IdealizerModIdeal I) = Submodule.Quotient.mk w :=
  (Submodule.Quotient.eq _).2 h

theorem idealizerAction_congr {e e' : MonoidAlgebra ℚ G} (he : e ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) (he' : e' ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke)
    (h : e - e' ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) : idealizerAction he = idealizerAction he' := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
  refine mk_eq ?_
  show e * (y : MonoidAlgebra ℚ G) - e' * y ∈ _
  rw [← sub_mul]
  exact y.2 _ h

theorem idealizerAction_one : idealizerAction (Subalgebra.one_mem (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) = 1 :=
  Submodule.linearMap_qext _ (LinearMap.ext fun y => congrArg Submodule.Quotient.mk (Subtype.ext (one_mul _)))

theorem idealizerAction_mul {e e' : MonoidAlgebra ℚ G} (he : e ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) (he' : e' ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) :
    idealizerAction he * idealizerAction he' = idealizerAction (Subalgebra.mul_mem _ he he') :=
  Submodule.linearMap_qext _ (LinearMap.ext fun y => congrArg Submodule.Quotient.mk (Subtype.ext (mul_assoc _ _ _).symm))

theorem idealizerAction_add {e e' : MonoidAlgebra ℚ G} (he : e ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) (he' : e' ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) :
    idealizerAction he + idealizerAction he' = idealizerAction (Subalgebra.add_mem _ he he') :=
  Submodule.linearMap_qext _ (LinearMap.ext fun y => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.mkQ_apply, idealizerAction_mk, ← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (add_mul _ _ _).symm))

theorem idealizerAction_smul (c : ℚ) {e : MonoidAlgebra ℚ G} (he : e ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) :
    c • idealizerAction he = idealizerAction (Subalgebra.smul_mem _ he c) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun y => by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.mkQ_apply, idealizerAction_mk, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (smul_mul_assoc _ _ _).symm))

section rep
variable (I) (hI : HasFiniteDoubleCosets I)

def kernelAction (f : G → ℚ) : Module.End ℚ (IdealizerModIdeal I) := if h : GoodK I f then idealizerAction (cosetSumElement_mem_hecke hI h) else 0

theorem kernelAction_eq {f : G → ℚ} (h : GoodK I f) : kernelAction I hI f = idealizerAction (cosetSumElement_mem_hecke hI h) := by rw [kernelAction, dif_pos h]

def idealizerHeckeModule₂ (H : Subgroup G) (e : H = I) (hc : ∀ f g : G → ℚ, GoodK I f → GoodK I g → GoodK I (cosetKernelConvolution₂ I f g)) :
    HeckeRingModule H ℚ (IdealizerModIdeal I) where
  rho := kernelAction I hI
  one := by
    subst e
    rw [kernelAction_eq _ hI good_one, ← idealizerAction_one]
    exact idealizerAction_congr _ _ (cosetSumElement_indicator_one hI)
  add f g hf hg := by
    subst e
    rw [kernelAction_eq _ hI (good_add hf hg), kernelAction_eq _ hI hf, kernelAction_eq _ hI hg, idealizerAction_add]
    exact idealizerAction_congr _ _ (by rw [cosetSumElement_add hI hf hg, sub_self]; exact Submodule.zero_mem _)
  smul c f hf := by
    subst e
    rw [kernelAction_eq _ hI (good_smul c hf), kernelAction_eq _ hI hf, idealizerAction_smul]
    exact idealizerAction_congr _ _ (by rw [cosetSumElement_smul, sub_self]; exact Submodule.zero_mem _)
  mul f g hf hg := by
    subst e
    rw [kernelAction_eq _ hI (hc f g hf hg), kernelAction_eq _ hI hf, kernelAction_eq _ hI hg, idealizerAction_mul]
    exact idealizerAction_congr _ _ (cosetSumElement_convolution_sub_mul_mem hI hf hg)

theorem idealizerHeckeModule_rho_mk (H : Subgroup G) (e : H = I) (hc) {f : G → ℚ} (hf : GoodK I f) (y : (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) :
    (idealizerHeckeModule₂ I hI H e hc).rho f (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨cosetSumElement I f * y, Subalgebra.mul_mem _ (cosetSumElement_mem_hecke hI hf) y.2⟩ := by
  show kernelAction I hI f _ = _
  rw [kernelAction_eq _ hI hf]; rfl

end rep

end IdealizerQuotientRepresentation
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace Classicality
namespace RightMultiplicationAction
open IdealizerQuotientRepresentation CentralSphericalIdealizer
variable {G : Type} [Group G] {I : Subgroup G}

def idealizerRightMul (y : (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) : (ArithmeticGroupCohomology.Level.triv ℚ I).hecke →ₗ[ℚ] (ArithmeticGroupCohomology.Level.triv ℚ I).hecke where
  toFun m := m * y
  map_add' a b := add_mul _ _ _
  map_smul' c a := smul_mul_assoc _ _ _

theorem idealInIdealizer_le_comap_rightMul (y : (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) : idealInIdealizer I ≤ (idealInIdealizer I).comap (idealizerRightMul y) :=
  fun m hm => show (m : MonoidAlgebra ℚ G) * y ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal from y.2 _ hm

def rmul (y : (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) : Module.End ℚ (IdealizerModIdeal I) := Submodule.mapQ _ _ (idealizerRightMul y) (idealInIdealizer_le_comap_rightMul y)

theorem rmul_mk (y m : (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) :
    rmul y (Submodule.Quotient.mk m) = Submodule.Quotient.mk (m * y) := rfl

theorem rmul_mul_idealizerAction_comm {e : MonoidAlgebra ℚ G} (he : e ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) (y : (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) :
    rmul y * idealizerAction he = idealizerAction he * rmul y :=
  Submodule.linearMap_qext _ (LinearMap.ext fun m => congrArg Submodule.Quotient.mk (Subtype.ext (mul_assoc _ _ _)))

abbrev Cen (I : Subgroup G) : Subalgebra ℚ (Module.End ℚ (IdealizerModIdeal I)) :=
  Subalgebra.centralizer ℚ (Set.range (rmul (I := I)))

theorem idealizerAction_mem_centralizer {e : MonoidAlgebra ℚ G} (he : e ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) : idealizerAction he ∈ Cen I := by
  rintro _ ⟨y, rfl⟩
  exact rmul_mul_idealizerAction_comm he y

def rep (E : Module.End ℚ (IdealizerModIdeal I)) : (ArithmeticGroupCohomology.Level.triv ℚ I).hecke :=
  Classical.choose (Submodule.Quotient.mk_surjective _ (E (Submodule.Quotient.mk 1)))

theorem rep_spec (E : Module.End ℚ (IdealizerModIdeal I)) : Submodule.Quotient.mk (rep E) = E (Submodule.Quotient.mk 1) :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective _ (E (Submodule.Quotient.mk 1)))

theorem eq_idealizerAction_of_mem_centralizer {E : Module.End ℚ (IdealizerModIdeal I)} (hE : E ∈ Cen I) : E = idealizerAction (rep E).2 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
  show E (Submodule.Quotient.mk m) = idealizerAction (rep E).2 (Submodule.Quotient.mk m)
  have h1 : (Submodule.Quotient.mk m : IdealizerModIdeal I) = rmul m (Submodule.Quotient.mk 1) := by
    rw [rmul_mk, one_mul]
  have h2 := congrArg (fun F : Module.End ℚ (IdealizerModIdeal I) => F (Submodule.Quotient.mk 1)) (hE (rmul m) ⟨m, rfl⟩)
  simp only [Module.End.mul_apply] at h2
  conv_lhs => rw [h1]
  rw [← h2, ← rep_spec, rmul_mk, idealizerAction_mk]
  rfl

theorem sub_mem_of {e e' : MonoidAlgebra ℚ G} (he : e ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) (he' : e' ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke)
    (h : idealizerAction he = idealizerAction he') : e - e' ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  have := congrArg (fun F : Module.End ℚ (IdealizerModIdeal I) => F (Submodule.Quotient.mk 1)) h
  simp only [idealizerAction_mk] at this
  have h3 := (Submodule.Quotient.eq _).1 this
  have h4 : (e * 1 - e' * 1 : MonoidAlgebra ℚ G) ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := h3
  simpa using h4

theorem idealizerAction_algebraMap (c : ℚ) :
    idealizerAction ((ArithmeticGroupCohomology.Level.triv ℚ I).hecke.algebraMap_mem c) = algebraMap ℚ (Module.End ℚ (IdealizerModIdeal I)) c := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, idealizerAction_mk, Module.algebraMap_end_apply,
    ← Submodule.Quotient.mk_smul]
  congr 1
  exact Subtype.ext (Algebra.smul_def c (m : MonoidAlgebra ℚ G)).symm

section poly
variable {σ : Type} (x : σ → (ArithmeticGroupCohomology.Level.triv ℚ I).hecke)
  (hx : ∀ s t, idealizerAction (x s).2 * idealizerAction (x t).2 = idealizerAction (x t).2 * idealizerAction (x s).2)

def idealizerActionRange : Set (Module.End ℚ (IdealizerModIdeal I)) := Set.range fun s => idealizerAction (x s).2

abbrev IdealizerActionAdjoin : Subalgebra ℚ (Module.End ℚ (IdealizerModIdeal I)) := Algebra.adjoin ℚ (idealizerActionRange x)

include hx in
theorem gens_comm : ∀ a ∈ idealizerActionRange x, ∀ b ∈ idealizerActionRange x, a * b = b * a := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  exact hx s t

abbrev crA : CommRing (IdealizerActionAdjoin x) := Algebra.adjoinCommRingOfComm ℚ (fun a ha b hb _ => gens_comm x hx a ha b hb)

def psi (p : MvPolynomial σ ℚ) : Module.End ℚ (IdealizerModIdeal I) :=
  letI := crA x hx
  (MvPolynomial.aeval (fun s => (⟨idealizerAction (x s).2, Algebra.subset_adjoin ⟨s, rfl⟩⟩ : IdealizerActionAdjoin x)) p).val

theorem psi_add (p q : MvPolynomial σ ℚ) : psi x hx (p + q) = psi x hx p + psi x hx q := by
  letI := crA x hx
  simp only [psi, map_add]; rfl

theorem psi_mul (p q : MvPolynomial σ ℚ) : psi x hx (p * q) = psi x hx p * psi x hx q := by
  letI := crA x hx
  simp only [psi, map_mul]; rfl

theorem psi_alg (c : ℚ) : psi x hx (algebraMap ℚ _ c) = algebraMap ℚ (Module.End ℚ (IdealizerModIdeal I)) c := by
  letI := crA x hx
  simp only [psi, AlgHom.commutes]; rfl

theorem psi_X (s : σ) : psi x hx (MvPolynomial.X s) = idealizerAction (x s).2 := by
  letI := crA x hx
  simp only [psi, MvPolynomial.aeval_X]

theorem psi_cen (p : MvPolynomial σ ℚ) : psi x hx p ∈ Cen I := by
  letI := crA x hx
  refine Algebra.adjoin_le ?_ (MvPolynomial.aeval (fun s => (⟨idealizerAction (x s).2, Algebra.subset_adjoin ⟨s, rfl⟩⟩ : IdealizerActionAdjoin x)) p).2
  rintro _ ⟨s, rfl⟩
  exact idealizerAction_mem_centralizer _

theorem psi_eq (p : MvPolynomial σ ℚ) : psi x hx p = idealizerAction (rep (psi x hx p)).2 := eq_idealizerAction_of_mem_centralizer (psi_cen x hx p)

def actOf : (ArithmeticGroupCohomology.Level.triv ℚ I).Act (MvPolynomial σ ℚ) where
  op p := (rep (psi x hx p)).val
  mem p := (rep (psi x hx p)).2
  add p q := sub_mem_of _ (Subalgebra.add_mem _ (rep _).2 (rep _).2) (by
    rw [← idealizerAction_add (rep _).2 (rep _).2, ← psi_eq, ← psi_eq, ← psi_eq, psi_add])
  mul p q := sub_mem_of _ (Subalgebra.mul_mem _ (rep _).2 (rep _).2) (by
    rw [← idealizerAction_mul (rep _).2 (rep _).2, ← psi_eq, ← psi_eq, ← psi_eq, psi_mul])
  alg c := sub_mem_of _ ((ArithmeticGroupCohomology.Level.triv ℚ I).hecke.algebraMap_mem c) (by
    rw [idealizerAction_algebraMap, ← psi_eq, psi_alg])

theorem actOf_act (p : MvPolynomial σ ℚ) : idealizerAction ((actOf x hx).mem p) = psi x hx p := (psi_eq x hx p).symm

theorem actOf_X (s : σ) : (actOf x hx).op (MvPolynomial.X s) - x s ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal :=
  sub_mem_of _ (x s).2 (by rw [actOf_act, psi_X])

end poly

end RightMultiplicationAction
end Classicality
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace Classicality
namespace IwahoriHeckeBaseAction
open EichlerShimuraIwahori.IwahoriHeckeStatements CentralSphericalIdealizer DoubleCosetElementConvolution IdealizerQuotientRepresentation RightMultiplicationAction LocalDataIwahori
variable {F : Type} [Field F] [NumberField F] (v : Pl F) (N : ℕ)

theorem iwahori_doubleCoset_finite₃ : HasFiniteDoubleCosets (AutomorphicRepresentationsGL.Iw v N) := fun g => UnitaryBaseChange.InertHeckeOperators.doubleCoset_cosets_finite SimpleTraceFormula.Iw.I_open SimpleTraceFormula.Iw.I_cpt g

section grp
variable {G : Type} [Group G] {I : Subgroup G}

theorem good_ind (δ : G) : GoodK I (doubleCosetIndicator₃ (A := ℚ) I δ) := by
  refine ⟨fun a ha b hb x => ?_, {δ}, fun x hx => ?_⟩
  · simp only [doubleCosetIndicator₃]
    congr 1
    apply propext
    constructor
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a⁻¹ * a', I.mul_mem (I.inv_mem ha) ha', b' * b⁻¹, I.mul_mem hb' (I.inv_mem hb), by
        rw [show x = a⁻¹ * (a * x * b) * b⁻¹ by group, e]; group⟩
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a * a', I.mul_mem ha ha', b' * b, I.mul_mem hb' hb, by rw [e]; group⟩
  · have : ∃ a ∈ I, ∃ b ∈ I, x = a * δ * b := by
      by_contra h; exact hx (by rw [doubleCosetIndicator₃, if_neg h])
    obtain ⟨a, ha, b, hb, e⟩ := this
    exact ⟨δ, Finset.mem_singleton_self _, a, ha, b, hb, e⟩

theorem mem_orbit_iff (δ : G) (x : G ⧸ I) :
    (∃ a ∈ I, ∃ b ∈ I, Quotient.out x = a * δ * b) ↔ x ∈ MulAction.orbit I (δ : G ⧸ I) := by
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [← out_mk x, e]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hb)
  · rintro ⟨a, rfl⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul I ((a : G) * δ)
    exact ⟨a, a.2, h, h.2, hh⟩

theorem cosetSumElement_indicator₂ (δ : G) : cosetSumElement I (doubleCosetIndicator₃ (A := ℚ) I δ) = ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id G) I δ := by
  rw [cosetSumElement, ArithmeticGroupCohomology.dbl]
  refine finsum_congr fun x => ?_
  rw [finsum_eq_if, doubleCosetIndicator₃]
  by_cases hx : x ∈ MulAction.orbit I (δ : G ⧸ I)
  · rw [if_pos ((mem_orbit_iff δ x).2 hx), if_pos hx, one_smul]; rfl
  · rw [if_neg (fun h => hx ((mem_orbit_iff δ x).1 h)), if_neg hx, zero_smul]

end grp

theorem lam_eq (j : ℕ) : uniformizerCocharacter (ld v) N j = UnitaryTraceFormula.tk v N j := by
  ext a b
  simp [uniformizerCocharacter, diagonalUnitGL, UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.diagonal_apply, ld]

theorem lamD_zero : uniformizerCocharacter (ld v) N 0 = 1 := by
  ext a b
  simp [uniformizerCocharacter, diagonalUnitGL, Matrix.one_apply, Matrix.diagonal_apply]

theorem q_unit : IsUnit (((ld v).q : ℕ) : ℚ) := by
  refine isUnit_iff_ne_zero.2 ?_
  have h := SymplecticTransfer.residueCard_pos₃ v
  have : ((ld v).q : ℝ) ≠ 0 := h.ne'
  exact_mod_cast this

theorem dbl_mem (j : ℕ) : ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v N) (UnitaryTraceFormula.tk v N j) ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke :=
  cosetSumElement_indicator₂ (I := AutomorphicRepresentationsGL.Iw v N) (UnitaryTraceFormula.tk v N j) ▸ cosetSumElement_mem_hecke (iwahori_doubleCoset_finite₃ v N) (good_ind _)

section rep
variable (hR : IwahoriHeckeKernelRelations)
include hR

theorem iwahori_kernel_convolution_closed : ∀ f g : GLv (Fin N) v → ℚ, GoodK (AutomorphicRepresentationsGL.Iw v N) f → GoodK (AutomorphicRepresentationsGL.Iw v N) g →
    GoodK (AutomorphicRepresentationsGL.Iw v N) (cosetKernelConvolution₂ (AutomorphicRepresentationsGL.Iw v N) f g) := by
  have h := hR (Fv F v) (ld v) N ℚ
  dsimp only at h
  have h1 := h.1
  rwa [iwahoriSubgroup_eq] at h1

omit hR in
def rR (hR : IwahoriHeckeKernelRelations) : HeckeRingModule (iwahoriSubgroup (ld v) N) ℚ (IdealizerModIdeal (AutomorphicRepresentationsGL.Iw v N)) :=
  idealizerHeckeModule₂ (AutomorphicRepresentationsGL.Iw v N) (iwahori_doubleCoset_finite₃ v N) (iwahoriSubgroup (ld v) N) (iwahoriSubgroup_eq v N) (iwahori_kernel_convolution_closed v N hR)

theorem rho_eq (f : GLv (Fin N) v → ℚ) : (rR v N hR).rho f = kernelAction (AutomorphicRepresentationsGL.Iw v N) (iwahori_doubleCoset_finite₃ v N) f := rfl

theorem opUM_eq_idealizerAction (j : ℕ) : iwahoriOperatorU₂ (ld v) (rR v N hR) j = idealizerAction (dbl_mem v N j) := by
  show kernelAction (AutomorphicRepresentationsGL.Iw v N) (iwahori_doubleCoset_finite₃ v N) (doubleCosetIndicator₃ (iwahoriSubgroup (ld v) N) (uniformizerCocharacter (ld v) N j)) = _
  rw [iwahoriSubgroup_eq v N, lam_eq, kernelAction_eq _ _ (good_ind _)]
  exact idealizerAction_congr _ _ (by rw [cosetSumElement_indicator₂, sub_self]; exact Submodule.zero_mem _)

theorem opUM_zero : iwahoriOperatorU₂ (ld v) (rR v N hR) 0 = 1 := by
  rw [iwahoriOperatorU₂, lamD_zero]
  exact (rR v N hR).one

theorem opUM_mem_centralizer (j : ℕ) : iwahoriOperatorU₂ (ld v) (rR v N hR) j ∈ Cen (AutomorphicRepresentationsGL.Iw v N) := by
  rw [opUM_eq_idealizerAction]; exact idealizerAction_mem_centralizer _

end rep

section base
variable (hR : IwahoriHeckeKernelRelations)

theorem comm_inv {M : Type} [MonoidWithZero M] {a b : M} (hb : IsUnit b) (h : Commute a b) :
    Commute a (Ring.inverse b) := by
  rw [← hb.unit_spec, Ring.inverse_unit]
  rw [← hb.unit_spec] at h
  exact h.units_inv_right

theorem cen_inv {E : Module.End ℚ (IdealizerModIdeal (AutomorphicRepresentationsGL.Iw v N))} (hE : E ∈ Cen (AutomorphicRepresentationsGL.Iw v N)) (hu : IsUnit E) :
    Ring.inverse E ∈ Cen (AutomorphicRepresentationsGL.Iw v N) := fun g hg => (comm_inv hu (hE g hg)).eq

def thetaInvEnd (b : ℕ) : Module.End ℚ (IdealizerModIdeal (AutomorphicRepresentationsGL.Iw v N)) :=
  ((((ld v).q : ℚ)) ^ b)⁻¹ • (iwahoriOperatorU₂ (ld v) (rR v N hR) b * Ring.inverse (iwahoriOperatorU₂ (ld v) (rR v N hR) (b + 1)))

def uOperatorsAndInverses : Set (Module.End ℚ (IdealizerModIdeal (AutomorphicRepresentationsGL.Iw v N))) :=
  Set.range (iwahoriOperatorU₂ (ld v) (rR v N hR)) ∪ Set.range fun j => Ring.inverse (iwahoriOperatorU₂ (ld v) (rR v N hR) j)

theorem U_adj (j : ℕ) : iwahoriOperatorU₂ (ld v) (rR v N hR) j ∈ Algebra.adjoin ℚ (uOperatorsAndInverses v N hR) :=
  Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)

theorem inverse_opUM_mem_adjoin (j : ℕ) : Ring.inverse (iwahoriOperatorU₂ (ld v) (rR v N hR) j) ∈ Algebra.adjoin ℚ (uOperatorsAndInverses v N hR) :=
  Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

variable (hT : IwahoriHeckeIntertwinerRelations)
include hT

theorem units_U (j : ℕ) : IsUnit (iwahoriOperatorU₂ (ld v) (rR v N hR) j) :=
  (hT (Fv F v) (ld v) N ℚ (IdealizerModIdeal (AutomorphicRepresentationsGL.Iw v N)) (rR v N hR) (q_unit v)).1 j

theorem comm_U (j k : ℕ) : Commute (iwahoriOperatorU₂ (ld v) (rR v N hR) j) (iwahoriOperatorU₂ (ld v) (rR v N hR) k) :=
  (hT (Fv F v) (ld v) N ℚ (IdealizerModIdeal (AutomorphicRepresentationsGL.Iw v N)) (rR v N hR) (q_unit v)).2.1 j k

theorem uOperatorsAndInverses_comm : ∀ a ∈ uOperatorsAndInverses v N hR, ∀ b ∈ uOperatorsAndInverses v N hR, a * b = b * a := by
  rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
  · exact (comm_U v N hR hT j k).eq
  · exact (comm_inv (units_U v N hR hT k) (comm_U v N hR hT j k)).eq
  · exact (comm_inv (units_U v N hR hT j) (comm_U v N hR hT k j)).eq.symm
  · exact ((comm_U v N hR hT j k).ringInverse_ringInverse).eq

theorem adj_comm : ∀ a ∈ Algebra.adjoin ℚ (uOperatorsAndInverses v N hR), ∀ b ∈ Algebra.adjoin ℚ (uOperatorsAndInverses v N hR), a * b = b * a := by
  letI : CommRing (Algebra.adjoin ℚ (uOperatorsAndInverses v N hR)) := Algebra.adjoinCommRingOfComm ℚ (fun a_ ha_ b_ hb_ _ => ((uOperatorsAndInverses_comm v N hR hT)) a_ ha_ b_ hb_)
  intro a ha b hb
  exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : Algebra.adjoin ℚ (uOperatorsAndInverses v N hR)) ⟨b, hb⟩)


end base

section act
variable (hR : IwahoriHeckeKernelRelations) (hT : IwahoriHeckeIntertwinerRelations)

theorem theta_mem_adjoin (b : ℕ) : thM (ld v) (rR v N hR) b ∈ Algebra.adjoin ℚ (uOperatorsAndInverses v N hR) :=
  Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (U_adj v N hR (b + 1)) (inverse_opUM_mem_adjoin v N hR b)) _

theorem thetaInvEnd_mem_adjoin (b : ℕ) : thetaInvEnd v N hR b ∈ Algebra.adjoin ℚ (uOperatorsAndInverses v N hR) :=
  Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (U_adj v N hR b) (inverse_opUM_mem_adjoin v N hR (b + 1))) _

include hT in
theorem theta_mem_centralizer (b : ℕ) : thM (ld v) (rR v N hR) b ∈ Cen (AutomorphicRepresentationsGL.Iw v N) :=
  Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (opUM_mem_centralizer v N hR _)
    (cen_inv v N (opUM_mem_centralizer v N hR _) (units_U v N hR hT b))) _

include hT in
theorem thetaInvEnd_mem_centralizer (b : ℕ) : thetaInvEnd v N hR b ∈ Cen (AutomorphicRepresentationsGL.Iw v N) :=
  Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (opUM_mem_centralizer v N hR _)
    (cen_inv v N (opUM_mem_centralizer v N hR _) (units_U v N hR hT (b + 1)))) _

include hT in
theorem theta_mul_thetaInvEnd (b : ℕ) : thM (ld v) (rR v N hR) b * thetaInvEnd v N hR b = 1 := by
  have hq : (((ld v).q : ℚ)) ^ b ≠ 0 := pow_ne_zero _ (q_unit v).ne_zero
  rw [thM, thetaInvEnd, smul_mul_smul_comm, mul_inv_cancel₀ hq, one_smul, mul_assoc,
    ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ (units_U v N hR hT b), one_mul,
    Ring.mul_inverse_cancel _ (units_U v N hR hT (b + 1))]

def thetaAndInverseEnd : Fin N ⊕ Fin N → Module.End ℚ (IdealizerModIdeal (AutomorphicRepresentationsGL.Iw v N)) :=
  Sum.elim (fun b => thM (ld v) (rR v N hR) b) (fun b => thetaInvEnd v N hR b)

theorem thetaAndInverseEnd_mem_adjoin (s : Fin N ⊕ Fin N) : thetaAndInverseEnd v N hR s ∈ Algebra.adjoin ℚ (uOperatorsAndInverses v N hR) := by
  cases s with
  | inl b => exact theta_mem_adjoin v N hR b
  | inr b => exact thetaInvEnd_mem_adjoin v N hR b

include hT in
theorem thetaAndInverseEnd_mem_centralizer (s : Fin N ⊕ Fin N) : thetaAndInverseEnd v N hR s ∈ Cen (AutomorphicRepresentationsGL.Iw v N) := by
  cases s with
  | inl b => exact theta_mem_centralizer v N hR hT b
  | inr b => exact thetaInvEnd_mem_centralizer v N hR hT b

def thetaAndInverseRepresentative (s : Fin N ⊕ Fin N) : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke := rep (thetaAndInverseEnd v N hR s)

include hT in
theorem idealizerAction_thetaAndInverseRepresentative (s : Fin N ⊕ Fin N) : idealizerAction (thetaAndInverseRepresentative v N hR s).2 = thetaAndInverseEnd v N hR s := (eq_idealizerAction_of_mem_centralizer (thetaAndInverseEnd_mem_centralizer v N hR hT s)).symm

include hT in
theorem idealizerAction_thetaAndInverse_comm (s t : Fin N ⊕ Fin N) :
    idealizerAction (thetaAndInverseRepresentative v N hR s).2 * idealizerAction (thetaAndInverseRepresentative v N hR t).2 = idealizerAction (thetaAndInverseRepresentative v N hR t).2 * idealizerAction (thetaAndInverseRepresentative v N hR s).2 := by
  rw [idealizerAction_thetaAndInverseRepresentative v N hR hT, idealizerAction_thetaAndInverseRepresentative v N hR hT]
  exact adj_comm v N hR hT _ (thetaAndInverseEnd_mem_adjoin v N hR s) _ (thetaAndInverseEnd_mem_adjoin v N hR t)

def aA : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ) := actOf (thetaAndInverseRepresentative v N hR) (idealizerAction_thetaAndInverse_comm v N hR hT)

theorem psi_X' (s : Fin N ⊕ Fin N) : psi (thetaAndInverseRepresentative v N hR) (idealizerAction_thetaAndInverse_comm v N hR hT) (MvPolynomial.X s) = thetaAndInverseEnd v N hR s := by
  rw [psi_X, idealizerAction_thetaAndInverseRepresentative v N hR hT]

end act

section pre
variable (hR : IwahoriHeckeKernelRelations) (hT : IwahoriHeckeIntertwinerRelations)

def initialVariablesProd (i : ℕ) : MvPolynomial (Fin N ⊕ Fin N) ℚ :=
  ∏ b : Fin N, if b.val < i then (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin N ⊕ Fin N) ℚ) else 1

theorem initialVariablesProd_zero : initialVariablesProd N 0 = 1 := by simp [initialVariablesProd]

theorem initialVariablesProd_succ (i : ℕ) (h : i < N) : initialVariablesProd N (i + 1) = initialVariablesProd N i * MvPolynomial.X (Sum.inl ⟨i, h⟩) := by
  have hmem : (⟨i, h⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
  rw [initialVariablesProd, initialVariablesProd, ← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  simp only [lt_add_one, if_true, lt_irrefl, if_false, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  have : b.val ≠ i := fun e => (Finset.ne_of_mem_erase hb) (Fin.ext e)
  have e2 : (b.val < i + 1 ↔ b.val < i) := by omega
  simp only [e2]

theorem psi_one : psi (thetaAndInverseRepresentative v N hR) (idealizerAction_thetaAndInverse_comm v N hR hT) 1 = 1 := by
  have := psi_alg (thetaAndInverseRepresentative v N hR) (idealizerAction_thetaAndInverse_comm v N hR hT) 1
  rwa [map_one, map_one] at this

theorem tri (i : ℕ) : i * (i - 1) / 2 + i = (i + 1) * (i + 1 - 1) / 2 := by
  rw [← Finset.sum_range_id, ← Finset.sum_range_id, Finset.sum_range_succ]

theorem psi_pre : ∀ i ≤ N, psi (thetaAndInverseRepresentative v N hR) (idealizerAction_thetaAndInverse_comm v N hR hT) (initialVariablesProd N i) =
    ((((ld v).q : ℚ)) ^ (i * (i - 1) / 2)) • iwahoriOperatorU₂ (ld v) (rR v N hR) i := by
  intro i
  induction i with
  | zero => intro _; rw [initialVariablesProd_zero, psi_one v N hR hT, opUM_zero]; simp
  | succ i ih =>
    intro hi
    rw [initialVariablesProd_succ N i hi, psi_mul, ih (by omega), psi_X' v N hR hT]
    show _ * thM (ld v) (rR v N hR) i = _
    rw [thM, smul_mul_smul_comm, ← pow_add, tri, ← mul_assoc, (comm_U v N hR hT i (i + 1)).eq, mul_assoc,
      Ring.mul_inverse_cancel _ (units_U v N hR hT i), mul_one]

end pre

theorem hkBase (hR : IwahoriHeckeKernelRelations) (hT : IwahoriHeckeIntertwinerRelations) : SphericalHeckeProperties.IwahoriHeckeActionExists := by
  intro L _ v N
  refine ⟨aA v N hR hT, fun i => ?_, fun i hi => ?_⟩
  · refine sub_mem_of ((aA v N hR hT).mem _) (Subalgebra.one_mem _) ?_
    show idealizerAction ((actOf _ _).mem _) = _
    rw [actOf_act, psi_mul, psi_X' v N hR hT, psi_X' v N hR hT, idealizerAction_one]
    exact theta_mul_thetaInvEnd v N hR hT i
  · refine sub_mem_of ((aA v N hR hT).mem _) (Subalgebra.smul_mem _ (dbl_mem v N i) _) ?_
    show idealizerAction ((actOf _ _).mem (initialVariablesProd N i)) = _
    rw [actOf_act, psi_pre v N hR hT i hi, opUM_eq_idealizerAction, idealizerAction_smul]
    rfl

end IwahoriHeckeBaseAction
end Classicality
end
end
