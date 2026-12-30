import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.AdmissibleClopen
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.MarkingIndependence
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ModuliExistence
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Statement
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
open CategoryTheory AlgebraicGeometry NumberField IsLocalRing Topology
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS LieAlgebraBaseChange ExistsUniqueLieDifferential LieEx spm)
open AbS
namespace Adm
open _root_.UnitaryShimuraModels.Adm
export _root_.UnitaryShimuraModels.Adm (isClopen_of_stable)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}

def MarkAt {Ω : Type} [Field Ω] (u : NaiveModuliObject i Ω) : Prop :=
  ∃ μ : Mark D u.X u.ι u.u.pol i.t,
    (∀ j, (μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (μ.η (i.x r)).1 = spm (algebraMap Ω Ω) ≫ (u.Q r).1

def MarkOver {T : Type} [CommRing T] (u : NaiveModuliObject i T) (x : PrimeSpectrum T) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : T →+* Ω) (u' : NaiveModuliObject i Ω) (gA : u'.X.A ⟶ u.X.A),
    u.IsNaiveObjectBaseChange φ u' gA ∧ PrimeSpectrum.comap φ (closedPoint Ω) = x ∧ MarkAt u'

def MarkingWellDefined : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] [Algebra ℚ T] (u : NaiveModuliObject i T) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : T →+* Ω)
  (u' : NaiveModuliObject i Ω) (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange φ u' gA → MarkOver u (PrimeSpectrum.comap φ (closedPoint Ω)) →
    MarkAt u'

def MarkingSpecializationInvariant : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] [Algebra ℚ T] (u : NaiveModuliObject i T) (x y : PrimeSpectrum T), x ⤳ y →
    (MarkOver u x ↔ MarkOver u y)

end Adm

open _root_.IwahoriModel.SG.Adm in
open _root_.UnitaryShimuraModels.Adm hiding MarkAt MarkOver MarkingSpecializationInvariant MarkingWellDefined a_rel kottwitzCondition_locus_clopen quad_rel z_rel in
theorem admissible_clopen_of_lie_of_marking (hEx : LieEx) (hD : ExistsUniqueLieDifferential) (hBC : LieAlgebraBaseChange) (hWD : MarkingWellDefined) (hSp : MarkingSpecializationInvariant) : AdmClopen := by
  intro k _ _ D i T _ _ _ s u hs
  obtain ⟨C₁, hC₁, hK⟩ := kottwitzCondition_clopen hEx hD hBC D T s hs u.X u.ι
  refine ⟨C₁ ∩ {x | MarkOver u x}, hC₁.inter (isClopen_of_stable T _ fun x y h => hSp k D i T u x y h), ?_⟩
  intro Ω _ _ φ u' gA hu
  show KottwitzCondition D (φ.comp s) u'.X u'.ι ∧ MarkAt u' ↔ _
  rw [hK Ω φ u'.X u'.ι gA hu.1 hu.2.1]
  constructor
  · rintro ⟨hk, hm⟩; exact ⟨hk, Ω, inferInstance, inferInstance, φ, u', gA, hu, rfl, hm⟩
  · rintro ⟨hk, hm⟩; exact ⟨hk, hWD k D i T u Ω φ u' gA hu hm⟩

end SG

end
end
section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (lieBC_holds lieD_holds lieEx_holds)

theorem admissible_clopen_of_marking (hWD : Adm.MarkingWellDefined) (hSp : Adm.MarkingSpecializationInvariant) : AdmClopen :=
  admissible_clopen_of_lie_of_marking lieEx_holds lieD_holds lieBC_holds hWD hSp

end SG

end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace SG.Adm
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Adm
export _root_.UnitaryShimuraModels.Adm (alg_self eq_rho lift_hom rho rho_app rho_val units_eq weil_unit' zeta_lift)
open AbS Cl Lvc
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]

structure Good {Ω : Type} [Field Ω] {v : NaiveModuliObject i R} {φ : R →+* Ω} {u : NaiveModuliObject i Ω} {gA : u.X.A ⟶ v.X.A}
    (hb : v.IsNaiveObjectBaseChange φ u gA) : Prop where
  pt_inj : ∀ (n : ℕ) (x : v.X.Pt (𝟙 (Sp R))), 0 < n → n • x = 0 → rho hb.1 x = 0 → x = 0
  pt_surj : ∀ (n : ℕ) (z : u.X.P Ω), 0 < n → n • z = 0 → ∃ x, n • x = 0 ∧ rho hb.1 x = z
  mu_inj : ∀ (n : ℕ) (c : R), 0 < n → c ^ n = 1 → φ c = 1 → c = 1
  mu_surj : ∀ (n : ℕ) (z : Ω), 0 < n → z ^ n = 1 → ∃ c, c ^ n = 1 ∧ φ c = z




section Transfer
variable {Ωa Ωb : Type} [Field Ωa] [Field Ωb] {v : NaiveModuliObject i R} {φa : R →+* Ωa} {φb : R →+* Ωb}
  {ua : NaiveModuliObject i Ωa} {ub : NaiveModuliObject i Ωb} {ga : ua.X.A ⟶ v.X.A} {gb : ub.X.A ⟶ v.X.A}

theorem Good.uniq {hb : v.IsNaiveObjectBaseChange φa ua ga} (h : Good hb) {x x' : v.X.Pt (𝟙 (Sp R))} {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (hx : n • x = 0) (hx' : n' • x' = 0) (e : rho hb.1 x = rho hb.1 x') : x = x' := by
  have : x - x' = 0 := h.pt_inj (n * n') _ (Nat.mul_pos hn hn') (by
    rw [smul_sub, mul_comm n n', mul_smul, hx, smul_zero, mul_comm, mul_smul, hx', smul_zero, sub_zero]) (by
    rw [map_sub, e, sub_self])
  exact sub_eq_zero.1 this

theorem P_rho (hb : v.IsNaiveObjectBaseChange φa ua ga) (j : Fin (2 * D.g)) (z : ua.X.P Ωa)
    (h : z.1 = spm (algebraMap Ωa Ωa) ≫ (ua.u.P j).1) : z = rho hb.1 (v.u.P j) :=
  eq_rho hb.1 (by
    rw [h]
    exact (Category.assoc _ _ _).trans ((congrArg (spm (algebraMap Ωa Ωa) ≫ ·) (hb.2.2.2.1 j)).trans
      (by rw [alg_self, Category.id_comp]; rfl)))
theorem Q_rho (hb : v.IsNaiveObjectBaseChange φa ua ga) (r : Fin i.r) (z : ua.X.P Ωa)
    (h : z.1 = spm (algebraMap Ωa Ωa) ≫ (ua.Q r).1) : z = rho hb.1 (v.Q r) :=
  eq_rho hb.1 (by
    rw [h]
    exact (Category.assoc _ _ _).trans ((congrArg (spm (algebraMap Ωa Ωa) ≫ ·) (hb.2.2.2.2 r)).trans
      (by rw [alg_self, Category.id_comp])))

theorem mark_transfer [IsLocalRing R] [IsReduced R] (hu : ∀ m : ℕ, 0 < m → IsUnit (m : R))
    [IsAlgClosed Ωa] [CharZero Ωa] {ha : v.IsNaiveObjectBaseChange φa ua ga} {hb : v.IsNaiveObjectBaseChange φb ub gb}
    (Ga : Good ha) (Gb : Good hb) (hm : MarkAt ua) : MarkAt ub := by
  obtain ⟨μ, hP, hQ⟩ := hm
  have hV : ∀ y, ∃ n : ℕ, 0 < n ∧ n • μ.η y = 0 := fun y => by
    obtain ⟨n, hn, h⟩ := D.tors y
    exact ⟨n, hn, by rw [← map_nsmul]; exact (μ.ker _).2 h⟩
  obtain ⟨ηR, h1, h2⟩ := lift_hom (rho ha.1) Ga.pt_inj Ga.pt_surj μ.η hV
  have tR : ∀ y, ∃ n : ℕ, 0 < n ∧ n • ηR y = 0 := fun y => by
    obtain ⟨n, hn, h⟩ := hV y
    exact ⟨n, hn, h2 y n hn h⟩
  have etaP : ∀ j, ηR ((i.n : ℚ)⁻¹ • D.e j) = v.u.P j := fun j => by
    obtain ⟨n, hn, h⟩ := tR ((i.n : ℚ)⁻¹ • D.e j)
    have hnn : 0 < i.n := by have := i.hn; omega
    refine Ga.uniq hn hnn h (v.u.P_torsion j) ?_
    rw [h1]
    exact P_rho ha j _ (hP j)
  have etaQ : ∀ r, ηR (i.x r) = v.Q r := fun r => by
    obtain ⟨n, hn, h⟩ := tR (i.x r)
    refine Ga.uniq hn i.hm h (v.Q_tors r) ?_
    rw [h1]
    exact Q_rho ha r _ (hQ r)
  obtain ⟨ζ, hζ, hW⟩ := μ.weil
  obtain ⟨ξ, ζb, hζb, e1, e2, e3⟩ := zeta_lift Ga.mu_inj Ga.mu_surj Gb.mu_inj ζ hζ
  have lin : ∀ (b : D.O) y, ηR (b • y) = Hom.app (End.h (v.ι b)) _ (ηR y) := fun b y => by
    obtain ⟨n, hn, h⟩ := tR (b • y)
    obtain ⟨n', hn', h'⟩ := tR y
    refine Ga.uniq hn hn' h (by rw [← map_nsmul, h', map_zero]) ?_
    rw [h1, μ.lin, rho_app ha.1 _ (End.h (ua.ι b)) (ha.2.1 b), h1]
  refine ⟨⟨(rho hb.1).comp ηR, fun b y => ?_, fun y => ?_, fun x n hn h0 => ?_, ζb, hζb, fun m y y' hm h3 h4 => ?_⟩,
    fun j => ?_, fun r => ?_⟩
  · show rho hb.1 (ηR (b • y)) = _
    rw [lin, rho_app hb.1 _ (End.h (ub.ι b)) (hb.2.1 b)]
    rfl
  · rw [← μ.ker]
    show rho hb.1 (ηR y) = 0 ↔ _
    rw [← h1]
    obtain ⟨n, hn, h⟩ := tR y
    constructor
    · intro e; rw [Gb.pt_inj n _ hn h e, map_zero]
    · intro e; rw [Ga.pt_inj n _ hn h e, map_zero]
  · obtain ⟨x', e4, e5⟩ := Gb.pt_surj n x hn h0
    obtain ⟨y, hy⟩ := μ.surj (rho ha.1 x') n hn (by rw [← map_nsmul, e4, map_zero])
    refine ⟨y, ?_⟩
    show rho hb.1 (ηR y) = x
    obtain ⟨n', hn', h'⟩ := tR y
    rw [Ga.uniq hn' hn h' e4 (by rw [h1, hy]), e5]
  · have hker : ∀ z ∈ D.Λ, ηR z = 0 := fun z hz => by
      obtain ⟨n, hn, h⟩ := tR z
      exact Ga.pt_inj n _ hn h (by rw [h1]; exact (μ.ker z).2 hz)
    have t3 : m • ηR y = 0 := by rw [← map_nsmul]; exact hker _ h3
    have t4 : m • ηR y' = 0 := by rw [← map_nsmul]; exact hker _ h4
    obtain ⟨c, hcu, hcn, hc⟩ := weil_unit' v.X v.u.pol_isInvertible (hu m hm) t3 t4
    have hcm : c ^ m = 1 := sub_eq_zero.1 hcn.eq_zero
    have Wa := hc Ωa φa ua.X ga ha.1 ua.u.pol ha.2.2.1 _ _ (rho_val ha.1 (ηR y)) (rho_val ha.1 (ηR y'))
    have Wb := hc Ωb φb ub.X gb hb.1 ub.u.pol hb.2.2.1 _ _ (rho_val hb.1 (ηR y)) (rho_val hb.1 (ηR y'))
    have Wa' : W ua.X ua.u.pol m (rho ha.1 (ηR y)) (rho ha.1 (ηR y'))
        ((ζ (Multiplicative.ofAdd (D.ψ ((i.t * m) • y) y')) : Ωaˣ) : Ωa) := by
      rw [h1, h1]; exact hW m y y' hm h3 h4
    have e4 := (W.existsUnique_weilPairing_value ua.u.pol_isInvertible hm (by rw [← map_nsmul, t3, map_zero])
      (by rw [← map_nsmul, t4, map_zero])).unique Wa Wa'
    obtain ⟨n, hn, h⟩ := e3 (D.ψ ((i.t * m) • y) y')
    have e5 : hcu.unit = ξ (D.ψ ((i.t * m) • y) y') :=
      units_eq Ga.mu_inj _ _ hm hn hcm h (by rw [IsUnit.unit_spec, e4, e1])
    have e6 : c = ξ (D.ψ ((i.t * m) • y) y') := by rw [← e5, IsUnit.unit_spec]
    rw [← e2, ← e6]
    exact Wb
  · show (rho hb.1 (ηR _)).1 = _
    rw [etaP]
    exact (congrArg Subtype.val (P_rho hb j (Pt.res ub.X (spm (algebraMap Ωb Ωb)) (Category.comp_id _)
      (show ub.X.Pt (𝟙 _) from ub.u.P j)) rfl)).symm
  · show (rho hb.1 (ηR _)).1 = _
    rw [etaQ]
    exact (congrArg Subtype.val (Q_rho hb r (Pt.res ub.X (spm (algebraMap Ωb Ωb)) (Category.comp_id _)
      (ub.Q r)) rfl)).symm
end Transfer
end SG.Adm

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace SG.Adm
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Adm
export _root_.UnitaryShimuraModels.Adm (alg_self eq_rho mu_inj_of mu_surj_of rho rho_val)
open AbS Cl Lvc
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]



theorem good_of [IsDomain R] [IsLocalRing R] (hu : ∀ m : ℕ, 0 < m → IsUnit (m : R)) {K : Type} [Field K] [IsAlgClosed K]
    (s₀ : R →+* K) (v : NaiveModuliObject i R)
    (hP : ∀ z : v.X.Pt (spm s₀), ∃ x : v.X.Pt (𝟙 (Sp R)), Pt.res v.X (spm s₀) (Category.comp_id _) x = z)
    (hI : Function.Injective (Pt.res v.X (spm s₀) (Category.comp_id _) : v.X.Pt (𝟙 (Sp R)) →+ v.X.Pt (spm s₀)))
    (hμ : ∀ (n : ℕ) (z : K), 0 < n → z ^ n = 1 → ∃ c, c ^ n = 1 ∧ s₀ c = z)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] {φ : R →+* Ω} {u : NaiveModuliObject i Ω} {gA : u.X.A ⟶ v.X.A} (hb : v.IsNaiveObjectBaseChange φ u gA) :
    Good hb := by
  have := v.X.bundle.proper
  refine ⟨fun n x hn hx h0 => ?_, fun n z hn hz => ?_, fun n c hn h1 h2 => mu_inj_of hu n c hn h1 h2,
    fun n z hn hz => mu_surj_of s₀ hu hμ n z hn hz⟩
  · refine v.X.L.eq_of_isTorsionPoint_of_comp_eq v.X.comm n (hu n hn) (𝟙 _) _ _ hx (show n • (0 : v.X.Pt (𝟙 (Sp R))) = 0 from smul_zero n) (spm φ) ?_
    rw [← rho_val hb.1, h0, ← map_zero (rho hb.1), rho_val hb.1]
  · have hnu := hu n hn
    obtain ⟨P₀, h1, h2, -⟩ := v.X.bundle.exists_finComb_basis_nsmul_eq_one_of_isAlgClosed v.X.L v.X.comm D.g v.X.dim n hn hnu K s₀
    choose P hPP using fun j => hP (P₀ j)
    have hPt : ∀ j, n • P j = 0 := fun j => hI (by
      rw [map_nsmul, hPP, map_zero]; exact h1 j)
    let r₀ : v.X.Pt (𝟙 (Sp R)) →+ v.X.Pt (spm s₀) := Pt.res v.X (spm s₀) (Category.comp_id _)
    have H : ∀ c c' : Fin (2 * D.g) → Fin n, ∑ j, (c j : ℕ) • P j = ∑ j, (c' j : ℕ) • P j → c = c' := fun c c' e => by
      let P₁ : Fin (2 * D.g) → v.X.Pt (spm s₀) := P₀
      have e1 : ∀ c : Fin (2 * D.g) → Fin n, (v.X.L.finComb (spm s₀) P₁ (fun j => (c j : ℕ)) : v.X.Pt (spm s₀)) =
          r₀ (∑ j, (c j : ℕ) • P j) := fun c => by
        refine (GoodReductionCriterion₂.finComb_eq v.X _ P₁ _).trans ?_
        have hh : ∀ j, r₀ (P j) = P₁ j := hPP
        simp only [map_sum, map_nsmul, hh]
      exact h2 c c' ((e1 c).trans ((congrArg r₀ e).trans (e1 c').symm))
    obtain ⟨-, hsp⟩ := GoodReductionCriterion₂.level v.X n hnu P hPt H Ω φ
    have pf : 𝟙 _ ≫ spm (algebraMap Ω Ω) ≫ spm φ = spm φ := by rw [alg_self, Category.id_comp, Category.id_comp]
    let Q : v.X.Pt (spm φ) := Pt.res v.X (𝟙 _) pf (push hb.1 (spm (algebraMap Ω Ω)) z)
    have nQ : n • Q = 0 := by
      show n • Pt.res v.X (𝟙 _) pf (push hb.1 (spm (algebraMap Ω Ω)) z) = 0
      rw [← map_nsmul, ← map_nsmul, hz, map_zero, map_zero]
    obtain ⟨c, hc⟩ := hsp Q nQ
    let r : v.X.Pt (𝟙 (Sp R)) →+ v.X.Pt (spm φ) := Pt.res v.X (spm φ) (Category.comp_id _)
    have e2 : r (∑ j, (c j : ℕ) • P j) = Q := by
      refine Eq.trans ?_ hc
      refine Eq.symm ((GoodReductionCriterion₂.finComb_eq v.X _ (fun j => r (P j)) _).trans ?_)
      simp only [map_sum, map_nsmul]
    refine ⟨∑ j, (c j : ℕ) • P j, ?_, (eq_rho hb.1 ?_).symm⟩
    · rw [Finset.smul_sum]
      simp only [smul_comm n, hPt, smul_zero, Finset.sum_const_zero]
    · have e3 := congrArg Subtype.val e2
      have e4 : Q.1 = 𝟙 _ ≫ z.1 ≫ gA := rfl
      rw [e4, Category.id_comp] at e3
      exact e3.symm
end SG.Adm

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
open scoped TensorProduct
noncomputable section
namespace SG.Adm
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Adm
export _root_.UnitaryShimuraModels.Adm (exists_common ker_comap specMap_ringHom_id₉)
open AbS Lvc
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}

section Cancel
variable {T R Ω : Type} [CommRing T] [CommRing R] [CommRing Ω] {ψ : T →+* R} {φ : R →+* Ω}
  {u : NaiveModuliObject i T} {v : NaiveModuliObject i R} {w : NaiveModuliObject i Ω} {gv : v.X.A ⟶ u.X.A} {g : w.X.A ⟶ u.X.A}

theorem pt_lift {h : w.X.A ⟶ v.X.A} (h1 : u.IsNaiveObjectBaseChange ψ v gv) (hg : h ≫ gv = g)
    (hf : h ≫ v.X.f = w.X.f ≫ spm φ) (x' : w.X.Pt (𝟙 _)) (x : v.X.Pt (𝟙 _)) (y : u.X.Pt (𝟙 _))
    (e1 : x'.1 ≫ g = spm (φ.comp ψ) ≫ y.1) (e2 : x.1 ≫ gv = spm ψ ≫ y.1) :
    x'.1 ≫ h = spm φ ≫ x.1 := by
  apply h1.1.pb.hom_ext
  · rw [Category.assoc, Category.assoc, hg, e1, e2, Cl.specMap_comp_eq₁₃, Category.assoc]
  · rw [Category.assoc, Category.assoc, hf, ← Category.assoc, x'.2, x.2]
    simp

theorem baseChange_comp_cancel (h1 : u.IsNaiveObjectBaseChange ψ v gv) (h2 : u.IsNaiveObjectBaseChange (φ.comp ψ) w g) : ∃ h : w.X.A ⟶ v.X.A, v.IsNaiveObjectBaseChange φ w h := by
  have sp : spm (φ.comp ψ) = spm φ ≫ spm ψ := Cl.specMap_comp_eq₁₃ ψ φ
  have w0 : g ≫ u.X.f = (w.X.f ≫ spm φ) ≫ spm ψ := by rw [h2.1.pb.w, sp, Category.assoc]
  let h := h1.1.pb.lift g (w.X.f ≫ spm φ) w0
  have hg : h ≫ gv = g := h1.1.pb.lift_fst _ _ _
  have hf : h ≫ v.X.f = w.X.f ≫ spm φ := h1.1.pb.lift_snd _ _ _
  obtain ⟨e1⟩ := h1.2.2.1
  obtain ⟨e2⟩ := h2.2.2.1
  refine ⟨h, IsBC.cancel h1.1 (by rw [hg]; exact h2.1) hf, fun b => ?_,
    ⟨(Scheme.Modules.pullback h).mapIso e1.symm ≪≫ (Scheme.Modules.pullbackComp h gv).app _ ≪≫
      (Scheme.Modules.pullbackCongr hg).app _ ≪≫ e2⟩,
    fun j => pt_lift h1 hg hf (w.u.P j) (v.u.P j) (u.u.P j) (h2.2.2.2.1 j) (h1.2.2.2.1 j),
    fun r => pt_lift h1 hg hf (w.Q r) (v.Q r) (u.Q r) (h2.2.2.2.2 r) (h1.2.2.2.2 r)⟩
  apply h1.1.pb.hom_ext
  · rw [Category.assoc, hg, Category.assoc, h1.2.1 b, ← Category.assoc, hg]; exact h2.2.1 b
  · rw [Category.assoc, hf, ← Category.assoc, Hom.over, Category.assoc, Hom.over, hf]
end Cancel


theorem good_field {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (v : NaiveModuliObject i F) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] {φ : F →+* Ω} {u : NaiveModuliObject i Ω} {gA : u.X.A ⟶ v.X.A} (hb : v.IsNaiveObjectBaseChange φ u gA) : Good hb :=
  good_of (fun m hm => (Nat.cast_ne_zero.2 hm.ne').isUnit) (RingHom.id F) v
    (fun z => ⟨⟨z.1, z.2.trans specMap_ringHom_id₉⟩, Subtype.ext (by
      show spm (RingHom.id F) ≫ z.1 = z.1
      exact (congrArg (· ≫ z.1) specMap_ringHom_id₉).trans (Category.id_comp _))⟩)
    (fun x y h => Subtype.ext (by
      have := congrArg Subtype.val h
      change spm (RingHom.id F) ≫ x.1 = spm (RingHom.id F) ≫ y.1 at this
      rwa [specMap_ringHom_id₉, Category.id_comp, Category.id_comp] at this))
    (fun _ z _ hz => ⟨z, hz, rfl⟩) hb




theorem markingWellDefined_holds : MarkingWellDefined := by
  intro k _ _ D i T _ _ _ u Ω _ _ φ u' gA hu ⟨Ω₀, _, _, φ₀, u₀, g₀, h₀, hc, hm⟩
  have hker : RingHom.ker φ₀ = RingHom.ker φ := by
    rw [← ker_comap, ← ker_comap, hc]
  have c₀ : CharZero Ω₀ := charZero_of_injective_ringHom (φ₀.comp (algebraMap ℚ T)).injective
  have c₁ : CharZero Ω := charZero_of_injective_ringHom (φ.comp (algebraMap ℚ T)).injective
  obtain ⟨E, _, _, a, b, hab⟩ := exists_common φ₀ φ hker
  have c₂ : CharZero E := charZero_of_injective_ringHom a.injective
  obtain ⟨u₃, g₃, h₃⟩ := (objectBaseChange_of_hom_baseChange bcEx_holds bcHom_holds k D T E (a.comp φ₀)).1 i u
  obtain ⟨_, hA⟩ := baseChange_comp_cancel h₀ h₃
  obtain ⟨_, hB⟩ := baseChange_comp_cancel hu (hab ▸ h₃)
  obtain ⟨_, hA0⟩ := baseChange_comp_cancel (φ := RingHom.id Ω₀) h₀ (by rwa [RingHom.id_comp])
  obtain ⟨_, hB0⟩ := baseChange_comp_cancel (φ := RingHom.id Ω) hu (by rwa [RingHom.id_comp])
  have u1 : ∀ {F : Type} [Field F] [CharZero F] (m : ℕ), 0 < m → IsUnit (m : F) := fun m hm =>
    (Nat.cast_ne_zero.2 hm.ne').isUnit
  have m₃ : MarkAt u₃ := mark_transfer u1 (good_field _ hA0) (good_field _ hA) hm
  exact mark_transfer u1 (good_field _ hB) (good_field _ hB0) m₃
end SG.Adm

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace SG.Adm
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Adm
export _root_.UnitaryShimuraModels.Adm (comap_eq exists_val)
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}

theorem good_val {K : Type} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (hu : ∀ m : ℕ, 0 < m → IsUnit (m : A)) (v : NaiveModuliObject i A) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {φ : A →+* Ω} {u : NaiveModuliObject i Ω} {gA : u.X.A ⟶ v.X.A} (hb : v.IsNaiveObjectBaseChange φ u gA) : Good hb := by
  have := v.X.bundle.proper
  refine good_of hu A.subtype v (fun z => ?_) (fun x x' e => ?_) (fun n z hn hz => ?_) hb
  · obtain ⟨y, hy, -⟩ := ReductionValuativeLifting.existsUnique_valuative_lift A v.X.f z.1 (𝟙 _) (z.2.trans (Category.comp_id _).symm)
    exact ⟨⟨y, hy.1⟩, Subtype.ext hy.2⟩
  · have e' : spm A.subtype ≫ x.1 = spm A.subtype ≫ x'.1 := congrArg Subtype.val e
    have h0 : (spm A.subtype ≫ x.1) ≫ v.X.f = spm A.subtype ≫ 𝟙 _ := by rw [Category.assoc, x.2]
    exact Subtype.ext ((ReductionValuativeLifting.existsUnique_valuative_lift A v.X.f _ (𝟙 _) h0).unique ⟨x.2, rfl⟩ ⟨x'.2, e'.symm⟩)
  · have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hz
      exact zero_ne_one hz
    have hzA : z ∈ A := by
      rcases A.mem_or_inv_mem z with h | h
      · exact h
      · have e : z = (z⁻¹) ^ (n - 1) := by
          have e1 : z * z ^ (n - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hn, hz]
          rw [inv_pow]
          exact eq_inv_of_mul_eq_one_left e1
        rw [e]
        exact pow_mem h _
    exact ⟨⟨z, hzA⟩, Subtype.ext hz, rfl⟩



theorem markingSpecializationInvariant_holds : MarkingSpecializationInvariant := by
  intro k _ _ D i T _ _ _ u x y hxy
  obtain ⟨K, _, _, A, ψ, h1, h2⟩ := exists_val x y ((PrimeSpectrum.le_iff_specializes x y).2 hxy)
  let κ := AlgebraicClosure (ResidueField A)
  let ρ : A →+* κ := (algebraMap (ResidueField A) κ).comp (residue A)
  have hρ : RingHom.ker (ρ.comp ψ) = y.asIdeal := by
    ext t
    rw [RingHom.mem_ker, ← h2]
    show algebraMap (ResidueField A) κ _ = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap (ResidueField A) κ).injective, residue_eq_zero_iff]
  have hq : ∀ m : ℕ, 0 < m → IsUnit (m : T) := fun m hm => by
    have := ((Nat.cast_ne_zero.2 hm.ne' : (m : ℚ) ≠ 0).isUnit).map (algebraMap ℚ T)
    simpa using this
  have hu : ∀ m : ℕ, 0 < m → IsUnit (m : A) := fun m hm => by
    have := (hq m hm).map ψ
    simpa using this
  have c₀ : CharZero K := charZero_of_injective_ringHom ((A.subtype.comp ψ).comp (algebraMap ℚ T)).injective
  have c₁ : CharZero κ := charZero_of_injective_ringHom ((ρ.comp ψ).comp (algebraMap ℚ T)).injective
  have bc := (objectBaseChange_of_hom_baseChange bcEx_holds bcHom_holds)
  obtain ⟨v, gv, hv⟩ := (bc k D T A ψ).1 i u
  obtain ⟨u₁, g₁, h₁⟩ := (bc k D T K (A.subtype.comp ψ)).1 i u
  obtain ⟨u₂, g₂, h₂⟩ := (bc k D T κ (ρ.comp ψ)).1 i u
  obtain ⟨_, ha⟩ := baseChange_comp_cancel hv h₁
  obtain ⟨_, hb⟩ := baseChange_comp_cancel hv h₂
  have e₁ := comap_eq _ x h1
  have e₂ := comap_eq _ y hρ
  constructor
  · intro h
    have m₁ : MarkAt u₁ := markingWellDefined_holds k D i T u K _ u₁ g₁ h₁ (by rw [e₁]; exact h)
    exact ⟨κ, inferInstance, inferInstance, _, u₂, g₂, h₂, e₂,
      mark_transfer hu (good_val A hu v ha) (good_val A hu v hb) m₁⟩
  · intro h
    have m₂ : MarkAt u₂ := markingWellDefined_holds k D i T u κ _ u₂ g₂ h₂ (by rw [e₂]; exact h)
    exact ⟨K, inferInstance, inferInstance, _, u₁, g₁, h₁, e₁,
      mark_transfer hu (good_val A hu v hb) (good_val A hu v ha) m₂⟩
end SG.Adm
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS bcEx_holds bcHom_holds spm)
theorem admissible_clopen_holds : AdmClopen := admissible_clopen_of_marking Adm.markingWellDefined_holds Adm.markingSpecializationInvariant_holds
end SG

end
end
end IwahoriModel
end
end
