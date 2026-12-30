import Gln.Reciprocity.RegularWeight.Families.Monodromy.InertiaNontrivial
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.OpenSubgroups
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SymmetrisedLatticeAction
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.Main
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R DworkFamily.Q.R

namespace FiniteSetPointwiseFixer

def PointwiseFixer₂ {F : Fld} (T : Finset Kb) : Subgroup (FunctionFieldGaloisGroup F) where
  carrier := {h | ∀ z ∈ T, h.1 z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    change a.1 (b.1 z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    change a.1.symm z = z
    exact (RingEquiv.symm_apply_eq _).2 (ha z hz).symm

theorem pointwiseFixer_finiteIndex {F : Fld} (T : Finset Kb) : (PointwiseFixer₂ (F := F) T).FiniteIndex := DworkFamily.R.fi F _ ⟨T, fun _ hh => hh⟩

theorem inG0_of_geometric {N n u : ℕ} {L : Fld} {c : Qb} {S : Sg (kp L)} (Θ : ConjugationTransport N n u L c S) {h : FunctionFieldGaloisGroup (kp L)}
    (hh : S.σ h = 1) : ScalesParameterByRootOfUnity N n u (Θ.g h) := Θ.in0 h (by rw [hh]; exact (Gal L).one_mem)

theorem inG0_one {N n u : ℕ} {L : Fld} {c : Qb} {S : Sg (kp L)} (Θ : ConjugationTransport N n u L c S) : ScalesParameterByRootOfUnity N n u (1 : GK) := by
  have := inG0_of_geometric Θ (map_one S.σ)
  rwa [map_one] at this

theorem family_residual_rep_one {N n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J)
    (h1 : ScalesParameterByRootOfUnity N n u 1) : F.rhob 1 = 1 := by
  have e := F.mul 1 1 h1 h1
  rw [mul_one] at e
  exact mul_eq_left.1 e.symm

theorem family_integral_rep_one {N n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} {F : Fam N n u l j J} (O : IntegralFamilyMonodromy F)
    (h1 : ScalesParameterByRootOfUnity N n u 1) : O.ro 1 = 1 := by
  have e := O.mul 1 1 h1 h1
  rw [mul_one] at e
  exact mul_eq_left.1 e.symm

theorem ker_fix {N n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J) {L : Fld}
    {c : Qb} {S : Sg (kp L)} (Θ : ConjugationTransport N n u L c S) :
    ∃ T : Finset Kb, ∀ h : FunctionFieldGaloisGroup (kp L), S.σ h = 1 → (∀ z ∈ T, h.1 z = z) → F.rhob (Θ.g h) = 1 := by
  obtain ⟨Sf, hS⟩ := F.cont
  obtain ⟨T, hT⟩ := Θ.opn Sf
  refine ⟨T, fun h hh hf => ?_⟩
  have i1 := inG0_one Θ
  rw [hS (Θ.g h) 1 (inG0_of_geometric Θ hh) i1 (fun y hy => by rw [hT h hf y hy]; rfl), family_residual_rep_one F i1]

end FiniteSetPointwiseFixer
end GeometricMonodromyImage
end MonodromyResidualImage
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R DworkFamily.Q.R

theorem scAd_holds : ScAd := by
  intro hIMG hINE N n u p f l _ _ jp jl Jp Jl Fp Fl O L c S Θ Y0 Ap Al hpar hpN hpty hf hdv hK hc hc0 hNT hGR
    hGRc hAp hAl hsur
  classical
  let Γ0 : Subgroup (FunctionFieldGaloisGroup (kp L)) := S.σ.ker
  have geo : ∀ h : Γ0, S.σ h.1 = 1 := fun h => MonoidHom.mem_ker.1 h.2
  have in0 : ∀ h : Γ0, ScalesParameterByRootOfUnity N n u (Θ.g h.1) := fun h => FiniteSetPointwiseFixer.inG0_of_geometric Θ (geo h)
  let ρ : Γ0 →* GL (Fin n) (Ol p) :=
    { toFun := fun h => O.ro (Θ.g h.1)
      map_one' := by
        change O.ro (Θ.g 1) = 1
        rw [map_one]
        exact FiniteSetPointwiseFixer.family_integral_rep_one O (FiniteSetPointwiseFixer.inG0_one Θ)
      map_mul' := fun a b => by
        change O.ro (Θ.g (a.1 * b.1)) = O.ro (Θ.g a.1) * O.ro (Θ.g b.1)
        rw [map_mul]
        exact O.mul _ _ (in0 a) (in0 b) }
  let φ : Γ0 →* Equiv.Perm (Mat n (kl p)) × Equiv.Perm (Mat n (kl l)) :=
    (Ap.Ad.comp Γ0.subtype).prod (Al.Ad.comp Γ0.subtype)
  have hΓ' : ∀ x : Γ0, x ∈ φ.ker ↔ Ap.Ad x.1 = 1 ∧ Al.Ad x.1 = 1 := fun x => by
    simp [φ, MonoidHom.mem_ker, Prod.ext_iff]
  obtain ⟨Tp, hTp⟩ := FiniteSetPointwiseFixer.ker_fix Fp Θ
  obtain ⟨Tl, hTl⟩ := FiniteSetPointwiseFixer.ker_fix Fl Θ
  have hU : (FiniteSetPointwiseFixer.PointwiseFixer₂ (F := kp L) (Tp ∪ Tl)).FiniteIndex := FiniteSetPointwiseFixer.pointwiseFixer_finiteIndex _
  have hle : (FiniteSetPointwiseFixer.PointwiseFixer₂ (F := kp L) (Tp ∪ Tl)).subgroupOf Γ0 ≤ φ.ker := by
    intro x hx
    rw [Subgroup.mem_subgroupOf] at hx
    have hx' : ∀ z ∈ Tp ∪ Tl, x.1.1 z = z := hx
    rw [hΓ']
    have g1 : S.σ x.1 ∈ Gal L := by rw [geo x]; exact (Gal L).one_mem
    have ep : Fp.rhob (Θ.g x.1) = 1 := hTp x.1 (geo x) (fun z hz => hx' z (Finset.mem_union_left _ hz))
    have el : Fl.rhob (Θ.g x.1) = 1 := hTl x.1 (geo x) (fun z hz => hx' z (Finset.mem_union_right _ hz))
    refine ⟨DworkFamily.R.L.ad_one Ap g1 ?_, DworkFamily.R.L.ad_one Al g1 ?_⟩
    · rw [hAp, ep]; group
    · rw [hAl, el]; group
  have hfi : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
  have hn3 := hpar.n3
  have hp1 : 1 < p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  have h4 : 4 ≤ p ^ f := by
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hs : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 → ∃ g : Γ0,
      C.inn (rd (ρ g)).val = C.inn (Y0.val * A.val * Y0⁻¹.val) := by
    intro A hA hd
    obtain ⟨g, hg, he⟩ := hsur A hA hd
    obtain ⟨h, hh, rfl⟩ := Θ.geo' g hg
    refine ⟨⟨h, hh⟩, ?_⟩
    change C.inn (rd (O.ro (Θ.g h))).val = _
    rw [O.red _ (FiniteSetPointwiseFixer.inG0_of_geometric Θ hh)]
    exact he
  obtain ⟨t0, q, g, ht0, hdg, hne⟩ := hINE N n u p jp Jp Fp hpar hpN hNT
  have hgeo : Geo g := ⟨fun x => hdg.1.2 x (Set.mem_univ x), hdg.2⟩
  obtain ⟨hγ, hhγ, hgγ⟩ := Θ.geo' g hgeo
  have hρ : ρ ⟨hγ, hhγ⟩ = O.ro g := by
    change O.ro (Θ.g hγ) = _
    rw [hgγ]
  have hne' : ρ ⟨hγ, hhγ⟩ ≠ 1 := by
    rw [hρ]
    intro e
    apply hne
    rw [← O.red g (by rw [← hgγ]; exact FiniteSetPointwiseFixer.inG0_of_geometric Θ hhγ), e]
    exact map_one (Matrix.GeneralLinearGroup.map _)
  have hun : ((gn (ρ ⟨hγ, hhγ⟩)).val - 1) ^ 2 = 0 := by
    rw [hρ]
    exact O.unip t0 q g ht0 hdg.1 hdg.2
  obtain ⟨k, T, hT, hfin⟩ := hIMG p n f Γ0 ρ φ.ker Y0 ⟨hγ, hhγ⟩ (by omega) hpty.1 h4 inferInstance hfi hs
    hne' hun
  refine ⟨k, T.map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ht
    have := (hΓ' x).1 (hT x hx)
    exact ⟨geo x, this.1, this.2⟩
  · intro Sb r X hr hcl
    refine hfin Sb r X hr (fun x hx => ?_)
    exact hcl x.1 (Finset.mem_map_of_mem _ hx)

end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage.ResidualFamilyPolarisation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

theorem over_mul {g g' : GK} {s s' : G} (h : Over g s) (h' : Over g' s') : Over (g * g') (s * s') := fun x => by
  show g (g' (kc x)) = kc (s (s' x))
  rw [h' x, h (s' x)]

theorem over_inv {g : GK} {s : G} (h : Over g s) : Over g⁻¹ s⁻¹ := fun x => by
  show g.symm (kc x) = kc (s⁻¹ x)
  rw [RingEquiv.symm_apply_eq, h]
  congr 1
  show x = s (s.symm x)
  simp

theorem tr_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    (A.map f).trace = f A.trace := (AddMonoidHom.map_trace f.toAddMonoidHom A).symm

theorem cyclotomic_apply_one : DworkFamily.G.DworkGenericSpecialisation.cy p 1 = 1 := by
  simp [DworkFamily.G.DworkGenericSpecialisation.cy, show (1 : G).toRingEquiv = 1 from rfl]

theorem exists_residual_trace_polarisation (hP : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) (O : IntegralFamilyMonodromy F) (h : GK) (σ : G) (a : ZMod N)
    (ho : Over h σ) (ha : MemPowersMod N n u a) (hO : ActsOnRootsOfUnityByPow N σ (-a)) (hN : h tt ^ N = tt ^ N) :
    ∃ lam : GK → (kl p)ˣ,
      (∀ g g', ScalesParameterByRootOfUnity N n u g → ScalesParameterByRootOfUnity N n u g' → lam (g * g') = lam g * lam g') ∧
      (∀ g, ScalesParameterByRootOfUnity N n u g → lam (h * g * h⁻¹) = lam g) ∧
      (∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) g (σ' : G) (b : ZMod p), (t0 = 0 ∨ t0 ^ N ≠ 1) → ScalesParameterByRootOfUnity N n u g →
        MoretBaillyTheory.DecOn q g Set.univ σ' → ActsOnRootsOfUnityByPow p σ' b → (lam g : kl p) * ((b.val : ℕ) : kl p) ^ (N - 2) = 1) ∧
      (∀ g, ScalesParameterByRootOfUnity N n u g → (F.rhob (h * g * h⁻¹)).val.trace = (lam g : kl p) * (F.rhob g)⁻¹.val.trace) ∧
      ∀ g, Geo g → lam g = 1 := by
  refine ⟨DworkFamily.G.DworkGenericSpecialisation.lam p (N - 2), fun g g' hg hg' => ?_, fun g hg => ?_,
    fun t0 q g σ' b _ hg hd hb => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨s, -, -, os, -⟩ := hg
    obtain ⟨s', -, -, os', -⟩ := hg'
    rw [DworkFamily.G.DworkGenericSpecialisation.lam_eq _ (over_mul os os'), DworkFamily.G.DworkGenericSpecialisation.lam_eq _ os, DworkFamily.G.DworkGenericSpecialisation.lam_eq _ os',
      DworkFamily.G.DworkGenericSpecialisation.cyclotomic_mod_mul, mul_inv, mul_pow]
  · obtain ⟨s, -, -, os, -⟩ := hg
    rw [DworkFamily.G.DworkGenericSpecialisation.lam_eq _ (over_mul (over_mul ho os) (over_inv ho)), DworkFamily.G.DworkGenericSpecialisation.lam_eq _ os,
      DworkFamily.G.DworkGenericSpecialisation.cyclotomic_mod_mul, DworkFamily.G.DworkGenericSpecialisation.cyclotomic_mod_mul]
    have e : DworkFamily.G.DworkGenericSpecialisation.cy p σ * DworkFamily.G.DworkGenericSpecialisation.cy p s * DworkFamily.G.DworkGenericSpecialisation.cy p σ⁻¹ = DworkFamily.G.DworkGenericSpecialisation.cy p s := by
      rw [mul_comm (DworkFamily.G.DworkGenericSpecialisation.cy p σ), mul_assoc, ← DworkFamily.G.DworkGenericSpecialisation.cyclotomic_mod_mul, mul_inv_cancel, cyclotomic_apply_one, mul_one]
    rw [e]
  · have ov : Over g σ' := fun x => hd.2 x (Set.mem_univ x)
    rw [DworkFamily.G.DworkGenericSpecialisation.lam_eq _ ov, ← DworkFamily.G.DworkGenericSpecialisation.cyclotomic_mod_val p hb, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
  · have hk : ScalesParameterByRootOfUnity N n u (h * g * h⁻¹) := DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation.P.inG0_conj hP ho hN hg
    obtain ⟨s, -, -, os, -⟩ := id hg
    have P := O.pol h σ a ho ha hO hN g s hg os
    set A := (O.ro (h * g * h⁻¹)).val with hA
    set C := ((O.ro g)⁻¹).val with hC
    have tA : (gn (O.ro (h * g * h⁻¹))).val.trace = ((A.trace : Ol p) : Ql p) := tr_map (algebraMap (Ol p) (Ql p)) A
    have tC : (gn (O.ro g)⁻¹).val.trace = ((C.trace : Ol p) : Ql p) := tr_map (algebraMap (Ol p) (Ql p)) C
    rw [tA, tC] at P
    have E : DworkFamily.G.DworkGenericSpecialisation.zO p (DworkFamily.G.DworkGenericSpecialisation.cZ p s) ^ (N - 2) * A.trace = C.trace := Subtype.ext (by
      rw [← P]
      simp [DworkFamily.G.DworkGenericSpecialisation.coe_padicIntInclusion, eps])
    have R := congrArg (residue (Ol p)) E
    rw [map_mul, map_pow] at R
    have rA : (F.rhob (h * g * h⁻¹)).val.trace = residue (Ol p) A.trace := by
      rw [← O.red _ hk]; exact tr_map _ A
    have rC : (F.rhob g)⁻¹.val.trace = residue (Ol p) C.trace := by
      rw [← O.red _ hg, ← map_inv]; exact tr_map _ C
    have hu : (((DworkFamily.G.DworkGenericSpecialisation.cy p s)⁻¹ ^ (N - 2) : (kl p)ˣ) : kl p) *
        ((DworkFamily.G.DworkGenericSpecialisation.cy p s : (kl p)ˣ) : kl p) ^ (N - 2) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
    have hc : ((DworkFamily.G.DworkGenericSpecialisation.cy p s : (kl p)ˣ) : kl p) =
        residue (Ol p) (DworkFamily.G.DworkGenericSpecialisation.zO p (DworkFamily.G.DworkGenericSpecialisation.cZ p s)) := rfl
    rw [DworkFamily.G.DworkGenericSpecialisation.lam_eq _ os, rC, ← R, ← hc, ← mul_assoc, hu, one_mul, rA]
  · rw [DworkFamily.G.DworkGenericSpecialisation.lam_eq _ hg.1, cyclotomic_apply_one, inv_one, one_pow]

end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage.ResidualFamilyPolarisation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage.GeometricMonodromyPolarisation
open DworkFamily DworkFamily.F DworkFamily.F.Fr DworkFamily.ResidualMatchingAllRanks.DworkCurveMonodromyGroups DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation.P DworkFamily.ResidualMatchingAllRanks.FiniteFieldMonodromyPolarisation
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.P DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

theorem polarised_of_geometrically_irreducible {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j}
    (hP : IsDworkParameterAnyRank N n u) (F : Fam N n u q j J) (O : DeRhamReciprocity.MonodromyResidualImage.IntegralFamilyMonodromy F) (hI : IrG F) : DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage.PolarisedGeomTrivialMultiplier F := by
  intro h σ a ho ha hO hN
  obtain ⟨lam, l1, l2, l3, l4, l5⟩ := DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage.ResidualFamilyPolarisation.exists_residual_trace_polarisation hP F O h σ a ho ha hO hN
  have hc : ∀ g, g ∈ DworkMonodromyDomain N n u hP → h * g * h⁻¹ ∈ DworkMonodromyDomain N n u hP := fun g hg => inG0_conj hP ho hN hg
  let R : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob g.1)
    (fun a b => F.mul _ _ a.2 b.2)
  let ρ₂ : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob (h * g.1 * h⁻¹))
    (fun a b => by
      have := F.mul _ _ (hc _ a.2) (hc _ b.2)
      rw [← this]
      congr 1
      show h * (a.1 * b.1) * h⁻¹ = _
      group)
  let ρ₁ : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => unitSmulGL (lam g.1) (invTransposeHom (R g)))
    (fun a b => by
      show unitSmulGL (lam (a.1 * b.1)) (invTransposeHom (R (a * b))) = _
      rw [l1 _ _ a.2 b.2, map_mul, map_mul, unitSmulGL_mul])
  have hAC : IsAlgClosed (kl q) := ValuationSubring.isAlgClosed_residueField _
  have h1v : ∀ x : ↥(DworkMonodromyDomain N n u hP), (ρ₁ x).val = ((lam x.1 : (kl q)ˣ) : kl q) • ((F.rhob x.1)⁻¹.val)ᵀ :=
    fun x => rfl
  obtain ⟨X, hX⟩ := DworkFamily.FontaineMazurCoprimeCase.brauerNesbittIrreducibleAnyChar_holds (kl q) n _ ρ₁ ρ₂
    (fun x => by
      rw [h1v, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
      exact (l4 x.1 x.2).symm)
    (fun V hV => by
      refine eq_bot_or_eq_top_of_transpose_stable {A | ∃ g, Geo g ∧ A = (F.rhob g).val} ?_ V ?_
      · intro W hW
        exact hI W (fun g hg v hv => hW _ ⟨g, hg, rfl⟩ v hv)
      · rintro _ ⟨g, hg, rfl⟩ v hv
        let x : ↥(DworkMonodromyDomain N n u hP) := ⟨g, mem_dworkMonodromyDomain_of_geometric hP hg⟩
        have hR : (F.rhob (x⁻¹).1)⁻¹ = F.rhob g := by
          have := map_inv R x
          show (R x⁻¹)⁻¹ = R x
          rw [this, inv_inv]
        have e := hV x⁻¹ v hv
        rw [h1v, hR, Matrix.smul_mulVec] at e
        have := V.smul_mem (((lam (x⁻¹).1)⁻¹ : (kl q)ˣ) : kl q) e
        rwa [smul_smul, Units.inv_mul, one_smul] at this)
  refine ⟨lam, X, l1, l2, l3, fun g hg => ?_, l5⟩
  have := congrArg Units.val (hX ⟨g, hg⟩)
  rw [Units.val_mul, Units.val_mul, h1v] at this
  show (ρ₂ ⟨g, hg⟩).val = _
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage.GeometricMonodromyPolarisation
end
end
section

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage

theorem scPolM_holds : ScPolM := fun _ _ _ _ _ _ _ F hP _ O hI => GeometricMonodromyPolarisation.polarised_of_geometrically_irreducible hP F O hI

end DeRhamReciprocity.MonodromyResidualImage.GeometricMonodromyImage

end
end
