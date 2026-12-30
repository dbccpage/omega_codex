import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.CliffordPrimeRank
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.OneFactor
section
open scoped Matrix Polynomial Classical
open PadicHodge Matrix Polynomial
noncomputable section
namespace EichlerShimuraIwahori.RankOneSenPolynomial
variable {p : ℕ} [Fact p.Prime]

def topLeftEntry {n : ℕ} (ρ : LRep p (n + 1)) (g : Γ p) : Qp p := (ρ g).val 0 0
def entryUnit {n : ℕ} (ρ : LRep p (n + 1)) (g : Γ p) : (Qp p)ˣ :=
  if h : topLeftEntry ρ g = 0 then 1 else Units.mk0 _ h
def scalarRepOfEntry {n : ℕ} (ρ : LRep p (n + 1)) (m : ℕ) : LRep p m := fun g =>
  Units.map (Matrix.scalar (Fin m) : Qp p →+* Matrix (Fin m) (Fin m) (Qp p)).toMonoidHom (entryUnit ρ g)

theorem scalarRepOfEntry_val {n : ℕ} (ρ : LRep p (n + 1)) (m : ℕ) (g : Γ p) :
    (scalarRepOfEntry ρ m g).val = Matrix.scalar (Fin m) ((entryUnit ρ g : (Qp p)ˣ) : Qp p) := rfl

section
variable {n : ℕ} {ρ : LRep p (n + 1)} {U : Subgroup (Γ p)}
  (hsc : ∀ g ∈ U, ∃ c : Qp p, (ρ g).val = Matrix.scalar (Fin (n + 1)) c)
include hsc

theorem val_eq {g : Γ p} (hg : g ∈ U) : (ρ g).val = Matrix.scalar (Fin (n + 1)) (topLeftEntry ρ g) := by
  obtain ⟨c, hc⟩ := hsc g hg
  have : topLeftEntry ρ g = c := by simp [topLeftEntry, hc]
  rw [this, hc]

theorem topLeftEntry_ne_zero {g : Γ p} (hg : g ∈ U) : topLeftEntry ρ g ≠ 0 := by
  intro h
  have h1 := val_eq hsc hg
  rw [h, map_zero] at h1
  have := (ρ g).isUnit
  rw [h1] at this
  exact not_isUnit_zero this

theorem entryUnit_val {g : Γ p} (hg : g ∈ U) : ((entryUnit ρ g : (Qp p)ˣ) : Qp p) = topLeftEntry ρ g := by
  simp [entryUnit, topLeftEntry_ne_zero hsc hg]

theorem topLeftEntry_mul {a b : Γ p} (ha : a ∈ U) (hb : b ∈ U) (hm : ρ (a * b) = ρ a * ρ b) :
    topLeftEntry ρ (a * b) = topLeftEntry ρ a * topLeftEntry ρ b := by
  have h := congrArg (fun M : GL (Fin (n + 1)) (Qp p) => M.val 0 0) hm
  simp only [Units.val_mul] at h
  rw [val_eq hsc ha, val_eq hsc hb, ← map_mul] at h
  simpa [topLeftEntry] using h

end

section
variable {n : ℕ} {ρ : LRep p (n + 1)} {U : Subgroup (Γ p)}

theorem isRepL_scalarRepOfEntry (hU : IsRepL U ρ) (hsc : ∀ g ∈ U, ∃ c : Qp p, (ρ g).val = Matrix.scalar (Fin (n + 1)) c)
    (m : ℕ) : IsRepL U (scalarRepOfEntry ρ m) := by
  refine ⟨hU.1, fun a ha b hb => ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_mul, scalarRepOfEntry_val, scalarRepOfEntry_val, scalarRepOfEntry_val, entryUnit_val hsc (U.mul_mem ha hb), entryUnit_val hsc ha, entryUnit_val hsc hb,
      topLeftEntry_mul hsc ha hb (hU.2.1 a ha b hb), map_mul]
  · have he : ContinuousOn (topLeftEntry ρ) U := by
      have := hU.2.2
      exact ((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn this
    have hc : ContinuousOn (fun g => Matrix.scalar (Fin m) (topLeftEntry ρ g)) U := by
      simp only [Matrix.scalar_apply]
      exact (continuous_id.matrix_diagonal.comp (continuous_pi fun _ => continuous_id)).comp_continuousOn he
    refine hc.congr fun g hg => ?_
    rw [scalarRepOfEntry_val, entryUnit_val hsc hg]

theorem blk_scalarRepOfEntry (m : ℕ) : PhiModuleTheory.T.Blk ⊤ (scalarRepOfEntry ρ (m + 1 + 1)) (scalarRepOfEntry ρ (m + 1)) (scalarRepOfEntry ρ 1) := by
  intro g _
  refine ⟨0, ?_⟩
  simp only [scalarRepOfEntry_val, Matrix.scalar_apply]
  rw [Matrix.fromBlocks_diagonal, show Sum.elim (fun _ : Fin (m + 1) => ((entryUnit ρ g : (Qp p)ˣ) : Qp p))
      (fun _ : Fin 1 => ((entryUnit ρ g : (Qp p)ˣ) : Qp p)) = fun _ => ((entryUnit ρ g : (Qp p)ˣ) : Qp p) from
      funext fun x => by cases x <;> rfl, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  rfl

end

section
variable {n : ℕ} {ρ : LRep p (n + 1)} {U : Subgroup (Γ p)}

theorem sen_pow (hS : PhiModuleTheory.T.SenPolynomialLaws p) (hU : IsRepL U ρ)
    (hsc : ∀ g ∈ U, ∃ c : Qp p, (ρ g).val = Matrix.scalar (Fin (n + 1)) c) (δ : Γ p) (Q : (Qp p)[X])
    (hQ : PhiModuleTheory.T.IsSen (scalarRepOfEntry ρ 1) δ Q) : ∀ m : ℕ, PhiModuleTheory.T.IsSen (scalarRepOfEntry ρ (m + 1)) δ (Q ^ (m + 1))
  | 0 => by simpa using hQ
  | m + 1 => by
    obtain ⟨P', hP'⟩ := hS.ex (m + 1 + 1) U (scalarRepOfEntry ρ (m + 1 + 1)) δ (isRepL_scalarRepOfEntry hU hsc _)
    have e := hS.blk (m + 1) 1 U (scalarRepOfEntry ρ (m + 1 + 1)) (scalarRepOfEntry ρ (m + 1)) (scalarRepOfEntry ρ 1) δ P' _ _ (isRepL_scalarRepOfEntry hU hsc _)
      (fun g _ => blk_scalarRepOfEntry m g trivial) hP' (sen_pow hS hU hsc δ Q hQ m) hQ
    rw [e, ← pow_succ] at hP'
    exact hP'

theorem roots_wPol (w : Fin (n + 1) → ℤ) :
    (PhiModuleTheory.T.wPol (p := p) w).roots = Finset.univ.val.map fun l => (w l : Qp p) := by
  rw [PhiModuleTheory.T.wPol, Finset.prod_eq_multiset_prod]
  have : (Finset.univ.val.map fun l => X - C (w l : Qp p)) =
      (Finset.univ.val.map fun l => (w l : Qp p)).map fun a => X - C a := by rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

theorem rank_one (hS : PhiModuleTheory.T.SenPolynomialLaws p) (hU : IsRepL U ρ)
    (hsc : ∀ g ∈ U, ∃ c : Qp p, (ρ g).val = Matrix.scalar (Fin (n + 1)) c) (δ : Γ p) (w : Fin (n + 1) → ℤ)
    (hw : Function.Injective w) (hP : PhiModuleTheory.T.IsSen ρ δ (PhiModuleTheory.T.wPol w)) : n = 0 := by
  obtain ⟨Q, hQ⟩ := hS.ex 1 U (scalarRepOfEntry ρ 1) δ (isRepL_scalarRepOfEntry hU hsc 1)
  have h1 := sen_pow hS hU hsc δ Q hQ n
  have h2 : PhiModuleTheory.T.IsSen ρ δ (Q ^ (n + 1)) := by
    refine hS.res (n + 1) U (scalarRepOfEntry ρ (n + 1)) ρ 1 1 δ _ hU.1 (fun g hg => ?_) ⟨U, isRepL_scalarRepOfEntry hU hsc _⟩ (by simpa using h1)
    apply Units.ext
    simp only [inv_one, one_mul, mul_one]
    rw [scalarRepOfEntry_val, entryUnit_val hsc hg, val_eq hsc hg]
  have e := hS.uq (n + 1) ρ δ _ _ hP h2
  have hr := congrArg Polynomial.roots e
  rw [roots_wPol, Polynomial.roots_pow] at hr
  have hc := congrArg (Multiset.count ((w 0 : ℤ) : Qp p)) hr
  have hnd : (Finset.univ.val.map fun l => (w l : Qp p)).Nodup :=
    Multiset.Nodup.map (fun a b h => hw (Int.cast_injective h)) Finset.univ.nodup
  rw [Multiset.count_eq_one_of_mem hnd (Multiset.mem_map.2 ⟨0, Finset.mem_univ_val _, rfl⟩), Multiset.count_nsmul] at hc
  have := Nat.eq_one_of_mul_eq_one_right hc.symm
  omega

end
end EichlerShimuraIwahori.RankOneSenPolynomial
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
noncomputable section
namespace EichlerShimuraIwahori.HodgeTateRegularNotScalar

theorem expectedWeights_injective {n : ℕ} (b : Fin (n + 1) → ℤ) (hb : Antitone b) : Function.Injective (NonPolarizableAndCovers.exW b) := by
  refine StrictAnti.injective fun i j hij => ?_
  unfold NonPolarizableAndCovers.exW
  have h0 := hb hij.le
  have h1 : n - j.val < n - i.val := by have := j.isLt; omega
  have h2 : ((n - j.val : ℕ) : ℤ) < ((n - i.val : ℕ) : ℤ) := by exact_mod_cast h1
  linarith

theorem scal_mat {p N : ℕ} [Fact p.Prime] (M : Matrix (Fin N) (Fin N) (Ql p)) (c : Ql p)
    (h : ∀ v, M *ᵥ v = c • v) : M = Matrix.scalar (Fin N) c := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.scalar_apply, Matrix.diagonal_apply, Pi.single_apply, eq_comm] using this

theorem htReg_core (hG : NonPolarizableAndCovers.GeoPol) (hGl : NonPolarizableAndCovers.Glue) (hL : NonPolarizableAndCovers.LocalDeRhamSenInputs) : InducedCharpolyCompatibility.NotScalarOnOpenSubgroup := by
  intro k _ _ p _ ι n P r hx hI hSc
  obtain ⟨hpr, -, -, ⟨w₀, hw₀, -⟩, hRA, hRep, hSS, hcof⟩ := hx
  obtain ⟨a, ha⟩ := hRA.1
  obtain ⟨Q, hQm, hQo⟩ := WeilDeligneTheory.exists_over k w₀
  let v : UnitarySimilitudeShimura.Over k w₀ := ⟨Q, hQm, hQo.symm⟩
  have hE : NonPolarizableAndCovers.ExD ι a v.P r := hG k p ι n P a r hRA ha ⟨hRep, hSS, hcof⟩ w₀ v hw₀
  obtain ⟨⟨hfd, hmax, hpP, -⟩, hall⟩ := id hE
  obtain ⟨j, hj⟩ := LarsenPink.exists_ind hmax hpP
  have hgl := hGl p (n + 1) k v.P r hmax hpP hRep
  obtain ⟨w, hDR, hw⟩ := ((hgl.1 _).1 hE) j hj
  have hSen := hgl.2.1 j w hj hDR
  have hinj : Function.Injective w := by
    have hnd : (Finset.univ.val.map w).Nodup := by
      rw [← hw]; exact Multiset.Nodup.map (expectedWeights_injective _ (ha _).1) Finset.univ.nodup
    exact fun x y h => Multiset.inj_on_of_nodup_map hnd x (Finset.mem_univ_val _) y (Finset.mem_univ_val _) h
  have hH : PadicHodge.IsRepL (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) := (hall j hj).1.1
  obtain ⟨L, hLf, -, hsc⟩ := hSc
  have := hLf
  let U : Subgroup (PadicHodge.Γ p) := PadicHodge.localGaloisComap j k v.P ⊓ (Gal L).comap (PadicHodge.res j)
  have hU : PadicHodge.IsRepL U (PadicHodge.localPullbackRep j r) :=
    ⟨hH.1.inter ((isOpen_Gal L).preimage (LarsenPink.res_cont j)), fun a ha b hb => hH.2.1 a ha.1 b hb.1,
      hH.2.2.mono fun x hx => hx.1⟩
  have hscU : ∀ g ∈ U, ∃ c : PadicHodge.Qp p, (PadicHodge.localPullbackRep j r g).val = Matrix.scalar (Fin (n + 1)) c := by
    intro g hg
    obtain ⟨c, hc⟩ := hsc (PadicHodge.res j g) hg.2
    exact ⟨c, scal_mat _ c hc⟩
  have h0 := RankOneSenPolynomial.rank_one ((hL p).2.1) hU hscU 1 w hinj hSen
  subst h0
  exact Nat.not_prime_one hpr

end EichlerShimuraIwahori.HodgeTateRegularNotScalar
end
end
section
namespace EichlerShimuraIwahori

theorem htReg_of (h : NonPolarizableAndCovers.GeoPol) : InducedCharpolyCompatibility.NotScalarOnOpenSubgroup := HodgeTateRegularNotScalar.htReg_core h NonPolarizableAndCovers.glue NonPolarizableAndCovers.locM

end EichlerShimuraIwahori

end
