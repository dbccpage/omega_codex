import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FamiliesAwayFromEll
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.RealPlaceTangentBound
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.TangentDerivationConjugation
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem pt_apply {A : CompleteNoetherianLocalAlgebra E} (y : OPt A) (a : A.R) : y.pt a = ((y a : OE E) : Ql l) := rfl

theorem der_one {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} {y : OPt A} (D : Tan A I y.pt) : D.1 1 = 0 := by
  have h := D.2.1 1 1
  simp only [mul_one, map_one, one_mul] at h
  linear_combination -h

theorem der_alg {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} {y : OPt A} (D : Tan A I y.pt) (o : OE E) :
    D.1 (algebraMap (OE E) A.R o) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, der_one, smul_zero]

theorem der_ker {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} {y : OPt A} (D : Tan A I y.pt) (s : Set A.R)
    (hs : ∀ g ∈ s, D.1 g = 0) (hy : ∀ g ∈ s, y g = 0) :
    ∀ x ∈ Ideal.span s, D.1 x = 0 ∧ y x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => exact ⟨hs x h, hy x h⟩
  | zero => simp
  | add x z _ _ h1 h2 => simp [h1.1, h2.1, h1.2, h2.2]
  | smul a x _ h => refine ⟨?_, by simp [h.2]⟩
                    rw [smul_eq_mul, D.2.1, pt_apply, pt_apply, h.1, h.2]; simp

theorem der_eq_zero {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} {y : OPt A} (D : Tan A I y.pt) (s : Set A.R)
    (hsp : Ideal.span s = RingHom.ker y) (hs : ∀ g ∈ s, D.1 g = 0) : D = 0 := by
  have hy : ∀ g ∈ s, y g = 0 := fun g hg => by
    have : g ∈ Ideal.span s := Ideal.subset_span hg
    rw [hsp] at this; exact this
  ext r
  have hr : r - algebraMap (OE E) A.R (y r) ∈ Ideal.span s := by
    rw [hsp, RingHom.mem_ker, map_sub, AlgHom.commutes]; simp
  have h := (der_ker D s hs hy _ hr).1
  rw [map_sub, der_alg, sub_zero] at h
  simpa using h

theorem tanFin (A : CompleteNoetherianLocalAlgebra E) (I : Ideal A.R) (y : OPt A) : FiniteDimensional (Ql l) (Tan A I y.pt) := by
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (RingHom.ker (y : A.R →+* OE E)) :)
  let Φ : Tan A I y.pt →ₗ[Ql l] (s → Ql l) :=
    { toFun := fun D g => D.1 g
      map_add' := fun D D' => by ext g; simp
      map_smul' := fun c D => by ext g; simp }
  refine Module.Finite.of_injective Φ fun D D' h => ?_
  rw [← sub_eq_zero]
  refine der_eq_zero (D - D') (s : Set A.R) hs fun g hg => ?_
  have := congrFun h ⟨g, hg⟩
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
  simp [this]

theorem card_inf (F : Fld) (h : AutomorphyLiftingStatement.TR F) : Nat.card (InfinitePlace F) = Module.finrank ℚ F := by
  have : NumberField F := { to_finiteDimensional := h.1 }
  have := h.2
  rw [Nat.card_eq_fintype_card, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, IsTotallyReal.finrank]

theorem conj_sq {F : Fld} {v : InfinitePlace F} {c : G} (h : WeilDeligneTheory.IsConjAt F v c) : c * c = 1 := by
  obtain ⟨φ, -, hφ⟩ := h
  ext z
  apply φ.injective
  simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply, hφ, Complex.conj_conj]

theorem conj_gc {F : Fld} {v : InfinitePlace F} {c : G} (h : WeilDeligneTheory.IsConjAt F v c) : GreenbergWilesCohomology.Conj c :=
  ⟨h.choose, h.choose_spec.2⟩

end FramedDeformation.TangentDerivationConjugation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.TangentSpaceDimensionBound
open FramedDeformation.TangentBoundStatements₂ FramedDeformation.TangentDerivationConjugation
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

def zl {A : CompleteNoetherianLocalAlgebra E} (I : Ideal A.R) (y : OPt A) (H : Subgroup G) (r : G → BlockMatrix₃ m A.R) :
    Tan A I y.pt →ₗ[Ql l] (G → BlockMatrix₃ m (Ql l)) where
  toFun δ := zc H r δ.1
  map_add' δ δ' := by funext g; ext i j; by_cases hg : g ∈ H <;> simp [zc, hg]
  map_smul' c δ := by funext g; ext i j; by_cases hg : g ∈ H <;> simp [zc, hg]

theorem tan_bot {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} {y : OPt A} (δ : Tan A I y.pt) : δ.1 ∈ Tan A ⊥ y.pt :=
  ⟨δ.2.1, fun a ha => by rw [Ideal.mem_bot.1 ha, map_zero]⟩

def pb {R₀ Rp : CompleteNoetherianLocalAlgebra E} (f : Rp.R →ₐ[OE E] R₀.R) (J : Ideal Rp.R) (y : OPt R₀) :
    Tan R₀ (J.map f) y.pt →ₗ[Ql l] Tan Rp J (OPt.pt (y.comp f)) where
  toFun δ := ⟨δ.1.comp f.toLinearMap, fun a b => by
      show δ.1 (f (a * b)) = _
      rw [map_mul, δ.2.1]; rfl,
    fun a ha => δ.2.2 _ (Ideal.mem_map_of_mem f ha)⟩
  map_add' δ δ' := rfl
  map_smul' c δ := rfl

theorem tangentPullback_apply {R₀ Rp : CompleteNoetherianLocalAlgebra E} (f : Rp.R →ₐ[OE E] R₀.R) (J : Ideal Rp.R) (y : OPt R₀)
    (δ : Tan R₀ (J.map f) y.pt) (a : Rp.R) : (pb f J y δ).1 a = δ.1 (f a) := rfl

theorem one_mod {E : Cf l} {H : Subgroup G} {σ R : G → BlockMatrix₃ m (OE E)}
    (h1 : ∀ g ∈ H, ∀ i j, ‖((σ g i j - R g i j : OE E) : Ql l)‖ < 1) (h2 : OneMod H (maximalIdealExtension E (OE E)) R) :
    OneMod H (maximalIdealExtension E (OE E)) σ := by
  intro g hg s t
  have e : (σ g - 1) s t = (σ g s t - R g s t) + (R g - 1) s t := by
    simp only [Matrix.sub_apply]; ring
  rw [e]
  exact add_mem (Ideal.subset_span ⟨_, h1 g hg s t, rfl⟩) (h2 g hg s t)

set_option maxHeartbeats 1000000 in
theorem tanBd (hDet : Det) (hPt : PointOfLiftIsLift) (hCo : Cocyc) (hOff : LocOff) (hRe : LocReal) : T.TanBd := by
  intro l _ E m D Rp ρ f Jp dp y hOk hAt hP hTp
  have : NumberField D.F := { to_finiteDimensional := hOk.cm.tr.1 }
  let zP : {P : D.T // (l : Zb) ∉ P.1} → (Tan D.R₀ (Jp.map f) y.pt →ₗ[Ql l] (G → BlockMatrix₃ m (Ql l))) :=
    fun P => zl _ y (dgp D.F D.T D.c (Sum.inl P.1)) (D.ρ (Sum.inl P.1))
  let zV : InfinitePlace D.F → (Tan D.R₀ (Jp.map f) y.pt →ₗ[Ql l] (G → BlockMatrix₃ m (Ql l))) :=
    fun v => zl _ y (dgp D.F D.T D.c (Sum.inr v)) (D.ρ (Sum.inr v))
  let Ψ := (pb f Jp y).prod ((LinearMap.pi fun P => (zP P).rangeRestrict).prod
    (LinearMap.pi fun v => (zV v).rangeRestrict))
  have hk : LinearMap.ker Ψ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun δ hδ => ?_
    have h1 : pb f Jp y δ = 0 := congrArg Prod.fst hδ
    have h2 : ∀ P, zP P δ = 0 := fun P => by
      have := congrArg Subtype.val (congrFun (congrArg (fun p => p.2.1) hδ) P); exact this
    have h3 : ∀ v, zV v δ = 0 := fun v => by
      have := congrArg Subtype.val (congrFun (congrArg (fun p => p.2.2) hδ) v); exact this
    apply Subtype.ext
    refine hDet l E m D.pol D.L D.a D.R' (FramedPlace D.F D.T) (dgp D.F D.T D.c) D.R₀ D.ρ y δ.1 hOk.fd hOk.locR
      (tan_bot δ) ?_
    rintro (P | v) g hg i j
    · by_cases hl : (l : Zb) ∈ P.1
      · have hg0 : g ∈ AutomorphyLiftingStatement.loc D.F P.1 := hg
        have hg' : g ∈ AutomorphyLiftingStatement.loc D.L P.1 :=
          Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg0).1, hOk.split _ P.2 hg0⟩
        have e := hAt.2 ⟨P, hl⟩ g hg'
        rw [← e, Matrix.map_apply, ← tangentPullback_apply f Jp y δ, h1]; rfl
      · have := congrFun (congrFun (congrFun (h2 ⟨P, hl⟩) g) i) j
        simpa [zP, zl, zc, hg] using this
    · have := congrFun (congrFun (congrFun (h3 v) g) i) j
      simpa [zV, zl, zc, hg] using this
  have := tanFin D.R₀ (Jp.map f) y
  have e := LinearMap.finrank_range_add_finrank_ker (K := Ql l) (V := Tan D.R₀ (Jp.map f) y.pt)
    (V₂ := Tan Rp Jp (OPt.pt (y.comp f)) × ((P : {P : D.T // (l : Zb) ∉ P.1}) → LinearMap.range (zP P)) ×
      ((v : InfinitePlace D.F) → LinearMap.range (zV v))) Ψ
  rw [hk, finrank_bot, add_zero] at e
  have fP : ∀ P : {P : D.T // (l : Zb) ∉ P.1}, FiniteDimensional (Ql l) (LinearMap.range (zP P)) ∧
      Module.finrank (Ql l) (LinearMap.range (zP P)) ≤ Nat.card (Omg m D.pol) := fun P => by
    have hL := hPt l E m D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1.1) D.R₀ (D.ρ (Sum.inl P.1)) y hOk.fd
      (hOk.locR.1 (Sum.inl P.1))
    exact hOff l E m D.pol D.F D.L D.a D.R' (fun g => (D.ρ (Sum.inl P.1) g).map y) P.1.1 _ hOk.fd
      hOk.cm.tr.1 (hOk.reps.1 _ P.1.2) P.2 (hOk.split _ P.1.2) hL (one_mod hL.red (hP P.1 P.2).1)
      (hP P.1 P.2).2 (by
        rintro z ⟨δ, rfl⟩
        exact hCo l E m D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1.1) D.R₀ (D.ρ (Sum.inl P.1)) y δ.1 hOk.fd
          (hOk.locR.1 (Sum.inl P.1)) (tan_bot δ))
  have fV : ∀ v : InfinitePlace D.F, FiniteDimensional (Ql l) (LinearMap.range (zV v)) ∧
      Module.finrank (Ql l) (LinearMap.range (zV v)) ≤ omR m D.pol := fun v => by
    have hL := hPt l E m D.pol D.L D.a D.R' (Subgroup.zpowers (D.c v : G)) D.R₀ (D.ρ (Sum.inr v)) y hOk.fd
      (hOk.locR.1 (Sum.inr v))
    exact hRe l E m D.pol D.L D.a _ (D.c v : G) _ (conj_sq (hOk.conj v))
      (hOk.cm.cx _ (conj_gc (hOk.conj v))) hL.gh (fun hp => hOk.sym hp v) (by
        rintro z ⟨δ, rfl⟩
        exact hCo l E m D.pol D.L D.a D.R' (Subgroup.zpowers (D.c v : G)) D.R₀ (D.ρ (Sum.inr v)) y δ.1
          hOk.fd (hOk.locR.1 (Sum.inr v)) (tan_bot δ))
  have := tanFin Rp Jp (y.comp f)
  have : ∀ P, FiniteDimensional (Ql l) (LinearMap.range (zP P)) := fun P => (fP P).1
  have : ∀ v, FiniteDimensional (Ql l) (LinearMap.range (zV v)) := fun v => (fV v).1
  have h1 : Module.finrank (Ql l) (LinearMap.range Ψ) ≤ _ := Submodule.finrank_le _
  have : Module.Free (Ql l) (Tan Rp Jp (OPt.pt (y.comp f))) :=
    Module.Free.of_divisionRing (Ql l) (Tan Rp Jp (OPt.pt (y.comp f)))
  have : ∀ P, Module.Free (Ql l) (LinearMap.range (zP P)) := fun P =>
    Module.Free.of_divisionRing (Ql l) (LinearMap.range (zP P))
  have : ∀ v, Module.Free (Ql l) (LinearMap.range (zV v)) := fun v =>
    Module.Free.of_divisionRing (Ql l) (LinearMap.range (zV v))
  have : Module.Free (Ql l) ((P : {P : D.T // (l : Zb) ∉ P.1}) → LinearMap.range (zP P)) :=
    Module.Free.of_divisionRing (Ql l) ((P : {P : D.T // (l : Zb) ∉ P.1}) → LinearMap.range (zP P))
  have : Module.Free (Ql l) ((v : InfinitePlace D.F) → LinearMap.range (zV v)) :=
    Module.Free.of_divisionRing (Ql l) ((v : InfinitePlace D.F) → LinearMap.range (zV v))
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype] at h1
  have s1 : ∑ P : {P : D.T // (l : Zb) ∉ P.1}, Module.finrank (Ql l) (LinearMap.range (zP P)) ≤
      Nat.card (Omg m D.pol) * Nat.card {P : D.T // (l : Zb) ∉ P.1} := by
    calc _ ≤ ∑ _P : {P : D.T // (l : Zb) ∉ P.1}, Nat.card (Omg m D.pol) := Finset.sum_le_sum fun P _ => (fP P).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have s2 : ∑ v : InfinitePlace D.F, Module.finrank (Ql l) (LinearMap.range (zV v)) ≤
      omR m D.pol * Module.finrank ℚ D.F := by
    calc _ ≤ ∑ _v : InfinitePlace D.F, omR m D.pol := Finset.sum_le_sum fun v _ => (fV v).2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← card_inf D.F hOk.cm.tr,
          Nat.card_eq_fintype_card]
  have hT : Module.finrank (Ql l) (Tan Rp Jp (OPt.pt (y.comp f))) ≤ dp := hTp
  show Module.finrank (Ql l) (Tan D.R₀ (Jp.map f) y.pt) ≤
    dp + Nat.card (Omg m D.pol) * Nat.card {P : D.T // (l : Zb) ∉ P.1} + omR m D.pol * Module.finrank ℚ D.F
  omega

end FramedDeformation.TangentSpaceDimensionBound
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.TangentDerivationMatrix
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem pt_ap {A : CompleteNoetherianLocalAlgebra E} (y : OPt A) (a : A.R) : y.pt a = ((y a : OE E) : Ql l) := rfl

variable {A : CompleteNoetherianLocalAlgebra E} {y : OPt A} {δ : A.R →ₗ[OE E] Ql l}

theorem d_one (h : δ ∈ Tan A ⊥ y.pt) : δ 1 = 0 := by
  have e := h.1 1 1
  simp only [mul_one, map_one, one_mul] at e
  linear_combination -e

theorem d_alg (h : δ ∈ Tan A ⊥ y.pt) (o : OE E) : δ (algebraMap (OE E) A.R o) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, d_one h, smul_zero]

theorem d_span (h : δ ∈ Tan A ⊥ y.pt) (s : Set A.R) (C : ℝ) (hs : ∀ g ∈ s, ‖δ g‖ ≤ C)
    (hy : ∀ g ∈ s, y g = 0) (hC : 0 ≤ C) : ∀ x ∈ Ideal.span s, ‖δ x‖ ≤ C ∧ y x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hs x hx, hy x hx⟩
  | zero => simp [hC]
  | add x z _ _ h1 h2 =>
    refine ⟨?_, by simp [h1.2, h2.2]⟩
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.1 h2.1)
  | smul a x _ hx =>
    refine ⟨?_, by simp [hx.2]⟩
    have e : y.pt x = 0 := by rw [pt_ap, hx.2]; simp
    rw [smul_eq_mul, h.1, e, zero_mul, add_zero, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pt_le A y.pt a)).trans hx.1

theorem d_bdd (h : δ ∈ Tan A ⊥ y.pt) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖δ x‖ ≤ C := by
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (RingHom.ker (y : A.R →+* OE E)) :)
  refine ⟨1 + ∑ g ∈ s, ‖δ g‖, by positivity, fun x => ?_⟩
  have hC : ∀ g ∈ (s : Set A.R), ‖δ g‖ ≤ 1 + ∑ g ∈ s, ‖δ g‖ := fun g hg => by
    have := Finset.single_le_sum (f := fun g => ‖δ g‖) (fun _ _ => norm_nonneg _) hg
    linarith
  have hy : ∀ g ∈ (s : Set A.R), y g = 0 := fun g hg => by
    have : g ∈ Submodule.span A.R (s : Set A.R) := Submodule.subset_span hg
    rw [hs] at this; exact this
  have hr : x - algebraMap (OE E) A.R (y x) ∈ Ideal.span (s : Set A.R) := by
    change _ ∈ Submodule.span A.R (s : Set A.R)
    rw [hs, RingHom.mem_ker, map_sub]; simp
  have := (d_span h _ _ hC hy (by positivity) _ hr).1
  rwa [map_sub, d_alg h, sub_zero] at this

theorem d_pow (h : δ ∈ Tan A ⊥ y.pt) : ∃ C : ℝ, 0 < C ∧ ∃ c < (1 : ℝ), 0 ≤ c ∧
    ∀ K : ℕ, ∀ x ∈ maximalIdeal A.R ^ (K + 1), ‖δ x‖ ≤ C * c ^ K := by
  obtain ⟨C, hC, hB⟩ := d_bdd h
  obtain ⟨c, h1, h0, hc⟩ := pt_pow A y.pt
  refine ⟨C, hC, c, h1, h0, fun K => ?_⟩
  induction K with
  | zero => intro x _; simpa using hB x
  | succ K ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [h.1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        calc ‖y.pt a‖ * ‖δ b‖ ≤ c ^ (K + 1) * C :=
              mul_le_mul (hc (K + 1) a ha) (hB b) (norm_nonneg _) (by positivity)
          _ = C * c ^ (K + 1) := by ring
      · rw [norm_mul]
        have e1 : ‖y.pt b‖ ≤ c := by simpa using hc 1 b (by simpa using hb)
        calc ‖y.pt b‖ * ‖δ a‖ ≤ c * (C * c ^ K) := mul_le_mul e1 (ih a ha) (norm_nonneg _) h0
          _ = C * c ^ (K + 1) := by ring
    · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem d_mul {n : Type} [Fintype n] (h : δ ∈ Tan A ⊥ y.pt) (M N : Matrix n n A.R) :
    (M * N).map δ = M.map δ * N.map y.pt + M.map y.pt * N.map δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, h.1,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem tangent_map_one_matrix_eq_zero {n : Type} [DecidableEq n] (h : δ ∈ Tan A ⊥ y.pt) :
    (1 : Matrix n n A.R).map δ = 0 := by
  ext i j; by_cases e : i = j <;> simp [e, d_one h]

theorem tangent_map_splitSymmetricForm (m : ℕ) (h : δ ∈ Tan A ⊥ y.pt) : (SplitSymmetricForm m A.R).map δ = 0 := by
  ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [SplitSymmetricForm, e, d_one h]

theorem point_map_splitSymmetricForm (m : ℕ) (y : OPt A) : (SplitSymmetricForm m A.R).map y.pt = SplitSymmetricForm m (Ql l) := by
  ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [SplitSymmetricForm, e]

theorem tangent_map_smul_splitSymmetricForm (m : ℕ) (h : δ ∈ Tan A ⊥ y.pt) (o : OE E) :
    (algebraMap (OE E) A.R o • SplitSymmetricForm m A.R).map δ = 0 := by
  ext i j
  have := congrFun (congrFun (tangent_map_splitSymmetricForm m h) i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ← Algebra.smul_def, map_smul,
    Matrix.zero_apply] at this ⊢
  rw [this, smul_zero]

theorem map_tr {n : Type} {B : Type} (M : Matrix n n A.R) (f : A.R → B) : Mᵀ.map f = (M.map f)ᵀ := rfl

end FramedDeformation.TangentDerivationMatrix
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.TangentVectorCocycle
open FramedDeformation.TangentBoundStatements₂ FramedDeformation.TangentDerivationMatrix
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem coeMatrix_map_point {A : CompleteNoetherianLocalAlgebra E} (r : G → BlockMatrix₃ m A.R) (y : OPt A) (g : G) :
    qm (fun g => (r g).map y) g = (r g).map y.pt := by ext i j; rfl

theorem p_mul {A : CompleteNoetherianLocalAlgebra E} (y : OPt A) {n : Type} [Fintype n] (M N : Matrix n n A.R) :
    (M * N).map y.pt = M.map y.pt * N.map y.pt := by
  ext i j; simp [Matrix.mul_apply, map_sum]

theorem toBlocks12_map₃ {A B : Type} (M : BlockMatrix₃ m A) (f : A → B) : (M.map f).toBlocks₁₂ = M.toBlocks₁₂.map f := rfl
theorem toBlocks21_map₃ {A B : Type} (M : BlockMatrix₃ m A) (f : A → B) : (M.map f).toBlocks₂₁ = M.toBlocks₂₁.map f := rfl
theorem toBlocks11_map₄ {A B : Type} (M : BlockMatrix₃ m A) (f : A → B) : (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f := rfl
theorem toBlocks22_map₅ {A B : Type} (M : BlockMatrix₃ m A) (f : A → B) : (M.map f).toBlocks₂₂ = M.toBlocks₂₂.map f := rfl

theorem cocyc {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    {A : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m A.R} (y : OPt A) {δ : A.R →ₗ[OE E] Ql l}
    (hl : IsContinuousLift pol L a r₀ H A r) (h : δ ∈ Tan A ⊥ y.pt) :
    IsDerivativeCocycle pol L H (qm fun g => (r g).map y) (zc H r δ) := by
  have hz : ∀ g ∈ H, zc H r δ g = (r g).map δ := fun g hg => if_pos hg
  refine ⟨fun g hg => if_neg hg, fun g hg k hk => ?_, fun g hg hL => ?_, fun g hg hL => ?_,
    fun hp g hg => ?_, fun ε hε => ?_⟩
  · rw [hz _ (H.mul_mem hg hk), hz g hg, hz k hk, coeMatrix_map_point, coeMatrix_map_point, hl.gh.hom g hg k hk, d_mul h]
  · obtain ⟨e1, e2⟩ := hl.gh.ev g hg hL
    rw [hz g hg, toBlocks12_map₃, toBlocks21_map₃, e1, e2]
    constructor <;> ext i j <;> simp
  · obtain ⟨e1, e2⟩ := hl.gh.od g hg hL
    rw [hz g hg, toBlocks11_map₄, toBlocks22_map₅, e1, e2]
    constructor <;> ext i j <;> simp
  · have e := congrArg (fun M => M.map δ) (hl.gh.orth hp g hg)
    simp only [tangent_map_smul_splitSymmetricForm m h, d_mul h, p_mul, tangent_map_splitSymmetricForm m h, point_map_splitSymmetricForm, map_tr, mul_zero, add_zero] at e
    rw [hz g hg, coeMatrix_map_point, ← e]
  · obtain ⟨C, hC, c, h1, h0, hb⟩ := d_pow h
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) h1
    obtain ⟨N, hN, H1⟩ := hl.cont (K + 1)
    refine ⟨N, hN, fun g hg hgN i j => ?_⟩
    have e : zc H r δ g i j = δ ((r g - 1) i j) := by
      rw [hz g hg, Matrix.map_apply, Matrix.sub_apply, map_sub]
      have := congrFun (congrFun (tangent_map_one_matrix_eq_zero (n := Fin m ⊕ Fin m) h) i) j
      simp only [Matrix.map_apply, Matrix.zero_apply] at this
      rw [this, sub_zero]
    rw [e]
    calc _ ≤ C * c ^ K := hb K _ (H1 g hg hgN i j)
      _ ≤ C * (ε / C) := by gcongr
      _ = ε := by field_simp

end FramedDeformation.TangentVectorCocycle
end
end
section

noncomputable section
namespace FramedDeformation.TangentBoundStatements₂

theorem pointOfLiftIsLift_holds : PointOfLiftIsLift := fun _ _ _ _ _ _ _ _ _ A _ y _ h => FramedDeformation.CiA1.isIntegralLift_map_point_of_lft A y h
theorem cocyc_holds : Cocyc := fun _ _ _ _ _ _ _ _ _ _ _ y _ _ hl h => FramedDeformation.TangentVectorCocycle.cocyc y hl h

end FramedDeformation.TangentBoundStatements₂

end
end
section

open scoped Matrix
open Module

noncomputable section

open FramedDeformation.DualTraceVanishing FramedDeformation.AlgebraicTangentVanishing in
theorem FramedDeformation.LocalCocycleStatements.loLin_holds : FramedDeformation.LocalCocycleStatements.LoLin := by
  intro K _ m q Φ T hΦ hT hrel hZ hW
  have hsurj : LinearMap.range (FramedDeformation.LocalCocycleStatements.linearisedTameRelation Φ T q) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    obtain ⟨M, hM⟩ := dual_tr f
    have hk : ∀ x, f (FramedDeformation.LocalCocycleStatements.linearisedTameRelation Φ T q x) = 0 := fun x => by
      have : f (FramedDeformation.LocalCocycleStatements.linearisedTameRelation Φ T q x) ∈ (LinearMap.range (FramedDeformation.LocalCocycleStatements.linearisedTameRelation Φ T q)).map f :=
        ⟨_, LinearMap.mem_range_self _ x, rfl⟩
      rw [hf] at this; exact (Submodule.mem_bot K).1 this
    have hA : T * M = M * T ^ q := by
      refine sub_eq_zero.1 (tr_zero fun A => ?_)
      have := hk (A, 0)
      rw [hM] at this
      simp only [FramedDeformation.LocalCocycleStatements.linearisedTameRelation, LinearMap.coe_mk, AddHom.coe_mk, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, sub_zero] at this
      calc Matrix.trace (A * (T * M - M * T ^ q)) = Matrix.trace ((A * T - T ^ q * A) * M) := by
            rw [mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub]
            congr 1
            · rw [mul_assoc]
            · rw [mul_assoc (T ^ q), Matrix.trace_mul_comm (T ^ q), mul_assoc]
        _ = 0 := this
    have hB : M * Φ = ∑ i ∈ Finset.range q, T ^ (q - 1 - i) * Φ * M * T ^ i := by
      refine sub_eq_zero.1 (tr_zero fun B => ?_)
      have := hk (0, B)
      rw [hM] at this
      simp only [FramedDeformation.LocalCocycleStatements.linearisedTameRelation, LinearMap.coe_mk, AddHom.coe_mk, mul_zero, zero_mul,
        sub_zero, zero_add] at this
      calc Matrix.trace (B * (M * Φ - ∑ i ∈ Finset.range q, T ^ (q - 1 - i) * Φ * M * T ^ i))
          = Matrix.trace ((Φ * B - (∑ i ∈ Finset.range q, T ^ i * B * T ^ (q - 1 - i)) * Φ) * M) := by
            rw [mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub, Finset.mul_sum, Finset.sum_mul,
              Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
            congr 1
            · rw [mul_assoc Φ, Matrix.trace_mul_comm Φ, mul_assoc]
            · refine Finset.sum_congr rfl fun i _ => ?_
              simp only [mul_assoc]
              rw [Matrix.trace_mul_comm (T ^ i)]
              simp only [mul_assoc]
        _ = 0 := this
    have hM0 : M = 0 := alg_zero hΦ hT hrel hZ hW hA hB
    exact hf0 (LinearMap.ext fun N => by rw [hM, hM0, mul_zero, Matrix.trace_zero]; rfl)
  have h1 := LinearMap.finrank_range_add_finrank_ker (FramedDeformation.LocalCocycleStatements.linearisedTameRelation Φ T q)
  rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at h1
  rw [sq]; omega

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LocalCocycleStatements

noncomputable section
namespace FramedDeformation.LocalGeneratorStatements

def LoGenI : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (τ : G) (ι : Type) [Fintype ι]
  [DecidableEq ι] (r : ℝ) (f f' : G → Matrix ι ι (Ql l)), FiniteDimensional ℚ F → P.IsMaximal →
  (l : Zb) ∉ P → TameGen l F P τ → r < 1 → IsNearTrivialOnInertia l F P r f → IsNearTrivialOnInertia l F P r f' →
  f τ = f' τ → ∀ g ∈ Ine P ⊓ Gal F, f g = f' g
def LoGenU : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (φ : G) (ι : Type) [Fintype ι]
  [DecidableEq ι] (r : ℝ) (f f' : G → Matrix ι ι (Ql l)), FiniteDimensional ℚ F → P.IsMaximal →
  (l : Zb) ∉ P → IsFrob F P φ → r < 1 → IsNearTrivialOnInertia l F P r f → IsNearTrivialOnInertia l F P r f' →
  f φ = f' φ → (∀ g ∈ Ine P ⊓ Gal F, f g = f' g) → ∀ g ∈ AutomorphyLiftingStatement.loc F P, f g = f' g

theorem loGen_of (hI : LoGenI) (hU : LoGenU) : LoGen :=
  fun l _ F P φ τ ι _ _ r f f' hF hP hl hφ hτ hr h h' e1 e2 =>
    hU l F P φ ι r f f' hF hP hl hφ hr h h' e1 (hI l F P τ ι r f f' hF hP hl hτ hr h h' e2)

end FramedDeformation.LocalGeneratorStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.LocalUnramifiedGeneration
open FramedDeformation.LocalCocycleStatements FramedDeformation.LocalTameRelation

theorem ext_loc {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {φ : G} {ι : Type} [Fintype ι]
    [DecidableEq ι] {r : ℝ} {f f' : G → Matrix ι ι (Ql l)} (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal)
    (hφ : IsFrob F P φ) (hφH : φ ∈ AutomorphyLiftingStatement.loc F P) (tm : IsNearTrivialOnInertia l F P r f) (tm' : IsNearTrivialOnInertia l F P r f')
    (hI : ∀ g ∈ Ine P ⊓ Gal F, f g = f' g) (he : f φ = f' φ) : ∀ g ∈ AutomorphyLiftingStatement.loc F P, f g = f' g := by
  have hpow : ∀ (k : G → Matrix ι ι (Ql l)), IsNearTrivialOnInertia l F P r k → ∀ n : ℕ, k (φ ^ n) = k φ ^ n := by
    intro k hk n
    induction n with
    | zero => simp [hk.one]
    | succ n ih => rw [pow_succ, hk.hom _ (pow_mem hφH n) _ hφH, ih, pow_succ]
  have hIH : ∀ s ∈ Ine P ⊓ Gal F, s ∈ AutomorphyLiftingStatement.loc F P := fun s hs => by
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hs
    exact Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer P h1, h2⟩
  intro g hg
  suffices h : ∀ ε > (0 : ℝ), Bd ε (f g - f' g) by
    ext i j
    have h0 : (f g - f' g) i j = 0 :=
      norm_eq_zero.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => h ε hε i j) (norm_nonneg _))
    rwa [Matrix.sub_apply, sub_eq_zero] at h0
  intro ε hε
  obtain ⟨N1, f1, c1⟩ := tm.cont ε hε
  obtain ⟨N2, f2, c2⟩ := tm'.cont ε hε
  obtain ⟨fs, hs⟩ := BlockPowerSmallScalar.gal_sup f1 f2
  obtain ⟨a, s, u, hsI, huH, huN, rfl⟩ := (LocalLiftingRing.unr F P φ hF hP hφ).1 _ fs g hg
  have hsH := hIH s hsI
  have hφa := pow_mem hφH a
  have e1 : f (s * φ ^ a * u) = f s * f φ ^ a * f u := by
    rw [tm.hom _ (mul_mem hsH hφa) _ huH, tm.hom _ hsH _ hφa, hpow f tm]
  have e2 : f' (s * φ ^ a * u) = f s * f φ ^ a * f' u := by
    rw [tm'.hom _ (mul_mem hsH hφa) _ huH, tm'.hom _ hsH _ hφa, hpow f' tm', hI s hsI, he]
  have hA : Bd 1 (f s * f φ ^ a) := by
    have hb : Bd 1 (f φ ^ a) := by
      rw [← hpow f tm]; exact tm.int _ hφa
    simpa using bd_mul zero_le_one zero_le_one (tm.int s hsH) hb
  have key : f (s * φ ^ a * u) - f' (s * φ ^ a * u) = f s * f φ ^ a * (f u - 1) - f s * f φ ^ a * (f' u - 1) := by
    rw [e1, e2]; noncomm_ring
  rw [key]
  have hN := hs u huN
  exact bd_sub (by simpa using bd_mul zero_le_one hε.le hA (c1 u huH hN.1))
    (by simpa using bd_mul zero_le_one hε.le hA (c2 u huH hN.2))

theorem loGenU_holds : FramedDeformation.LocalGeneratorStatements.LoGenU := by
  intro l _ F P φ ι _ _ r f f' hF hP _ hφ _ tm tm' he hI
  exact ext_loc hF hP hφ (Subgroup.mem_inf.2 ⟨LocalCyclotomicFrobenius.frob_dec hP hφ, hφ.1⟩) tm tm' hI he

end FramedDeformation.LocalUnramifiedGeneration

end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation.SmallMatrixNorm
open AutomorphyLiftingStatement
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def EntriesNormLe₄ (s : ℝ) (M : Matrix ι ι (Ql l)) : Prop := ∀ i j, ‖M i j‖ ≤ s

theorem entriesNormLe_add₄ {s : ℝ} {A B : Matrix ι ι (Ql l)} (hA : EntriesNormLe₄ s A) (hB : EntriesNormLe₄ s B) : EntriesNormLe₄ s (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem entriesNormLe_sub₄ {s : ℝ} {A B : Matrix ι ι (Ql l)} (hA : EntriesNormLe₄ s A) (hB : EntriesNormLe₄ s B) : EntriesNormLe₄ s (A - B) :=
  by
    rw [sub_eq_add_neg]
    exact entriesNormLe_add₄ hA fun i j => by rw [Matrix.neg_apply, norm_neg]; exact hB i j

theorem entriesNormLe_mono₄ {s t : ℝ} {A : Matrix ι ι (Ql l)} (h : s ≤ t) (hA : EntriesNormLe₄ s A) : EntriesNormLe₄ t A :=
  fun i j => (hA i j).trans h

theorem entriesNormLe_mul₄ {s t : ℝ} {A B : Matrix ι ι (Ql l)} (hs : 0 ≤ s) (ht : 0 ≤ t) (hA : EntriesNormLe₄ s A)
    (hB : EntriesNormLe₄ t B) : EntriesNormLe₄ (s * t) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hs ht) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) hs

theorem entriesNormLe_one₄ : EntriesNormLe₄ (l := l) 1 (1 : Matrix ι ι (Ql l)) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem entriesNormLe_pow_succ {s : ℝ} {A : Matrix ι ι (Ql l)} (hs : 0 ≤ s) (hA : EntriesNormLe₄ s A) :
    ∀ n : ℕ, EntriesNormLe₄ (s ^ (n + 1)) (A ^ (n + 1))
  | 0 => by simpa using hA
  | n + 1 => by
    rw [pow_succ A, pow_succ s]
    exact entriesNormLe_mul₄ (pow_nonneg hs _) hs (entriesNormLe_pow_succ hs hA n) hA

theorem entriesNormLe_one_pow {A : Matrix ι ι (Ql l)} (hA : EntriesNormLe₄ 1 A) (n : ℕ) : EntriesNormLe₄ 1 (A ^ n) := by
  rcases n with _ | n
  · simpa using entriesNormLe_one₄
  · simpa using entriesNormLe_pow_succ zero_le_one hA n

theorem entriesNormLe_nsmul {s a : ℝ} {A : Matrix ι ι (Ql l)} (n : ℕ) (ha : ‖(n : Ql l)‖ ≤ a) (hs : 0 ≤ s)
    (hA : EntriesNormLe₄ s A) : EntriesNormLe₄ (a * s) (n • A) := fun i j => by
  rw [Matrix.smul_apply, nsmul_eq_mul, norm_mul]
  exact mul_le_mul ha (hA i j) (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  have e : ((l : ℚ_[l]) : PadicAlgCl l) = (l : PadicAlgCl l) := map_natCast _ _
  have := PadicAlgCl.norm_extends (p := l) (l : ℚ_[l])
  rw [e] at this
  rw [this]; exact Padic.norm_p_lt_one

theorem norm_mul_l {n : ℕ} (h : l ∣ n) : ‖(n : Ql l)‖ ≤ ‖(l : Ql l)‖ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

end FramedDeformation.SmallMatrixNorm
end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation.EllPowerConvergence
open AutomorphyLiftingStatement FramedDeformation.SmallMatrixNorm
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pow_l_step {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {M : Matrix ι ι (Ql l)} (hM : EntriesNormLe₄ s (M - 1)) :
    EntriesNormLe₄ (max ‖(l : Ql l)‖ s * s) (M ^ l - 1) := by
  set X := M - 1 with hX
  have eM : M = X + 1 := by rw [hX]; abel
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hc0 : 0 ≤ max ‖(l : Ql l)‖ s := le_max_of_le_right hs0
  rw [eM, (Commute.one_right X).add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  refine fun i j => ?_
  rw [Matrix.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc0 hs0) fun k hk => ?_
  have hk' : k < l := Finset.mem_range.1 hk
  rw [← nsmul_eq_mul']
  have hp := entriesNormLe_pow_succ hs0 hM k
  by_cases h : k + 1 < l
  · have d := (Fact.out : l.Prime).dvd_choose_self (Nat.succ_ne_zero k) h
    have := entriesNormLe_nsmul (a := ‖(l : Ql l)‖) _ (norm_mul_l d) (pow_nonneg hs0 _) hp i j
    refine this.trans (mul_le_mul (le_max_left _ _) ?_ (pow_nonneg hs0 _) hc0)
    exact pow_le_of_le_one hs0 hs1 (Nat.succ_ne_zero k)
  · have hk1 : k + 1 = l := by omega
    have := entriesNormLe_nsmul (a := 1) (l.choose (k + 1)) (IsUltrametricDist.norm_natCast_le_one _ _)
      (pow_nonneg hs0 _) hp i j
    refine this.trans ?_
    rw [one_mul]
    calc s ^ (k + 1) ≤ s ^ 2 := pow_le_pow_of_le_one hs0 hs1 (by omega)
      _ = s * s := sq s
      _ ≤ max ‖(l : Ql l)‖ s * s := mul_le_mul_of_nonneg_right (le_max_right _ _) hs0

theorem pow_l_iter {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {M : Matrix ι ι (Ql l)} (hM : EntriesNormLe₄ r (M - 1)) :
    ∀ b : ℕ, EntriesNormLe₄ (max ‖(l : Ql l)‖ r ^ b * r) (M ^ l ^ b - 1)
  | 0 => by simpa using hM
  | b + 1 => by
    have c0 : 0 ≤ max ‖(l : Ql l)‖ r := le_max_of_le_right hr0
    have c1 : max ‖(l : Ql l)‖ r ≤ 1 := max_le norm_l_lt.le hr1
    have ih := pow_l_iter hr0 hr1 hM b
    have sb0 : 0 ≤ max ‖(l : Ql l)‖ r ^ b * r := mul_nonneg (pow_nonneg c0 _) hr0
    have sbr : max ‖(l : Ql l)‖ r ^ b * r ≤ r := mul_le_of_le_one_left hr0 (pow_le_one₀ c0 c1)
    have st := pow_l_step sb0 (sbr.trans hr1) ih
    have e : M ^ l ^ (b + 1) = (M ^ l ^ b) ^ l := by rw [pow_succ l b, pow_mul]
    rw [e]
    refine entriesNormLe_mono₄ ?_ st
    exact (mul_le_mul_of_nonneg_right (max_le_max le_rfl sbr) sb0).trans (le_of_eq (by ring))

theorem pow_l_tend {r : ℝ} (hr1 : r < 1) {M : Matrix ι ι (Ql l)} (hM : EntriesNormLe₄ r (M - 1)) {ε : ℝ}
    (hε : 0 < ε) : ∃ b : ℕ, EntriesNormLe₄ ε (M ^ l ^ b - 1) := by
  have hM' : EntriesNormLe₄ (max r 0) (M - 1) := entriesNormLe_mono₄ (le_max_left _ _) hM
  have c1 : max ‖(l : Ql l)‖ (max r 0) < 1 := max_lt norm_l_lt (max_lt hr1 zero_lt_one)
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one hε c1
  refine ⟨b, entriesNormLe_mono₄ ?_ (pow_l_iter (le_max_right _ _) (max_le hr1.le zero_le_one) hM' b)⟩
  refine (mul_le_of_le_one_right (pow_nonneg (le_max_of_le_right (le_max_right _ _)) _)
    (max_le hr1.le zero_le_one)).trans hb.le

end FramedDeformation.EllPowerConvergence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.IntegralIdealReduction
open FramedDeformation.SmallMatrixNorm
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mem_integers_iff_norm (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

def Iep (l : ℕ) [Fact l.Prime] (ε : ℝ) : Ideal (Ol l) where
  carrier := {x | ‖(x : Ql l)‖ ≤ max ε 0}
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max (a : Ql l) b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show ‖((c : Ql l) * x)‖ ≤ max ε 0
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((mem_integers_iff_norm _).1 c.2)).trans hx

def ig (x : Ql l) : Ol l := if h : x ∈ Ol l then ⟨x, h⟩ else 0

theorem coe_ig_of_norm_le_one {x : Ql l} (h : ‖x‖ ≤ 1) : ((ig x : Ol l) : Ql l) = x := by
  rw [ig, dif_pos ((mem_integers_iff_norm x).2 h)]

def lft (A : Matrix ι ι (Ql l)) : Matrix ι ι (Ol l) := A.map ig

theorem integralLift_map_subtype₂ {A : Matrix ι ι (Ql l)} (hA : EntriesNormLe₄ 1 A) : (lft A).map (Ol l).subtype = A := by
  ext i j; simp [lft, coe_ig_of_norm_le_one (hA i j)]

theorem integralLift_mul₂ {A B : Matrix ι ι (Ql l)} (hA : EntriesNormLe₄ 1 A) (hB : EntriesNormLe₄ 1 B) : lft (A * B) = lft A * lft B := by
  apply Matrix.map_injective (f := (Ol l).subtype) Subtype.val_injective
  beta_reduce
  rw [integralLift_map_subtype₂ (by simpa using entriesNormLe_mul₄ zero_le_one zero_le_one hA hB)]
  rw [show (lft A * lft B).map (Ol l).subtype = RingHom.mapMatrix (Ol l).subtype (lft A * lft B) from rfl,
    map_mul]
  exact (congrArg₂ (· * ·) (integralLift_map_subtype₂ hA) (integralLift_map_subtype₂ hB)).symm

theorem lft_one_eq_one : lft (1 : Matrix ι ι (Ql l)) = 1 := by
  apply Matrix.map_injective (f := (Ol l).subtype) Subtype.val_injective
  beta_reduce
  rw [integralLift_map_subtype₂ entriesNormLe_one₄]
  exact (map_one (RingHom.mapMatrix (Ol l).subtype)).symm

def red (ε : ℝ) (A : Matrix ι ι (Ql l)) : Matrix ι ι (Ol l ⧸ Iep l ε) :=
  RingHom.mapMatrix (Ideal.Quotient.mk _) (lft A)

theorem red_mul (ε : ℝ) {A B : Matrix ι ι (Ql l)} (hA : EntriesNormLe₄ 1 A) (hB : EntriesNormLe₄ 1 B) :
    red ε (A * B) = red ε A * red ε B := by
  rw [red, integralLift_mul₂ hA hB, map_mul]; rfl

theorem red_one (ε : ℝ) : red ε (1 : Matrix ι ι (Ql l)) = 1 := by
  rw [red, lft_one_eq_one, map_one]

theorem red_eq {ε : ℝ} (hε : 0 < ε) {A B : Matrix ι ι (Ql l)} (hA : EntriesNormLe₄ 1 A) (hB : EntriesNormLe₄ 1 B) :
    red ε A = red ε B ↔ EntriesNormLe₄ ε (A - B) := by
  have e : max ε 0 = ε := max_eq_left hε.le
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [red, RingHom.mapMatrix_apply, Matrix.map_apply] at this
    have m := Ideal.Quotient.eq.1 this
    change ‖((lft A i j - lft B i j : Ol l) : Ql l)‖ ≤ max ε 0 at m
    rw [e] at m
    simpa [lft, coe_ig_of_norm_le_one (hA i j), coe_ig_of_norm_le_one (hB i j)] using m
  · intro h
    ext i j
    simp only [red, RingHom.mapMatrix_apply, Matrix.map_apply]
    refine Ideal.Quotient.eq.2 ?_
    change ‖((lft A i j - lft B i j : Ol l) : Ql l)‖ ≤ max ε 0
    rw [e]
    simpa [lft, coe_ig_of_norm_le_one (hA i j), coe_ig_of_norm_le_one (hB i j)] using h i j

end FramedDeformation.IntegralIdealReduction
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.InertiaTameGeneration
open FramedDeformation.SmallMatrixNorm FramedDeformation.EllPowerConvergence FramedDeformation.IntegralIdealReduction FramedDeformation.LocalCocycleStatements
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def IsIntegralInvertibleAt (f : G → Matrix ι ι (Ql l)) (g : G) : Prop :=
  EntriesNormLe₄ 1 (f g) ∧ EntriesNormLe₄ 1 (f g⁻¹) ∧ f g * f g⁻¹ = 1 ∧ f g⁻¹ * f g = 1

def un (ε : ℝ) (f : G → Matrix ι ι (Ql l)) (g : G) : (Matrix ι ι (Ol l ⧸ Iep l ε))ˣ :=
  if h : IsIntegralInvertibleAt f g then
    ⟨red ε (f g), red ε (f g⁻¹), by rw [← red_mul ε h.1 h.2.1, h.2.2.1, red_one],
      by rw [← red_mul ε h.2.1 h.1, h.2.2.2, red_one]⟩
  else 1

theorem unitReduction_val {ε : ℝ} {f : G → Matrix ι ι (Ql l)} {g : G} (h : IsIntegralInvertibleAt f g) :
    (un ε f g).val = red ε (f g) := by
  rw [un, dif_pos h]

variable {F : Fld} {P : Ideal Zb} {r : ℝ} {f : G → Matrix ι ι (Ql l)}

theorem isIntegralInvertibleAt_of_nearTrivial (h : IsNearTrivialOnInertia l F P r f) {g : G} (hg : g ∈ AutomorphyLiftingStatement.loc F P) : IsIntegralInvertibleAt f g := by
  have hi := (AutomorphyLiftingStatement.loc F P).inv_mem hg
  refine ⟨h.int g hg, h.int _ hi, ?_, ?_⟩
  · rw [← h.hom g hg _ hi, mul_inv_cancel, h.one]
  · rw [← h.hom _ hi g hg, inv_mul_cancel, h.one]

theorem f_pow (h : IsNearTrivialOnInertia l F P r f) {g : G} (hg : g ∈ AutomorphyLiftingStatement.loc F P) : ∀ n : ℕ, f (g ^ n) = f g ^ n
  | 0 => by simp [h.one]
  | n + 1 => by rw [pow_succ, h.hom _ ((AutomorphyLiftingStatement.loc F P).pow_mem hg n) g hg, f_pow h hg n, pow_succ]

theorem hom_property (ε : ℝ) (h : IsNearTrivialOnInertia l F P r f) : IsHom (Ine P ⊓ Gal F) (un ε f) := fun a ha b hb => by
  have la := LocalLiftingRing.B.mem_loc_of_mem_inertia ha
  have lb := LocalLiftingRing.B.mem_loc_of_mem_inertia hb
  apply Units.ext
  rw [Units.val_mul, unitReduction_val (isIntegralInvertibleAt_of_nearTrivial h la), unitReduction_val (isIntegralInvertibleAt_of_nearTrivial h lb),
    unitReduction_val (isIntegralInvertibleAt_of_nearTrivial h ((AutomorphyLiftingStatement.loc F P).mul_mem la lb)), h.hom a la b lb, red_mul ε (h.int a la) (h.int b lb)]

theorem un_eq_one_of_sml {ε : ℝ} (hε : 0 < ε) (h : IsNearTrivialOnInertia l F P r f) {g : G} (hg : g ∈ AutomorphyLiftingStatement.loc F P)
    (hs : EntriesNormLe₄ ε (f g - 1)) : un ε f g = 1 := by
  apply Units.ext
  rw [unitReduction_val (isIntegralInvertibleAt_of_nearTrivial h hg), Units.val_one, ← red_one ε]
  exact (red_eq hε (h.int g hg) entriesNormLe_one₄).2 hs

theorem unitReduction_smooth_on_inertia {ε : ℝ} (hε : 0 < ε) (h : IsNearTrivialOnInertia l F P r f) : LocalLiftingRing.Sm (Ine P ⊓ Gal F) (un ε f) := by
  obtain ⟨N, fd, hN⟩ := h.cont ε hε
  exact ⟨N, fd, fun g hg hgN => un_eq_one_of_sml hε h (LocalLiftingRing.B.mem_loc_of_mem_inertia hg) (hN g (LocalLiftingRing.B.mem_loc_of_mem_inertia hg) hgN)⟩

theorem exists_un_pow_ell_pow_eq_one {ε : ℝ} (hε : 0 < ε) (hr : r < 1) (h : IsNearTrivialOnInertia l F P r f) :
    ∀ g ∈ Ine P ⊓ Gal F, ∃ b : ℕ, un ε f g ^ l ^ b = 1 := fun g hg => by
  have lg := LocalLiftingRing.B.mem_loc_of_mem_inertia hg
  obtain ⟨b, hb⟩ := pow_l_tend hr (h.ine g hg) hε
  refine ⟨b, ?_⟩
  rw [← (hom_property ε h).pow hg]
  refine un_eq_one_of_sml hε h ((AutomorphyLiftingStatement.loc F P).pow_mem lg _) ?_
  rw [f_pow h lg]; exact hb

theorem loGenI : LocalGeneratorStatements.LoGenI := by
  intro l _ F P τ ι _ _ r f f' hF hP hl hτ hr h h' e g hg
  have lg := LocalLiftingRing.B.mem_loc_of_mem_inertia hg
  have lt := LocalLiftingRing.B.mem_loc_of_mem_inertia hτ.1
  have key : ∀ ε > (0 : ℝ), EntriesNormLe₄ ε (f g - f' g) := fun ε hε => by
    have k := TameTaylorWilesSystems.TameRingComponents.eq_on_inertia_of_eq_at_generator (l := l) hτ (hom_property ε h) (hom_property ε h') (unitReduction_smooth_on_inertia hε h) (unitReduction_smooth_on_inertia hε h')
      (exists_un_pow_ell_pow_eq_one hε hr h) (exists_un_pow_ell_pow_eq_one hε hr h')
      (Units.ext (by rw [unitReduction_val (isIntegralInvertibleAt_of_nearTrivial h lt), unitReduction_val (isIntegralInvertibleAt_of_nearTrivial h' lt), e])) g hg
    have k2 := congrArg Units.val k
    rw [unitReduction_val (isIntegralInvertibleAt_of_nearTrivial h lg), unitReduction_val (isIntegralInvertibleAt_of_nearTrivial h' lg)] at k2
    exact (red_eq hε (h.int g lg) (h'.int g lg)).1 k2
  ext i j
  by_contra hne
  have hpos : 0 < ‖(f g - f' g) i j‖ :=
    norm_pos_iff.2 (by rw [Matrix.sub_apply]; exact sub_ne_zero.2 hne)
  have := key _ (half_pos hpos) i j
  linarith

end FramedDeformation.InertiaTameGeneration
end
end
section

open FramedDeformation.LocalCocycleStatements

namespace FramedDeformation.LocalTangentOfGeneration

theorem locOff_of_gen (hGen : LoGen) : TangentBoundStatements₂.LocOff :=
  LocalTangentBlockBound.locOff_of loLam_holds loDisc_holds loUnit_holds
    (LocalCocycleBlocks.loBlk_of (CocycleLinearisedRelation.cocycleZeroOfGenerators_of hGen localCocycleBounded_holds) (CocycleLinearisedRelation.cocycleSolvesLinearisedRelation_of LocalTameRelation.loRel_holds localCocycleBounded_holds)
      (LocalTriangularTwist.loTw_of hGen LocalCyclotomicFrobenius.loEps_holds) loLin_holds loPow_holds LocalCyclotomicFrobenius.loEps_holds
      LocalCyclotomicFrobenius.loFrob_holds LocalTameRelation.loRel_holds loUnit_holds)

theorem localBound_away_of_inertia_generator (hI : FramedDeformation.LocalGeneratorStatements.LoGenI) : TangentBoundStatements₂.LocOff :=
  locOff_of_gen (FramedDeformation.LocalGeneratorStatements.loGen_of hI LocalUnramifiedGeneration.loGenU_holds)

end FramedDeformation.LocalTangentOfGeneration

theorem FramedDeformation.TangentBoundStatements₂.locOff_holds : FramedDeformation.TangentBoundStatements₂.LocOff :=
  FramedDeformation.LocalTangentOfGeneration.localBound_away_of_inertia_generator FramedDeformation.InertiaTameGeneration.loGenI

end
section

theorem FramedDeformation.tanBd_holds : FramedDeformation.T.TanBd :=
  FramedDeformation.TangentSpaceDimensionBound.tanBd FramedDeformation.TangentBoundStatements₂.det_holds FramedDeformation.TangentBoundStatements₂.pointOfLiftIsLift_holds FramedDeformation.TangentBoundStatements₂.cocyc_holds FramedDeformation.TangentBoundStatements₂.locOff_holds
    FramedDeformation.TangentBoundStatements₂.locReal_holds

end
