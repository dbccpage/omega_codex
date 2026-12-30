import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.BlockDiagonalConjugation
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace DepthIdealCharpoly

theorem localizedLength_eq_zero_iff_torsion {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M] [Module T M] :
    lgP 𝔭 M = 0 ↔ ∀ x : M, ∃ u, u ∉ 𝔭 ∧ u • x = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  constructor
  · intro h x
    obtain ⟨u, hu, hx⟩ := h x
    exact ⟨u, hu, hx⟩
  · intro h x
    obtain ⟨u, hu, hx⟩ := h x
    exact ⟨u, hu, hx⟩

theorem localizedLength_eq_zero_of_prime_le {T : Type} [CommRing T] {𝔭 𝔮 : Ideal T} [𝔭.IsPrime] [𝔮.IsPrime] (h : 𝔭 ≤ 𝔮) (M : Type)
    [AddCommGroup M] [Module T M] (hM : lgP 𝔮 M = 0) : lgP 𝔭 M = 0 := by
  rw [localizedLength_eq_zero_iff_torsion] at hM ⊢
  intro x
  obtain ⟨u, hu, hx⟩ := hM x
  exact ⟨u, fun hu' => hu (h hu'), hx⟩

theorem localizedLength_eq_zero_of_linearEquiv {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] {M N : Type} [AddCommGroup M] [Module T M]
    [AddCommGroup N] [Module T N] (e : M ≃ₗ[T] N) (h : lgP 𝔭 N = 0) : lgP 𝔭 M = 0 := by
  rw [localizedLength_eq_zero_iff_torsion] at h ⊢
  intro x
  obtain ⟨u, hu, hx⟩ := h (e x)
  exact ⟨u, hu, e.injective (by rw [map_smul, hx, map_zero])⟩

theorem sup_equiv {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (a b : Ob) (P : Ideal T) [P.IsPrime]
    (he : ∀ j, Nonempty (𝒦.K j a ≃ₗ[T] 𝒦.K j b)) (hs : 𝒦.Sup P a) : 𝒦.Sup P b := by
  obtain ⟨j, hj⟩ := hs
  exact ⟨j, fun h0 => hj (localizedLength_eq_zero_of_linearEquiv P (he j).some h0)⟩

theorem sup_mono {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (a : Ob) {P Q : Ideal T} [P.IsPrime]
    [Q.IsPrime] (h : P ≤ Q) (hs : 𝒦.Sup P a) : 𝒦.Sup Q a := by
  obtain ⟨j, hj⟩ := hs
  exact ⟨j, fun h0 => hj (localizedLength_eq_zero_of_prime_le h _ h0)⟩

theorem spanAlgebraMapPow_anti {l : ℕ} [Fact l.Prime] {E : Cf l} (ϖ : OE E) {c c' : ℕ} (h : c ≤ c') :
    spanAlgebraMapPow ϖ c' (OE E) ≤ spanAlgebraMapPow ϖ c (OE E) := by
  unfold spanAlgebraMapPow
  rw [Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow _ h

theorem map_charpoly_toBlocks_coeff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (M : BlockMatrix₃ m R) (i : ℕ) :
    f (M.toBlocks₁₁.charpoly.coeff i) = (M.map f).toBlocks₁₁.charpoly.coeff i := by
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map]
  rfl

end DepthIdealCharpoly
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight

theorem fibOfHolds (h : ChangeOfWeight.T.ClFib) : ChangeOfWeight.T.FibOf := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ F r δ d X c₀ hc a ε₀ a₀ J' gF hgf hxg hsE hiso hPC hOk hAt
    s c' z ξ hc' hξ hLk P hP hPz hSup
  have hSupY : X.𝒦.Sup P (X.Vy s) := DepthIdealCharpoly.sup_equiv _ _ _ P (fun j => hiso s j) hSup
  obtain ⟨z₁, P₀, hP₀, hAg, hU, hP₀z, hSup₀, hdim⟩ := hPC s z P hP hPz hSupY
  have hf : ξ.comp X.f' = X.dg s := hξ.1
  have e1 : (ξ.comp X.g').comp F.Z.f = (X.dg s).comp X.ιR := by
    rw [AlgHom.comp_assoc, hgf, ← AlgHom.comp_assoc, hf]
  have e2 : F.Near a₀ (X.c - F.b) (ξ.comp X.g') := by
    intro x a' ha
    have hx := hξ.2 (X.g' x) a' (ha.trans (by rw [← hxg]; rfl))
    exact DepthIdealCharpoly.spanAlgebraMapPow_anti _ hc' hx
  have e3 : F.HeckeGaloisLinkedPlain Dn z₁ (OPt.pt (ξ.comp X.g')) := by
    refine ⟨fun γ hγ i => (hAg.1 γ i).trans ((hLk.1 (⟨γ, hγ⟩, i)).trans ?_), fun x =>
      (hAg.2 x).trans ((hLk.2.2 (F.sA x)).trans ?_)⟩
    · exact congrArg (fun o : OE E => (o : Ql l))
        (congrArg ξ (DepthIdealCharpoly.map_charpoly_toBlocks_coeff (X.g' : F.Z.R.R →+* X.𝓔.R) (F.Z.r γ) i)).symm
    · show ((ξ (X.aE (F.sA x)) : OE E) : Ql l) = ((ξ (X.g' (F.sZ x)) : OE E) : Ql l)
      rw [hsE]
  have e4 : ∀ t, z₁ (F.𝒜.𝔇.utT l t) = ((X.dg s (X.bR t) : OE E) : Ql l) := by
    intro t
    refine (hU t).trans ((hLk.2.1 t).trans ?_)
    show ((ξ (X.f' (X.bR t)) : OE E) : Ql l) = _
    rw [← hf]
    rfl
  have e5 : F.𝒜.𝒦.Sup (RingHom.ker z₁) (X.Vp s) := DepthIdealCharpoly.sup_mono _ _ hP₀z hSup₀
  have hA := hAt s (ξ.comp X.g') z₁ e1 e2 e3 e4 e5
  exact hdim.trans (h (F.upd (X.Vp s) (J' s) (X.c - F.b) d (gF s)) δ c₀ hc a ε₀ z₁ (ξ.comp X.g') a₀
    (hOk s) hA P₀ hP₀ hP₀z hSup₀)

end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace TraceFromCharpoly
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem alphaC (a : A'.R) : W.α (MvPolynomial.C a) = W.𝒜.𝔇.alg l a := MvPolynomial.eval₂Hom_C _ _ _
theorem alphaL (x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m) :
    W.α (MvPolynomial.X (Sum.inl x)) = W.𝒜.Th x.1.1 x.2 := MvPolynomial.eval₂Hom_X' _ _ _
theorem alphaR (t : Tp) : W.α (MvPolynomial.X (Sum.inr t)) = W.𝒜.𝔇.utT l t := MvPolynomial.eval₂Hom_X' _ _ _
theorem beta_C₃ (a : A'.R) : W.β (MvPolynomial.C a) = W.aE a := MvPolynomial.eval₂Hom_C _ _ _
theorem beta_X_inl₂ (x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m) :
    W.β (MvPolynomial.X (Sum.inl x)) = W.cf ((W.Z.r x.1.1).map W.g') x.2 := MvPolynomial.eval₂Hom_X' _ _ _
theorem beta_X_inr (t : Tp) : W.β (MvPolynomial.X (Sum.inr t)) = W.bU t := MvPolynomial.eval₂Hom_X' _ _ _

def etaInComponentRing (B : CompleteNoetherianLocalAlgebra E) (cB : W.PP →+* B.R) (i : Fin q) (b : Fin k) : B.R := cB (MvPolynomial.C (W.𝒜.η i b))
def traceFromCharpolyCoeff (B : CompleteNoetherianLocalAlgebra E) (cB : W.PP →+* B.R) (γ : ℕ → G) : B.R :=
  if h : (∀ n, γ n ∈ Dn n) ∧ 0 < m then - cB (MvPolynomial.X (Sum.inl (⟨γ, h.1⟩, ⟨m - 1, by omega⟩))) else 0
def DensePointHeckeCompatibility (B : CompleteNoetherianLocalAlgebra E) (cB : W.PP →+* B.R) (w : Pt B) (ψw : Pt W.Z.R) : Prop :=
  ∃ (z : W.𝒜.𝔇.Tr l →+* Ql l) (e : Fin r → A'.R) (y : Pt D.R₀), (∀ p, w (cB p) = z (W.α p)) ∧ e ∈ W.L.Cls ∧
    (∀ i, ∃ o : OE E, e i = algebraMap (OE E) A'.R o ∧ z (W.𝒜.𝔇.alg l (W.L.σ i)) = (o : Ql l)) ∧
    W.𝒜.𝒦.Sup (RingHom.ker z) (W.L.Vc e) ∧ ψw.comp W.Z.f = y ∧ y ∈ PolarisedDeformation.V D.R₀ (J (W.μc e)) ∧
    Ref (W.μc e) y (fun t => z (W.𝒜.𝔇.utT l t)) ∧
    ∀ γ (_ : ∀ n, γ n ∈ Dn n) (i : Fin m), ψw ((W.Z.r γ).toBlocks₁₁.charpoly.coeff i) = z (W.𝒜.Th γ i)

theorem map_charpolyCoeff {S : Type} [CommRing S] (φ : W.𝓔.R →+* S) (M : BlockMatrix₃ m W.𝓔.R) (i : Fin m) :
    φ (W.cf M i) = ((M.map φ).toBlocks₁₁.charpoly.coeff i) := by
  unfold OneParameterSetting.cf
  have : (M.map φ).toBlocks₁₁ = M.toBlocks₁₁.map φ := rfl
  rw [this, Matrix.charpoly_map, Polynomial.coeff_map]

theorem traceFromCharpolyCoeff_eq_neg_X (B : CompleteNoetherianLocalAlgebra E) (cB : W.PP →+* B.R) (hm : 0 < m) (γ : ℕ → G) (h : ∀ n, γ n ∈ Dn n) :
    traceFromCharpolyCoeff W B cB γ = - cB (MvPolynomial.X (Sum.inl (⟨γ, h⟩, ⟨m - 1, by omega⟩))) := by
  unfold traceFromCharpolyCoeff
  rw [dif_pos ⟨h, hm⟩]
end

theorem trace_eq_neg_charpoly_coeff_pred {R : Type} [CommRing R] {m : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin m) R) :
    M.trace = - M.charpoly.coeff (m - 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]

theorem hcoe {l : ℕ} [Fact l.Prime] {E : Cf l} (o : OE E) : algebraMap (OE E) (Ql l) o = (o : Ql l) := rfl

theorem dilMono {l : ℕ} [Fact l.Prime] {E : Cf l} {ϖ : OE E} {M M₁ D₀ : ℕ} {B B' : CompleteNoetherianLocalAlgebra E}
    {ι : B.R →ₐ[OE E] B'.R} {z₀ : OPt B} {z' : OPt B'} (h : DilAt ϖ M₁ D₀ B B' ι z₀ z') (hM : M ≤ M₁) :
    DilAt ϖ M D₀ B B' ι z₀ z' := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun b hb => ?_, h.2.2.2.2.2⟩
  have h1 := h.2.2.2.2.1 b hb
  unfold spanAlgebraMapPow at h1 ⊢
  exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hM) h1

end TraceFromCharpoly
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace TraceFromCharpoly

theorem algHom_charpoly_coeff_toBlocks {l : ℕ} [Fact l.Prime] {E : Cf l} {R S : Type} [CommRing R] [CommRing S] [Algebra (OE E) R] [Algebra (OE E) S]
    (φ : R →ₐ[OE E] S) {m : ℕ} (M : BlockMatrix₃ m R) (j : ℕ) :
    φ (M.toBlocks₁₁.charpoly.coeff j) = (M.map φ).toBlocks₁₁.charpoly.coeff j := by
  have : (M.map φ).toBlocks₁₁ = M.toBlocks₁₁.map (φ : R →+* S) := rfl
  rw [this, Matrix.charpoly_map, Polynomial.coeff_map]
  rfl

theorem trAlg {l : ℕ} [Fact l.Prime] {E : Cf l} {R S : Type} [CommRing R] [CommRing S] [Algebra (OE E) R] [Algebra (OE E) S]
    (φ : R →ₐ[OE E] S) {m : ℕ} (M : BlockMatrix₃ m R) : φ M.toBlocks₁₁.trace = (M.map φ).toBlocks₁₁.trace :=
  (FramedDeformation.NearPointGluing.tr_map (φ : R →+* S) M).symm

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

variable {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}

theorem point_etaInComponentRing (hH : W.Hyp δ c₀ hc a ε₀) {ξ : OPt W.𝓔} {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {z₀ : OPt B} {D₀ : ℕ}
    (hK : W.HeckeComponentThrough ξ B cB z₀ D₀) (i : Fin q) (b : Fin k) : z₀ (etaInComponentRing W B cB i b) = (ξ.comp W.g') (W.Z.η i b) := by
  unfold etaInComponentRing
  rw [hK.2.2.2.1, beta_C₃, hH.ok.aη]
  rfl

theorem point_trace_eq_block_trace (hH : W.Hyp δ c₀ hc a ε₀) {ξ : OPt W.𝓔} {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {z₀ : OPt B} {D₀ : ℕ}
    (hK : W.HeckeComponentThrough ξ B cB z₀ D₀) (γ : ℕ → G) (h : ∀ n, γ n ∈ Dn n) :
    z₀ (traceFromCharpolyCoeff W B cB γ) = (ξ.comp W.g') (W.Z.r γ).toBlocks₁₁.trace := by
  rw [traceFromCharpolyCoeff_eq_neg_X W B cB hH.mpos γ h, map_neg, hK.2.2.2.1, beta_X_inl₂]
  unfold OneParameterSetting.cf
  rw [algHom_charpoly_coeff_toBlocks ξ, trAlg, trace_eq_neg_charpoly_coeff_pred hH.mpos]
  simp only [Matrix.map_map, AlgHom.coe_comp]
end
end TraceFromCharpoly
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace TraceFromCharpoly
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

variable {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}

theorem nearB (hH : W.Hyp δ c₀ hc a ε₀) {ξ : OPt W.𝓔} {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {z₀ : OPt B} {D₀ : ℕ}
    (hK : W.HeckeComponentThrough ξ B cB z₀ D₀) {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℕ, ∀ M, K₀ ≤ M → ∀ (B' : CompleteNoetherianLocalAlgebra E)
    (ι' : B.R →ₐ[OE E] B'.R) (z' : OPt B'), DilAt W.ϖ M D₀ B B' ι' z₀ z' → ∀ (w : Pt B') (p : W.PP),
    ‖w (ι' (cB p)) - ((ξ (W.β p) : OE E) : Ql l)‖ ≤ ε := by
  obtain ⟨K₀, hK₀⟩ := FramedDeformation.PatchedFullnessStatements.small hH.ok.fd hH.ok.unif hε
  refine ⟨K₀, fun M hM B' ι' z' hD w p => ?_⟩
  have hmem : ι' (cB p - algebraMap _ _ (z₀ (cB p))) ∈ spanAlgebraMapPow W.ϖ M B'.R := hD.2.2.2.2.1 _ (by simp)
  unfold spanAlgebraMapPow at hmem
  rw [Ideal.mem_span_singleton] at hmem
  have := hK₀ M hM B' w _ hmem
  rwa [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, hK.2.2.2.1, hcoe] at this

theorem etaSmall (hH : W.Hyp δ c₀ hc a ε₀) (ξ : OPt W.𝓔) (i : Fin q) (b : Fin k) :
    ‖((ξ (W.β (MvPolynomial.C (W.𝒜.η i b))) : OE E) : Ql l)‖ < 1 := by
  rw [beta_C₃, hH.ok.aη]
  exact optLt W.Z.R (ξ.comp W.g') (hH.za.eta i b)

end
end TraceFromCharpoly
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace TraceFromCharpoly
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

variable {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}

theorem dens (hH : W.Hyp δ c₀ hc a ε₀) {s : Fin 2} {c' : ℕ} {ξ : OPt W.𝓔} (hc' : W.c - W.b ≤ c')
    (hξ : ξ ∈ W.DiagonalGaloisPoints s c') {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {z₀ : OPt B} {D₀ : ℕ} (hK : W.HeckeComponentThrough ξ B cB z₀ D₀)
    (M : ℕ) : ∃ (B' : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] B'.R) (z' : OPt B'), DilAt W.ϖ M D₀ B B' ι' z₀ z' ∧
      ∀ x : B'.R, x ≠ 0 → ∃ (w : Pt B') (ψw : Pt W.Z.R), w x ≠ 0 ∧ DensePointHeckeCompatibility W B cB (w.comp ι') ψw ∧
        (∀ v, (W.Z.α v).map ψw = 1) ∧ (∀ i b, ψw (W.Z.η i b) = w (ι' (etaInComponentRing W B cB i b))) ∧
        (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε₀ ((W.Z.r γ).map ψw) ((W.Z.r γ).map (ξ.comp W.g'))) ∧
        ∀ γ, (∀ n, γ n ∈ Dn n) → ψw (W.Z.r γ).toBlocks₁₁.trace = w (ι' (traceFromCharpolyCoeff W B cB γ)) := by
  obtain ⟨ε', hε', hgal⟩ := hH.galD s c' ξ hc' hξ
  obtain ⟨K₀, hK₀⟩ := nearB W hH hK (ε := min ε' (1 / 2)) (by positivity)
  obtain ⟨B', ι', z', hD, hden⟩ := hK.2.2.2.2 (max M K₀)
  refine ⟨B', ι', z', dilMono hD (le_max_left _ _), fun x hx => ?_⟩
  obtain ⟨w, z, e, hwx, hwz, he, hσ, hsup, hg⟩ := hden x hx
  have hnear : ∀ p, ‖z (W.α p) - ((ξ (W.β p) : OE E) : Ql l)‖ ≤ min ε' (1 / 2) := fun p => by
    rw [← hwz p]; exact hK₀ _ (le_max_right _ _) B' ι' z' hD w p
  have hO : ∀ o : OE E, z (W.𝒜.𝔇.alg l (algebraMap (OE E) A'.R o)) = (o : Ql l) := fun o => by
    rw [← alphaC, ← hwz, hK.2.2.1, AlgHom.commutes, AlgHom.commutes, hcoe]
  obtain ⟨y, hGal, hRef⟩ := hgal e he z hsup hg hO fun p => (hnear p).trans (min_le_left _ _)
  have hη : ∀ i b, ‖z (W.𝒜.𝔇.alg l (W.𝒜.η i b))‖ < 1 := fun i b => by
    have h1 := hnear (MvPolynomial.C (W.𝒜.η i b))
    rw [alphaC] at h1
    have h2 := etaSmall W hH ξ i b
    have h3 := IsUltrametricDist.norm_add_le_max (z (W.𝒜.𝔇.alg l (W.𝒜.η i b)) -
      ((ξ (W.β (MvPolynomial.C (W.𝒜.η i b))) : OE E) : Ql l)) ((ξ (W.β (MvPolynomial.C (W.𝒜.η i b))) : OE E) : Ql l)
    rw [sub_add_cancel] at h3
    exact lt_of_le_of_lt h3 (max_lt (lt_of_le_of_lt (h1.trans (min_le_right _ _)) (by norm_num)) h2)
  obtain ⟨ψw, hα, hηw, hf, hnr, htr⟩ := hH.galoisPointsArePatched (J (W.μc e)) Dn ε₀ _ _ _ y hH.εlt hη hGal
  have hL : ∀ γ, (∀ n, γ n ∈ Dn n) → IsSequenceInSubgroup (Gal D.L) γ := fun γ h n => hH.den n (h n)
  obtain ⟨E', hE, -, hyV, -⟩ := hGal
  refine ⟨w, ψw, hwx, ⟨z, e, y, fun p => hwz p, he, hσ, hsup, hf, hyV, hRef,
    fun γ h i => (htr γ h (hL γ h)).2 i⟩, hα, fun i b => ?_, fun γ hγ i j => ?_, fun γ h => ?_⟩
  · show _ = w (ι' (cB (MvPolynomial.C (W.𝒜.η i b))))
    rw [hηw, hwz, alphaC]
  · obtain ⟨s', hs'⟩ := (FramedDeformation.PatchedFullnessStatements.uLm_holds l E U (fun n => D.R' (γ n) i j) hH.ok.fd).1
    have h1 := hnr γ hγ i j s' hs'
    have h2 := (hH.deep s c' ξ hc' hξ).2.2.2 γ hγ i j s' hs'
    exact umax h1 h2
  · have h1 : ψw (W.Z.r γ).toBlocks₁₁.trace = z (W.𝒜.X γ) := (htr γ h (hL γ h)).1
    have htx : W.𝒜.X γ = - W.𝒜.Th γ (m - 1) := hH.trX hH.mpos ⟨γ, h⟩
    rw [h1, htx, map_neg, traceFromCharpolyCoeff_eq_neg_X W B cB hH.mpos γ h, map_neg, map_neg, hwz, alphaL]
end
end TraceFromCharpoly
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace TraceFromCharpoly

theorem lNonzero {l : ℕ} [Fact l.Prime] {E : Cf l} (Ω : CompleteNoetherianLocalAlgebra E) (y₀ : OPt Ω) : ((l : ℕ) : Ω.R) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => ((y₀ x : OE E) : Ql l)) h
  simp only [map_natCast, map_zero, Subring.coe_natCast, ZeroMemClass.coe_zero] at h1
  exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h1

theorem torsionFree_of_point {l : ℕ} [Fact l.Prime] {E : Cf l} (Ω : CompleteNoetherianLocalAlgebra E) [IsDomain Ω.R] (y₀ : OPt Ω) :
    ∀ x : Ω.R, ((l : ℕ) : Ω.R) * x = 0 → x = 0 := fun x h =>
  (mul_eq_zero.1 h).resolve_left (lNonzero Ω y₀)

theorem τinj {l : ℕ} [Fact l.Prime] {E : Cf l} (Ω : CompleteNoetherianLocalAlgebra E) (y₀ : OPt Ω) :
    Function.Injective (algebraMap (OE E) Ω.R) := fun a b h => by
  have := congrArg y₀ h
  rwa [AlgHom.commutes, AlgHom.commutes] at this

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

variable {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}

theorem diagonalPoint_comp_structureMap (hH : W.Hyp δ c₀ hc a ε₀) {s : Fin 2} {c' : ℕ} {ξ : OPt W.𝓔} (hξ : ξ ∈ W.DiagonalGaloisPoints s c') (x : D.R₀.R) :
    (ξ.comp W.g') (W.Z.f x) = W.dg s (W.ιR x) := by
  have h1 := congrArg (fun φ : D.R₀.R →ₐ[OE E] W.𝓔.R => ξ (φ x)) hH.ok.push
  simp only [AlgHom.comp_apply] at h1
  rw [AlgHom.comp_apply, h1, ← hξ.1, AlgHom.comp_apply]

theorem heckeComponentThrough_point_C_sigma (hH : W.Hyp δ c₀ hc a ε₀) {s : Fin 2} {c' : ℕ} {ξ : OPt W.𝓔} (hξ : ξ ∈ W.DiagonalGaloisPoints s c')
    {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {z₀ : OPt B} {D₀ : ℕ} (hK : W.HeckeComponentThrough ξ B cB z₀ D₀) (i : Fin r) :
    z₀ (cB (MvPolynomial.C (W.L.σ i))) = W.dg s (W.σR i) := by
  rw [hK.2.2.2.1, beta_C₃, hH.ok.aσ, ← hξ.1, AlgHom.comp_apply]

theorem heckeComponentThrough_point_X_inr (hH : W.Hyp δ c₀ hc a ε₀) {s : Fin 2} {c' : ℕ} {ξ : OPt W.𝓔} (hξ : ξ ∈ W.DiagonalGaloisPoints s c')
    {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {z₀ : OPt B} {D₀ : ℕ} (hK : W.HeckeComponentThrough ξ B cB z₀ D₀) (t : Tp) :
    z₀ (cB (MvPolynomial.X (Sum.inr t))) = W.dg s (W.bR t) := by
  rw [hK.2.2.2.1, beta_X_inr, hH.ok.operatorEqImage, ← hξ.1, AlgHom.comp_apply]
end
end TraceFromCharpoly
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace TraceFromCharpoly
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

variable {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}

theorem exists_compatible_extension (hH : W.Hyp δ c₀ hc a ε₀) {s : Fin 2} {c' : ℕ} {ξ : OPt W.𝓔} (hξ : ξ ∈ W.DiagonalGaloisPoints s c')
    {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {z₀ : OPt B} {D₀ : ℕ} (hK : W.HeckeComponentThrough ξ B cB z₀ D₀)
    (Ω : CompleteNoetherianLocalAlgebra E) [IsDomain Ω.R] (ψ : W.Z.R.R →ₐ[OE E] Ω.R) (ι : B.R →ₐ[OE E] Ω.R) (y₀ : OPt Ω)
    (hy₀ι : y₀.comp ι = z₀) (hy₀ψ : y₀.comp ψ = ξ.comp W.g')
    (hψK : ∀ x, ψ x - algebraMap _ _ ((ξ.comp W.g') x) ∈ spanAlgebraMapPow W.ϖ W.cY Ω.R)
    (hιK : ∀ b, ι b - algebraMap _ _ (z₀ b) ∈ spanAlgebraMapPow W.ϖ W.cY Ω.R) :
    ∃ (v : W.Rt.R →ₐ[OE E] Ω.R) (w : W.𝓔.R →ₐ[OE E] Ω.R), v.comp W.ιR = ψ.comp W.Z.f ∧
      (∀ i, v (W.σR i) = ι (cB (MvPolynomial.C (W.L.σ i)))) ∧
      (∀ j, v (W.bR (W.tY j)) = ι (cB (MvPolynomial.X (Sum.inr (W.tY j))))) ∧
      w.comp W.g' = ψ ∧ w.comp W.f' = v ∧ y₀.comp w = ξ := by
  have htf := torsionFree_of_point Ω y₀
  obtain ⟨v, hv1, hv2, hv3⟩ := hH.ok.rtU s Ω (ψ.comp W.Z.f) (fun i => ι (cB (MvPolynomial.C (W.L.σ i))))
    (fun j => ι (cB (MvPolynomial.X (Sum.inr (W.tY j))))) htf
    (fun x => by rw [AlgHom.comp_apply, ← diagonalPoint_comp_structureMap W hH hξ x]; exact hψK _)
    (fun i => by rw [← heckeComponentThrough_point_C_sigma W hH hξ hK i]; exact hιK _)
    (fun j => by rw [← heckeComponentThrough_point_X_inr W hH hξ hK (W.tY j)]; exact hιK _)
  obtain ⟨w, ⟨hwg, hwf⟩, -⟩ := hH.ok.pushU Ω ψ v hv1.symm
  refine ⟨v, w, hv1, hv2, hv3, hwg, hwf, ?_⟩
  set τ := Algebra.ofId (OE E) Ω.R
  have hτ : Function.Injective τ := τinj Ω y₀
  have hyv : y₀.comp v = W.dg s := by
    have := hH.ok.rtExt Ω (τ.comp (y₀.comp v)) (τ.comp (W.dg s)) htf ?_ ?_ ?_
    · exact AlgHom.ext fun x => hτ (congrArg (fun φ : W.Rt.R →ₐ[OE E] Ω.R => φ x) this)
    · ext x
      have e : y₀ (v (W.ιR x)) = W.dg s (W.ιR x) := by
        have h1 := congrArg (fun φ : D.R₀.R →ₐ[OE E] Ω.R => y₀ (φ x)) hv1
        simp only [AlgHom.comp_apply] at h1
        rw [h1, ← diagonalPoint_comp_structureMap W hH hξ x, ← hy₀ψ]; rfl
      simp only [AlgHom.comp_apply, e]
    · intro i
      have e : y₀ (v (W.σR i)) = W.dg s (W.σR i) := by
        rw [hv2, ← heckeComponentThrough_point_C_sigma W hH hξ hK i, ← hy₀ι]; rfl
      simp only [AlgHom.comp_apply, e]
    · intro j
      have e : y₀ (v (W.bR (W.tY j))) = W.dg s (W.bR (W.tY j)) := by
        rw [hv3, ← heckeComponentThrough_point_X_inr W hH hξ hK (W.tY j), ← hy₀ι]; rfl
      simp only [AlgHom.comp_apply, e]
  have hcmp : (τ.comp (ξ.comp W.g')).comp W.Z.f = (τ.comp (W.dg s)).comp W.ιR := by
    ext x; simp only [AlgHom.comp_apply]; rw [← AlgHom.comp_apply ξ W.g', diagonalPoint_comp_structureMap W hH hξ x]
  obtain ⟨w', -, hu⟩ := hH.ok.pushU Ω (τ.comp (ξ.comp W.g')) (τ.comp (W.dg s)) hcmp
  have f1 : (τ.comp (y₀.comp w)).comp W.g' = τ.comp (ξ.comp W.g') := by
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hwg, hy₀ψ]
  have f2 : (τ.comp (y₀.comp w)).comp W.f' = τ.comp (W.dg s) := by
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hwf, hyv]
  have f3 : (τ.comp ξ).comp W.g' = τ.comp (ξ.comp W.g') := AlgHom.comp_assoc _ _ _
  have f4 : (τ.comp ξ).comp W.f' = τ.comp (W.dg s) := by rw [AlgHom.comp_assoc, hξ.1]
  have e := (hu _ ⟨f1, f2⟩).trans (hu _ ⟨f3, f4⟩).symm
  exact AlgHom.ext fun x => hτ (congrArg (fun φ : W.𝓔.R →ₐ[OE E] Ω.R => φ x) e)
end
end TraceFromCharpoly
end ChangeOfWeight
end
end
