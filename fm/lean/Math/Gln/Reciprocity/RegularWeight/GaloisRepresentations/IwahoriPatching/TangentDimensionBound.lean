import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.TangentInjectivity
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.Discriminants
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.MultiplierConjugation
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.IntegralExtensionHomomorphism
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing FramedDeformation.TangentDerivationSpace FramedDeformation.ZAtSt FramedDeformation.ZAtCo

noncomputable section
namespace FramedDeformation.ZAtBd

theorem linBd {K V M : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (T S : V →ₗ[K] M) (h : LinearMap.ker S ≤ LinearMap.ker T) :
    Module.finrank K (LinearMap.range T) ≤ Module.finrank K (LinearMap.range S) := by
  have e := LinearMap.quotKerEquivRange S
  haveI : FiniteDimensional K (V ⧸ LinearMap.ker S) := LinearEquiv.finiteDimensional e.symm
  rw [← Submodule.range_liftQ (LinearMap.ker S) T h, ← e.finrank_eq]
  exact LinearMap.finrank_range_le _

theorem prodBd {K M : Type} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p r : Submodule K M) (W : Submodule K (M × M)) (h : W ≤ p.prod r) :
    Module.finrank K W ≤ Module.finrank K p + Module.finrank K r := by
  have h1 : p.prod r = LinearMap.range (LinearMap.prodMap p.subtype r.subtype) := by
    rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype]
  calc Module.finrank K W ≤ Module.finrank K (p.prod r) := Submodule.finrank_mono h
    _ ≤ Module.finrank K (p × r) := by rw [h1]; exact LinearMap.finrank_range_le _
    _ = _ := Module.finrank_prod

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A] {n : ℕ}

def mapL (X : Matrix (Fin n) (Fin n) A) : (A → Ql l) →ₗ[Ql l] Matrix (Fin n) (Fin n) (Ql l) where
  toFun f := X.map f
  map_add' f g := by ext i j; simp
  map_smul' c f := by ext i j; simp

theorem bound (y : A →ₐ[OE E] Ql l) (U Φ g : Matrix (Fin n) (Fin n) A) (N₀ : Matrix (Fin n) (Fin n) ℤ)
    (hUg : (U - 1) * g = g * iM A N₀) (hy : (g.map y).det ≠ 0)
    (hkill : ∀ f, IsPointDerivation y f → (∀ i j, f (U i j) = 0) → g.map f = 0 ∧ g.adjugate.map f = 0)
    (H : Submodule (Ql l) (Matrix (Fin n) (Fin n) (Ql l)))
    (hH : ∀ f, IsPointDerivation y f → (g.adjugate * Φ * g).map f ∈ H) :
    ∃ W : Submodule (Ql l) (Matrix (Fin n) (Fin n) (Ql l) × Matrix (Fin n) (Fin n) (Ql l)),
      (∀ δ, FramedDeformation.IwahoriSelfPatching.T.Der y δ → (U.map δ, Φ.map δ) ∈ W) ∧
      Module.finrank (Ql l) W ≤ Module.finrank (Ql l) (adR (Ql l) (U.map y - 1)) + Module.finrank (Ql l) H := by
  let T := (LinearMap.prod (mapL U) (mapL Φ)).comp (PointDerivations₂ y).subtype
  let S := (LinearMap.prod (mapL U) (mapL (g.adjugate * Φ * g))).comp (PointDerivations₂ y).subtype
  refine ⟨LinearMap.range T, fun δ hδ => ⟨⟨⇑δ, isPointDerivation_of_der y δ hδ⟩, rfl⟩, ?_⟩
  refine (linBd T S ?_).trans (prodBd _ _ _ ?_)
  · rintro ⟨f, hf⟩ hS
    simp only [S, T, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.prod_apply, Prod.mk_eq_zero,
      Submodule.subtype_apply] at hS ⊢
    change ((mapL U) f, (mapL (g.adjugate * Φ * g)) f) = 0 at hS
    change ((mapL U) f, (mapL Φ) f) = 0
    rw [Prod.mk_eq_zero] at hS ⊢
    have hU0 : ∀ i j, f (U i j) = 0 := fun i j => by
      have := congrFun (congrFun hS.1 i) j
      simpa [mapL] using this
    obtain ⟨hg0, ha0⟩ := hkill f hf hU0
    exact ⟨hS.1, tanInj hf Φ g hg0 ha0 hy hS.2⟩
  · rintro _ ⟨⟨f, hf⟩, rfl⟩
    exact ⟨map_mem_adjointRange_of_intertwining hf U g N₀ hUg hy, hH f hf⟩

end FramedDeformation.ZAtBd
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing FramedDeformation.TangentDerivationSpace FramedDeformation.ZAtSt

noncomputable section
namespace FramedDeformation.ZAtA1

variable {n : ℕ}

theorem cancelA {A : Type} [CommRing A] [IsDomain A] {P Q g : Matrix (Fin n) (Fin n) A} (hg : g.det ≠ 0)
    (h : P * g = Q * g) : P = Q := by
  have h2 := congrArg (· * g.adjugate) h
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h2
  ext i j
  have h3 := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h3
  exact mul_left_cancel₀ hg h3

theorem iM_map {A B : Type} [Ring A] [Ring B] (φ : A →+* B) (M : Matrix (Fin n) (Fin n) ℤ) :
    (iM A M).map φ = iM B M := by
  ext i j; simp [iM]

theorem hNy {A K : Type} [CommRing A] [CommRing K] (y : A →+* K) (U g : Matrix (Fin n) (Fin n) A)
    (N₀ : Matrix (Fin n) (Fin n) ℤ) (hUg : (U - 1) * g = g * iM A N₀) :
    (U.map y - 1) * g.map y = g.map y * iM K N₀ := by
  have := congrArg (fun X => X.map y) hUg
  simp only [Matrix.map_mul, iM_map] at this
  rw [← this]
  congr 1
  ext i j; simp [Matrix.sub_apply, Matrix.one_apply]

theorem hLL {A : Type} [CommRing A] [IsDomain A] (U Φ g : Matrix (Fin n) (Fin n) A) (N₀ : Matrix (Fin n) (Fin n) ℤ)
    (q : ℕ) (hUg : (U - 1) * g = g * iM A N₀) (hg : g.det ≠ 0) (hΦU : Φ * U = U ^ q * Φ) :
    (g.adjugate * Φ * g) * (1 + iM A N₀) = (1 + iM A N₀) ^ q * (g.adjugate * Φ * g) := by
  set C := 1 + iM A N₀
  have h1 : g * C = U * g := by
    rw [Matrix.mul_add, Matrix.mul_one, ← hUg, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have h2 : g * C ^ q = U ^ q * g := (SemiconjBy.pow_right (show SemiconjBy g C U from h1) q)
  have h3 : g.adjugate * U ^ q = C ^ q * g.adjugate := by
    apply cancelA hg
    rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_assoc,
      Matrix.adjugate_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  calc g.adjugate * Φ * g * C = g.adjugate * (Φ * U) * g := by
        rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.mul_assoc g.adjugate]
    _ = C ^ q * (g.adjugate * Φ * g) := by
        rw [hΦU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc, Matrix.mul_assoc]

theorem map_mem_tameRelationSpace {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (Ψ : Matrix (Fin n) (Fin n) A)
    (N₀ : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) (hL : Ψ * (1 + iM A N₀) = (1 + iM A N₀) ^ q * Ψ) :
    Ψ.map φ ∈ LLs K N₀ q := by
  have e1 := FramedDeformation.ZAtCo.iM_one_add A N₀ 1
  have eq := FramedDeformation.ZAtCo.iM_one_add A N₀ q
  rw [pow_one, pow_one] at e1
  rw [eq, e1] at hL
  have := congrArg (fun X => X.map φ) hL
  simp only [Matrix.map_mul, iM_map] at this
  simp only [LLs, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  have e2 := FramedDeformation.ZAtCo.iM_one_add K N₀ 1
  rw [pow_one, pow_one] at e2
  rw [FramedDeformation.ZAtCo.iM_one_add K N₀ q, e2, this, sub_self]

theorem kill {l : ℕ} [Fact l.Prime] {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A]
    (U : Matrix (Fin n) (Fin n) A)
    (g₀ : Matrix (Fin n) (Fin n) (Algebra.adjoin (OE E) (Set.range fun p : Fin n × Fin n => U p.1 p.2)))
    (y : A →ₐ[OE E] Ql l) (f : A → Ql l) (hf : IsPointDerivation y f) (hU : ∀ i j, f (U i j) = 0) :
    (g₀.map (fun a => (a : A))).map f = 0 ∧ (g₀.map (fun a => (a : A))).adjugate.map f = 0 := by
  have hS : ∀ a ∈ Set.range (fun p : Fin n × Fin n => U p.1 p.2), f a = 0 := by
    rintro _ ⟨p, rfl⟩; exact hU p.1 p.2
  have hadj : (g₀.map (fun a => (a : A))).adjugate = g₀.adjugate.map (fun a => (a : A)) :=
    (RingHom.map_adjugate
      (Algebra.adjoin (OE E) (Set.range fun p : Fin n × Fin n => U p.1 p.2)).val.toRingHom g₀).symm
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.map_apply, Matrix.zero_apply]
    exact f_adjoin hf hS (g₀ i j).2
  · rw [hadj]; ext i j
    simp only [Matrix.map_apply, Matrix.zero_apply]
    exact f_adjoin hf hS (g₀.adjugate i j).2

end FramedDeformation.ZAtA1
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace FramedDeformation.CharZeroDomain

theorem exists_inv_prime_in_integers {l : ℕ} [Fact l.Prime] (E : Cf l) (p : ℕ) (hp : p.Prime) (hpl : p ≠ l) :
    ∃ u : OE E, (p : OE E) * u = 1 := by
  have hcop : l.Coprime p := (Nat.coprime_primes (Fact.out) hp).2 (Ne.symm hpl)
  have hn : ‖(p : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 hcop
  have hv : Valued.v (p : Ql l) = 1 := by
    have h1 : ((Valued.v (p : Ql l) : NNReal) : ℝ) = 1 := by
      rw [PadicAlgCl.valuation_coe]
      have := PadicAlgCl.norm_extends (p := l) (p : ℚ_[l])
      rw [← hn, ← this]
      simp
    exact_mod_cast h1
  have hp0 : (p : Ql l) ≠ 0 := by
    intro h; rw [h, map_zero] at hv; exact zero_ne_one hv
  refine ⟨⟨(p : Ql l)⁻¹, ?_⟩, ?_⟩
  · refine Subring.mem_inf.2 ⟨?_, ?_⟩
    · change (p : Ql l)⁻¹ ∈ E
      exact inv_mem (natCast_mem E p)
    · change (p : Ql l)⁻¹ ∈ (Ol l)
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, hv, inv_one]
  · apply Subtype.ext
    simp [hp0]

theorem charZero_dom {l : ℕ} [Fact l.Prime] (E : Cf l) (A : Type) [CommRing A] [IsDomain A]
    [Algebra (OE E) A] (hl : (l : A) ≠ 0) : CharZero A := by
  rcases CharP.char_is_prime_or_zero A (ringChar A) with hp | h0
  · exfalso
    have hpA : ((ringChar A : ℕ) : A) = 0 := CharP.cast_eq_zero A _
    by_cases he : ringChar A = l
    · rw [he] at hpA; exact hl hpA
    · obtain ⟨u, hu⟩ := exists_inv_prime_in_integers E _ hp he
      have := congrArg (algebraMap (OE E) A) hu
      rw [map_mul, map_natCast, hpA, zero_mul, map_one] at this
      exact zero_ne_one this
  · have : CharP A 0 := by rw [← h0]; exact ringChar.charP A
    exact CharP.charP_to_charZero A

end FramedDeformation.CharZeroDomain
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing FramedDeformation.TangentDerivationSpace FramedDeformation.ZAtSt

noncomputable section
namespace FramedDeformation.ZAtAs

theorem algTan_of (hC : Clear) (hCo : Coord) (hDC : DiscConj) (hDM : DiscMap) (hAR : AdRank)
    (hM : FramedDeformation.IwahoriSelfPatching.T.MinRel) : FramedDeformation.IwahoriSelfPatching.T.AlgTan := by
  intro l _ E A _ _ _ n q U Φ hl hE hn hq hU hΦU hΦ
  obtain ⟨N₀, g₀, hN₀, hdet, hUg⟩ := hC l E A n U hl hE hU
  set g := g₀.map (fun a => (a : A)) with hgdef
  obtain ⟨z, pos, P, hP0, hK⟩ := hCo n q N₀ hq hN₀
  obtain ⟨hsurj, hdim, -⟩ := hK (Ql l)
  have hL := FramedDeformation.ZAtA1.hLL U Φ g N₀ q hUg hdet hΦU
  set Ψ := g.adjugate * Φ * g with hΨ
  have step : ∀ y : A →ₐ[OE E] Ql l, (g.map y).det ≠ 0 → ∀ H : Submodule (Ql l) (Matrix (Fin n) (Fin n) (Ql l)),
      (∀ f, IsPointDerivation y f → Ψ.map f ∈ H) →
      ∃ W : Submodule (Ql l) (Matrix (Fin n) (Fin n) (Ql l) × Matrix (Fin n) (Fin n) (Ql l)),
        (∀ δ, FramedDeformation.IwahoriSelfPatching.T.Der y δ → (U.map δ, Φ.map δ) ∈ W) ∧
        Module.finrank (Ql l) W + Module.finrank (Ql l) (LLs (Ql l) N₀ q) ≤ n ^ 2 + Module.finrank (Ql l) H := by
    intro y hy H hH
    obtain ⟨W, hW, hWr⟩ := FramedDeformation.ZAtBd.bound y U Φ g N₀ hUg hy
      (fun f hf hU0 => FramedDeformation.ZAtA1.kill U g₀ y f hf hU0) H hH
    have := hAR (Ql l) n (U.map y - 1) (iM (Ql l) N₀) (g.map y) hy
      (FramedDeformation.ZAtA1.hNy (y : A →+* Ql l) U g N₀ hUg)
    exact ⟨W, hW, by rw [hdim]; omega⟩
  have hdy : ∀ y : A →ₐ[OE E] Ql l, y g.det ≠ 0 → (g.map y).det ≠ 0 := fun y h => by
    have e := RingHom.map_det (y : A →+* Ql l) g
    exact fun h0 => h (e.trans h0)
  by_cases hd : Φ.charpoly.discr = 0
  swap
  · refine ⟨g.det, hdet, fun y hy => ?_⟩
    obtain ⟨W, hW, hWr⟩ := step y (hdy y hy) (LLs (Ql l) N₀ q)
      (fun f hf => FramedDeformation.ZAtCo.map_mem_tameRelationSpace_padic hf Ψ N₀ q hL)
    exact ⟨W, hW, by omega, fun h => absurd h hd⟩
  haveI := FramedDeformation.CharZeroDomain.charZero_dom E A hl
  haveI : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  set φ := algebraMap A (FractionRing A) with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have hΨF : Ψ.map φ ∈ LLs (FractionRing A) N₀ q := FramedDeformation.ZAtA1.map_mem_tameRelationSpace φ Ψ N₀ q hL
  have hdF : (Ψ.map φ).charpoly.discr = 0 := by
    have e1 : (Φ.map φ).charpoly.discr = 0 := by
      rw [Matrix.charpoly_map, hDM _ _ φ _ (Matrix.charpoly_monic Φ), hd, map_zero]
    have hgF : (g.map φ).det ≠ 0 := by
      have e := RingHom.map_det φ g
      exact fun h0 => hdet (hinj ((e.trans h0).trans (map_zero φ).symm))
    have := hDC (FractionRing A) n (Φ.map φ) (g.map φ) hgF e1
    have e2 : Ψ.map φ = (g.map φ).adjugate * Φ.map φ * g.map φ := by
      have ea : g.adjugate.map φ = (g.map φ).adjugate := RingHom.map_adjugate φ g
      rw [hΨ, Matrix.map_mul, Matrix.map_mul, ea]
    rwa [e2]
  obtain ⟨-, -, hrel⟩ := hK (FractionRing A)
  have hPF := hrel _ hΨF hdF
  set c : Fin z → A := fun k => Ψ (pos k).1 (pos k).2 with hc
  have hZ : ∀ (B : Type) [CommRing B] (x : Fin z → B),
      MvPolynomial.aeval x P = MvPolynomial.eval₂ (Int.castRingHom B) x P := fun B _ x => by
    rw [MvPolynomial.aeval_def, algebraMap_int_eq]
  have hPA : MvPolynomial.aeval c (MvPolynomial.map (Int.castRingHom (OE E)) P) = 0 := by
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, hZ]
    apply hinj
    rw [MvPolynomial.eval₂_comp_left, map_zero, ← hPF, hZ]
    congr 1
    exact RingHom.ext_int _ _
  have hIz : Function.Injective (Int.castRingHom (OE E)) := fun a b h => by
    have := congrArg (fun x : OE E => (x : Ql l)) h
    simpa using this
  have hp0 : MvPolynomial.map (Int.castRingHom (OE E)) P ≠ 0 := fun h =>
    hP0 (MvPolynomial.map_injective _ hIz (h.trans (map_zero _).symm))
  obtain ⟨s, ⟨i0, hi0⟩, hs⟩ := hM l E A z c _ hl hE hp0 hPA
  refine ⟨g.det * s i0, mul_ne_zero hdet hi0, fun y hy => ?_⟩
  rw [map_mul] at hy
  let φy : Matrix (Fin n) (Fin n) (Ql l) →ₗ[Ql l] Ql l :=
    { toFun := fun X => ∑ k, y (s k) * X (pos k).1 (pos k).2
      map_add' := fun X Y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a X => by simp [Finset.mul_sum, mul_left_comm] }
  obtain ⟨W, hW, hWr⟩ := step y (hdy y (left_ne_zero_of_mul hy)) (LLs (Ql l) N₀ q ⊓ LinearMap.ker φy)
    (fun f hf => ⟨FramedDeformation.ZAtCo.map_mem_tameRelationSpace_padic hf Ψ N₀ q hL, by
      simp only [LinearMap.mem_ker, φy, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply]
      exact hs y (toLin hf) (der_toLin hf)⟩)
  have hlt : Module.finrank (Ql l) ↥(LLs (Ql l) N₀ q ⊓ LinearMap.ker φy) <
      Module.finrank (Ql l) (LLs (Ql l) N₀ q) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne inf_le_left fun e => ?_
    obtain ⟨X, hX, hXc⟩ := hsurj (Pi.single i0 1)
    rw [← e] at hX
    have h0 := LinearMap.mem_ker.1 hX.2
    simp only [φy, LinearMap.coe_mk, AddHom.coe_mk, hXc] at h0
    simp [Pi.single_apply] at h0
    exact right_ne_zero_of_mul hy h0
  generalize n ^ 2 = m at *
  exact ⟨W, hW, by omega, fun _ => by omega⟩

end FramedDeformation.ZAtAs
end
end
section

open scoped Matrix

namespace FramedDeformation.AdjointRankConjugation

abbrev adM (K : Type) [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
  LinearMap.mulRight K N - LinearMap.mulLeft K N

noncomputable def conjEquiv (K : Type) [Field K] {n : ℕ} (g : Matrix (Fin n) (Fin n) K)
    (hu : IsUnit g.det) : Matrix (Fin n) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun X := g * X * g⁻¹
  invFun X := g⁻¹ * X * g
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp
  left_inv X := by
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  right_inv X := by
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu,
      Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

theorem conjEquiv_apply (K : Type) [Field K] {n : ℕ} (g X : Matrix (Fin n) (Fin n) K)
    (hu : IsUnit g.det) : conjEquiv K g hu X = g * X * g⁻¹ := rfl

theorem conjEquiv_symm_apply (K : Type) [Field K] {n : ℕ} (g X : Matrix (Fin n) (Fin n) K)
    (hu : IsUnit g.det) : (conjEquiv K g hu).symm X = g⁻¹ * X * g := rfl

theorem adjoint_conj_eq_comp_conjEquiv (K : Type) [Field K] {n : ℕ} (N g : Matrix (Fin n) (Fin n) K)
    (hu : IsUnit g.det) :
    adM K (g⁻¹ * N * g) =
      (conjEquiv K g hu).symm.toLinearMap ∘ₗ adM K N ∘ₗ (conjEquiv K g hu).toLinearMap := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, conjEquiv_apply,
    conjEquiv_symm_apply, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

theorem finrank_ker_conj (K : Type) [Field K] {n : ℕ} (N g : Matrix (Fin n) (Fin n) K)
    (hu : IsUnit g.det) :
    Module.finrank K (LinearMap.ker (adM K (g⁻¹ * N * g))) =
      Module.finrank K (LinearMap.ker (adM K N)) := by
  rw [adjoint_conj_eq_comp_conjEquiv K N g hu, LinearEquiv.ker_comp, LinearMap.ker_comp,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

theorem adRank_holds : FramedDeformation.ZAtSt.AdRank := by
  intro K _ n N N' g hg hc
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  have hN' : N' = g⁻¹ * N * g := by
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have h1 : Module.finrank K (FramedDeformation.ZAtSt.MatrixCentraliser K N') = Module.finrank K (LinearMap.ker (adM K N)) := by
    rw [hN']
    exact finrank_ker_conj K N g hu
  rw [h1]
  have h2 := LinearMap.finrank_range_add_finrank_ker (adM K N)
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h2
  rw [sq]
  exact h2

end FramedDeformation.AdjointRankConjugation
end
section

open Polynomial

theorem FramedDeformation.ZAtSt.discMap_holds : FramedDeformation.ZAtSt.DiscMap := by
  intro R S _ _ f p hp
  exact FramedDeformation.MonicDiscriminantMap.discr_map_monic f p hp

theorem FramedDeformation.ZAtSt.discConj_holds : FramedDeformation.ZAtSt.DiscConj := by
  intro F _ n Φ g hg hd
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  have ha : g.det • g⁻¹ = g.adjugate := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]
  have e1 : g.adjugate * Φ * g = g⁻¹ * (g.det • Φ) * g := by
    rw [← ha]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  have e2 : (g⁻¹ * (g.det • Φ) * g).charpoly = (g.det • Φ).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  rw [e1, e2]
  exact FramedDeformation.DiscriminantScaling.discr_smul_zero Φ _ hg hd

theorem FramedDeformation.ZAtSt.adRank_holds : FramedDeformation.ZAtSt.AdRank := FramedDeformation.AdjointRankConjugation.adRank_holds

end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.ClearDenominatorsDomain

theorem clear_dom (S : Type) [CommRing S] [IsDomain S] [CharZero S] (hJ : FramedDeformation.IwahoriSelfPatching.T.NilpotentRationalJordanForm) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) S) (hM : M ^ n = 0) :
    ∃ (N₀ : Matrix (Fin n) (Fin n) ℤ) (g₀ : Matrix (Fin n) (Fin n) S),
      N₀ ^ n = 0 ∧ g₀.det ≠ 0 ∧ M * g₀ = g₀ * N₀.map (Int.cast : ℤ → S) := by
  let K := FractionRing S
  let f : S →+* K := algebraMap S K
  have inj : Function.Injective f := IsFractionRing.injective S K
  have : CharZero K := ⟨fun a b h => Nat.cast_injective (R := S) (inj (by simpa using h))⟩
  have hMK : (f.mapMatrix M) ^ n = 0 := by rw [← map_pow, hM, map_zero]
  obtain ⟨N₀, g, hN, hg, hrel⟩ := hJ n K (f.mapMatrix M) hMK
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors S)
    (fun p : Fin n × Fin n => g p.1 p.2)
  choose c hc using fun p => RingHom.mem_rangeS.1 (hb p)
  let g₀ : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => c (i, j)
  have hmap : f.mapMatrix g₀ = f b • g := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, g₀]
    rw [hc (i, j), Algebra.smul_def]
    rfl
  have hb0 : f b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hN₀ : f.mapMatrix (N₀.map (Int.cast : ℤ → S)) = N₀.map (Int.cast : ℤ → K) := by
    ext i j; simp
  have minj : ∀ X Y : Matrix (Fin n) (Fin n) S, f.mapMatrix X = f.mapMatrix Y → X = Y :=
    fun X Y h => Matrix.map_injective inj h
  refine ⟨N₀, g₀, hN, ?_, ?_⟩
  · intro h0
    have h1 := congrArg f h0
    rw [RingHom.map_det, hmap, Matrix.det_smul, map_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ hb0) hg h1
  · apply minj
    rw [map_mul, map_mul, hmap, hN₀, Matrix.mul_smul, hrel, Matrix.smul_mul]

end FramedDeformation.ClearDenominatorsDomain

theorem FramedDeformation.ZAtSt.clear_holds (hJ : FramedDeformation.IwahoriSelfPatching.T.NilpotentRationalJordanForm) : FramedDeformation.ZAtSt.Clear := by
  intro l _ E A _ _ _ n U hl _ hU
  let S := Algebra.adjoin (OE E) (Set.range fun p : Fin n × Fin n => U p.1 p.2)
  let φ : S →+* A := (S.val : S →ₐ[OE E] A).toRingHom
  have inj : Function.Injective φ := Subtype.val_injective
  have : CharZero A := FramedDeformation.CharZeroDomain.charZero_dom E A hl
  have : CharZero S := ⟨fun a b h => Nat.cast_injective (R := A) (by rw [← map_natCast φ, ← map_natCast φ, h])⟩
  let U' : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨U i j, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩
  have hU' : φ.mapMatrix U' = U := by ext i j; rfl
  have minj : ∀ X Y : Matrix (Fin n) (Fin n) S, φ.mapMatrix X = φ.mapMatrix Y → X = Y :=
    fun X Y h => Matrix.map_injective inj h
  have hM : (U' - 1) ^ n = 0 := minj _ _ (by rw [map_pow, map_sub, map_one, hU', hU, map_zero])
  obtain ⟨N₀, g₀, hN, hdet, hrel⟩ := FramedDeformation.ClearDenominatorsDomain.clear_dom S hJ n (U' - 1) hM
  have hN₀ : φ.mapMatrix (N₀.map (Int.cast : ℤ → S)) = FramedDeformation.ZAtSt.iM A N₀ := by
    ext i j; simp [FramedDeformation.ZAtSt.iM]
  refine ⟨N₀, g₀, hN, ?_, ?_⟩
  · change (φ.mapMatrix g₀).det ≠ 0
    rw [← RingHom.map_det]
    intro h0; exact hdet (inj (by rw [h0, map_zero]))
  · have e := congrArg φ.mapMatrix hrel
    rw [map_mul, map_mul, map_sub, map_one, hU', hN₀] at e
    exact e

end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation.LinearisedKernelFinrank

theorem finrank_tameRelationKer_eq (K : Type) [Field K] {n : ℕ} (q : ℕ) (N Φ : Matrix (Fin n) (Fin n) K)
    (hΦ : IsUnit Φ.det) (h : Φ * (1 + N) = (1 + N) ^ q * Φ) :
    Module.finrank K (LinearMap.ker (LinearMap.mulRight K (1 + N) - LinearMap.mulLeft K ((1 + N) ^ q))) =
      Module.finrank K (FramedDeformation.ZAtSt.MatrixCentraliser K N) := by
  have hmemZ : ∀ X, X ∈ FramedDeformation.ZAtSt.MatrixCentraliser K N ↔ X * (1 + N) = (1 + N) * X := by
    intro X
    simp only [FramedDeformation.ZAtSt.MatrixCentraliser, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, sub_eq_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    constructor
    · intro h; rw [h]
    · intro h; exact add_left_cancel h
  have hmemL : ∀ X, X ∈ LinearMap.ker (LinearMap.mulRight K (1 + N) - LinearMap.mulLeft K ((1 + N) ^ q)) ↔
      X * (1 + N) = (1 + N) ^ q * X := by
    intro X
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, sub_eq_zero]
  have h1 : Φ * Φ⁻¹ = 1 := Matrix.mul_nonsing_inv Φ hΦ
  have h2 : Φ⁻¹ * Φ = 1 := Matrix.nonsing_inv_mul Φ hΦ
  have h3 : Φ⁻¹ * (1 + N) ^ q = (1 + N) * Φ⁻¹ := by
    calc Φ⁻¹ * (1 + N) ^ q = Φ⁻¹ * (1 + N) ^ q * (Φ * Φ⁻¹) := by rw [h1, Matrix.mul_one]
      _ = Φ⁻¹ * ((1 + N) ^ q * Φ) * Φ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Φ⁻¹ * (Φ * (1 + N)) * Φ⁻¹ := by rw [h]
      _ = (1 + N) * Φ⁻¹ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  apply le_antisymm
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.mulLeft K Φ⁻¹).restrict (fun X hX => ?_)) ?_
    · rw [hmemL] at hX
      rw [hmemZ]
      show Φ⁻¹ * X * (1 + N) = (1 + N) * (Φ⁻¹ * X)
      rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, h3, Matrix.mul_assoc]
    · intro x y hxy
      have := congrArg (fun Y => Φ * Y) (congrArg Subtype.val hxy)
      simp only [LinearMap.restrict_apply, LinearMap.mulLeft_apply, ← Matrix.mul_assoc, h1,
        Matrix.one_mul] at this
      exact Subtype.ext this
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.mulLeft K Φ).restrict (fun X hX => ?_)) ?_
    · rw [hmemZ] at hX
      rw [hmemL]
      show Φ * X * (1 + N) = (1 + N) ^ q * (Φ * X)
      rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
    · intro x y hxy
      have := congrArg (fun Y => Φ⁻¹ * Y) (congrArg Subtype.val hxy)
      simp only [LinearMap.restrict_apply, LinearMap.mulLeft_apply, ← Matrix.mul_assoc, h2,
        Matrix.one_mul] at this
      exact Subtype.ext this

end FramedDeformation.LinearisedKernelFinrank
end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation.LinearisedRelationMatrix

def matrixToPairVector {K : Type*} {n : ℕ} (X : Matrix (Fin n) (Fin n) K) : Fin n × Fin n → K := fun p => X p.1 p.2

def mG {K : Type*} [CommRing K] {n : ℕ} (A C : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  Matrix.of fun p r => (if r.1 = p.1 then A r.2 p.2 else 0) - (if r.2 = p.2 then C p.1 r.1 else 0)

theorem matrixToPairVector_mul_sub_mul {K : Type*} [CommRing K] {n : ℕ} (A C X : Matrix (Fin n) (Fin n) K) :
    matrixToPairVector (X * A - C * X) = mG A C *ᵥ matrixToPairVector X := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [matrixToPairVector, mG, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [mul_comm]

theorem mG_map_ringHom {K L : Type*} [CommRing K] [CommRing L] {n : ℕ} (f : K →+* L) (A C : Matrix (Fin n) (Fin n) K) :
    (mG A C).map f = mG (A.map f) (C.map f) := by
  ext p r
  simp [mG, apply_ite f]

theorem matrixToPairVector_inj {K : Type*} {n : ℕ} (X Y : Matrix (Fin n) (Fin n) K) (h : matrixToPairVector X = matrixToPairVector Y) : X = Y := by
  ext i j; exact congrFun h (i, j)

def mZ {n : ℕ} (N₀ : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  mG (1 + N₀) ((1 + N₀) ^ q)

theorem mZ_map_intCast (K : Type) [Field K] {n : ℕ} (N₀ : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) :
    (mZ N₀ q).map (Int.cast : ℤ → K) = mG (1 + FramedDeformation.ZAtSt.iM K N₀) ((1 + FramedDeformation.ZAtSt.iM K N₀) ^ q) := by
  have h1 : (1 + N₀).map (Int.cast : ℤ → K) = 1 + FramedDeformation.ZAtSt.iM K N₀ := by
    rw [Matrix.map_add, Matrix.map_one] <;> simp [FramedDeformation.ZAtSt.iM]
  have h2 : ((1 + N₀) ^ q).map (Int.cast : ℤ → K) = (1 + FramedDeformation.ZAtSt.iM K N₀) ^ q := by
    rw [← h1]
    exact map_pow (Int.castRingHom K).mapMatrix (1 + N₀) q
  have := mG_map_ringHom (Int.castRingHom K) (1 + N₀) ((1 + N₀) ^ q)
  simp only [Int.coe_castRingHom] at this
  rw [mZ, this, h1, h2]

theorem mem_tameRelationSpace_iff_mulVec_eq_zero (K : Type) [Field K] {n : ℕ} (N₀ : Matrix (Fin n) (Fin n) ℤ) (q : ℕ)
    (X : Matrix (Fin n) (Fin n) K) :
    X ∈ FramedDeformation.ZAtSt.LLs K N₀ q ↔ (mZ N₀ q).map (Int.cast : ℤ → K) *ᵥ matrixToPairVector X = 0 := by
  rw [mZ_map_intCast, ← matrixToPairVector_mul_sub_mul, FramedDeformation.ZAtSt.LLs, LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact matrixToPairVector_inj _ _ h

end FramedDeformation.LinearisedRelationMatrix
end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation.FromRowsBaseChange

open FramedDeformation.LinearisedRelationMatrix FramedDeformation.KernelCoordinateSelection

theorem fromRows_map' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m₁ m₂ ι : Type*}
    (A : Matrix m₁ ι R) (B : Matrix m₂ ι R) :
    (Matrix.fromRows A B).map f = Matrix.fromRows (A.map f) (B.map f) := by
  ext i j; cases i <;> rfl

theorem mK (K : Type) [Field K] [CharZero K] {n : ℕ} (N₀ : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) :
    ((mZ N₀ q).map (Int.cast : ℤ → ℚ)).map (Rat.castHom K) = (mZ N₀ q).map (Int.cast : ℤ → K) := by
  ext p r; simp

section
variable {n : ℕ} (N₀ : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) {z : ℕ} (pos : Fin z → Fin n × Fin n)
  (R : Matrix (Fin n × Fin n) (Fin z) ℚ) (T : Matrix (Fin n × Fin n) ((Fin n × Fin n) ⊕ Fin z) ℚ)

theorem mulVec_eq_zero_and_coord_eq (hMR : (mZ N₀ q).map (Int.cast : ℤ → ℚ) * R = 0) (hSR : sel ℚ pos * R = 1)
    (K : Type) [Field K] [CharZero K] (u : Fin z → K) :
    (mZ N₀ q).map (Int.cast : ℤ → K) *ᵥ (R.map (Rat.castHom K) *ᵥ u) = 0 ∧
      ∀ k, (R.map (Rat.castHom K) *ᵥ u) (pos k) = u k := by
  have h1 : (mZ N₀ q).map (Int.cast : ℤ → K) * R.map (Rat.castHom K) = 0 := by
    rw [← mK, ← Matrix.map_mul, hMR, Matrix.map_zero _ (map_zero _)]
  have h2 : sel K pos * R.map (Rat.castHom K) = 1 := by
    rw [← selectionMatrix_map₃ (Rat.castHom K), ← Matrix.map_mul, hSR, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨by rw [Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec], fun k => ?_⟩
  have := congrFun (congrArg (fun A => A *ᵥ u) h2) k
  simp only [← Matrix.mulVec_mulVec, selectionMatrix_mulVec₂, Matrix.one_mulVec] at this
  exact this

theorem eq_mulVec_of_mem_kernel (hMR : (mZ N₀ q).map (Int.cast : ℤ → ℚ) * R = 0) (hSR : sel ℚ pos * R = 1)
    (hT : T * Matrix.fromRows ((mZ N₀ q).map (Int.cast : ℤ → ℚ)) (sel ℚ pos) = 1)
    (K : Type) [Field K] [CharZero K] (v : Fin n × Fin n → K)
    (hv : (mZ N₀ q).map (Int.cast : ℤ → K) *ᵥ v = 0) :
    v = R.map (Rat.castHom K) *ᵥ (fun k => v (pos k)) := by
  have hT' : T.map (Rat.castHom K) *
      Matrix.fromRows ((mZ N₀ q).map (Int.cast : ℤ → K)) (sel K pos) = 1 := by
    rw [← mK, ← selectionMatrix_map₃ (Rat.castHom K), ← fromRows_map', ← Matrix.map_mul, hT,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have key : ∀ a b, Matrix.fromRows ((mZ N₀ q).map (Int.cast : ℤ → K)) (sel K pos) *ᵥ a =
      Matrix.fromRows ((mZ N₀ q).map (Int.cast : ℤ → K)) (sel K pos) *ᵥ b → a = b := by
    intro a b hab
    have := congrArg (fun w => T.map (Rat.castHom K) *ᵥ w) hab
    simpa only [Matrix.mulVec_mulVec, hT', Matrix.one_mulVec] using this
  obtain ⟨hs1, hs2⟩ := mulVec_eq_zero_and_coord_eq N₀ q pos R hMR hSR K (fun k => v (pos k))
  apply key
  rw [Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, hv, hs1, selectionMatrix_mulVec₂, selectionMatrix_mulVec₂]
  congr 1
  funext k; exact (hs2 k).symm

def genericMatrixElement : Matrix (Fin n) (Fin n) (MvPolynomial (Fin z) ℚ) :=
  Matrix.of fun i j => ∑ k, MvPolynomial.C (R (i, j) k) * MvPolynomial.X k

theorem gG_map_eval2Hom (K : Type) [Field K] [CharZero K] (u : Fin z → K) :
    (genericMatrixElement R).map (MvPolynomial.eval₂Hom (Rat.castHom K) u) =
      Matrix.of fun i j => (R.map (Rat.castHom K) *ᵥ u) (i, j) := by
  ext i j
  simp [genericMatrixElement, Matrix.mulVec, dotProduct]

end

end FramedDeformation.FromRowsBaseChange
end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation.TangentCoordinates

open FramedDeformation.LinearisedRelationMatrix FramedDeformation.KernelCoordinateSelection FramedDeformation.FromRowsBaseChange

theorem iM_map (K : Type) [Field K] [CharZero K] {n : ℕ} (N₀ : Matrix (Fin n) (Fin n) ℤ) :
    (Rat.castHom K).mapMatrix (FramedDeformation.ZAtSt.iM ℚ N₀) = FramedDeformation.ZAtSt.iM K N₀ := by
  ext i j; simp [FramedDeformation.ZAtSt.iM]

theorem eval_P {n : ℕ} (N₀ : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) {z : ℕ} (pos : Fin z → Fin n × Fin n)
    (R : Matrix (Fin n × Fin n) (Fin z) ℚ) (T : Matrix (Fin n × Fin n) ((Fin n × Fin n) ⊕ Fin z) ℚ)
    (hMR : (mZ N₀ q).map (Int.cast : ℤ → ℚ) * R = 0) (hSR : sel ℚ pos * R = 1)
    (hT : T * Matrix.fromRows ((mZ N₀ q).map (Int.cast : ℤ → ℚ)) (sel ℚ pos) = 1)
    (P : MvPolynomial (Fin z) ℤ) (D : ℕ)
    (hP : MvPolynomial.map (Int.castRingHom ℚ) P = MvPolynomial.C (D : ℚ) * (genericMatrixElement R).charpoly.discr)
    (K : Type) [Field K] [CharZero K] (X : Matrix (Fin n) (Fin n) K) (hX : X ∈ FramedDeformation.ZAtSt.LLs K N₀ q) :
    MvPolynomial.aeval (fun k => X (pos k).1 (pos k).2) P = (D : K) * X.charpoly.discr := by
  rw [FramedDeformation.ClearDenominatorsEval.eval_clear _ P D hP K]
  congr 1
  rw [mem_tameRelationSpace_iff_mulVec_eq_zero] at hX
  have hrec := eq_mulVec_of_mem_kernel N₀ q pos R T hMR hSR hT K (matrixToPairVector X) hX
  have hG : (genericMatrixElement R).map (MvPolynomial.eval₂Hom (Rat.castHom K) (fun k => X (pos k).1 (pos k).2)) = X := by
    rw [gG_map_eval2Hom]
    ext i j
    exact (congrFun hrec (i, j)).symm
  rw [← MvPolynomial.coe_eval₂Hom, ← FramedDeformation.DiscriminantCharpolyMap.discr_charpoly_map, hG]

theorem coord_holds (hR : FramedDeformation.IwahoriSelfPatching.T.RegEx) : FramedDeformation.ZAtSt.Coord := by
  intro n q N₀ hq hN
  obtain ⟨z, pos, R, T, hMR, hSR, hT⟩ := exists_coords ((mZ N₀ q).map (Int.cast : ℤ → ℚ))
  have hNq : FramedDeformation.ZAtSt.iM ℚ N₀ ^ n = 0 := by
    have := map_pow (Int.castRingHom ℚ).mapMatrix N₀ n
    rw [hN, map_zero] at this
    simpa [FramedDeformation.ZAtSt.iM] using this.symm
  obtain ⟨Φ, hdet, hΦ, hdisc⟩ := hR n q (FramedDeformation.ZAtSt.iM ℚ N₀) hq hNq
  obtain ⟨P, D, hD, hP⟩ := FramedDeformation.ClearDenominatorsEval.clear_den (genericMatrixElement R).charpoly.discr
  have hPK := eval_P N₀ q pos R T hMR hSR hT P D hP
  refine ⟨z, pos, P, ?_, fun K _ _ => ⟨?_, ?_, ?_⟩⟩
  · intro hP0
    have hmem : Φ ∈ FramedDeformation.ZAtSt.LLs ℚ N₀ q := by
      simp only [FramedDeformation.ZAtSt.LLs, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, hΦ, sub_self]
    have := hPK ℚ Φ hmem
    rw [hP0, map_zero] at this
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    exact hdisc ((mul_eq_zero.1 this.symm).resolve_left hD')
  · intro u
    obtain ⟨h1, h2⟩ := mulVec_eq_zero_and_coord_eq N₀ q pos R hMR hSR K u
    refine ⟨Matrix.of fun i j => (R.map (Rat.castHom K) *ᵥ u) (i, j), ?_, fun k => h2 k⟩
    rw [mem_tameRelationSpace_iff_mulVec_eq_zero]
    exact h1
  · have hK : (Rat.castHom K).mapMatrix Φ * (1 + FramedDeformation.ZAtSt.iM K N₀) =
        (1 + FramedDeformation.ZAtSt.iM K N₀) ^ q * (Rat.castHom K).mapMatrix Φ := by
      rw [← iM_map, ← map_one (Rat.castHom K).mapMatrix, ← map_add, ← map_pow, ← map_mul, ← map_mul, hΦ]
    have hdK : IsUnit ((Rat.castHom K).mapMatrix Φ).det := by
      rw [← RingHom.map_det, isUnit_iff_ne_zero]
      exact (map_ne_zero _).2 hdet
    exact FramedDeformation.LinearisedKernelFinrank.finrank_tameRelationKer_eq K q (FramedDeformation.ZAtSt.iM K N₀) _ hdK hK
  · intro X hX h0
    rw [hPK K X hX, h0, mul_zero]

end FramedDeformation.TangentCoordinates

theorem FramedDeformation.ZAtSt.coord_holds (hR : FramedDeformation.IwahoriSelfPatching.T.RegEx) : FramedDeformation.ZAtSt.Coord := FramedDeformation.TangentCoordinates.coord_holds hR

end
end
section

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace FramedDeformation.IwahoriSelfPatching

theorem minRel_holds : FramedDeformation.IwahoriSelfPatching.T.MinRel := FramedDeformation.DerivationMinimalRelation.minRel

theorem algTan_holds (hJ : FramedDeformation.IwahoriSelfPatching.T.NilpotentRationalJordanForm) (hR : FramedDeformation.IwahoriSelfPatching.T.RegEx) (hM : FramedDeformation.IwahoriSelfPatching.T.MinRel) : FramedDeformation.IwahoriSelfPatching.T.AlgTan :=
  FramedDeformation.ZAtAs.algTan_of (FramedDeformation.ZAtSt.clear_holds hJ) (FramedDeformation.ZAtSt.coord_holds hR) FramedDeformation.ZAtSt.discConj_holds
    FramedDeformation.ZAtSt.discMap_holds FramedDeformation.ZAtSt.adRank_holds hM

end FramedDeformation.IwahoriSelfPatching

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation.EndomorphismDenseSet FramedDeformation.HeckeGeneratorFamilies

noncomputable section
namespace FramedDeformation.IwahoriGaloisRepresentation
variable {l : ℕ} [Fact l.Prime]

def renameInlPi (E : Cf l) (q m : ℕ) (I : ℕ → Type) :
    (∀ n, NormFunctor.PPa E q m (I n)) →+* ∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1)) :=
  RingHom.pi fun n => (rename (Sum.map Sum.inl id :
    I n ⊕ (Fin q × Fin m) → (I n ⊕ Fin (m + 1)) ⊕ (Fin q × Fin m))).toRingHom.comp (Pi.evalRingHom _ n)

theorem renameInlPi_apply (E : Cf l) (q m : ℕ) (I : ℕ → Type) (f : ∀ n, NormFunctor.PPa E q m (I n)) (n : ℕ) :
    renameInlPi E q m I f n = rename (Sum.map Sum.inl id) (f n) := rfl

theorem renameInlPi_powerSeriesMap (E : Cf l) (q m : ℕ) (I : ℕ → Type) (a : PS E (q * 1)) :
    renameInlPi E q m I (NormFunctor.constantPolyPiHom E q m I a) = NormFunctor.constantPolyPiHom E q m (fun n => I n ⊕ Fin (m + 1)) a := by
  funext n
  rw [renameInlPi_apply]
  simp [NormFunctor.constantPolyPiHom]

theorem rhoR_gnr_eq_heckeGeneratorFamily (E : Cf l) (q m : ℕ) (I : ℕ → Type) (c : (∀ n, I n) ⊕ (Fin q × Fin m)) :
    renameInlPi E q m I (variableGenerators E q m I c) = heckeGeneratorFamily E q m I (Sum.inl c) := by
  rcases c with i | s <;> funext n <;> rw [renameInlPi_apply] <;> simp [variableGenerators, heckeGeneratorFamily]

theorem ext_gen {A₀ A₁ P K : Type} [CommRing A₀] [CommRing A₁] [CommRing P] [Field K] [IsAlgClosed K]
    (ρ : A₀ →+* A₁) (σ₀ : P →+* A₀) (𝔓 : Ideal A₁) (hfin : ((Ideal.Quotient.mk 𝔓).comp (ρ.comp σ₀)).Finite)
    (z : A₀ →+* K) (hz : 𝔓.comap ρ ≤ RingHom.ker z) :
    ∃ z' : A₁ →+* K, 𝔓 ≤ RingHom.ker z' ∧ ∀ f, z' (ρ f) = z f := by
  let ρb : A₀ ⧸ 𝔓.comap ρ →+* A₁ ⧸ 𝔓 := Ideal.quotientMap 𝔓 ρ le_rfl
  let _ : Algebra (A₀ ⧸ 𝔓.comap ρ) (A₁ ⧸ 𝔓) := ρb.toAlgebra
  have hinj : Function.Injective (algebraMap (A₀ ⧸ 𝔓.comap ρ) (A₁ ⧸ 𝔓)) := Ideal.quotientMap_injective
  have e : (Ideal.Quotient.mk 𝔓).comp (ρ.comp σ₀) = ρb.comp ((Ideal.Quotient.mk (𝔓.comap ρ)).comp σ₀) := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, ρb, Ideal.quotientMap_mk]
  have h1 := hfin.to_isIntegral
  rw [e] at h1
  have : Algebra.IsIntegral (A₀ ⧸ 𝔓.comap ρ) (A₁ ⧸ 𝔓) := ⟨RingHom.IsIntegral.tower_top _ _ h1⟩
  let zb := Ideal.Quotient.lift (𝔓.comap ρ) z fun a ha => RingHom.mem_ker.mp (hz ha)
  obtain ⟨ψ, hψ⟩ := FramedDeformation.IntegralHomExtension.extInt hinj zb
  refine ⟨ψ.comp (Ideal.Quotient.mk 𝔓), fun f hf => ?_, fun f => ?_⟩
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  · have h2 := congrArg (fun h => h (Ideal.Quotient.mk (𝔓.comap ρ) f)) hψ
    simpa [ρb, zb, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk] using h2

theorem tor_res {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} {C : LocalRepCondition l m} {q : ℕ} {Q : ℕ → TaylorWilesPrimes q} {I : ℕ → Type}
    {φ : ∀ n, I n → G} (H : ∀ n, FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (I n) (φ n))
    (act : ∀ n, NormFunctor.TTa E q m (I n ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) (H n).M)
    (hext : ∀ n p, act n (rename (Sum.map Sum.inl id) p) = (H n).act p) (U : Ultrafilter ℕ) (b : ℕ → ℕ)
    (z' : (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) →+* Ql l)
    (h : NormFunctor.TorPtA U (fun n => JdU (act n) (b n)) z') :
    NormFunctor.TorPtA U (fun n => PowDivisibleActionIdeal (H n) (b n)) (z'.comp (renameInlPi E q m I)) := by
  obtain ⟨E', hE, z'', t, hfd, hz, hs, hk⟩ := h
  refine ⟨E', hE, z''.comp (renameInlPi E q m I), t, hfd, fun f => hz _, fun s => ?_, fun k => ?_⟩
  · have e : renameInlPi E q m I (fun _ => X (Sum.inr s)) = fun _ => X (Sum.inr s) := by
      funext n
      rw [renameInlPi_apply]
      simp
    rw [RingHom.comp_apply, e]
    exact hs s
  · obtain ⟨S, hS, x, hx, hi⟩ := hk k
    refine ⟨S, hS, fun n hn => (x n hn).comp (rename (Sum.map Sum.inl id)).toRingHom,
      fun n hn => ⟨?_, fun o => ?_, fun s => ?_, fun s => ?_⟩, fun i => ?_⟩
    · intro f hf
      rw [RingHom.mem_ker, RingHom.comp_apply]
      apply (hx n hn).1
      intro v
      obtain ⟨v', hv'⟩ := hf v
      refine ⟨v', ?_⟩
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hext]
      exact hv'
    · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
      exact (hx n hn).2.1 o
    · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, RingHom.comp_apply, renameInlPi_powerSeriesMap]
      exact (hx n hn).2.2.1 s
    · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      exact (hx n hn).2.2.2 s
    · have e : renameInlPi E q m I (fun n => X (Sum.inl (i n))) = fun n => X (Sum.inl (Sum.inl (i n))) :=
        rhoR_gnr_eq_heckeGeneratorFamily E q m I (Sum.inl i)
      refine (hi fun n => Sum.inl (i n)).mono fun n hn hS' => ?_
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, RingHom.comp_apply, e]
      exact hn hS'

theorem galoisRepExtendedIndex_holds : GaloisRepExtendedIndex := by
  intro l _ E m D C q Q δ I I₀ inj φ₀ H act U b 𝔓 B σB g z₀ hfd hOk polarization_condition hpa hInv hLim hV hQ hδ hδb hG hL hC hφ hinj
    hext hU hb hbn hfin htor hz₀σ hlimI hlimS hpts
  have e : (renameInlPi E q m I).comp (NormFunctor.constantPolyPiHom E q m I) = NormFunctor.constantPolyPiHom E q m (fun n => I n ⊕ Fin (m + 1)) :=
    RingHom.ext (renameInlPi_powerSeriesMap E q m I)
  have hfin' := hfin
  rw [← e] at hfin'
  exact FramedDeformation.EndomorphismDenseSet.nearbyPointsGalois_holds₂ l E m D C q Q δ I I₀ inj φ₀ H U b (𝔓.comap (renameInlPi E q m I)) B σB g z₀ hOk polarization_condition hpa
    hInv hLim hV hQ hδ hδb hG hL hC hφ hinj hU hb hbn
    (fun z hz h𝔓 => by
      obtain ⟨z', hz'P, hz'ρ⟩ := ext_gen (renameInlPi E q m I) (NormFunctor.constantPolyPiHom E q m I) 𝔓 hfin' z h𝔓
      have e : z'.comp (renameInlPi E q m I) = z := RingHom.ext hz'ρ
      rw [← e]
      exact tor_res H act hext U b z' (htor z' (fun o => by rw [← renameInlPi_powerSeriesMap, hz'ρ]; exact hz o) hz'P))
    hz₀σ hlimI hlimS
    (fun zB => by
      obtain ⟨w, hw, hwσ, hwg⟩ := hpts zB
      exact ⟨w.comp (renameInlPi E q m I), fun f hf => RingHom.mem_ker.mpr (RingHom.mem_ker.mp (hw hf)),
        fun a => by rw [RingHom.comp_apply, renameInlPi_powerSeriesMap]; exact hwσ a,
        fun c => by rw [RingHom.comp_apply, rhoR_gnr_eq_heckeGeneratorFamily]; exact hwg c⟩)

end FramedDeformation.IwahoriGaloisRepresentation

end
end
