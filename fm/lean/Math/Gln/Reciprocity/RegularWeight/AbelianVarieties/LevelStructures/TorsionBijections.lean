import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.SpecialisationMaps
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.AmbientScheme
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
section
open IwahoriModel (Rank)
variable [Rank]
open IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace TorsionBijectionIntegral
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

theorem mem_max (hd : IwahoriModel.DegOne u l) (x : u.adicCompletionIntegers E)
    (hx : Valued.v (x : DefiniteUnitaryGroup.Ew E u) ≤ WithZero.exp (-1 : ℤ)) : x ∈ maximalIdeal (u.adicCompletionIntegers E) := by
  rw [(IwahoriModel.DegreeOnePlaceValuation.lam_irr hd).maximalIdeal_eq, Ideal.mem_span_singleton']
  have hl : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := IwahoriModel.DegreeOnePlaceValuation.l_ne hd
  have hm : Valued.v ((x : DefiniteUnitaryGroup.Ew E u) * (l : DefiniteUnitaryGroup.Ew E u)⁻¹) ≤ 1 := by
    rw [map_mul, map_inv₀, hd.2]
    calc Valued.v (x : DefiniteUnitaryGroup.Ew E u) * (WithZero.exp (-1 : ℤ))⁻¹ ≤ WithZero.exp (-1 : ℤ) * (WithZero.exp (-1 : ℤ))⁻¹ :=
          by gcongr
      _ = 1 := mul_inv_cancel₀ (by simp)
  refine ⟨⟨(x : DefiniteUnitaryGroup.Ew E u) * (l : DefiniteUnitaryGroup.Ew E u)⁻¹, hm⟩, Subtype.ext ?_⟩
  show (x : DefiniteUnitaryGroup.Ew E u) * (l : DefiniteUnitaryGroup.Ew E u)⁻¹ * ((IwahoriModel.DegreeOnePlaceValuation.primeUniformiser hd : u.adicCompletionIntegers E) : DefiniteUnitaryGroup.Ew E u) = x
  rw [IwahoriModel.DegreeOnePlaceValuation.lam_coe hd, mul_assoc, inv_mul_cancel₀ hl, mul_one]

variable {A : Type} [AddCommGroup A]

theorem sum_single (M : ℕ) (n : Fin (2 * Rank.r) → ℕ) :
    ((l : DefiniteUnitaryGroup.Ew E u) ^ M)⁻¹ • (fun j => (n j : DefiniteUnitaryGroup.Ew E u)) =
      ∑ j, n j • (((l : DefiniteUnitaryGroup.Ew E u) ^ M)⁻¹ • (Pi.single j 1 : IwahoriModel.VLf u)) := by
  classical
  funext i
  simp [Finset.sum_apply, Pi.single_apply, nsmul_eq_mul]

theorem mulVec_nat (W : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) (n : Fin (2 * Rank.r) → ℕ) :
    W *ᵥ (fun j => (n j : DefiniteUnitaryGroup.Ew E u)) = ∑ j, n j • (fun i => W i j) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, nsmul_eq_mul, mul_comm]

theorem mat_of (hd : IwahoriModel.DegOne u l) (hp : l.Prime) (f g : IwahoriModel.VLf u →+ A)
    (hf : ∀ y, IwahoriModel.IsIntegralLocalVector y → f y = 0) (hg0 : ∀ y, IwahoriModel.IsIntegralLocalVector y → g y = 0) (hg : ∀ y, g y = 0 → IwahoriModel.IsIntegralLocalVector y)
    (hfg : ∀ y, ∃ x, g x = f y) (M : ℕ) :
    ∃ B : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u), (∀ i j, Valued.v (B i j) ≤ 1) ∧
      ∀ y, IwahoriModel.IsIntegralLocalVector ((l ^ M : ℕ) • y) → g (B *ᵥ y) = f y := by
  classical
  have hπ0 : ((l : DefiniteUnitaryGroup.Ew E u) ^ M) ≠ 0 := pow_ne_zero _ (IwahoriModel.DegreeOnePlaceValuation.l_ne hd)
  choose w hw using fun j : Fin (2 * Rank.r) => hfg (((l : DefiniteUnitaryGroup.Ew E u) ^ M)⁻¹ • (Pi.single j 1 : IwahoriModel.VLf u))
  let W : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u) := Matrix.of fun i j => w j i
  have hcol : ∀ j, IwahoriModel.IsIntegralLocalVector ((l ^ M : ℕ) • w j) := fun j => hg _ (by
    rw [map_nsmul, hw, ← map_nsmul, IwahoriModel.ReductionSubspaceTransport.pow_inv_smul hd M]
    exact hf _ (fun i => by
      rw [Pi.single_apply]; split_ifs <;> simp))
  have hB : ∀ i j, Valued.v ((((l : DefiniteUnitaryGroup.Ew E u) ^ M) • W) i j) ≤ 1 := fun i j => by
    have := hcol j i
    simpa [W, nsmul_eq_mul] using this
  refine ⟨((l : DefiniteUnitaryGroup.Ew E u) ^ M) • W, hB, fun y hy => ?_⟩
  choose n c hc using fun j => IwahoriModel.DegreeOnePlaceValuation.approx hd hp ⟨((l ^ M : ℕ) • y) j, hy j⟩ M
  have hY : ∀ j, (l : DefiniteUnitaryGroup.Ew E u) ^ M * y j = (n j : DefiniteUnitaryGroup.Ew E u) + (l : DefiniteUnitaryGroup.Ew E u) ^ M * (c j : DefiniteUnitaryGroup.Ew E u) := fun j => by
    have := congrArg (fun x : u.adicCompletionIntegers E => (x : DefiniteUnitaryGroup.Ew E u)) (hc j)
    simpa [nsmul_eq_mul] using this
  have hinv : ((l : DefiniteUnitaryGroup.Ew E u) ^ M)⁻¹ * (l : DefiniteUnitaryGroup.Ew E u) ^ M = 1 := inv_mul_cancel₀ hπ0
  have e1 : y - ((l : DefiniteUnitaryGroup.Ew E u) ^ M)⁻¹ • (fun j => (n j : DefiniteUnitaryGroup.Ew E u)) = fun j => (c j : DefiniteUnitaryGroup.Ew E u) := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination ((l : DefiniteUnitaryGroup.Ew E u) ^ M)⁻¹ * hY i + ((c i : DefiniteUnitaryGroup.Ew E u) - y i) * hinv
  have f1 : f y = f (((l : DefiniteUnitaryGroup.Ew E u) ^ M)⁻¹ • (fun j => (n j : DefiniteUnitaryGroup.Ew E u))) := by
    have h0 := hf (y - ((l : DefiniteUnitaryGroup.Ew E u) ^ M)⁻¹ • (fun j => (n j : DefiniteUnitaryGroup.Ew E u))) (by rw [e1]; exact fun i => (c i).2)
    rw [map_sub] at h0
    exact sub_eq_zero.1 h0
  have e2 : (((l : DefiniteUnitaryGroup.Ew E u) ^ M) • W) *ᵥ y = W *ᵥ (fun j => (n j : DefiniteUnitaryGroup.Ew E u)) +
      (((l : DefiniteUnitaryGroup.Ew E u) ^ M) • W) *ᵥ (fun j => (c j : DefiniteUnitaryGroup.Ew E u)) := by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    congr 1
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact hY i
  have g1 : g ((((l : DefiniteUnitaryGroup.Ew E u) ^ M) • W) *ᵥ (fun j => (c j : DefiniteUnitaryGroup.Ew E u))) = 0 :=
    hg0 _ (IwahoriModel.AdaptedIntegralMatrices.int_mulVec hB (fun i => (c i).2))
  rw [e2, map_add, g1, add_zero, f1, mulVec_nat, sum_single, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul, map_nsmul, ← hw j]
  rfl

theorem core (hd : IwahoriModel.DegOne u l) (hp : l.Prime) (f g : IwahoriModel.VLf u →+ A)
    (hf : ∀ y, f y = 0 ↔ IwahoriModel.IsIntegralLocalVector y) (hg : ∀ y, g y = 0 ↔ IwahoriModel.IsIntegralLocalVector y)
    (hfg : ∀ y, ∃ x, g x = f y) (hgf : ∀ x, ∃ y, f y = g x) (M : ℕ) :
    ∃ k ∈ IwahoriModel.KLf u, ∀ y, IwahoriModel.IsIntegralLocalVector ((l ^ M : ℕ) • y) → g (k.val *ᵥ y) = f y := by
  classical
  obtain ⟨B, hB, hBy⟩ := mat_of hd hp f g (fun y h => (hf y).2 h) (fun y h => (hg y).2 h) (fun y h => (hg y).1 h)
    hfg (M + 1)
  obtain ⟨C, hC, hCy⟩ := mat_of hd hp g f (fun y h => (hg y).2 h) (fun y h => (hf y).2 h) (fun y h => (hf y).1 h)
    hgf (M + 1)
  have hMM : ∀ y : IwahoriModel.VLf u, IwahoriModel.IsIntegralLocalVector ((l ^ M : ℕ) • y) → IwahoriModel.IsIntegralLocalVector ((l ^ (M + 1) : ℕ) • y) := fun y hy => by
    have e : (l ^ (M + 1) : ℕ) • y = l • ((l ^ M : ℕ) • y) := by rw [pow_succ' l M, mul_smul]
    rw [e]
    exact IwahoriModel.DegreeOnePlaceValuation.isIntegralLocalVector_nsmul hy l
  have key : ∀ y : IwahoriModel.VLf u, IwahoriModel.IsIntegralLocalVector ((l ^ (M + 1) : ℕ) • y) → IwahoriModel.IsIntegralLocalVector ((B * C) *ᵥ y - y) := fun y hy => by
    have h1 : IwahoriModel.IsIntegralLocalVector ((l ^ (M + 1) : ℕ) • (C *ᵥ y)) := by
      rw [← Matrix.mulVec_smul]; exact IwahoriModel.AdaptedIntegralMatrices.int_mulVec hC hy
    have h2 : g ((B * C) *ᵥ y - y) = 0 := by
      rw [map_sub, ← Matrix.mulVec_mulVec, hBy _ h1, hCy _ hy, sub_self]
    exact (hg _).1 h2
  have hl : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := IwahoriModel.DegreeOnePlaceValuation.l_ne hd
  have hsm : ∀ i j, Valued.v ((B * C) i j - (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) i j) ≤
      WithZero.exp (-1 : ℤ) := fun i j => by
    have hy : IwahoriModel.IsIntegralLocalVector ((l ^ (M + 1) : ℕ) • ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ • (Pi.single j 1 : IwahoriModel.VLf u))) := fun i' => by
      rw [Pi.smul_apply, Pi.smul_apply, Pi.single_apply, nsmul_eq_mul, smul_eq_mul]
      split_ifs
      · rw [mul_one, Nat.cast_pow, pow_succ (l : DefiniteUnitaryGroup.Ew E u) M, mul_assoc, mul_inv_cancel₀ hl, mul_one]
        exact (map_pow _ _ _).trans_le (pow_le_one' (IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat l) _)
      · simp
    have h := key _ hy i
    have e : ((B * C) *ᵥ ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ • (Pi.single j 1 : IwahoriModel.VLf u)) -
        (l : DefiniteUnitaryGroup.Ew E u)⁻¹ • (Pi.single j 1 : IwahoriModel.VLf u)) i =
        (l : DefiniteUnitaryGroup.Ew E u)⁻¹ * ((B * C) i j - (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) i j) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.single_apply, Matrix.one_apply]
      split_ifs <;> ring
    rw [e] at h
    have : (B * C) i j - (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) i j =
        (l : DefiniteUnitaryGroup.Ew E u) * ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ * ((B * C) i j - (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) i j)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hl, one_mul]
    rw [this, map_mul, hd.2]
    calc WithZero.exp (-1 : ℤ) * Valued.v _ ≤ WithZero.exp (-1 : ℤ) * 1 := by gcongr
      _ = _ := mul_one _
  let Ao : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (u.adicCompletionIntegers E) := Matrix.of fun i j => ⟨B i j, hB i j⟩
  let Co : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (u.adicCompletionIntegers E) := Matrix.of fun i j => ⟨C i j, hC i j⟩
  have hA : (UnitarySimilitudeShimura.CC.co u).mapMatrix Ao = B := by ext i j; rfl
  have hCo : (UnitarySimilitudeShimura.CC.co u).mapMatrix Co = C := by ext i j; rfl
  have hAC : ∀ i j, (((Ao * Co) i j : u.adicCompletionIntegers E) : DefiniteUnitaryGroup.Ew E u) = (B * C) i j := fun i j => by
    have := congrFun (congrFun (RingHom.map_mul (UnitarySimilitudeShimura.CC.co u).mapMatrix Ao Co) i) j
    rw [hA, hCo] at this
    exact this
  have hres : (residue (u.adicCompletionIntegers E)).mapMatrix (Ao * Co) = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    have hm := mem_max hd ((Ao * Co) i j - (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (u.adicCompletionIntegers E)) i j) (by
      have : (((Ao * Co) i j - (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (u.adicCompletionIntegers E)) i j :
          u.adicCompletionIntegers E) : DefiniteUnitaryGroup.Ew E u) =
          (B * C) i j - (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) i j := by
        show ((Ao * Co) i j : DefiniteUnitaryGroup.Ew E u) - _ = _
        rw [hAC, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
      rw [this]; exact hsm i j)
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hm
    rw [hm, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have hunit : IsUnit Ao.det := by
    have h1 : residue _ (Ao.det * Co.det) = 1 := by
      rw [← Matrix.det_mul, RingHom.map_det, hres, Matrix.det_one]
    have h2 : residue _ Ao.det ≠ 0 := fun h => by rw [map_mul, h, zero_mul] at h1; exact zero_ne_one h1
    exact (residue_ne_zero_iff_isUnit _).1 h2
  obtain ⟨a, ha1, ha2⟩ := UnitarySimilitudeShimura.CC.gl_of Ao hunit
  refine ⟨a, UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun i j => ?_, fun i j => ?_⟩, fun y hy => ?_⟩
  · rw [ha1, RingHom.mapMatrix_apply, Matrix.map_apply]; exact UnitarySimilitudeShimura.CC.int_co _
  · rw [ha2, RingHom.mapMatrix_apply, Matrix.map_apply]; exact UnitarySimilitudeShimura.CC.int_co _
  · rw [ha1, hA]; exact hBy y (hMM y hy)

theorem integral_pow_smul_of_integral_smul (hd : IwahoriModel.DegOne u l) (hp : l.Prime) {N : ℕ} (hN : 0 < N) {y : IwahoriModel.VLf u} (hy : IwahoriModel.IsIntegralLocalVector (N • y)) :
    IwahoriModel.IsIntegralLocalVector ((l ^ N : ℕ) • y) := fun i => by
  have hle : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ N) ≤ Valued.v ((N : DefiniteUnitaryGroup.Ew E u)) := by
    by_contra h
    rw [not_le] at h
    rw [IwahoriModel.DegreeOnePlaceValuation.v_pow_l hd] at h
    have h1 : Valued.v (((N : ℤ) : DefiniteUnitaryGroup.Ew E u)) ≤ WithZero.exp (-(N : ℤ)) := by
      rw [Int.cast_natCast]; exact h.le
    have h2 := IwahoriModel.DiagonalLatticeDivisibility.int_dvd hd hp N (N : ℤ) h1
    have h3 : (l ^ N : ℕ) ∣ N := by exact_mod_cast h2
    have h4 := Nat.le_of_dvd hN h3
    have h5 : N < l ^ N := Nat.lt_pow_self hp.one_lt
    omega
  have hyi := hy i
  rw [Pi.smul_apply, nsmul_eq_mul, map_mul] at hyi
  rw [Pi.smul_apply, nsmul_eq_mul, map_mul, Nat.cast_pow]
  calc Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ N) * Valued.v (y i) ≤ Valued.v ((N : DefiniteUnitaryGroup.Ew E u)) * Valued.v (y i) := by gcongr
    _ ≤ 1 := hyi

end TorsionBijectionIntegral
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace TorsionMarkingLocal
open TorsionBijectionTransport

section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : IwahoriModel.SplitPlaceIdempotents O W) {g : ℕ} {Ω Ω' : Type} [Field Ω] [Field Ω']

def IsTors {X : AbS Ω g} (x : X.P Ω) : Prop := ∃ n : ℕ, 0 < n ∧ n • x = 0

theorem tor_nsmul {X : AbS Ω g} {x : X.P Ω} (h : IsTors x) (m : ℕ) : IsTors (m • x) := by
  obtain ⟨n, hn, hx⟩ := h
  exact ⟨n, hn, by rw [smul_comm, hx, smul_zero]⟩

theorem tor_act {X : AbS Ω g} {i : O →+* End X} {x : X.P Ω} (h : IsTors x) (b : O) : IsTors (orderActionOnPoints i b x) := by
  obtain ⟨n, hn, hx⟩ := h
  exact ⟨n, hn, by simp only [orderActionOnPoints]; rw [← map_nsmul, hx, map_zero]⟩

theorem primary_map_of_primary {X : IwahoriModel.AbelianSchemeWithAction O Ω g} {Y : IwahoriModel.AbelianSchemeWithAction O Ω' g} {w : W} (F : X.X.P Ω → Y.X.P Ω') (hF0 : F 0 = 0)
    (hFn : ∀ (m : ℕ) x, IsTors x → F (m • x) = m • F x)
    (hFa : ∀ b x, IsTors x → F (orderActionOnPoints X.i b x) = orderActionOnPoints Y.i b (F x))
    {x : X.X.P Ω} (hx : L.IsPrimaryPoint X w x) : L.IsPrimaryPoint Y w (F x) := by
  obtain ⟨n, h1, h2⟩ := hx
  have ht : IsTors x := ⟨L.l ^ n, pow_pos L.prime.pos n, h1⟩
  exact ⟨n, by rw [← hFn _ _ ht, h1, hF0], by rw [← hFa _ _ ht, h2, hF0]⟩

theorem primary_of_primary_map {X : IwahoriModel.AbelianSchemeWithAction O Ω g} {Y : IwahoriModel.AbelianSchemeWithAction O Ω' g} {w : W} (F : X.X.P Ω → Y.X.P Ω')
    (hFn : ∀ (m : ℕ) x, IsTors x → F (m • x) = m • F x)
    (hFa : ∀ b x, IsTors x → F (orderActionOnPoints X.i b x) = orderActionOnPoints Y.i b (F x))
    (hinj : ∀ x, IsTors x → F x = 0 → x = 0)
    {x : X.X.P Ω} (ht : IsTors x) (h : L.IsPrimaryPoint Y w (F x)) : L.IsPrimaryPoint X w x := by
  obtain ⟨n, h1, h2⟩ := h
  exact ⟨n, hinj _ (tor_nsmul ht _) (by rw [hFn _ _ ht, h1]), hinj _ (tor_act ht _) (by rw [hFa _ _ ht, h2])⟩

end

variable {c : AllPlacesAboveLSetting} {I : Type} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] {s₁ : c.O₀ →+* Ω₁} {s₂ : c.O₀ →+* Ω₂}
  {u₁ : NaiveModuliObject c.i Ω₁} {u₂ : NaiveModuliObject c.i Ω₂} {u₁' : I → AbS Ω₁ c.D.g} {u₂' : I → AbS Ω₂ c.D.g}
  {Φ₁ : ∀ i, Hom u₁.X (u₁' i)} {Φ₂ : ∀ i, Hom u₂.X (u₂' i)} {N : ℕ} {β : u₁.X.P Ω₁ → u₂.X.P Ω₂}

theorem torsionBijection_zero (hb : IsTorsionKernelBijection Φ₁ Φ₂ N β) : β 0 = 0 := by
  have h := hb.add 1 0 0 one_pos (smul_zero _) (smul_zero _)
  rw [add_zero] at h
  calc β 0 = β 0 + β 0 - β 0 := by abel
    _ = 0 := by rw [← h, sub_self]

theorem torsionBijection_nsmul (hb : IsTorsionKernelBijection Φ₁ Φ₂ N β) (m : ℕ) (z : u₁.X.P Ω₁) (ht : IsTors z) : β (m • z) = m • β z := by
  obtain ⟨n, hn, hz⟩ := ht
  induction m with
  | zero => simp [torsionBijection_zero hb]
  | succ m ih => rw [succ_nsmul, hb.add n _ _ hn (by rw [smul_comm, hz, smul_zero]) hz, ih, succ_nsmul]

theorem torsionBijection_eq_zero (hb : IsTorsionKernelBijection Φ₁ Φ₂ N β) (z : u₁.X.P Ω₁) (ht : IsTors z) (h : β z = 0) : z = 0 := by
  obtain ⟨n, hn, hz⟩ := ht
  exact hb.inj n z hn hz h


section
variable {Ω : Type} [Field Ω] {s : c.O₀ →+* Ω} {u : NaiveModuliObject c.i Ω}

theorem tor_eta (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom p.X u.X) (a : c.ι) (y : IwahoriModel.VLf (c.v a)) :
    IsTors (Hom.app θ _ (p.μ.η ((c.lw a).ι₁ y))) := by
  obtain ⟨n, hn, h⟩ := IwahoriModel.DivisibilityDegreeOnPoints.exists_nsmul_eq_zero_of_primaryTorsion p (IwahoriModel.DivisibilityDegreeOnPoints.primaryTorsion_eta_iota_one (c.lw a) p y)
  exact ⟨n, hn, by rw [← map_nsmul, h, map_zero]⟩

def gRead (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom p.X u.X) (a : c.ι) : IwahoriModel.VLf (c.v a) →+ u.X.P Ω :=
  (Hom.app θ _).comp (p.μ.η.comp (c.lw a).ι₁)

theorem gRead_apply (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom p.X u.X) (a : c.ι) (y : IwahoriModel.VLf (c.v a)) :
    gRead p θ a y = Hom.app θ _ (p.μ.η ((c.lw a).ι₁ y)) := rfl

theorem th_inj (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom p.X u.X) (hp : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u θ) {x : p.X.P Ω}
    (h : Hom.app θ _ x = 0) : x = 0 := by
  have : IsIso (Hom.m θ) := hp.1
  exact _root_.UnitaryShimuraModels.Lvc.app_inj θ _ (h.trans (map_zero _).symm)

theorem gRead_zero (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom p.X u.X) (hp : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u θ) (a : c.ι)
    (y : IwahoriModel.VLf (c.v a)) : gRead p θ a y = 0 ↔ IwahoriModel.IsIntegralLocalVector y := by
  rw [gRead_apply, ← IwahoriModel.DivisibilityDegreeOnPoints.eta_one (c.lw a) p y]
  exact ⟨th_inj p θ hp, fun h => by rw [h, map_zero]⟩

abbrev objectWithAction (u : NaiveModuliObject c.i Ω) : IwahoriModel.AbelianSchemeWithAction c.D.O Ω c.D.g := ⟨u.X, u.ι⟩

theorem levelPoint_primary (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom p.X u.X) (hp : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u θ) (a : c.ι)
    (y : IwahoriModel.VLf (c.v a)) : c.L.IsPrimaryPoint (objectWithAction u) (c.w a) (gRead p θ a y) := by
  have h1 : c.L.IsPrimaryPoint p.toPObj.ob (c.w a) (p.μ.η ((c.lw a).ι₁ y)) := IwahoriModel.DivisibilityDegreeOnPoints.primaryTorsion_eta_iota_one (c.lw a) p y
  have h2 : ∀ b (x : p.X.P Ω), Hom.app θ _ (orderActionOnPoints p.i b x) = orderActionOnPoints u.ι b (Hom.app θ _ x) := fun b x =>
    IwahoriModel.KernelSplittingProjector.app_act (X := p.toPObj.ob) (Y := objectWithAction u) hp.2.1 b x
  exact primary_map_of_primary c.L (X := p.toPObj.ob) (Y := objectWithAction u) (Hom.app θ _) (map_zero _) (fun m x _ => map_nsmul _ _ _)
    (fun b x _ => h2 b x) h1

theorem gRead_char (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom p.X u.X) (hp : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u θ) (a : c.ι)
    (x : u.X.P Ω) (ht : IsTors x) (h : c.L.IsPrimaryPoint (objectWithAction u) (c.w a) x) : ∃ y, gRead p θ a y = x := by
  have : IsIso (Hom.m θ) := hp.1
  obtain ⟨x', rfl⟩ := _root_.UnitaryShimuraModels.Lvc.app_surj θ _ x
  have ht' : IsTors x' := by
    obtain ⟨n, hn, hx⟩ := ht
    exact ⟨n, hn, th_inj p θ hp (by rw [map_nsmul, hx])⟩
  have h2 : ∀ b (x : p.X.P Ω), Hom.app θ _ (orderActionOnPoints p.i b x) = orderActionOnPoints u.ι b (Hom.app θ _ x) := fun b x =>
    IwahoriModel.KernelSplittingProjector.app_act (X := p.toPObj.ob) (Y := objectWithAction u) hp.2.1 b x
  have hx' : c.L.IsPrimaryPoint p.toPObj.ob (c.w a) x' :=
    primary_of_primary_map c.L (X := p.toPObj.ob) (Y := objectWithAction u) (Hom.app θ _) (fun m x _ => map_nsmul _ _ _)
      (fun b x _ => h2 b x) (fun x _ h => th_inj p θ hp h) ht' h
  obtain ⟨y, rfl⟩ := IwahoriModel.DivisibilityDegreeOnPoints.char_one (c.lw a) p hx'
  exact ⟨y, rfl⟩

end

def fRead (hb : IsTorsionKernelBijection Φ₁ Φ₂ N β) (p : InfiniteLevelPoint c.D (s₁.comp c.s₀)) (θ₁ : Hom p.X u₁.X) (a : c.ι) :
    IwahoriModel.VLf (c.v a) →+ u₂.X.P Ω₂ where
  toFun y := β (gRead p θ₁ a y)
  map_zero' := by rw [map_zero, torsionBijection_zero hb]
  map_add' y y' := by
    obtain ⟨n, hn, h⟩ := tor_eta p θ₁ a y
    obtain ⟨n', hn', h'⟩ := tor_eta p θ₁ a y'
    rw [map_add]
    exact hb.add (n * n') _ _ (Nat.mul_pos hn hn') (by rw [mul_comm n n', mul_smul, gRead_apply, h, smul_zero])
      (by rw [mul_smul, gRead_apply, h', smul_zero])

theorem fRead_apply (hb : IsTorsionKernelBijection Φ₁ Φ₂ N β) (p : InfiniteLevelPoint c.D (s₁.comp c.s₀)) (θ₁ : Hom p.X u₁.X) (a : c.ι) (y : IwahoriModel.VLf (c.v a)) :
    fRead hb p θ₁ a y = β (Hom.app θ₁ _ (p.μ.η ((c.lw a).ι₁ y))) := rfl

theorem loc_k (hb : IsTorsionKernelBijection Φ₁ Φ₂ N β) (p : InfiniteLevelPoint c.D (s₁.comp c.s₀)) (θ₁ : Hom p.X u₁.X) (q : InfiniteLevelPoint c.D (s₂.comp c.s₀))
    (θ : Hom q.X u₂.X) (hp : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u₁ θ₁) (hq : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i q u₂ θ) (a : c.ι) (M : ℕ) :
    ∃ k ∈ IwahoriModel.KLf (c.v a), ∀ y, IwahoriModel.IsIntegralLocalVector ((c.L.l ^ M : ℕ) • y) → gRead q θ a (k.val *ᵥ y) = fRead hb p θ₁ a y := by
  have hβn : ∀ (m : ℕ) z, IsTors z → β (m • z) = m • β z := fun m z ht => torsionBijection_nsmul hb m z ht
  have hβa : ∀ b z, IsTors z → β (orderActionOnPoints u₁.ι b z) = orderActionOnPoints u₂.ι b (β z) := fun b z ⟨n, hn, hz⟩ => hb.lin b n z hn hz
  have hβi : ∀ z, IsTors z → β z = 0 → z = 0 := fun z ht h => torsionBijection_eq_zero hb z ht h
  refine TorsionBijectionIntegral.core (c.lw a).deg c.L.prime (fRead hb p θ₁ a) (gRead q θ a) (fun y => ?_) (gRead_zero q θ hq a)
    (fun y => ?_) (fun x => ?_) M
  · show β (gRead p θ₁ a y) = 0 ↔ _
    rw [← gRead_zero p θ₁ hp a y]
    exact ⟨hβi _ (by rw [gRead_apply]; exact tor_eta p θ₁ a y), fun h => by rw [h, torsionBijection_zero hb]⟩
  · have ht : IsTors (β (gRead p θ₁ a y)) := by
      obtain ⟨n, hn, h⟩ := tor_eta p θ₁ a y
      exact ⟨n, hn, hb.tor n _ hn h⟩
    have hpr : c.L.IsPrimaryPoint (objectWithAction u₂) (c.w a) (β (gRead p θ₁ a y)) :=
      primary_map_of_primary c.L (X := objectWithAction u₁) (Y := objectWithAction u₂) β (torsionBijection_zero hb) hβn hβa (levelPoint_primary p θ₁ hp a y)
    exact gRead_char q θ hq a _ ht hpr
  · obtain ⟨n, hn, h⟩ := tor_eta q θ a x
    obtain ⟨z, hz, hzx⟩ := hb.surj n _ hn h
    have hzp : c.L.IsPrimaryPoint (objectWithAction u₁) (c.w a) z :=
      primary_of_primary_map c.L (X := objectWithAction u₁) (Y := objectWithAction u₂) β hβn hβa hβi ⟨n, hn, hz⟩ (by rw [hzx]; exact levelPoint_primary q θ hq a x)
    obtain ⟨y, hy⟩ := gRead_char p θ₁ hp a z ⟨n, hn, hz⟩ hzp
    exact ⟨y, by show β (gRead p θ₁ a y) = _; rw [hy, hzx]; rfl⟩

end TorsionMarkingLocal
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace TorsionMarkingIntegral
open TorsionBijectionTransport TorsionMarkingLocal

theorem fRead_int {c : AllPlacesAboveLSetting} {I : Type} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] {s₁ : c.O₀ →+* Ω₁}
    {u₁ : NaiveModuliObject c.i Ω₁} {u₂ : NaiveModuliObject c.i Ω₂} {u₁' : I → AbS Ω₁ c.D.g} {u₂' : I → AbS Ω₂ c.D.g}
    {Φ₁ : ∀ i, Hom u₁.X (u₁' i)} {Φ₂ : ∀ i, Hom u₂.X (u₂' i)} {N : ℕ} {β : u₁.X.P Ω₁ → u₂.X.P Ω₂}
    (hb : IsTorsionKernelBijection Φ₁ Φ₂ N β) (p : InfiniteLevelPoint c.D (s₁.comp c.s₀)) (θ₁ : Hom p.X u₁.X) (hp : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u₁ θ₁) (a : c.ι)
    (y : IwahoriModel.VLf (c.v a)) (h : fRead hb p θ₁ a y = 0) : IwahoriModel.IsIntegralLocalVector y := by
  rw [← gRead_zero p θ₁ hp a y]
  exact torsionBijection_eq_zero hb _ (by rw [gRead_apply]; exact tor_eta p θ₁ a y) h

end TorsionMarkingIntegral

theorem compare_holds (_h : ModuliProblemHypotheses) (h3 : LocalGroupProperties) : UnitaryVanishing.TransportByRealization.Compare := by
  intro c I _ pl Ω₁ Ω₂ _ _ _ _ _ _ s₁ s₂ u₁ u₂ u₁' u₂' Φ₁ Φ₂ N β hN hb p θ₁ q θ hp hq
  choose k hkK hk using fun a => TorsionMarkingLocal.loc_k hb p θ₁ q θ hp hq a N
  refine ⟨k, hkK, fun i y => ?_⟩
  have hinc : c.inc k • (c.lw (pl i)).ι₁ y = (c.lw (pl i)).ι₁ ((k (pl i)).val *ᵥ y) := by
    rw [(c.lw (pl i)).cw₁, (h3 c).2.1 k (pl i)]
  rw [hinc]
  have hker : Hom.app (Φ₂ i) _ (TorsionMarkingLocal.fRead hb p θ₁ (pl i) y) = 0 ↔
      Hom.app (Φ₁ i) _ (Hom.app θ₁ _ (p.μ.η ((c.lw (pl i)).ι₁ y))) = 0 := by
    obtain ⟨n, hn, hP⟩ := TorsionMarkingLocal.tor_eta p θ₁ (pl i) y
    exact hb.ker n _ hn hP i
  rw [← hker]
  have hK := UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 (hkK (pl i))
  constructor
  · intro h0
    have h1 : N • TorsionMarkingLocal.gRead q θ (pl i) ((k (pl i)).val *ᵥ y) = 0 := hb.kernelTorsionSnd i _ h0
    rw [← map_nsmul, TorsionMarkingLocal.gRead_zero q θ hq (pl i)] at h1
    have h2 : IwahoriModel.IsIntegralLocalVector (N • y) := by
      have := IwahoriModel.AdaptedIntegralMatrices.int_mulVec (A := ((k (pl i))⁻¹).val) (fun a b => hK.2 a b) h1
      rwa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
    rw [← hk (pl i) y (TorsionBijectionIntegral.integral_pow_smul_of_integral_smul (c.lw (pl i)).deg c.L.prime hN h2)]
    exact h0
  · intro h0
    have h1 : N • TorsionMarkingLocal.fRead hb p θ₁ (pl i) y = 0 := hb.kernelTorsionSnd i _ h0
    rw [← map_nsmul] at h1
    have h2 : IwahoriModel.IsIntegralLocalVector (N • y) := TorsionMarkingIntegral.fRead_int hb p θ₁ hp (pl i) _ h1
    have e := hk (pl i) y (TorsionBijectionIntegral.integral_pow_smul_of_integral_smul (c.lw (pl i)).deg c.L.prime hN h2)
    show Hom.app (Φ₂ i) _ (TorsionMarkingLocal.gRead q θ (pl i) ((k (pl i)).val *ᵥ y)) = 0
    rw [e]
    exact h0

end UnitaryVanishing
end
end
