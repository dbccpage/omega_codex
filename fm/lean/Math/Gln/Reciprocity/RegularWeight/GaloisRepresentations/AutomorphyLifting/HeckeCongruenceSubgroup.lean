import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.GramSpanning
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.IntegralExtensionHomomorphism
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.LinearFactorResultants
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.NewtonIdentities
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TraceInvariantOpenSubgroup
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.GramAnnihilationUnramified FramedDeformation.TraceNearnessAlgebra

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem norm_mul_apply_le_of_left {n : Type} [Fintype n] (M N : Matrix n n (OE E)) (μ : ℝ) (hμ : 0 ≤ μ)
    (hM : ∀ i j, ‖((M i j : OE E) : Ql l)‖ ≤ μ) (a b : n) : ‖(((M * N) a b : OE E) : Ql l)‖ ≤ μ := by
  rw [Matrix.mul_apply]
  have : (((∑ c, M a c * N c b : OE E)) : Ql l) = ∑ c, ((M a c : OE E) : Ql l) * ((N c b : OE E) : Ql l) := by
    push_cast; rfl
  rw [this]
  refine sum_nr _ _ μ hμ fun c => ?_
  rw [norm_mul]
  calc _ ≤ μ * 1 := mul_le_mul (hM a c) (LocalLiftingRing.nle _) (norm_nonneg _) hμ
    _ = μ := mul_one μ

theorem a_near {m : ℕ} (D : GlobalLiftingData l E m) (hOk : D.Ok) (polarization_condition : D.pol) {h : G} (hF : h ∈ Gal D.F) (μ : ℝ)
    (hμ : 0 ≤ μ) (hZ : ∀ i j, ‖(((D.R' h - 1) i j : OE E) : Ql l)‖ ≤ μ) :
    ‖((D.a h : OE E) : Ql l) - 1‖ ≤ μ := by
  have ho := hOk.lift.gh.orth polarization_condition h hF
  set X := D.R' h
  have i0 : Fin m := ⟨0, hOk.pos⟩
  have hdec : X * FramedDeformation.SplitSymmetricForm m (OE E) * Xᵀ - FramedDeformation.SplitSymmetricForm m (OE E) =
      (X - 1) * (FramedDeformation.SplitSymmetricForm m (OE E) * Xᵀ) + FramedDeformation.SplitSymmetricForm m (OE E) * (X - 1)ᵀ := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc]
    abel
  have he := congrFun (congrFun hdec (Sum.inl i0)) (Sum.inr i0)
  rw [ho] at he
  have hJ : FramedDeformation.SplitSymmetricForm m (OE E) (Sum.inl i0) (Sum.inr i0) = 1 := by simp [FramedDeformation.SplitSymmetricForm, Matrix.fromBlocks]
  simp only [Matrix.sub_apply, Matrix.smul_apply, hJ, smul_eq_mul, mul_one, Matrix.add_apply] at he
  have : ((D.a h : OE E) : Ql l) - 1 = (((D.a h - 1 : OE E)) : Ql l) := by push_cast; rfl
  rw [this, he]
  push_cast
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact norm_mul_apply_le_of_left _ _ μ hμ hZ _ _
  · exact mul_nr _ _ μ hμ (fun c d => hZ d c) _ _

theorem trInvN : TrInvN := by
  intro l _ E m D C hOk polarization_condition q Q I φ H b M
  obtain ⟨N₁, hN₁f, hN₁⟩ := H.tcont b
  have hlM : (0 : ℝ) < ‖(l : Ql l)‖ ^ M := pow_pos (norm_pos_iff.2 LocalLiftingRing.l_ne) M
  obtain ⟨N₂, hN₂f, hN₂⟩ := hOk.lift.cont _ hlM
  have hLf : FiniteDimensional ℚ D.L := hOk.cm.fd
  have hLF : Gal D.L ≤ Gal D.F := IntermediateField.fixingSubgroup_antitone hOk.cm.le
  refine ⟨D.L ⊔ N₁ ⊔ N₂, inferInstance, fun h hF hN => ?_⟩
  rw [show Gal (D.L ⊔ N₁ ⊔ N₂) = Gal D.L ⊓ Gal N₁ ⊓ Gal N₂ by
    simp only [Gal, IntermediateField.fixingSubgroup_sup]] at hN
  obtain ⟨⟨hL, h1⟩, h2⟩ := hN
  refine ⟨hL, a_near D hOk polarization_condition hF _ hlM.le (hN₂ h hF h2), fun g i hi => ?_⟩
  rw [show Gal (D.L ⊔ N₁ ⊔ N₂) = Gal D.L ⊓ Gal N₁ ⊓ Gal N₂ by
    simp only [Gal, IntermediateField.fixingSubgroup_sup]] at hi
  have hφL := (H.frob i).1
  have hh' : (φ i * g)⁻¹ ∈ Gal D.L ⊓ Gal N₁ := Subgroup.mem_inf.2
    ⟨Subgroup.inv_mem _ (Subgroup.mul_mem _ hφL g.2), Subgroup.inv_mem _ (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hi).1).2⟩
  have heq : (g : G) * (φ i * g)⁻¹ = (φ i)⁻¹ := by group
  have c1 : ∀ v : H.M, ∃ v', H.t g v - H.act (X (Sum.inl i)) v = (l : OE E) ^ b • v' := by
    intro v
    obtain ⟨v', hv'⟩ := hN₁ g g.2 _ hh' v
    rw [heq] at hv'
    refine ⟨-v', ?_⟩
    rw [(H.frob i).2, smul_neg, ← hv']
    abel
  refine ⟨c1, fun v => ?_⟩
  obtain ⟨v1, hv1⟩ := hN₁ g g.2 h ⟨hL, h1⟩ v
  obtain ⟨v2, hv2⟩ := c1 v
  refine ⟨v1 + v2, ?_⟩
  rw [smul_add, ← hv1, ← hv2]
  show H.t (g * h) v - _ = _
  abel

end FramedDeformation.TraceInvariantOpenSubgroup
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.GramAnnihilation

theorem gramK_holds : FramedDeformation.GramAnnihilationUnramified.GramDetSmulTraceOrthogonal := by
  intro R _ m A Y hY
  let M : Matrix (Fin m × Fin m) (Fin m × Fin m) R := Matrix.of fun i kl => A i kl.1 kl.2
  let N : Matrix (Fin m × Fin m) (Fin m × Fin m) R := Matrix.of fun kl j => A j kl.2 kl.1
  let v : Fin m × Fin m → R := fun kl => Y kl.2 kl.1
  have hG : (Matrix.of fun i j => (A i * A j).trace) = M * N := by
    ext i j
    simp [M, N, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
  have hv : M *ᵥ v = 0 := by
    funext i
    have := hY i
    simpa [M, v, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type] using this
  have hdv : M.det • v = 0 := by
    have := congrArg (M.adjugate *ᵥ ·) hv
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero] at this
    rwa [Matrix.smul_mulVec, Matrix.one_mulVec] at this
  rw [hG, Matrix.det_mul]
  ext k j
  have := congrFun hdv (j, k)
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  rw [mul_comm M.det, mul_assoc, this, mul_zero]

end FramedDeformation.GramAnnihilation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TruncationAnnihilation

theorem toBlocks11_mul_of_toBlocks12_eq_zero₂ {m : ℕ} {A : Type} [CommRing A] (P Q : BlockMatrix₃ m A) (h : P.toBlocks₁₂ = 0) :
    (P * Q).toBlocks₁₁ = P.toBlocks₁₁ * Q.toBlocks₁₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks P, ← Matrix.fromBlocks_toBlocks Q]
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, h, zero_mul, add_zero]

theorem natCast_prime_integerRing_ne_zero {l : ℕ} [Fact l.Prime] (E' : Cf l) : (l : OE E') ≠ 0 := fun h0 =>
  LocalLiftingRing.l_ne (l := l) (by simpa using congrArg (fun x : OE E' => (x : Ql l)) h0)

theorem rdc_eq_zero_of_mul_eq_zero {l : ℕ} [Fact l.Prime] (E' : Cf l) {K K₁ e : ℕ} (hK : K ≤ K₁) (he : K + e ≤ K₁)
    (o : OE E') (ho : o ∣ (l : OE E') ^ e) (y : Trc E' K₁) (hy : NormFunctor.mkT E' K₁ o * y = 0) :
    DefiniteSystemTruncation.rdc E' hK y = 0 := by
  obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc⟩ := ho
  have hy' : NormFunctor.mkT E' K₁ (o * y') = 0 := by rw [map_mul]; exact hy
  have h1 : (l : OE E') ^ K₁ ∣ o * y' :=
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy')
  have h2 : (l : OE E') ^ e * (l : OE E') ^ K ∣ (l : OE E') ^ e * y' := by
    have hr : (l : OE E') ^ e * y' = c * (o * y') := by rw [hc]; ring
    rw [hr, ← pow_add, add_comm]
    exact (pow_dvd_pow _ he).trans (h1.trans (dvd_mul_left _ _))
  have h3 : (l : OE E') ^ K ∣ y' := (mul_dvd_mul_iff_left (pow_ne_zero _ (natCast_prime_integerRing_ne_zero E'))).1 h2
  refine (FramedDeformation.GramAnnihilationUnramified.truncReduce_mk E' hK y').trans ?_
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h3)

end FramedDeformation.TruncationAnnihilation

theorem FramedDeformation.GramAnnihilationUnramified.kill_holds : FramedDeformation.GramAnnihilationUnramified.Kill := by
  intro l _ E' m K K₁ e pol F L a ρ hK hKe hLF hG polarization_condition g hg o ho hn h hh hinv ha
  have hhF : h ∈ Gal F := hLF hh
  have hgF : ∀ i, g i ∈ Gal F := fun i => hLF (hg i)
  have hdiag : ∀ x ∈ Gal L, (ρ x).toBlocks₁₂ = 0 ∧ (ρ x).toBlocks₂₁ = 0 := fun x hx => hG.ev x (hLF hx) hx
  have hmul : ∀ x ∈ Gal L, ∀ y ∈ Gal F, (ρ (x * y)).toBlocks₁₁ = (ρ x).toBlocks₁₁ * (ρ y).toBlocks₁₁ :=
    fun x hx y hy => by rw [hG.hom x (hLF hx) y hy]; exact FramedDeformation.TruncationAnnihilation.toBlocks11_mul_of_toBlocks12_eq_zero₂ _ _ (hdiag x hx).1
  set f := DefiniteSystemTruncation.rdc E' hK with hf
  set Y := (ρ h).toBlocks₁₁ - 1 with hY
  have hkill := FramedDeformation.GramAnnihilation.gramK_holds (Trc E' K₁) m (fun i => (ρ (g i)).toBlocks₁₁) Y (fun i => by
    simp only [hY, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    rw [← hmul _ (hg i) _ hhF, hinv _ (hg i), sub_self])
  have hgram : (Matrix.of fun i j => ((fun i => (ρ (g i)).toBlocks₁₁) i *
      (fun i => (ρ (g i)).toBlocks₁₁) j).trace) = Matrix.of fun i j => (ρ (g i * g j)).toBlocks₁₁.trace := by
    ext i j
    simp only [Matrix.of_apply]
    rw [hmul _ (hg i) _ (hgF j)]
  rw [hgram, ← ho] at hkill
  have hodvd : o ∣ (l : OE E') ^ e := by
    have hl : 0 < ‖(l : Ql l)‖ ^ e := pow_pos (norm_pos_iff.2 LocalLiftingRing.l_ne) e
    refine LocalLiftingRing.dvd_of_norm (fun h0 => ?_) (by simpa using hn)
    rw [h0, norm_zero] at hn
    linarith
  have h11 : (ρ h).toBlocks₁₁.map f = 1 := by
    have e1 : f.mapMatrix Y = 0 := by
      ext i j
      exact FramedDeformation.TruncationAnnihilation.rdc_eq_zero_of_mul_eq_zero E' hK hKe o hodvd _ (congrFun (congrFun hkill i) j)
    rw [hY, map_sub, map_one, sub_eq_zero] at e1
    exact e1
  obtain ⟨h12, h21⟩ := hdiag h hh
  have hAD : (ρ h).toBlocks₁₁ * ((ρ h).toBlocks₂₂)ᵀ = a h • (1 : Matrix (Fin m) (Fin m) (Trc E' K₁)) := by
    have hO := congrArg Matrix.toBlocks₁₂ (hG.orth polarization_condition h hhF)
    rw [← Matrix.fromBlocks_toBlocks (ρ h), h12, h21] at hO
    simpa [FramedDeformation.SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] using hO
  have h22 : (ρ h).toBlocks₂₂.map f = 1 := by
    have hm := congrArg f.mapMatrix hAD
    rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, h11, one_mul] at hm
    ext i j
    have hx := congrFun (congrFun hm j) i
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, map_mul, ha, one_mul] at hx
    rw [Matrix.map_apply, hx]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne (Ne.symm hij), Matrix.one_apply_ne hij, map_zero]
  rw [← Matrix.fromBlocks_toBlocks (ρ h), h12, h21, Matrix.fromBlocks_map, h11, h22,
    Matrix.map_zero _ (map_zero f), ← Matrix.fromBlocks_one]

end
end
section

open FramedDeformation.GramAnnihilationUnramified

theorem FramedDeformation.UnramifiedSmoothConstituents.unramifiedSmooth_holds : FramedDeformation.UnramifiedSmoothConstituents.T.UnramifiedSmooth :=
  unramifiedSmooth_of FramedDeformation.DeterminantNearness.detNr seedGram_holds FramedDeformation.TraceNearnessAlgebra.trNear FramedDeformation.TraceInertiaInvariance.trInvI FramedDeformation.TraceInvariantOpenSubgroup.trInvN kill_holds

end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.NewtonHeckeAlgebra
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def HeckeDenominatorPower (E : Cf l) (I : Type) {q : ℕ} (i : Fin q) (j : ℕ) : THk E I q m := ∏ s, uPrev i s ^ j
def PowerSumNumerator (E : Cf l) (I : Type) {q : ℕ} (v : ℕ) (i : Fin q) (j : ℕ) (w : Bool) : THk E I q m :=
  ∑ s, (if w then dI (i, s) else 1) * (MvPolynomial.C ((v : OE E) ^ s.val) * uI (i, s)) ^ j *
    ∏ s' ∈ Finset.univ.erase s, uPrev i s' ^ j

namespace T
def Mem : Prop := ∀ (p n q : ℕ) (F L : Fld) (T : Finset (Ideal Zb)) (Q : TaylorWilesPrimes q), Q.Ok p n F L T → ∀ i,
  Q.φ i ∈ Gal L ∧ Q.τ i ∈ Gal L ∧ Q.φ i ∈ Gal F ∧ Q.τ i ∈ Gal F
def TaylorWilesNormCongruence : Prop := ∀ (p n q : ℕ) [Fact p.Prime] (F L : Fld) (T : Finset (Ideal Zb)) (Q : TaylorWilesPrimes q), Q.Ok p n F L T →
  ∀ i, (p : Zb) ∉ Q.P i → ((p : ℤ) ^ (n + 2)) ∣ (residueCardinality F (Q.P i) : ℤ) - 1
def Den : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) {q : ℕ} (Q : TaylorWilesPrimes q) (C : LocalRepCondition l m)
  (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ), ∀ g ∈ Gal D.L, ∃ p : THk E I q m,
    ∀ v : H.M, ∃ v' : H.M, H.t g v - H.act p v = (l : OE E) ^ b • v'
def TraceAlgebraOperators : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) {q : ℕ} (Q : TaylorWilesPrimes q) (C : LocalRepCondition l m)
  (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ) (δ : trA E (Gal D.L) (rl H)) (b : ℕ),
  ∃ (δo : Module.End (OE E) H.M) (δp : THk E I q m),
    (∀ x, ∀ w ∈ H.W x, δo.baseChange (Ql l) w = (δ : H.Xc → Ql l) x • w) ∧
    (∀ v, ∃ v', δo v - H.act δp v = (l : OE E) ^ b • v') ∧
    ∀ (E' : Cf l) (hE : E ≤ E') (k : ℕ) (x : THk E I q m →+* Trc E' k) (θ : trA E (Gal D.L) (rl H) →+* Trc E' k),
      (∀ o, x (MvPolynomial.C o) = mkT E' k ⟨o, hE o.2.1, o.2.2⟩) →
      (∀ (o : OE E) y, θ (o • y) = mkT E' k ⟨o, hE o.2.1, o.2.2⟩ * θ y) →
      (∀ (g : Gal D.L) p, (∀ v : H.M, ∃ v', H.t g v - H.act p v = (l : OE E) ^ b • v') →
        θ (trE E _ (rl H) g) = x p) →
      x δp = θ δ
def Div : Prop := ∀ (l : ℕ) [Fact l.Prime] (E' : Cf l) (c k : ℕ) (w z : OE E'),
  ‖(l : Ql l)‖ ^ c ≤ ‖(w : Ql l)‖ → mkT E' k (w * z) = 0 → mkT E' (k - c) z = 0
def XiN : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok →
  ∀ (a q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (E' : Cf l) (hE : E ≤ E') (k b K : ℕ) (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (η : Fin q → OE E') (ε' : ℝ) (e' : ℕ), ApproxLocalGlobalHypotheses D C Q n H hE k b K x t η ε' a e' →
    ∀ i, ∃ w : OE E', x (xiI (residueCardinality D.F (Q.P i)) i) = mkT E' k w ∧ ‖(l : Ql l)‖ ^ (a * m * m) ≤ ‖(w : Ql l)‖
def Nwt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E' : Cf l) (m N : ℕ) (A : Matrix (Fin m) (Fin m) (Trc E' (N + m)))
  (t : Fin m → OE E'), (∀ j : ℕ, 1 ≤ j → j ≤ m → (A ^ j).trace = mkT E' (N + m) (∑ s, t s ^ j)) →
  (A.map (rdc E' (Nat.le_add_right N m))).charpoly = ∏ s, (Polynomial.X - Polynomial.C (mkT E' N (t s)))
def KeyC : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok →
  ∀ (a₀ a q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (E' : Cf l) (hE : E ≤ E') (k b K : ℕ) (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (η : Fin q → OE E') (ε' : ℝ) (e' : ℕ) (θ : trA E (Gal D.L) (rl H) →+* Trc E' k),
    ApproxLocalGlobalHypotheses D C Q n H hE k b K x t η ε' a e' →
    (∀ (o : OE E) y, θ (o • y) = mkT E' k ⟨o, hE o.2.1, o.2.2⟩ * θ y) →
    (∀ (g : Gal D.L) p, (∀ v : H.M, ∃ v', H.t g v - H.act p v = (l : OE E) ^ b • v') → θ (trE E _ (rl H) g) = x p) →
    (∃ δ : trA E (Gal D.L) (rl H), (∀ j, ¬ Irr (Gal D.L) (gen (H.r j)) → (δ : H.Xc → Ql l) j = 0) ∧
      ∃ w : OE E', θ δ * mkT E' k w = mkT E' k ((l : OE E') ^ a₀)) →
    ∀ i (j : ℕ) (g : Gal D.L),
      ((g : G) = Q.τ i * (Q.φ i)⁻¹ ^ j → rdc E' (Nat.sub_le k (4 * a * m * m * (q * (q * m.factorial)) + a₀)) (θ (trE E _ (rl H) g)) =
        rdc E' (Nat.sub_le k (4 * a * m * m * (q * (q * m.factorial)) + a₀)) (∑ s, x (dI (i, s)) * mkT E' k (t (i, s)) ^ j)) ∧
      ((g : G) = (Q.φ i)⁻¹ ^ j → rdc E' (Nat.sub_le k (4 * a * m * m * (q * (q * m.factorial)) + a₀)) (θ (trE E _ (rl H) g)) =
        rdc E' (Nat.sub_le k (4 * a * m * m * (q * (q * m.factorial)) + a₀)) (∑ s, mkT E' k (t (i, s)) ^ j))
end T
end FramedDeformation.NewtonHeckeAlgebra
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.HeckeOperatorIdentities
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NewtonHeckeAlgebra

def zF {l : ℕ} [Fact l.Prime] {E : Cf l} {I : Type} {q m : ℕ} (F : Fld) (P : Fin q → Ideal Zb) : THk E I q m :=
  (∏ i : Fin q, xiI (residueCardinality F (P i)) i * clearedEigenvalueDiscriminant (residueCardinality F (P i)) i * ∏ k : Fin m, uI (i, k)) ^ (q * m.factorial)

namespace T
def GramOperatorIdentities : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) {q : ℕ} (Q : TaylorWilesPrimes q) (C : LocalRepCondition l m)
  (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ) (δ : Module.End (OE E) H.M),
  (∀ x, ∃ d : Ql l, (¬ Irr (Gal D.L) (gen (H.r x)) → d = 0) ∧ ∀ w ∈ H.W x, δ.baseChange (Ql l) w = d • w) →
  ∀ i, Q.φ i ∈ Gal D.L → Q.τ i ∈ Gal D.L → ∀ j : ℕ,
    H.act (zF D.F Q.P * zF D.F Q.P) * H.t (Q.τ i * (Q.φ i)⁻¹ ^ j) * H.act (HeckeDenominatorPower E I i j) * δ =
      H.act (zF D.F Q.P * zF D.F Q.P * PowerSumNumerator E I (residueCardinality D.F (Q.P i)) i j true) * δ ∧
    H.act (zF D.F Q.P * zF D.F Q.P) * H.t ((Q.φ i)⁻¹ ^ j) * H.act (HeckeDenominatorPower E I i j) * δ =
      H.act (zF D.F Q.P * zF D.F Q.P * PowerSumNumerator E I (residueCardinality D.F (Q.P i)) i j false) * δ
end T
end FramedDeformation.HeckeOperatorIdentities
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.IntegralNormBounds
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NewtonHeckeAlgebra
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem norm_coe_integers_le_one₉ (o : Ol l) : ‖(o : Ql l)‖ ≤ 1 := by
  have h := (Valuation.mem_valuationSubring_iff _ _).1 o.2
  exact h

theorem norm_coe_integerRing_le_one {E' : Cf l} (o : OE E') : ‖(o : Ql l)‖ ≤ 1 :=
  norm_coe_integers_le_one₉ ⟨(o : Ql l), o.2.2⟩

theorem norm_unit_integerRing {E' : Cf l} (u : (OE E')ˣ) : ‖((u : OE E') : Ql l)‖ = 1 := by
  have h1 := norm_coe_integerRing_le_one (u : OE E')
  have h2 := norm_coe_integerRing_le_one ((u⁻¹ : (OE E')ˣ) : OE E')
  have h3 : ((u : OE E') : Ql l) * (((u⁻¹ : (OE E')ˣ) : OE E') : Ql l) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  nlinarith [norm_nonneg ((u : OE E') : Ql l), norm_nonneg (((u⁻¹ : (OE E')ˣ) : OE E') : Ql l)]


def pre {E' : Cf l} {q : ℕ} (t : Fin q × Fin m → (OE E')ˣ) (i : Fin q) (s : Fin m) : OE E' :=
  ∏ s' ∈ Finset.univ.filter (· < s), (t (i, s') : OE E')

theorem prod_le_split {E' : Cf l} {q : ℕ} (t : Fin q × Fin m → (OE E')ˣ) (i : Fin q) (s : Fin m) :
    ∏ s' ∈ Finset.univ.filter (· ≤ s), (t (i, s') : OE E') = pre t i s * (t (i, s) : OE E') := by
  have e : Finset.univ.filter (· ≤ s) = insert s (Finset.univ.filter (· < s)) := by
    ext y; simp [le_iff_lt_or_eq, or_comm]
  rw [e, Finset.prod_insert (by simp), mul_comm]; rfl

theorem apply_uOperator_eq {E : Cf l} {E' : Cf l} {I : Type} {q k : ℕ} (x : THk E I q m →+* Trc E' k)
    (t : Fin q × Fin m → (OE E')ˣ)
    (hu : ∀ s : Fin q × Fin m, x (uI s) = NormFunctor.mkT E' k (∏ s' ∈ Finset.univ.filter (· ≤ s.2), (t (s.1, s') : OE E')))
    (i : Fin q) (s : Fin m) : x (uI (i, s)) = mkT E' k (pre t i s * (t (i, s) : OE E')) := by
  rw [hu, ← prod_le_split]

theorem x_uPrev {E : Cf l} {E' : Cf l} {I : Type} {q k : ℕ} (x : THk E I q m →+* Trc E' k)
    (t : Fin q × Fin m → (OE E')ˣ)
    (hu : ∀ s : Fin q × Fin m, x (uI s) = NormFunctor.mkT E' k (∏ s' ∈ Finset.univ.filter (· ≤ s.2), (t (s.1, s') : OE E')))
    (i : Fin q) (s : Fin m) : x (uPrev i s) = mkT E' k (pre t i s) := by
  unfold uPrev pre
  split_ifs with h
  · have e : Finset.univ.filter (· < s) = ∅ := by
      ext y; simp [Fin.lt_def, h]
    rw [e, Finset.prod_empty, map_one, map_one]
  · rw [hu]
    have e : Finset.univ.filter (· ≤ (⟨s.val - 1, by omega⟩ : Fin m)) = Finset.univ.filter (· < s) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]; omega
    simp only [e]

theorem q_one {E : Cf l} {E' : Cf l} {I : Type} {q k n : ℕ} (x : THk E I q m →+* Trc E' k) (hk : k ≤ n)
    (q₀ : ℕ) (hd : ((l : ℤ) ^ (n + 2)) ∣ (q₀ : ℤ) - 1) (j : ℕ) :
    x (MvPolynomial.C ((q₀ : OE E) ^ j)) = 1 := by
  rw [map_pow, map_natCast, map_pow, map_natCast]
  obtain ⟨c, hc⟩ := hd
  have hl : ((l : Trc E' k)) ^ k = 0 := by
    rw [← map_natCast (mkT E' k), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have h2 : ((l : Trc E' k)) ^ (n + 2) = 0 := by
    rw [show n + 2 = k + (n + 2 - k) by omega, pow_add, hl, zero_mul]
  have h3 := congrArg (Int.castRingHom (Trc E' k)) hc
  simp only [map_sub, map_mul, map_pow, map_natCast, map_one, h2, zero_mul,
    sub_eq_zero] at h3
  rw [h3, one_pow]

def wv {E' : Cf l} {q : ℕ} (t : Fin q × Fin m → (OE E')ˣ) (i : Fin q) : OE E' :=
  ∏ s : Fin m, ∏ s' ∈ Finset.univ.erase s, (pre t i s * pre t i s' * ((t (i, s) : OE E') - (t (i, s') : OE E')))

theorem x_xi {E : Cf l} {E' : Cf l} {I : Type} {q k : ℕ} (x : THk E I q m →+* Trc E' k)
    (t : Fin q × Fin m → (OE E')ˣ)
    (hu : ∀ s : Fin q × Fin m, x (uI s) = NormFunctor.mkT E' k (∏ s' ∈ Finset.univ.filter (· ≤ s.2), (t (s.1, s') : OE E')))
    (q₀ : ℕ) (hq : ∀ j, x (MvPolynomial.C ((q₀ : OE E) ^ j)) = 1) (i : Fin q) :
    x (xiI q₀ i) = mkT E' k (wv t i) := by
  unfold xiI wv
  simp only [map_prod, map_sub, map_mul, hq, apply_uOperator_eq x t hu, x_uPrev x t hu, one_mul]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun s' _ => ?_
  ring

theorem norm_pre {E' : Cf l} {q : ℕ} (t : Fin q × Fin m → (OE E')ˣ) (i : Fin q) (s : Fin m) :
    ‖((pre t i s : OE E') : Ql l)‖ = 1 := by
  have h := norm_unit_integerRing (∏ s' ∈ Finset.univ.filter (· < s), t (i, s'))
  rwa [Units.coe_prod] at h

theorem norm_l_le : ‖(l : Ql l)‖ ≤ 1 := by
  simpa using norm_coe_integers_le_one₉ (l : Ol l)

theorem pow_norm_le_norm_wv {E' : Cf l} {q : ℕ} (t : Fin q × Fin m → (OE E')ˣ) (i : Fin q) (a : ℕ)
    (ha : ∀ s s', s ≠ s' → ‖(l : Ql l)‖ ^ a ≤ ‖((t (i, s) : OE E') : Ql l) - (t (i, s') : OE E')‖) :
    ‖(l : Ql l)‖ ^ (a * m * m) ≤ ‖((wv t i : OE E') : Ql l)‖ := by
  have e : ((wv t i : OE E') : Ql l) = ∏ s : Fin m, ∏ s' ∈ Finset.univ.erase s,
      (((pre t i s : OE E') : Ql l) * ((pre t i s' : OE E') : Ql l) *
        (((t (i, s) : OE E') : Ql l) - ((t (i, s') : OE E') : Ql l))) := by
    show (OE E').subtype _ = _
    unfold wv
    simp only [map_prod, map_mul, map_sub]
    rfl
  rw [e, norm_prod]
  simp only [norm_prod, norm_mul, norm_pre, one_mul]
  calc ‖(l : Ql l)‖ ^ (a * m * m) ≤ ∏ s : Fin m, ∏ s' ∈ Finset.univ.erase s, ‖(l : Ql l)‖ ^ a := by
        simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, ← pow_mul]
        exact pow_le_pow_of_le_one (norm_nonneg _) norm_l_le (by
          rcases Nat.eq_zero_or_pos m with h | h
          · subst h; simp
          · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) le_rfl)
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
        fun s _ => Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
          fun s' hs' => ha s s' (Finset.ne_of_mem_erase hs').symm

end FramedDeformation.IntegralNormBounds
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.DiscriminantFactorBound
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NewtonHeckeAlgebra FramedDeformation.HeckeOperatorIdentities
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem disc_eq {E E' : Cf l} {I : Type} {q k : ℕ} (x : THk E I q m →+* Trc E' k) (q₀ : ℕ)
    (hq : ∀ j, x (MvPolynomial.C ((q₀ : OE E) ^ j)) = 1) (i : Fin q) :
    x (clearedEigenvalueDiscriminant q₀ i) = x (xiI q₀ i) := by
  unfold clearedEigenvalueDiscriminant xiI
  simp only [map_prod, map_sub, map_mul, hq]

theorem z_bound {E E' : Cf l} {I : Type} {q k : ℕ} (x : THk E I q m →+* Trc E' k) (F : Fld)
    (P : Fin q → Ideal Zb) (c : ℕ)
    (hx : ∀ i, ∃ w : OE E', x (xiI (residueCardinality F (P i)) i) = mkT E' k w ∧ ‖(l : Ql l)‖ ^ c ≤ ‖(w : Ql l)‖)
    (hd : ∀ i, x (clearedEigenvalueDiscriminant (residueCardinality F (P i)) i) = x (xiI (residueCardinality F (P i)) i))
    (hu : ∀ i (k' : Fin m), ∃ u : (OE E')ˣ, x (uI (i, k')) = mkT E' k (u : OE E')) :
    ∃ W : OE E', x (zF F P) = mkT E' k W ∧
      ‖(l : Ql l)‖ ^ (2 * c * (q * (q * m.factorial))) ≤ ‖(W : Ql l)‖ := by
  choose w hw hn using hx
  choose u hu' using hu
  refine ⟨(∏ i, w i * w i * ((∏ k', u i k' : (OE E')ˣ) : OE E')) ^ (q * m.factorial), ?_, ?_⟩
  · unfold zF
    rw [map_pow, map_prod, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, hd, hw, map_mul, map_mul, map_prod, Units.coe_prod, map_prod]
    simp only [hu']
  · have e : (((∏ i, w i * w i * ((∏ k', u i k' : (OE E')ˣ) : OE E')) ^ (q * m.factorial) : OE E') : Ql l) =
        (∏ i, ((w i : OE E') : Ql l) * ((w i : OE E') : Ql l) *
          (((∏ k', u i k' : (OE E')ˣ) : OE E') : Ql l)) ^ (q * m.factorial) := by
      push_cast; rfl
    rw [e, norm_pow, norm_prod]
    simp only [norm_mul, FramedDeformation.IntegralNormBounds.norm_unit_integerRing, mul_one]
    calc ‖(l : Ql l)‖ ^ (2 * c * (q * (q * m.factorial)))
          = (∏ _i : Fin q, ‖(l : Ql l)‖ ^ c * ‖(l : Ql l)‖ ^ c) ^ (q * m.factorial) := by
            rw [← pow_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
            congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity)
            (Finset.prod_le_prod₀ (fun _ _ => by positivity)
              fun i _ => mul_le_mul (hn i) (hn i) (by positivity) (by positivity)) _

end FramedDeformation.DiscriminantFactorBound
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TruncationLift
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def truncationLift₂ {E' : Cf l} {K : ℕ} : Trc E' K → OE E' := Function.surjInv Ideal.Quotient.mk_surjective

def lf {E' : Cf l} {K : ℕ} (A : Matrix (Fin m) (Fin m) (Trc E' K)) : Matrix (Fin m) (Fin m) (Ql l) :=
  fun i j => ((truncationLift₂ (A i j) : OE E') : Ql l)

namespace T
def Gram : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok → D.pol →
  ∃ a₀ : ℕ, ∃ ε₄ > (0 : ℝ), ∀ (a q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (E' : Cf l) (hE : E ≤ E') (k b K : ℕ) (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (η : Fin q → OE E') (ε' : ℝ) (e' : ℕ), ε' ≤ ε₄ → ApproxLocalGlobalHypotheses D C Q n H hE k b K x t η ε' a e' →
    ∀ θ : trA E (Gal D.L) (rl H) →+* Trc E' k, (∀ (o : OE E) y, θ (o • y) = mkT E' k ⟨o, hE o.2.1, o.2.2⟩ * θ y) →
    (∀ (g : Gal D.L) p, (∀ v : H.M, ∃ v', H.t g v - H.act p v = (l : OE E) ^ b • v') → θ (trE E _ (rl H) g) = x p) →
    (∀ (g : Gal D.L) (N₀ : Fld), FiniteDimensional ℚ N₀ →
      ∃ i, θ (trE E _ (rl H) g) = x (X (Sum.inl i)) ∧ φ i * g ∈ Gal N₀) →
    ∃ δ : trA E (Gal D.L) (rl H), (∀ j, ¬ Irr (Gal D.L) (gen (H.r j)) → (δ : H.Xc → Ql l) j = 0) ∧
      ∃ w : OE E', θ δ * mkT E' k w = mkT E' k ((l : OE E') ^ a₀)
def Span : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok → D.pol →
  ∃ a₀ : ℕ, ∃ ε₄ > (0 : ℝ), ∃ e₄ : ℕ, ∀ (a q d : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (E' : Cf l) (hE : E ≤ E') (k b K : ℕ) (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (η : Fin q → OE E') (ε' : ℝ) (e' : ℕ) (r : G → BlockMatrix₃ m (Trc E' K)), ε' ≤ ε₄ → e₄ ≤ d →
    ApproxLocalGlobalHypotheses D C Q n H hE k b K x t η ε' a e' → Built D C Q H hE k b K d x r →
    ∀ Y : Matrix (Fin m) (Fin m) (Ql l), CrystallineBox.Small 0 Y → ∃ c : Gal D.L →₀ Ql l, (∀ g, ‖c g‖ ≤ 1) ∧
      CrystallineBox.Small K (((l : Ql l) ^ a₀) • Y - c.sum fun g β => β • lf (r g).toBlocks₁₁)
end T
end FramedDeformation.TruncationLift
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TruncationReduction
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NewtonHeckeAlgebra FramedDeformation.HeckeOperatorIdentities
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem truncReduce_mk (E' : Cf l) {k k' : ℕ} (h : k' ≤ k) (o : OE E') : rdc E' h (mkT E' k o) = mkT E' k' o :=
  Ideal.Quotient.factor_mk _ _

theorem truncReduce_truncReduce (E' : Cf l) {k k' k'' : ℕ} (h1 : k' ≤ k) (h2 : k'' ≤ k') (z : Trc E' k) :
    rdc E' h2 (rdc E' h1 z) = rdc E' (h2.trans h1) z := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective z
  show rdc E' h2 (rdc E' h1 (mkT E' k o)) = rdc E' (h2.trans h1) (mkT E' k o)
  rw [truncReduce_mk, truncReduce_mk, truncReduce_mk]

theorem blk_mul {A : Type} [CommRing A] {pol : Prop} {L : Fld} {K : Subgroup G} {a : G → A} {ρ : G → BlockMatrix₃ m A}
    (hG : IsBlockInducedHom pol L K a ρ) {g h : G} (hg : g ∈ K) (hh : h ∈ K) (hgL : g ∈ Gal L) :
    (ρ (g * h)).toBlocks₁₁ = (ρ g).toBlocks₁₁ * (ρ h).toBlocks₁₁ := by
  rw [hG.hom g hg h hh]
  have h0 := (hG.ev g hg hgL).1
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (ρ g), ← Matrix.fromBlocks_toBlocks (ρ h)]
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, h0, Matrix.zero_mul, add_zero]

theorem blk_pow {A : Type} [CommRing A] {pol : Prop} {L : Fld} {K : Subgroup G} {a : G → A} {ρ : G → BlockMatrix₃ m A}
    (hG : IsBlockInducedHom pol L K a ρ) {g : G} (hg : g ∈ K) (hgL : g ∈ Gal L) :
    ∀ j : ℕ, (ρ (g ^ j)).toBlocks₁₁ = (ρ g).toBlocks₁₁ ^ j
  | 0 => by
    rw [pow_zero, pow_zero, hG.one]
    ext i i'; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  | j + 1 => by
    rw [pow_succ, pow_succ, blk_mul hG (K.pow_mem hg j) hg ((Gal L).pow_mem hgL j), blk_pow hG hg hgL j]

theorem blk_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : BlockMatrix₃ m A) :
    (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f := rfl


theorem trρ {E' : Cf l} {k K₁ c N : ℕ} (hk : K₁ ≤ k) (θv : Trc E' k) (B : Matrix (Fin m) (Fin m) (Trc E' K₁))
    (hB : B.trace = rdc E' hk θv) (h1 : N ≤ K₁) (h2 : N ≤ k - c) :
    (B.map (rdc E' h1)).trace = rdc E' h2 (rdc E' (Nat.sub_le k c) θv) := by
  rw [← AddMonoidHom.map_trace, hB, truncReduce_truncReduce, truncReduce_truncReduce]

theorem twId_of (hM : T.Mem) (hK : T.KeyC) (hN : T.Nwt) (hGr : FramedDeformation.TruncationLift.T.Gram) : FramedDeformation.UnramifiedSmoothConstituents.T.TwId := by
  intro l _ E m D C hOk polarization_condition _
  obtain ⟨a₀, ε₄, hε₄, hGr'⟩ := hGr l E m D C hOk polarization_condition
  refine ⟨ε₄, hε₄, fun a q => ⟨4 * a * m * m * (q * (q * m.factorial)) + a₀ + m, ?_⟩⟩
  intro d Q n I φ H E' hE k b K x t η ε' e' r hε hd hHy hB
  obtain ⟨θ, K₁, hK₁, hk, ρ, hKd, hθo, hθp, hθX, hG, hρtr, hr⟩ := hB
  have hQ := hHy.2.1
  have hδ := hGr' a q Q n I φ H E' hE k b K x t η ε' e' hε hHy θ hθo hθp hθX
  have key := hK l E m D C hOk a₀ a q Q n I φ H E' hE k b K x t η ε' e' θ hHy hθo hθp hδ
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * a * m * m * (q * (q * m.factorial)) + a₀ := ⟨_, rfl⟩
  rw [← hc] at hd
  have hKm : K + m ≤ K₁ := by omega
  have hKc : K + m ≤ k - (4 * a * m * m * (q * (q * m.factorial)) + a₀) := by rw [← hc]; omega
  have hK1 : K ≤ K₁ := by omega
  have hKc' : K ≤ k - (4 * a * m * m * (q * (q * m.factorial)) + a₀) := by rw [← hc]; omega
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · obtain ⟨hφL, -, hφF, -⟩ := hM l n q D.F D.L D.T Q hQ i
    have hiF := (Gal D.F).inv_mem hφF
    have hiL := (Gal D.L).inv_mem hφL
    have e1 : (r (Q.φ i)⁻¹).toBlocks₁₁ =
        (((ρ (Q.φ i)⁻¹).toBlocks₁₁.map (rdc E' hKm)).map (rdc E' (Nat.le_add_right K m))) := by
      rw [hr, blk_map, Matrix.map_map]
      congr 1; funext z; rw [Function.comp_apply, truncReduce_truncReduce]
    rw [e1]
    refine hN l E' m K _ (fun s => (t (i, s) : OE E')) fun j _ _ => ?_
    have hp := blk_pow hG hiF hiL j
    rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, ← hp,
      trρ hk _ _ (hρtr ⟨_, (Gal D.L).pow_mem hiL j⟩) hKm hKc,
      (key i j ⟨_, (Gal D.L).pow_mem hiL j⟩).2 rfl, truncReduce_truncReduce]
    simp only [map_sum, map_pow, truncReduce_mk]
  · obtain ⟨hφL, hτL, hφF, hτF⟩ := hM l n q D.F D.L D.T Q hQ i
    have hiF := (Gal D.F).inv_mem hφF
    have hiL := (Gal D.L).inv_mem hφL
    have hgL : Q.τ i * (Q.φ i)⁻¹ ^ j ∈ Gal D.L := (Gal D.L).mul_mem hτL ((Gal D.L).pow_mem hiL j)
    have e2 : (r (Q.τ i)).toBlocks₁₁ * (r (Q.φ i)⁻¹).toBlocks₁₁ ^ j =
        (ρ (Q.τ i * (Q.φ i)⁻¹ ^ j)).toBlocks₁₁.map (rdc E' hK₁) := by
      rw [blk_mul hG hτF ((Gal D.F).pow_mem hiF j) hτL, blk_pow hG hiF hiL j, hr, hr, blk_map, blk_map,
        ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul, map_pow]
    rw [e2, trρ hk _ _ (hρtr ⟨_, hgL⟩) hK1 hKc', (key i j ⟨_, hgL⟩).1 rfl, truncReduce_truncReduce]
    simp only [map_sum, map_mul, map_pow, truncReduce_mk, hHy.2.2.2.2.2.2.2.1]


theorem xu {E E' : Cf l} {I : Type} {q k : ℕ} (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (hu : ∀ s : Fin q × Fin m, x (uI s) = mkT E' k (∏ s' ∈ Finset.univ.filter (· ≤ s.2), (t (s.1, s') : OE E')))
    (i : Fin q) (s : Fin m) : x (uI (i, s)) = x (uPrev i s) * mkT E' k (t (i, s)) ∧ IsUnit (x (uPrev i s)) := by
  unfold uPrev
  split_ifs with h
  · rw [map_one, one_mul, hu]
    refine ⟨?_, isUnit_one⟩
    have hf : Finset.univ.filter (· ≤ s) = {s} := by
      ext s'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    simp only [hf, Finset.prod_singleton]
  · rw [hu, hu]
    have hf : Finset.univ.filter (· ≤ s) =
        insert s (Finset.univ.filter (· ≤ (⟨s.val - 1, by omega⟩ : Fin m))) := by
      ext s'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    have hs : s ∉ Finset.univ.filter (· ≤ (⟨s.val - 1, by omega⟩ : Fin m)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    refine ⟨?_, ?_⟩
    · simp only
      rw [hf, Finset.prod_insert hs, map_mul, mul_comm]
    · rw [← Units.coe_prod]; exact (Units.isUnit _).map _

theorem q1 (E' : Cf l) {k n : ℕ} (hk : k ≤ n) (v : ℕ) (hv : ((l : ℤ)) ^ (n + 2) ∣ (v : ℤ) - 1) :
    mkT E' k (v : OE E') = 1 := by
  rw [← map_one (mkT E' k), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  obtain ⟨z, hz⟩ := hv
  refine ⟨(l : OE E') ^ (n + 2 - k) * (z : OE E'), ?_⟩
  have h := congrArg (Int.cast : ℤ → OE E') hz
  push_cast at h
  rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]

theorem keyC_of (hM : T.Mem) (hQv : T.TaylorWilesNormCongruence) (hD : T.Den) (hI : FramedDeformation.HeckeOperatorIdentities.T.GramOperatorIdentities) (hTA : T.TraceAlgebraOperators) (hDv : T.Div)
    (hX : T.XiN) : T.KeyC := by
  intro l _ E m D C hOk a₀ a q Q n I φ H E' hE k b K x t η ε' e' θ hHy hθo hθp hδ i j g
  obtain ⟨δ, hδ0, w₀, hw₀⟩ := hδ
  obtain ⟨δo, δp, hsc, hcong, hxθ⟩ := hTA l E m D Q C I φ H δ b
  have hxδ : x δp = θ δ := hxθ E' hE k x θ hHy.2.2.2.2.2.2.1 hθo hθp
  have hQ := hHy.2.1
  obtain ⟨hφL, hτL, -, -⟩ := hM l n q D.F D.L D.T Q hQ i
  have hkn : k ≤ n := hHy.2.2.1
  have hCg : ∀ (i' : Fin q) (s : ℕ), x (MvPolynomial.C ((residueCardinality D.F (Q.P i') : OE E) ^ s)) = 1 := by
    intro i' s
    have hlP : (l : Zb) ∉ Q.P i' := hOk.ell _ (hQ.max i') (hQ.out i')
    have hq1 : mkT E' k (residueCardinality D.F (Q.P i') : OE E') = 1 := q1 E' hkn _ (hQv l n q D.F D.L D.T Q hQ i' hlP)
    rw [hHy.2.2.2.2.2.2.1]
    have : (⟨((residueCardinality D.F (Q.P i') : OE E) ^ s : OE E), hE ((residueCardinality D.F (Q.P i') : OE E) ^ s).2.1,
        ((residueCardinality D.F (Q.P i') : OE E) ^ s).2.2⟩ : OE E') = (residueCardinality D.F (Q.P i') : OE E') ^ s := by
      ext; simp
    rw [this, map_pow, hq1, one_pow]
  have hC := hCg i
  obtain ⟨w, hw, hwn⟩ := FramedDeformation.DiscriminantFactorBound.z_bound x D.F Q.P (a * m * m)
    (fun i' => hX l E m D C hOk a q Q n I φ H E' hE k b K x t η ε' e' hHy i')
    (fun i' => FramedDeformation.DiscriminantFactorBound.disc_eq x _ (hCg i') i')
    (fun i' k' => ⟨∏ s' ∈ Finset.univ.filter (· ≤ k'), t (i', s'), by
      rw [hHy.2.2.2.2.2.2.2.2.1 (i', k'), Units.coe_prod]⟩)
  have hC1 : x (MvPolynomial.C (residueCardinality D.F (Q.P i) : OE E)) = 1 := by simpa using hC 1
  have hU := xu x t hHy.2.2.2.2.2.2.2.2.1 i
  have hWu : IsUnit (x (HeckeDenominatorPower E I i j)) := by
    unfold HeckeDenominatorPower; rw [map_prod]
    exact IsUnit.prod_univ_iff.mpr fun s => by rw [map_pow]; exact (hU s).2.pow j
  have hPd : ∀ wb : Bool, x (PowerSumNumerator E I (residueCardinality D.F (Q.P i)) i j wb) =
      x (HeckeDenominatorPower E I i j) * ∑ s, (if wb then x (dI (i, s)) else 1) * mkT E' k (t (i, s)) ^ j := by
    intro wb
    unfold PowerSumNumerator HeckeDenominatorPower
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ (fun s' => x (uPrev i s' ^ j)) (Finset.mem_univ s)]
    cases wb <;> simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_pow, map_prod, hC, hC1,
      one_pow, one_mul, (hU s).1] <;> ring
  have core : ∀ (g : Gal D.L) (P₀ W₀ Ξ : THk E I q m),
      H.act (Ξ * Ξ) * H.t g * H.act W₀ * δo = H.act (Ξ * Ξ * P₀) * δo →
      x (Ξ * Ξ) * (θ (trE E _ (rl H) g) * x W₀) * x δp = x (Ξ * Ξ) * x P₀ * x δp := by
    intro g P₀ W₀ Ξ hid
    obtain ⟨p, hp⟩ := hD l E m D Q C I φ H b g g.2
    rw [hθp g p hp, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    apply hHy.2.2.2.2.2.1
    intro v
    obtain ⟨v₁, hv₁⟩ := hcong v
    obtain ⟨v₂, hv₂⟩ := hp (H.act W₀ (H.act δp v))
    have h2 := LinearMap.congr_fun hid v
    simp only [map_mul, Module.End.mul_apply] at h2
    refine ⟨H.act Ξ (H.act Ξ (H.act P₀ v₁)) - H.act Ξ (H.act Ξ (H.t g (H.act W₀ v₁))) -
      H.act Ξ (H.act Ξ v₂), ?_⟩
    have hpW : H.act p (H.act W₀ (H.act δp v)) = H.t g (H.act W₀ (H.act δp v)) - (l : OE E) ^ b • v₂ := by
      rw [← hv₂]; abel
    have hδp : H.act δp v = δo v - (l : OE E) ^ b • v₁ := by rw [← hv₁]; abel
    simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply]
    rw [hpW, hδp]
    simp only [map_sub, map_smul]
    rw [h2]
    simp only [smul_sub]
    abel
  have fin : ∀ y : Trc E' k,
      x (zF D.F Q.P * zF D.F Q.P) * (y * x (HeckeDenominatorPower E I i j)) * θ δ = 0 →
      rdc E' (Nat.sub_le k (4 * a * m * m * (q * (q * m.factorial)) + a₀)) y = 0 := by
    intro y hy
    obtain ⟨z, hz⟩ : ∃ z, mkT E' k z = y * x (HeckeDenominatorPower E I i j) := Ideal.Quotient.mk_surjective _
    have hy' : mkT E' k (w * w * (l : OE E') ^ a₀ * z) = 0 := by
      rw [map_mul, map_mul, map_mul, hz, ← hw₀]
      rw [map_mul x, hw] at hy
      linear_combination (mkT E' k w₀) * hy
    have h0 := hDv l E' (4 * a * m * m * (q * (q * m.factorial)) + a₀) k (w * w * (l : OE E') ^ a₀) z (by
      rw [show 4 * a * m * m * (q * (q * m.factorial)) = 2 * (a * m * m) * (q * (q * m.factorial)) +
        2 * (a * m * m) * (q * (q * m.factorial)) by ring, pow_add, pow_add]
      push_cast; rw [norm_mul, norm_mul, norm_pow]
      exact mul_le_mul (mul_le_mul hwn hwn (by positivity) (by positivity)) le_rfl (by positivity)
        (by positivity)) hy'
    have h3 : rdc E' (Nat.sub_le k (4 * a * m * m * (q * (q * m.factorial)) + a₀)) (y * x (HeckeDenominatorPower E I i j)) = 0 := by
      rw [← hz, truncReduce_mk]; exact h0
    rwa [map_mul, (hWu.map (rdc E' _)).mul_left_eq_zero] at h3
  have hIδ := hI l E m D Q C I φ H δo (fun j' => ⟨(δ : H.Xc → Ql l) j', hδ0 j', hsc j'⟩) i hφL hτL j
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · have hid := hIδ.1
    rw [← hg] at hid
    have hc := core g _ _ _ hid
    rw [hPd true, hxδ] at hc
    simp only [↓reduceIte] at hc
    rw [← sub_eq_zero, ← map_sub]
    exact fin _ (by linear_combination hc)
  · have hid := hIδ.2
    rw [← hg] at hid
    have hc := core g _ _ _ hid
    rw [hPd false, hxδ] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hc
    rw [← sub_eq_zero, ← map_sub]
    exact fin _ (by linear_combination hc)

end FramedDeformation.TruncationReduction
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.MembershipDivisibility
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.NewtonHeckeAlgebra

theorem frob_dec {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (h : IsFrob k P g) : g ∈ Dec P := by
  obtain ⟨-, hf⟩ := h
  set N := Nat.card (𝓞 k ⧸ P.under (𝓞 k))
  have hN : N ≠ 0 := by
    intro h0
    have h1 := hf 0
    rw [h0, pow_zero, smul_zero, zero_sub] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using P.neg_mem_iff.2 h1))
  have hle : P ≤ g⁻¹ • P := by
    intro x hx
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    have h2 := P.add_mem (hf x) (P.pow_mem_of_mem hx N (Nat.pos_of_ne_zero hN))
    simpa using h2
  have heq : P = g⁻¹ • P := hP.eq_of_le ((hP.isPrime.smul g⁻¹).ne_top) hle
  show g • P = P
  conv_lhs => rw [heq]
  exact smul_inv_smul g P

theorem mem_holds : T.Mem := by
  intro p n q F L T Q hQ i
  have hF := (hQ.frob i).1
  have hτ := hQ.tame i
  have hτF : Q.τ i ∈ Gal F := (Subgroup.mem_inf.1 hτ.1).2
  have hτI : Q.τ i ∈ Ine (Q.P i) := (Subgroup.mem_inf.1 hτ.1).1
  have hφloc : Q.φ i ∈ AutomorphyLiftingStatement.loc F (Q.P i) := Subgroup.mem_inf.2 ⟨frob_dec (hQ.max i) (hQ.frob i), hF⟩
  have hτloc : Q.τ i ∈ AutomorphyLiftingStatement.loc F (Q.P i) :=
    Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer (Q.P i) hτI, hτF⟩
  exact ⟨(Subgroup.mem_inf.1 (hQ.split i hφloc)).1, (Subgroup.mem_inf.1 (hQ.split i hτloc)).1, hF, hτF⟩

theorem div_holds : T.Div := by
  intro l _ E' c k w z hw hz
  by_cases hck : k < c
  · rw [Ideal.Quotient.eq_zero_iff_mem, Nat.sub_eq_zero_of_le hck.le, pow_zero, Ideal.span_singleton_one]
    trivial
  push_neg at hck
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz ⊢
  obtain ⟨u, hu⟩ := hz
  have hl0 : ((l : OE E') : Ql l) ≠ 0 := by simpa using l_ne
  have hlpos : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 l_ne
  apply dvd_of_norm (by simpa using pow_ne_zero (k - c) hl0)
  have h1 : ‖(w : Ql l)‖ * ‖(z : Ql l)‖ = ‖(l : Ql l)‖ ^ k * ‖(u : Ql l)‖ := by
    rw [← norm_mul, ← norm_pow, ← norm_mul]; congr 1; exact_mod_cast congrArg (fun o : OE E' => (o : Ql l)) hu
  have hu1 := nle u
  have hwpos : 0 < ‖(w : Ql l)‖ := lt_of_lt_of_le (pow_pos hlpos c) hw
  push_cast; rw [norm_pow]
  have hk : ‖(l : Ql l)‖ ^ k = ‖(l : Ql l)‖ ^ (k - c) * ‖(l : Ql l)‖ ^ c := by
    rw [← pow_add, Nat.sub_add_cancel hck]
  have h2 : ‖(w : Ql l)‖ * ‖(z : Ql l)‖ ≤ ‖(w : Ql l)‖ * ‖(l : Ql l)‖ ^ (k - c) := by
    rw [h1, hk]
    calc ‖(l : Ql l)‖ ^ (k - c) * ‖(l : Ql l)‖ ^ c * ‖(u : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (k - c) * ‖(l : Ql l)‖ ^ c * 1 :=
          mul_le_mul_of_nonneg_left hu1 (by positivity)
      _ ≤ ‖(l : Ql l)‖ ^ (k - c) * ‖(w : Ql l)‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := mul_comm _ _
  exact le_of_mul_le_mul_left h2 hwpos

end FramedDeformation.MembershipDivisibility
end
end
section

theorem FramedDeformation.NewtonHeckeAlgebra.newtonHecke_statement_holds : FramedDeformation.NewtonHeckeAlgebra.T.TaylorWilesNormCongruence := by
  intro p n q _ F L T Q hQ i hp
  have := hQ.max i
  exact FramedDeformation.PrimitiveRootResidueDvd.pow_dvd_card_residueField_sub_one (hQ.frob i) (fun g hg => (hQ.split i hg).2) hp

end
section

open CharactersWithLocalConditions

noncomputable section
namespace FramedDeformation.NormalClosureGalois₂

def ncl (N : Fld) : Fld := IntermediateField.normalClosure ℚ N Qb

theorem finiteDimensional_normalClosure (N : Fld) (h : FiniteDimensional ℚ N) : FiniteDimensional ℚ (ncl N) := by
  unfold ncl; infer_instance

theorem gal_normalClosure_le (N : Fld) : Gal (ncl N) ≤ Gal N := by
  intro h hh
  unfold Gal at hh ⊢
  rw [IntermediateField.mem_fixingSubgroup_iff] at hh ⊢
  exact fun x hx => hh x (IntermediateField.le_normalClosure N hx)

theorem conj_mem_gal_normalClosure (N : Fld) (s h : G) (hh : h ∈ Gal (ncl N)) : s * h * s⁻¹ ∈ Gal (ncl N) := by
  unfold Gal at hh ⊢
  rw [IntermediateField.mem_fixingSubgroup_iff] at hh ⊢
  intro x hx
  have hq : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  have hn : Normal ℚ (ncl N) := @normalClosure.normal ℚ N Qb _ _ _ _ _ hq
  have e := (IntermediateField.normal_iff_forall_map_eq'.mp hn) s⁻¹
  have hx' : s⁻¹ x ∈ ncl N := by
    rw [← e]; exact ⟨x, hx, rfl⟩
  have := hh _ hx'
  simp only [AlgEquiv.mul_apply]
  rw [this]
  simp

end FramedDeformation.NormalClosureGalois₂
end
end
section

open CharactersWithLocalConditions

noncomputable section
namespace FramedDeformation.NewtonHeckeAlgebra

theorem den_holds : FramedDeformation.NewtonHeckeAlgebra.T.Den := by
  intro l _ E m D q Q C I φ H b g hg
  obtain ⟨N, hN, ht⟩ := H.tcont b
  obtain ⟨i, hi⟩ := H.dense g hg (FramedDeformation.NormalClosureGalois₂.ncl N) (FramedDeformation.NormalClosureGalois₂.finiteDimensional_normalClosure N hN)
  refine ⟨MvPolynomial.X (Sum.inl i), fun v => ?_⟩
  rw [(H.frob i).2]
  have h1 : g * φ i ∈ Gal (FramedDeformation.NormalClosureGalois₂.ncl N) := by
    have := inv_mem hi
    simpa [mul_inv_rev, inv_inv] using this
  have h2 : φ i * g ∈ Gal (FramedDeformation.NormalClosureGalois₂.ncl N) := by
    have := FramedDeformation.NormalClosureGalois₂.conj_mem_gal_normalClosure N (φ i) (g * φ i) h1
    simpa [mul_assoc] using this
  have h3 : φ i * g ∈ Gal D.L := mul_mem (H.frob i).1 hg
  obtain ⟨v', hv'⟩ := ht (φ i)⁻¹ (inv_mem (H.frob i).1) (φ i * g) ⟨h3, FramedDeformation.NormalClosureGalois₂.gal_normalClosure_le N h2⟩ v
  refine ⟨v', ?_⟩
  rw [inv_mul_cancel_left] at hv'
  exact hv'

end FramedDeformation.NewtonHeckeAlgebra
end

end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section

theorem FramedDeformation.NewtonHeckeAlgebra.xiN_holds (hQv : FramedDeformation.NewtonHeckeAlgebra.T.TaylorWilesNormCongruence) : FramedDeformation.NewtonHeckeAlgebra.T.XiN := by
  intro l _ E m D C hD a q Q n I φ H E' hE k b K x t η ε' e' hy i
  obtain ⟨-, hQ, hkn, -, -, -, -, -, hu, -, hsep⟩ := hy
  have hl : (l : Zb) ∉ Q.P i := hD.ell (Q.P i) (hQ.max i) (hQ.out i)
  have hd := hQv l n q D.F D.L D.T Q hQ i hl
  exact ⟨FramedDeformation.IntegralNormBounds.wv t i,
    FramedDeformation.IntegralNormBounds.x_xi x t hu _ (FramedDeformation.IntegralNormBounds.q_one x hkn _ hd) i,
    FramedDeformation.IntegralNormBounds.pow_norm_le_norm_wv t i a (hsep i)⟩

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace FramedDeformation.NewtonSubmodule
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.NewtonIdentitiesWithLoss
variable {l : ℕ} [Fact l.Prime]

abbrev Sp (E' : Cf l) (r : ℕ) : Submodule (OE E') (Ql l) := Submodule.span (OE E') {(l : Ql l) ^ r}

theorem mem_Sp_iff_exists_pow_mul {E' : Cf l} {r : ℕ} {x : Ql l} : x ∈ Sp E' r ↔ ∃ c : OE E', x = (l : Ql l) ^ r * c := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, by rw [Algebra.smul_def, mul_comm]; rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, by rw [Algebra.smul_def, mul_comm]; rfl⟩

theorem mem_of_factorial_mul_mem (E' : Cf l) (N m k : ℕ) (hk : k ≤ m) (d : Ql l)
    (h : ((k.factorial : ℕ) : Ql l) * d ∈ Sp E' (N + m)) : d ∈ Sp E' N := by
  obtain ⟨a, ha⟩ := mem_Sp_iff_exists_pow_mul.1 h
  have hp : l.Prime := Fact.out
  set v := k.factorial.factorization l with hvdef
  set u := k.factorial / l ^ v with hudef
  have hv : v ≤ m := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [v]
    · have := padicValNat_factorial_lt_of_ne_zero l hk0.ne'
      rw [hvdef, Nat.factorization_def _ hp]; omega
  have hcop : l.Coprime u := Nat.coprime_ordCompl hp (Nat.factorial_ne_zero k)
  have hku : k.factorial = l ^ v * u := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hnu : ‖((u : ℕ) : Ql l)‖ = 1 := by
    have : ((u : ℕ) : Ql l) = ((u : ℚ_[l]) : Ql l) := by simp
    rw [this, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff.2 hcop]
  have hU : IsUnit ((u : ℕ) : OE E') := unit_iff.2 (by push_cast; rw [hnu]; norm_num)
  obtain ⟨w, hw⟩ := hU.exists_left_inv
  have hw' : (w : Ql l) * (u : Ql l) = 1 := by have := congrArg Subtype.val hw; simpa using this
  have hl : (l : Ql l) ≠ 0 := l_ne
  have e1 : (l : Ql l) ^ v * ((u : Ql l) * d) = (l : Ql l) ^ v * ((l : Ql l) ^ (N + (m - v)) * a) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add]
    have : v + (N + (m - v)) = N + m := by omega
    rw [this, ← ha, hku]; push_cast; ring
  have e2 := mul_left_cancel₀ (pow_ne_zero v hl) e1
  refine mem_Sp_iff_exists_pow_mul.2 ⟨(l : OE E') ^ (m - v) * a * w, ?_⟩
  calc d = (w : Ql l) * ((u : Ql l) * d) := by rw [← mul_assoc, hw', one_mul]
    _ = _ := by rw [e2]; push_cast; ring


theorem mk_iff {E' : Cf l} {r : ℕ} (a b : OE E') : mkT E' r a = mkT E' r b ↔ ((a : Ql l) - b) ∈ Sp E' r := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton', mem_Sp_iff_exists_pow_mul]
  constructor
  · rintro ⟨c, hc⟩; have e := congrArg Subtype.val hc; push_cast at e; exact ⟨c, by rw [← e]; ring⟩
  · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext (by push_cast; rw [hc]; ring)⟩

theorem eig {m : ℕ} (B : Matrix (Fin m) (Fin m) (Ql l)) :
    ∃ M : Multiset (Ql l), B.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M ∧ Multiset.card M = m := by
  refine ⟨B.charpoly.roots, (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (Matrix.charpoly_monic _) IsAlgClosed.card_roots_eq_natDegree).symm, ?_⟩
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem ps_M (M : Multiset (Ql l)) (j : ℕ) : ps (fun x : M.ToType => x.fst) j = (M.map (· ^ j)).sum := by
  unfold ps
  rw [Finset.sum_eq_multiset_sum]
  conv_rhs => rw [← Multiset.map_univ_coe M]
  rw [Multiset.map_map]; rfl

theorem es_toType_eq_esymm (M : Multiset (Ql l)) (k : ℕ) : es (fun x : M.ToType => x.fst) k = M.esymm k := by
  unfold es
  exact (MvPolynomial.aeval_esymm_eq_multiset_esymm M.ToType (Ql l) k (fun x : M.ToType => x.fst)).trans
    (by rw [Multiset.map_univ_coe])

theorem tr_M {m : ℕ} {B : Matrix (Fin m) (Fin m) (Ql l)} {M : Multiset (Ql l)} (h : B.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M)
    (j : ℕ) : (B ^ j).trace = (M.map (· ^ j)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ h j, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C]

theorem prod_eq {m : ℕ} (t : Fin m → Ql l) :
    ∏ s, (X - C (t s)) = ((Finset.univ.val.map t).map fun a => X - C a).prod := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

theorem es_eq_esymm_map {m : ℕ} (t : Fin m → Ql l) (k : ℕ) : es t k = (Finset.univ.val.map t).esymm k := by
  unfold es
  exact MvPolynomial.aeval_esymm_eq_multiset_esymm _ _ k t

theorem es_coe_eq_coe_es {E' : Cf l} {m : ℕ} (t : Fin m → OE E') (k : ℕ) :
    es (fun s => (t s : Ql l)) k = ((es t k : OE E') : Ql l) := by
  simp [es, MvPolynomial.esymm]

end FramedDeformation.NewtonSubmodule
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace FramedDeformation.NewtonCongruence
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.NewtonIdentitiesWithLoss FramedDeformation.NewtonSubmodule
variable {l : ℕ} [Fact l.Prime]

theorem cong (E' : Cf l) (m N : ℕ) (A : Matrix (Fin m) (Fin m) (OE E')) (t : Fin m → OE E')
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ m → (((A ^ j).trace : OE E') : Ql l) - ∑ s, ((t s : OE E') : Ql l) ^ j ∈ Sp E' (N + m))
    (n : ℕ) : ((A.charpoly.coeff n : OE E') : Ql l) - (((∏ s, (X - C (t s))).coeff n : OE E') : Ql l) ∈ Sp E' N := by
  set f := (OE E').subtype
  set B := A.map f
  set t' : Fin m → Ql l := fun s => (t s : Ql l)
  have h1 : ((A.charpoly.coeff n : OE E') : Ql l) = B.charpoly.coeff n := by
    rw [Matrix.charpoly_map, Polynomial.coeff_map]; rfl
  have h2 : (((∏ s, (X - C (t s))).coeff n : OE E') : Ql l) = (∏ s, (X - C (t' s))).coeff n := by
    have : (∏ s, (X - C (t s))).map f = ∏ s, (X - C (t' s)) := by
      simp [Polynomial.map_prod, t', f]
    rw [← this, Polynomial.coeff_map]; rfl
  rw [h1, h2]
  obtain ⟨M, hM, hc⟩ := eig B
  have hP : ∏ s, (X - C (t' s)) = ((Finset.univ.val.map t').map fun a => X - C a).prod := prod_eq t'
  have hc' : Multiset.card (Finset.univ.val.map t') = m := by simp
  by_cases hn : n ≤ m
  · rw [hM, hP, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.prod_X_sub_C_coeff M (hc ▸ hn), Multiset.prod_X_sub_C_coeff _ (hc'.symm ▸ hn),
      hc, hc', ← es_toType_eq_esymm, ← es_eq_esymm_map, ← mul_sub]
    refine sgn_mem _ _ (mem_of_factorial_mul_mem E' N m (m - n) (Nat.sub_le _ _) _ ?_)
    refine key (Sp E' (N + m)) _ t' m (fun i hi hi' => ?_) (fun i => ?_) (fun i => ?_) (m - n) (Nat.sub_le _ _)
    · rw [ps_M, ← tr_M hM]
      have e : (B ^ i).trace = (((A ^ i).trace : OE E') : Ql l) := by
        rw [← Matrix.map_pow, ← AddMonoidHom.map_trace f]; rfl
      rw [e]; exact h i hi hi'
    · refine ⟨(A ^ i).trace, ?_⟩
      rw [ps_M, ← tr_M hM, ← Matrix.map_pow, ← AddMonoidHom.map_trace f]; rfl
    · exact ⟨es t i, (es_coe_eq_coe_es t i).symm⟩
  · have d1 : B.charpoly.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    have d2 : (∏ s, (X - C (t' s))).coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [hP, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hc']; omega)
    rw [d1, d2, sub_zero]; exact Submodule.zero_mem _

end FramedDeformation.NewtonCongruence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace FramedDeformation.NewtonHeckeAlgebra
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.NewtonIdentitiesWithLoss FramedDeformation.NewtonSubmodule FramedDeformation.NewtonCongruence

theorem newton_identities_with_loss : FramedDeformation.NewtonHeckeAlgebra.T.Nwt := by
  intro l _ E' m N A t hA
  choose A' hA' using fun i j => Ideal.Quotient.mk_surjective (A i j)
  have hAe : A = (Matrix.of A').map (mkT E' (N + m)) := by ext i j; simp [hA']
  rw [hAe] at hA ⊢
  have hr : ((Matrix.of A').map (mkT E' (N + m))).map (rdc E' (Nat.le_add_right N m)) =
      (Matrix.of A').map (mkT E' N) := by
    ext i j; simp [rdc, Ideal.Quotient.factor_mk]
  have hp : ∏ s, (X - C (mkT E' N (t s))) = (∏ s, (X - C (t s))).map (mkT E' N) := by
    simp [Polynomial.map_prod]
  rw [hr, Matrix.charpoly_map, hp]
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_map, mk_iff]
  refine cong E' m N (Matrix.of A') t (fun j hj hj' => ?_) n
  have e := hA j hj hj'
  rw [← Matrix.map_pow, ← AddMonoidHom.map_trace (mkT E' (N + m))] at e
  have e2 := (mk_iff _ _).1 e
  push_cast at e2
  exact e2

end FramedDeformation.NewtonHeckeAlgebra

end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.RepresentationMatrixPowers
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NewtonHeckeAlgebra
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem tri (k : ℕ) : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ two_pos]

theorem filt_zero {s : Fin m} (hs : s.val = 0) :
    (Finset.univ : Finset (Fin m)).filter (fun t => t ≤ s) = ({s} : Finset (Fin m)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert, Fin.le_def,
    Fin.ext_iff]
  omega

theorem filt_succ {s s' : Fin m} (hs : s.val = s'.val + 1) :
    (Finset.univ : Finset (Fin m)).filter (fun t => t ≤ s) =
      insert s ((Finset.univ : Finset (Fin m)).filter (fun t => t ≤ s')) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert, Fin.le_def,
    Fin.ext_iff]
  omega

theorem key_u (E : Cf l) (I : Type) {q : ℕ} (q₀ : ℕ) (i : Fin q) (lam : THk E I q m →ₐ[OE E] Ql l)
    (c : Fin m → Ql l)
    (hU : ∀ k : Fin m, (q₀ : Ql l) ^ (k.val * (k.val + 1) / 2) * lam (uI (i, k)) =
      ∏ s ∈ Finset.univ.filter (· ≤ k), c s)
    (hq : (q₀ : Ql l) ≠ 0 ∨ m ≤ 1) (s : Fin m) :
    (q₀ : Ql l) ^ s.val * lam (uI (i, s)) = c s * lam (uPrev i s) := by
  by_cases h0 : s.val = 0
  · have h1 := hU s
    rw [filt_zero h0, Finset.prod_singleton, h0] at h1
    simp only [uPrev, h0, dif_pos, map_one, mul_one, pow_zero, one_mul] at h1 ⊢
    simpa using h1
  · obtain ⟨k, hk⟩ : ∃ k, s.val = k + 1 := ⟨s.val - 1, by omega⟩
    have hq' : (q₀ : Ql l) ≠ 0 := hq.resolve_right (by have := s.2; omega)
    let s' : Fin m := ⟨k, by have := s.2; omega⟩
    have h1 := hU s
    have h2 : (q₀ : Ql l) ^ (k * (k + 1) / 2) * lam (uI (i, s')) = ∏ t ∈ Finset.univ.filter (· ≤ s'), c t := hU s'
    rw [filt_succ (s' := s') hk, Finset.prod_insert (by simp [s', Fin.le_def, hk])] at h1
    have he : (⟨s.val - 1, by omega⟩ : Fin m) = s' := Fin.ext (by show s.val - 1 = k; omega)
    have hp : uPrev i s = (uI (i, s') : THk E I q m) := by simp only [uPrev, dif_neg h0, he]
    rw [hp]
    apply mul_left_cancel₀ (pow_ne_zero (k * (k + 1) / 2) hq')
    rw [hk, tri] at h1
    calc (q₀ : Ql l) ^ (k * (k + 1) / 2) * ((q₀ : Ql l) ^ s.val * lam (uI (i, s)))
        = (q₀ : Ql l) ^ (k * (k + 1) / 2 + (k + 1)) * lam (uI (i, s)) := by rw [hk, pow_add]; ring
      _ = c s * ∏ t ∈ Finset.univ.filter (· ≤ s'), c t := h1
      _ = _ := by rw [← h2]; ring

theorem xi_zero (E : Cf l) (I : Type) {q : ℕ} (i : Fin q) (hm : 1 < m) : (xiI 0 i : THk E I q m) = 0 := by
  unfold xiI
  apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin m))
  apply Finset.prod_eq_zero (i := (⟨1, hm⟩ : Fin m)) (by simp [Fin.ext_iff])
  simp [uPrev]

theorem map_Pd_eq_mul_sum_pow (E : Cf l) (I : Type) {q : ℕ} (q₀ : ℕ) (i : Fin q) (lam : THk E I q m →ₐ[OE E] Ql l)
    (c : Fin m → Ql l) (hk : ∀ s : Fin m, (q₀ : Ql l) ^ s.val * lam (uI (i, s)) = c s * lam (uPrev i s))
    (j : ℕ) (w : Bool) :
    lam (PowerSumNumerator E I q₀ i j w) = lam (HeckeDenominatorPower E I i j) * ∑ s, lam (if w then dI (i, s) else 1) * c s ^ j := by
  simp only [PowerSumNumerator, HeckeDenominatorPower, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hC : lam (MvPolynomial.C ((q₀ : OE E) ^ s.val) * uI (i, s)) = c s * lam (uPrev i s) := by
    rw [map_mul, ← hk s]; congr 1
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; simp
  rw [map_mul, map_mul, map_pow, hC, map_prod, map_prod,
    ← Finset.mul_prod_erase Finset.univ (fun s' => lam (uPrev i s' ^ j)) (Finset.mem_univ s)]
  simp only [map_pow]; ring

theorem tr_pow_c {n : ℕ} (A : Matrix (Fin n) (Fin n) (Ql l)) (c : Fin n → Ql l)
    (h : A.charpoly = ∏ s, (Polynomial.X - Polynomial.C (c s))) (j : ℕ) : (A ^ j).trace = ∑ s, c s ^ j := by
  have h' : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Finset.univ.val.map c) := by
    rw [h, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]; rfl
  rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ h' j, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C,
    Multiset.map_map]; rfl

theorem gen_mul {H : Subgroup G} {r : Rep m (Ol l)} (h : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    (gen r (a * b)).val = (gen r a).val * (gen r b).val := by
  simp only [gen, h a ha b hb, map_mul, Units.val_mul]

theorem gen_pow {H : Subgroup G} {r : Rep m (Ol l)} (h : IsHom H r) {a : G} (ha : a ∈ H) (j : ℕ) :
    (gen r (a ^ j)).val = (gen r a).val ^ j := by
  induction j with
  | zero =>
    have h1 := h 1 H.one_mem 1 H.one_mem
    simp only [mul_one] at h1
    have h2 : r 1 = 1 := by simpa using h1
    simp [gen, h2]
  | succ j ih => rw [pow_succ, gen_mul h (H.pow_mem ha j) ha, ih, pow_succ]

end FramedDeformation.RepresentationMatrixPowers
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.BaseChangeEigenvector
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NewtonHeckeAlgebra FramedDeformation.RepresentationMatrixPowers
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem tmul_inj (E : Cf l) (M : Type) [AddCommGroup M] [Module (OE E) M] [Module.Free (OE E) M] :
    Function.Injective (fun v : M => (1 : Ql l) ⊗ₜ[OE E] v) := by
  have hf : Function.Injective (Algebra.linearMap (OE E) (Ql l)) := fun a b h => Subtype.ext h
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := M) _ hf
  intro a b h
  apply (TensorProduct.lid (OE E) M).symm.injective
  apply hi
  simpa [TensorProduct.lid_symm_apply] using h

theorem one_tmul_apply_eq_baseChange (E : Cf l) {M : Type} [AddCommGroup M] [Module (OE E) M] (f : Module.End (OE E) M) (v : M) :
    (1 : Ql l) ⊗ₜ[OE E] f v = f.baseChange (Ql l) ((1 : Ql l) ⊗ₜ[OE E] v) :=
  (LinearMap.baseChange_tmul _ _ _).symm

theorem eig_case (E : Cf l) (D : GlobalLiftingData l E m) {q : ℕ} (Q : TaylorWilesPrimes q) (C : LocalRepCondition l m) (I : Type) (φ : I → G)
    (H : DefiniteHeckeModuleLevel E D Q C I φ) (i : Fin q) (hφ : Q.φ i ∈ Gal D.L) (hτ : Q.τ i ∈ Gal D.L) (j : ℕ) (b : Bool)
    (g : G) (hg : g = if b then Q.τ i * (Q.φ i)⁻¹ ^ j else (Q.φ i)⁻¹ ^ j)
    (x : H.Xc) (hirr : Irr (Gal D.L) (gen (H.r x))) (lam : THk E I q m →ₐ[OE E] Ql l) (w : Ql l ⊗[OE E] H.M)
    (hw : w ∈ H.W x)
    (he : ∀ p, (H.act p).baseChange (Ql l) w = lam p • w) :
    (H.act (xiI (residueCardinality D.F (Q.P i)) i * ∏ k : Fin m, uI (i, k)) * H.t g * H.act (HeckeDenominatorPower E I i j)).baseChange (Ql l) w =
      (H.act (xiI (residueCardinality D.F (Q.P i)) i * ∏ k : Fin m, uI (i, k)) * H.act (PowerSumNumerator E I (residueCardinality D.F (Q.P i)) i j b)).baseChange (Ql l) w := by
  have hφi : (Q.φ i)⁻¹ ∈ Gal D.L := (Gal D.L).inv_mem hφ
  have hgL : g ∈ Gal D.L := by
    subst hg; cases b
    · exact (Gal D.L).pow_mem hφi j
    · exact (Gal D.L).mul_mem hτ ((Gal D.L).pow_mem hφi j)
  simp only [LinearMap.baseChange_mul, Module.End.mul_apply, he, map_smul]
  by_cases hΞ : lam (xiI (residueCardinality D.F (Q.P i)) i * ∏ k : Fin m, uI (i, k)) = 0
  · have hc : (H.act (xiI (residueCardinality D.F (Q.P i)) i * ∏ k : Fin m, uI (i, k))).baseChange (Ql l) ((H.t g).baseChange (Ql l) w) =
        (H.t g).baseChange (Ql l) ((H.act (xiI (residueCardinality D.F (Q.P i)) i * ∏ k : Fin m, uI (i, k))).baseChange (Ql l) w) := by
      rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, ← H.comm, LinearMap.baseChange_mul,
        Module.End.mul_apply]
    rw [hc, he, hΞ]; simp
  by_cases hw0 : w = 0
  · subst hw0; simp
  have hΞ2 : lam (xiI (residueCardinality D.F (Q.P i)) i) ≠ 0 ∧ ∀ k : Fin m, lam (uI (i, k)) ≠ 0 := by
    rw [map_mul, map_prod] at hΞ
    refine ⟨left_ne_zero_of_mul hΞ, fun k => ?_⟩
    exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hΞ) k (Finset.mem_univ k)
  obtain ⟨c, hcp, htr, hU⟩ := H.tame x hirr lam i ⟨w, hw, hw0, he⟩ hΞ2.1 hΞ2.2
  have hq : ((residueCardinality D.F (Q.P i) : ℕ) : Ql l) ≠ 0 ∨ m ≤ 1 := by
    by_cases hm : m ≤ 1
    · exact Or.inr hm
    · left; intro h0
      have h0' : residueCardinality D.F (Q.P i) = 0 := by exact_mod_cast h0
      apply hΞ2.1; rw [h0', xi_zero E I i (by omega), map_zero]
  have hP := map_Pd_eq_mul_sum_pow E I _ i lam c (key_u E I _ i lam c hU hq) j b
  have hom := (H.cont x).1
  rw [H.tr g hgL x w hw, map_smul, he, hP]
  have htg : (gen (H.r x) g).val.trace = ∑ s, lam (if b then dI (i, s) else 1) * c s ^ j := by
    subst hg; cases b
    · simp only [if_false, Bool.false_eq_true, map_one, one_mul]
      rw [gen_pow hom hφi j]; exact tr_pow_c _ c hcp j
    · simp only [if_true]
      rw [gen_mul hom hτ ((Gal D.L).pow_mem hφi j), gen_pow hom hφi j]; exact htr j
  rw [htg]; simp only [smul_smul]
  congr 1; ring

end FramedDeformation.BaseChangeEigenvector
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.OperatorIdentitySplitting
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NewtonHeckeAlgebra FramedDeformation.RepresentationMatrixPowers FramedDeformation.BaseChangeEigenvector FramedDeformation.HeckeOperatorIdentities
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem mul_self_mul_mul_of_commute {R : Type} [Monoid R] (a t w : R) (h1 : t * a = a * t) (h2 : w * a = a * w) :
    a * a * t * w = a * t * w * a := by
  calc a * a * t * w = a * (a * t) * w := by simp only [mul_assoc]
    _ = a * (t * a) * w := by rw [h1]
    _ = a * t * (a * w) := by simp only [mul_assoc]
    _ = a * t * (w * a) := by rw [h2]
    _ = a * t * w * a := by simp only [mul_assoc]

theorem pow_split {R : Type} [CommRing R] (S A B : R) (n : ℕ) (h : S = A * B) :
    S ^ (n + 1) = A * (B * S ^ n) := by
  subst h; ring

theorem z_split (E : Cf l) (I : Type) {q : ℕ} (F : Fld) (P : Fin q → Ideal Zb) (i : Fin q) :
    ∃ R : THk E I q m, (zF F P : THk E I q m) = (xiI (residueCardinality F (P i)) i * ∏ k : Fin m, uI (i, k)) * R := by
  have hq : 0 < q := i.pos
  have hN : q * m.factorial = (q * m.factorial - 1) + 1 := by
    have := Nat.mul_pos hq (Nat.factorial_pos m); omega
  have h := (Finset.mul_prod_erase Finset.univ
    (fun k : Fin q => (xiI (residueCardinality F (P k)) k * clearedEigenvalueDiscriminant (residueCardinality F (P k)) k * ∏ k' : Fin m, uI (k, k') : THk E I q m))
    (Finset.mem_univ i)).symm
  unfold zF
  rw [hN, pow_split _ (xiI (residueCardinality F (P i)) i * ∏ k : Fin m, uI (i, k))
    (clearedEigenvalueDiscriminant (residueCardinality F (P i)) i * ∏ k ∈ Finset.univ.erase i,
      (xiI (residueCardinality F (P k)) k * clearedEigenvalueDiscriminant (residueCardinality F (P k)) k * ∏ k' : Fin m, uI (k, k'))) _ (by rw [h]; ring)]
  exact ⟨_, rfl⟩

theorem op_id (E : Cf l) (D : GlobalLiftingData l E m) {q : ℕ} (Q : TaylorWilesPrimes q) (C : LocalRepCondition l m) (I : Type) (φ : I → G)
    (H : DefiniteHeckeModuleLevel E D Q C I φ) (δ : Module.End (OE E) H.M)
    (hδ : ∀ x, ∃ d : Ql l, (¬ Irr (Gal D.L) (gen (H.r x)) → d = 0) ∧ ∀ w ∈ H.W x, δ.baseChange (Ql l) w = d • w)
    (i : Fin q) (hφ : Q.φ i ∈ Gal D.L) (hτ : Q.τ i ∈ Gal D.L) (j : ℕ) (b : Bool)
    (g : G) (hg : g = if b then Q.τ i * (Q.φ i)⁻¹ ^ j else (Q.φ i)⁻¹ ^ j) :
    H.act (zF D.F Q.P * zF D.F Q.P) * H.t g * H.act (HeckeDenominatorPower E I i j) * δ =
      H.act (zF D.F Q.P * zF D.F Q.P * PowerSumNumerator E I (residueCardinality D.F (Q.P i)) i j b) * δ := by
  obtain ⟨R, hR⟩ := z_split (m := m) E I D.F Q.P i
  have c1 : H.t g * H.act (zF D.F Q.P) = H.act (zF D.F Q.P) * H.t g := H.comm g _
  have c2 : H.act (HeckeDenominatorPower E I i j) * H.act (zF D.F Q.P) = H.act (zF D.F Q.P) * H.act (HeckeDenominatorPower E I i j) := by
    rw [← map_mul, ← map_mul, mul_comm]
  have e1 : H.act (zF D.F Q.P * zF D.F Q.P) * H.t g * H.act (HeckeDenominatorPower E I i j) =
      (H.act (zF D.F Q.P) * H.t g * H.act (HeckeDenominatorPower E I i j)) * H.act (zF D.F Q.P) := by
    rw [map_mul]; exact mul_self_mul_mul_of_commute _ _ _ c1 c2
  have e2 : H.act (zF D.F Q.P * zF D.F Q.P * PowerSumNumerator E I (residueCardinality D.F (Q.P i)) i j b) =
      (H.act (zF D.F Q.P) * H.act (PowerSumNumerator E I (residueCardinality D.F (Q.P i)) i j b)) * H.act (zF D.F Q.P) := by
    rw [← map_mul, ← map_mul]; congr 1; ring
  rw [e1, e2]
  have eF : H.act (zF D.F Q.P) * H.t g * H.act (HeckeDenominatorPower E I i j) =
      H.act R * (H.act (xiI (residueCardinality D.F (Q.P i)) i * ∏ k : Fin m, uI (i, k)) * H.t g * H.act (HeckeDenominatorPower E I i j)) := by
    rw [hR, mul_comm (xiI (residueCardinality D.F (Q.P i)) i * ∏ k : Fin m, uI (i, k)) R, map_mul]; simp only [mul_assoc]
  have eF' : H.act (zF D.F Q.P) * H.act (PowerSumNumerator E I (residueCardinality D.F (Q.P i)) i j b) =
      H.act R * (H.act (xiI (residueCardinality D.F (Q.P i)) i * ∏ k : Fin m, uI (i, k)) * H.act (PowerSumNumerator E I (residueCardinality D.F (Q.P i)) i j b)) := by
    rw [hR, mul_comm (xiI (residueCardinality D.F (Q.P i)) i * ∏ k : Fin m, uI (i, k)) R, map_mul]; simp only [mul_assoc]
  set F := H.act (zF D.F Q.P) * H.t g * H.act (HeckeDenominatorPower E I i j) with hF
  set F' := H.act (zF D.F Q.P) * H.act (PowerSumNumerator E I (residueCardinality D.F (Q.P i)) i j b) with hF'
  set A := H.act (zF D.F Q.P) with hA
  refine LinearMap.ext fun v => tmul_inj E H.M ?_
  show (1 : Ql l) ⊗ₜ[OE E] (F * A * δ) v = (1 : Ql l) ⊗ₜ[OE E] (F' * A * δ) v
  rw [one_tmul_apply_eq_baseChange, one_tmul_apply_eq_baseChange]
  have key : ⊤ ≤ LinearMap.eqLocus ((F * A * δ).baseChange (Ql l)) ((F' * A * δ).baseChange (Ql l)) := by
    rw [← H.top]
    refine iSup_le fun x => ?_
    intro w hw
    obtain ⟨d, hd0, hdw⟩ := hδ x
    rw [LinearMap.mem_eqLocus, LinearMap.baseChange_mul (F * A) δ, LinearMap.baseChange_mul (F' * A) δ,
      Module.End.mul_apply, Module.End.mul_apply, hdw w hw, map_smul, map_smul,
      LinearMap.baseChange_mul F A, LinearMap.baseChange_mul F' A, Module.End.mul_apply, Module.End.mul_apply]
    by_cases hirr : Irr (Gal D.L) (gen (H.r x))
    · congr 1
      refine (Submodule.span_le (p := LinearMap.eqLocus (F.baseChange (Ql l)) (F'.baseChange (Ql l)))).2 ?_
        (H.semi x hirr w hw)
      rintro u ⟨lam, hu, he⟩
      show F.baseChange (Ql l) u = F'.baseChange (Ql l) u
      rw [eF, eF', LinearMap.baseChange_mul (H.act R), LinearMap.baseChange_mul (H.act R), Module.End.mul_apply,
        Module.End.mul_apply,
        eig_case E D Q C I φ H i hφ hτ j b g hg x hirr lam u hu he]
    · rw [hd0 hirr, zero_smul, zero_smul]
  exact key Submodule.mem_top

end FramedDeformation.OperatorIdentitySplitting

theorem FramedDeformation.HeckeOperatorIdentities.gramOperatorIdentities_holds : FramedDeformation.HeckeOperatorIdentities.T.GramOperatorIdentities := by
  intro l _ E m D q Q C I φ H δ hδ i hφ hτ j
  exact ⟨FramedDeformation.OperatorIdentitySplitting.op_id E D Q C I φ H δ hδ i hφ hτ j true _ rfl,
    FramedDeformation.OperatorIdentitySplitting.op_id E D Q C I φ H δ hδ i hφ hτ j false _ rfl⟩

end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.HeckeAlgebraCommutative
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem end_eq_zero_of_baseChange_eq_zero {E : Cf l} {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G}
    (H : DefiniteHeckeModuleLevel E D Q C I φ) (f : Module.End (OE E) H.M) (hf : f.baseChange (Ql l) = 0) : f = 0 := by
  have hinj : Function.Injective (fun v : H.M => (1 : Ql l) ⊗ₜ[OE E] v) := by
    have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := H.M)
      (Algebra.linearMap (OE E) (Ql l)) (fun a b h => Subtype.ext h)
    intro v w h
    apply (TensorProduct.lid (OE E) H.M).symm.injective
    apply h1
    simpa using h
  ext v
  apply hinj
  have := congrArg (fun F => F ((1 : Ql l) ⊗ₜ[OE E] v)) hf
  simpa [LinearMap.baseChange_tmul] using this

theorem tComm {E : Cf l} {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G}
    (H : DefiniteHeckeModuleLevel E D Q C I φ) (g h : G) (hg : g ∈ Gal D.L) (hh : h ∈ Gal D.L) : H.t g * H.t h = H.t h * H.t g := by
  rw [← sub_eq_zero]
  apply end_eq_zero_of_baseChange_eq_zero H
  refine LinearMap.ext fun w => ?_
  have hw : w ∈ ⨆ x, H.W x := by rw [H.top]; exact Submodule.mem_top
  refine Submodule.iSup_induction H.W (motive := fun w => _ = (0 : Module.End (Ql l) _) w) hw ?_ ?_ ?_
  · intro x w hw
    have h1 := H.tr g hg x
    have h2 := H.tr h hh x
    simp only [LinearMap.baseChange_sub, LinearMap.baseChange_mul, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.zero_apply, h1 w hw, h2 w hw, LinearMap.map_smul, smul_smul, mul_comm, sub_self]
  · simp
  · intro a b ha hb
    rw [map_add, ha, hb]; simp

end FramedDeformation.HeckeAlgebraCommutative
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TruncationLiftBounds
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.TruncationLift
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem nr_mk {E' : Cf l} {K : ℕ} {o o' : OE E'} (h : mkT E' K o = mkT E' K o') :
    ‖(o : Ql l) - o'‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have h1 : o - o' ∈ Ideal.span {(l : OE E') ^ K} := Ideal.Quotient.eq.1 h
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h1
  have h2 : (o : Ql l) - o' = (y : Ql l) * (l : Ql l) ^ K := by
    have := congrArg (fun z : OE E' => (z : Ql l)) hy.symm
    push_cast at this; exact this
  rw [h2, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (LocalLiftingRing.nle y)

theorem mk_truncationLift {E' : Cf l} {K : ℕ} (z : Trc E' K) : mkT E' K (truncationLift₂ z) = z :=
  Function.surjInv_eq Ideal.Quotient.mk_surjective z

theorem norm_sub_matrixLift_le {E' : Cf l} {K : ℕ} (A : Matrix (Fin m) (Fin m) (Trc E' K)) (i j : Fin m) (o : OE E')
    (h : mkT E' K o = A i j) : ‖(o : Ql l) - lf A i j‖ ≤ ‖(l : Ql l)‖ ^ K :=
  nr_mk (h.trans (mk_truncationLift _).symm)

theorem matrixLift_small {E' : Cf l} {K : ℕ} (A : Matrix (Fin m) (Fin m) (Trc E' K)) : CrystallineBox.Small 0 (lf A) := by
  intro i j
  simpa [lf] using LocalLiftingRing.nle (truncationLift₂ (A i j))

theorem matrixLift_mul_sub_small {E' : Cf l} {K : ℕ} (A B : Matrix (Fin m) (Fin m) (Trc E' K)) :
    CrystallineBox.Small K (lf (A * B) - lf A * lf B) := by
  intro i j
  have h : (lf A * lf B) i j = ((∑ s, truncationLift₂ (A i s) * truncationLift₂ (B s j) : OE E') : Ql l) := by
    simp [lf, Matrix.mul_apply]
  rw [Matrix.sub_apply, h]
  refine nr_mk ?_
  rw [mk_truncationLift, map_sum, Matrix.mul_apply]
  simp [mk_truncationLift]

end FramedDeformation.TruncationLiftBounds
end
end
