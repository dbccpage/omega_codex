import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.BlockPath
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.EigenvalueSeparation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.WeightInTower
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem le_of_tower₉ {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨d, hd⟩ := hs; exact ih.trans hd.2.2.2.1

theorem gal_anti {K K' : Fld} (h : K ≤ K') : Gal K' ≤ Gal K := fun g hg x => hg ⟨x, h x.2⟩

theorem plusSubfield_le₃ (K : Fld) : kp K ≤ K := inf_le_left

theorem nf_of_fd {K : Fld} (h : Fd K) : NumberField K := by
  haveI := h.1.fd; exact {}

theorem irr_of_span {L' : Fld} (R : Rep m (Ol l)) (S : Set G) (hS : S ⊆ Gal L')
    (hsp : Submodule.span (Ql l) ((fun g => (gen R g).val) '' S) = ⊤) : Irr (Gal L') (gen R) := by
  intro V hV
  have key : ∀ M : Matrix (Fin m) (Fin m) (Ql l), ∀ v ∈ V, M *ᵥ v ∈ V := by
    intro M v hv
    have hM : M ∈ Submodule.span (Ql l) ((fun g => (gen R g).val) '' S) := hsp ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact hV g (hS hg) v hv
    | zero => simp [V.zero_mem]
    | add x y _ _ hx hy => rw [Matrix.add_mulVec]; exact V.add_mem hx hy
    | smul a x _ hx => rw [Matrix.smul_mulVec]; exact V.smul_mem a hx
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff V).1 h0
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc; push_neg at hc; exact hv0 (funext hc)
  rw [eq_top_iff]
  intro w _
  have : (Matrix.of fun a b => if b = i then w a / v i else 0) *ᵥ v = w := by
    funext a; simp [Matrix.mulVec, dotProduct, ite_mul, hi]
  rw [← this]; exact key _ v hv

theorem ext_emb {K : Fld} (τ : K →+* ℂ) : ∃ φ : Qb →+* ℂ, rsC K φ = τ := by
  letI : Algebra K ℂ := τ.toAlgebra
  haveI : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  refine ⟨(IsAlgClosed.lift : Qb →ₐ[K] ℂ).toRingHom, ?_⟩
  ext x; exact (IsAlgClosed.lift : Qb →ₐ[K] ℂ).commutes x

theorem restrictEmbedding_comp_inclusion {K K' : Fld} (h : K ≤ K') (φ : Qb →+* ℂ) :
    (rsC K' φ).comp (IntermediateField.inclusion h).toRingHom = rsC K φ := by
  ext x; rfl

theorem wt_up {n : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (π : Cusp K (Fin n))
    (π' : Cusp K' (Fin n)) (wt : (K →+* ℂ) → Fin n → ℤ)
    (hinf : ∀ φ : Qb →+* ℂ, π'.inf (rsC K' φ) = π.inf (rsC K φ)) (hw : π.Wt wt) :
    π'.Wt (fun φ => wt (φ.comp (IntermediateField.inclusion h).toRingHom)) := by
  intro τ
  obtain ⟨φ, rfl⟩ := ext_emb τ
  show Antitone (wt ((rsC K' φ).comp _)) ∧ π'.inf (rsC K' φ) = _
  rw [restrictEmbedding_comp_inclusion, hinf]; exact hw _

theorem wt_down {n : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (π : Cusp K (Fin n))
    (π' : Cusp K' (Fin n)) (wt : (K →+* ℂ) → Fin n → ℤ)
    (hinf : ∀ φ : Qb →+* ℂ, π'.inf (rsC K' φ) = π.inf (rsC K φ))
    (hw : π'.Wt (fun φ => wt (φ.comp (IntermediateField.inclusion h).toRingHom))) : π.Wt wt := by
  intro τ
  obtain ⟨φ, rfl⟩ := ext_emb τ
  have := hw (rsC K' φ)
  simp only [restrictEmbedding_comp_inclusion] at this
  rw [← hinf]; exact this

end FramedDeformation.WeightInTower
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.PolarizationOfPairing
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem tr_aux {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K] (A : Matrix n n K) (X B : GL n K)
    (e : K) (he : e • (A * (X : Matrix n n K) * (B : Matrix n n K)ᵀ) = X) :
    e * A.trace = ((B⁻¹ : GL n K) : Matrix n n K).trace := by
  have hB : (B : Matrix n n K)ᵀ * ((B⁻¹ : GL n K) : Matrix n n K)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have hX : (X : Matrix n n K) * ((X⁻¹ : GL n K) : Matrix n n K) = 1 := Units.mul_inv X
  have h1 : e • A = (X : Matrix n n K) * ((B⁻¹ : GL n K) : Matrix n n K)ᵀ * ((X⁻¹ : GL n K) : Matrix n n K) := by
    rw [← he, Matrix.smul_mul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (B : Matrix n n K)ᵀ, hB, Matrix.one_mul, hX, Matrix.mul_one]
  have := congrArg Matrix.trace h1
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_units_conj X, Matrix.trace_transpose] at this
  exact this

theorem pol_kp_of_prg_of_conj {L : Fld} (R : Rep m (Ol l)) (c : G) (X : GL (Fin m) (Ol l)) (hL : Fd L)
    (hR : IsRep (Gal L) R) (hc : GreenbergWilesCohomology.Conj c) (hP : IsSymmetricPerfectPairing L c R X) : Pol (kp L) L (eps l) (gen R) := by
  have hom : ∀ a ∈ Gal L, ∀ b ∈ Gal L, gen R (a * b) = gen R a * gen R b := by
    intro a ha b hb; simp only [gen]; rw [hR.1 a ha b hb, map_mul]
  have one : gen R 1 = 1 := by
    have := hom 1 (one_mem _) 1 (one_mem _); rw [one_mul] at this; exact mul_eq_left.1 this.symm
  have inv : ∀ g ∈ Gal L, gen R g⁻¹ = (gen R g)⁻¹ := by
    intro g hg; apply eq_inv_of_mul_eq_one_left
    rw [← hom _ (inv_mem hg) _ hg, inv_mul_cancel, one]
  have key1 : ∀ g ∈ Gal L, eps l g ^ (m - 1) * (gen R (c * g * c)).val.trace = (gen R g⁻¹).val.trace := by
    intro g hg; rw [inv g hg]
    exact tr_aux _ (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X) (gen R g) _ (hP.2 g hg)
  obtain ⟨φ, hφ⟩ := hc
  have hcc : c * c = 1 := AlgEquiv.ext fun x => φ.injective (by simp [AlgEquiv.mul_apply, hφ])
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have hcF : c ∈ Gal (kp L) := by
    intro x
    exact (IntermediateField.mem_fixedField_iff _ _).1 (IntermediateField.mem_inf.1 x.2).2 c
      (Subgroup.subset_closure ⟨φ, hφ⟩)
  have hcL : c ∉ Gal L := hL.1.cx c ⟨φ, hφ⟩
  have two := hL.1.two
  have le : Gal L ≤ Gal (kp L) := WeightInTower.gal_anti (WeightInTower.plusSubfield_le₃ L)
  intro s hs hsL g hg
  have hscL : s * c ∈ Gal L := two s hs c hcF hsL hcL
  have hcg : c * g ∉ Gal L := fun h => hcL (by simpa [mul_assoc] using mul_mem h (inv_mem hg))
  have hcgc : c * g * c ∈ Gal L := two (c * g) (mul_mem hcF (le hg)) c hcF hcg hcL
  have e1 : s * g * s⁻¹ = (s * c) * (c⁻¹ * g * c) * (s * c)⁻¹ := by group
  rw [hci] at e1
  rw [e1, hom _ (mul_mem hscL hcgc) _ (inv_mem hscL), hom _ hscL _ hcgc, inv _ hscL, Units.val_mul,
    Units.val_mul, Matrix.trace_units_conj]
  exact key1 g hg

end FramedDeformation.PolarizationOfPairing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.DefiniteSystemTruncation
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def rdc (E' : Cf l) {k k' : ℕ} (h : k' ≤ k) : Trc E' k →+* Trc E' k' :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h))
abbrev mkT (E' : Cf l) (k : ℕ) : OE E' →+* Trc E' k := Ideal.Quotient.mk _
def trA (E' : Cf l) {J : Type} (H : Subgroup G) (r : J → G → Matrix (Fin m) (Fin m) (Ql l)) :
    Subalgebra (OE E') (J → Ql l) :=
  Algebra.adjoin (OE E') (Set.range fun g : H => fun j => (r j g).trace)
def trE (E' : Cf l) {J : Type} (H : Subgroup G) (r : J → G → Matrix (Fin m) (Fin m) (Ql l)) (g : H) :
    trA E' H r := ⟨fun j => (r j g).trace, Algebra.subset_adjoin ⟨g, rfl⟩⟩
def conditionalWord (u v : G) (c : Bool) (g : G) : G := u * (if c then g else 1) * v

namespace T
def Conv : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (iw : Prop) (L : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) wt
  (π' : Cusp L (Fin m)) (R R' : Rep m (Ol l)), Seed iw L ι wt π' R' → PolarisedHypothesesAwayFromEll L R R' →
  ∃ (B : Finset ℕ) (a : G → Ql l) (r r' : G → BlockMatrix₃ m (Ql l)), Pair True L B a r r' ∧ InertiallyConjugateAwayFromEll L B r r' ∧
    Ext L r R ∧ Ext L r' R' ∧ (∀ g ∈ Gal L, a g * eps l g ^ (m - 1) = 1) ∧
    ∀ P : Ideal Zb, P.IsMaximal → Off B P → Sph π' P
def InvUp : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (C : LocalRepCondition l m), C.Inv → (C.up).Inv True
def RepresentationFromTraces : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E : Cf l) (a : ℕ) (H : Subgroup G)
  (R' : G → Matrix (Fin m) (Fin m) (OE E)), FiniteDimensional ℚ_[l] E → 0 < m → IsHom H R' → R' 1 = 1 →
  (∃ g : Fin m × Fin m → G, (∀ i, g i ∈ H) ∧ ‖(l : Ql l)‖ ^ a ≤
    ‖(Matrix.of fun i i' => ((R' (g i * g i')).trace : Ql l)).det‖) →
  (∃ h ∈ H, ∃ t : Fin m → OE E, ‖(l : Ql l)‖ ^ a ≤ ‖(((R' h).charpoly.discr : OE E) : Ql l)‖ ∧
    (R' h).charpoly = ∏ i, (Polynomial.X - Polynomial.C (t i))) →
  ∃ (e s : ℕ) (u v : Fin s → G) (c : Fin s → Bool) (Φ : (Fin s → Ql l) → Matrix (Fin m) (Fin m) (Ql l)),
    ∀ (E' : Cf l) (hE : E ≤ E'), FiniteDimensional ℚ_[l] E' → ∀ (k M : ℕ), e ≤ k → e ≤ M → ∀ (J : Type) [Fintype J] (r : J → G → Matrix (Fin m) (Fin m) (Ql l))
      (θ : trA E H r →+* Trc E' k), (∀ j, IsHom H (r j) ∧ r j 1 = 1) →
      (∀ (o : OE E) x, θ (o • x) = mkT E' k ⟨o, hE o.2.1, o.2.2⟩ * θ x) →
      (∀ g : H, ∃ o : OE E', mkT E' k o = θ (trE E H r g) ∧
        ‖(o : Ql l) - (((R' g).trace : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M) →
      ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' (k - e)), IsHom H ρ ∧ ρ 1 = 1 ∧
        (∀ g : H, (ρ g).trace = rdc E' (Nat.sub_le k e) (θ (trE E H r g))) ∧
        (∀ g ∈ H, ∀ i i', ∃ o : OE E', mkT E' (k - e) o = ρ g i i' ∧
          ‖(o : Ql l) - ((R' g i i' : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (M - e)) ∧
        ∀ g ∈ H, (∀ i, conditionalWord (u i) (v i) (c i) g ∈ H) ∧ ∀ x : Fin s → OE E',
          (∀ i (hi : conditionalWord (u i) (v i) (c i) g ∈ H), mkT E' k (x i) = θ (trE E H r ⟨_, hi⟩)) →
          ∃ o : Matrix (Fin m) (Fin m) (OE E'), o.map ((↑) : OE E' → Ql l) = Φ (fun i => (x i : Ql l)) ∧
            o.map (mkT E' (k - e)) = ρ g
end T
end FramedDeformation.DefiniteSystemTruncation
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.DefiniteSystemTruncation
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

abbrev THk (E : Cf l) (I : Type) (q m : ℕ) : Type := MvPolynomial (I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) (OE E)
abbrev dI {E : Cf l} {I : Type} {q m : ℕ} (s : Fin q × Fin m) : THk E I q m := X (Sum.inr (Sum.inl s))
abbrev uI {E : Cf l} {I : Type} {q m : ℕ} (s : Fin q × Fin m) : THk E I q m := X (Sum.inr (Sum.inr s))
def deltaDifferenceProduct {E : Cf l} {I : Type} {q m : ℕ} (i : Fin q) : THk E I q m :=
  ∏ s : Fin m, ∏ s' ∈ Finset.univ.erase s, (dI (i, s) - dI (i, s'))
def uPrev {E : Cf l} {I : Type} {q m : ℕ} (i : Fin q) (s : Fin m) : THk E I q m :=
  if h : s.val = 0 then 1 else uI (i, ⟨s.val - 1, by omega⟩)
def xiI {E : Cf l} {I : Type} {q m : ℕ} (q₀ : ℕ) (i : Fin q) : THk E I q m :=
  ∏ s : Fin m, ∏ s' ∈ Finset.univ.erase s, (MvPolynomial.C ((q₀ : OE E) ^ (s.val + 1)) * uI (i, s) * uPrev i s' -
    MvPolynomial.C ((q₀ : OE E) ^ s'.val) * uI (i, s') * uPrev i s)
def clearedEigenvalueDiscriminant {E : Cf l} {I : Type} {q m : ℕ} (q₀ : ℕ) (i : Fin q) : THk E I q m :=
  ∏ s : Fin m, ∏ s' ∈ Finset.univ.erase s, (MvPolynomial.C ((q₀ : OE E) ^ s.val) * uI (i, s) * uPrev i s' -
    MvPolynomial.C ((q₀ : OE E) ^ s'.val) * uI (i, s') * uPrev i s)
abbrev residueCardinality (F : Fld) (P : Ideal Zb) : ℕ := GaloisComparison.qq F P

structure DefiniteHeckeModuleLevel (E : Cf l) (D : GlobalLiftingData l E m) {q : ℕ} (Q : TaylorWilesPrimes q) (C : LocalRepCondition l m) (I : Type) (φ : I → G) : Type 1 where
  M : Type
  [g : AddCommGroup M]
  [md : Module (OE E) M]
  [fin : Module.Finite (OE E) M]
  [fr : Module.Free (OE E) M]
  act : THk E I q m →ₐ[OE E] Module.End (OE E) M
  Xc : Type
  [xf : Finite Xc]
  r : Xc → Rep m (Ol l)
  W : Xc → Submodule (Ql l) (Ql l ⊗[OE E] M)
  top : ⨆ x, W x = ⊤
  t : G → Module.End (OE E) M
  comm : ∀ g p, t g * act p = act p * t g
  tr : ∀ g ∈ Gal D.L, ∀ x, ∀ w ∈ W x, (t g).baseChange (Ql l) w = (gen (r x) g).val.trace • w
  stab : ∀ p x, ∀ w ∈ W x, (act p).baseChange (Ql l) w ∈ W x
  tcont : ∀ b : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal D.L, ∀ h ∈ Gal D.L ⊓ Gal N, ∀ v : M,
    ∃ v' : M, t (g * h) v - t g v = (l : OE E) ^ b • v'
  frob : ∀ i, φ i ∈ Gal D.L ∧ act (MvPolynomial.X (Sum.inl i)) = t (φ i)⁻¹
  dense : ∀ g ∈ Gal D.L, ∀ N : Fld, FiniteDimensional ℚ N → ∃ i, (φ i)⁻¹ * g⁻¹ ∈ Gal N
  cont : ∀ x, IsRep (Gal D.L) (r x)
  pol : ∀ x, PolarisedDeformation.Pol D.F D.L (eps l) (gen (r x))
  unr : ∀ x, ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → (∀ i, ¬ Same D.F (Q.P i) P) → Unram D.L P (r x)
  loc : ∀ x, Irr (Gal D.L) (gen (r x)) → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → C D.L P (r x)
  tame : ∀ x, Irr (Gal D.L) (gen (r x)) → ∀ (lam : THk E I q m →ₐ[OE E] Ql l) (i : Fin q),
    (∃ w ∈ W x, w ≠ 0 ∧ ∀ p, (act p).baseChange (Ql l) w = lam p • w) → lam (xiI (residueCardinality D.F (Q.P i)) i) ≠ 0 →
    (∀ k, lam (uI (i, k)) ≠ 0) →
    ∃ c : Fin m → Ql l, (gen (r x) (Q.φ i)⁻¹).val.charpoly = ∏ s, (Polynomial.X - Polynomial.C (c s)) ∧
      (∀ j : ℕ, ((gen (r x) (Q.τ i)).val * (gen (r x) (Q.φ i)⁻¹).val ^ j).trace = ∑ s, lam (dI (i, s)) * c s ^ j) ∧
      ∀ k : Fin m, (residueCardinality D.F (Q.P i) : Ql l) ^ (k.val * (k.val + 1) / 2) * lam (uI (i, k)) =
        ∏ s ∈ Finset.univ.filter (· ≤ k), c s
  semi : ∀ x, Irr (Gal D.L) (gen (r x)) → ∀ v ∈ W x,
    (act ((∏ i : Fin q, xiI (residueCardinality D.F (Q.P i)) i * clearedEigenvalueDiscriminant (residueCardinality D.F (Q.P i)) i * ∏ k : Fin m, uI (i, k)) ^
      (q * m.factorial))).baseChange (Ql l) v ∈
      Submodule.span (Ql l)
      {w | ∃ lam : THk E I q m →ₐ[OE E] Ql l, w ∈ W x ∧ ∀ p, (act p).baseChange (Ql l) w = lam p • w}
attribute [instance] DefiniteHeckeModuleLevel.g DefiniteHeckeModuleLevel.md DefiniteHeckeModuleLevel.fin DefiniteHeckeModuleLevel.fr DefiniteHeckeModuleLevel.xf

def tC (C : LocalRepCondition l m) (a : ℕ) : NormFunctor.TorsionLocalCondition l (Fin m ⊕ Fin m) := fun k P E' K r =>
  ∃ (Δ : Type) (_ : Monoid Δ) (J : Type) (_ : Fintype J) (R : J → Δ →* Matrix (Fin m) (Fin m) (Ql l))
    (ρ : Δ → Matrix (Fin m) (Fin m) (Ql l)) (σ : J → Rep m (Ol l)), (∀ j, IsRep (loc k P) (σ j) ∧ C k P (σ j)) ∧
    (∀ g ∈ loc k P, ∃ x, (∀ j, R j x = (gen (σ j) g).val) ∧ (∀ i i', ∀ o : OE E',
      NormFunctor.mkT E' K o = (r g).toBlocks₁₁ i i' → ‖(o : Ql l) - ρ x i i'‖ ≤ ‖(l : Ql l)‖ ^ K)) ∧
    (∀ x, CrystallineBox.Small 0 (ρ x)) ∧ (∀ x y, CrystallineBox.Small K (ρ (x * y) - ρ x * ρ y)) ∧
    (∀ Y, CrystallineBox.Small 0 Y → ∃ c : Δ →₀ Ql l, (∀ x, ‖c x‖ ≤ 1) ∧
      CrystallineBox.Small K (((l : Ql l) ^ a) • Y - c.sum fun x b => b • ρ x)) ∧
    ∀ c : Δ →₀ ℤ_[l], (∀ j, (c.sum fun x b => b • (R j x).trace) = 0) →
      ‖(l : Ql l) ^ a * c.sum fun x b => b • (ρ x).trace‖ ≤ ‖(l : Ql l)‖ ^ K

namespace T
def TorsionConditionClosed : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (C : LocalRepCondition l m) (a : ℕ) (pol : Prop) (F L : Fld) (b : G → Ql l),
  FiniteDimensional ℚ L → F ≤ L → C.Inv → C.Lim → NormFunctor.LimitClosureCondition (tC C a) C.up pol F L b
def LG0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok → D.pol →
  (∀ g ∈ Gal D.L, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) →
  ∃ a₀ : ℕ, ∀ ε > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ (a q : ℕ), ∃ e : ℕ, ∀ (Q : TaylorWilesPrimes q) (n : ℕ) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (E' : Cf l) (hE : E ≤ E') (k b K : ℕ) (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (η : Fin q → OE E'), FiniteDimensional ℚ_[l] E' → Q.Ok l n D.F D.L D.T → k ≤ n → k ≤ b → (hKk : K + e * (a + 1) ≤ k) →
    (∀ p, (∀ v : H.M, ∃ v', H.act p v = (l : OE E) ^ b • v') → x p = 0) →
    (∀ o, x (MvPolynomial.C o) = NormFunctor.mkT E' k ⟨o, hE o.2.1, o.2.2⟩) →
    (∀ s, x (dI s) = NormFunctor.mkT E' k (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) →
    (∀ s : Fin q × Fin m, x (uI s) = NormFunctor.mkT E' k (∏ s' ∈ Finset.univ.filter (· ≤ s.2), (t (s.1, s') : OE E'))) →
    (∀ i, HasRepresentativeNear ε₀ (x (X (Sum.inl i))) ((D.R' (φ i)⁻¹).toBlocks₁₁.trace : Ql l)) →
    (∀ i s s', s ≠ s' → ‖(l : Ql l)‖ ^ a ≤ ‖((t (i, s) : OE E') : Ql l) - (t (i, s') : OE E')‖) →
    ∃ r : G → BlockMatrix₃ m (Trc E' K), NormFunctor.TorsionPointOfLevel D (tC C a₀) Q ε hE (fun s => NormFunctor.mkT E' K (t s))
        (fun s => NormFunctor.mkT E' K (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) r ∧
      ∀ i, (r (φ i)⁻¹).toBlocks₁₁.trace = DefiniteSystemTruncation.rdc E' (by omega) (x (X (Sum.inl i)))
end T
end FramedDeformation.DefiniteSystemTruncation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.DefiniteSystemTruncation
variable {l : ℕ} [Fact l.Prime] {m : ℕ}
namespace T
def DefSys : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L : Fld) [NumberField L] (ι : Ql l ≃+* ℂ)
  (wt₀ : (L →+* ℂ) → Fin m → ℤ), ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧
  ∀ (E : Cf l) (D : GlobalLiftingData l E m) [NumberField D.L] (h : D.L = L), E₀ ≤ E →
  ∀ (C : LocalRepCondition l m) (iw : Prop) (wt : (D.L →+* ℂ) → Fin m → ℤ),
  (∀ φ, wt φ = wt₀ (φ.comp (IntermediateField.equivOfEq h).symm.toRingHom)) → ∀ (π' : Cusp D.L (Fin m)) (R' : Rep m (Ol l)) (q : ℕ)
  (Q : ℕ → TaylorWilesPrimes q) [IsLocalRing (PS E (q * 1))], 1 < m → (∃ P ∈ D.T, (l : Zb) ∉ P) → D.Ok → D.pol → AutomorphyLifting.IsDefiniteUnitaryBaseField l m D.L → IsUnitaryConjSelfDual π' → π'.Wt wt →
  IsAttachedHalfExponent π' ι (hf m) R' → (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lvl iw π' P) →
  (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → Sph π' P) → C.Aut iw D.L ι wt → C.Inv →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L) →
  ∃ (I : ℕ → Type) (I₀ : Type) (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) (H₀ : ℕ → Type)
    (K₀ : ∀ n, ℕ → ℕ → NormFunctor.PPa E q m (I n) → Prop) (K₁ : ∀ n, ℕ → NormFunctor.TTa E q m (I n) → Prop) (G' : ℕ)
    (H : ∀ n, DefiniteHeckeModuleLevel E D (Q n) C (I n) (φ₀ ∘ inj n)),
    (∀ j, Finite (H₀ j) ∧ Nonempty (H₀ j) ∧ (0 < j → Subsingleton (H₀ j))) ∧
    (∀ k > 0, ∃ b₀, ∀ b ≥ b₀, ∃ n₀, ∀ n ≥ n₀, NormFunctor.LevOut E m q 0 G' k (I n) H₀ (K₀ n) (K₁ n b)) ∧
    (∀ n b (f : NormFunctor.TTa E q m (I n)), K₁ n b f ↔ ∀ v : (H n).M, ∃ v', (H n).act f v = (l : OE E) ^ b • v') ∧
    (∀ i, φ₀ i ∈ Gal D.L) ∧ (∀ n, Function.Injective (φ₀ ∘ inj n)) ∧ (∀ i₀ : I₀, ∀ᶠ n in atTop, ∃ i : I n, inj n i = i₀) ∧
    (∀ n, ∀ g ∈ Gal D.L, ∀ N : Fld, FiniteDimensional ℚ N → ∃ i, (φ₀ (inj n i))⁻¹ * g⁻¹ ∈ Gal N) ∧
    (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∃ y : (∀ n, NormFunctor.PPa E q m (I n)) →+* Ql l,
      NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m I) y ∧ NormFunctor.OccursAlongUltrafilter U K₀ y 0 ∧
      (∀ i : ∀ n, I n, Tendsto (fun n => (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inl (i n))))) ∧
      ∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
        (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inr s)))) ∧
    ∀ (U : Ultrafilter ℕ) (y : (∀ n, NormFunctor.PPa E q m (I n)) →+* Ql l) (R : Rep m (Ol l)), (U : Filter ℕ) ≤ atTop →
      NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m I) y → NormFunctor.OccursAlongUltrafilter U K₀ y 0 → IsRep (Gal D.L) R → Irr (Gal D.L) (gen R) →
      (∀ (i : ∀ n, I n) (i₀ : I₀), (∀ᶠ n in (U : Filter ℕ), inj n (i n) = i₀) →
        y (fun n => X (Sum.inl (i n))) = (gen R (φ₀ i₀)⁻¹).val.trace) →
      ∃ π : Cusp D.L (Fin m), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf m) R ∧
        ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lvl iw π P
end T
end FramedDeformation.DefiniteSystemTruncation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.DefiniteSystemTruncation
namespace T
def AutEnd : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L : Fld) [NumberField L] (ι : Ql l ≃+* ℂ)
  (wt₀ : (L →+* ℂ) → Fin m → ℤ), ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧
  ∀ (E : Cf l) (D : GlobalLiftingData l E m) [NumberField D.L] (h : D.L = L), E₀ ≤ E →
  ∀ (C : LocalRepCondition l m) (iw : Prop) (wt : (D.L →+* ℂ) → Fin m → ℤ),
  (∀ φ, wt φ = wt₀ (φ.comp (IntermediateField.equivOfEq h).symm.toRingHom)) → ∀ (π' : Cusp D.L (Fin m)) (R' : Rep m (Ol l)) (q : ℕ)
  (Q : ℕ → TaylorWilesPrimes q) (δ : ℝ), 1 < m → (∃ P ∈ D.T, (l : Zb) ∉ P) → D.Ok → D.pol →
  (∀ g ∈ Gal D.L, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) → AutomorphyLifting.IsDefiniteUnitaryBaseField l m D.L → IsUnitaryConjSelfDual π' → π'.Wt wt → IsAttachedHalfExponent π' ι (hf m) R' →
  (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lvl iw π' P) →
  (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → Sph π' P) → C.Aut iw D.L ι wt → C.Inv → C.Lim →
  (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C.up D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L) → 0 < δ →
  (∀ n i, δ ≤ ‖((D.R' ((Q n).φ i)).toBlocks₁₁.map ((↑) : OE E → Ql l)).charpoly.discr‖) →
  ∃ (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
    (σ : PS E (q * 1) →ₐ[OE E] B.R), AutIn D U (fun _ => 1) Q Dn B η X z₀ q ∧
    (∀ i b, σ (MvPowerSeries.X (finProdFinEquiv (i, b))) = η i b) ∧
    ∀ (R : Rep m (Ol l)) (r : G → BlockMatrix₃ m (OE E)) (x : (ℕ → G) → OE E), IsRep (Gal D.L) R → Irr (Gal D.L) (gen R) →
      (∀ g ∈ Gal D.L, (r g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R g).val) → TrLim U Dn r x →
      (∀ p : MvPolynomial {γ : ℕ → G // ∀ n, γ n ∈ Dn n} (PS E (q * 1)),
        MvPolynomial.eval₂ (σ : PS E (q * 1) →+* B.R) (fun γ => X γ.1) p = 0 →
        MvPolynomial.eval₂ MvPowerSeries.constantCoeff (fun γ => x γ.1) p = 0) →
      ∃ π : Cusp D.L (Fin m), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf m) R ∧
        ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lvl iw π P
def BfAscendsTower : Prop := ∀ (l m : ℕ) [Fact l.Prime] (L L' : Fld), FieldTower₃ L L' → AutomorphyLifting.IsDefiniteUnitaryBaseField l m L → AutomorphyLifting.IsDefiniteUnitaryBaseField l m L'
end T
end FramedDeformation.DefiniteSystemTruncation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.LevelInTower
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem traceLimit_ex {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (Dn : ℕ → Set G)
    (r : G → BlockMatrix₃ m (OE E)) : ∃ x, TrLim U Dn r x := by
  have hc := isCompact_coefficientRing fd
  have key : ∀ γ : ℕ → G, ∃ o : OE E,
      Tendsto (fun n => (((r (γ n)).toBlocks₁₁.trace : OE E) : Ql l)) (U : Filter ℕ) (nhds (o : Ql l)) := by
    intro γ
    obtain ⟨y, hy, hl⟩ := hc.ultrafilter_le_nhds
      (U.map fun n => (((r (γ n)).toBlocks₁₁.trace : OE E) : Ql l)) (by
        rw [Ultrafilter.coe_map, Filter.le_principal_iff]
        exact Filter.mem_map.2 (Filter.univ_mem' fun n => ((r (γ n)).toBlocks₁₁.trace).2))
    exact ⟨⟨y, hy⟩, hl⟩
  choose x hx using key
  exact ⟨x, fun γ _ => hx γ⟩

def polarisedBlockIndexEquiv (m : ℕ) : Omg m True ≃ Fin m × Fin m where
  toFun x := x.1.2
  invFun p := ⟨(true, p), fun _ => rfl⟩
  left_inv := by rintro ⟨⟨b, p⟩, h⟩; cases h trivial; rfl
  right_inv _ := rfl

theorem card_omg_eq_sq (m : ℕ) : Nat.card (Omg m True) = m ^ 2 := by
  rw [Nat.card_congr (polarisedBlockIndexEquiv m)]; simp [sq]

theorem sq_split (m : ℕ) : m ^ 2 = m * (m - 1) / 2 + m * (m + 1) / 2 := by
  rcases m with _ | k
  · simp
  · have ha := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (k + 1))
    have hb := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (k + 1))
    have h : 2 * ((k + 1) ^ 2) = 2 * ((k + 1) * (k + 1 - 1) / 2 + (k + 1) * (k + 1 + 1) / 2) := by
      rw [mul_add, ha, hb]; simp only [Nat.add_sub_cancel]; ring
    omega

theorem count1 (m d tp q : ℕ)
    (h : q + Nat.card (Omg m True) * d ≤ tp + omR m True * d + q + 0) :
    d * (m * (m - 1) / 2) ≤ tp := by
  simp only [card_omg_eq_sq, omR, if_pos trivial, add_zero] at h
  rw [sq_split m, add_mul] at h
  nlinarith

theorem count2 (m d tp q : ℕ) (h : tp ≤ d * (m * (m - 1) / 2)) :
    tp + omR m True * d + q + 0 ≤ q + Nat.card (Omg m True) * d := by
  simp only [card_omg_eq_sq, omR, if_pos trivial, add_zero]
  rw [sq_split m, add_mul]
  nlinarith

theorem lvl_up (iw : Prop) {K K' : Fld} [NumberField K] [NumberField K'] (π : Cusp K (Fin m))
    (π' : Cusp K' (Fin m)) (P : Ideal Zb) (hs : Sph π P → Sph π' P) (hi : HasIwahoriFixedVector π P → HasIwahoriFixedVector π' P)
    (h : Lvl iw π P) : Lvl iw π' P := by
  unfold Lvl at *
  split_ifs at * with hw
  · exact hi h
  · exact hs h

end FramedDeformation.LevelInTower
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
open scoped Pointwise

namespace FramedDeformation.PairOfExtensions
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem exP (p : ℕ) (hp : p.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P := by
  haveI := Fact.mk hp
  haveI := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb)
    (Ideal.span {(p : ℤ)}) (fun x hx => by
      rw [RingHom.mem_ker, eq_intCast, Int.cast_eq_zero] at hx
      rw [hx]; exact Ideal.zero_mem _)
  refine ⟨Q, hQ, ?_⟩
  have : (p : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := by rw [hc]; exact Ideal.subset_span rfl
  simpa using this

theorem l_not_mem (F : Fld) (P P' : Ideal Zb) (p : ℕ) (hp : p.Prime) (hl : l ≠ p) (hPm : P.IsMaximal)
    (hpP : (p : Zb) ∈ P) (hs : Same F P' P) : (l : Zb) ∉ P' := by
  intro hlP
  obtain ⟨g, -, rfl⟩ := hs
  have h2 : (l : Zb) ∈ g • P' := by
    have := Ideal.mem_map_of_mem (MulSemiringAction.toRingHom G Zb g) hlP
    rwa [map_natCast, ← Ideal.pointwise_smul_def] at this
  have hcop : Nat.gcd p l = 1 := (Nat.coprime_primes hp (Fact.out)).2 hl.symm
  have e : (1 : Zb) = (p : Zb) * ((Nat.gcdA p l : ℤ) : Zb) + (l : Zb) * ((Nat.gcdB p l : ℤ) : Zb) := by
    have := congrArg (fun z : ℤ => (z : Zb)) (Nat.gcd_eq_gcd_ab p l)
    simp only [hcop] at this; push_cast at this; exact this
  apply hPm.ne_top
  rw [Ideal.eq_top_iff_one, e]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hpP) (Ideal.mul_mem_right _ _ h2)

theorem conv_ext {L : Fld} {R R' : Rep m (Ol l)} {B : Finset ℕ} {a : G → Ql l} {r r' : G → BlockMatrix₃ m (Ql l)}
    (hP : PolarisedHypothesesAwayFromEll L R R') (pair : Pair True L B a r r') (offp : InertiallyConjugateAwayFromEll L B r r') (ext : Ext L r R)
    (ext' : Ext L r' R') (p : ℕ) : Pair True L (insert p B) a r r' ∧ InertiallyConjugateAwayFromEll L (insert p B) r r' := by
  have off : ∀ P, Off (insert p B) P → Off B P := fun P h q hq => h q (Finset.mem_insert_of_mem hq)
  refine ⟨{ pair with ell := Finset.mem_insert_of_mem pair.ell, unr := fun P hP h => pair.unr P hP (off P h) }, ?_⟩
  intro P hPm hn hl
  by_cases hB : Off B P
  · obtain ⟨⟨X, N, hN, hX⟩, h2⟩ := hP.off P hPm hl
    have mI : ∀ {g : G} {N : Fld}, g ∈ Ine P ⊓ Gal L ⊓ Gal N → g ∈ Gal L :=
      fun hg => (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hg).1).2
    have mD : ∀ {g : G} {N : Fld}, g ∈ Dec P ⊓ Gal L ⊓ Gal N → g ∈ Gal L :=
      fun hg => (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hg).1).2
    refine ⟨⟨X, N, hN, fun g hg => ?_⟩, fun N hN Y hY => h2 N hN Y fun g hg => ?_⟩
    · rw [ext g (mI hg), ext' g (mI hg)]; exact hX g hg
    · have := hY g hg; rwa [ext' g (mD hg)] at this
  · exact offp P hPm hB hl

end FramedDeformation.PairOfExtensions
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.MultiplierConjugationLemma
open WeightInTower LevelInTower

theorem key (hG : FramedDeformation.T.GTop) (hIv : FramedDeformation.DefiniteSystemTruncation.T.InvUp) (hAE : FramedDeformation.DefiniteSystemTruncation.T.AutEnd) (hBf : FramedDeformation.DefiniteSystemTruncation.T.BfAscendsTower)
    (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up)
    {l : ℕ} [Fact l.Prime] {m : ℕ} {iw : Prop} {L : Fld} [NumberField L] {ι : Ql l ≃+* ℂ}
    {wt : (L →+* ℂ) → Fin m → ℤ} {π' : Cusp L (Fin m)} {R R' : Rep m (Ol l)} {C : LocalRepCondition l m} {tp : Fld → ℕ}
    (hS : Seed iw L ι wt π' R') (hP : PolarisedHypothesesAwayFromEll L R R') (hCI : C.Inv) (hCL : C.Lim) (hCA : C.Aut iw L ι wt)
    {B : Finset ℕ} {a : G → Ql l} {r r' : G → BlockMatrix₃ m (Ql l)} (pair : Pair True L B a r r')
    (offp : InertiallyConjugateAwayFromEll L B r r') (ext : Ext L r R) (ext' : Ext L r' R')
    (hsph : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Sph π' P) (hAtP : LocalConditionAtPrime True L a r r' C.up tp)
    (ha : ∀ g ∈ Gal L, a g * eps l g ^ (m - 1) = 1) (hpB : ∃ p ∈ B, p.Prime ∧ p ≠ l)
    (Y : Fld) (hY : FiniteDimensional ℚ Y) (hYg : GalOver (kp L) Y) :
    ∃ L', FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧
      Module.finrank ℚ (kp L') * (m * (m - 1) / 2) ≤ tp L' ∧
      (tp L' ≤ Module.finrank ℚ (kp L') * (m * (m - 1) / 2) →
        Irr (Gal L') (gen R) ∧ ∃ (_ : NumberField L') (π₁ : Cusp L' (Fin m)), IsUnitaryConjSelfDual π₁ ∧
          (∀ h : L ≤ L', π₁.Wt (fun φ => wt (φ.comp (IntermediateField.inclusion h).toRingHom))) ∧
          IsAttachedHalfExponent π₁ ι (hf m) R ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lvl iw π₁ P) := by
  have hFdL : Fd L := hS.bf.fd
  obtain ⟨L', M, u, h, δ, hT, hFd, hDisj, -, -, hh, hδ, hsp, hsp', hE⟩ :=
    hG l m True L B a r r' C.up tp Y ⊥ pair offp (hIv l m C hCI) hAtP hY hYg inferInstance
  have hLL : L ≤ L' := le_of_tower₉ hT
  have hle : Gal L' ≤ Gal L := gal_anti hLL
  have hkp : Gal L' ≤ Gal (kp L') := gal_anti (plusSubfield_le₃ L')
  have hHi : (CyclotomicTowerGroup l L' : Set G) ⊆ Gal L' := fun g hg => (Subgroup.mem_inf.1 hg).1
  have hirr : Irr (Gal L') (gen R) := irr_of_span R _ hHi (by
    rw [← hsp]; congr 1; exact Set.image_congr fun g hg => (ext g (hle (hHi hg))).symm)
  have hirr' : Irr (Gal L') (gen R') := irr_of_span R' _ hHi (by
    rw [← hsp']; congr 1; exact Set.image_congr fun g hg => (ext' g (hle (hHi hg))).symm)
  haveI : NumberField L' := nf_of_fd hFd
  have hfdL' : FiniteDimensional ℚ L' := hFd.1.fd
  obtain ⟨E₀, hE₀, hAE'⟩ := hAE l m L' ι (fun φ => wt (φ.comp (IntermediateField.inclusion hLL).toRingHom))
  obtain ⟨E, D, rE, hE₀E, polarization_condition, hF, hLD, hOk, hDa, hAgR', hAgR, hOut, hV, hQ⟩ := hE E₀ hE₀
  obtain ⟨q, ιq, Q, hQ1, hQ2⟩ := hQ h (fun _ => L')
    (fun i => ⟨hh i, by rw [inv_mul_cancel]; exact one_mem _⟩) (fun _ => hfdL')
    (fun n g hg g' hg' => mul_mem (mul_mem (mul_mem hg hg') (inv_mem hg)) (inv_mem hg'))
  subst hLD
  have hA := (hAt l m L ι π' (hf m) R').2 (by have := hS.one; omega) hS.conjSelfDual₂.1 hS.attachedInitial
  obtain ⟨π'', hun'', hbc⟩ := hA.2.2.2.2.2.2 D.L hT hirr'
  have hatt'' : IsAttachedHalfExponent π'' ι (hf m) R' := (hA.1 D.L π'' hLL).1 hbc
  have hU := hUp m L D.L π' π'' hFdL hT hS.conjSelfDual₂.1 hun'' hbc
  have hcsd'' : IsUnitaryConjSelfDual π'' := hU.2.1 hS.conjSelfDual₂
  have hwt'' := wt_up hLL π' π'' wt hU.2.2.1 hS.wt
  have hblk' : ∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val := by
    intro g hg; rw [← ext' g (hle hg), ← hAgR' g (hkp hg)]; rfl
  have hdisc : ∀ n i, δ ≤ ‖((D.R' ((Q n).φ i)).toBlocks₁₁.map ((↑) : OE E → Ql l)).charpoly.discr‖ := by
    intro n i
    have hφ : (Q n).φ i ∈ Gal (kp D.L) := by rw [← hF]; exact ((hQ1 n).1.frob i).1
    have e : (D.R' ((Q n).φ i)).toBlocks₁₁.map ((↑) : OE E → Ql l) = (r' ((Q n).φ i)).toBlocks₁₁ := by
      rw [← hAgR' _ hφ]; rfl
    rw [e]; exact ((hQ1 n).2 i).2.2
  have haut : C.Aut iw D.L ι (fun φ => wt (φ.comp (IntermediateField.inclusion hLL).toRingHom)) := by
    intro L3 _ h3 π3 r3 hT3 hc3 hw3 ha3 hi3 hl3
    exact hCA L3 (hLL.trans h3) π3 r3 (Relation.ReflTransGen.trans hT hT3) hc3 hw3 ha3 hi3 hl3
  have hTl : ∃ P ∈ D.T, (l : Zb) ∉ P := by
    obtain ⟨p, hpB, hp, hpl⟩ := hpB
    obtain ⟨P, hPm, hpP⟩ := PairOfExtensions.exP p hp
    have hno : ¬ GreenbergWilesCohomology.Out D.F D.T P := fun ho => (hOut P hPm).1 ho p hpB hp hpP
    simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at hno
    obtain ⟨P', hP', hs⟩ := hno
    exact ⟨P', hP', PairOfExtensions.l_not_mem D.F P P' p hp (Ne.symm hpl) hPm hpP hs⟩
  obtain ⟨U, Dn, B₀, η, X, z₀, σ, hAI, hσ, hend⟩ := hAE' E D rfl hE₀E C iw _ (fun _ => rfl) π'' R' q Q δ hS.one hTl hOk
    (by rw [polarization_condition]; trivial) (fun g hg => by rw [hDa g (hkp hg)]; exact ha g (hle hg)) (hBf l m L D.L hT hS.bf) hcsd'' hwt'' hatt'' hblk'
    (fun P hP hl => lvl_up iw π' π'' P (hU.2.2.2.2.2.2 P).2.1 (hU.2.2.2.2.2.2 P).2.2.1 (hS.lvl P hP hl))
    (fun P hP ho => (hU.2.2.2.2.2.2 P).2.1 (hsph P hP ((hOut P hP).1 ho))) haut hCI hCL hV
    (fun n => ⟨(hQ1 n).1, fun i => ((hQ1 n).2 i).1⟩) hδ hdisc
  have hc := hQ2 U Dn B₀ η X z₀ q hAI
  refine ⟨D.L, hT, hFd, hDisj, count1 m _ _ q (by have h1 := hc.1; rwa [if_pos trivial] at h1), fun htp => ⟨hirr, inferInstance, ?_⟩⟩
  obtain ⟨x, hx⟩ := traceLimit_ex hOk.fd U Dn rE
  have hrel := hc.2 (by have h2 := count2 m _ _ q htp; rwa [← if_pos (c := True) trivial (t := 0) (e := 1)] at h2) σ x hσ hx
  have hrep : IsRep (Gal D.L) R :=
    ⟨fun a ha b hb => hP.rep.1 a (hle ha) b (hle hb), hP.rep.2.mono fun g hg => hle hg⟩
  have hblk : ∀ g ∈ Gal D.L, (rE g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R g).val := by
    intro g hg; rw [← ext g (hle hg), ← hAgR g (hkp hg)]; rfl
  obtain ⟨π₁, h1, h2, h3, h4⟩ := hend R rE x hrep hirr hblk hx hrel
  exact ⟨π₁, h1, fun _ => h2, h3, h4⟩

end FramedDeformation.MultiplierConjugationLemma
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.GaloisOverSelf

theorem galOver_self (K : Fld) : GalOver K K :=
  ⟨le_rfl, fun _ hg _ hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩

end FramedDeformation.GaloisOverSelf

theorem FramedDeformation.DefiniteSystemTruncation.pZeroC_of (hG : FramedDeformation.T.GTop) (hCv : FramedDeformation.DefiniteSystemTruncation.T.Conv) (hIv : FramedDeformation.DefiniteSystemTruncation.T.InvUp)
    (hAE : FramedDeformation.DefiniteSystemTruncation.T.AutEnd) (hBf : FramedDeformation.DefiniteSystemTruncation.T.BfAscendsTower) (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) (hDe : AutomorphyLifting.E.TowerDescentEveryRank) :
    FramedDeformation.T.PZeroC := by
  intro l _ m iw L _ ι wt π' R R' C tp hS hP hCI hCL hCA hAtP
  obtain ⟨B, a, r, r', pair, offp, ext, ext', ha, hsph⟩ := hCv l m iw L ι wt π' R R' hS hP
  have hFdL : Fd L := hS.bf.fd
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (l + 1)
  obtain ⟨pair', offp'⟩ := FramedDeformation.PairOfExtensions.conv_ext hP pair offp ext ext' p
  have hsph' : ∀ P : Ideal Zb, P.IsMaximal → Off (insert p B) P → Sph π' P :=
    fun P hPm h => hsph P hPm fun q hq => h q (Finset.mem_insert_of_mem hq)
  have hK := fun Y hY hYg => FramedDeformation.MultiplierConjugationLemma.key hG hIv hAE hBf hAt hUp hS hP hCI hCL hCA pair' offp' ext ext'
    hsph' (hAtP _ a r r' pair' ha ext ext') ha ⟨p, Finset.mem_insert_self p B, hp, by omega⟩ Y hY hYg
  have hkpfd : FiniteDimensional ℚ (kp L) := hFdL.1.tr.1
  obtain ⟨L0, hT0, hFd0, -, hc0, hk0⟩ := hK (kp L) hkpfd (FramedDeformation.GaloisOverSelf.galOver_self _)
  refine ⟨⟨L0, hT0, hFd0, hc0⟩, fun hall => ?_⟩
  obtain ⟨hirr0, _, π₁, hcsd1, hwt1, hatt1, -⟩ := hk0 (hall L0 hT0 hFd0)
  have hLL := FramedDeformation.WeightInTower.le_of_tower₉ hT0
  obtain ⟨c, X, -, hc, hX, -⟩ := hP.pairingCondition
  obtain ⟨π, hcsd, -, hbc, hatt, -⟩ := hDe l m L L0 ι π₁ R hS.one hFdL hT0 hcsd1 ⟨_, hwt1 hLL⟩ hP.rep
    hP.ae (FramedDeformation.PolarizationOfPairing.pol_kp_of_prg_of_conj R c X hFdL hP.rep hc hX) hirr0 hatt1
  have hU := hUp m L L0 π π₁ hFdL hT0 hcsd.1 hcsd1.1 hbc
  have hwt := FramedDeformation.WeightInTower.wt_down hLL π π₁ wt hU.2.2.1 (hwt1 hLL)
  refine ⟨π, hcsd, hwt, hatt, fun Y hY hYg => ?_⟩
  obtain ⟨L1, hT1, hFd1, hD1, -, hk1⟩ := hK Y hY hYg
  obtain ⟨-, hnf, π₂, hcsd2, -, hatt2, hlvl2⟩ := hk1 (hall L1 hT1 hFd1)
  have hA := (hAt l m L ι π (hf m) R).2 (by have := hS.one; omega) hcsd.1 hatt
  exact ⟨L1, hnf, π₂, hT1, hD1, hcsd2, (hA.1 L1 π₂ (FramedDeformation.WeightInTower.le_of_tower₉ hT1)).2 hatt2, hlvl2⟩

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.EndomorphismDenseSet
variable {l : ℕ} [Fact l.Prime]

def PowDivisibleActionIdeal {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G}
    (H : FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ) : Ideal (NormFunctor.TTa E q m I) where
  carrier := {f | ∀ v : H.M, ∃ v', H.act f v = (l : OE E) ^ b • v'}
  add_mem' := by
    intro f f' hf hf' v
    obtain ⟨v₁, h₁⟩ := hf v
    obtain ⟨v₂, h₂⟩ := hf' v
    exact ⟨v₁ + v₂, by rw [map_add, LinearMap.add_apply, h₁, h₂, smul_add]⟩
  zero_mem' := by
    intro v
    exact ⟨0, by simp⟩
  smul_mem' := by
    intro c f hf v
    obtain ⟨v₁, h₁⟩ := hf v
    exact ⟨H.act c v₁, by rw [smul_eq_mul, map_mul, Module.End.mul_apply, h₁, map_smul]⟩

def InverseElementsAtLevel {I : ℕ → Type} {I₀ : Type} (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) (n : ℕ) : Set G :=
  Set.range fun i : I n => (φ₀ (inj n i))⁻¹

def ich {I : ℕ → Type} {I₀ : Type} {inj : ∀ n, I n → I₀} {φ₀ : I₀ → G} {γ : ℕ → G}
    (h : ∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n) : ∀ n, I n := fun n => (h n).choose

def variableGenerators (E : Cf l) (q m : ℕ) (I : ℕ → Type) : (∀ n, I n) ⊕ (Fin q × Fin m) → ∀ n, NormFunctor.PPa E q m (I n) :=
  Sum.elim (fun i n => X (Sum.inl (i n))) fun s _ => X (Sum.inr s)

def SequenceValue {I : ℕ → Type} {I₀ : Type} (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) {R : Type} [Zero R]
    (g : (∀ n, I n) ⊕ (Fin q × Fin m) → R) (γ : ℕ → G) : R :=
  if h : ∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n then g (Sum.inl (ich h)) else 0

def CohomologicalNakayama : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q G k : ℕ) [IsLocalRing (PS E (q * 1))] (I : Type)
  (H₀ : ℕ → Type) (K₀ : ℕ → ℕ → NormFunctor.PPa E q m I → Prop) (K₁ : NormFunctor.TTa E q m I → Prop),
  NormFunctor.LevOut E m q 0 G k I H₀ K₀ K₁ → ∀ j, 0 < j → Subsingleton (H₀ j) → ∀ r ≤ k, K₀ r j 1

def DensityFromApproximation : Prop := ∀ (S : Set G) (H : Subgroup G),
  (∀ g ∈ H, ∀ N : Fld, FiniteDimensional ℚ N → ∃ s ∈ S, s * g⁻¹ ∈ Gal N) → (H : Set G) ⊆ closure S

def SubalgebraCompleteLocalDomain : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h d : ℕ) (P : Type) [CommRing P] (σ : PS E h →+* P)
  (x : Ideal P) (y : P →+* Ql l) (Γ : Type) (gen : Γ → P), FiniteDimensional ℚ_[l] E → x.IsPrime →
  ((Ideal.Quotient.mk x).comp σ).Finite → x ≤ RingHom.ker y → NormFunctor.AugPt σ y →
  (∀ c, ∃ o : OE E, y (gen c) = o) → ((d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (P ⧸ x) → NormFunctor.C.FiniteDomainCompleteLocal →
  ∃ (B : CompleteNoetherianLocalAlgebra E) (σB : PS E h →ₐ[OE E] B.R) (g : Γ → B.R) (z₀ : OPt B),
    IsDomain B.R ∧ ((d : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim B ⊥ ∧ (∀ c, ((z₀ (g c) : OE E) : Ql l) = y (gen c)) ∧
    (∀ a, z₀ (σB a) = DerivedPatching.cc E h a) ∧
    (∀ P' : Ideal B.R, P'.IsPrime → P' ≤ RingHom.ker z₀ → (∀ j, σB (MvPowerSeries.X j) ∈ P') →
      P' = RingHom.ker z₀) ∧
    ∀ (T : Type) (f : T → Γ) (w : MvPolynomial T (PS E h) →+* Ql l),
      (∀ p, MvPolynomial.eval₂ (σB : PS E h →+* B.R) (g ∘ f) p = 0 → w p = 0) →
      ∃ w' : P →+* Ql l, x ≤ RingHom.ker w' ∧ (∀ a, w' (σ a) = w (MvPolynomial.C a)) ∧
        ∀ c, w' (gen (f c)) = w (MvPolynomial.X c)

def EndLim : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (U : Ultrafilter ℕ) (Dn : ℕ → Set G)
  (r : G → BlockMatrix₃ m (OE E)) (xv : (ℕ → G) → OE E) (R : Rep m (Ol l)) (H : Subgroup G) (γ : ℕ → G) (g₀ : G),
  (∀ n, γ n ∈ Dn n) → TrLim U Dn r xv →
  (∀ g ∈ H, (r g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R g).val) → (∀ᶠ n in (U : Filter ℕ), γ n = g₀) →
  g₀ ∈ H → ((xv γ : OE E) : Ql l) = (gen R g₀).val.trace

def NearbyPointsGalois : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m) (q : ℕ)
  (Q : ℕ → TaylorWilesPrimes q) (δ : ℝ) (I : ℕ → Type) (I₀ : Type) (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G)
  (H : ∀ n, FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (I n) (φ₀ ∘ inj n)) (U : Ultrafilter ℕ) (b : ℕ → ℕ)
  (𝔓 : Ideal (∀ n, NormFunctor.PPa E q m (I n))) (B : CompleteNoetherianLocalAlgebra E) (σB : PS E (q * 1) →ₐ[OE E] B.R)
  (g : (∀ n, I n) ⊕ (Fin q × Fin m) → B.R) (z₀ : OPt B), D.Ok → D.pol →
  (∀ g ∈ Gal D.L, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) → C.Inv → C.Lim →
  (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C.up D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L) → 0 < δ →
  (∀ n i, δ ≤ ‖((D.R' ((Q n).φ i)).toBlocks₁₁.map ((↑) : OE E → Ql l)).charpoly.discr‖) →
  NormFunctor.C.GalOf → FramedDeformation.DefiniteSystemTruncation.T.LG0 → FramedDeformation.DefiniteSystemTruncation.T.TorsionConditionClosed →
  (∀ i, φ₀ i ∈ Gal D.L) → (∀ n, Function.Injective (φ₀ ∘ inj n)) →
  (U : Filter ℕ) ≤ atTop → Tendsto b atTop atTop → (∀ n, b n ≤ n) →
  (∀ z : (∀ n, NormFunctor.PPa E q m (I n)) →+* Ql l, (∀ o : OE E, z (NormFunctor.constantPolyPiHom E q m I (MvPowerSeries.C o)) = o) →
    𝔓 ≤ RingHom.ker z → NormFunctor.TorPtA U (fun n => PowDivisibleActionIdeal (H n) (b n)) z) →
  (∀ a, z₀ (σB a) = DerivedPatching.cc E (q * 1) a) →
  (∀ i : ∀ n, I n, Tendsto (fun n => (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
    (U : Filter ℕ) (nhds ((z₀ (g (Sum.inl i)) : OE E) : Ql l))) →
  (∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
    (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
    (U : Filter ℕ) (nhds ((z₀ (g (Sum.inr s)) : OE E) : Ql l))) →
  (∀ z : B.R →+* Ql l, ∃ w : (∀ n, NormFunctor.PPa E q m (I n)) →+* Ql l, 𝔓 ≤ RingHom.ker w ∧
    (∀ a, w (NormFunctor.constantPolyPiHom E q m I a) = z (σB a)) ∧ ∀ c, w (variableGenerators E q m I c) = z (g c)) →
  ∀ ε > (0 : ℝ), ∃ ε' > (0 : ℝ), ∀ z : Pt B, (∀ s, z₀ s = 0 → ‖z s‖ ≤ ε') →
    GalPt D U (fun _ : Fin 1 => 1) Q (InverseElementsAtLevel inj φ₀) ε (fun i b => z (σB (MvPowerSeries.X (finProdFinEquiv (i, b)))))
      fun γ => z (SequenceValue inj φ₀ g γ)

def OClosed : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E → IsClosed ((OE E : Set (Ql l)))

end FramedDeformation.EndomorphismDenseSet
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation.EndomorphismDenseSet

noncomputable section
namespace FramedDeformation.IndexChoiceAssembly

theorem indexChoice_eq {I : ℕ → Type} {I₀ : Type} {inj : ∀ n, I n → I₀} {φ₀ : I₀ → G}
    (hinj : ∀ n, Function.Injective (φ₀ ∘ inj n)) (i : ∀ n, I n)
    (h : ∀ n, (fun n => (φ₀ (inj n (i n)))⁻¹) n ∈ InverseElementsAtLevel inj φ₀ n) : ich h = i := by
  funext n
  apply hinj n
  exact inv_inj.mp (h n).choose_spec

theorem autEnd_asm (hK : CohomologicalNakayama) (hDC : DensityFromApproximation) (hS : SubalgebraCompleteLocalDomain) (hEL : EndLim) (hGZ : NearbyPointsGalois) (hOC : OClosed)
    (hD : FramedDeformation.DefiniteSystemTruncation.T.DefSys) (hM : NormFunctor.C.MidA) (hG : NormFunctor.C.GalOf) (hL : FramedDeformation.DefiniteSystemTruncation.T.LG0) (hC : FramedDeformation.DefiniteSystemTruncation.T.TorsionConditionClosed)
    (hN : NormFunctor.C.FiniteDomainCompleteLocal) : FramedDeformation.DefiniteSystemTruncation.T.AutEnd := by
  intro l _ m L _ ι wt₀
  obtain ⟨E₀, hE₀, hD'⟩ := hD l m L ι wt₀
  refine ⟨E₀, hE₀, ?_⟩
  intro E D _ hDL hE C iw wt hwt π' R' q Q δ hm1 hTl hOk polarization_condition hpa hBf hCsd hWt hAtt hR' hLvl hSph hAut hInv hLim hV hQ hδ hδb
  have : FiniteDimensional ℚ_[l] E := hOk.fd
  obtain ⟨I, I₀, inj, φ₀, H₀, K₀, K₁, G', H, hH₀, hLev, hK₁, hφ, hinj, hev, hdense, hseed, hend⟩ :=
    hD' E D hDL hE C iw wt hwt π' R' q Q hm1 hTl hOk polarization_condition hBf hCsd hWt hAtt hR' hLvl hSph hAut hInv hQ
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    have := Filter.hyperfilter_le_cofinite (α := ℕ)
    rwa [Nat.cofinite_eq_atTop] at this
  obtain ⟨y₀, hAug₀, hOcc₀, hlimI, hlimS⟩ := hseed U hU
  have hJ : ∀ n, ∀ b ≤ n, ∀ f ∈ (Ideal.span {rename Sum.inl ((fun (_ : ℕ) (_ : ℕ) => (1 : MvPolynomial (I n) (OE E))) n b)} *
      ∏ i : Unit, (fun (_ : Unit) n b => PowDivisibleActionIdeal (H n) b) i n b) ^ 1, K₁ n b f := by
    intro n b _ f hf
    simp only [map_one, Ideal.span_singleton_one, pow_one, Finset.univ_unique, Finset.prod_singleton,
      Ideal.top_mul] at hf
    exact (hK₁ n b f).2 hf
  obtain ⟨b, 𝔓, hb, hbn, hfin, hNak, hdep, -, htor⟩ := hM l E m q 0 G' 1 I H₀ K₀ K₁ U Unit
    (fun _ _ => 1) (fun _ n b => PowDivisibleActionIdeal (H n) b) hOk.fd hU hH₀ hLev hJ
  have hOcc : ∀ y j, NormFunctor.OccursAlongUltrafilter U K₀ y j → j = 0 := by
    intro y j hy
    by_contra hj
    have hj' : 0 < j := Nat.pos_of_ne_zero hj
    have h1 : y 1 = 0 := hy 1 fun r => by
      obtain ⟨b₀, hb₀⟩ := hLev (r + 1) (by omega)
      obtain ⟨n₀, hn₀⟩ := hb₀ b₀ le_rfl
      exact (show ∀ᶠ n in (U : Filter ℕ), n₀ ≤ n from hU (eventually_ge_atTop n₀)).mono fun n hn =>
        hK l E m q G' (r + 1) (I n) H₀ (K₀ n) (K₁ n b₀) (hn₀ n hn) j hj' ((hH₀ j).2.2 hj') r (by omega)
    simp at h1
  obtain ⟨x, hxP, hxy, h𝔓x, hdim⟩ := hdep y₀ 0 0 hAug₀ ⟨0, hOcc₀⟩ fun j hj => by
    have := hOcc y₀ j hj
    omega
  have hfinx : RingHom.Finite (A := PS E (q * 1)) (B := (∀ n, NormFunctor.PPa E q m (I n)) ⧸ x)
      ((Ideal.Quotient.mk x).comp (NormFunctor.constantPolyPiHom E q m I)) := by
    have e : (Ideal.Quotient.mk x).comp (NormFunctor.constantPolyPiHom E q m I) =
        (Ideal.Quotient.factor h𝔓x).comp ((Ideal.Quotient.mk 𝔓).comp (NormFunctor.constantPolyPiHom E q m I)) := by
      ext a
      rfl
    rw [e]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective h𝔓x)) hfin
  have hgenO : ∀ c, ∃ o : OE E, y₀ (variableGenerators E q m I c) = o := by
    intro c
    rcases c with i | s
    · exact ⟨⟨_, (hOC l E hOk.fd).mem_of_tendsto (hlimI i) (Eventually.of_forall fun n => Subtype.property _)⟩, rfl⟩
    · exact ⟨⟨_, (hOC l E hOk.fd).mem_of_tendsto (hlimS s) (Eventually.of_forall fun n => Subtype.property _)⟩, rfl⟩
  have hdim' : ((q + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim ((∀ n, NormFunctor.PPa E q m (I n)) ⧸ x) := by
    have e : q * 1 - 0 + 1 = q + 1 := by omega
    rw [e] at hdim
    exact hdim
  obtain ⟨B, σB, g, z₀, hdom, hkd, hz₀g, hz₀σ, hiso, hext⟩ := hS l E (q * 1) (q + 1) _ (NormFunctor.constantPolyPiHom E q m I) x y₀ _
    (variableGenerators E q m I) hOk.fd hxP hfinx hxy hAug₀ hgenO hdim' hN
  have hext' : ∀ z : B.R →+* Ql l, ∃ w : (∀ n, NormFunctor.PPa E q m (I n)) →+* Ql l, 𝔓 ≤ RingHom.ker w ∧
      (∀ a, w (NormFunctor.constantPolyPiHom E q m I a) = z (σB a)) ∧ ∀ c, w (variableGenerators E q m I c) = z (g c) := by
    intro z
    obtain ⟨w, hxw, hwC, hwX⟩ := hext _ id (z.comp (MvPolynomial.eval₂Hom (σB : PS E (q * 1) →+* B.R) g))
      fun p hp => by simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom]; rw [show g = g ∘ id from rfl, hp, map_zero]
    exact ⟨w, h𝔓x.trans hxw, fun a => by simpa using hwC a, fun c => by simpa using hwX c⟩
  have htor' : ∀ z : (∀ n, NormFunctor.PPa E q m (I n)) →+* Ql l, (∀ o : OE E, z (NormFunctor.constantPolyPiHom E q m I (MvPowerSeries.C o)) = o) →
      𝔓 ≤ RingHom.ker z → NormFunctor.TorPtA U (fun n => PowDivisibleActionIdeal (H n) (b n)) z := by
    intro z hz h𝔓
    have e : (fun n => NormFunctor.upA E q m (I n) ((fun (_ : ℕ) (_ : ℕ) => (1 : MvPolynomial (I n) (OE E))) n (b n))) = 1 := by
      funext n
      exact map_one _
    obtain ⟨_, h⟩ := htor z hz h𝔓 (by rw [e, map_one]; exact one_ne_zero)
    exact h
  have hlimI' : ∀ i : ∀ n, I n, Tendsto (fun n => (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
      (U : Filter ℕ) (nhds ((z₀ (g (Sum.inl i)) : OE E) : Ql l)) := fun i => by
    rw [hz₀g]
    exact hlimI i
  have hlimS' : ∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
      (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
      (U : Filter ℕ) (nhds ((z₀ (g (Sum.inr s)) : OE E) : Ql l)) := fun s => by
    rw [hz₀g]
    exact hlimS s
  refine ⟨U, InverseElementsAtLevel inj φ₀, B, fun i b => σB (MvPowerSeries.X (finProdFinEquiv (i, b))), SequenceValue inj φ₀ g, z₀, σB,
    ⟨hU, fun n => ⟨?_, hDC _ _ fun g' hg' N hN => ?_⟩, hdom, hkd, fun i b => ?_, fun γ hγ => ?_,
      fun P' hP' hle hη _ => hiso P' hP' hle fun j => ?_, ⟨1, one_ne_zero, fun ε hε => ?_⟩⟩, fun i b => rfl, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (Gal D.L).inv_mem (hφ _)
  · obtain ⟨i, hi⟩ := hdense n g' hg' N hN
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  · rw [hz₀σ]
    simp [DerivedPatching.cc]
  · simp only [SequenceValue, dif_pos hγ]
    have e : (fun n => (((D.R' (γ n)).toBlocks₁₁.trace : OE E) : Ql l)) =
        fun n => (((D.R' (φ₀ (inj n (ich hγ n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l) := by
      funext n
      rw [show (φ₀ (inj n (ich hγ n)))⁻¹ = γ n from (hγ n).choose_spec]
    rw [e]
    exact hlimI' (ich hγ)
  · have := hη (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at this
    exact this
  · obtain ⟨ε', hε', h⟩ := hGZ l E m D C q Q δ I I₀ inj φ₀ H U b 𝔓 B σB g z₀ hOk polarization_condition hpa hInv hLim hV hQ hδ hδb
      hG hL hC hφ hinj hU hb hbn htor' hz₀σ hlimI' hlimS' hext' ε hε
    exact ⟨ε', hε', fun z hz _ => h z hz⟩
  · intro R r xv hRep hIrr hr hTr hrel
    let f : {γ : ℕ → G // ∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n} → (∀ n, I n) ⊕ (Fin q × Fin m) := fun γ => Sum.inl (ich γ.2)
    let w : MvPolynomial {γ : ℕ → G // ∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n} (PS E (q * 1)) →+* Ql l :=
      MvPolynomial.eval₂Hom ((OE E).subtype.comp MvPowerSeries.constantCoeff) fun γ => ((xv γ.1 : OE E) : Ql l)
    have hXf : (fun γ : {γ : ℕ → G // ∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n} => SequenceValue inj φ₀ g γ.1) = g ∘ f :=
      funext fun γ => by simp only [SequenceValue, dif_pos γ.2]; rfl
    obtain ⟨w', hxw', hw'C, hw'X⟩ := hext _ f w fun p hp => by
      have h0 := hrel p (by rw [hXf]; exact hp)
      calc w p = (OE E).subtype (MvPolynomial.eval₂ MvPowerSeries.constantCoeff
            (fun γ : {γ : ℕ → G // ∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n} => xv γ.1) p) :=
          (MvPolynomial.eval₂_comp_left _ _ _ p).symm
        _ = 0 := by rw [h0, map_zero]
    have hAug : NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m I) w' := fun a => by
      rw [hw'C]
      simp [w, DerivedPatching.cc]
    obtain ⟨j, hj⟩ := hNak w' hAug (h𝔓x.trans hxw')
    have hj0 := hOcc w' j hj
    subst hj0
    refine hend U w' R hU hAug hj hRep hIrr fun i i₀ hii => ?_
    have hγ : ∀ n, (fun n => (φ₀ (inj n (i n)))⁻¹) n ∈ InverseElementsAtLevel inj φ₀ n := fun n => ⟨i n, rfl⟩
    have hi : ich hγ = i := indexChoice_eq hinj i hγ
    have e1 := hw'X ⟨_, hγ⟩
    change w' (variableGenerators E q m I (Sum.inl (ich hγ))) = _ at e1
    rw [hi] at e1
    change w' (fun n => X (Sum.inl (i n))) = _ at e1
    rw [e1]
    simp only [w, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hEL l E m U (InverseElementsAtLevel inj φ₀) r xv R (Gal D.L) _ _ hγ hTr hr
      (hii.mono fun n hn => by show (φ₀ (inj n (i n)))⁻¹ = _; rw [hn]) ((Gal D.L).inv_mem (hφ i₀))

end FramedDeformation.IndexChoiceAssembly
end
end
section

open IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

theorem FramedDeformation.EndomorphismDenseSet.cohomologicalNakayama_holds : FramedDeformation.EndomorphismDenseSet.CohomologicalNakayama := by
  intro l _ E m q G k _ I H₀ K₀ K₁ hL j hj hsub r hr
  obtain ⟨R, _, _, α, ψ, t, 𝔷, γ, Dc, -, -, -, -, -, -, hfree, hH0, hK0, -⟩ := hL
  have hsubH : Subsingleton (Dc.H ((maximalIdeal _).map (α.comp MvPolynomial.C)) j) :=
    (Classical.choice (hH0 j)).subsingleton
  have hH := FramedDeformation.CochainComplexNakayama.of_sub Dc _ j hsubH
  have hI : maximalIdeal _ ^ k ≤ NormFunctor.augmentationSupMaximalPow E (q * 1) r :=
    le_sup_of_le_right (Ideal.pow_le_pow_right hr)
  have h1 := FramedDeformation.CochainComplexNakayama.nakayama_one_mem_of_maximalIdeal_pow_le (α.comp MvPolynomial.C) Dc hfree hj hH hI
  refine (hK0 r hr j 1).1 ?_
  rw [map_one]
  exact h1

end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Filter NumberField

noncomputable section
namespace FramedDeformation.FrobeniusInDecompositionGroup
variable {l : ℕ} [Fact l.Prime]

theorem evAll {I : ℕ → Type} (U : Ultrafilter ℕ) (hne : ∀ n, Nonempty (I n)) (P : ∀ n, I n → Prop)
    (h : ∀ i : ∀ n, I n, ∀ᶠ n in (U : Filter ℕ), P n (i n)) : ∀ᶠ n in (U : Filter ℕ), ∀ j, P n j := by
  by_contra hc
  have hb : ∀ᶠ n in (U : Filter ℕ), ∃ j, ¬ P n j := by
    have := Ultrafilter.eventually_not.2 hc
    exact this.mono fun n hn => by simpa using hn
  let i : ∀ n, I n := fun n => if hn : ∃ j, ¬ P n j then hn.choose else (hne n).some
  have h2 := (h i).and hb
  obtain ⟨n, hn1, hn2⟩ := h2.exists
  have : i n = hn2.choose := by simp only [i, dif_pos hn2]
  exact hn2.choose_spec (this ▸ hn1)

theorem powSmall (c : ℝ) (hc : 0 < c) : ∃ a : ℕ, ‖(l : Ql l)‖ ^ a ≤ c := by
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hc (LocalLiftingRing.norm_l (l := l))
  exact ⟨a, ha.le⟩

theorem hasRepresentativeNear_mono {E' : Cf l} {K : ℕ} {ε ε₁ : ℝ} (h : ε₁ ≤ ε) {x : Trc E' K} {w : Ql l}
    (hx : HasRepresentativeNear ε₁ x w) : HasRepresentativeNear ε x w := by
  obtain ⟨o, h1, h2⟩ := hx
  exact ⟨o, h1, h2.trans h⟩

theorem galPtMono {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) {q k : ℕ} (ex : Fin k → ℕ)
    (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) {ε ε₁ : ℝ} (hε : ε₁ ≤ ε) (η : Fin q → Fin k → Ql l)
    (x : (ℕ → G) → Ql l) (h : GalPt D U ex Q Dn ε₁ η x) : GalPt D U ex Q Dn ε η x := by
  obtain ⟨E', hE, y, hfd, hy, hK⟩ := h
  refine ⟨E', hE, y, hfd, hy, fun K => ?_⟩
  obtain ⟨r, η', h1, h2, h3⟩ := hK K
  refine ⟨r, η', h1, h2.mono fun n hn => ?_, h3⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hn
  exact ⟨a1, a2, a3, a4, fun g hg i j => hasRepresentativeNear_mono hε (a5 g hg i j), a6⟩

theorem frobDec {k : Fld} {P : Ideal Zb} {g : G} (hP : P.IsMaximal) (h : IsFrob k P g) : g ∈ Dec P := by
  have hle : g • P ≤ P := by
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
    set x := g⁻¹ • y
    have hy' : y = g • x := by simp [x]
    rw [hy']
    have h1 := h.2 x
    rcases Nat.eq_zero_or_pos (Nat.card (𝓞 k ⧸ P.under (𝓞 k))) with h0 | h0
    · exfalso
      have h3 := h.2 0
      rw [h0, pow_zero, smul_zero, zero_sub] at h3
      exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using P.neg_mem h3))
    · have h2 : x ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ∈ P := P.pow_mem_of_mem hy _ h0
      simpa using P.add_mem h1 h2
  have hmax : (g • P).IsMaximal := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_equiv _
  exact MulAction.mem_stabilizer_iff.2 (hmax.eq_of_le hP.ne_top hle)

end FramedDeformation.FrobeniusInDecompositionGroup
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Filter NumberField

noncomputable section
namespace FramedDeformation.BlockInverseSeparation
variable {l : ℕ} [Fact l.Prime]

theorem blkInv {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) (hOk : D.Ok) {g : G} (hgF : g ∈ Gal D.F)
    (hgL : g ∈ Gal D.L) :
    (D.R' g).toBlocks₁₁ * (D.R' g⁻¹).toBlocks₁₁ = 1 ∧ (D.R' g⁻¹).toBlocks₁₁ * (D.R' g).toBlocks₁₁ = 1 := by
  have gh := hOk.lift.gh
  have key : ∀ a b : G, a ∈ Gal D.F → b ∈ Gal D.F → b ∈ Gal D.L → a * b = 1 →
      (D.R' a).toBlocks₁₁ * (D.R' b).toBlocks₁₁ = 1 := by
    intro a b ha hb hbL hab
    have h1 := gh.hom a ha b hb
    rw [hab, gh.one] at h1
    have h2 := congrArg Matrix.toBlocks₁₁ h1
    rw [← Matrix.fromBlocks_toBlocks (D.R' a), ← Matrix.fromBlocks_toBlocks (D.R' b),
      Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, (gh.ev b hb hbL).2] at h2
    rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁] at h2
    simpa using h2.symm
  exact ⟨key g g⁻¹ hgF (inv_mem hgF) (inv_mem hgL) (mul_inv_cancel g),
    key g⁻¹ g (inv_mem hgF) hgF hgL (inv_mul_cancel g)⟩


theorem sepApply (hS : EigenvalueSeparation.Sep) {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) (hOk : D.Ok) {q : ℕ}
    (Q : ℕ → TaylorWilesPrimes q) (δ : ℝ) (U : Ultrafilter ℕ) (c₀ : Fin q × Fin m → Ql l)
    (hQ : ∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L) (hδ : 0 < δ)
    (hδb : ∀ n i, δ ≤ ‖((D.R' ((Q n).φ i)).toBlocks₁₁.map ((↑) : OE E → Ql l)).charpoly.discr‖)
    (hlim : ∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
      (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
      (U : Filter ℕ) (nhds (c₀ s))) :
    ∃ ε₂ > (0 : ℝ), ∀ t : Fin q × Fin m → Ql l,
      (∀ s : Fin q × Fin m, ‖NormFunctor.elementarySymmetricValue (fun j => t (s.1, j)) (s.2.val + 1) - c₀ s‖ ≤ ε₂) →
      ∀ i, Function.Injective fun j => t (i, j) := by
  have hφ : ∀ n i, (Q n).φ i ∈ Gal D.F ∧ (Q n).φ i ∈ Gal D.L := fun n i =>
    ⟨((hQ n).1.frob i).1, (hQ n).2 i (FrobeniusInDecompositionGroup.frobDec ((hQ n).1.max i) ((hQ n).1.frob i))⟩
  let f : OE E →+* Ql l := (OE E).subtype
  let A : ℕ → Fin q → Matrix (Fin m) (Fin m) (Ql l) := fun n i =>
    (D.R' ((Q n).φ i)).toBlocks₁₁.map f
  let Bi : ℕ → Fin q → Matrix (Fin m) (Fin m) (Ql l) := fun n i =>
    (D.R' ((Q n).φ i)⁻¹).toBlocks₁₁.map f
  have hAB : ∀ n i, A n i * Bi n i = 1 ∧ Bi n i * A n i = 1 := by
    intro n i
    obtain ⟨h1, h2⟩ := blkInv D hOk (hφ n i).1 (hφ n i).2
    refine ⟨?_, ?_⟩
    · simp only [A, Bi, ← Matrix.map_mul, h1, Matrix.map_one _ f.map_zero f.map_one]
    · simp only [A, Bi, ← Matrix.map_mul, h2, Matrix.map_one _ f.map_zero f.map_one]
  have hU : ∀ n i, IsUnit (A n i) := fun n i => ⟨⟨A n i, Bi n i, (hAB n i).1, (hAB n i).2⟩, rfl⟩
  have hinv : ∀ n i, (A n i)⁻¹ = Bi n i := fun n i => Matrix.inv_eq_right_inv (hAB n i).1
  refine hS l m q δ U A c₀ hδ hU (fun n i j k => LocalLiftingRing.nle _) (fun n i j k => ?_) hδb (fun s => ?_)
  · rw [hinv]; exact LocalLiftingRing.nle _
  · convert hlim s using 2 with n
    rw [hinv]
    simp only [Bi, Matrix.charpoly_map, Polynomial.coeff_map]
    simp [f]


theorem close {E : Cf l} (B : CompleteNoetherianLocalAlgebra E) (z : PolarisedDeformation.Pt B) (z₀ : OPt B) (ε' : ℝ)
    (h : ∀ s, z₀ s = 0 → ‖z s‖ ≤ ε') (b : B.R) : ‖z b - ((z₀ b : OE E) : Ql l)‖ ≤ ε' := by
  have h1 : z₀ (b - algebraMap (OE E) B.R (z₀ b)) = 0 := by
    rw [map_sub, AlgHom.commutes]; simp
  have h2 := h _ h1
  rw [map_sub, AlgHom.commutes] at h2
  exact h2

theorem ptC {E : Cf l} (B : CompleteNoetherianLocalAlgebra E) (z : PolarisedDeformation.Pt B) (o : OE E) :
    z (algebraMap (OE E) B.R o) = (o : Ql l) := by
  rw [AlgHom.commutes]; rfl

theorem coe_esymm_eq {E' : Cf l} {m : ℕ} (t : Fin m → OE E') (k : ℕ) :
    ((NormFunctor.elementarySymmetricValue t k : OE E') : Ql l) = NormFunctor.elementarySymmetricValue (fun j => (t j : Ql l)) k := by
  unfold NormFunctor.elementarySymmetricValue
  show (OE E').subtype (∑ S ∈ _, ∏ i ∈ S, t i) = _
  rw [map_sum]; simp_rw [map_prod]; rfl

theorem firstEq {m : ℕ} (s : Fin m) : TameTaylorWilesSystems.firstS m (s.val + 1) = Finset.univ.filter (· ≤ s) := by
  ext i
  simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

theorem aDist {E' : Cf l} {q m : ℕ} (t : Fin q × Fin m → (OE E')ˣ)
    (h : ∀ i, Function.Injective fun j => (((t (i, j) : OE E') : Ql l))) :
    ∃ a : ℕ, ∀ i s s', s ≠ s' →
      ‖(l : Ql l)‖ ^ a ≤ ‖((t (i, s) : OE E') : Ql l) - (t (i, s') : OE E')‖ := by
  have hpos : ∀ p : Fin q × Fin m × Fin m, p.2.1 ≠ p.2.2 →
      0 < ‖((t (p.1, p.2.1) : OE E') : Ql l) - (t (p.1, p.2.2) : OE E')‖ := by
    intro p hp
    exact norm_pos_iff.2 (sub_ne_zero.2 fun he => hp (h p.1 he))
  let a : Fin q × Fin m × Fin m → ℕ := fun p =>
    if hp : p.2.1 ≠ p.2.2 then (FrobeniusInDecompositionGroup.powSmall (l := l) _ (hpos p hp)).choose else 0
  refine ⟨Finset.univ.sup a, fun i s s' hss => ?_⟩
  have ha : a (i, s, s') ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ _)
  have hl : ‖(l : Ql l)‖ ≤ 1 := (LocalLiftingRing.norm_l (l := l)).le
  calc ‖(l : Ql l)‖ ^ Finset.univ.sup a ≤ ‖(l : Ql l)‖ ^ a (i, s, s') :=
        pow_le_pow_of_le_one (norm_nonneg _) hl ha
    _ ≤ _ := by
        have := (FrobeniusInDecompositionGroup.powSmall (l := l) _ (hpos (i, s, s') hss)).choose_spec
        simp only [a, dif_pos hss]
        exact this

end FramedDeformation.BlockInverseSeparation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Filter NumberField MvPolynomial

noncomputable section
namespace FramedDeformation.GaloisZDeduction

theorem nearbyPointsGalois_of_separation (hS : EigenvalueSeparation.Sep) : EndomorphismDenseSet.NearbyPointsGalois := by
  intro l _ E m D C q Q δ I I₀ inj φ₀ H U b 𝔓 B σB g z₀ hOk polarization_condition hpa hInv hLim hV hQ hδ hδb hGO hLG hCC
    hφ₀ hinj hU hb hbn htor hz₀σ hlimI hlimS hw ε hε
  obtain ⟨ε₂, hε₂, hsep⟩ := BlockInverseSeparation.sepApply hS D hOk Q δ U
    (fun s => ((z₀ (g (Sum.inr s)) : OE E) : Ql l)) hQ hδ hδb hlimS
  obtain ⟨a₀, ha₀⟩ := hLG l E m D C hOk polarization_condition hpa
  have hε₁ : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  obtain ⟨ε₀, hε₀, hLG'⟩ := ha₀ (min ε (1 / 2)) hε₁
  refine ⟨min (ε₀ / 2) ε₂, lt_min (half_pos hε₀) hε₂, fun z hz => ?_⟩
  have hcl := BlockInverseSeparation.close B z z₀ _ hz
  obtain ⟨w, hw𝔓, hwσ, hwg⟩ := hw z.toRingHom
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hwσ hwg
  have hwC : ∀ o : OE E, w (NormFunctor.constantPolyPiHom E q m I (MvPowerSeries.C o)) = o := by
    intro o
    rw [hwσ]
    have : (MvPowerSeries.C o : PolarisedDeformation.PS E (q * 1)) = algebraMap (OE E) (PolarisedDeformation.PS E (q * 1)) o := rfl
    rw [this, AlgHom.commutes, BlockInverseSeparation.ptC]
  obtain ⟨E', hE, z', t, hfd, hz'w, hesy, htk⟩ := htor w hwC hw𝔓
  let η : Fin q → OE E' := fun i => z' (NormFunctor.constantPolyPiHom E q m I (NormFunctor.etaVariable E i))
  have hinjt : ∀ i, Function.Injective fun j => ((t (i, j) : OE E') : Ql l) := by
    refine hsep (fun s => ((t s : OE E') : Ql l)) fun s => ?_
    have h1 := BlockInverseSeparation.coe_esymm_eq (fun j => (t (s.1, j) : OE E')) (s.2.val + 1)
    rw [← hesy s, hz'w] at h1
    rw [← h1]
    have h2 : w (fun _ => X (Sum.inr s)) = z (g (Sum.inr s)) := hwg (Sum.inr s)
    rw [h2]
    exact (hcl _).trans (min_le_right _ _)
  have hinjU : ∀ i, Function.Injective fun s => t (i, s) := by
    intro i s s' h
    exact hinjt i (by simp only at h ⊢; rw [h])
  obtain ⟨a, ha⟩ := BlockInverseSeparation.aDist t hinjt
  obtain ⟨e, he⟩ := hLG' a q
  let xg : (ℕ → G) → OE E' := fun γ => z' (EndomorphismDenseSet.SequenceValue inj φ₀ (EndomorphismDenseSet.variableGenerators E q m I) γ)
  have hne : ∀ n, Nonempty (I n) := fun n => by
    obtain ⟨i, _⟩ := (H n).dense 1 (one_mem _) ⊥ inferInstance
    exact ⟨i⟩
  have hfam : ∀ K : ℕ, ∃ r : ℕ → G → BlockMatrix₃ m (Trc E' K),
      (∀ᶠ n in (U : Filter ℕ), NormFunctor.TorsionPointOfLevel D (DefiniteSystemTruncation.tC C a₀) (Q n) (min ε (1 / 2)) hE
        (fun s => NormFunctor.mkT E' K (t s)) (fun s => NormFunctor.mkT E' K (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) (r n)) ∧
      ∀ γ : ℕ → G, (∀ n, γ n ∈ EndomorphismDenseSet.InverseElementsAtLevel inj φ₀ n) →
        ∀ᶠ n in (U : Filter ℕ), (r n (γ n)).toBlocks₁₁.trace = NormFunctor.mkT E' K (xg γ) := by
    intro K
    obtain ⟨S, hSU, x, hx, hxi⟩ := htk (K + e * (a + 1))
    have hApx : ∀ᶠ n in (U : Filter ℕ), ∀ j : I n, ∀ hn : n ∈ S, HasRepresentativeNear ε₀ (x n hn (X (Sum.inl j)))
        (((D.R' (φ₀ (inj n j))⁻¹).toBlocks₁₁.trace : OE E) : Ql l) := by
      refine FrobeniusInDecompositionGroup.evAll U hne (fun n j => ∀ hn : n ∈ S, HasRepresentativeNear ε₀ (x n hn (X (Sum.inl j)))
        (((D.R' (φ₀ (inj n j))⁻¹).toBlocks₁₁.trace : OE E) : Ql l)) fun i => ?_
      have h3 := (Metric.tendsto_nhds.1 (hlimI i)) _ (half_pos hε₀)
      filter_upwards [hxi i, h3] with n hn1 hn3 hn
      refine ⟨z' fun n => X (Sum.inl (i n)), (hn1 hn).symm, ?_⟩
      have h4 : ((z' fun n => X (Sum.inl (i n)) : OE E') : Ql l) = z (g (Sum.inl i)) := by
        rw [hz'w]; exact hwg (Sum.inl i)
      rw [h4]
      have h5 := (hcl (g (Sum.inl i))).trans (min_le_left _ _)
      rw [dist_comm, dist_eq_norm] at hn3
      calc ‖z (g (Sum.inl i)) - (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l)‖
          ≤ ‖z (g (Sum.inl i)) - ((z₀ (g (Sum.inl i)) : OE E) : Ql l)‖ +
            ‖((z₀ (g (Sum.inl i)) : OE E) : Ql l) -
              (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε₀ / 2 + ε₀ / 2 := add_le_add h5 hn3.le
        _ = ε₀ := by ring
    have hgood : ∀ᶠ n in (U : Filter ℕ), n ∈ S ∧ K + e * (a + 1) ≤ n ∧ K + e * (a + 1) ≤ b n ∧
        ∀ j : I n, ∀ hn : n ∈ S, HasRepresentativeNear ε₀ (x n hn (X (Sum.inl j)))
          (((D.R' (φ₀ (inj n j))⁻¹).toBlocks₁₁.trace : OE E) : Ql l) := by
      filter_upwards [hSU, hU (eventually_ge_atTop (K + e * (a + 1))),
        hU (hb.eventually (eventually_ge_atTop (K + e * (a + 1)))), hApx] with n h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hr : ∀ n, ∃ r : G → BlockMatrix₃ m (Trc E' K), ∀ hn : n ∈ S, K + e * (a + 1) ≤ n → K + e * (a + 1) ≤ b n →
        (∀ j : I n, HasRepresentativeNear ε₀ (x n hn (X (Sum.inl j))) (((D.R' (φ₀ (inj n j))⁻¹).toBlocks₁₁.trace : OE E) : Ql l)) →
        NormFunctor.TorsionPointOfLevel D (DefiniteSystemTruncation.tC C a₀) (Q n) (min ε (1 / 2)) hE (fun s => NormFunctor.mkT E' K (t s))
          (fun s => NormFunctor.mkT E' K (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) r ∧
        ∀ j : I n, (r (φ₀ (inj n j))⁻¹).toBlocks₁₁.trace =
          DefiniteSystemTruncation.rdc E' (Nat.le_add_right K _) (x n hn (X (Sum.inl j))) := by
      intro n
      by_cases hn : ∃ hn1 : n ∈ S, K + e * (a + 1) ≤ n ∧ K + e * (a + 1) ≤ b n ∧
          ∀ j : I n, HasRepresentativeNear ε₀ (x n hn1 (X (Sum.inl j))) (((D.R' (φ₀ (inj n j))⁻¹).toBlocks₁₁.trace : OE E) : Ql l)
      · obtain ⟨hn1, hn2, hn3, hn4⟩ := hn
        obtain ⟨r, h1, h2⟩ := he (Q n) n (I n) (φ₀ ∘ inj n) (H n) E' hE (K + e * (a + 1)) (b n) K
          (x n hn1) t η hfd (hQ n).1 hn2 hn3 le_rfl
          (fun p hp => RingHom.mem_ker.1 ((hx n hn1).1 (show p ∈ EndomorphismDenseSet.PowDivisibleActionIdeal (H n) (b n) from hp)))
          (fun o => by rw [(hx n hn1).2.1 o]; rfl)
          (fun s => (hx n hn1).2.2.1 s)
          (fun s => by rw [(hx n hn1).2.2.2 s, BlockInverseSeparation.firstEq])
          hn4 ha
        exact ⟨r, fun _ _ _ _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hn⟩
    choose r hr using hr
    refine ⟨r, ?_, ?_⟩
    · filter_upwards [hgood] with n hn
      exact (hr n hn.1 hn.2.1 hn.2.2.1 fun j => hn.2.2.2 j hn.1).1
    · intro γ hγ
      filter_upwards [hgood, hxi (EndomorphismDenseSet.ich hγ)] with n hn hn1
      have hγn : γ n = (φ₀ (inj n (EndomorphismDenseSet.ich hγ n)))⁻¹ := ((hγ n).choose_spec).symm
      rw [hγn, (hr n hn.1 hn.2.1 hn.2.2.1 fun j => hn.2.2.2 j hn.1).2, hn1 hn.1]
      simp only [xg, EndomorphismDenseSet.SequenceValue, dif_pos hγ, EndomorphismDenseSet.variableGenerators, Sum.elim_inl]
      rfl
  have hGal := hGO l E m q D (DefiniteSystemTruncation.tC C a₀) C.up U Q (EndomorphismDenseSet.InverseElementsAtLevel inj φ₀) (min ε (1 / 2)) E' hE t η xg hOk hfd hU
    (fun n => (hQ n).1) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    (hCC l m C a₀ D.pol D.F D.L (fun g => (D.a g : Ql l)) hOk.cm.fd hOk.cm.le hInv hLim) hV hinjU
    hfam
  have hGal' := FrobeniusInDecompositionGroup.galPtMono D U _ Q _ (min_le_left ε (1 / 2)) _ _ hGal
  have hηe : (fun (i : Fin q) (c : Fin 1) => z (σB (MvPowerSeries.X (finProdFinEquiv (i, c))))) =
      fun (i : Fin q) (_ : Fin 1) => ((η i : OE E') : Ql l) := by
    funext i c
    have hc : c = 0 := Subsingleton.elim _ _
    subst hc
    simp only [η]
    rw [hz'w, hwσ]
  have hxe : (fun γ => z (EndomorphismDenseSet.SequenceValue inj φ₀ g γ)) = fun γ => ((xg γ : OE E') : Ql l) := by
    funext γ
    simp only [xg, EndomorphismDenseSet.SequenceValue]
    split_ifs with h
    · rw [hz'w]; exact (hwg _).symm
    · simp
  rw [hηe, hxe]
  exact hGal'

end FramedDeformation.GaloisZDeduction
end
end
section

theorem FramedDeformation.EndomorphismDenseSet.nearbyPointsGalois_holds₂ : FramedDeformation.EndomorphismDenseSet.NearbyPointsGalois := FramedDeformation.GaloisZDeduction.nearbyPointsGalois_of_separation FramedDeformation.EigenvalueSeparation.sep_holds

end
section

open scoped Matrix Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open FramedDeformation.EndomorphismDenseSet

noncomputable section
namespace FramedDeformation.EndomorphismLimit

theorem oClosed : OClosed := by
  intro l _ E fd
  exact LocalGlobalTorsion.T.GaloisCharacterChoice.isClosed_coefficientRing fd

theorem endLim : EndLim := by
  intro l _ E m U Dn r xv R H γ g₀ hγ hTr hr hev hg₀
  have h1 := hTr γ hγ
  have h2 : Tendsto (fun n => (((r (γ n)).toBlocks₁₁.trace : OE E) : Ql l)) (U : Filter ℕ)
      (nhds (((r g₀).toBlocks₁₁.trace : OE E) : Ql l)) :=
    tendsto_const_nhds.congr' (hev.mono fun n hn => by simp only [hn])
  rw [tendsto_nhds_unique h1 h2, ← hr g₀ hg₀]
  simp [Matrix.trace]

theorem densityFromApproximation_holds : DensityFromApproximation := by
  intro S H h g hg
  rw [mem_closure_iff_nhds]
  intro V hV
  have h1 : (fun u : G => u * g) ⁻¹' V ∈ 𝓝 (1 : G) :=
    (continuous_mul_const g).continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨N, hN, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 h1
  obtain ⟨s, hs, hsN⟩ := h g hg N hN
  refine ⟨s, ?_, hs⟩
  have := hsub hsN
  simpa using this

end FramedDeformation.EndomorphismLimit
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.CyclotomicConjugationRationality

namespace T
def EpsConj : Prop := ∀ (l : ℕ) [Fact l.Prime] (c : G), PolarisedDeformation.GreenbergWilesCohomology.Conj c → eps l c = -1
def Rat : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L : Fld) (R : Rep m (Ol l)), FiniteDimensional ℚ L →
  IsRep (Gal L) R → AutomorphyLifting.UnrAe L R →
  ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ g ∈ Gal L, ∀ i j, (gen R g).val i j ∈ E
end T
end FramedDeformation.CyclotomicConjugationRationality
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Matrix FramedDeformation.GradedHomFromPairing FramedDeformation.GradedHomCyclotomicCharacter FramedDeformation.GradedHomRationality FramedDeformation.GradedHomContinuity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.GradedHomCoefficientField

lemma off_sub {B B' : Finset ℕ} (h : B' ⊆ B) {P : Ideal Zb} (hP : Off B P) : Off B' P :=
  fun p hp => hP p (h hp)

lemma coef {l : ℕ} [Fact l.Prime] {m : ℕ} (E1 E2 : Cf l) (f1 : FiniteDimensional ℚ_[l] E1)
    (f2 : FiniteDimensional ℚ_[l] E2) (X X' : GL (Fin m) (Ol l)) : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧
    E1 ≤ E ∧ E2 ≤ E ∧ ∀ i j, (((X.val i j : Ol l) : Ql l) ∈ E ∧ (((X⁻¹).val i j : Ol l) : Ql l) ∈ E) ∧
      (((X'.val i j : Ol l) : Ql l) ∈ E ∧ (((X'⁻¹).val i j : Ol l) : Ql l) ∈ E) := by
  let M : Fin 4 → Matrix (Fin m) (Fin m) (Ol l) := ![X.val, (X⁻¹).val, X'.val, (X'⁻¹).val]
  let S : Set (Ql l) := Set.range fun q : Fin 4 × Fin m × Fin m => ((M q.1 q.2.1 q.2.2 : Ol l) : Ql l)
  have : Finite S := Set.finite_range _
  let E3 := IntermediateField.adjoin ℚ_[l] S
  have f3 : FiniteDimensional ℚ_[l] E3 :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hS : ∀ q : Fin 4, ∀ i j, ((M q i j : Ol l) : Ql l) ∈ E1 ⊔ E2 ⊔ E3 := fun q i j =>
    (le_sup_right : E3 ≤ E1 ⊔ E2 ⊔ E3) (IntermediateField.subset_adjoin _ _ ⟨(q, i, j), rfl⟩)
  exact ⟨E1 ⊔ E2 ⊔ E3, inferInstance, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    fun i j => ⟨⟨hS 0 i j, hS 1 i j⟩, hS 2 i j, hS 3 i j⟩⟩

theorem conv_of (hE : FramedDeformation.CyclotomicConjugationRationality.T.EpsConj) (hRat : FramedDeformation.CyclotomicConjugationRationality.T.Rat) : FramedDeformation.DefiniteSystemTruncation.T.Conv := by
  intro l _ m iw L _ ι wt π' R R' sd p
  have fd : Fd L := sd.bf.fd
  have hcm : CM (kp L) L := fd.1
  have fL : FiniteDimensional ℚ L := hcm.fd
  obtain ⟨c, X, X', hc, hX, hX', hXX⟩ := p.pairingCondition
  obtain ⟨BR, hBR⟩ := p.ae
  obtain ⟨-, BA, hBA⟩ := sd.attachedInitial
  have aeR' : AutomorphyLifting.UnrAe L R' := ⟨BA, fun P hP ho => (hBA P hP ho).2.1⟩
  obtain ⟨E1, f1, h1⟩ := hRat l m L R fL p.rep p.ae
  obtain ⟨E2, f2, h2⟩ := hRat l m L R' fL p.rep' aeR'
  obtain ⟨E, fE, le1, le2, hXE⟩ := coef E1 E2 f1 f2 X X'
  have Hh := hyp (m := m) hcm p.rep hc hX
  have Hh' := hyp (m := m) hcm p.rep' hc hX'
  have sB : BR ⊆ insert l (BR ∪ BA) := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have sB' : BA ⊆ insert l (BR ∪ BA) := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  have hlB : ∀ P : Ideal Zb, Off (insert l (BR ∪ BA)) P → (l : Zb) ∉ P := fun P h =>
    h l (Finset.mem_insert_self _ _) Fact.out
  have blk : ∀ (R : Rep m (Ol l)) (X : GL (Fin m) (Ol l)), ∀ g ∈ Gal L,
      (rT L c R X g).toBlocks₁₁ = (gen R g).val := fun R X g hg => rr_upperLeft_block g hg
  have hinf : ∀ h ∈ CyclotomicTowerGroup l L, h ∈ Gal L := fun h hh => (Subgroup.mem_inf.1 hh).1
  have eS : RegSet L (rT L c R' X') = RegularSemisimpleElements L R' := Set.ext fun h =>
    ⟨fun ⟨a1, a2⟩ => ⟨a1, by rwa [blk R' X' h (hinf h a1)] at a2⟩,
     fun ⟨a1, a2⟩ => ⟨a1, by rwa [blk R' X' h (hinf h a1)]⟩⟩
  have bigE : ∀ R0 : Rep m (Ol l), ∀ X0 : GL (Fin m) (Ol l),
      (fun h => (rT L c R0 X0 h).toBlocks₁₁) '' RegSet L (rT L c R' X') = (fun h => (gen R0 h).val) '' RegularSemisimpleElements L R' := by
    intro R0 X0; rw [eS]; exact Set.image_congr fun h hh => blk R0 X0 h (hinf h hh.1)
  refine ⟨insert l (BR ∪ BA), aa (Gal L) c (bq l m), rT L c R X, rT L c R' X', ⟨?_, fd, Finset.mem_insert_self _ _,
    gHom Hh True L rfl, gHom Hh' True L rfl, ?_, ?_, ?_, cong hcm hc p.red hXX, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := sd.one; omega
  · intro _ c' hc'
    rw [aa_of_not_mem _ (hcm.cx c' hc'), bq_eq_eps_inv_pow, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right (PolarisedDeformation.hf.conj_sq hc),
      inv_eq_of_mul_eq_one_right (PolarisedDeformation.hf.conj_sq hc'), LocalLiftingRing.B.eps_mul, hE l c hc, hE l c' hc']
    norm_num
  · refine ⟨E, fE, fun g hg => ?_⟩
    obtain ⟨ha, hr⟩ := rat (m := m) hcm hc E (fun g hg i j => le1 (h1 g hg i j)) (fun i j => (hXE i j).1) g hg
    obtain ⟨-, hr'⟩ := rat (m := m) hcm hc E (fun g hg i j => le2 (h2 g hg i j)) (fun i j => (hXE i j).2) g hg
    exact ⟨ha, fun i j => ⟨hr i j, hr' i j⟩⟩
  · intro ε hε
    obtain ⟨N1, n1, k1⟩ := FramedDeformation.GradedHomContinuity.cont (c := c) (X := X) p.rep hε
    obtain ⟨N2, n2, k2⟩ := FramedDeformation.GradedHomContinuity.cont (c := c) (X := X') p.rep' hε
    refine ⟨N1 ⊔ N2 ⊔ L, inferInstance, fun g _ hg i j => ?_⟩
    have gL : g ∈ Gal L := Gal_anti le_sup_right hg
    have g12 : g ∈ Gal (N1 ⊔ N2) := Gal_anti le_sup_left hg
    exact ⟨k1 g gL (Gal_anti le_sup_left g12) i j, k2 g gL (Gal_anti le_sup_right g12) i j⟩
  · intro P hP ho g hg
    exact ⟨unr hcm hP (hlB P ho) (hBR P hP (off_sub sB ho)) g hg,
      unr hcm hP (hlB P ho) (hBA P hP (off_sub sB' ho)).2.1 g hg⟩
  · rw [bigE]; exact p.big
  · rw [bigE]; exact p.big'
  · intro P hP _ hl
    obtain ⟨⟨X0, N, fN, hN⟩, h2⟩ := p.off P hP hl
    refine ⟨⟨X0, N, fN, fun g hg => ?_⟩, fun N fN Z hZ => h2 N fN Z fun g hg => ?_⟩
    · rw [blk R X g hg.1.2, blk R' X' g hg.1.2]; exact hN g hg
    · have := hZ g hg; rwa [blk R' X' g hg.1.2] at this
  · exact fun g hg => blk R X g hg
  · exact fun g hg => blk R' X' g hg
  · intro g hg
    rw [aa_of_mem _ hg, bq_eq_eps_inv_pow, ← mul_pow, eps_inv_mul, one_pow]
  · exact fun P hP ho => (hBA P hP (off_sub sB' ho)).1

end FramedDeformation.GradedHomCoefficientField
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.CyclotomicCharacterAtConjugation

theorem eps_of_conj (l : ℕ) [Fact l.Prime] (c : G) (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : eps l c = -1 := by
  obtain ⟨φ, h⟩ := hc
  have key : ((cyclotomicCharacter Qb l c.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) = -1 := by
    refine (PadicInt.ext_of_toZModPow).1 fun m => ?_
    rw [cyclotomicCharacter.toZModPow, map_neg, map_one]
    symm
    refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
    have hz : (t : Qb) ^ l ^ m = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
    have l0 : l ^ m ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
    have : NeZero (l ^ m) := ⟨l0⟩
    have n1 : ‖φ t‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz, map_one]) l0
    obtain ⟨d, hd⟩ : l ^ m ∣ (-1 : ZMod (l ^ m)).val + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by simp)
    refine mul_right_cancel₀ t.ne_zero ?_
    rw [← pow_succ, hd, pow_mul, hz, one_pow]
    refine φ.injective ?_
    show φ (c t * t) = φ 1
    rw [map_mul, h, Complex.conj_mul', n1]; simp
  have key2 : (((cyclotomicCharacter Qb l c.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) = -1 := by
    rw [key, PadicInt.coe_neg, PadicInt.coe_one]
  unfold eps
  rw [key2, map_neg, map_one]

end FramedDeformation.CyclotomicCharacterAtConjugation

theorem FramedDeformation.CyclotomicConjugationRationality.epsConj_holds : FramedDeformation.CyclotomicConjugationRationality.T.EpsConj := fun l _ c hc => FramedDeformation.CyclotomicCharacterAtConjugation.eps_of_conj l c hc

end
end
