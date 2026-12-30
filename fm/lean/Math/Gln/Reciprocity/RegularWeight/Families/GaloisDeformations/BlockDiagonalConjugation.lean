import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeActionTransfer
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.PointGluing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.UnramifiedCharacters
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Dilation
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.IntegralLocalization
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace TraceFromCharpoly
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem supKill {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (P : Ideal T) [P.IsPrime] (a : Ob)
    (hs : 𝒦.Sup P a) (f : T) (hf : ∀ j (v : 𝒦.K j a), f • v = 0) : f ∈ P := by
  by_contra hP
  obtain ⟨j, hj⟩ := hs
  apply hj
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  intro v
  exact ⟨f, hP, hf j v⟩

theorem locMax {A : Type} [CommRing A] [IsLocalRing A] [Algebra (OE E) A] (Ω : CompleteNoetherianLocalAlgebra E) (φ : A →+* Ω.R)
    (hφ : ∀ o : OE E, φ (algebraMap (OE E) A o) = algebraMap (OE E) Ω.R o) :
    (maximalIdeal A).map φ ≤ maximalIdeal Ω.R := by
  have hsurj : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal Ω.R)).comp φ) := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨o, ho⟩ := Ω.res x
    refine ⟨algebraMap (OE E) A o, ?_⟩
    simp only [RingHom.comp_apply, hφ]
    exact (Ideal.Quotient.eq.2 ho).symm
  let _ := Ideal.Quotient.field (maximalIdeal Ω.R)
  have hmax : (RingHom.ker ((Ideal.Quotient.mk (maximalIdeal Ω.R)).comp φ)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hsurj
  have heq := IsLocalRing.eq_maximalIdeal hmax
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [← heq] at ha
  simpa [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] using ha

theorem eqOfGen {A : Type} [CommRing A] [IsLocalRing A] [Algebra (OE E) A] (Ω : CompleteNoetherianLocalAlgebra E) (φ₁ φ₂ : A →+* Ω.R)
    (h₁ : ∀ o : OE E, φ₁ (algebraMap (OE E) A o) = algebraMap (OE E) Ω.R o)
    (h₂ : ∀ o : OE E, φ₂ (algebraMap (OE E) A o) = algebraMap (OE E) Ω.R o) (S : Set A)
    (hS : ∀ s ∈ S, φ₁ s = φ₂ s)
    (hg : ∀ (a : A) (K : ℕ), ∃ a' ∈ Algebra.adjoin (OE E) S, a - a' ∈ maximalIdeal A ^ K) (a : A) :
    φ₁ a = φ₂ a := by
  let ψ₁ : A →ₐ[OE E] Ω.R := { φ₁ with commutes' := h₁ }
  let ψ₂ : A →ₐ[OE E] Ω.R := { φ₂ with commutes' := h₂ }
  have hadj : Algebra.adjoin (OE E) S ≤ AlgHom.equalizer ψ₁ ψ₂ := Algebra.adjoin_le fun s hs => hS s hs
  have hm : ∀ (φ : A →+* Ω.R) (K : ℕ) (x : A), (maximalIdeal A).map φ ≤ maximalIdeal Ω.R →
      x ∈ maximalIdeal A ^ K → φ x ∈ maximalIdeal Ω.R ^ K := by
    intro φ K x hφ hx
    have : φ x ∈ (maximalIdeal A ^ K).map φ := Ideal.mem_map_of_mem φ hx
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hφ K this
  have hK : ∀ K : ℕ, φ₁ a - φ₂ a ∈ maximalIdeal Ω.R ^ K := by
    intro K
    obtain ⟨a', ha', hd⟩ := hg a K
    have he : φ₁ a' = φ₂ a' := hadj ha'
    have e1 := hm φ₁ K _ (locMax Ω φ₁ h₁) hd
    have e2 := hm φ₂ K _ (locMax Ω φ₂ h₂) hd
    have : φ₁ a - φ₂ a = φ₁ (a - a') - φ₂ (a - a') := by rw [map_sub, map_sub, he]; ring
    rw [this]; exact Ideal.sub_mem _ e1 e2
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal Ω.R) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have : φ₁ a - φ₂ a ∈ (⊥ : Ideal Ω.R) := hbot ▸ Ideal.mem_iInf.2 hK
  exact sub_eq_zero.1 ((Submodule.mem_bot _).1 this)

theorem umax {a b s : Ql l} {ε : ℝ} (ha : ‖a - s‖ ≤ ε) (hb : ‖b - s‖ ≤ ε) : ‖a - b‖ ≤ ε := by
  have h := IsUltrametricDist.norm_add_le_max (a - s) (s - b)
  rw [sub_add_sub_cancel, norm_sub_rev s b] at h
  exact h.trans (max_le ha hb)

theorem optLt (R : CompleteNoetherianLocalAlgebra E) (ξ : OPt R) {x : R.R} (hx : x ∈ maximalIdeal R.R) : ‖((ξ x : OE E) : Ql l)‖ < 1 :=
  LocalLiftingRing.pt_lt (OPt.pt ξ) hx

theorem charpoly_toBlocks_eq_of_conj {m : ℕ} {K : Type} [Field K] {pol : Prop} {M N g : BlockMatrix₃ m K} (hg : IsIdentityComponentMultiplierOne pol g) (hu : IsUnit g)
    (h : M * g = g * N) : M.toBlocks₁₁.charpoly = N.toBlocks₁₁.charpoly := by
  have h11 : M.toBlocks₁₁ * g.toBlocks₁₁ = g.toBlocks₁₁ * N.toBlocks₁₁ := by
    have := congrArg Matrix.toBlocks₁₁ h
    rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks g, ← Matrix.fromBlocks_toBlocks N,
      hg.1, hg.2.1, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at this
    simpa using this
  have hdet : g.toBlocks₁₁.det ≠ 0 := by
    have hd := (Matrix.isUnit_iff_isUnit_det g).1 hu
    rw [← Matrix.fromBlocks_toBlocks g, hg.1, hg.2.1, Matrix.det_fromBlocks_zero₂₁] at hd
    exact left_ne_zero_of_mul hd.ne_zero
  have hM : M.toBlocks₁₁ = g.toBlocks₁₁ * N.toBlocks₁₁ * g.toBlocks₁₁⁻¹ := by
    rw [← h11, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.mul_one]
  rw [hM, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.mul_one]

theorem decompGroup_le_gal (F : Fld) (T : Finset (Ideal Zb)) (c : NumberField.InfinitePlace F → Gal F) (v : FramedPlace F T) :
    dgp F T c v ≤ Gal F := by
  rcases v with P | v
  · exact inf_le_right
  · exact (Subgroup.zpowers_le (H := Gal F)).2 (c v).2

end TraceFromCharpoly
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.IntegralAwayDimension
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (Dn : ℕ → Set G)

theorem alC (a : F.S.R) : F.α Dn (MvPolynomial.C a) = F.𝒜.𝔇.alg l (F.sA a) := MvPolynomial.eval₂Hom_C _ _ _
theorem alL (x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m) :
    F.α Dn (MvPolynomial.X (Sum.inl x)) = F.𝒜.Th x.1.1 x.2 := MvPolynomial.eval₂Hom_X' _ _ _
theorem alR (t : Tp) : F.α Dn (MvPolynomial.X (Sum.inr t)) = F.𝒜.𝔇.utT l t := MvPolynomial.eval₂Hom_X' _ _ _

variable {B : CompleteNoetherianLocalAlgebra E} (cB : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R →+* B.R)
def ηB (i : Fin q) (b : Fin k) : B.R := cB (MvPolynomial.C (F.ηS i b))
def BlockTrace₂ (γ : ℕ → G) : B.R :=
  if h : (∀ n, γ n ∈ Dn n) ∧ 0 < m then - cB (MvPolynomial.X (Sum.inl (⟨γ, h.1⟩, ⟨m - 1, by omega⟩))) else 0
def Phi (w : Pt B) (ψ : Pt F.Z.R) : Prop :=
  (∀ (γ : {γ : ℕ → G // ∀ n, γ n ∈ Dn n}) (i : Fin m),
    ψ ((F.Z.r γ.1).toBlocks₁₁.charpoly.coeff i) = w (cB (MvPolynomial.X (Sum.inl (γ, i))))) ∧
  ψ.comp F.Z.f ∈ V D.R₀ F.J'

theorem galPt {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q} {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L}
    {a : (ℕ → G) → OE E} {ε₀ : ℝ} {z₀ : F.𝒜.𝔇.Tr l →+* Ql l} {ξ₀ : OPt F.Z.R} {a₀ : OPt F.A₀}
    (hOk : F.Ok ex Q Dn δ c₀ a ε₀) (hAt : F.At ex Q Dn c₀ hc a ε₀ z₀ ξ₀ a₀) (P : Ideal (F.𝒜.𝔇.Tr l))
    [P.IsPrime] (hSup : F.𝒜.𝒦.Sup P F.V) (z₀B : OPt B)
    (hcB : ∀ p, ((z₀B (cB p) : OE E) : Ql l) = z₀ (F.α Dn p))
    (hcBo : ∀ o : OE E, cB (MvPolynomial.C (algebraMap _ _ o)) = algebraMap _ B.R o) :
    ∃ ε' > (0 : ℝ), ε' < 1 ∧ ∀ (z : F.𝒜.𝔇.Tr l →+* Ql l) (w : Pt B), P ≤ RingHom.ker z → z F.𝒜.g ≠ 0 →
      (∀ p, z (F.α Dn p) = w (cB p)) → (∀ b, z₀B b = 0 → ‖w b‖ ≤ ε') →
      ∃ ψw : Pt F.Z.R, Phi F Dn cB w ψw ∧ (∀ v, (F.Z.α v).map ψw = 1) ∧
        (∀ i b, ψw (F.Z.η i b) = w (ηB F Dn cB i b)) ∧
        (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε₀ ((F.Z.r γ).map ψw) ((F.Z.r γ).map ξ₀)) ∧
        ∀ γ, (∀ n, γ n ∈ Dn n) → ψw (F.Z.r γ).toBlocks₁₁.trace = w (BlockTrace₂ F Dn cB γ) := by
  obtain ⟨ε', hε', hgal⟩ := hAt.gal
  refine ⟨min ε' (1 / 2), lt_min hε' (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    fun z w hPz hzg hzw hwb => ?_⟩
  have fd := hOk.dok.fd
  have hm := hOk.dok.pos
  have hwo : ∀ o : OE E, w (algebraMap _ _ o) = o := fun o => w.commutes o
  have hsup : F.𝒜.𝒦.Sup (RingHom.ker z) F.V := by
    obtain ⟨j, hj⟩ := hSup
    refine ⟨j, fun h0 => hj ?_⟩
    unfold lgP at h0 ⊢
    rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff] at h0 ⊢
    intro v
    obtain ⟨t, ht, htv⟩ := h0 v
    exact ⟨t, fun htP => ht (hPz htP), htv⟩
  have hz1 : ∀ o : OE E, z (F.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = o := by
    intro o
    have : F.𝒜.𝔇.alg l (algebraMap (OE E) A o) = F.α Dn (MvPolynomial.C (algebraMap _ _ o)) := by
      rw [alC, AlgHom.commutes]
    rw [this, hzw, hcBo, hwo]
  have hz2 : ∀ p, ‖z (F.α Dn p) - z₀ (F.α Dn p)‖ ≤ ε' := by
    intro p
    rw [hzw, ← hcB]
    have e : w (cB p) - ((z₀B (cB p) : OE E) : Ql l) = w (cB p - algebraMap _ _ (z₀B (cB p))) := by
      rw [map_sub, hwo]
    rw [e]
    exact (hwb _ (by simp)).trans (min_le_left _ _)
  obtain ⟨y, hy⟩ := hgal z hsup hzg hz1 hz2
  have hηz : ∀ i b, z (F.𝒜.𝔇.alg l (F.𝒜.η i b)) = w (ηB F Dn cB i b) := by
    intro i b
    rw [← (hOk.sη i b).2, ← alC, hzw]; rfl
  have hη : ∀ i b, ‖z (F.𝒜.𝔇.alg l (F.𝒜.η i b))‖ < 1 := by
    intro i b
    rw [hηz]
    have e1 : w (ηB F Dn cB i b) = w (ηB F Dn cB i b - algebraMap _ _ (z₀B (ηB F Dn cB i b))) +
        ((z₀B (ηB F Dn cB i b) : OE E) : Ql l) := by rw [map_sub, hwo]; ring
    rw [e1]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt ((hwb _ (by simp)).trans (min_le_right _ _)) (by norm_num)
    · have : ((z₀B (ηB F Dn cB i b) : OE E) : Ql l) = ((ξ₀ (F.Z.η i b) : OE E) : Ql l) := by
        rw [ηB, hcB, alC, hAt.lk.2, (hOk.sη i b).1]; rfl
      rw [this]; exact TraceFromCharpoly.optLt F.Z.R ξ₀ (hOk.za.eta i b)
  obtain ⟨ψw, h1, h2, h3, h4, h5⟩ := hOk.galoisPointsArePatched F.J' Dn ε₀ _ _ _ y hOk.εlt hη hy
  obtain ⟨_, _, _, hyV, _⟩ := hy
  refine ⟨ψw, ⟨fun γ i => ?_, ?_⟩, h1, fun i b => (h2 i b).trans (hηz i b), fun γ hγ i j => ?_,
    fun γ hγ => ?_⟩
  · rw [(h5 γ.1 γ.2 (fun n => hOk.den n (γ.2 n))).2 i, ← hzw, alL]
  · rw [h3]; exact hyV
  · obtain ⟨s, hs⟩ := (uLm_holds l E U (fun n => D.R' (γ n) i j) fd).1
    exact TraceFromCharpoly.umax (h4 γ hγ i j s hs) (hAt.seed γ hγ i j s hs)
  · rw [(h5 γ hγ (fun n => hOk.den n (hγ n))).1]
    show z (F.𝒜.X γ) = w (BlockTrace₂ F Dn cB γ)
    have hx := alL F Dn (⟨γ, hγ⟩, ⟨m - 1, by omega⟩)
    rw [hOk.trX γ hγ, BlockTrace₂, dif_pos ⟨hγ, hm⟩, map_neg, map_neg, ← hzw]
    exact congrArg (fun t => -z t) hx.symm
end
end ChangeOfWeight.IntegralAwayDimension

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.IntegralAwayDimension
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (Dn : ℕ → Set G)

theorem dens {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q} {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L}
    {a : (ℕ → G) → OE E} {ε₀ : ℝ} {z₀ : F.𝒜.𝔇.Tr l →+* Ql l} {ξ₀ : OPt F.Z.R} {a₀ : OPt F.A₀}
    (hOk : F.Ok ex Q Dn δ c₀ a ε₀) (hAt : F.At ex Q Dn c₀ hc a ε₀ z₀ ξ₀ a₀) (P : Ideal (F.𝒜.𝔇.Tr l))
    [P.IsPrime] (hSup : F.𝒜.𝒦.Sup P F.V) (D₀ : ℕ) {B : CompleteNoetherianLocalAlgebra E} (cB : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R →+* B.R)
    (z₀B : OPt B) (g₀ : B.R) (hcB : ∀ p, ((z₀B (cB p) : OE E) : Ql l) = z₀ (F.α Dn p))
    (hcBo : ∀ o : OE E, cB (MvPolynomial.C (algebraMap _ _ o)) = algebraMap _ B.R o) (hdom : IsDomain B.R)
    (hdim : (D₀ + 1 : ℕ) ≤ quotientKrullDim B ⊥) (hg₀ : g₀ ≠ 0)
    (hext : ∀ w : B.R →+* Ql l, w g₀ ≠ 0 → ∃ z' : F.𝒜.𝔇.Tr l →+* Ql l, P ≤ RingHom.ker z' ∧ z' F.𝒜.g ≠ 0 ∧
      ∀ p, z' (F.α Dn p) = w (cB p)) (M : ℕ) :
    ∃ (B' : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] B'.R) (z' : OPt B'), DilAt F.ϖ M D₀ B B' ι' z₀B z' ∧
      ∀ x : B'.R, x ≠ 0 → ∃ (w : Pt B') (ψw : Pt F.Z.R), w x ≠ 0 ∧ Phi F Dn cB (w.comp ι') ψw ∧
        (∀ v, (F.Z.α v).map ψw = 1) ∧ (∀ i b, ψw (F.Z.η i b) = w (ι' (ηB F Dn cB i b))) ∧
        (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε₀ ((F.Z.r γ).map ψw) ((F.Z.r γ).map ξ₀)) ∧
        ∀ γ, (∀ n, γ n ∈ Dn n) → ψw (F.Z.r γ).toBlocks₁₁.trace = w (ι' (BlockTrace₂ F Dn cB γ)) := by
  have fd := hOk.dok.fd
  obtain ⟨ε', hε', -, H⟩ := galPt F Dn cB hOk hAt P hSup z₀B hcB hcBo
  obtain ⟨M₁, hM₁⟩ := small fd hOk.unif hε'
  obtain ⟨B', ι', z', hB'd, hz'ι, hιinj, hB'dim, hιM, hiso'⟩ :=
    dilInj_of FramedDeformation.dilate_holds FramedDeformation.fibDim_holds l E F.ϖ B z₀B D₀ (M + M₁) fd hOk.unif hdom hdim
  refine ⟨B', ι', z', ⟨hB'd, hz'ι, hιinj, hB'dim, fun b hb => ?_, hiso'⟩, fun x hx => ?_⟩
  · have h1 := hιM b hb
    unfold spanAlgebraMapPow at h1 ⊢
    rw [Ideal.mem_span_singleton] at h1 ⊢
    exact (pow_dvd_pow _ (Nat.le_add_right M M₁)).trans h1
  · have hl' : ((l : ℕ) : B'.R) ≠ 0 := fun h => by
      have := congrArg (fun t => ((z' t : OE E) : Ql l)) h
      simp only [map_natCast, map_zero] at this
      exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero : ((l : ℕ) : Ql l) ≠ 0) (by exact_mod_cast this)
    have hg₀' : ι' g₀ ≠ 0 := fun h => hg₀ (hιinj (by rw [h, map_zero]))
    have hex : ∃ w : Pt B', w (ι' g₀) ≠ 0 ∧ w x ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_and, not_not] at hno
      exact hx (pointsDetectZero_holds l E B' x (ι' g₀) fd hB'd hl' hg₀' hno)
    obtain ⟨w, hwg, hwx⟩ := hex
    obtain ⟨z, hPz, hzg, hzw⟩ := hext ((w.comp ι' : B.R →ₐ[OE E] Ql l) : B.R →+* Ql l) hwg
    obtain ⟨ψw, a1, a2, a3, a4, a5⟩ := H z (w.comp ι') hPz hzg hzw
      (fun b hb => hM₁ (M + M₁) (by omega) B' w _ (Ideal.mem_span_singleton.1 (hιM b hb)))
    exact ⟨w, ψw, hwx, a1, a2, a3, a4, a5⟩
end
end ChangeOfWeight.IntegralAwayDimension

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.IntegralAwayDimension
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem detUnit {R : Type} [CommRing R] [IsLocalRing R] (X : BlockMatrix₃ m R) (h : ∀ i j, (X - 1) i j ∈ maximalIdeal R) :
    IsUnit X.det := by
  have h1 : X.map (Ideal.Quotient.mk (maximalIdeal R)) = 1 := by
    ext i j
    have := Ideal.Quotient.eq_zero_iff_mem.2 (h i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this, ← Matrix.map_one (Ideal.Quotient.mk (maximalIdeal R)) (map_zero _) (map_one _),
      Matrix.map_apply]
  have h2 : Ideal.Quotient.mk (maximalIdeal R) X.det = 1 := by
    rw [RingHom.map_det]
    change (X.map _).det = 1
    rw [h1, Matrix.det_one]
  by_contra hu
  have : X.det ∈ maximalIdeal R := (mem_maximalIdeal _).2 hu
  rw [← Ideal.Quotient.eq_zero_iff_mem, h2] at this
  exact one_ne_zero this

theorem charpoly_coeff_eq_of_conj (Z : PatchedRingCoordinates D q k) (φ₁ φ₂ : Pt Z.R) (g : BlockMatrix₃ m (Ql l)) (hg : IsIdentityComponentMultiplierOne D.pol g)
    (hg1 : ∀ i j, ‖(g - 1) i j‖ < 1) (γ : ℕ → G) (hc : (Z.r γ).map φ₁ * g = g * (Z.r γ).map φ₂) (i : ℕ) :
    φ₁ ((Z.r γ).toBlocks₁₁.charpoly.coeff i) = φ₂ ((Z.r γ).toBlocks₁₁.charpoly.coeff i) := by
  have hcp := TraceFromCharpoly.charpoly_toBlocks_eq_of_conj hg (FramedDeformation.NearPointGluing.unit_near hg1) hc
  have e : ∀ φ : Pt Z.R, φ ((Z.r γ).toBlocks₁₁.charpoly.coeff i) = (((Z.r γ).map φ).toBlocks₁₁.charpoly.coeff i) := by
    intro φ
    have : ((Z.r γ).map φ).toBlocks₁₁ = (Z.r γ).toBlocks₁₁.map (φ : Z.R.R →+* Ql l) := rfl
    rw [this, Matrix.charpoly_map, Polynomial.coeff_map]; rfl
  rw [e, e, hcp]

theorem jLe (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ) (hA : Z.A U) (J' : Ideal D.R₀.R)
    (hinv : IsFrameInvariantIdeal D.pol (dgp D.F D.T D.c) D.ρ J') (φ₁ φ₂ : Pt Z.R) (g : BlockMatrix₃ m (Ql l)) (hg : IsIdentityComponentMultiplierOne D.pol g)
    (hg1 : ∀ i j, ‖(g - 1) i j‖ < 1)
    (hconj : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → (Z.r γ).map φ₁ * g = g * (Z.r γ).map φ₂)
    (hα : ∀ v, (Z.α v).map φ₂ = 1) (hJ : φ₂.comp Z.f ∈ V D.R₀ J') : φ₁.comp Z.f ∈ V D.R₀ J' := by
  refine hinv (φ₂.comp Z.f) (φ₁.comp Z.f) (fun v => (Z.α v).map φ₁ * g) (fun v => ⟨?_, ?_⟩) (fun v g' hg' => ?_) hJ
  · exact FramedDeformation.NearPointGluing.identityComponent_mul (FramedDeformation.NearPointGluing.identityComponent_map_block (φ₁ : Z.R.R →+* Ql l) (hA.gz v).1) hg
  · refine IsUnit.mul ?_ (FramedDeformation.NearPointGluing.unit_near hg1)
    rw [Matrix.isUnit_iff_isUnit_det]
    have : ((Z.α v).map φ₁).det = (φ₁ : Z.R.R →+* Ql l) (Z.α v).det := (RingHom.map_det _ _).symm
    rw [this]
    exact (detUnit (Z.α v) (hA.gz v).2).map _
  · have hcls := hA.cls v g' hg'
    have hF : IsSequenceInSubgroup (Gal D.F) (fun _ => g') := fun _ => TraceFromCharpoly.decompGroup_le_gal D.F D.T D.c v hg'
    have h1 := congrArg (fun M => M.map (φ₁ : Z.R.R →+* Ql l)) hcls
    have h2 := congrArg (fun M => M.map (φ₂ : Z.R.R →+* Ql l)) hcls
    simp only [Matrix.map_mul, Matrix.map_map] at h1 h2
    have h2' : (Z.α v).map (φ₂ : Z.R.R →+* Ql l) = 1 := hα v
    rw [h2', Matrix.mul_one, Matrix.one_mul] at h2
    have hc := hconj _ hF
    have h1' : (D.ρ v g').map (φ₁.comp Z.f) * (Z.α v).map φ₁ = (Z.α v).map φ₁ * (Z.r fun _ => g').map φ₁ := h1
    have h2'' : (D.ρ v g').map (φ₂.comp Z.f) = (Z.r fun _ => g').map φ₂ := h2
    change (D.ρ v g').map (φ₁.comp Z.f) * ((Z.α v).map φ₁ * g) = ((Z.α v).map φ₁ * g) * (D.ρ v g').map (φ₂.comp Z.f)
    rw [← Matrix.mul_assoc, h1', Matrix.mul_assoc, Matrix.mul_assoc, h2'', hc]

end ChangeOfWeight.IntegralAwayDimension

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.IntegralAwayDimension
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem fibOut (fd : FiniteDimensional ℚ_[l] E) {R S B Ω : CompleteNoetherianLocalAlgebra E} (ψ : R.R →ₐ[OE E] Ω.R) (ι : B.R →ₐ[OE E] Ω.R)
    (sZ : S.R →ₐ[OE E] R.R) (τ : S.R →+* B.R) (hτ : τ.Finite) (y₀ : OPt Ω) (z₀B : OPt B) (ξ₀ : OPt R)
    (hy₀ι : y₀.comp ι = z₀B) (hy₀ψ : y₀.comp ψ = ξ₀) (hS : ∀ s, ψ (sZ s) = ι (τ s)) (hΩd : IsDomain Ω.R)
    (D : ℕ) (hdim : (D + 1 : ℕ) ≤ quotientKrullDim Ω ⊥)
    (exists_place_above₆ : ∀ 𝔓 : Ideal Ω.R, 𝔓.IsPrime → 𝔓 ≤ RingHom.ker y₀ → (RingHom.ker ξ₀).map ψ ≤ 𝔓 →
      (RingHom.ker z₀B).map ι ≤ 𝔓 → 𝔓 = RingHom.ker y₀) : (D + 1 : ℕ) ≤ quotientKrullDim R (RingHom.ker ψ) := by
  have hinj : Function.Injective (Algebra.ofId (OE E) (Ql l)) := Subtype.val_injective
  have kpt : ∀ {C : CompleteNoetherianLocalAlgebra E} (y : OPt C), RingHom.ker y.pt = RingHom.ker y := fun y => by
    ext r
    exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by
      change Algebra.ofId (OE E) (Ql l) (y r) = 0
      rw [show y r = 0 from h, map_zero]⟩
  have hker : RingHom.ker ((OPt.pt y₀).comp ψ) = RingHom.ker ξ₀ := by
    rw [← hy₀ψ, ← kpt]; rfl
  have hτint : τ.IsIntegral := hτ.to_isIntegral
  have hint : ((Ideal.Quotient.mk (⊥ : Ideal B.R)).comp τ).IsIntegral := fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hp, h⟩ := hτint x
    exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, h, map_zero]⟩
  refine FramedDeformation.fibDim_holds l E R Ω ψ (OPt.pt y₀) D fd hΩd hdim fun 𝔓 h𝔓 hle hξ => ?_
  rw [kpt] at hle ⊢
  rw [hker] at hξ
  have hq : 𝔓.comap ι ≤ RingHom.ker z₀B := fun b hb => by
    rw [RingHom.mem_ker, ← hy₀ι]; exact hle hb
  have hS' : (𝔓.comap ι).comap τ = (RingHom.ker z₀B).comap τ := by
    refine le_antisymm (Ideal.comap_mono hq) fun s hs => ?_
    rw [Ideal.mem_comap, Ideal.mem_comap, ← hS]
    apply hξ
    apply Ideal.mem_map_of_mem
    rw [Ideal.mem_comap, RingHom.mem_ker] at hs
    rw [RingHom.mem_ker, ← hy₀ψ, AlgHom.comp_apply, hS, ← AlgHom.comp_apply, hy₀ι]
    exact hs
  have : (𝔓.comap ι).IsPrime := Ideal.comap_isPrime _ _
  have heq : 𝔓.comap ι = RingHom.ker z₀B := by
    by_contra hne
    have hlt := ChangeOfWeight.ComapDimensionBound.comap_lt ⊥ τ hint (𝔓.comap ι) (RingHom.ker z₀B) bot_le (lt_of_le_of_ne hq hne)
    exact hlt.ne hS'
  exact exists_place_above₆ 𝔓 h𝔓 hle hξ (Ideal.map_le_iff_le_comap.2 heq.ge)

end ChangeOfWeight.IntegralAwayDimension

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.IntegralAwayDimension
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (Dn : ℕ → Set G)
  {B Ω : CompleteNoetherianLocalAlgebra E} (cB : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R →+* B.R) (ψ : F.Z.R.R →ₐ[OE E] Ω.R)
  (ι : B.R →ₐ[OE E] Ω.R)

def DenseAt : Prop := ∀ x : Ω.R, x ≠ 0 → ∃ (y : Pt Ω) (ψw : Pt F.Z.R) (g : BlockMatrix₃ m (Ql l)), y x ≠ 0 ∧
  Phi F Dn cB (y.comp ι) ψw ∧ (∀ v, (F.Z.α v).map ψw = 1) ∧ IsIdentityComponentMultiplierOne D.pol g ∧ (∀ i j, ‖(g - 1) i j‖ < 1) ∧
  ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → (F.Z.r γ).map (y.comp ψ) * g = g * (F.Z.r γ).map ψw

theorem charpoly_coeff_eq_of_denseAt (hden : ∀ n, Dn n ⊆ Gal D.F) (hd : DenseAt F Dn cB ψ ι)
    (γ : {γ : ℕ → G // ∀ n, γ n ∈ Dn n}) (i : Fin m) :
    ψ ((F.Z.r γ.1).toBlocks₁₁.charpoly.coeff i) = ι (cB (MvPolynomial.X (Sum.inl (γ, i)))) := by
  by_contra hne
  obtain ⟨y, ψw, g, hyx, hΦ, -, hgz, hg1, hconj⟩ := hd _ (sub_ne_zero.2 hne)
  apply hyx
  have e1 := charpoly_coeff_eq_of_conj F.Z (y.comp ψ) ψw g hgz hg1 γ.1 (hconj γ.1 fun n => hden n (γ.2 n)) i
  have e2 := hΦ.1 γ i
  rw [map_sub, sub_eq_zero]
  exact e1.trans e2

theorem jOut (hA : F.Z.A U) (hinv : IsFrameInvariantIdeal D.pol (dgp D.F D.T D.c) D.ρ F.J') (hd : DenseAt F Dn cB ψ ι) :
    F.J'.map F.Z.f ≤ RingHom.ker ψ := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  rw [Ideal.mem_comap, RingHom.mem_ker]
  by_contra hne
  obtain ⟨y, ψw, g, hyx, hΦ, hα, hgz, hg1, hconj⟩ := hd _ hne
  have hV := jLe F.Z U hA F.J' hinv (y.comp ψ) ψw g hgz hg1 hconj hα hΦ.2
  exact hyx (hV hr)

theorem sOut (hsη : ∀ i b, F.sZ (F.ηS i b) = F.Z.η i b) (hψη : ∀ i b, ψ (F.Z.η i b) = ι (ηB F Dn cB i b))
    (hcBo : ∀ o : OE E, cB (MvPolynomial.C (algebraMap _ _ o)) = algebraMap _ B.R o)
    (hgen : ∀ (s : F.S.R) (K : ℕ), ∃ s' ∈ Algebra.adjoin (OE E) (Set.range fun ib : Fin q × Fin k => F.ηS ib.1 ib.2),
      s - s' ∈ maximalIdeal F.S.R ^ K) (s : F.S.R) :
    ψ (F.sZ s) = ι (cB (MvPolynomial.C s)) := by
  refine TraceFromCharpoly.eqOfGen Ω ((ψ : F.Z.R.R →+* Ω.R).comp (F.sZ : F.S.R →+* F.Z.R.R))
    ((ι : B.R →+* Ω.R).comp (cB.comp MvPolynomial.C)) (fun o => ?_) (fun o => ?_) _ ?_ hgen s
  · simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.commutes]
  · simp only [RingHom.comp_apply, RingHom.coe_coe, hcBo, AlgHom.commutes]
  · rintro _ ⟨⟨i, b⟩, rfl⟩
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [hsη, hψη]; rfl
end
end ChangeOfWeight.IntegralAwayDimension

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace GaloisPointGluing

theorem lgP_eq_zero_of_smul_eq_zero {T : Type} [CommRing T] (P : Ideal T) [P.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] (f : T) (hf : f ∉ P) (hk : ∀ v : M, f • v = 0) : lgP P M = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  intro m
  exact ⟨f, hf, hk m⟩

theorem mem_of_chi {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (a : Ob) (P : Ideal T) [P.IsPrime]
    (hc : 𝒦.chi P a ≠ 0) (f : T) (hk : ∀ j (v : 𝒦.K j a), f • v = 0) : f ∈ P := by
  by_contra hf
  apply hc
  unfold DeltaFunctor.chi alternatingLength
  apply Finset.sum_eq_zero
  intro k _
  rw [lgP_eq_zero_of_smul_eq_zero P (𝒦.K k a) f hf (hk k)]
  simp

theorem zero_of_good {T K : Type} [CommRing T] [Field K] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (a : Ob)
    (z : T →+* K) (δ : ℕ) (hG : Good 𝒦 a (RingHom.ker z) δ) (f : T) (hk : ∀ j (v : 𝒦.K j a), f • v = 0) :
    z f = 0 := by
  obtain ⟨P, hP, hle, -, -, hc⟩ := hG
  exact hle (mem_of_chi 𝒦 a P hc f hk)

theorem smul_eq_zero_of_isCokernelOfSmul {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (x : A) (M N : ProfiniteCoefficientModule A Δ) (h : ProfiniteCoefficientModule.IsCokernelOfSmul x M N)
    (v : N.X) : x • v = 0 := by
  obtain ⟨g, hf, hg, hr, -, -⟩ := h
  obtain ⟨u, rfl⟩ := hg v
  have h1 : x • u ∈ LinearMap.ker g.1 := by
    rw [← hr]
    exact ⟨u, by simp⟩
  rw [LinearMap.mem_ker] at h1
  rw [← g.1.map_smul, h1]

theorem cokernel_smul_eq_zero_of_smul_eq_zero {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (x y : A) (M N : ProfiniteCoefficientModule A Δ) (h : ProfiniteCoefficientModule.IsCokernelOfSmul x M N)
    (hy : ∀ v : M.X, y • v = 0) (v : N.X) : y • v = 0 := by
  obtain ⟨g, hf, hg, hr, -, -⟩ := h
  obtain ⟨u, rfl⟩ := hg v
  rw [← g.1.map_smul, hy u, map_zero]

theorem quot_kill {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (x : A) (K M N : ProfiniteCoefficientModule A Δ)
    (h : ProfiniteCoefficientModule.ShortExactExists K M N) (hy : ∀ v : M.X, x • v = 0) (v : N.X) : x • v = 0 := by
  obtain ⟨f, g, hf, hg, hr, -, -⟩ := h
  obtain ⟨u, rfl⟩ := hg v
  rw [← g.1.map_smul, hy u, map_zero]

theorem fib_kill {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
    {𝔇 : PatchedFunctor A Δ Tp U} {t₀ : Tp} {u : A} {p r : ℕ} (L : LocFamR A Δ Tp U 𝔇 t₀ u p r) :
    ∀ (k : ℕ) (hk : k ≤ r) (a : Fin k → A), (∀ i, a i ∈ L.Adm) → ∀ (i : Fin k) (v : (L.Dp k a).X),
      (L.σ ⟨i, lt_of_lt_of_le i.2 hk⟩ - a i) • v = 0 := by
  intro k
  induction k with
  | zero => intro _ _ _ i; exact i.elim0
  | succ k ih =>
    intro hk a ha i v
    have hk' : k < r := hk
    have hs := L.fibR k hk' a ha
    induction i using Fin.lastCases with
    | last => exact smul_eq_zero_of_isCokernelOfSmul _ _ _ hs v
    | cast j =>
      exact cokernel_smul_eq_zero_of_smul_eq_zero _ _ _ _ hs (fun w => ih (le_of_lt hk') (Fin.init a) (fun i => ha _) j w) v

theorem v0_kill {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
    {𝔇 : PatchedFunctor A Δ Tp U} {t₀ : Tp} {u : A} {p r : ℕ} (L : LocFamR A Δ Tp U 𝔇 t₀ u p r) (i : Fin r)
    (v : L.V₀.X) : (L.σ i - L.e₀ i) • v = 0 := by
  obtain ⟨K, hK, -⟩ := L.cl₀
  refine quot_kill _ K _ _ hK (fun w => ?_) v
  have h := fib_kill L r le_rfl L.e₀ L.adm₀ i w
  simpa using h

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem pts_eq {A' : CompleteNoetherianLocalAlgebra E} (x y : A'.R →ₐ[OE E] Ql l) (S : Set A'.R) (hS : ∀ s ∈ S, x s = y s)
    (hg : ∀ (a : A'.R) (K : ℕ), ∃ a' ∈ Algebra.adjoin (OE E) S, a - a' ∈ maximalIdeal A'.R ^ K) :
    x = y := by
  have hadj : ∀ a ∈ Algebra.adjoin (OE E) S, x a = y a := by
    intro a ha
    have : Algebra.adjoin (OE E) S ≤ AlgHom.equalizer x y := Algebra.adjoin_le fun s hs => hS s hs
    exact this ha
  obtain ⟨c₁, h1, h0, hc₁⟩ := LocalLiftingRing.pt_pow A' x
  obtain ⟨c₂, h2, h0', hc₂⟩ := LocalLiftingRing.pt_pow A' y
  ext a
  by_contra hne
  have hpos : 0 < ‖x a - y a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hpos (max_lt h1 h2)
  obtain ⟨a', ha', hm⟩ := hg a K
  have e : x a - y a = x (a - a') - y (a - a') := by rw [map_sub, map_sub, hadj a' ha']; ring
  have n1 := hc₁ K _ hm
  have n2 := hc₂ K _ hm
  have : ‖x a - y a‖ ≤ max c₁ c₂ ^ K := by
    rw [e]
    have hu := IsUltrametricDist.norm_add_le_max (x (a - a')) (-(y (a - a')))
    rw [norm_neg, ← sub_eq_add_neg] at hu
    refine hu.trans (max_le ?_ ?_)
    · exact n1.trans (pow_le_pow_left₀ h0 (le_max_left _ _) K)
    · exact n2.trans (pow_le_pow_left₀ h0' (le_max_right _ _) K)
  linarith

theorem map_coeff_charpoly_upperLeftBlock {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (M : BlockMatrix₃ m R) (i : ℕ) :
    f (M.toBlocks₁₁.charpoly.coeff i) = (M.map f).toBlocks₁₁.charpoly.coeff i := by
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map]
  rfl

end GaloisPointGluing
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace GaloisPointGluing

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A] [IsLocalRing A] [Algebra (OE E) A] [Monoid Δ]
  [One Tp] {Wt : Type} {V : Wt → ProfiniteCoefficientModule A Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r)

theorem glue (hW : W.Ok) (s : Fin 2) (ξ : OPt W.Z.R) (h : ξ.comp W.Z.f = (W.dg s).comp W.ιR) :
    ∃ ξE : OPt W.𝓔, ξE.comp W.g' = ξ ∧ ξE.comp W.f' = W.dg s := by
  obtain ⟨w, ⟨h1, h2⟩, -⟩ := hW.pushU (LocalLiftingRing.integersCompleteLocal E hW.fd) ξ (W.dg s) h
  exact ⟨w, h1, h2⟩

theorem powIdeal_le_max (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : ‖(ϖ : Ql l)‖ < 1) {c : ℕ} (hc : 1 ≤ c) :
    spanAlgebraMapPow ϖ c (LocalLiftingRing.integersCompleteLocal E fd).R ≤ maximalIdeal (LocalLiftingRing.integersCompleteLocal E fd).R := by
  unfold spanAlgebraMapPow
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.pow_mem_of_mem _ ((LocalLiftingRing.integersCompleteLocal E fd).lam ϖ hϖ) c (by omega)

def red (A₀ : CompleteNoetherianLocalAlgebra E) (a₀ : OPt A₀) (ϖ : OE E) (N c : ℕ) (hc : c ≤ N) :
    A₀.R ⧸ spanAlgebraMapPow ϖ N A₀.R →ₐ[OE E] OE E ⧸ spanAlgebraMapPow ϖ c (OE E) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ (OE E) (spanAlgebraMapPow ϖ c (OE E))).comp a₀) (by
    intro a ha
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    unfold spanAlgebraMapPow at ha ⊢
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_pow, AlgHom.commutes, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ hc) _)

theorem red_mk (A₀ : CompleteNoetherianLocalAlgebra E) (a₀ : OPt A₀) (ϖ : OE E) (N c : ℕ) (hc : c ≤ N) (a : A₀.R) :
    red A₀ a₀ ϖ N c hc (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a₀ a) := rfl

theorem mem_Dg_of_sub_mem_spanAlgebraMapPow (hW : W.Ok) (s : Fin 2) (c' : ℕ) (hcN : c' ≤ W.N) (hc1 : 1 ≤ c') (ξE : OPt W.𝓔)
    (hf : ξE.comp W.f' = W.dg s)
    (hdg : ∀ x a', Ideal.Quotient.mk _ a' = W.jΛ (W.xΛ (W.f' x)) → W.dg s x - W.a₀ a' ∈ spanAlgebraMapPow W.ϖ c' (OE E))
    (hg : ∀ y a', Ideal.Quotient.mk _ a' = W.jΛ (W.xΛ (W.g' y)) → ξE (W.g' y) - W.a₀ a' ∈ spanAlgebraMapPow W.ϖ c' (OE E)) :
    ξE ∈ W.DiagonalGaloisPoints s c' := by
  let B : CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.quotientCompleteLocal (LocalLiftingRing.integersCompleteLocal E hW.fd) (spanAlgebraMapPow W.ϖ c' (OE E)) (powIdeal_le_max hW.fd hW.unif.1 hc1)
  let φ₀ := red W.A₀ W.a₀ W.ϖ W.N c' hcN
  let w₂ : W.𝓔.R →ₐ[OE E] B.R := φ₀.comp (W.jΛ.comp W.xΛ)
  let w₁ : W.𝓔.R →ₐ[OE E] B.R := (Ideal.Quotient.mkₐ (OE E) (spanAlgebraMapPow W.ϖ c' (OE E))).comp ξE
  have key : ∀ y : W.𝓔.R, (∀ a', Ideal.Quotient.mk _ a' = W.jΛ (W.xΛ y) → ξE y - W.a₀ a' ∈ spanAlgebraMapPow W.ϖ c' (OE E)) →
      w₁ y = w₂ y := by
    intro y hy
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (W.jΛ (W.xΛ y))
    show Ideal.Quotient.mk _ (ξE y) = φ₀ (W.jΛ (W.xΛ y))
    rw [← ha', red_mk]
    exact Ideal.Quotient.eq.2 (hy a' ha')
  have hpu : (w₂.comp W.g').comp W.Z.f = (w₂.comp W.f').comp W.ιR := by
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hW.push]
  obtain ⟨w, -, huniq⟩ := hW.pushU B (w₂.comp W.g') (w₂.comp W.f') hpu
  have e1 : w₁ = w := huniq w₁ ⟨AlgHom.ext fun y => key _ (hg y), AlgHom.ext fun x => by
    refine key _ fun a' ha' => ?_
    have := hdg x a' ha'
    rwa [← hf] at this⟩
  have e2 : w₂ = w := huniq w₂ ⟨rfl, rfl⟩
  refine ⟨hf, fun y a ha => ?_⟩
  have h3 : w₁ y = w₂ y := by rw [e1, e2]
  have h4 : w₂ y = Ideal.Quotient.mk _ (W.a₀ a) := by
    show φ₀ (W.jΛ (W.xΛ y)) = _
    rw [← ha, red_mk]
  exact Ideal.Quotient.eq.1 (h3.trans h4)
end

end GaloisPointGluing
end ChangeOfWeight
end
end
