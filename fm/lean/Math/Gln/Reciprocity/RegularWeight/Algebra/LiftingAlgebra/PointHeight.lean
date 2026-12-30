import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 IsLocalRing

namespace FramedDeformation.PointHeight₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ker_map_eq {A : CompleteNoetherianLocalAlgebra E} {q : Ideal A.R} {y : Pt A} (hq : q ≤ RingHom.ker y) :
    RingHom.ker (Ideal.Quotient.liftₐ q y fun a ha => hq ha) =
      (RingHom.ker y).map (Ideal.Quotient.mk q) := by
  ext b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.mem_quotient_iff_mem_sup, sup_eq_left.2 hq]
  exact Iff.rfl

theorem ht_eq (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (q : Ideal A.R) (y : Pt A)
    (hP : q.IsPrime) (hq : q ≤ RingHom.ker y) :
    ∃ e : ℕ, quotientKrullDim A q = (e + 1 : ℕ) ∧ ((RingHom.ker y).map (Ideal.Quotient.mk q)).height = e := by
  have hl : (l : A.R) ∉ q := fun h => l_ne (l := l) (by simpa using hq h)
  obtain ⟨e, φ, h1, h2, h3, -⟩ := C.norm l E A q fd hP hl
  refine ⟨e, h3, ?_⟩
  have := noethO fd
  let B := A.R ⧸ q
  have : IsDomain B := Ideal.Quotient.isDomain q
  have : IsDomain (PS E e) := NoZeroDivisors.to_isDomain _
  let := (φ : PS E e →+* B).toAlgebra
  have : FaithfulSMul (PS E e) B := (faithfulSMul_iff_algebraMap_injective _ _).2 h1
  have : Module.Finite (PS E e) B := h2
  have : IsIntegrallyClosed (PS E e) := (isCompletelyIntegrallyClosed_powerSeries e).closed
  let yb : B →ₐ[OE E] Ql l := Ideal.Quotient.liftₐ q y fun a ha => hq ha
  have hk : RingHom.ker yb = (RingHom.ker y).map (Ideal.Quotient.mk q) := ker_map_eq hq
  rw [← hk]
  have := RingHom.ker_isPrime yb
  let s := (RingHom.ker yb).comap (algebraMap (PS E e) B)
  have : s.IsPrime := Ideal.comap_isPrime _ _
  have : (RingHom.ker yb).LiesOver s := ⟨rfl⟩
  have h5 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown s (RingHom.ker yb)
  have h6 : (e : ℕ∞) ≤ s.height := ps_ht fd e (yb.comp φ)
  refine le_antisymm ?_ (h6.trans (le_self_add.trans h5.ge))
  have : IsLocalRing B := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hm : maximalIdeal B = (maximalIdeal A.R).map (Ideal.Quotient.mk q) :=
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have hlm : (l : B) ∈ maximalIdeal B := by
    rw [hm]
    have h7 : (l : A.R) ∈ maximalIdeal A.R := by
      have := A.lam (l : OE E) (norm_natCast_coefficientRing_lt_one (E := E))
      simpa using this
    simpa using Ideal.mem_map_of_mem (Ideal.Quotient.mk q) h7
  have hlt : RingHom.ker yb < maximalIdeal B := lt_of_le_of_ne (le_maximalIdeal (RingHom.ker_ne_top _)) fun e' =>
    l_ne (l := l) (by simpa using (e' ▸ hlm : (l : B) ∈ RingHom.ker yb))
  have h8 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h9 : ((maximalIdeal B).height : WithBot ℕ∞) ≤ ringKrullDim B :=
    Ideal.height_le_ringKrullDim_of_ne_top (maximalIdeal.isMaximal B).ne_top
  have h10 : ringKrullDim B = (e + 1 : ℕ) := h3
  rw [h10] at h9
  have h11 : (maximalIdeal B).height ≤ ((e + 1 : ℕ) : ℕ∞) := by exact_mod_cast h9
  have h12 := h8.trans h11
  push_cast at h12
  exact (ENat.add_le_add_iff_right (by simp)).1 h12
end FramedDeformation.PointHeight₂
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

theorem FramedDeformation.htPt_holds : FramedDeformation.T.HtPt := fun l _ E A q y D fd hq hy => by
  obtain ⟨e, h1, h2⟩ := FramedDeformation.PointHeight₂.ht_eq fd A q y hq hy
  rw [h1, h2]
  norm_cast
  omega

theorem FramedDeformation.fibDim_holds : FramedDeformation.T.FibDim := fun l _ E R Ω g y D fd hdom hk exists_place_above₆ => by
  have hbot : (⊥ : Ideal Ω.R).IsPrime := Ideal.isPrime_bot
  have h0 := (FramedDeformation.htPt_holds l E Ω ⊥ y D fd hbot bot_le).1 hk
  have e0 : (RingHom.ker y).map (Ideal.Quotient.mk (⊥ : Ideal Ω.R)) =
      (RingHom.ker y).comap (RingEquiv.quotientBot Ω.R) := by
    ext b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.mem_quotient_iff_mem_sup, sup_bot_eq, Ideal.mem_comap]
    simp
  rw [e0, RingEquiv.height_comap] at h0
  let q := RingHom.ker g
  have hq : q.IsPrime := RingHom.ker_isPrime g
  have hqy : q ≤ RingHom.ker (y.comp g) := fun r hr => by
    have hr' : g r = 0 := hr
    simp [RingHom.mem_ker, hr']
  refine (FramedDeformation.htPt_holds l E R q (y.comp g) D fd hq hqy).2 ?_
  let gb : R.R ⧸ q →+* Ω.R := Ideal.Quotient.lift q (g : R.R →+* Ω.R) fun a ha => ha
  let := gb.toAlgebra
  let P := RingHom.ker y
  have hPp : P.IsPrime := RingHom.ker_isPrime y
  let p := P.comap (algebraMap (R.R ⧸ q) Ω.R)
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have : P.LiesOver p := ⟨rfl⟩
  have h1 := Ideal.height_le_height_add_of_liesOver p P
  let J := p.map (algebraMap (R.R ⧸ q) Ω.R)
  have hJP : J ≤ P := Ideal.map_comap_le
  have hgJ : (RingHom.ker (y.comp g)).map g ≤ J := Ideal.map_le_iff_le_comap.2 fun r hr =>
    Ideal.mem_map_of_mem (algebraMap (R.R ⧸ q) Ω.R) (x := Ideal.Quotient.mk q r) hr
  have hPb : (P.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa using hJP)
  have h2 : (P.map (Ideal.Quotient.mk J)).height = 0 := Ideal.height_eq_zero_iff.2
    ⟨⟨hPb, bot_le⟩, fun Q hQ hle => by
      have := hQ.1
      have hc : Q.comap (Ideal.Quotient.mk J) = P := exists_place_above₆ _ (Ideal.comap_isPrime _ _)
        (fun a ha => by
          have : Ideal.Quotient.mk J a ∈ P.map (Ideal.Quotient.mk J) := hle ha
          rw [Ideal.mem_quotient_iff_mem_sup, sup_eq_left.2 hJP] at this
          exact this)
        (hgJ.trans fun a ha => by
          have : Ideal.Quotient.mk J a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
          simp [Ideal.mem_comap, this])
      rw [← hc, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]⟩
  rw [h2, add_zero] at h1
  refine (h0.trans h1).trans (Ideal.height_mono fun b hb => ?_)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact Ideal.mem_map_of_mem _ hb

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace DilatationStatements

abbrev sc {l : ℕ} [Fact l.Prime] {E : Cf l} (e : ℕ) (c : OE E) : PS E e →ₐ[OE E] PS E e :=
  MvPowerSeries.rescaleAlgHom (fun _ => c)

theorem sc_X {l : ℕ} [Fact l.Prime] {E : Cf l} (e : ℕ) (c : OE E) (i : Fin e) :
    sc e c (MvPowerSeries.X i) = algebraMap (OE E) (PS E e) c * MvPowerSeries.X i := by
  rw [show algebraMap (OE E) (PS E e) c = MvPowerSeries.C c from rfl]
  ext n
  rw [MvPowerSeries.rescaleAlgHom_apply, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

def NormPt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (z : OPt A) (D : ℕ),
  FiniteDimensional ℚ_[l] E → IsDomain A.R → (D + 1 : ℕ) ≤ quotientKrullDim A ⊥ →
  ∃ (e : ℕ) (φ : PS E e →ₐ[OE E] A.R), D ≤ e ∧ Function.Injective φ ∧ (φ : PS E e →+* A.R).Finite ∧
    ∀ i, z (φ (MvPowerSeries.X i)) = 0

def FiniteDomainIsCompleteLocal : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (e : ℕ) (C : Type) [CommRing C] [IsDomain C]
  [Algebra (OE E) C] (ψ : PS E e →ₐ[OE E] C) (z : C →ₐ[OE E] OE E), FiniteDimensional ℚ_[l] E →
  Function.Injective ψ → (ψ : PS E e →+* C).Finite →
  ∃ (B : CompleteNoetherianLocalAlgebra E) (u : C ≃ₐ[OE E] B.R), quotientKrullDim B ⊥ = (e + 1 : ℕ)

def CompPt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (e : ℕ) (φ : PS E e →ₐ[OE E] A.R)
  (z : OPt A) (c : OE E), FiniteDimensional ℚ_[l] E → IsDomain A.R → Function.Injective φ →
  (φ : PS E e →+* A.R).Finite → (∀ i, z (φ (MvPowerSeries.X i)) = 0) → c ≠ 0 → ‖(c : Ql l)‖ < 1 →
  ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra (OE E) C) (ψ : PS E e →ₐ[OE E] C)
    (ι : A.R →ₐ[OE E] C) (z' : C →ₐ[OE E] OE E), Function.Injective ψ ∧ (ψ : PS E e →+* C).Finite ∧
    ι.comp φ = ψ.comp (sc e c) ∧ z'.comp ι = z

def IntSc : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (A : CompleteNoetherianLocalAlgebra E) (e : ℕ)
  (φ : PS E e →ₐ[OE E] A.R) (z : OPt A) (M : ℕ) (b : A.R), FiniteDimensional ℚ_[l] E → Unif ϖ →
  IsDomain A.R → Function.Injective φ → (φ : PS E e →+* A.R).Finite →
  (∀ i, z (φ (MvPowerSeries.X i)) = 0) → z b = 0 →
  ∃ M₀ : ℕ, ∀ M' : ℕ, M₀ ≤ M' → ∀ (C : Type) [CommRing C] [IsDomain C] [Algebra (OE E) C]
    (ψ : PS E e →ₐ[OE E] C) (ι : A.R →ₐ[OE E] C) (z' : C →ₐ[OE E] OE E),
    ι.comp φ = ψ.comp (sc e (ϖ ^ M')) → z'.comp ι = z →
    ∃ (n : ℕ) (g : Fin n → PS E e), ι b ^ n +
      ∑ i : Fin n, ψ (g i) * algebraMap (OE E) C (ϖ ^ (M * (n - i))) * ι b ^ (i : ℕ) = 0

def AdjSc : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (e M : ℕ) (J : Type) [Finite J]
  (C : Type) [CommRing C] [IsDomain C] [Algebra (OE E) C] (ψ : PS E e →ₐ[OE E] C)
  (z : C →ₐ[OE E] OE E) (β : J → C), FiniteDimensional ℚ_[l] E → Unif ϖ → Function.Injective ψ →
  (ψ : PS E e →+* C).Finite → (∀ j, z (β j) = 0) →
  (∀ j, ∃ (n : ℕ) (g : Fin n → PS E e), β j ^ n +
      ∑ i : Fin n, ψ (g i) * algebraMap (OE E) C (ϖ ^ (M * (n - i))) * β j ^ (i : ℕ) = 0) →
  ∃ (C' : Type) (_ : CommRing C') (_ : IsDomain C') (_ : Algebra (OE E) C') (κ : C →ₐ[OE E] C')
    (z' : C' →ₐ[OE E] OE E), Function.Injective κ ∧ ((κ.comp ψ : PS E e →ₐ[OE E] C') : PS E e →+* C').Finite ∧
    z'.comp κ = z ∧ ∀ j, κ (β j) ∈ spanAlgebraMapPow ϖ M C'

def LastPt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (e : ℕ) (C : Type) [CommRing C]
  [Algebra (OE E) C] (ψ : PS E e →ₐ[OE E] C) (z : C →ₐ[OE E] OE E) (P : Ideal C),
  FiniteDimensional ℚ_[l] E → (ψ : PS E e →+* C).Finite → P.IsPrime → P ≤ RingHom.ker z →
  (∀ i, ψ (MvPowerSeries.X i) ∈ P) → P = RingHom.ker z

end DilatationStatements
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace DilatationAssembly
open DilatationStatements

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem unif_ne {ϖ : OE E} (h : Unif ϖ) : ϖ ≠ 0 := by
  rintro rfl
  obtain ⟨c, hc⟩ := h.2 (l : OE E) norm_natCast_coefficientRing_lt_one
  have : ((l : OE E) : Ql l) = 0 := by rw [hc, zero_mul]; rfl
  exact l_ne (by simpa using this)

theorem algHom_mem_spanAlgebraMapPow {C C' : Type} [CommRing C] [CommRing C'] [Algebra (OE E) C] [Algebra (OE E) C']
    (u : C →ₐ[OE E] C') (ϖ : OE E) (M : ℕ) {x : C} (hx : x ∈ spanAlgebraMapPow ϖ M C) : u x ∈ spanAlgebraMapPow ϖ M C' := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hx
  exact Ideal.mem_span_singleton.2 ⟨u c, by rw [map_mul, map_pow, AlgHom.commutes]⟩

theorem dom (h1 : NormPt) (h2 : FiniteDomainIsCompleteLocal) (h3 : CompPt) (h4 : IntSc) (h5 : AdjSc) (h6 : LastPt)
    (ϖ : OE E) (A : CompleteNoetherianLocalAlgebra E) (z : OPt A) (D M : ℕ) (fd : FiniteDimensional ℚ_[l] E) (hϖ : Unif ϖ)
    (hA : IsDomain A.R) (hD : (D + 1 : ℕ) ≤ quotientKrullDim A ⊥) :
    ∃ (B : CompleteNoetherianLocalAlgebra E) (ι : A.R →ₐ[OE E] B.R) (z' : OPt B), IsDomain B.R ∧ z'.comp ι = z ∧
      (D + 1 : ℕ) ≤ quotientKrullDim B ⊥ ∧ (∀ a, z a = 0 → ι a ∈ spanAlgebraMapPow ϖ M B.R) ∧
      ∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z' → (RingHom.ker z).map ι ≤ P →
        P = RingHom.ker z' := by
  obtain ⟨e, φ, hDe, hinj, hfin, hX⟩ := h1 l E A z D fd hA hD
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (RingHom.ker z) : (RingHom.ker z).FG)
  have hs0 : ∀ b : s, z b = 0 := fun b => by
    have : (b : A.R) ∈ RingHom.ker z := hs ▸ Submodule.subset_span b.2
    exact this
  choose M₀ hM₀ using fun b : s => h4 l E ϖ A e φ z M b fd hϖ hA hinj hfin hX (hs0 b)
  set M' := ∑ b, M₀ b + 1 with hM'
  have hle : ∀ b, M₀ b ≤ M' := fun b =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans (Nat.le_succ _)
  have hϖ0 := unif_ne hϖ
  have hc0 : ϖ ^ M' ≠ 0 := pow_ne_zero _ hϖ0
  have hc1 : ‖((ϖ ^ M' : OE E) : Ql l)‖ < 1 := by
    rw [SubmonoidClass.coe_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hϖ.1 (by omega)
  obtain ⟨C, _, _, _, ψ, ι₁, z₁, hψi, hψf, hcomm, hz₁⟩ :=
    h3 l E A e φ z (ϖ ^ M') fd hA hinj hfin hX hc0 hc1
  have hz₁b : ∀ b : s, z₁ (ι₁ b) = 0 := fun b => by
    rw [← AlgHom.comp_apply, hz₁]; exact hs0 b
  obtain ⟨C₂, _, _, _, κ, z₂, hκi, hκf, hz₂, hκp⟩ := h5 l E ϖ e M s C ψ z₁ (fun b => ι₁ b) fd hϖ hψi hψf
    hz₁b (fun b => hM₀ b M' (hle b) C ψ ι₁ z₁ hcomm hz₁)
  obtain ⟨B, u, hkd⟩ := h2 l E e C₂ (κ.comp ψ) z₂ fd (hκi.comp hψi) hκf
  let ι : A.R →ₐ[OE E] B.R := (u : C₂ →ₐ[OE E] B.R).comp (κ.comp ι₁)
  let z' : OPt B := z₂.comp (u.symm : B.R →ₐ[OE E] C₂)
  have hB : IsDomain B.R := u.symm.toRingEquiv.toMulEquiv.isDomain
  have hzι : z'.comp ι = z := by
    refine AlgHom.ext fun a => ?_
    simp only [ι, z', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    rw [← AlgHom.comp_apply z₂ κ, hz₂, ← AlgHom.comp_apply, hz₁]
  refine ⟨B, ι, z', hB, hzι, ?_, ?_, ?_⟩
  · rw [hkd]; exact_mod_cast (by omega : D + 1 ≤ e + 1)
  · have hker : RingHom.ker z ≤ (spanAlgebraMapPow ϖ M B.R).comap ι := by
      rw [← hs]
      refine Submodule.span_le.2 fun b hb => ?_
      exact Ideal.mem_comap.2 (algHom_mem_spanAlgebraMapPow (u : C₂ →ₐ[OE E] B.R) ϖ M (hκp ⟨b, hb⟩))
    exact fun a ha => hker ha
  · intro P hP hPz hmap
    have hc : algebraMap (OE E) B.R (ϖ ^ M') ∉ P := fun h => hc0 (by
      have := hPz h
      rwa [RingHom.mem_ker, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at this)
    let P₂ := P.comap (u : C₂ →ₐ[OE E] B.R)
    have hP₂ : P₂.IsPrime := Ideal.comap_isPrime _ _
    have hP₂z : P₂ ≤ RingHom.ker z₂ := fun x hx => by
      have := hPz hx
      rw [RingHom.mem_ker] at this ⊢
      simpa [z'] using this
    have hX₂ : ∀ i, (κ.comp ψ) (MvPowerSeries.X i) ∈ P₂ := fun i => by
      have h0 : ι (φ (MvPowerSeries.X i)) ∈ P := hmap (Ideal.mem_map_of_mem _ (hX i))
      have h1 : ι (φ (MvPowerSeries.X i)) =
          algebraMap (OE E) B.R (ϖ ^ M') * u (κ (ψ (MvPowerSeries.X i))) := by
        simp only [ι, AlgHom.comp_apply]
        rw [← AlgHom.comp_apply ι₁ φ, hcomm, AlgHom.comp_apply, sc_X, map_mul, AlgHom.commutes,
          map_mul, AlgHom.commutes]
        simp
      rw [h1] at h0
      exact (hP.mem_or_mem h0).resolve_left hc
    have h7 := h6 l E e C₂ (κ.comp ψ) z₂ P₂ fd hκf hP₂ hP₂z hX₂
    refine le_antisymm hPz fun x hx => ?_
    have h8 : u.symm x ∈ P₂ := by
      rw [h7, RingHom.mem_ker]
      simpa [z'] using hx
    simpa [P₂] using h8

theorem dilate_of (h1 : NormPt) (h2 : FiniteDomainIsCompleteLocal) (h3 : CompPt) (h4 : IntSc) (h5 : AdjSc) (h6 : LastPt) :
    T.Dilate := by
  intro l _ E ϖ A 𝔭 z D M fd hϖ h𝔭 hz hD
  let A' := LocalLiftingRing.A.quotientCompleteLocal A 𝔭 (le_maximalIdeal h𝔭.ne_top)
  let π : A.R →ₐ[OE E] A'.R := Ideal.Quotient.mkₐ (OE E) 𝔭
  have hz' : ∀ a ∈ 𝔭, z a = 0 := fun a ha => hz ha
  let z₀ : OPt A' := Ideal.Quotient.liftₐ 𝔭 z hz'
  have hA' : IsDomain A'.R := Ideal.Quotient.isDomain 𝔭
  have hD' : (D + 1 : ℕ) ≤ quotientKrullDim A' ⊥ := by
    have : quotientKrullDim A' ⊥ = quotientKrullDim A 𝔭 := ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)
    rwa [this]
  obtain ⟨B, ι, z', hB, hzι, hkd, hpw, hlast⟩ := dom h1 h2 h3 h4 h5 h6 ϖ A' z₀ D M fd hϖ hA' hD'
  have hzπ : z₀.comp π = z := AlgHom.ext fun a => rfl
  refine ⟨B, ι.comp π, z', hB, ?_, ?_, hkd, ?_, ?_⟩
  · rw [← AlgHom.comp_assoc, hzι, hzπ]
  · intro a ha
    rw [RingHom.mem_ker, AlgHom.comp_apply, show π a = 0 from Ideal.Quotient.eq_zero_iff_mem.2 ha,
      map_zero]
  · intro a ha
    exact hpw (π a) ha
  · intro P hP hPz hmap
    apply hlast P hP hPz
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_comap.2 (hmap (Ideal.mem_map_of_mem (ι.comp π) (show z a = 0 from hx)))

end DilatationAssembly
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace LastCoordinatePoint

def cut {R : Type} [CommRing R] {e : ℕ} (k : ℕ) (f : MvPowerSeries (Fin e) R) : MvPowerSeries (Fin e) R :=
  fun m => if ∀ j : Fin e, (j : ℕ) < k → m j = 0 then MvPowerSeries.coeff m f else 0

theorem cut_diff {R : Type} [CommRing R] {e : ℕ} (k : ℕ) (f : MvPowerSeries (Fin e) R) :
    cut k f - cut (k + 1) f ∈
      Ideal.span (Set.range (MvPowerSeries.X : Fin e → MvPowerSeries (Fin e) R)) := by
  by_cases hk : k < e
  · obtain ⟨g, hg⟩ : MvPowerSeries.X (⟨k, hk⟩ : Fin e) ∣ cut k f - cut (k + 1) f := by
      refine MvPowerSeries.X_dvd_iff.2 fun m hm => ?_
      rw [map_sub]
      show (if _ then _ else _) - (if _ then _ else _) = (0 : R)
      have : (∀ j : Fin e, (j : ℕ) < k → m j = 0) ↔ ∀ j : Fin e, (j : ℕ) < k + 1 → m j = 0 := by
        refine ⟨fun h j hj => ?_, fun h j hj => h j (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact h j hj
        · have : j = ⟨k, hk⟩ := Fin.ext hj
          rw [this]; exact hm
      simp only [this, sub_self]
    rw [hg]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩)
  · have : cut k f = cut (k + 1) f := by
      funext m
      simp only [cut]
      congr 1
      exact propext ⟨fun h j hj => h j (by omega), fun h j hj => h j (by omega)⟩
    rw [this, sub_self]; exact zero_mem _

theorem cut_mem {R : Type} [CommRing R] {e : ℕ} (f : MvPowerSeries (Fin e) R) (k : ℕ) :
    f - cut k f ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin e → MvPowerSeries (Fin e) R)) := by
  induction k with
  | zero =>
    have : cut 0 f = f := by
      funext m
      simp only [cut]
      rw [if_pos fun j hj => absurd hj (Nat.not_lt_zero _)]
      rfl
    rw [this, sub_self]; exact zero_mem _
  | succ k ih =>
    have := Ideal.add_mem _ ih (cut_diff k f)
    rwa [sub_add_sub_cancel] at this

theorem sub_const_mem {R : Type} [CommRing R] {e : ℕ} (f : MvPowerSeries (Fin e) R) :
    f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈
      Ideal.span (Set.range (MvPowerSeries.X : Fin e → MvPowerSeries (Fin e) R)) := by
  have : cut e f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
    ext m
    rw [MvPowerSeries.coeff_C]
    show (if _ then _ else _) = _
    by_cases hm : m = 0
    · subst hm
      rw [if_pos (fun _ _ => Finsupp.zero_apply), if_pos rfl, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    · rw [if_neg hm, if_neg]
      intro h
      exact hm (Finsupp.ext fun j => h j j.2)
  rw [← this]; exact cut_mem f e

theorem lastPt : DilatationStatements.LastPt := by
  intro l _ E e C _ _ ψ z P fd hfin hP hPz hX
  by_contra hne
  have hlt : P < RingHom.ker z := lt_of_le_of_ne hPz hne
  let _ := (ψ : PS E e →+* C).toAlgebra
  have : Module.Finite (PS E e) C := hfin
  have : Algebra.IsIntegral (PS E e) C := Algebra.IsIntegral.of_finite _ _
  have : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  have h := Ideal.IsIntegral.comap_lt_comap (R := PS E e) hlt
  refine h.not_ge fun f hf => ?_
  change ψ f ∈ P
  change z (ψ f) = 0 at hf
  have hspan : Ideal.span (Set.range (MvPowerSeries.X : Fin e → PS E e)) ≤
      P.comap (ψ : PS E e →+* C) := Ideal.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ hX i
  have hg := hspan (sub_const_mem f)
  rw [Ideal.mem_comap] at hg
  have h0 : MvPowerSeries.constantCoeff f = 0 := by
    have h1 := hPz hg
    rw [RingHom.mem_ker] at h1
    have h2 : (ψ : PS E e →+* C) (MvPowerSeries.C (MvPowerSeries.constantCoeff f)) =
        algebraMap (OE E) C (MvPowerSeries.constantCoeff f) := ψ.commutes _
    rw [map_sub, h2, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    change z (ψ f) - _ = 0 at h1
    rw [hf, zero_sub, neg_eq_zero] at h1
    exact h1
  rw [h0, map_zero, sub_zero] at hg
  exact hg

end LastCoordinatePoint
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace FramedDeformation
namespace NoetherNormalizationAtPoint

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ps_uniq (fd : FiniteDimensional ℚ_[l] E) {σ : Type} [Finite σ] (A : CompleteNoetherianLocalAlgebra E)
    (f f' : (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd σ).R →ₐ[OE E] A.R) (h : ∀ i, f (X i) = f' (X i)) : f = f' := by
  have := A.complete
  refine AlgHom.ext fun (r : MvPowerSeries σ (OE E)) => haus_eq (I := maximalIdeal A.R) fun N => ?_
  have h1 := Ideal.pow_right_mono LocalLiftingRing.A.variableIdeal_le_maximalIdeal N (LocalLiftingRing.A.tail r N)
  let ι := IsScalarTower.toAlgHom (OE E) (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E))
  have h2 : AlgHom.comp f ι = AlgHom.comp f' ι := MvPolynomial.algHom_ext fun i => by
    have : ι (MvPolynomial.X i) = X i := MvPolynomial.coe_X i
    exact (congrArg f this).trans ((h i).trans (congrArg f' this).symm)
  have h3 := Ideal.le_comap_pow f N
    (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f) (fun _ => LocalLiftingRing.A.map_max f) N h1)
  have h4 := Ideal.le_comap_pow f' N
    (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f') (fun _ => LocalLiftingRing.A.map_max f') N h1)
  have h5 := sub_mem (Ideal.mem_comap.1 h3) (Ideal.mem_comap.1 h4)
  have h6 : f (algebraMap (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E)) (truncTotal N r)) =
    f' (algebraMap (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E)) (truncTotal N r)) :=
    AlgHom.congr_fun h2 _
  erw [map_sub f, map_sub f', h6] at h5
  simpa using h5

theorem normPt : DilatationStatements.NormPt := by
  intro l _ E A z D fd hA hD
  have hl : (l : A.R) ∉ (⊥ : Ideal A.R) := by
    intro h
    rw [Ideal.mem_bot] at h
    have h1 := congrArg z h
    rw [map_natCast, map_zero] at h1
    exact l_ne (by simpa using congrArg (fun o : OE E => (o : Ql l)) h1)
  obtain ⟨e, φ₀, hinj, hfin, hkd, -⟩ := PolarisedDeformation.C.norm l E A ⊥ fd Ideal.isPrime_bot hl
  have hDe : D ≤ e := by
    rw [hkd] at hD
    exact Nat.le_of_succ_le_succ (by exact_mod_cast hD)
  let q : (A.R ⧸ (⊥ : Ideal A.R)) →ₐ[OE E] A.R := (AlgEquiv.quotientBot (OE E) A.R).toAlgHom
  let φ₁ : PS E e →ₐ[OE E] A.R := q.comp φ₀
  have hq : Function.Bijective q := (AlgEquiv.quotientBot (OE E) A.R).bijective
  have hinj₁ : Function.Injective φ₁ := hq.1.comp hinj
  have hfin₁ : (φ₁ : PS E e →+* A.R).Finite :=
    RingHom.Finite.comp (RingHom.Finite.of_surjective (q : _ →+* A.R) hq.2) hfin
  let P := LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin e)
  let S := integersCompleteLocal E fd
  let c : Fin e → OE E := fun i => z (φ₁ (X i))
  have hc : ∀ i, c i ∈ maximalIdeal (OE E) := fun i =>
    LocalLiftingRing.A.map_max (R := A) (A := S) z (LocalLiftingRing.A.map_max (R := P) φ₁ (LocalLiftingRing.A.mem_max.2 (by simp)))
  obtain ⟨T₀, hT₀⟩ := PolarisedDeformation.ca1.ps_ex P (fun i => (X i - C (c i) : PS E e))
    (fun i => LocalLiftingRing.A.mem_max.2 (by simpa using hc i))
  obtain ⟨T₀', hT₀'⟩ := PolarisedDeformation.ca1.ps_ex P (fun i => (X i + C (c i) : PS E e))
    (fun i => LocalLiftingRing.A.mem_max.2 (by simpa using hc i))
  let T : PS E e →ₐ[OE E] PS E e := T₀
  let T' : PS E e →ₐ[OE E] PS E e := T₀'
  have hT : ∀ i, T (X i) = X i - C (c i) := hT₀
  have hT' : ∀ i, T' (X i) = X i + C (c i) := hT₀'
  have hC : ∀ (U : PS E e →ₐ[OE E] PS E e) (o : OE E), U (C o) = C o := fun U o => U.commutes o
  let Tp : P.R →ₐ[OE E] P.R := T₀
  let Tp' : P.R →ₐ[OE E] P.R := T₀'
  have e1 : Tp'.comp Tp = AlgHom.id (OE E) P.R := ps_uniq fd P _ _ fun i => by
    show T' (T (X i)) = X i
    rw [hT, map_sub, hT', hC]; ring
  have e2 : Tp.comp Tp' = AlgHom.id (OE E) P.R := ps_uniq fd P _ _ fun i => by
    show T (T' (X i)) = X i
    rw [hT', map_add, hT, hC]; ring
  have hTi : Function.Injective T := Function.LeftInverse.injective (g := T') fun x =>
    AlgHom.congr_fun e1 x
  have hTs : Function.Surjective T := Function.RightInverse.surjective (g := T') fun x =>
    AlgHom.congr_fun e2 x
  refine ⟨e, φ₁.comp T, hDe, hinj₁.comp hTi,
    RingHom.Finite.comp hfin₁ (RingHom.Finite.of_surjective (T : PS E e →+* PS E e) hTs), fun i => ?_⟩
  show z (φ₁ (T (X i))) = 0
  rw [hT, map_sub, map_sub, show (C (c i) : PS E e) = algebraMap (OE E) (PS E e) (c i) from rfl,
    φ₁.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  exact sub_self _

end NoetherNormalizationAtPoint
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace AdjoinScaling

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem adjSc : DilatationStatements.AdjSc := by
  intro l _ E ϖ e M J _ C _ _ _ ψ z β fd hϖ hψi hψf hzβ heq
  have hϖ0 : ϖ ≠ 0 := DilatationAssembly.unif_ne hϖ
  set w : C := algebraMap (OE E) C ϖ with hw_def
  have hzw : z w = ϖ := z.commutes ϖ
  have hw : w ≠ 0 := fun h => hϖ0 (by rw [← hzw, h, map_zero])
  let L := Localization.Away w
  have hM : Submonoid.powers w ≤ nonZeroDivisors C := powers_le_nonZeroDivisors_of_noZeroDivisors hw
  have : IsDomain L := IsLocalization.isDomain_localization hM
  have hιi : Function.Injective (algebraMap C L) := IsLocalization.injective L hM
  let v : Lˣ := (IsLocalization.Away.algebraMap_isUnit (S := L) w).unit ^ M
  have hv : (v : L) = algebraMap C L w ^ M := by simp [v]
  let γ : J → L := fun j => algebraMap C L (β j) * ↑v⁻¹
  have hγ : ∀ j (k : ℕ), γ j ^ k * (v : L) ^ k = algebraMap C L (β j) ^ k := fun j k => by
    rw [← mul_pow]; simp [γ, mul_assoc]
  have hwk : ∀ k : ℕ, algebraMap C L (algebraMap (OE E) C (ϖ ^ (M * k))) = (v : L) ^ k := fun k => by
    rw [map_pow, map_pow, hv, ← pow_mul]
  have hint : ∀ j, IsIntegral C (γ j) := fun j => by
    obtain ⟨n, g, hg⟩ := heq j
    refine ⟨Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (ψ (g i)) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    have key : (v : L) ^ n * (γ j ^ n + ∑ i : Fin n, algebraMap C L (ψ (g i)) * γ j ^ (i : ℕ)) =
        algebraMap C L (β j ^ n + ∑ i : Fin n,
          ψ (g i) * algebraMap (OE E) C (ϖ ^ (M * (n - i))) * β j ^ (i : ℕ)) := by
      rw [map_add, map_pow, map_sum, mul_add, Finset.mul_sum, ← hγ j n, mul_comm ((v : L) ^ n)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, hwk, map_pow, ← hγ j i]
      have : (v : L) ^ n = (v : L) ^ (n - i) * (v : L) ^ (i : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel i.2.le]
      rw [this]; ring
    rw [hg, map_zero] at key
    exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ v.ne_zero)
  let S : Subalgebra C L := Algebra.adjoin C (Set.range γ)
  have hSfin : Module.Finite C S := Module.Finite.iff_fg.2
    (fg_adjoin_of_finite (Set.finite_range γ) (by rintro _ ⟨j, rfl⟩; exact hint j))
  let κ : C →ₐ[OE E] S := IsScalarTower.toAlgHom (OE E) C S
  have hκi : Function.Injective κ := fun a b h => hιi (congrArg Subtype.val h)
  have hκf : (κ : C →+* S).Finite := RingHom.finite_algebraMap.2 hSfin
  let f : C →+* Ql l := (algebraMap (OE E) (Ql l)).comp (z : C →+* OE E)
  have hfw : IsUnit (f w) := by
    refine isUnit_iff_ne_zero.2 fun h => hϖ0 ?_
    have h1 : ((z w : OE E) : Ql l) = 0 := h
    rw [hzw] at h1
    exact Subtype.ext h1
  let zL : L →+* Ql l := IsLocalization.Away.lift w hfw
  have hzL : ∀ c, zL (algebraMap C L c) = ((z c : OE E) : Ql l) := fun c =>
    IsLocalization.Away.lift_eq w hfw c
  have hmem : ∀ x ∈ S, zL x ∈ OE E := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [map_mul, hzL, hzβ j]
      simp
    | algebraMap c => rw [hzL]; exact (z c).2
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let z' : S →ₐ[OE E] OE E :=
    { toFun := fun x => ⟨zL x, hmem x.1 x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun o => Subtype.ext (by
        show zL (algebraMap (OE E) L o) = (o : Ql l)
        rw [IsScalarTower.algebraMap_apply (OE E) C L, hzL, AlgHom.commutes]
        rfl) }
  refine ⟨S, _, inferInstance, _, κ, z', hκi, RingHom.Finite.comp hκf hψf, ?_, fun j => ?_⟩
  · exact AlgHom.ext fun c => Subtype.ext (hzL c)
  · refine Ideal.mem_span_singleton.2 ⟨⟨γ j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, Subtype.ext ?_⟩
    show algebraMap C L (β j) = (algebraMap (OE E) L ϖ) ^ M * γ j
    rw [IsScalarTower.algebraMap_apply (OE E) C L, ← hw_def, ← hv]
    simp only [γ]
    rw [mul_left_comm, Units.mul_inv, mul_one]

end AdjoinScaling
end FramedDeformation
end
end
