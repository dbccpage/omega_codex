import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.EndFamilyBlock
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology

noncomputable section
namespace FramedDeformation.ZApA

theorem blk_mul_eq {R : Type} [CommRing R] {m : ℕ} (A B : FramedDeformation.BlockMatrix₃ m R) (h : A.toBlocks₁₂ = 0) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ := by
  ext i j
  have h0 : ∀ k, A (Sum.inl i) (Sum.inr k) = 0 := fun k => congrFun (congrFun h i) k
  simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, h0]

theorem trace_diff {R : Type} [CommRing R] {m : ℕ} (A B : FramedDeformation.BlockMatrix₃ m R) (h : A.toBlocks₁₂ = 0) :
    (A * B).toBlocks₁₁.trace - A.toBlocks₁₁.trace =
      ∑ i : Fin m, ∑ k : Fin m, A (Sum.inl i) (Sum.inl k) * (B - 1) (Sum.inl k) (Sum.inl i) := by
  rw [blk_mul_eq A B h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.of_apply,
    Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.one_apply]

theorem exists_near (S : Set G) (g : G) (hg : g ∈ closure S) (N₁ N₂ N₃ : Fld)
    [FiniteDimensional ℚ N₁] [FiniteDimensional ℚ N₂] [FiniteDimensional ℚ N₃] :
    ∃ x ∈ S, x⁻¹ * g ∈ Gal N₁ ∧ x⁻¹ * g ∈ Gal N₂ ∧ x⁻¹ * g ∈ Gal N₃ := by
  have hO : IsOpen ((Gal N₁ : Set G) ∩ (Gal N₂ : Set G) ∩ (Gal N₃ : Set G)) :=
    ((isOpen_Gal N₁).inter (isOpen_Gal N₂)).inter (isOpen_Gal N₃)
  have hV : IsOpen {x : G | x⁻¹ * g ∈ (Gal N₁ : Set G) ∩ (Gal N₂ : Set G) ∩ (Gal N₃ : Set G)} :=
    hO.preimage (by fun_prop)
  have hgV : g ∈ {x : G | x⁻¹ * g ∈ (Gal N₁ : Set G) ∩ (Gal N₂ : Set G) ∩ (Gal N₃ : Set G)} := by
    simp only [Set.mem_ofPred_eq, inv_mul_cancel]
    exact ⟨⟨(Gal N₁).one_mem, (Gal N₂).one_mem⟩, (Gal N₃).one_mem⟩
  obtain ⟨x, hx, hxS⟩ := mem_closure_iff.1 hg _ hV hgV
  exact ⟨x, hxS, hx.1.1, hx.1.2, hx.2⟩

end FramedDeformation.ZApA
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology

noncomputable section
namespace FramedDeformation.ZApB

theorem tendsto_tr {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (A : FramedDeformation.BlockMatrix₃ m (OE E))
    (hA : A.toBlocks₁₂ = 0) (Bs : ℕ → FramedDeformation.BlockMatrix₃ m (OE E))
    (hB : ∀ n i j, ‖(((Bs n - 1) i j : OE E) : Ql l)‖ ≤ 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => ((((A * Bs n).toBlocks₁₁.trace : OE E)) : Ql l)) atTop
      (𝓝 (((A.toBlocks₁₁.trace : OE E)) : Ql l)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := ∑ i : Fin m, ∑ k : Fin m, ‖((A (Sum.inl i) (Sum.inl k) : OE E) : Ql l)‖ with hC
  have hc : ∀ n, (((A * Bs n).toBlocks₁₁.trace : OE E) : Ql l) - ((A.toBlocks₁₁.trace : OE E) : Ql l) =
      ∑ i : Fin m, ∑ k : Fin m, ((A (Sum.inl i) (Sum.inl k) : OE E) : Ql l) *
        (((Bs n - 1) (Sum.inl k) (Sum.inl i) : OE E) : Ql l) := fun n => by
    have := congrArg (OE E).subtype (ZApA.trace_diff A (Bs n) hA)
    simpa only [map_sub, map_sum, map_mul, Subring.coe_subtype] using this
  have bound : ∀ n, ‖(((A * Bs n).toBlocks₁₁.trace : OE E) : Ql l) - ((A.toBlocks₁₁.trace : OE E) : Ql l)‖
      ≤ C * (1 / ((n : ℝ) + 1)) := fun n => by
    rw [hc n]
    calc _ ≤ ∑ i : Fin m, ‖∑ k : Fin m, ((A (Sum.inl i) (Sum.inl k) : OE E) : Ql l) *
          (((Bs n - 1) (Sum.inl k) (Sum.inl i) : OE E) : Ql l)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ∑ k : Fin m, ‖((A (Sum.inl i) (Sum.inl k) : OE E) : Ql l)‖ * (1 / ((n : ℝ) + 1)) :=
          Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hB n _ _) (norm_nonneg _)))
      _ = C * (1 / ((n : ℝ) + 1)) := by simp only [hC, Finset.sum_mul]
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero (fun n => norm_nonneg _) bound ht

theorem apx_holds₂ : FramedDeformation.ZAsSt2.IwahoriApproximation := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h g hg
  have hgL : g ∈ Gal D.L := by rw [h.hL]; exact hg
  have hLF : Gal D.L ≤ Gal D.F := by
    unfold Gal; exact IntermediateField.fixingSubgroup_antitone h.ok.cm.le
  have hc := fun n : ℕ => h.ok.lift.cont (1 / ((n : ℝ) + 1)) (by positivity)
  choose M hMfd hM using hc
  have ex : ∀ n, ∃ x ∈ Dn n, x⁻¹ * g ∈ Gal (N n) ∧ x⁻¹ * g ∈ Gal (N' n) ∧ x⁻¹ * g ∈ Gal (M n) :=
    fun n => by
      have := h.fdN n; have := h.fdN' n; have := hMfd n
      exact ZApA.exists_near (Dn n) g ((h.ai.den n).2 hgL) _ _ _
  choose γ hγD hγN hγN' hγM using ex
  refine ⟨γ, fun n => ⟨hγD n, hγN n, hγN' n⟩, ?_⟩
  have hs := h.ai.seed γ hγD
  have hgh := h.ok.lift.gh
  have hγL : ∀ n, γ n ∈ Gal D.L := fun n => (h.ai.den n).1 (hγD n)
  have hkF : ∀ n, ((γ n)⁻¹ * g)⁻¹ ∈ Gal D.F := fun n =>
    inv_mem (hLF (mul_mem (inv_mem (hγL n)) hgL))
  have eq : ∀ n, D.R' (γ n) = D.R' g * D.R' ((γ n)⁻¹ * g)⁻¹ := fun n => by
    rw [← hgh.hom g (hLF hgL) _ (hkF n)]
    congr 1; group
  have hA : (D.R' g).toBlocks₁₂ = 0 := (hgh.ev g (hLF hgL) hgL).1
  have ht := tendsto_tr (D.R' g) hA (fun n => D.R' ((γ n)⁻¹ * g)⁻¹)
    (fun n i j => hM n _ (hkF n) (inv_mem (hγM n)) i j)
  have ht' : Tendsto (fun n => (((D.R' (γ n)).toBlocks₁₁.trace : OE E) : Ql l)) atTop
      (𝓝 (((D.R' g).toBlocks₁₁.trace : OE E) : Ql l)) := ht.congr fun n => by rw [eq n]
  exact Subtype.ext (tendsto_nhds_unique hs (ht'.mono_left h.ai.free))

end FramedDeformation.ZApB
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.ZApC

theorem blk_one {R : Type} [CommRing R] {m : ℕ} : (1 : FramedDeformation.BlockMatrix₃ m R).toBlocks₁₁ = 1 := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

theorem blk_pow_eq {R : Type} [CommRing R] {m : ℕ} {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → R}
    {ρ : G → FramedDeformation.BlockMatrix₃ m R} (hG : FramedDeformation.IsBlockInducedHom pol L H a ρ) {g : G} (hg : g ∈ H) (hgL : g ∈ Gal L) :
    ∀ j : ℕ, (ρ (g ^ j)).toBlocks₁₁ = (ρ g).toBlocks₁₁ ^ j := by
  intro j
  induction j with
  | zero => rw [pow_zero, pow_zero, hG.one, blk_one]
  | succ j ih =>
    rw [pow_succ, hG.hom _ (pow_mem hg j) _ hg,
      ZApA.blk_mul_eq _ _ (hG.ev _ (pow_mem hg j) (pow_mem hgL j)).1, ih, pow_succ]

theorem unip (hA : FramedDeformation.IwahoriSelfPatching.T.Alg) {m : ℕ} {F : Type} [Field F] [CharZero F] (M : Matrix (Fin m) (Fin m) F)
    (ht : ∀ k, 0 < k → (M ^ k).trace = m) : (M - 1) ^ m = 0 := by
  have hc := (hA m F M (fun _ => 1)).1 (fun k hk => by rw [ht k hk]; simp)
  have hp : (∏ _i : Fin m, (Polynomial.X - Polynomial.C (1 : F))) = (Polynomial.X - Polynomial.C 1) ^ m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h0 := Matrix.aeval_self_charpoly M
  rw [hc, hp] at h0
  simpa using h0

end FramedDeformation.ZApC
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.ZApD

theorem uni_main (hA : FramedDeformation.IwahoriSelfPatching.T.Alg) : FramedDeformation.ZAsSt2.Uni := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hApx P hP s hs
  have := h.dom
  have hsI : s ∈ Ine P.1 := (Subgroup.mem_inf.1 hs).1
  have hsK : s ∈ Gal K := (Subgroup.mem_inf.1 hs).2
  have hsL : s ∈ Gal D.L := by rw [h.hL]; exact hsK
  have hLF : Gal D.L ≤ Gal D.F := by
    unfold Gal; exact IntermediateField.fixingSubgroup_antitone h.ok.cm.le
  have hsloc : s ∈ AutomorphyLiftingStatement.loc D.F P.1 :=
    Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer (M := G) P.1 hsI, hLF hsL⟩
  have hgh := (h.ok.locR.1 (Sum.inl P)).gh
  have hpow := ZApC.blk_pow_eq hgh (g := s) hsloc hsL
  have htr : ∀ k, 0 < k → ph ((D.ρ (Sum.inl P) s).toBlocks₁₁ ^ k).trace = (m : Ω.R) := fun k hk => by
    obtain ⟨γ, hγ, -⟩ := hApx (s ^ k) (pow_mem hsK k)
    have hX := h.uni P.1 hP (s ^ k) (pow_mem hs k) γ (fun n => ⟨(hγ n).1, (hγ n).2.1⟩)
    have ht := h.tr P (s ^ k) (pow_mem hsloc k) γ (fun n => ⟨(hγ n).1, (hγ n).2.2⟩)
    rw [← hpow k, ht, hX, map_natCast]
  have hch : CharZero Ω.R := charZero_of_inj_zero fun n hn => by
    have h1 : ι' (n : B.R) = 0 := by rw [map_natCast]; exact hn
    have h2 : (n : B.R) = 0 := by rw [← map_zero ι'] at h1; exact h.inj h1
    have h3 := congrArg z₀ h2
    rw [map_natCast, map_zero] at h3
    have h4 : ((n : OE E) : Ql l) = 0 := by rw [h3]; rfl
    exact_mod_cast h4
  have hinj := IsFractionRing.injective Ω.R (FractionRing Ω.R)
  have : CharZero (FractionRing Ω.R) := charZero_of_injective_algebraMap hinj
  have hM : (((D.ρ (Sum.inl P) s).toBlocks₁₁.map ph).map (algebraMap Ω.R (FractionRing Ω.R)) - 1) ^ m = 0 :=
    ZApC.unip hA _ fun k hk => by
      change ((algebraMap Ω.R (FractionRing Ω.R)).mapMatrix
        (((ph : D.R₀.R →+* Ω.R)).mapMatrix (D.ρ (Sum.inl P) s).toBlocks₁₁) ^ k).trace = m
      rw [← map_pow, ← map_pow]
      change ((((D.ρ (Sum.inl P) s).toBlocks₁₁ ^ k).map ph).map
        (algebraMap Ω.R (FractionRing Ω.R))).trace = m
      rw [← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace, htr k hk, map_natCast]
  have h5 : (((D.ρ (Sum.inl P) s).toBlocks₁₁.map ph - 1) ^ m).map (algebraMap Ω.R (FractionRing Ω.R)) = 0 := by
    change (algebraMap Ω.R (FractionRing Ω.R)).mapMatrix ((((D.ρ (Sum.inl P) s).toBlocks₁₁.map ph - 1) ^ m)) = 0
    rw [map_pow, map_sub, map_one]
    exact hM
  exact Matrix.map_injective hinj (by beta_reduce; rw [h5, Matrix.map_zero _ (map_zero _)])

end FramedDeformation.ZApD
end
end
section

namespace FramedDeformation.ZAsSt2

theorem iwahoriApproximation_holds : FramedDeformation.ZAsSt2.IwahoriApproximation := FramedDeformation.ZApB.apx_holds₂

theorem uni_holds (hA : FramedDeformation.IwahoriSelfPatching.T.Alg) : FramedDeformation.ZAsSt2.Uni := FramedDeformation.ZApD.uni_main hA

end FramedDeformation.ZAsSt2

end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
set_option linter.unusedVariables false
namespace FramedDeformation.LocalBoundStatements
open FramedDeformation.IwahoriSelfPatching FramedDeformation.ZAsSt2

def LocalDimensionBound {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) (𝔮 : Ideal D.R₀.R) (P : D.T) (e : ℕ) : Prop :=
  ∀ (ρb : Rep m (kl l)) (Rv : CompleteNoetherianLocalAlgebra E) (ρ : Rep m Rv.R) (f : Rv.R →ₐ[OE E] D.R₀.R),
    (∀ g ∈ loc D.L P.1, ∀ i j, (ρb g).val i j = rs E ((D.R' g).toBlocks₁₁ i j)) → IsUniv E (loc D.L P.1) ρb Rv ρ →
    (∀ g ∈ loc D.L P.1, (ρ g).val.map f = (D.ρ (Sum.inl P) g).toBlocks₁₁) →
    quotientKrullDim Rv (𝔮.comap f ⊔ lam Rv) ≤ e

def LocalBoundVanishingDiscriminant : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R), ∀ h : Hyp l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph, UnipotentOnInertiaAtPlaces l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph →
  ((D.ρ (Sum.inl ⟨P₀, h.pt⟩) φ⁻¹).toBlocks₁₁.map ph).charpoly.discr = 0 →
  LocalDimensionBound D (RingHom.ker ph) ⟨P₀, h.pt⟩ (m ^ 2 - 1)
def LocalBoundUnipotentPlaces : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R), ∀ h : Hyp l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph, UnipotentOnInertiaAtPlaces l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph →
  ∀ P : D.T, P.1 ∈ U₀ → LocalDimensionBound D (RingHom.ker ph) P (m ^ 2)
def LocalBoundResiduallyTrivial : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R), ∀ h : Hyp l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph, UnipotentOnInertiaAtPlaces l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph →
  ∀ P : D.T, P.1 ∉ U₀ → (l : Zb) ∉ P.1 → LocalDimensionBound D (RingHom.ker ph) P (m ^ 2)
def LL : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R), ∀ h : Hyp l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph, UnipotentOnInertiaAtPlaces l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph →
  ∀ P : D.T, (l : Zb) ∈ P.1 → LocalDimensionBound D (RingHom.ker ph) P (m ^ 2 + PerfectRingCohomology.deg l D.L P.1 * (m * (m - 1) / 2))
def LocalDegreeSumBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin m → ℤ)
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (lo hi : ℤ) (E : Cf l) (D : GlobalLiftingData l E m) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q)
  (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (ub : ℕ → B.R) (N N' : ℕ → Fld) (Ω : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] Ω.R) (ph : D.R₀.R →ₐ[OE E] Ω.R), ∀ h : Hyp l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph, UnipotentOnInertiaAtPlaces l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph →
  Nat.card (NumberField.InfinitePlace D.F) = Module.finrank ℚ D.F ∧
  (∑ P : D.T, if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l D.L P.1 else 0) ≤ Module.finrank ℚ D.F

namespace PolarisedEntryCount

def polarisedEntryEquiv {m : ℕ} {p : Prop} (hp : p) : Omg m p ≃ Fin m × Fin m where
  toFun x := x.1.2
  invFun y := ⟨(true, y), fun _ => rfl⟩
  left_inv := by rintro ⟨⟨b, y⟩, hb⟩; cases hb hp; rfl
  right_inv _ := rfl

theorem card_indexSet_eq_sq {m : ℕ} {p : Prop} (hp : p) : Nat.card (Omg m p) = m ^ 2 := by
  rw [Nat.card_congr (polarisedEntryEquiv hp)]; simp [sq]

theorem sq_split (m : ℕ) : m ^ 2 = m * (m - 1) / 2 + m * (m + 1) / 2 := by
  rcases m with _ | k
  · simp
  · have ha := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (k + 1))
    have hb := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (k + 1))
    have h : 2 * ((k + 1) ^ 2) = 2 * ((k + 1) * (k + 1 - 1) / 2 + (k + 1) * (k + 1 + 1) / 2) := by
      rw [mul_add, ha, hb]; simp only [Nat.add_sub_cancel]; ring
    omega

end PolarisedEntryCount

theorem discriminantDimensionCount_of_localBounds (hDS : T.DimSum) (h0 : LocalBoundVanishingDiscriminant) (h1 : LocalBoundUnipotentPlaces) (h2 : LocalBoundResiduallyTrivial) (h3 : LL) (h4 : LocalDegreeSumBound) : DiscriminantDimensionCount := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hu hd
  set P0 : D.T := ⟨P₀, h.pt⟩ with hP0
  set k := m * (m - 1) / 2 with hk
  have hl0 : (l : Zb) ∉ P₀ := (h.rd.iwahoriPlaces P₀ h.pu).2.2.1
  let e : D.T → ℕ := fun P => if P = P0 then m ^ 2 - 1 else
    if (l : Zb) ∈ P.1 then m ^ 2 + PerfectRingCohomology.deg l D.L P.1 * k else m ^ 2
  have hloc : ∀ P, LocalDimensionBound D (RingHom.ker ph) P (e P) := by
    intro P
    by_cases hP : P = P0
    · simp only [e, if_pos hP]; rw [hP]; exact h0 l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hu hd
    · simp only [e, if_neg hP]
      split_ifs with hl
      · exact h3 l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hu P hl
      · by_cases hU : P.1 ∈ U₀
        · exact h1 l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hu P hU
        · exact h2 l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hu P hU hl
  have hprime : (RingHom.ker ph).IsPrime := by
    have := h.dom; exact RingHom.ker_isPrime _
  have key := hDS l E m D (RingHom.ker ph) e h.ok h.pol hprime hloc
  obtain ⟨hinf, hdeg⟩ := h4 l m K ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hu
  have : NumberField D.F := @NumberField.mk _ _ inferInstance h.ok.cm.tr.1
  have hc : Nat.card (FramedPlace D.F D.T) = Fintype.card D.T + Module.finrank ℚ D.F := by
    show Nat.card (D.T ⊕ NumberField.InfinitePlace D.F) = _
    rw [Nat.card_sum, hinf, Nat.card_eq_fintype_card]
  have hO : Nat.card (Omg m D.pol) = m ^ 2 := PolarisedEntryCount.card_indexSet_eq_sq h.pol
  have lower := h.dim (m ^ 2 * (Fintype.card D.T + Module.finrank ℚ D.F))
    (by rw [hO, hc, if_pos h.pol]; omega)
  have hpos : 0 < m := h.ok.pos
  let g : D.T → ℕ := fun P => m ^ 2 + if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l D.L P.1 * k else 0
  have hlt : ∑ P, e P < ∑ P, g P := by
    refine Finset.sum_lt_sum (fun P _ => ?_) ⟨P0, Finset.mem_univ _, ?_⟩
    · simp only [e, g]
      split_ifs <;> omega
    · simp only [e, g, if_pos rfl, if_neg hl0]
      have : 0 < m ^ 2 := by positivity
      omega
  have hg : ∑ P, g P = Fintype.card D.T * m ^ 2 +
      (∑ P : D.T, if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l D.L P.1 else 0) * k := by
    simp only [g, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs <;> simp
  have hsq := PolarisedEntryCount.sq_split m
  have hfin : ∑ P, e P + m * (m + 1) / 2 * Module.finrank ℚ D.F + 1 ≤
      m ^ 2 * (Fintype.card D.T + Module.finrank ℚ D.F) := by
    have h5 := Nat.mul_le_mul_right k hdeg
    have h6 : m ^ 2 * (Fintype.card D.T + Module.finrank ℚ D.F) =
        Fintype.card D.T * m ^ 2 + Module.finrank ℚ D.F * k + m * (m + 1) / 2 * Module.finrank ℚ D.F := by
      rw [hsq]; ring
    rw [h6]; nlinarith [hlt, hg, h5]
  have := lower.trans key
  have h7 : m ^ 2 * (Fintype.card D.T + Module.finrank ℚ D.F) + 1 ≤
      ∑ P, e P + m * (m + 1) / 2 * Module.finrank ℚ D.F + 1 := by exact_mod_cast this
  omega

end FramedDeformation.LocalBoundStatements
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
set_option linter.unusedVariables false
namespace FramedDeformation.IwahoriLocalBound
open FramedDeformation.IwahoriSelfPatching FramedDeformation.ZAsSt2 FramedDeformation.LocalBoundStatements Polynomial

theorem sgn_cancel {R : Type} [CommRing R] (k : ℕ) (a : R) : (-1) ^ k * ((-1) ^ k * a) = a := by
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

theorem discr_map {R S : Type} [CommRing R] [CommRing S] [Nontrivial R] [Nontrivial S] (φ : R →+* S)
    (p : R[X]) (hp : p.Monic) (hd : 0 < p.natDegree) : (p.map φ).discr = φ p.discr := by
  have hq : (p.map φ).Monic := hp.map φ
  have hdq : (p.map φ).natDegree = p.natDegree := hp.natDegree_map φ
  have h1 := resultant_deriv (f := p) (natDegree_pos_iff_degree_pos.1 hd)
  have h2 := resultant_deriv (f := p.map φ) (natDegree_pos_iff_degree_pos.1 (by rw [hdq]; exact hd))
  rw [hdq, hq.leadingCoeff, mul_one, derivative_map, resultant_map_map, h1, hp.leadingCoeff, mul_one, map_mul,
    map_pow, map_neg, map_one] at h2
  rw [← sgn_cancel (p.natDegree * (p.natDegree - 1) / 2) (p.map φ).discr, ← h2, sgn_cancel]

theorem map_unip {R S : Type} [CommRing R] [CommRing S] {m : ℕ} (F : R →+* S)
    (M : Matrix (Fin m) (Fin m) R) (k : ℕ) : ((M - 1) ^ k).map F = (M.map F - 1) ^ k := by
  rw [← RingHom.mapMatrix_apply, map_pow, map_sub, map_one, RingHom.mapMatrix_apply]

theorem ell_ne {l : ℕ} [Fact l.Prime] {E : Cf l} {B Ω : CompleteNoetherianLocalAlgebra E} (ι' : B.R →ₐ[OE E] Ω.R)
    (hι : Function.Injective ι') (z₀ : OPt B) : ((l : ℕ) : Ω.R) ≠ 0 := by
  intro h0
  have h1 : ι' ((l : ℕ) : B.R) = ι' 0 := by rw [map_natCast, map_zero]; exact h0
  have h2 := congrArg z₀ (hι h1)
  rw [map_natCast, map_zero] at h2
  have h3 := congrArg (fun o : OE E => (o : Ql l)) h2
  push_cast at h3
  exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h3

theorem dim_le_sq_sub_one_of_discr_charpoly_eq_zero (hDU : T.UnipotentLiftDimensionBound) {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) (K : Fld)
    (Ω : CompleteNoetherianLocalAlgebra E) (ph : D.R₀.R →ₐ[OE E] Ω.R) (hdom : IsDomain Ω.R) (hl : ((l : ℕ) : Ω.R) ≠ 0)
    (hok : D.Ok) (hL : D.L = K) (P : D.T) (hlP : (l : Zb) ∉ P.1)
    (hu : ∀ s ∈ Ine P.1 ⊓ Gal K, ((D.ρ (Sum.inl P) s).toBlocks₁₁.map ph - 1) ^ m = 0)
    (ρb : Rep m (kl l)) (Rv : CompleteNoetherianLocalAlgebra E) (ρ : Rep m Rv.R) (f : Rv.R →ₐ[OE E] D.R₀.R)
    (hU : IsUniv E (AutomorphyLiftingStatement.loc D.L P.1) ρb Rv ρ)
    (hρ : ∀ g ∈ AutomorphyLiftingStatement.loc D.L P.1, (ρ g).val.map f = (D.ρ (Sum.inl P) g).toBlocks₁₁) :
    quotientKrullDim Rv ((RingHom.ker ph).comap f ⊔ lam Rv) ≤ (m ^ 2 : ℕ) ∧ ∀ φ, (IsFrob D.L P.1 φ ∨ IsFrob D.L P.1 φ⁻¹) →
      ((D.ρ (Sum.inl P) φ).toBlocks₁₁.map ph).charpoly.discr = 0 → φ ∈ AutomorphyLiftingStatement.loc D.L P.1 →
      quotientKrullDim Rv ((RingHom.ker ph).comap f ⊔ lam Rv) ≤ (m ^ 2 - 1 : ℕ) := by
  have hF : FiniteDimensional ℚ D.L := hok.cm.fd
  have hmax := hok.reps.1 P.1 P.2
  have hprime : ((RingHom.ker ph).comap f).IsPrime := by
    have := hdom
    have : (RingHom.ker ph).IsPrime := RingHom.ker_isPrime _
    exact Ideal.comap_isPrime _ _
  have hl𝔭 : ((l : ℕ) : Rv.R) ∉ (RingHom.ker ph).comap f := by
    rw [Ideal.mem_comap, RingHom.mem_ker, map_natCast, map_natCast]; exact hl
  set F : Rv.R →+* Ω.R := (ph : D.R₀.R →+* Ω.R).comp (f : Rv.R →+* D.R₀.R) with hFd
  have e2 : ∀ g ∈ AutomorphyLiftingStatement.loc D.L P.1, (ρ g).val.map F = (D.ρ (Sum.inl P) g).toBlocks₁₁.map ph := by
    intro g hg
    rw [← hρ g hg, Matrix.map_map]; rfl
  have hun : ∀ s ∈ Ine P.1 ⊓ Gal D.L, ∀ i j, (((ρ s).val - 1) ^ m) i j ∈ (RingHom.ker ph).comap f := by
    intro s hs i j
    have hsl : s ∈ AutomorphyLiftingStatement.loc D.L P.1 := ⟨Ideal.inertia_le_stabilizer _ hs.1, hs.2⟩
    have e := map_unip F (ρ s).val m
    rw [e2 s hsl, hu s (by rw [← hL]; exact hs)] at e
    have e3 := congrFun (congrFun e i) j
    rw [Matrix.map_apply, Matrix.zero_apply] at e3
    rw [Ideal.mem_comap, RingHom.mem_ker]
    exact e3
  obtain ⟨h1, h2⟩ := hDU l m E D.L P.1 ρb Rv ρ ((RingHom.ker ph).comap f) hF hmax hlP hok.fd hok.pos hU
    hprime hl𝔭 hun
  refine ⟨h1, fun φ hφ hd hφl => h2 φ hφ ?_⟩
  have := hdom
  rw [Ideal.mem_comap, RingHom.mem_ker]
  have hdeg : 0 < (ρ φ).val.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hok.pos
  have e4 := discr_map F _ (Matrix.charpoly_monic _) hdeg
  rw [← Matrix.charpoly_map, e2 φ hφl, hd] at e4
  exact e4.symm

theorem localBoundUnipotentPlaces_of_dimensionBound (hDU : T.UnipotentLiftDimensionBound) : LocalBoundUnipotentPlaces := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hu P hP
    ρb Rv ρ f hb hU hρ
  exact (dim_le_sq_sub_one_of_discr_charpoly_eq_zero hDU D K Ω ph h.dom (ell_ne ι' h.inj z₀) h.ok h.hL P (h.rd.iwahoriPlaces P.1 hP).2.2.1
    (fun s hs => hu P hP s hs) ρb Rv ρ f hU hρ).1

theorem localBoundVanishingDiscriminant_of_dimensionBound (hDU : T.UnipotentLiftDimensionBound) (hFR : T.FrobRc) : LocalBoundVanishingDiscriminant := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hu hd
    ρb Rv ρ f hb hU hρ
  have fr := hFR K w P₀ ϖ φ h.ov h.un h.fl h.rc
  exact (dim_le_sq_sub_one_of_discr_charpoly_eq_zero hDU D K Ω ph h.dom (ell_ne ι' h.inj z₀) h.ok h.hL ⟨P₀, h.pt⟩ (h.rd.iwahoriPlaces P₀ h.pu).2.2.1
    (fun s hs => hu ⟨P₀, h.pt⟩ h.pu s hs) ρb Rv ρ f hU hρ).2 φ⁻¹
    (by rw [inv_inv, h.hL]; exact fr.symm) hd (by rw [h.hL]; exact inv_mem h.fl)

end FramedDeformation.IwahoriLocalBound
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
set_option linter.unusedVariables false
namespace FramedDeformation.InfinitePlaceCount
open FramedDeformation.IwahoriSelfPatching FramedDeformation.ZAsSt2 FramedDeformation.LocalBoundStatements

theorem card_infinitePlace_eq_finrank₂ {F : Fld} (h : TR F) : Nat.card (InfinitePlace F) = Module.finrank ℚ F := by
  have : NumberField F := { to_finiteDimensional := h.1 }
  have : IsTotallyReal F := h.2
  rw [Nat.card_eq_fintype_card, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, IsTotallyReal.finrank]

theorem placeCount_holds : LocalDegreeSumBound := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hu
  refine ⟨card_infinitePlace_eq_finrank₂ h.ok.cm.tr, ?_⟩
  have hFL : D.F = kp D.L := by rw [h.hF, h.hL]
  have hreps : GreenbergWilesCohomology.Reps (kp D.L) D.T := hFL ▸ h.ok.reps
  have hs : ∀ P ∈ D.T, (l : Zb) ∈ P → PolarisedDeformation.Spl D.L P := by
    intro P hP hl
    have hmax := h.ok.reps.1 P hP
    rw [h.hL]
    refine h.rd.spl P hmax fun hoff => ?_
    exact hoff l h.rd.ell (Fact.out : l.Prime) hl
  have key := PolarisedDeformation.th2.degSum (l := l) h.ok.cm.fd hreps hs
  rw [← hFL, Finset.sum_filter] at key
  rw [Finset.sum_coe_sort D.T (fun P => if (l : Zb) ∈ P then PerfectRingCohomology.deg l D.L P else 0)]
  exact key

end FramedDeformation.InfinitePlaceCount
end
end
