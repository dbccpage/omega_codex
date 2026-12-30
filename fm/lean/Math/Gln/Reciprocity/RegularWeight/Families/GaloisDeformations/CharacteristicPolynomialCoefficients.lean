import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.LieAlgebraBasis
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.ChartFixedPoint
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace ChangeOfWeight.CharpolyCoeffCompatibility
open FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements FramedDeformation.FramedLiftTruncation
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {B : CompleteNoetherianLocalAlgebra E} {j : Pt B} {K : ℕ}

def nearIntegersSubring (E : Cf l) (E' : Cf l) (K : ℕ) : Subring (Trc E' (K + 1)) where
  carrier := {t | Gd E t}
  mul_mem' := fun ha hb => hasRepNearIntegers_mul ha hb
  one_mem' := hasRepNearIntegers_one
  add_mem' := fun ha hb => hasRepNearIntegers_add ha hb
  zero_mem' := hasRepNearIntegers_zero
  neg_mem' := fun ha => condition_neg ha

def thHom (H : IntegralPointHypotheses B j E') : nearIntegersSubring E E' K →+* B.R ⧸ maximalIdeal B.R ^ K where
  toFun t := th j K t.1
  map_one' := th_one H
  map_mul' a b := th_mul H a.2 b.2
  map_zero' := th_zero H
  map_add' a b := th_add H a.2 b.2

theorem th_charpoly (H : IntegralPointHypotheses B j E') {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι (Trc E' (K + 1)))
    (hN : GdM E N) (i : ℕ) :
    Gd E (N.charpoly.coeff i) ∧ th j K (N.charpoly.coeff i) = (N.map (th j K)).charpoly.coeff i := by
  let N' : Matrix ι ι (nearIntegersSubring E E' K) := Matrix.of fun a b => ⟨N a b, hN a b⟩
  have e1 : N = N'.map (nearIntegersSubring E E' K).subtype := by ext a b; rfl
  have e2 : N.map (th j K) = N'.map (thHom H) := by ext a b; rfl
  have c1 : N.charpoly.coeff i = ((N'.charpoly.coeff i : nearIntegersSubring E E' K) : Trc E' (K + 1)) := by
    rw [e1, Matrix.charpoly_map, Polynomial.coeff_map]; rfl
  refine ⟨?_, ?_⟩
  · rw [c1]; exact (N'.charpoly.coeff i).2
  · rw [e2, Matrix.charpoly_map, Polynomial.coeff_map, c1]; rfl

end ChangeOfWeight.CharpolyCoeffCompatibility
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace ChangeOfWeight.CharpolyCoeffCompatibility
open FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements FramedDeformation.FramedLiftTruncation

theorem map_charpoly_coeff_of_map_eq {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R) (N : Matrix ι ι A) (h : M.map f = N) (i : ℕ) :
    f (M.charpoly.coeff i) = N.charpoly.coeff i := by
  subst h; rw [Matrix.charpoly_map, Polynomial.coeff_map]

theorem coeff_lim {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
    {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q} (W : Raw D U ex Q) (γ : ℕ → G) (i : ℕ) :
    (W.pat.r γ).toBlocks₁₁.charpoly.coeff i = W.L fun n => (W.r n (γ n)).toBlocks₁₁.charpoly.coeff i := by
  let Mp : Matrix (Fin m) (Fin m) (∀ n, (W.Rn n).R) := Matrix.of fun a b n => W.r n (γ n) (Sum.inl a) (Sum.inl b)
  have h1 : (W.pat.r γ).toBlocks₁₁ = Mp.map (W.L : (∀ n, (W.Rn n).R) →+* W.R.R) := by ext a b; rfl
  have h2 : (fun n => (W.r n (γ n)).toBlocks₁₁.charpoly.coeff i) = Mp.charpoly.coeff i := by
    funext n
    have h3 : (W.r n (γ n)).toBlocks₁₁ = Mp.map (Pi.evalRingHom (fun n => (W.Rn n).R) n) := by ext a b; rfl
    rw [h3, Matrix.charpoly_map, Polynomial.coeff_map]; rfl
  rw [h1, h2]
  exact (congrArg (fun p => Polynomial.coeff p i)
    (Matrix.charpoly_map Mp (W.L : (∀ n, (W.Rn n).R) →+* W.R.R))).trans (Polynomial.coeff_map _ _)

theorem lvlY {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
    {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q} (W : Raw D U ex Q) (Dn : ℕ → Set G) (ε : ℝ) (η : Fin q → Fin k → Ql l)
    (x : (ℕ → G) → Ql l) (tc : (ℕ → G) → ℕ → Ql l) (E' : Cf l) (hE : E ≤ E') (y : Pt D.R₀) (B : CompleteNoetherianLocalAlgebra E)
    (j : Pt B) (hD : D.Ok) (hε : ε < 1) (hη : ∀ i b, ‖η i b‖ < 1) (hj : Function.Injective j)
    (hsurj : ∀ o : OE E', (∃ o₀ : OE E, ‖(o : Ql l) - o₀‖ < 1) → ∃ b, j b = o)
    (hx : ∀ K : ℕ, ∃ (r : ℕ → G → BlockMatrix₃ m (Trc E' K)) (η' : Fin q → Fin k → Trc E' K), (∀ i b, HasRepresentativeNear 0 (η' i b) (η i b)) ∧
      (∀ᶠ n in (U : Filter ℕ),
        IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => Ideal.Quotient.mk _ ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩) (r n) ∧
        Sm (Gal D.F) (r n) ∧ UnrO D.F D.T (Q n).P (r n) ∧ TaylorWilesRelation D.pol ex (Q n) (r n) η' ∧
        (∀ g ∈ Gal D.F, ∀ i j, HasRepresentativeNear ε (r n g i j) (D.R' g i j)) ∧
        ∀ v, ∀ g ∈ dgp D.F D.T D.c v, ∀ i j, HasRepresentativeNear 0 (r n g i j) (y (D.ρ v g i j))) ∧
      ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) →
        ∀ᶠ n in (U : Filter ℕ), HasRepresentativeNear 0 (r n (γ n)).toBlocks₁₁.trace (x γ) ∧
          ∀ i, HasRepresentativeNear 0 ((r n (γ n)).toBlocks₁₁.charpoly.coeff i) (tc γ i)) (K : ℕ) :
    ∃ ψK : W.R.R →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ K,
    (∀ v, (W.pat.α v).map ψK = 1) ∧
    (∀ i b, ∃ c, j c = η i b ∧ ψK (W.pat.η i b) = Ideal.Quotient.mk _ c) ∧
    (∀ v, ∀ g ∈ dgp D.F D.T D.c v, ∀ i i', ∃ c, j c = y (D.ρ v g i i') ∧
      ψK (W.pat.f (D.ρ v g i i')) = Ideal.Quotient.mk _ c) ∧
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i i' (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i i') s → ∀ δ > (0 : ℝ),
      ∃ c, ψK (W.pat.r γ i i') = Ideal.Quotient.mk _ c ∧ ‖j c - s‖ ≤ max ε δ) ∧
    ∀ γ, (∀ n, γ n ∈ Dn n) → IsSequenceInSubgroup (Gal D.L) γ → (∃ c, j c = x γ ∧
      ψK (W.pat.r γ).toBlocks₁₁.trace = Ideal.Quotient.mk _ c) ∧
      ∀ i, ∃ c, j c = tc γ i ∧ ψK ((W.pat.r γ).toBlocks₁₁.charpoly.coeff i) = Ideal.Quotient.mk _ c := by
  have H : IntegralPointHypotheses B j E' := ⟨hD.fd, hj, hsurj⟩
  have hK : K + 1 ≠ 0 := by omega
  obtain ⟨r, η', hη', hev, htr⟩ := hx (K + 1 + 1)
  let S : Set ℕ := {n | IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => Ideal.Quotient.mk _ ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩)
        (r n) ∧ Sm (Gal D.F) (r n) ∧ UnrO D.F D.T (Q n).P (r n) ∧ TaylorWilesRelation D.pol ex (Q n) (r n) η' ∧
        (∀ g ∈ Gal D.F, ∀ i j, HasRepresentativeNear ε (r n g i j) (D.R' g i j)) ∧
        ∀ v, ∀ g ∈ dgp D.F D.T D.c v, ∀ i j, HasRepresentativeNear 0 (r n g i j) (y (D.ρ v g i j))}
  have hS : S ∈ U := hev
  have ex1 : ∀ n (hn : n ∈ S), ∃ φ : (W.Rn n).R →ₐ[OE E] (MaximalIdealPowQuotient B (K + 1) hK).R,
      (∀ g ∈ Gal D.F, (W.r n g).map φ = (r n g).map (th j (K + 1))) ∧ (∀ v, (W.α n v).map φ = 1) ∧
      ∀ i b, φ (W.η n i b) = th j (K + 1) (η' i b) := fun n hn =>
    ((W.glb n).2 _ _ _ _ (isFramedLift_quotient_pow H hK hε hE hη hη' hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1
      fun i => W.mem n i)).exists
  choose φ hφ1 hφ2 hφ3 using ex1
  have : Finite (MaximalIdealPowQuotient B (K + 1) hK).R := PolarisedDeformation.ca2.fin_pow hD.fd B (K + 1)
  obtain ⟨ψ, hψ⟩ := exists_algHom_ultralimit W hD.fd (MaximalIdealPowQuotient B (K + 1) hK) S hS φ
  let fc : (B.R ⧸ maximalIdeal B.R ^ (K + 1)) →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ K :=
    Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right (Nat.le_succ K))
  have hfc : ∀ c : B.R, fc (Ideal.Quotient.mk _ c) = Ideal.Quotient.mk _ c := fun c => rfl
  refine ⟨fc.comp ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    ext i i'
    show fc (ψ (W.L fun n => W.α n v i i')) = (1 : BlockMatrix₃ m (B.R ⧸ maximalIdeal B.R ^ K)) i i'
    rw [hψ _ ((1 : BlockMatrix₃ m (MaximalIdealPowQuotient B (K + 1) hK).R) i i') (Filter.Eventually.of_forall fun n h => by
      have e := congrFun (congrFun (hφ2 n h v) i) i'
      rwa [Matrix.map_apply] at e)]
    by_cases e : i = i' <;> simp [Matrix.one_apply, e] <;> first | exact map_zero fc | exact map_one fc
  · intro i b
    obtain ⟨c, hc, hth, -⟩ := eta_max H (hη i b) (hη' i b)
    refine ⟨c, hc, ?_⟩
    show fc (ψ (W.L fun n => W.η n i b)) = _
    rw [hψ _ (th j (K + 1) (η' i b)) (Filter.Eventually.of_forall fun n h => hφ3 n h i b), hth]
    rfl
  · intro v g hg i i'
    have hg' := decompositionGroup_le_gal v hg
    obtain ⟨n0, hn0⟩ := Filter.nonempty_of_mem hS
    obtain ⟨c, hc, -⟩ := exists_preimage_of_hasRepresentativeNear_zero H (hasRepNearIntegers_of_near hε (hn0.2.2.2.2.1 g hg' i i')) (hn0.2.2.2.2.2 v g hg i i')
    refine ⟨c, hc, ?_⟩
    have ev : ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S,
        φ n h (W.π n (W.f₀ (D.ρ v g i i'))) = Ideal.Quotient.mk _ c := Filter.Eventually.of_forall fun n h => by
      have e := map_cls (φ n h) _ _ _ (W.cls n v g hg)
      rw [hφ2 n h v, Matrix.mul_one, Matrix.one_mul, hφ1 n h g hg'] at e
      have e2 := congrFun (congrFun e i) i'
      simp only [Matrix.map_apply, AlgHom.comp_apply] at e2
      obtain ⟨c', hc', hth⟩ := exists_preimage_of_hasRepresentativeNear_zero H (hasRepNearIntegers_of_near hε (h.2.2.2.2.1 g hg' i i')) (h.2.2.2.2.2 v g hg i i')
      rw [e2, hth, hj (hc'.trans hc.symm)]
    show fc (ψ (W.π₀ (W.f₀ (D.ρ v g i i')))) = _
    rw [W.hπ, hψ _ _ ev]
    rfl
  · intro γ hγ i i' s hs δ hδ
    obtain ⟨a, ha⟩ := fin_lim U (fun n => if h : n ∈ S then φ n h (W.r n (γ n) i i') else 0)
    have hψa : ψ (W.L fun n => W.r n (γ n) i i') = a :=
      hψ _ a (ha.mono fun n hn h => by rw [dif_pos h] at hn; exact hn)
    have hd : ∀ᶠ n in (U : Filter ℕ), ‖(D.R' (γ n) i i' : Ql l) - s‖ < δ :=
      (Metric.tendsto_nhds.1 hs δ hδ).mono fun n hn => by rwa [dist_eq_norm] at hn
    obtain ⟨n, h1, h2, h3⟩ := (ha.and (hd.and hS)).exists
    have h3' : n ∈ S := h3
    rw [dif_pos h3'] at h1
    obtain ⟨o, ho, hoε⟩ := h3'.2.2.2.2.1 (γ n) (hγ n) i i'
    obtain ⟨b, hb⟩ := hsurj o ⟨_, lt_of_le_of_lt hoε hε⟩
    refine ⟨b, ?_, ?_⟩
    · show fc (ψ (W.L fun n => W.r n (γ n) i i')) = _
      rw [hψa, ← h1]
      have e := congrFun (congrFun (hφ1 n h3' (γ n) (hγ n)) i) i'
      rw [Matrix.map_apply, Matrix.map_apply] at e
      rw [e, th_eq H ho hb]
      rfl
    · rw [hb]
      calc ‖(o : Ql l) - s‖ = ‖((o : Ql l) - D.R' (γ n) i i') + ((D.R' (γ n) i i' : Ql l) - s)‖ := by ring_nf
        _ ≤ _ := ultra _ _
        _ ≤ max ε δ := max_le_max hoε h2.le
  · intro γ hγD hγL
    have hγ : ∀ n, γ n ∈ Gal D.F := fun n => IntermediateField.fixingSubgroup_le hD.cm.le (hγL n)
    have et : (W.pat.r γ).toBlocks₁₁.trace = W.L fun n => (W.r n (γ n)).toBlocks₁₁.trace := by
      have e1 : (W.L fun n => (W.r n (γ n)).toBlocks₁₁.trace) =
          ∑ a, W.L (fun n => W.r n (γ n) (Sum.inl a) (Sum.inl a)) := by
        rw [← map_sum]
        congr 1
        ext n
        simp [Matrix.trace, Finset.sum_apply, Matrix.toBlocks₁₁]
      rw [e1]
      rfl
    have tr_eq : ∀ n (h : n ∈ S), φ n h (W.r n (γ n)).toBlocks₁₁.trace =
        th j (K + 1) (r n (γ n)).toBlocks₁₁.trace ∧ Gd E (r n (γ n)).toBlocks₁₁.trace := fun n h => by
      have hs := th_sum H (K := K + 1) Finset.univ (fun a => (r n (γ n)).toBlocks₁₁ a a)
        (fun a => hasRepNearIntegers_of_near hε (h.2.2.2.2.1 (γ n) (hγ n) _ _))
      refine ⟨?_, hs.1⟩
      simp only [Matrix.trace, Matrix.diag]
      rw [map_sum, hs.2]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e := congrFun (congrFun (hφ1 n h (γ n) (hγ n)) (Sum.inl a)) (Sum.inl a)
      exact e
    have cp_eq : ∀ i n (h : n ∈ S), φ n h ((W.r n (γ n)).toBlocks₁₁.charpoly.coeff i) =
        th j (K + 1) ((r n (γ n)).toBlocks₁₁.charpoly.coeff i) ∧
        Gd E ((r n (γ n)).toBlocks₁₁.charpoly.coeff i) := fun i n h => by
      have hN : GdM E (r n (γ n)).toBlocks₁₁ := fun a b => hasRepNearIntegers_of_near hε (h.2.2.2.2.1 (γ n) (hγ n) _ _)
      obtain ⟨hg, he⟩ := th_charpoly H _ hN i
      refine ⟨?_, hg⟩
      rw [he]
      exact map_charpoly_coeff_of_map_eq (A := B.R ⧸ maximalIdeal B.R ^ (K + 1)) (φ n h : (W.Rn n).R →+* (MaximalIdealPowQuotient B (K + 1) hK).R) _ _
        (congrArg Matrix.toBlocks₁₁ (hφ1 n h (γ n) (hγ n))) i
    refine ⟨?_, fun i => ?_⟩
    · obtain ⟨n0, h0, h0'⟩ := ((htr γ hγD).and hS).exists
      obtain ⟨c, hc, -⟩ := exists_preimage_of_hasRepresentativeNear_zero H (tr_eq n0 h0').2 h0.1
      refine ⟨c, hc, ?_⟩
      have ev : ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S,
          φ n h (W.r n (γ n)).toBlocks₁₁.trace = Ideal.Quotient.mk _ c := (htr γ hγD).mono fun n hn h => by
        obtain ⟨c', hc', hth⟩ := exists_preimage_of_hasRepresentativeNear_zero H (tr_eq n h).2 hn.1
        rw [(tr_eq n h).1, hth, hj (hc'.trans hc.symm)]
      show fc (ψ (W.pat.r γ).toBlocks₁₁.trace) = _
      rw [et, hψ _ _ ev]
      rfl
    · obtain ⟨n0, h0, h0'⟩ := ((htr γ hγD).and hS).exists
      obtain ⟨c, hc, -⟩ := exists_preimage_of_hasRepresentativeNear_zero H (cp_eq i n0 h0').2 (h0.2 i)
      refine ⟨c, hc, ?_⟩
      have ev : ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S,
          φ n h ((W.r n (γ n)).toBlocks₁₁.charpoly.coeff i) = Ideal.Quotient.mk _ c :=
        (htr γ hγD).mono fun n hn h => by
          obtain ⟨c', hc', hth⟩ := exists_preimage_of_hasRepresentativeNear_zero H (cp_eq i n h).2 (hn.2 i)
          rw [(cp_eq i n h).1, hth, hj (hc'.trans hc.symm)]
      show fc (ψ ((W.pat.r γ).toBlocks₁₁.charpoly.coeff i)) = _
      rw [coeff_lim W γ i, hψ _ _ ev]
      rfl

end ChangeOfWeight.CharpolyCoeffCompatibility
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace ChangeOfWeight
open FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements

theorem patchedRingHasGaloisPoints_holds : ChangeOfWeight.T.PatchedRingHasGaloisPoints := by
  intro l _ E m q k D U ex Q W hD J' Dn ε η x tc y hε hη hx
  have fd := hD.fd
  obtain ⟨E', hE, fd', -, hK⟩ := hx
  have hε0 : 0 ≤ ε := by
    obtain ⟨r, η', -, hev, -⟩ := hK 0
    obtain ⟨n, hn⟩ := hev.exists
    have i₀ : Fin m ⊕ Fin m := Sum.inl ⟨0, hD.pos⟩
    obtain ⟨o, -, ho⟩ := hn.2.2.2.2.1 1 (Subgroup.one_mem _) i₀ i₀
    exact (norm_nonneg _).trans ho
  obtain ⟨B, j, hj, hsurj⟩ := FramedDeformation.AuxiliaryRingExistence.bEx_holds l E E' fd fd' hE
  choose ψK h1 h2 h3 h4 h5 using CharpolyCoeffCompatibility.lvlY W Dn ε η x tc E' hE y B j hD hε hη hj hsurj hK
  obtain ⟨F, hF⟩ := FramedDeformation.UltrafilterLimit.limAlgW fd B (T := W.R.R) (hyperfilter ℕ) (fun K => K)
    (fun J => Filter.Eventually.filter_mono hyperfilter_le_cofinite
      (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop J))
    (fun _ => True) (Eventually.of_forall fun _ => trivial) (fun K _ => ψK K)
  have := B.complete
  have fix : ∀ t c₀, (∀ K, ψK K t = Ideal.Quotient.mk _ c₀) → F t = c₀ := fun t c₀ h =>
    haus_eq (I := maximalIdeal B.R) fun J => by
      obtain ⟨K, hK'⟩ := (hF t J).exists
      exact hK' trivial c₀ (h K)
  have fix2 : ∀ t z, (∀ K, ∃ c, j c = z ∧ ψK K t = Ideal.Quotient.mk _ c) → j (F t) = z := fun t z h => by
    obtain ⟨c₀, hc₀, -⟩ := h 0
    rw [fix t c₀ fun K => by obtain ⟨c, hc, e⟩ := h K; rw [e, hj (hc.trans hc₀.symm)], hc₀]
  refine ⟨j.comp F, fun v => ?_, fun i b => fix2 _ _ fun K => h2 K i b, ?_, ?_,
    fun γ hγ hL' => ⟨fix2 _ _ fun K => (h5 K γ hγ hL').1, fun i => fix2 _ _ fun K => (h5 K γ hγ hL').2 i⟩⟩
  · ext i i'
    show j (F (W.L fun n => W.α n v i i')) = (1 : BlockMatrix₃ m (Ql l)) i i'
    rw [fix _ ((1 : BlockMatrix₃ m B.R) i i') fun K => ?_]
    · rw [Matrix.one_apply, Matrix.one_apply, apply_ite j, map_one, map_zero]
    · have : ψK K (W.L fun n => W.α n v i i') = (1 : BlockMatrix₃ m (B.R ⧸ maximalIdeal B.R ^ K)) i i' :=
        congrFun (congrFun (h1 K v) i) i'
      rw [this, Matrix.one_apply, Matrix.one_apply, apply_ite (Ideal.Quotient.mk _), map_one, map_zero]
  · have e : (j.comp F).comp (W.π₀.comp W.f₀) = y := by
      obtain ⟨B2, j2, hj2, hy2, -⟩ := PolarisedDeformation.ca1.exists_injective_point_cnl fd (ι := Bool) (κ := Empty) (fun _ => D.R₀)
        (fun b => if b then (j.comp F).comp (W.π₀.comp W.f₀) else y) Empty.elim (fun i => i.elim)
      obtain ⟨u, hu⟩ := hy2 true
      obtain ⟨u', hu'⟩ := hy2 false
      simp only [if_true, Bool.false_eq_true, if_false] at hu hu'
      have := FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.loc_ext hD.locR u u' fun v g hg => by
        ext i i'
        apply hj2
        show (j2.comp u) _ = (j2.comp u') _
        rw [hu, hu']
        exact fix2 _ _ fun K => h3 K v g hg i i'
      rw [← hu, ← hu', this]
    exact e
  · intro γ hγ i i' s hs
    obtain ⟨c, hc1, hc0, hc⟩ := LocalLiftingRing.pt_pow B j
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (half_pos hδ) hc1
    obtain ⟨K, hK'⟩ := (hF (W.L fun n => W.r n (γ n) i i') J).exists
    obtain ⟨b, hb, hbs⟩ := h4 K γ hγ i i' s hs (δ / 2) (half_pos hδ)
    have hm := hK' trivial b hb
    have n1 := hc J _ hm
    rw [map_sub] at n1
    show ‖j (F (W.L fun n => W.r n (γ n) i i')) - s‖ ≤ ε + δ
    calc _ = ‖(j (F (W.L fun n => W.r n (γ n) i i')) - j b) + (j b - s)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖j (F (W.L fun n => W.r n (γ n) i i')) - j b‖ + ‖j b - s‖ := norm_add_le _ _
      _ ≤ δ / 2 + (ε + δ / 2) := add_le_add (n1.trans hJ.le) (hbs.trans (max_le (by linarith) (by linarith)))
      _ = ε + δ := by ring
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight

theorem fueHolds (hF : T.FullComponentCore) : T.FullComponentInFamily := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ c₀ hc a ε₀ hH s c' ξ hc' hξ B cB z₀ D₀ hK
  have : IsDomain B.R := hK.1
  obtain ⟨L₁, hwd, hsp⟩ := hH.frobeniusDensity₆ s c' ξ hc' hξ
  have hdp := hH.deep s c' ξ hc' hξ
  obtain ⟨Ω, ψ, ι, y₀, hΩ, hinj, hy₀ι, hy₀ψ, hψK, hιK, hdim, exists_place_above₆, hηΩ, -, hden⟩ :=
    hF l E m q k D₀ W.cY D U ex Q W.Z Dn B (TraceFromCharpoly.etaInComponentRing W B cB) (TraceFromCharpoly.traceFromCharpolyCoeff W B cB) z₀ (ξ.comp W.g') W.ϖ ε₀ c₀ hc a
      (TraceFromCharpoly.DensePointHeckeCompatibility W B cB) L₁ hH.dok hH.za hH.zc hH.free hH.patchedClosureApprox hwd hsp hH.ok.unif hH.εpos hH.εlt hH.gle hH.c₀F
      hH.c₀L hH.c₀sq hH.pol hH.lim hdp.1 hdp.2.1 hdp.2.2.1 hK.1 (TraceFromCharpoly.point_etaInComponentRing W hH hK) (TraceFromCharpoly.point_trace_eq_block_trace W hH hK)
      (TraceFromCharpoly.dens W hH hc' hξ hK)
  have := hΩ
  obtain ⟨v, w, hv1, hv2, hv3, hwg, hwf, hyw⟩ := TraceFromCharpoly.exists_compatible_extension W hH hξ hK Ω ψ ι y₀ hy₀ι hy₀ψ hψK hιK
  have hD : ∀ x : Ω.R, x ≠ 0 → ∃ y : Pt Ω, y x ≠ 0 ∧ TraceFromCharpoly.IsDensePoint W cB ψ ι y := fun x hx => by
    obtain ⟨y, ψw, g, h1, h2, h3, h4, h5, h6⟩ := hden x hx
    exact ⟨y, h1, ψw, g, h2, h3, h4, h5, h6⟩
  have hβ := TraceFromCharpoly.betaEq W hH hK y₀ hD hηΩ v w hv2 hv3 hwg hwf
  refine ⟨Ω, w, ι, hΩ, TraceFromCharpoly.lNonzero Ω y₀, hinj, hβ, ?_, TraceFromCharpoly.le_krullDim_quotient_ker_point W hH hK y₀ w hdim exists_place_above₆ hwg hyw hβ,
    TraceFromCharpoly.chartIdeal_le_ker_comp W hH hD v w hv1 hv2 hwf hβ⟩
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  rw [← hyw, AlgHom.comp_apply, hx, map_zero]

end ChangeOfWeight
end
end
