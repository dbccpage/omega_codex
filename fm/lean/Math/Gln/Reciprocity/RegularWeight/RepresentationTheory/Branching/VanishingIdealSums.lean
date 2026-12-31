import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.VanishingIdealSum
import Mathlib
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.InverseFrobeniusDensity
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
section
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
noncomputable section
namespace NonPolarizableAndCovers.J
namespace VanishingIdealSum
variable {p : ℕ} [Fact p.Prime]

def splitE (I : Type) (l : ℕ) : Fin (l + 1) × I ≃ I ⊕ (Fin l × I) where
  toFun k := Fin.cases (motive := fun _ => I ⊕ (Fin l × I)) (Sum.inl k.2) (fun j => Sum.inr (j, k.2)) k.1
  invFun := Sum.elim (fun i => (0, i)) (fun k => (k.1.succ, k.2))
  left_inv := by
    rintro ⟨k, i⟩
    refine Fin.cases ?_ (fun j => ?_) k <;> simp
  right_inv := by
    rintro (i | ⟨j, i⟩) <;> simp

theorem map_map_le {A B C F G : Type} [CommRing A] [CommRing B] [CommRing C] [FunLike F A B] [RingHomClass F A B]
    [FunLike G B C] [RingHomClass G B C] (f : F) (g : G) (I : Ideal A) (T : Ideal C) (h : ∀ a ∈ I, g (f a) ∈ T) :
    (I.map f).map g ≤ T :=
  Ideal.map_le_iff_le_comap.2 (Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.mem_comap.2 (Ideal.mem_comap.2 (h a ha)))

theorem mem_iSup_vanishingIdeal_map_rename {I J : Type} [Fintype J] (b : J → I → Ol p) : ∀ (l : ℕ) (Q : MvPolynomial (Fin l × I) (Ol p)),
    (∀ f : Fin l → J, MvPolynomial.eval (fun k => b (f k.1) k.2) Q = 0) →
    Q ∈ ⨆ i : Fin l, (WeightedShifting.BezoutPairVanishingKernel.vn b).map (rename fun k : I => (i, k))
  | 0, Q, h => by
    have hQ : Q = C (coeff 0 Q) := eq_C_of_isEmpty Q
    have h0 := h (fun k => k.elim0)
    rw [hQ, eval_C] at h0
    rw [hQ, h0, map_zero]
    exact Submodule.zero_mem _
  | l + 1, Q, h => by
    have hQ : Q = rename (splitE I l).symm (rename (splitE I l) Q) := by
      rw [rename_rename]; simp
    have h2 := WeightedShifting.BezoutPairVanishingKernel.pairVanishingIdealSum_holds p I (Fin l × I) J (Fin l → J) b (fun f k => b (f k.1) k.2) (rename (splitE I l) Q)
      (fun j f => by
        have e : (Sum.elim (b j) fun k => b (f k.1) k.2) ∘ (splitE I l) = fun k => b ((Fin.cons j f : Fin (l + 1) → J) k.1) k.2 := by
          funext ⟨k, i⟩
          refine Fin.cases ?_ (fun m => ?_) k <;> simp [splitE]
        rw [eval_rename, e]
        exact h _)
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h2
    rw [hQ, ← hxy, map_add]
    refine add_mem ?_ ?_
    · refine map_map_le _ _ _ _ (fun a ha => ?_) (Ideal.mem_map_of_mem _ hx)
      rw [rename_rename]
      exact Submodule.mem_iSup_of_mem (0 : Fin (l + 1)) (Ideal.mem_map_of_mem _ ha)
    · refine map_map_le _ _ _ _ (fun a ha => ?_) (Ideal.mem_map_of_mem _ hy)
      have ha' := mem_iSup_vanishingIdeal_map_rename b l a (fun f => (RingHom.mem_ker).1 (Ideal.mem_iInf.1 ha f))
      have hle : (⨆ i : Fin l, (WeightedShifting.BezoutPairVanishingKernel.vn b).map (rename fun k : I => (i, k))).map
          (rename ((splitE I l).symm ∘ Sum.inr)) ≤
          (⨆ i : Fin (l + 1), (WeightedShifting.BezoutPairVanishingKernel.vn b).map (rename fun k : I => (i, k))) :=
        Ideal.map_le_iff_le_comap.2 (iSup_le fun i => Ideal.map_le_iff_le_comap.1 (map_map_le _ _ _ _ fun v hv => by
          rw [rename_rename]
          exact Submodule.mem_iSup_of_mem i.succ (Ideal.mem_map_of_mem _ hv)))
      have := hle (Ideal.mem_map_of_mem _ ha')
      rwa [rename_rename]
end VanishingIdealSum
end NonPolarizableAndCovers.J
end
end
section
open scoped Topology
noncomputable section
namespace NonPolarizableAndCovers.J.CoordinateBasisBound
variable {𝕜 : Type} [NormedField 𝕜]

theorem coord_bound {J B : Type} [Fintype J] [Fintype B] (g : (J → 𝕜) →ₗ[𝕜] (B → 𝕜)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : J → 𝕜) (M : ℝ), 0 ≤ M → (∀ j, ‖v j‖ ≤ M) → ∀ l, ‖g v l‖ ≤ K * M := by
  classical
  refine ⟨∑ j, ∑ l, ‖g (fun i => if j = i then 1 else 0) l‖, by positivity, fun v M hM hv l => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ g v, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  calc ‖v j‖ * ‖g (fun i => if j = i then 1 else 0) l‖ ≤ M * ‖g (fun i => if j = i then 1 else 0) l‖ :=
        mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _)
    _ ≤ M * ∑ l', ‖g (fun i => if j = i then 1 else 0) l'‖ :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l' => ‖g (fun i => if j = i then 1 else 0) l'‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ l)) hM
    _ = _ := mul_comm _ _

theorem exists_basis {J : Type} [Fintype J] {X : Type} (vec : X → J → 𝕜) (S : Set X) :
    ∃ (B : Type) (_ : Fintype B) (e : B → X) (g : (J → 𝕜) →ₗ[𝕜] (B → 𝕜)), (∀ l, e l ∈ S) ∧
      (∀ v ∈ Submodule.span 𝕜 (vec '' S), Fintype.linearCombination 𝕜 (fun l => vec (e l)) (g v) = v) := by
  obtain ⟨b, hbS, hsp, hli⟩ := exists_linearIndependent 𝕜 (vec '' S)
  have fin : b.Finite := hli.setFinite
  let _ : Fintype b := fin.fintype
  have pre : ∀ l : b, ∃ x, x ∈ S ∧ vec x = l.1 := fun l => hbS l.2
  choose e he1 he2 using pre
  have hfe : (fun l : b => vec (e l)) = Subtype.val := funext fun l => he2 l
  let L := Fintype.linearCombination 𝕜 (fun l : b => vec (e l))
  have hker : L.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    have := Fintype.linearIndependent_iff.1 hli a (by
      rw [← ha]; simp only [L, Fintype.linearCombination_apply, hfe])
    exact funext this
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective L hker
  refine ⟨b, inferInstance, e, g, he1, fun v hv => ?_⟩
  have hr : v ∈ LinearMap.range L := by
    rw [Fintype.range_linearCombination, hfe, Subtype.range_coe, hsp]; exact hv
  obtain ⟨a, rfl⟩ := hr
  change L (g (L a)) = L a
  rw [← LinearMap.comp_apply g L, hg, LinearMap.id_apply]

theorem small_sum {ι : Type} [Fintype ι] (c f : ι → 𝕜) {η : ℝ} (hc : ∀ i, ‖c i‖ ≤ 1) (hf : ∀ i, ‖f i‖ ≤ η) :
    ‖∑ i, c i * f i‖ ≤ Fintype.card ι * η := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖c i * f i‖ ≤ ∑ _i : ι, η := Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          calc ‖c i‖ * ‖f i‖ ≤ 1 * ‖f i‖ := mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
            _ ≤ η := by rw [one_mul]; exact hf i
    _ = Fintype.card ι * η := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_close {X : Type} [TopologicalSpace X] {U D : Set X} (hU : IsOpen U) (hD : U ⊆ closure D)
    {J : Type} [Fintype J] (Φ : J → X → 𝕜) (ψ : X → 𝕜) (hΦ : ∀ j, ContinuousOn (Φ j) U) (hψ : ContinuousOn ψ U)
    (hb : ∀ x ∈ D ∩ U, ‖ψ x‖ ≤ 1) {δ : ℝ}
    (H : ∀ (κ : Type) [Fintype κ] (d : κ → X) (a : κ → 𝕜), (∀ k, d k ∈ D ∩ U) → (∀ k, ‖a k‖ ≤ 1) →
      (∀ j, ∑ k, a k * Φ j (d k) = 0) → ‖∑ k, a k * ψ (d k)‖ ≤ δ)
    {ι : Type} [Fintype ι] (x : ι → X) (c : ι → 𝕜) (hx : ∀ i, x i ∈ U) (hc : ∀ i, ‖c i‖ ≤ 1)
    (h0 : ∀ j, ∑ i, c i * Φ j (x i) = 0) : ‖∑ i, c i * ψ (x i)‖ ≤ δ := by
  classical
  let vec : X → J → 𝕜 := fun y j => Φ j y
  obtain ⟨B, _, e, g, heS, hg⟩ := exists_basis vec (D ∩ U)
  obtain ⟨K, hK0, hK⟩ := coord_bound g
  have approx : ∀ η : ℝ, 0 < η → ∀ i, ∃ y, y ∈ D ∩ U ∧ (∀ j, ‖Φ j y - Φ j (x i)‖ ≤ η) ∧ ‖ψ y - ψ (x i)‖ ≤ η := by
    intro η hη i
    have hn : U ∈ 𝓝 (x i) := hU.mem_nhds (hx i)
    have ev1 : ∀ᶠ y in 𝓝 (x i), ∀ j, ‖Φ j y - Φ j (x i)‖ ≤ η := by
      rw [Filter.eventually_all]
      intro j
      exact (((hΦ j).continuousAt hn).eventually (Metric.closedBall_mem_nhds (Φ j (x i)) hη)).mono
        fun y hy => by rwa [dist_eq_norm] at hy
    have ev2 : ∀ᶠ y in 𝓝 (x i), ‖ψ y - ψ (x i)‖ ≤ η :=
      ((hψ.continuousAt hn).eventually (Metric.closedBall_mem_nhds (ψ (x i)) hη)).mono
        fun y hy => by rwa [dist_eq_norm] at hy
    have fr : ∃ᶠ y in 𝓝 (x i), y ∈ D := mem_closure_iff_frequently.1 (hD (hx i))
    obtain ⟨y, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((ev1.and ev2).and hn).and_frequently fr).exists
    exact ⟨y, ⟨h4, h3⟩, h1, h2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set m : ℝ := (Fintype.card B : ℝ) with hm
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  set η : ℝ := min (1 / (K * n + 1)) (ε / (n + m * K * n + 1)) with hηd
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η * (K * n + 1) ≤ 1 := by
    have := min_le_left (1 / (K * n + 1)) (ε / (n + m * K * n + 1))
    rw [← hηd] at this
    calc η * (K * n + 1) ≤ 1 / (K * n + 1) * (K * n + 1) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 := by field_simp
  have hη2 : η * (n + m * K * n + 1) ≤ ε := by
    have := min_le_right (1 / (K * n + 1)) (ε / (n + m * K * n + 1))
    rw [← hηd] at this
    calc η * (n + m * K * n + 1) ≤ ε / (n + m * K * n + 1) * (n + m * K * n + 1) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε := by field_simp
  choose y hyDU hyΦ hyψ using approx η hη
  let v : J → 𝕜 := fun j => ∑ i, c i * Φ j (y i)
  have hv_span : v ∈ Submodule.span 𝕜 (vec '' (D ∩ U)) := by
    have : v = ∑ i, c i • vec (y i) := by
      ext j; simp [v, vec, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y i, hyDU i, rfl⟩)
  have hv_small : ∀ j, ‖v j‖ ≤ n * η := by
    intro j
    have : v j = ∑ i, c i * (Φ j (y i) - Φ j (x i)) := by
      simp only [v, mul_sub, Finset.sum_sub_distrib, h0 j, sub_zero]
    rw [this]
    exact small_sum _ _ hc fun i => hyΦ i j
  let a := g v
  have ha : ∀ l, ‖a l‖ ≤ K * (n * η) := fun l => hK v _ (by positivity) hv_small l
  have ha1 : ∀ l, ‖a l‖ ≤ 1 := fun l => (ha l).trans (by nlinarith)
  have hLa : ∀ j, ∑ l, a l * Φ j (e l) = v j := by
    intro j
    have := congrFun (hg v hv_span) j
    simpa [Fintype.linearCombination_apply, Finset.sum_apply, vec, a] using this
  have keyBound := H (ι ⊕ B) (Sum.elim y e) (Sum.elim c fun l => -a l) (by rintro (i | l); exacts [hyDU i, heS l])
    (by rintro (i | l); exacts [hc i, by simpa using ha1 l]) (by
      intro j
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, hLa]
      simp only [v]; exact add_neg_cancel _)
  have eq : ∑ i, c i * ψ (x i) = (∑ k : ι ⊕ B, Sum.elim c (fun l => -a l) k * ψ (Sum.elim y e k)) -
      ∑ i, c i * (ψ (y i) - ψ (x i)) + ∑ l, a l * ψ (e l) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  have b2 : ‖∑ i, c i * (ψ (y i) - ψ (x i))‖ ≤ n * η := small_sum _ _ hc hyψ
  have b3 : ‖∑ l, a l * ψ (e l)‖ ≤ m * (K * (n * η)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l, ‖a l * ψ (e l)‖ ≤ ∑ _l : B, K * (n * η) := Finset.sum_le_sum fun l _ => by
          rw [norm_mul]
          calc ‖a l‖ * ‖ψ (e l)‖ ≤ K * (n * η) * 1 :=
                mul_le_mul (ha l) (hb _ (heS l)) (norm_nonneg _) (by positivity)
            _ = K * (n * η) := mul_one _
      _ = m * (K * (n * η)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [eq]
  calc ‖_ - _ + _‖ ≤ ‖(∑ k : ι ⊕ B, Sum.elim c (fun l => -a l) k * ψ (Sum.elim y e k))‖ +
        ‖∑ i, c i * (ψ (y i) - ψ (x i))‖ + ‖∑ l, a l * ψ (e l)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ δ + n * η + m * (K * (n * η)) := add_le_add (add_le_add keyBound b2) b3
    _ ≤ δ + ε := by nlinarith

end NonPolarizableAndCovers.J.CoordinateBasisBound
end
end
section
open scoped NumberField Matrix
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.OpenCosetBound
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem mem_Ol_iff_norm_le (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

theorem norm_le (x : Ol p) : ‖(x : Ql p)‖ ≤ 1 := (mem_Ol_iff_norm_le _).1 x.2

theorem tr_le {N : ℕ} (r : Rep N (Ol p)) (g : G) : ‖(gen r g).val.trace‖ ≤ 1 := by
  have : (gen r g).val.trace = (((r g).val.trace : Ol p) : Ql p) := by
    rw [Matrix.trace, Matrix.trace]
    change ∑ i, ((r g).val i i : Ql p) = _
    push_cast; rfl
  rw [this]; exact norm_le _

theorem gal_le {K : Fld} (h : F ≤ K) : Gal K ≤ Gal F := IntermediateField.fixingSubgroup_antitone h

theorem coset_eq {K : Fld} (χ : G →* (Ol p)ˣ) (hK : ∀ g ∈ Gal F, g ∈ Gal K ↔ χ g = 1) (hFK : F ≤ K) {y : G}
    (hy : y ∈ Gal F) : {g | g ∈ Gal F ∧ χ g = χ y} = (fun g => y⁻¹ * g) ⁻¹' (Gal K : Set G) := by
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
  constructor
  · rintro ⟨hg, he⟩
    refine (hK _ (mul_mem (inv_mem hy) hg)).2 ?_
    rw [map_mul, map_inv, he, inv_mul_cancel]
  · intro h
    have h1 : y⁻¹ * g ∈ Gal F := gal_le hFK h
    have hg : g ∈ Gal F := by simpa using mul_mem hy h1
    refine ⟨hg, ?_⟩
    have := (hK _ h1).1 h
    rw [map_mul, map_inv] at this
    exact (inv_mul_eq_one.1 this).symm

theorem coset_open {K : Fld} (fK : FiniteDimensional ℚ K) (χ : G →* (Ol p)ˣ) (hK : ∀ g ∈ Gal F, g ∈ Gal K ↔ χ g = 1)
    (hFK : F ≤ K) {y : G} (hy : y ∈ Gal F) : IsOpen {g | g ∈ Gal F ∧ χ g = χ y} := by
  rw [coset_eq χ hK hFK hy]
  exact (IntermediateField.fixingSubgroup_isOpen K).preimage (continuous_const_mul _)

theorem keyBound {S : Finset (Pl F)} (E : NonPolarizableAndCovers.J.Eta p S) (χ : G →* (Ol p)ˣ) {K : Fld} (fK : FiniteDimensional ℚ K)
    (hK : ∀ g ∈ Gal F, g ∈ Gal K ↔ χ g = 1) (hFK : F ≤ K) (hsq : ∀ g, χ g ^ 2 = 1 → χ g = 1)
    (hχv : ∀ w ∉ S, ∀ (v : UnitarySimilitudeShimura.Over F w) φ, IsFrob F v.P φ → (χ φ⁻¹ : Ol p) = E.v w)
    {N : ℕ} (r : Rep N (Ol p)) (hr : IsRep (Gal F) r)
    {J : Type} [Fintype J] (z : J → E.W → Ol p) (Φ : J → G → Ql p)
    (hΦc : ∀ j (c0 : (Ol p)ˣ), ContinuousOn (Φ j) {g | g ∈ Gal F ∧ χ g = c0})
    (ev : E.W → Ql p) (Sx : Finset (Pl F))
    (hΦz : ∀ j (w : E.W), w.1.1 ∉ Sx → ∀ (v : UnitarySimilitudeShimura.Over F w.1.1) φ, IsFrob F v.P φ → Φ j φ⁻¹ = z j w)
    (hev : ∀ w : E.W, w.1.1 ∉ Sx → ∀ (v : UnitarySimilitudeShimura.Over F w.1.1) φ, IsFrob F v.P φ → (gen r φ⁻¹).val.trace = ev w)
    {δ : ℝ} (hsmall : ∀ t ∈ NonPolarizableAndCovers.J.familyVanishingIdeal z, ‖aeval ev t‖ ≤ δ)
    {κ : Type} [Fintype κ] (x : κ → G) (c : κ → Ql p) (hc : ∀ i, ‖c i‖ ≤ 1) {y : G} (hy : y ∈ Gal F)
    (hχy : χ y ≠ 1) (hx : ∀ i, x i ∈ Gal K) (h0 : ∀ j, ∑ i, c i * Φ j (y * x i) = 0) :
    ‖∑ i, c i * (gen r (y * x i)).val.trace‖ ≤ δ := by
  classical
  set U : Set G := {g | g ∈ Gal F ∧ χ g = χ y} with hU
  have hUo : IsOpen U := coset_open fK χ hK hFK hy
  have hUF : U ⊆ Gal F := fun g hg => hg.1
  set D : Set G := FramedDeformation.CrystallineBox.InverseFrobeniusTraces.FrS F ((Sx ∪ S : Finset (Pl F)) : Set (Pl F)) with hDd
  have hD : U ⊆ closure D := hUF.trans (FramedDeformation.CrystallineBox.InverseFrobeniusTraces.gal_subset_closure_inverseFrobenii (Finset.finite_toSet _))
  have hψ : ContinuousOn (fun g => (gen r g).val.trace) U :=
    ((continuous_id.matrix_trace).comp_continuousOn hr.2).mono hUF
  refine CoordinateBasisBound.rel_close hUo hD Φ (fun g => (gen r g).val.trace) (fun j => hΦc j (χ y)) hψ
    (fun g _ => tr_le r g) ?_ (fun i => y * x i) c (fun i => ⟨mul_mem hy (gal_le hFK (hx i)), by
      rw [map_mul, (hK _ (gal_le hFK (hx i))).1 (hx i), mul_one]⟩) hc h0
  intro ι _ d a hd ha hrel
  have pts : ∀ k, ∃ (w : E.W) (v : UnitarySimilitudeShimura.Over F w.1.1) (φ : G), w.1.1 ∉ Sx ∧ IsFrob F v.P φ ∧ d k = φ⁻¹ := by
    intro k
    obtain ⟨⟨u, v, φ, ⟨hu, hs⟩, hφ, he⟩, hdU⟩ := hd k
    have hu' : u ∉ Sx ∪ S := fun h => hu (Finset.mem_coe.2 h)
    rw [Finset.mem_union, not_or] at hu'
    have hv : E.v u = χ (d k) := by rw [he, ← hχv u hu'.2 v φ hφ]
    have hsq' : E.v u ^ 2 ≠ 1 := by
      rw [hv, hdU.2]
      intro h
      apply hχy
      exact hsq y (Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one]))
    exact ⟨⟨⟨u, hu'.2, hs⟩, hsq'⟩, v, φ, hu'.1, hφ, he⟩
  choose w v φ hw hφ he using pts
  have ha' : ∀ k, a k ∈ Ol p := fun k => (mem_Ol_iff_norm_le _).2 (ha k)
  let t : MvPolynomial E.W (Ol p) := ∑ k, C (⟨a k, ha' k⟩ : Ol p) * X (w k)
  have ht : t ∈ NonPolarizableAndCovers.J.familyVanishingIdeal z := by
    simp only [NonPolarizableAndCovers.J.familyVanishingIdeal, Ideal.mem_iInf, RingHom.mem_ker]
    intro j
    apply Subtype.val_injective
    have := hrel j
    simp only [t, map_sum, map_mul, eval_C, eval_X]
    push_cast
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he k, hΦz j (w k) (hw k) (v k) (φ k) (hφ k)]
  have := hsmall t ht
  have e : aeval ev t = ∑ k, a k * (gen r (d k)).val.trace := by
    simp only [t, map_sum, map_mul, aeval_C, aeval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he k, hev (w k) (hw k) (v k) (φ k) (hφ k)]
    rfl
  rwa [e] at this

end NonPolarizableAndCovers.J.OpenCosetBound
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS tv tu qu siegelSatake tw)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace NonPolarizableAndCovers.J
namespace RootOfUnityAveraging
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}

theorem v_conjugatePlace (E : Eta p S) (w : Pl F) : E.v (cP w) = E.v w := by
  have h : Ideal.absNorm (cP w).asIdeal = Ideal.absNorm w.asIdeal := by
    have := UnitaryLift.residueCard_conjPlace₅ w
    unfold SymplecticTransfer.qv at this
    exact_mod_cast this
  simp only [Eta.v, h]

theorem v_pow (E : Eta p S) (w : Pl F) (hw : w ∉ S) : E.v w ^ E.l = 1 := by
  have hq : (E.q₀ : 𝓞 F) ∉ w.asIdeal := fun h => hw (E.mem h)
  have hd := WeightedShifting.ResidueCardCoefficient.not_dvd E.prime w hq
  refine E.pow _ ?_
  rwa [Ne, ZMod.natCast_eq_zero_iff]

theorem characterTwist_traceVariable (E : Eta p S) (n i : ℕ) (w : Pl F) (k : ℕ) (s : Bool) :
    twE E n i (tv p n S w k s) = C (E.v w ^ (if s then i * k else (E.l - 1) * i * k)) * tv p n S w k s := by
  by_cases h0 : k = 0
  · subst h0; simp [tv]
  by_cases h1 : w ∉ S ∧ cP w ≠ w ∧ k ≤ n
  · rw [show tv p n S w k s = X (⟨w, h1.1, h1.2.1⟩, ⟨k, by omega⟩, s) from by simp [tv, h0, h1]]
    simp only [twE, aeval_X]
  · rw [WeightedShifting.HeckeProductSums.tv_eq_zero p n S w k s h0 h1]; simp

theorem sum_sum_ite_add_eq_one {R : Type} [AddCommMonoid R] (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (f : ℕ → ℕ → R) :
    ∑ i ∈ Finset.range (A + 1), ∑ j ∈ Finset.range (B + 1), (if i + j = 1 then f i j else 0) = f 1 0 + f 0 1 := by
  obtain ⟨A, rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  simp only [Finset.sum_range_succ']
  have h1 : ∀ i j : ℕ, i + 1 + 1 + j ≠ 1 := fun i j => by omega
  have h2 : ∀ j : ℕ, 1 + (j + 1) ≠ 1 := fun j => by omega
  have h3 : ∀ j : ℕ, 0 + (j + 1 + 1) ≠ 1 := fun j => by omega
  simp [h2, h3, add_comm]
  rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => if_neg (by omega)]
  simp

theorem twE_satU (E : Eta p S) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (n : ℕ) (hn : 0 < n) (u : ℤ) (i : ℕ) (w : Pl F)
    (hw : w ∉ S ∧ cP w ≠ w) :
    twE E n i (siegelSatake p n S u (tu p (2 * n) S w 1)) =
      C (E.v w ^ i * (qu p w : Ol p) ^ n * ((qu p w ^ u : (Ol p)ˣ) : Ol p)) * tv p n S w 1 true +
      C (E.v w ^ ((E.l - 1) * i) * ((qu p w ^ (-u) : (Ol p)ˣ) : Ol p)) * tv p n S (cP w) 1 false := by
  rw [WeightedShifting.HeckeProductSums.siegelSatake_tu p n S u w hw 1 (by omega), sum_sum_ite_add_eq_one n n hn hn]
  have t0 : ∀ (v : Pl F) (s : Bool), tv p n S v 0 s = 1 := fun _ _ => by simp [tv]
  simp only [t0, mul_one, one_mul, Nat.sub_zero, zero_mul, pow_zero, map_one, map_add, map_mul, MvPolynomial.algHom_C,
    WeightedShifting.HeckeProductSums.twist_heckeVariable₅, characterTwist_traceVariable, v_conjugatePlace, WeightedShifting.HeckeProductSums.residueCardUnit_conj, if_true, if_false, Bool.false_eq_true, Nat.cast_one, mul_one,
    AlgHom.commutes, MvPolynomial.algebraMap_eq]
  ring

theorem geo_zero {R : Type} [CommRing R] [IsDomain R] (η : R) (l : ℕ) (hl : η ^ l = 1) (h2 : η ^ 2 ≠ 1) :
    ∑ i : Fin l, η ^ ((l - 1) * (i : ℕ)) * η ^ ((l - 1) * (i : ℕ)) = 0 := by
  rcases l with _ | m
  · simp
  set ζ := η ^ (2 * m) with hζ
  have e : ∀ i : Fin (m + 1), η ^ ((m + 1 - 1) * (i : ℕ)) * η ^ ((m + 1 - 1) * (i : ℕ)) = ζ ^ (i : ℕ) := by
    intro i; rw [← pow_add, hζ, ← pow_mul]; congr 1; simp; ring
  rw [Finset.sum_congr rfl fun i _ => e i, Fin.sum_univ_eq_sum_range (fun i => ζ ^ i)]
  have hz : ζ ^ (m + 1) = 1 := by rw [hζ, ← pow_mul, show 2 * m * (m + 1) = (m + 1) * (2 * m) by ring, pow_mul, hl, one_pow]
  have hz1 : ζ ≠ 1 := by
    intro h; apply h2
    have : ζ * η ^ 2 = 1 := by rw [hζ, ← pow_add, show 2 * m + 2 = (m + 1) * 2 by ring, pow_mul, hl, one_pow]
    rwa [h, one_mul] at this
  have hg := geom_sum_mul ζ (m + 1)
  rw [hz, sub_self] at hg
  exact (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 hz1)

theorem avg (E : Eta p S) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (n : ℕ) (hn : 0 < n) (u : ℤ) (w : Pl F)
    (hw : w ∉ S ∧ cP w ≠ w) (h2 : E.v w ^ 2 ≠ 1) :
    ∑ i : Fin E.l, C (E.v w ^ ((E.l - 1) * (i : ℕ))) * twE E n i (siegelSatake p n S u (tu p (2 * n) S w 1)) =
      C ((E.l : Ol p) * (qu p w : Ol p) ^ n * ((qu p w ^ u : (Ol p)ˣ) : Ol p)) * tv p n S w 1 true := by
  simp_rw [twE_satU E hS n hn u _ w hw]
  have hl : E.v w ^ E.l = 1 := v_pow E w hw.1
  have e : ∀ i : Fin E.l, C (E.v w ^ ((E.l - 1) * (i : ℕ))) *
      (C (E.v w ^ (i : ℕ) * (qu p w : Ol p) ^ n * ((qu p w ^ u : (Ol p)ˣ) : Ol p)) * tv p n S w 1 true +
        C (E.v w ^ ((E.l - 1) * (i : ℕ)) * ((qu p w ^ (-u) : (Ol p)ˣ) : Ol p)) * tv p n S (cP w) 1 false) =
      C ((E.v w ^ ((E.l - 1) * (i : ℕ)) * E.v w ^ (i : ℕ)) * ((qu p w : Ol p) ^ n * ((qu p w ^ u : (Ol p)ˣ) : Ol p))) *
          tv p n S w 1 true +
        C ((E.v w ^ ((E.l - 1) * (i : ℕ)) * E.v w ^ ((E.l - 1) * (i : ℕ))) * ((qu p w ^ (-u) : (Ol p)ˣ) : Ol p)) *
          tv p n S (cP w) 1 false := by
    intro i; simp only [C_mul]; ring
  have k1 : ∀ i : Fin E.l, E.v w ^ ((E.l - 1) * (i : ℕ)) * E.v w ^ (i : ℕ) = 1 := by
    intro i
    have hp := E.pos
    have ar : ∀ L k : ℕ, 0 < L → (L - 1) * k + k = L * k := by
      intro L k hL
      obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
      simp; ring
    rw [← pow_add, ar _ _ hp, pow_mul, hl, one_pow]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum,
    ← map_sum, ← Finset.sum_mul, ← Finset.sum_mul, geo_zero _ _ hl h2, zero_mul, map_zero, zero_mul, add_zero,
    Finset.sum_congr rfl fun i _ => k1 i]
  simp [mul_assoc]
end RootOfUnityAveraging
end NonPolarizableAndCovers.J
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS LeviHeckeRing tv tu qu siegelSatake parabolicSatake)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace NonPolarizableAndCovers.J
namespace VanishingIdealFirstInclusion
open VanishingIdealSum RootOfUnityAveraging
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}

theorem eval_aeval' {σ τ R : Type} [CommRing R] (g : σ → MvPolynomial τ R) (x : τ → R) (t : MvPolynomial σ R) :
    MvPolynomial.eval x (aeval g t) = MvPolynomial.eval (fun s => MvPolynomial.eval x (g s)) t := by
  induction t using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | mul_X a s ha => simp only [map_mul, ha, aeval_X, eval_X]

def primeUnit₆ (E : Eta p S) : (Ol p)ˣ :=
  (TameTaylorWilesSystems.A2.isUnit_natCast_of_not_dvd₂ (l := p) (N := E.l) fun h => (Nat.Prime.coprime_iff_not_dvd (Fact.out)).1 E.cop.symm h).unit

theorem primeUnit_val₂ (E : Eta p S) : ((primeUnit₆ E : (Ol p)ˣ) : Ol p) = (E.l : Ol p) := rfl

def kw (E : Eta p S) {n : ℕ} (hn : 0 < n) (w : E.W) : UnitaryTraceFormula.Ix (2 * n) S := (w.1, ⟨1, by omega⟩)

def cw (E : Eta p S) (n : ℕ) (u : ℤ) (w : Pl F) : Ol p := (((primeUnit₆ E)⁻¹ * qu p w ^ (-((n : ℤ) + u)) : (Ol p)ˣ) : Ol p)

def virtualTrace (E : Eta p S) {n : ℕ} (hn : 0 < n) (u : ℤ) {J : Type} (b : J → UnitaryTraceFormula.Ix (2 * n) S → Ol p) (f : Fin E.l → J)
    (w : E.W) : Ol p :=
  cw E n u w.1.1 * ∑ i : Fin E.l, E.v w.1.1 ^ ((E.l - 1) * (i : ℕ)) * b (f i) (kw E hn w)

def phi (E : Eta p S) {n : ℕ} (hn : 0 < n) (u : ℤ) :
    MvPolynomial E.W (Ol p) →ₐ[Ol p] MvPolynomial (Fin E.l × UnitaryTraceFormula.Ix (2 * n) S) (Ol p) :=
  aeval fun w => C (cw E n u w.1.1) * ∑ i : Fin E.l, C (E.v w.1.1 ^ ((E.l - 1) * (i : ℕ))) * X (i, kw E hn w)

def psi (E : Eta p S) (n : ℕ) (u : ℤ) : MvPolynomial (Fin E.l × UnitaryTraceFormula.Ix (2 * n) S) (Ol p) →ₐ[Ol p] HeckeRingGLAwayS p n S :=
  aeval fun k => twE E n k.1 (siegelSatake p n S u (X k.2))

theorem unit_id (L Q : (Ol p)ˣ) (n : ℕ) (u : ℤ) :
    (((L⁻¹ * Q ^ (-((n : ℤ) + u)) : (Ol p)ˣ) : Ol p) * ((L : Ol p) * (Q : Ol p) ^ n * ((Q ^ u : (Ol p)ˣ) : Ol p))) = 1 := by
  have h : (L⁻¹ * Q ^ (-((n : ℤ) + u))) * (L * Q ^ n * Q ^ u) = 1 := by
    calc (L⁻¹ * Q ^ (-((n : ℤ) + u))) * (L * Q ^ n * Q ^ u)
        = (L⁻¹ * L) * (Q ^ (-((n : ℤ) + u)) * Q ^ (n : ℤ) * Q ^ u) := by
          rw [zpow_natCast]; simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = 1 := by
          rw [inv_mul_cancel, one_mul, ← zpow_add, ← zpow_add, show -((n : ℤ) + u) + n + u = 0 by ring, zpow_zero]
  have := congrArg (fun v : (Ol p)ˣ => (v : Ol p)) h
  simpa [Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc] using this

theorem psi_phi (E : Eta p S) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) {n : ℕ} (hn : 0 < n) (u : ℤ) :
    (psi E n u).comp (phi E hn u) = incV E n := by
  refine MvPolynomial.algHom_ext fun w => ?_
  have hw : w.1.1 ∉ S ∧ cP w.1.1 ≠ w.1.1 := ⟨w.1.2.1, w.1.2.2⟩
  have hX : (X (kw E hn w) : HeckeRingUnitaryAwayS p (2 * n) S) = tu p (2 * n) S w.1.1 1 := by
    simp [tu, kw, hw, show 1 ≤ 2 * n by omega]
  have e : psi E n u (phi E hn u (X w)) =
      C (cw E n u w.1.1) * ∑ i : Fin E.l, C (E.v w.1.1 ^ ((E.l - 1) * (i : ℕ))) *
        twE E n i (siegelSatake p n S u (tu p (2 * n) S w.1.1 1)) := by
    simp [phi, psi, map_sum, hX]
  rw [AlgHom.comp_apply, e, avg E hS n hn u w.1.1 hw w.2, ← mul_assoc, ← C_mul, cw, ← primeUnit_val₂, unit_id]
  simp [incV]

theorem incV_mem_iSup_map_twE (E : Eta p S) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) {n : ℕ} (hn : 0 < n) (u : ℤ) {J : Type} [Fintype J]
    (b : J → UnitaryTraceFormula.Ix (2 * n) S → Ol p) (t : MvPolynomial E.W (Ol p))
    (ht : ∀ f : Fin E.l → J, MvPolynomial.eval (virtualTrace E hn u b f) t = 0) :
    incV E n t ∈ ⨆ i ∈ Finset.range E.l, ((WeightedShifting.BezoutPairVanishingKernel.vn b).map (siegelSatake p n S u)).map (twE E n i) := by
  have key : ∀ f : Fin E.l → J, MvPolynomial.eval (fun k : Fin E.l × UnitaryTraceFormula.Ix (2 * n) S => b (f k.1) k.2)
      (phi E hn u t) = 0 := by
    intro f
    rw [phi, eval_aeval', ← ht f]
    refine congrArg (fun y => MvPolynomial.eval y t) (funext fun w => ?_)
    simp only [map_mul, map_sum, eval_C, eval_X, virtualTrace]
  have hΦ := mem_iSup_vanishingIdeal_map_rename (p := p) (I := UnitaryTraceFormula.Ix (2 * n) S) (J := J) b E.l (phi E hn u t) key
  have hle : (⨆ i : Fin E.l, (WeightedShifting.BezoutPairVanishingKernel.vn b).map (rename fun k : UnitaryTraceFormula.Ix (2 * n) S => (i, k))).map (psi E n u) ≤
      ⨆ i ∈ Finset.range E.l, ((WeightedShifting.BezoutPairVanishingKernel.vn b).map (siegelSatake p n S u)).map (twE E n i) :=
    Ideal.map_le_iff_le_comap.2 (iSup_le fun i => Ideal.map_le_iff_le_comap.1 (map_map_le _ _ _ _ fun a ha => by
      have e : (psi E n u).comp (rename fun k : UnitaryTraceFormula.Ix (2 * n) S => (i, k)) = (twE E n i).comp (siegelSatake p n S u) :=
        MvPolynomial.algHom_ext fun k => by simp [psi]
      have e2 := congrArg (fun g => g a) e
      simp only [AlgHom.comp_apply] at e2
      rw [e2]
      exact Submodule.mem_iSup_of_mem (i : ℕ) (Submodule.mem_iSup_of_mem (Finset.mem_range.2 i.2)
        (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha)))))
  have := hle (Ideal.mem_map_of_mem (psi E n u) hΦ)
  rwa [← AlgHom.comp_apply, psi_phi E hS hn u] at this
end VanishingIdealFirstInclusion
end NonPolarizableAndCovers.J
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS LeviHeckeRing tv tu qu siegelSatake parabolicSatake)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace NonPolarizableAndCovers.J
namespace VanishingIdealSecondInclusion
open VanishingIdealSum RootOfUnityAveraging VanishingIdealFirstInclusion
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}

def zs (E : Eta p S) (c : ℕ) {J₁ J₂ : Type} (z₁ : J₁ → E.W → Ol p) (z₂ : J₂ → E.W → Ol p) : J₁ × J₂ → E.W → Ol p :=
  fun jk w => (qu p w.1.1 : Ol p) ^ c * z₁ jk.1 w + z₂ jk.2 w

def satakeSumSubstitution (E : Eta p S) (c : ℕ) : MvPolynomial E.W (Ol p) →ₐ[Ol p] MvPolynomial (E.W ⊕ E.W) (Ol p) :=
  aeval fun w => C ((qu p w.1.1 : Ol p) ^ c) * X (Sum.inl w) + X (Sum.inr w)

def blockInclusionSubstitution (E : Eta p S) (b c : ℕ) : MvPolynomial (E.W ⊕ E.W) (Ol p) →ₐ[Ol p] LeviHeckeRing p b c S :=
  aeval (Sum.elim (fun w => rename Sum.inl (incV E b (X w))) fun w => rename Sum.inr (incV E c (X w)))

theorem blockInclusion_comp_satakeSumSubstitution (E : Eta p S) {b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    (blockInclusionSubstitution E b c).comp (satakeSumSubstitution E c) = (parabolicSatake p b c S).comp (incV E (b + c)) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  have t0 : ∀ (m : ℕ) (v : Pl F) (s : Bool), tv p m S v 0 s = 1 := fun _ _ _ => by simp [tv]
  simp only [AlgHom.comp_apply, satakeSumSubstitution, blockInclusionSubstitution, incV, aeval_X, map_add, map_mul, MvPolynomial.algHom_C, Sum.elim_inl,
    Sum.elim_inr, WeightedShifting.HeckeProductSums.parabolicSatake_tv]
  rw [sum_sum_ite_add_eq_one b c hb hc]
  simp [t0]

theorem map_satL_le_sup_map_rename (E : Eta p S) {b c : ℕ} (hb : 0 < b) (hc : 0 < c) {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    (z₁ : J₁ → E.W → Ol p) (z₂ : J₂ → E.W → Ol p) :
    ((familyVanishingIdeal (zs E c z₁ z₂)).map (incV E (b + c))).map (parabolicSatake p b c S) ≤
      ((familyVanishingIdeal z₁).map (incV E b)).map (rename Sum.inl) ⊔ ((familyVanishingIdeal z₂).map (incV E c)).map (rename Sum.inr) := by
  refine map_map_le _ _ _ _ fun t ht => ?_
  have key : ∀ j k, MvPolynomial.eval (Sum.elim (z₁ j) (z₂ k)) (satakeSumSubstitution E c t) = 0 := by
    intro j k
    rw [satakeSumSubstitution, eval_aeval', ← (RingHom.mem_ker).1 (Ideal.mem_iInf.1 ht (j, k))]
    refine congrArg (fun y => MvPolynomial.eval y t) (funext fun w => ?_)
    simp [zs]
  have h := WeightedShifting.BezoutPairVanishingKernel.pairVanishingIdealSum_holds p E.W E.W J₁ J₂ z₁ z₂ (satakeSumSubstitution E c t) key
  have hle : ((familyVanishingIdeal z₁).map (rename (Sum.inl : E.W → E.W ⊕ E.W)) ⊔
      (familyVanishingIdeal z₂).map (rename (Sum.inr : E.W → E.W ⊕ E.W))).map (blockInclusionSubstitution E b c) ≤
      ((familyVanishingIdeal z₁).map (incV E b)).map (rename Sum.inl) ⊔ ((familyVanishingIdeal z₂).map (incV E c)).map (rename Sum.inr) := by
    rw [Ideal.map_sup]
    refine sup_le_sup (map_map_le _ _ _ _ fun a ha => ?_) (map_map_le _ _ _ _ fun a ha => ?_)
    · have e : (blockInclusionSubstitution E b c).comp (rename Sum.inl) = (rename Sum.inl).comp (incV E b) :=
        MvPolynomial.algHom_ext fun w => by simp [blockInclusionSubstitution]
      have e2 := congrArg (fun g => g a) e
      simp only [AlgHom.comp_apply] at e2
      rw [e2]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha)
    · have e : (blockInclusionSubstitution E b c).comp (rename Sum.inr) = (rename Sum.inr).comp (incV E c) :=
        MvPolynomial.algHom_ext fun w => by simp [blockInclusionSubstitution]
      have e2 := congrArg (fun g => g a) e
      simp only [AlgHom.comp_apply] at e2
      rw [e2]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha)
  have := hle (Ideal.mem_map_of_mem (blockInclusionSubstitution E b c) h)
  rwa [← AlgHom.comp_apply, blockInclusion_comp_satakeSumSubstitution E hb hc, AlgHom.comp_apply] at this
end VanishingIdealSecondInclusion
end NonPolarizableAndCovers.J
end
end
section
open NumberField MvPolynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS LeviHeckeRing tv tu qu siegelSatake parabolicSatake)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace NonPolarizableAndCovers.J
namespace PointSumClosure
open VanishingIdealSum RootOfUnityAveraging VanishingIdealFirstInclusion VanishingIdealSecondInclusion WeightedShifting.HeckePolynomialSumEvaluation
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}

theorem qv_cast_ne_zero₃ (w : Pl F) : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by
  have h : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  unfold SymplecticTransfer.qv
  exact_mod_cast h

theorem esymm_one' (s : Multiset ℂ) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

theorem trace_eq (w : Pl F) (n : ℕ) (hn : 0 < n) {I : Type} [Fintype I] (nn : I → ℕ) (M : I → Multiset ℂ) (e : I → ℤ)
    (L : Multiset ℂ)
    (h : L.map (· * (SymplecticTransfer.qv w : ℂ) ^ ((((2 * n : ℕ) : ℂ) - 1) / 2)) =
      ∑ i, (M i).map (· * ((SymplecticTransfer.qv w : ℂ) ^ ((nn i : ℂ) / 2) * (SymplecticTransfer.qv w : ℂ) ^ e i))) :
    UnitaryTraceFormula.ev w (2 * n) 1 L = ∑ i, (SymplecticTransfer.qv w : ℂ) ^ e i * UnitaryTraceFormula.ev w (nn i + 1) 1 (M i) := by
  have hs : (L.map (· * (SymplecticTransfer.qv w : ℂ) ^ ((((2 * n : ℕ) : ℂ) - 1) / 2))).sum =
      ∑ i, ((M i).map (· * ((SymplecticTransfer.qv w : ℂ) ^ ((nn i : ℂ) / 2) * (SymplecticTransfer.qv w : ℂ) ^ e i))).sum := by
    rw [h, ← Multiset.coe_sumAddMonoidHom, map_sum]
  simp only [Multiset.sum_map_mul_right, Multiset.map_id'] at hs
  simp only [UnitaryTraceFormula.ev, esymm_one']
  have c1 : (((1 * (2 * n - 1)) : ℕ) : ℂ) / 2 = (((2 * n : ℕ) : ℂ) - 1) / 2 := by
    rw [one_mul, Nat.cast_sub (by omega)]; simp
  have c2 : ∀ i, (((1 * (nn i + 1 - 1)) : ℕ) : ℂ) / 2 = (nn i : ℂ) / 2 := by intro i; simp
  rw [c1, mul_comm, hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c2]; ring

theorem vbr_add_zs (ι : Ql p ≃+* ℂ) (s : Prop) (E : Eta p S) (hov : UnitaryTraceFormula.ovP F p ⊆ S) {B N c : ℕ} {a : Pl F}
    {J₁ J₂ : Type} (z₁ : J₁ → E.W → Ol p) (z₂ : J₂ → E.W → Ol p) (j : J₁) (k : J₂)
    (h₁ : VBr ι s E B N a (z₁ j)) (h₂ : VBr ι s E B N a (z₂ k)) : VBr ι s E (B + c) N a (zs E c z₁ z₂ (j, k)) := by
  obtain ⟨I₁, _, n₁, Q₁, wt₁, e₁, f₁, c₁, hc₁, hz₁⟩ := h₁
  obtain ⟨I₂, _, n₂, Q₂, wt₂, e₂, f₂, c₂, hc₂, hz₂⟩ := h₂
  refine ⟨I₁ ⊕ I₂, inferInstance, Sum.elim n₁ n₂,
    fun i => Sum.rec (motive := fun i => AutomorphicRepresentationsGL.Cusp F (Fin (Sum.elim n₁ n₂ i + 1))) Q₁ Q₂ i,
    fun i => Sum.rec (motive := fun i => (F →+* ℂ) → Fin (Sum.elim n₁ n₂ i + 1) → ℤ) wt₁ wt₂ i,
    Sum.elim (fun i => e₁ i + c) e₂, Sum.elim f₁ f₂, Sum.elim c₁ c₂, ?_, ?_⟩
  · rintro (i | i)
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc₁ i
      refine ⟨h1, h2, h3, h4, ?_, h6, fun τ hτ j => (h7 τ hτ j).trans (by push_cast; omega)⟩
      have := abs_add_le (e₁ i) (c : ℤ)
      simp only [Nat.abs_cast] at this
      simp only [Sum.elim_inl]; push_cast; linarith
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc₂ i
      refine ⟨h1, h2, h3, h4, ?_, h6, fun τ hτ j => (h7 τ hτ j).trans (by push_cast; omega)⟩
      simp only [Sum.elim_inr]; push_cast; linarith
  · filter_upwards [hz₁, hz₂] with w hw₁ hw₂
    have hp : w.1.1 ∉ UnitaryTraceFormula.ovP F p := fun h => w.1.2.1 (hov h)
    change toC ι (zs E c z₁ z₂ (j, k) w) = _
    simp only [zs, map_add, map_mul, map_pow, toC_qu_eq_qv ι _ hp]
    rw [toComplex_apply₂, toComplex_apply₂, hw₁, hw₂, Fintype.sum_sum_type, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Sum.elim_inl, zpow_add₀ (qv_cast_ne_zero₃ _), zpow_natCast]
    ring_nf
    rfl

theorem vbr_zz_of_abs_le (ι : Ql p ≃+* ℂ) (s : Prop) (E : Eta p S) (hov : UnitaryTraceFormula.ovP F p ⊆ S) {n B j : ℕ} (hn : 0 < n) {a : Pl F}
    {E₀ : Fld} {J : Type} (x : J → WeightedShifting.GPt p ι E₀ (2 * n) S) (hx : ∀ i, IsSumOfPolarisedTwists ι s B a (x i).lam (2 * n)) (u : ℤ)
    (hu : |u| ≤ (j : ℤ) + n) (f : Fin E.l → J) :
    VBr ι s E (B + 2 * n + j) (2 * n) a (virtualTrace E hn u (fun i => (x i).b) f) := by
  choose I hfin nn Q wt e hc hz using hx
  letI : ∀ i, Fintype (I i) := hfin
  refine ⟨Σ k : Fin E.l, I (f k), inferInstance, fun ki => nn (f ki.1) ki.2, fun ki => Q (f ki.1) ki.2,
    fun ki => wt (f ki.1) ki.2, fun ki => e (f ki.1) ki.2 - (n + u), fun ki => (E.l - 1) * (ki.1 : ℕ),
    fun _ => (((primeUnit₆ E)⁻¹ : (Ol p)ˣ) : Ol p), ?_, ?_⟩
  · rintro ⟨k, i⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc (f k) i
    refine ⟨h1, h2, h3, h4, ?_, h6, fun τ hτ m => (h7 τ hτ m).trans (by push_cast; omega)⟩
    obtain ⟨h5a, h5b⟩ := abs_le.1 h5
    obtain ⟨hua, hub⟩ := abs_le.1 hu
    rw [abs_le]; push_cast; constructor <;> linarith
  · have hinj : Function.Injective (fun w : E.W => w.1.1) := fun w₁ w₂ h => Subtype.ext (Subtype.ext h)
    have hall := Filter.eventually_all.2 fun k : Fin E.l => (hinj.tendsto_cofinite).eventually (hz (f k))
    filter_upwards [hall] with w hw
    have hp : w.1.1 ∉ UnitaryTraceFormula.ovP F p := fun h => w.1.2.1 (hov h)
    have hb : ∀ k : Fin E.l, toC ι ((x (f k)).b (kw E hn w)) =
        ∑ i, (SymplecticTransfer.qv w.1.1 : ℂ) ^ e (f k) i * UnitaryTraceFormula.ev w.1.1 (nn (f k) i + 1) 1 (AutomorphicTensorProduct.sat ((Q (f k) i).loc w.1.1)) := by
      intro k
      rw [toComplex_apply₂, ((x (f k)).ev (kw E hn w)).2]
      exact trace_eq w.1.1 n hn (nn (f k)) (fun i => AutomorphicTensorProduct.sat ((Q (f k) i).loc w.1.1)) (e (f k)) _ (hw k w.1.2.2)
    rw [← toComplex_apply₂]
    simp only [virtualTrace, cw, map_mul, map_sum, Units.val_mul, map_pow]
    rw [toC_qu_zpow ι _ hp]
    simp_rw [hb]
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← toComplex_apply₂, map_mul, map_pow, zpow_sub₀ (qv_cast_ne_zero₃ _), zpow_neg, div_eq_mul_inv]
    ring
end PointSumClosure
end NonPolarizableAndCovers.J
end
end
section
open NumberField MvPolynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace NonPolarizableAndCovers.J
open VanishingIdealFirstInclusion VanishingIdealSecondInclusion PointSumClosure

theorem virtualTracesFromGaloisPoints_holds : ∀ s, VirtualTracesFromGaloisPoints s := by
  intro s
  unfold VirtualTracesFromGaloisPoints ForallAuxiliaryPrimeData UnitaryTraceFormula.AllL
  intro F _ _ p _ ι S E hS hov a
  refine ⟨?_, ?_⟩
  · intro E₀ n B j J _ x hn hx
    refine ⟨(Finset.Icc (-((j : ℤ) + n)) ((j : ℤ) + n)) × (Fin E.l → J), inferInstance,
      fun uf => virtualTrace E hn uf.1.1 (fun i => (x i).b) uf.2, ?_, ?_⟩
    · rintro ⟨⟨u, hu⟩, f⟩
      exact vbr_zz_of_abs_le ι s E hov hn x hx u (abs_le.2 (Finset.mem_Icc.1 hu)) f
    · intro u hu
      refine Ideal.map_le_iff_le_comap.2 fun t ht => Ideal.mem_comap.2 ?_
      exact incV_mem_iSup_map_twE E hS hn u (fun i => (x i).b) t
        (fun f => (RingHom.mem_ker).1 (Ideal.mem_iInf.1 ht (⟨u, Finset.mem_Icc.2 (abs_le.1 hu)⟩, f)))
  · intro b c B N J₁ J₂ _ _ z₁ z₂ hb hc h₁ h₂
    exact ⟨J₁ × J₂, inferInstance, zs E c z₁ z₂, fun jk => vbr_add_zs ι s E hov z₁ z₂ jk.1 jk.2 (h₁ _) (h₂ _),
      map_satL_le_sup_map_rename E hb hc z₁ z₂⟩
end NonPolarizableAndCovers.J
end
end
section
open scoped Matrix
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J.ColumnLatticeBasis
open Matrix Finset
variable {p : ℕ} [Fact p.Prime] {δ : Type} [Fintype δ] [DecidableEq δ]
def integralColumnSpan (Q : Matrix δ δ (Ql p)) : Submodule (Ol p) (δ → Ql p) := Submodule.span (Ol p) (Set.range fun j i => Q i j)
theorem torsion (L : Submodule (Ol p) (δ → Ql p)) : Submodule.torsion (Ol p) L = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have h0 : ((a : Ol p) : Ql p) ≠ 0 := fun h => nonZeroDivisors.ne_zero a.2 (Subtype.ext h)
  have h1 : ((a : Ol p) : Ql p) • (x : δ → Ql p) = 0 := by
    have := congrArg Subtype.val ha
    rw [Submonoid.smul_def, Submodule.coe_smul, Submodule.coe_zero] at this
    exact this
  rw [Submodule.mem_bot]
  exact Subtype.ext ((smul_eq_zero.1 h1).resolve_left h0)
theorem integral_smul_eq_coe_smul (a : Ol p) (x : δ → Ql p) : a • x = (a : Ql p) • x := rfl
theorem exists_basis_integralColumnSpan (Q : Matrix δ δ (Ql p)) : ∃ (ι : Type) (_ : Fintype ι) (bs : ι → δ → Ql p), (∀ s, bs s ∈ integralColumnSpan Q) ∧
    LinearIndependent (Ql p) bs ∧ ∀ x ∈ integralColumnSpan Q, x ∈ Submodule.span (Ol p) (Set.range bs) := by
  have : Module.Finite (Ol p) (integralColumnSpan Q) := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Flat (Ol p) (integralColumnSpan Q) := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 (torsion _)
  have : Module.Free (Ol p) (integralColumnSpan Q) := Module.free_of_flat_of_isLocalRing
  let b0 := Module.Free.chooseBasis (Ol p) (integralColumnSpan Q)
  refine ⟨_, inferInstance, fun i => (b0 i : δ → Ql p), fun s => (b0 s).2,
    (LinearIndependent.iff_fractionRing (Ol p) (Ql p)).1 (b0.linearIndependent.map' (integralColumnSpan Q).subtype (Submodule.ker_subtype _)),
    fun x hx => ?_⟩
  have h := congrArg Subtype.val (b0.linearCombination_repr ⟨x, hx⟩)
  change _ = x at h
  rw [← h, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Submodule.coe_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end NonPolarizableAndCovers.J.ColumnLatticeBasis
end
end
section
open scoped Matrix
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J.IdempotentAdaptedBasis
open Matrix Finset NonPolarizableAndCovers.J.ColumnLatticeBasis
variable {p : ℕ} [Fact p.Prime] {δ : Type} [Fintype δ] [DecidableEq δ] {K : ℕ}
def IsCompleteOrthogonalIdempotentFamily (P : Fin K → Matrix δ δ (Ql p)) : Prop := (∀ k l, P k * P l = if k = l then P k else 0) ∧ ∑ k, P k = 1
theorem col_mul (A U : Matrix δ δ (Ql p)) (i j : δ) : (A * U) i j = (A *ᵥ fun r => U r j) i := by
  simp [mul_apply, mulVec, dotProduct]
theorem proj {P : Fin K → Matrix δ δ (Ql p)} (hO : IsCompleteOrthogonalIdempotentFamily P) (k l : Fin K) {x : δ → Ql p} (hx : x ∈ integralColumnSpan (P k)) :
    P l *ᵥ x = if l = k then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have e : P l *ᵥ (fun i => P k i j) = fun i => (P l * P k) i j := funext fun i => (col_mul _ _ i j).symm
    rw [e, hO.1 l k]
    split_ifs with h
    · subst h; rfl
    · rfl
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add, hx, hy]; split_ifs <;> simp
  | smul a x _ hx => rw [integral_smul_eq_coe_smul, mulVec_smul, hx]; split_ifs <;> simp
theorem stab {P : Fin K → Matrix δ δ (Ql p)} (k : Fin K) (M : Matrix δ δ (Ql p)) (hM : ∀ i j, M i j ∈ Ol p)
    (hc : P k * M = M * P k) {x : δ → Ql p} (hx : x ∈ integralColumnSpan (P k)) : M *ᵥ x ∈ integralColumnSpan (P k) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have e : M *ᵥ (fun i => P k i j) = ∑ r, (⟨M r j, hM r j⟩ : Ol p) • fun i => P k i r := by
      funext i
      rw [← col_mul, ← hc, Finset.sum_apply, mul_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [integral_smul_eq_coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [integral_smul_eq_coe_smul, mulVec_smul, ← integral_smul_eq_coe_smul]; exact Submodule.smul_mem _ _ hx
theorem mem_span_of_mem_integral_span (S : Set (δ → Ql p)) {x : δ → Ql p} (hx : x ∈ Submodule.span (Ol p) S) : x ∈ Submodule.span (Ql p) S :=
  Submodule.span_le_restrictScalars (Ol p) (Ql p) S hx
theorem adapted (P : Fin K → Matrix δ δ (Ql p)) (hO : IsCompleteOrthogonalIdempotentFamily P) : ∃ (U U' : Matrix δ δ (Ql p)) (κ : δ → Fin K),
    U * U' = 1 ∧ U' * U = 1 ∧ (∀ k, P k * U = U * diagonal (fun j => if κ j = k then 1 else 0)) ∧
    ∀ M : Matrix δ δ (Ql p), (∀ i j, M i j ∈ Ol p) → (∀ k, P k * M = M * P k) → ∀ i j, (U' * M * U) i j ∈ Ol p := by
  choose ι hι bs hbs hli hsp using fun k => exists_basis_integralColumnSpan (P k)
  let _ : ∀ k, Fintype (ι k) := hι
  let v : (Σ k, ι k) → δ → Ql p := fun t => bs t.1 t.2
  have hsub : ∀ k, Set.range (bs k) ⊆ Set.range v := fun k => by
    rintro _ ⟨s, rfl⟩; exact ⟨⟨k, s⟩, rfl⟩
  have li : LinearIndependent (Ql p) v := by
    refine Fintype.linearIndependent_iff.2 fun g hg t => ?_
    have h1 := congrArg (P t.1 *ᵥ ·) hg
    simp only [mulVec_zero, mulVec_sum, Fintype.sum_sigma, mulVec_smul] at h1
    have h2 : ∑ s, g ⟨t.1, s⟩ • bs t.1 s = 0 := by
      rw [← h1, Finset.sum_eq_single t.1]
      · exact Finset.sum_congr rfl fun s _ => by rw [proj hO _ _ (hbs _ s), if_pos rfl]
      · intro k _ hk
        exact Finset.sum_eq_zero fun s _ => by rw [proj hO _ _ (hbs _ s), if_neg (Ne.symm hk), smul_zero]
      · simp
    exact Fintype.linearIndependent_iff.1 (hli t.1) (fun s => g ⟨t.1, s⟩) h2 t.2
  have sp : ⊤ ≤ Submodule.span (Ql p) (Set.range v) := by
    intro y _
    have col : ∀ k j, (fun i => P k i j) ∈ Submodule.span (Ql p) (Set.range v) := fun k j =>
      Submodule.span_mono (hsub k)
        (mem_span_of_mem_integral_span _ (hsp k _ (Submodule.subset_span ⟨j, rfl⟩)))
    have hy : y = ∑ j, y j • ∑ k, (fun i => P k i j) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have e : ∀ j, ∑ k, P k i j = (1 : Matrix δ δ (Ql p)) i j := fun j => by
        rw [← hO.2, Matrix.sum_apply]
      simp only [e, one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hy]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => col k j)
  have hcard : Fintype.card (Σ k, ι k) = Fintype.card δ := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk li sp)
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  let e : δ ≃ Σ k, ι k := Fintype.equivOfCardEq hcard.symm
  let U : Matrix δ δ (Ql p) := Matrix.of fun i j => v (e j) i
  have hU : IsUnit U := by
    refine Matrix.linearIndependent_cols_iff_isUnit.1 ?_
    exact li.comp e e.injective
  have hd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).1 hU
  have colU : ∀ j, (fun r => U r j) = v (e j) := fun j => rfl
  refine ⟨U, U⁻¹, fun j => (e j).1, Matrix.mul_nonsing_inv U hd, Matrix.nonsing_inv_mul U hd, fun k => ?_, fun M hM hc i j => ?_⟩
  · ext i j
    rw [col_mul, colU, mul_diagonal, proj hO _ _ (hbs _ _)]
    by_cases h : (e j).1 = k
    · rw [if_pos h.symm, if_pos h, mul_one]; rfl
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]; rfl
  · have hx : M *ᵥ v (e j) ∈ Submodule.span (Ol p) (Set.range v) :=
      Submodule.span_mono (hsub (e j).1)
        (hsp _ _ (stab _ M hM (hc _) (hbs _ _)))
    have key : ∀ x ∈ Submodule.span (Ol p) (Set.range v), ∀ r, (U⁻¹ *ᵥ x) r ∈ Ol p := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        intro r
        have : v t = fun r => U r (e.symm t) := by rw [colU, Equiv.apply_symm_apply]
        rw [this, ← col_mul, Matrix.nonsing_inv_mul U hd, one_apply]
        split_ifs
        · exact one_mem _
        · exact zero_mem _
      | zero => intro r; simp
      | add x y _ _ hx hy => intro r; rw [mulVec_add]; exact add_mem (hx r) (hy r)
      | smul a x _ hx => intro r; rw [integral_smul_eq_coe_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul]; exact mul_mem a.2 (hx r)
    rw [Matrix.mul_assoc, col_mul]
    have e2 : (fun r => (M * U) r j) = M *ᵥ v (e j) := funext fun r => by rw [col_mul, colU]
    rw [e2]; exact key _ hx i
end NonPolarizableAndCovers.J.IdempotentAdaptedBasis
end
end
section
open scoped Matrix
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J.BlockEntryIntegrality
open Matrix Finset NonPolarizableAndCovers.J.ColumnLatticeBasis NonPolarizableAndCovers.J.IdempotentAdaptedBasis
variable {p : ℕ} [Fact p.Prime] {δ : Type} [Fintype δ] [DecidableEq δ] {K : ℕ}
theorem pow_mul_mem (x : Ql p) : ∃ c : ℕ, (p : Ql p) ^ c * x ∈ Ol p := by
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖x‖ + 1) by positivity)
    (WeightedShifting.IntegralHeckePolynomial.norm_p_lt_one (p := p))
  refine ⟨c, (WeightedShifting.IntegralHeckePolynomial.mem_integers_iff_norm_le_one₉ _).2 ?_⟩
  rw [norm_mul, norm_pow]
  have h1 : 0 ≤ ‖(p : Ql p)‖ ^ c := by positivity
  rw [lt_div_iff₀ (by positivity)] at hc
  nlinarith [norm_nonneg x]
theorem p_mem : (p : Ql p) ∈ Ol p := natCast_mem (Ol p) p
theorem pow_mul_mem' {x : Ql p} {c d : ℕ} (h : (p : Ql p) ^ c * x ∈ Ol p) (hd : c ≤ d) :
    (p : Ql p) ^ d * x ∈ Ol p := by
  rw [← Nat.add_sub_cancel' hd, pow_add, mul_comm ((p : Ql p) ^ c), mul_assoc]
  exact mul_mem (pow_mem p_mem _) h
theorem exists_pow_mul_entry_mem_integers (A : Matrix δ δ (Ql p)) : ∃ c : ℕ, ∀ i j, (p : Ql p) ^ c * A i j ∈ Ol p := by
  choose c hc using fun ij : δ × δ => pow_mul_mem (A ij.1 ij.2)
  exact ⟨univ.sup c, fun i j => pow_mul_mem' (hc (i, j)) (le_sup (f := c) (mem_univ (i, j)))⟩
abbrev toQ (M : Matrix δ δ (Ol p)) : Matrix δ δ (Ql p) := M.map (algebraMap (Ol p) (Ql p))
theorem toQ_mem (M : Matrix δ δ (Ol p)) (i j : δ) : toQ M i j ∈ Ol p := (M i j).2
theorem toQ_mul (M N : Matrix δ δ (Ol p)) : toQ (M * N) = toQ M * toQ N := Matrix.map_mul
theorem toQ_one : toQ (1 : Matrix δ δ (Ol p)) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem toQ_inj {M N : Matrix δ δ (Ol p)} (h : toQ M = toQ N) : M = N := by
  ext i j; exact congrFun (congrFun h i) j
def lift (M : Matrix δ δ (Ql p)) (h : ∀ i j, M i j ∈ Ol p) : Matrix δ δ (Ol p) := fun i j => ⟨M i j, h i j⟩
theorem toQ_lift (M : Matrix δ δ (Ql p)) (h : ∀ i j, M i j ∈ Ol p) : toQ (lift M h) = M := rfl
theorem blk_entry {P : Fin K → Matrix δ δ (Ql p)} {U U' : Matrix δ δ (Ql p)} {κ : δ → Fin K} (h1 : U * U' = 1) (h2 : U' * U = 1)
    (hP : ∀ k, P k * U = U * diagonal (fun j => if κ j = k then 1 else 0)) (A : Matrix δ δ (Ql p)) (i j : δ) :
    (U' * (P (κ i) * A * P (κ j)) * U) i j = (U' * A * U) i j := by
  have hL : ∀ k, U' * P k = diagonal (fun j => if κ j = k then 1 else 0) * U' := fun k => by
    calc U' * P k = U' * P k * (U * U') := by rw [h1, Matrix.mul_one]
      _ = U' * (P k * U) * U' := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have e : U' * (P (κ i) * A * P (κ j)) * U = diagonal (fun j' => if κ j' = κ i then 1 else 0) * (U' * A * U) *
      diagonal (fun j' => if κ j' = κ j then 1 else 0) := by
    calc U' * (P (κ i) * A * P (κ j)) * U = (U' * P (κ i)) * A * (P (κ j) * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, hP]; simp only [Matrix.mul_assoc]
  rw [e, mul_diagonal, diagonal_mul]
  simp
end NonPolarizableAndCovers.J.BlockEntryIntegrality
end
end
section
open scoped Matrix
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J.ConjugationHomomorphism
open Matrix Finset NonPolarizableAndCovers.J.ColumnLatticeBasis NonPolarizableAndCovers.J.IdempotentAdaptedBasis NonPolarizableAndCovers.J.BlockEntryIntegrality
variable {p : ℕ} [Fact p.Prime] {δ : Type} [Fintype δ] [DecidableEq δ] {K : ℕ}
theorem matrix_conj_mul_of_left_inverse {S S' : Matrix δ δ (Ql p)} (hS : S' * S = 1) (A B : Matrix δ δ (Ql p)) :
    S * (A * B) * S' = (S * A * S') * (S * B * S') := by
  calc S * (A * B) * S' = S * A * (S' * S) * B * S' := by rw [hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]
def cjH {Γ : Type} [Group Γ] (S S' : Matrix δ δ (Ql p)) (h1 : S' * S = 1) (h2 : S * S' = 1) (W0 : Γ →* Matrix δ δ (Ol p))
    (hI : ∀ γ i j, (S * toQ (W0 γ) * S') i j ∈ Ol p) : Γ →* Matrix δ δ (Ol p) where
  toFun γ := lift _ (hI γ)
  map_one' := toQ_inj (by rw [toQ_lift, map_one, toQ_one, Matrix.mul_one, h2])
  map_mul' γ δ' := toQ_inj (by rw [toQ_lift, toQ_mul, toQ_lift, toQ_lift, map_mul, toQ_mul, matrix_conj_mul_of_left_inverse h1])
theorem toQ_cjH {Γ : Type} [Group Γ] (S S' : Matrix δ δ (Ql p)) (h1 : S' * S = 1) (h2 : S * S' = 1) (W0 : Γ →* Matrix δ δ (Ol p))
    (hI : ∀ γ i j, (S * toQ (W0 γ) * S') i j ∈ Ol p) (γ : Γ) : toQ (cjH S S' h1 h2 W0 hI γ) = S * toQ (W0 γ) * S' := rfl
theorem hp0 : (p : Ql p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
theorem nmem {U U' A : Matrix δ δ (Ql p)} {c0 c1 : ℕ} (hc0 : ∀ i j, (p : Ql p) ^ c0 * U' i j ∈ Ol p)
    (hc1 : ∀ i j, (p : Ql p) ^ c1 * U i j ∈ Ol p) (hA : ∀ i j, A i j ∈ Ol p) (i j : δ) :
    (p : Ql p) ^ (c0 + c1) * (U' * A * U) i j ∈ Ol p := by
  rw [mul_apply, Finset.mul_sum]
  refine sum_mem fun s _ => ?_
  rw [mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun r _ => ?_
  have e : (p : Ql p) ^ (c0 + c1) * (U' i r * A r s * U s j) = (p ^ c0 * U' i r) * A r s * (p ^ c1 * U s j) := by ring
  rw [e]
  exact mul_mem (mul_mem (hc0 i r) (hA r s)) (hc1 s j)
end NonPolarizableAndCovers.J.ConjugationHomomorphism
end
end
section
open scoped Matrix
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J.BranchingAssembly
open Matrix Finset NonPolarizableAndCovers.J.ColumnLatticeBasis NonPolarizableAndCovers.J.IdempotentAdaptedBasis NonPolarizableAndCovers.J.BlockEntryIntegrality NonPolarizableAndCovers.J.ConjugationHomomorphism
variable {p : ℕ} [Fact p.Prime] {δ : Type} [Fintype δ] [DecidableEq δ] {K : ℕ}
theorem assemble {Γ Λ : Type} [Group Γ] [Group Λ] (rel : Γ → Λ → Prop) (W0 : Γ →* Matrix δ δ (Ol p))
    (V0 : Λ →* Matrix δ δ (Ol p)) (P : Fin K → Matrix δ δ (Ql p)) (hO : IsCompleteOrthogonalIdempotentFamily P)
    (hT : ∀ γ (l k : Fin K), l < k → P l * toQ (W0 γ) * P k = 0)
    (hL : ∀ γ x, rel γ x → ∀ k, P k * toQ (W0 γ) * P k = P k * toQ (V0 x) * P k)
    (hC : ∀ x k, P k * toQ (V0 x) = toQ (V0 x) * P k) (hE : ∀ γ, ∃ x, rel γ x) :
    ∃ (W' : Γ →* Matrix δ δ (Ol p)) (V : Λ →* Matrix δ δ (Ol p)) (X Y : Matrix δ δ (Ol p)) (e : ℕ) (β : δ → ℕ)
      (U U' : Matrix δ δ (Ql p)), U * U' = 1 ∧ U' * U = 1 ∧ (∀ x, toQ (V x) = U' * toQ (V0 x) * U) ∧
      Y * X = (p : Ol p) ^ e • (1 : Matrix δ δ (Ol p)) ∧ (∀ x i j, β i ≠ β j → V x i j = 0) ∧
      ∀ γ, X * W0 γ = W' γ * X ∧ W0 γ * Y = Y * W' γ ∧ (∀ i j, β j < β i → W' γ i j = 0) ∧
        ∀ x, rel γ x → ∀ i j, β i = β j → W' γ i j = V x i j := by
  obtain ⟨U, U', κ, h1, h2, hP, hI⟩ := adapted P hO
  have E : ∀ (A : Matrix δ δ (Ql p)) i j, (U' * A * U) i j = (U' * (P (κ i) * A * P (κ j)) * U) i j := fun A i j =>
    (blk_entry h1 h2 hP A i j).symm
  have VI : ∀ x i j, (U' * toQ (V0 x) * U) i j ∈ Ol p := fun x => hI _ (toQ_mem _) (hC x)
  have V0z : ∀ x i j, κ i ≠ κ j → (U' * toQ (V0 x) * U) i j = 0 := by
    intro x i j h
    rw [E, hC x (κ i), Matrix.mul_assoc (toQ (V0 x)), hO.1, if_neg h]
    simp
  have Wz : ∀ γ i j, κ i < κ j → (U' * toQ (W0 γ) * U) i j = 0 := by
    intro γ i j h; rw [E, hT γ _ _ h]; simp
  have Wd : ∀ γ x, rel γ x → ∀ i j, κ i = κ j → (U' * toQ (W0 γ) * U) i j = (U' * toQ (V0 x) * U) i j := by
    intro γ x hx i j h; rw [E, E (toQ (V0 x)), ← h, hL γ x hx]
  obtain ⟨c0, hc0⟩ := exists_pow_mul_entry_mem_integers U'
  obtain ⟨c1, hc1⟩ := exists_pow_mul_entry_mem_integers U
  have hN : ∀ γ i j, (p : Ql p) ^ (c0 + c1) * (U' * toQ (W0 γ) * U) i j ∈ Ol p := fun γ => nmem hc0 hc1 (toQ_mem _)
  set c := c0 + c1 with hc
  have hq : ∀ n : ℕ, (p : Ql p) ^ n ≠ 0 := fun n => pow_ne_zero _ hp0
  let D : Matrix δ δ (Ql p) := diagonal fun i => (p : Ql p) ^ (c * κ i)
  let Di : Matrix δ δ (Ql p) := diagonal fun i => ((p : Ql p) ^ (c * κ i))⁻¹
  have DDi : D * Di = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hq _)
  have DiD : Di * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hq _)
  have hS1 : (U * Di) * (D * U') = 1 := by
    calc U * Di * (D * U') = U * (Di * D) * U' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [DiD, Matrix.mul_one, h1]
  have hS2 : (D * U') * (U * Di) = 1 := by
    calc D * U' * (U * Di) = D * (U' * U) * Di := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.mul_one, DDi]
  have ent : ∀ (A : Matrix δ δ (Ql p)) i j, (D * U' * A * (U * Di)) i j =
      (p : Ql p) ^ (c * κ i) * (U' * A * U) i j * ((p : Ql p) ^ (c * κ j))⁻¹ := by
    intro A i j
    have : D * U' * A * (U * Di) = D * (U' * A * U) * Di := by simp only [Matrix.mul_assoc]
    rw [this, mul_diagonal, diagonal_mul]
  have hW' : ∀ γ i j, (D * U' * toQ (W0 γ) * (U * Di)) i j ∈ Ol p := by
    intro γ i j
    rw [ent]
    rcases lt_trichotomy (κ i) (κ j) with h | h | h
    · rw [Wz γ i j h]; simp
    · obtain ⟨x, hx⟩ := hE γ
      rw [← h, Wd γ x hx i j h, mul_comm, ← mul_assoc, inv_mul_cancel₀ (hq _), one_mul]
      exact VI x i j
    · have hl : (κ j : ℕ) < κ i := h
      have e : (p : Ql p) ^ (c * κ i) * (U' * toQ (W0 γ) * U) i j * ((p : Ql p) ^ (c * κ j))⁻¹ =
          (p : Ql p) ^ (c * ((κ i : ℕ) - κ j)) * (U' * toQ (W0 γ) * U) i j *
            ((p : Ql p) ^ (c * κ j) * ((p : Ql p) ^ (c * κ j))⁻¹) := by
        rw [show c * (κ i : ℕ) = c * κ j + c * ((κ i : ℕ) - κ j) by rw [← Nat.mul_add, Nat.add_sub_cancel' hl.le], pow_add]
        ring
      rw [e, mul_inv_cancel₀ (hq _), mul_one]
      exact pow_mul_mem' (hN γ i j) (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hl))
  have hX : ∀ i j, ((p : Ql p) ^ c0 • (D * U')) i j ∈ Ol p := by
    intro i j
    rw [Matrix.smul_apply, diagonal_mul, smul_eq_mul, mul_left_comm]
    exact mul_mem (pow_mem p_mem _) (hc0 i j)
  have hY : ∀ i j, ((p : Ql p) ^ (c1 + c * K) • (U * Di)) i j ∈ Ol p := by
    intro i j
    rw [Matrix.smul_apply, mul_diagonal, smul_eq_mul]
    have hl : (κ j : ℕ) < K := (κ j).isLt
    have e : (p : Ql p) ^ (c1 + c * K) * (U i j * ((p : Ql p) ^ (c * κ j))⁻¹) =
        (p : Ql p) ^ (c * (K - κ j)) * ((p : Ql p) ^ c1 * U i j) * ((p : Ql p) ^ (c * κ j) * ((p : Ql p) ^ (c * κ j))⁻¹) := by
      rw [show c * K = c * κ j + c * (K - κ j) by rw [← Nat.mul_add, Nat.add_sub_cancel' hl.le], pow_add, pow_add]
      ring
    rw [e, mul_inv_cancel₀ (hq _), mul_one]
    exact mul_mem (pow_mem p_mem _) (hc1 i j)
  refine ⟨cjH (D * U') (U * Di) hS1 hS2 W0 hW', cjH U' U h1 h2 V0 VI, lift _ hX, lift _ hY, c0 + (c1 + c * K),
    fun i => K - κ i, U, U', h1, h2, fun x => rfl, ?_, ?_, fun γ => ⟨?_, ?_, ?_, ?_⟩⟩
  · apply toQ_inj
    rw [toQ_mul, toQ_lift, toQ_lift, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hS1]
    ext i j
    simp [toQ, Matrix.smul_apply, one_apply, pow_add]
    split_ifs <;> simp [mul_comm]
  · intro x i j h
    exact Subtype.ext (V0z x i j fun h' => h (by show K - (κ i : ℕ) = K - κ j; rw [h']))
  · apply toQ_inj
    rw [toQ_mul, toQ_mul, toQ_lift, toQ_cjH, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [show U * (Di * (D * U')) = 1 by rw [← Matrix.mul_assoc, hS1], Matrix.mul_one]
  · apply toQ_inj
    rw [toQ_mul, toQ_mul, toQ_lift, toQ_cjH, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [← Matrix.mul_assoc (U * Di), ← Matrix.mul_assoc (U * Di), hS1, Matrix.one_mul]
  · intro i j h
    have hl : κ i < κ j := by
      have := (κ i).isLt; have := (κ j).isLt
      dsimp only at h
      exact Fin.lt_def.2 (by omega)
    exact Subtype.ext (by
      change (D * U' * toQ (W0 γ) * (U * Di)) i j = 0
      rw [ent, Wz γ i j hl]; simp)
  · intro x hx i j h
    have hl : κ i = κ j := by
      have := (κ i).isLt; have := (κ j).isLt
      dsimp only at h
      exact Fin.ext (by omega)
    exact Subtype.ext (by
      change (D * U' * toQ (W0 γ) * (U * Di)) i j = (U' * toQ (V0 x) * U) i j
      rw [ent, ← hl, Wd γ x hx i j hl, mul_comm, ← mul_assoc, inv_mul_cancel₀ (hq _), one_mul])
end NonPolarizableAndCovers.J.BranchingAssembly
end
end
