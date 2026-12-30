import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.Defs
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.FieldDegrees
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.AlgebraicElements
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.Specialisation
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.Complexity

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.FT
open SiegelZilberPink.F SiegelEffective.IsFiniteOverPurelyTranscendental SiegelEffective.AlgebraicElementsCountable MvPolynomial IntermediateField
open SiegelZilberPink (Par)

def FinitelyGeneratedBounded (D : ℕ) (K : Subfield ℂ) : Prop := ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ K) ∧
  Gen (adjoin ℚ (Set.range t)) D K
def Kb (K : Subfield ℂ) : Subfield ℂ := (algebraicClosure K ℂ).toSubfield
def AdjoinedSubfield (K : Subfield ℂ) (ζ : ℂ) {w : ℕ} (s : Fin w → ℂ) : Subfield ℂ := Subfield.closure (K ∪ {ζ} ∪ Set.range s)

variable {D z w : ℕ} {K : Subfield ℂ} {ζ : ℂ}

theorem FinitelyGeneratedBounded.countable (h : FinitelyGeneratedBounded D K) : Countable K := by
  obtain ⟨r, t, -, -, L, h1, -, h3⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (adjoin ℚ (Set.range t)) L).trans
    (max_le ((cardinalMk_adjoin_le _ _).trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact (Set.inclusion_injective h3).countable
theorem FinitelyGeneratedBounded.pos (h : FinitelyGeneratedBounded D K) : 0 < D := by
  obtain ⟨r, t, -, -, L, h1, h2, -⟩ := h
  exact Module.finrank_pos.trans_le h2
theorem subset_Kb : (K : Set ℂ) ⊆ Kb K := fun x hx => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))
theorem le_adjoinedSubfield (s : Fin w → ℂ) : K ≤ AdjoinedSubfield K ζ s := fun _ h => Subfield.subset_closure (.inl (.inl h))
theorem mem_adjoinedSubfield (s : Fin w → ℂ) (i) : s i ∈ AdjoinedSubfield K ζ s := Subfield.subset_closure (.inr ⟨i, rfl⟩)
theorem countable_adjoinedSubfield [Countable K] (s : Fin w → ℂ) : Countable (AdjoinedSubfield K ζ s) := by
  have : Countable ((K : Set ℂ) ∪ {ζ} ∪ Set.range s : Set ℂ) :=
    (((Set.countable_coe_iff.1 ‹_›).union (Set.countable_singleton _)).union (Set.countable_range s)).to_subtype
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem algebraicIndependent_Kb_iff {s : Fin w → ℂ} : AlgebraicIndependent (Kb K) s ↔ AlgebraicIndependent K s :=
  ⟨fun h => AlgebraicIndependent.restrictScalars (algebraMap K (algebraicClosure K ℂ)).injective
    (show AlgebraicIndependent (algebraicClosure K ℂ) s from h), fun h => h.algebraicClosure⟩

theorem gen_adjoinedSubfield (hz : 0 < z) (hζ : ζ ^ z = 1) (A : Type) [Field A] [Algebra A ℂ] (s : Fin w → ℂ)
    (h : ∀ L : IntermediateField A ℂ, (K : Set ℂ) ⊆ L ∧ ∀ i, s i ∈ L) : Gen A z (AdjoinedSubfield K ζ s) := by
  obtain ⟨L, h1, h2, h3⟩ := gen_root (A := A) hz hζ
  refine ⟨L, h1, h2, (Subfield.closure_le (t := L.toSubfield)).2 (Set.union_subset (Set.union_subset (h L).1 h3) ?_)⟩
  rintro _ ⟨i, rfl⟩
  exact (h L).2 i

theorem gen_tower {A : Type} [Field A] [Algebra A ℂ] {E : Subfield ℂ} {n d : ℕ} {B : Set ℂ} (h : Gen A n E) (h' : Gen E d B) :
    Gen A (n * d) B := h.trans fun _ hL => h'.over fun a => ⟨⟨a, hL a.2⟩, rfl⟩

theorem exists_algebraicIndependent_gen_adjoinedSubfield (hK : FinitelyGeneratedBounded D K) (hz : 0 < z) (hζ : ζ ^ z = 1) {s : Fin w → ℂ} (hs : AlgebraicIndependent K s) :
    ∃ (r : ℕ) (b : Fin r → ℂ), AlgebraicIndependent ℚ b ∧ Gen (adjoin ℚ (Set.range b)) (D * z) (AdjoinedSubfield K ζ s) := by
  obtain ⟨r, t, ht, htK, hG⟩ := hK
  have hle : Algebra.adjoin ℚ (Set.range t) ≤ (K.toIntermediateField fun q => by simp).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact htK i)
  letI : Algebra (Algebra.adjoin ℚ (Set.range t)) K :=
    ((algebraMap (Algebra.adjoin ℚ (Set.range t)) ℂ).codRestrict K fun a => hle a.2).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℚ (Set.range t)) K ℂ := .of_algebraMap_eq fun _ => rfl
  have hi := AlgebraicIndependent.sumElim_iff.2
    ⟨ht, AlgebraicIndependent.restrictScalars (K := K) (fun a b h => Subtype.ext (congrArg (fun x : K => (x : ℂ)) h)) hs⟩
  refine ⟨_, Sum.elim s t ∘ finSumFinEquiv.symm, hi.comp _ (Equiv.injective _), ?_⟩
  rw [(Equiv.surjective _).range_comp, Set.Sum.elim_range]
  refine (hG.over fun a => ⟨⟨a, adjoin.mono _ _ _ Set.subset_union_right a.2⟩, rfl⟩).trans fun L hL =>
    gen_adjoinedSubfield hz hζ L s fun L' => ⟨fun a ha => L'.algebraMap_mem ⟨a, hL ha⟩, fun i => L'.algebraMap_mem
      ⟨s i, L.algebraMap_mem ⟨s i, subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩⟩⟩

section
variable {κ : Type}
theorem par_of_par_of_par {a b y z : κ → ℂ} (hy : Par a y) (hz : Par b z) (hyz : Par y z) : Par a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  exact ⟨t⁻¹ * u * s, by simp [hs, ht, hu], by rw [mul_smul, mul_smul, ← h, inv_smul_smul₀ ht]⟩
theorem degLe_of_par {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : DegLe E d x) (hp : Par x y) : DegLe E d y := by
  obtain ⟨s, hs, rfl⟩ := hp
  exact LeastSpecialComplexity.degLe_of_div_eq (fun a b => mul_div_mul_left _ _ hs) h
end

variable (f : SiegelBackgroundResults) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {Spc : Set A → Prop}
  {sp : A → Set A} {Cx : Set A → ℕ → Prop} (hM : Model X θ 𝒯) (hS : Spec X θ Spc sp Cx ζ) (hz : 0 < z) (hζ : ζ ^ z = 1)
  (hK : FinitelyGeneratedBounded D K) {δ : ℕ} {V : Set A} (hV : IsCutOutByForms X θ K δ V)
include f hM

theorem dim_le {W : Set A} (hW : Subvariety X (fm θ) W) : dim X (fm θ) W ≤ Fintype.card κ := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  rw [(f.fKR A κ X θ 𝒯 hM).2 W c hW ⟨τ, hτ, hc⟩]
  exact (f.fK1 κ _ (((f.fK2 A κ X θ 𝒯 hM).2 c).1 W hW ⟨τ, hτ, hc⟩).1).2.1

include hS hK hV
theorem exists_loc {W : Set A} (hW : Optimal X (fm θ) Spc V W) : ∃ p ∈ X, loc X θ (Kb K) p = W := by
  have := hK.countable
  have hac := isAlgClosed_algebraicClosure K
  have hN := f.fN1 A X (fm θ) (f.fKR A κ X θ 𝒯 hM).1
  obtain ⟨p, hpW, hWloc⟩ := (f.fP2 A κ X θ 𝒯 hM).1 W (Kb K) hW.1 (Set.countable_coe_iff.mp (countable_algebraicClosure K))
  have hpX : p ∈ X := (hWloc hpW).1
  have hsub := ((f.fP2 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (Kb K) hac p hpX).1
  have hP3 := ((f.fP3 A κ X θ 𝒯 Spc sp Cx ζ hM hS).2.1 (Kb K) hac p hpX).2
  refine ⟨p, hpX, by_contra fun hne => ?_⟩
  have hlt : W ⊂ loc X θ (Kb K) p := lt_of_le_of_ne hWloc (Ne.symm hne)
  have h1 := hW.2.2 _ hsub hlt fun τ hτ => by
    obtain ⟨T, hT, hVT⟩ := hV.closed subset_Kb
    have hp := hW.2.1 hpW
    rw [hVT] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have h4 := (hN.2.2.2.2 W hW.1).2 _ hsub hlt
  rw [hP3 W hpW hWloc, hP3 _ (hWloc hpW) subset_rfl] at h1
  omega

variable {b n C d₀ : ℕ} (hb : 0 < b) (hX : ∀ d, ∀ p ∈ X, DegLe ⊥ d (θ p) → ∃ N ≤ b * d ^ b, Cx (sp p) N)
  (hO : SpecialDimensionCountBound X θ sp Cx (δ + 1) n C) (hd : ∀ d, d ^ n ≤ C ^ n * (b * (D * z * d) ^ b) → d ≤ d₀)
include hz hζ hb hX hO hd

theorem point {p : A} (hp : p ∈ X) (hW : Optimal X (fm θ) Spc V (loc X θ (Kb K) p)) (hw : dim X (fm θ) (loc X θ (Kb K) p) = w)
    {c₀ : κ} (hc : θ p c₀ ≠ 0) {j : Fin w → κ} {s : Fin w → ℂ} (hj : rat θ c₀ p ∘ j = s) (hs : AlgebraicIndependent K s) :
    p ∈ {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} ∧ ¬ Jump X θ sp {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} p ∧
      DegLe (AdjoinedSubfield K ζ s) d₀ (θ p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, Cx (sp p) N := by
  classical
  subst hw hj
  have := hK.countable
  have hac := isAlgClosed_algebraicClosure K
  obtain ⟨r, t, ht, hG⟩ := exists_algebraicIndependent_gen_adjoinedSubfield hK hz hζ hs
  have hck : ∀ d, ∀ q ∈ X, DegLe (AdjoinedSubfield K ζ (rat θ c₀ p ∘ j)) d (θ q) → ∃ N ≤ b * (D * z * d) ^ b, Cx (sp q) N :=
    fun d q hq hdq => LeastSpecialComplexity.complexity_le_of_degLe f.fK2 f.fK3 f.fP2 hM hS (hX _) (fun x c G h1 ⟨L, a1, a2, a3⟩ h2 h3 => by
      obtain ⟨b1, b2⟩ := (gen_tower (B := Set.range x) hG ⟨L, a1, a2, by
        rintro _ ⟨i, rfl⟩
        simpa [h1] using a3 c i⟩).adjoin
      exact BoundedDegreeSpecialisation.spec f.specializationFact ht x _ G b1 b2 h2 h3) hq hdq
  have hpV : p ∈ {τ ∈ V | ∀ i, θ τ (j i) = (rat θ c₀ p ∘ j) i * θ τ c₀} :=
    ⟨hW.2.1 ⟨hp, fun _ _ h => h⟩, fun i => (div_mul_cancel₀ _ hc).symm⟩
  have hnj := f.fP6 A κ X θ 𝒯 Spc sp Cx ζ hM hS (Kb K) (countable_algebraicClosure K) hac V (hV.closed subset_Kb) p hp hW c₀ j hc
    (algebraicIndependent_Kb_iff.2 hs)
  have halg0 : ∀ c, rat θ c₀ p c ∈ algebraicClosure (AdjoinedSubfield K ζ (rat θ c₀ p ∘ j)) ℂ := fun c => by
    refine mem_algebraicClosure_of_not_algebraicIndependent_cons (K := Kb K) _
      (fun k hk => isAlgebraic_mono (le_adjoinedSubfield _) (mem_algebraicClosure_iff.1 hk)) (mem_adjoinedSubfield _) (algebraicIndependent_Kb_iff.2 hs) _ fun hi => ?_
    have hle := ((((f.fP2 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (Kb K) hac p hp).2 c₀ hc).2 _).2
      ⟨Fin.cons c j, by rw [Fin.comp_cons]; exact hi⟩
    omega
  obtain ⟨d, σ, hσE, hσd, hpd, hσpar⟩ := (f.complexAutOfAlgIndependent₂ _ (countable_adjoinedSubfield (rat θ c₀ p ∘ j))).2.2 κ (θ p) (hM.ne p hp) fun c₁ c => by
    rw [← LeastSpecialComplexity.rat_div_rat hc]
    exact mem_algebraicClosure_iff.1 (div_mem (halg0 c) (halg0 c₁))
  have hζE : ∀ i, σ i ζ = ζ := fun i => hσE i ζ (Subfield.subset_closure (.inl (.inr rfl)))
  choose q hq hqdim using fun i => hS.gal (σ i) (hζE i) p hp
  have hqV := fun i => ((((f.fP3 A κ X θ 𝒯 Spc sp Cx ζ hM hS).2.2 (σ i) (hζE i)).2 p (q i) (hq i)).2 _ (hσE i)).2 _
    ((hV.fibre _ (le_adjoinedSubfield _) c₀ j _ (mem_adjoinedSubfield _)).closed subset_rfl)
  have hinj : ∀ i i', Par (θ (q i)) (θ (q i')) → i = i' := fun i i' h =>
    hσpar i i' (par_of_par_of_par (hq i).2.2 (hq i').2.2 h)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨L, a1, a2, a3⟩ := hpd
  have hdp : 0 < d := Module.finrank_pos.trans_le a2
  have hD := hK.pos
  have hdd : d ≤ d₀ := hd d (by
    have := hO _ (hV.fibre ⊤ (Set.subset_univ _) c₀ j (rat θ c₀ p ∘ j) fun _ => trivial) (dim X (fm θ) (sp p))
      (b * (D * z * d) ^ b) (Finset.univ.image q) (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun i _ =>
        ⟨(hqV i).1.1 hpV, hqdim i, hck d _ (hq i).2.1 (degLe_of_par (hσd i) (hq i).2.2)⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg q (hinj i i' h))
      (Finset.forall_mem_image.2 fun i _ h => hnj ((hqV i).2 h))
    rwa [hcard] at this)
  exact ⟨hpV, hnj, ⟨L, a1, a2.trans hdd, a3⟩, hck d₀ p hp ⟨L, a1, a2.trans hdd, a3⟩⟩

theorem top_deg {W : Set A} (hW : Optimal X (fm θ) Spc V W) (hw : dim X (fm θ) W = w) :
    (∀ c : Fin (w + 2) → κ, ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ Form K ((Fintype.card κ + 1) * (z * d₀) + 1) P ∧
      ∀ τ ∈ W, eval (θ τ ∘ c) P = 0) ∧
    ∃ p ∈ X, IsLeast {S | Spc S ∧ W ⊆ S} (sp p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, Cx (sp p) N := by
  have hle := dim_le f hM hW.1
  obtain ⟨p, hp, rfl⟩ := exists_loc f hM hS hK hV hW
  have hac := isAlgClosed_algebraicClosure K
  have hbas : ∀ c₀, θ p c₀ ≠ 0 → ∃ j : Fin w → κ, AlgebraicIndependent K (rat θ c₀ p ∘ j) := fun c₀ hc =>
    (((((f.fP2 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (Kb K) hac p hp).2 c₀ hc).2 w).1 hw.ge).imp fun _ => algebraicIndependent_Kb_iff.1
  refine ⟨fun c => ?_, p, hp, ⟨⟨(hS.least p hp).1.1, ((f.fP3 A κ X θ 𝒯 Spc sp Cx ζ hM hS).2.1 (Kb K) hac p hp).1⟩,
    fun S h => (hS.least p hp).2 ⟨h.1, h.2 ⟨hp, fun _ _ h => h⟩⟩⟩, ?_⟩
  · have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) K), P ≠ 0 ∧ k ≤ (Fintype.card κ + 1) * (z * d₀) + 1 ∧
        P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap K ℂ) (rename c P)) = 0 := by
      by_cases hc : θ p (c 0) = 0
      · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
      obtain ⟨R, r1, r2, r3⟩ := exists_rel (A := K) (n := z * d₀) (rat θ (c 0) p) (hbas _ hc) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := (point f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.1
        exact gen_tower (gen_adjoinedSubfield hz hζ _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap K _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
        (c ∘ Fin.succ)
      obtain ⟨P, p1, p2, p3⟩ := exists_hom R r1
      refine ⟨_, P, p1, (r2.trans (Nat.mul_le_mul_right _ (by omega))).trans (Nat.le_succ _), p2, ?_⟩
      rw [← LeastSpecialComplexity.eval_rat_eq_zero_iff (p2.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← r3, ← p3]
      congr 2
      funext i
      exact Fin.cases (div_self hc) (fun _ => rfl) i
    obtain ⟨k, P, p1, p2, p3, p4⟩ := this
    refine ⟨map (algebraMap K ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)).2 p1,
      ⟨⟨k, p2, p3.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
    rw [← eval_rename, ← map_rename]
    exact hτ.2 _ ⟨k, _, p3.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact subset_Kb (Subtype.prop _), rfl⟩ p4
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := hbas c₀ hc
    exact (point f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.2

theorem top_card {n₀ : ℕ} (h₀ : 0 < d₀) (hn : ∀ a, a ^ n ≤ C ^ n * (b * (D * z * d₀) ^ b) → a ≤ n₀) (𝒮 : Finset (Set A))
    (h𝒮 : ∀ W ∈ 𝒮, Optimal X (fm θ) Spc V W) : 𝒮.card ≤ n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) := by
  classical
  have := hK.countable
  have hD := hK.pos
  have hac := isAlgClosed_algebraicClosure K
  have hKc : Countable (Kb K) := countable_algebraicClosure K
  have hζK : ζ ∈ Kb K := mem_algebraicClosure_iff.2
    ⟨_, (Polynomial.monic_X_pow_sub_C (1 : K) hz.ne').ne_zero, by simp [hζ]⟩
  have hP3 := (f.fP3 A κ X θ 𝒯 Spc sp Cx ζ hM hS).2.2
  choose tt htt using (f.automorphismFact _ hKc).2
  have key : ∀ W : 𝒮, ∃ (v : Fin (Fintype.card κ + 1) × κ × Σ w : Fin (Fintype.card κ + 1), Fin w → κ) (p : A), p ∈ X ∧
      loc X θ (Kb K) p = W ∧ dim X (fm θ) (sp p) = v.1 ∧ p ∈ {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} ∧
      ¬ Jump X θ sp {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} p ∧
      ∃ N ≤ b * (D * z * d₀) ^ b, Cx (sp p) N := fun ⟨W, hW⟩ => by
    have hW := h𝒮 W hW
    obtain ⟨p, hp, e⟩ := exists_loc f hM hS hK hV hW
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := ((((f.fP2 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (Kb K) hac p hp).2 c₀ hc).2 (dim X (fm θ) W)).1
      (by rw [e])
    obtain ⟨σ, hσK, hσt⟩ := (f.complexAutOfAlgIndependent₂ _ hKc).1 _ _ _ hj (htt _)
    obtain ⟨p', hconj, -⟩ := hS.gal σ (hσK ζ hζK) p hp
    have e' := (((hP3 σ (hσK ζ hζK)).2 p p' hconj).2 _ hσK).1.trans e
    obtain ⟨-, hp', a, ha, hpar⟩ := hconj
    have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun hpar c
    have h1 := point f hM hS hz hζ hK hV hb hX hO hd hp' (e' ▸ hW) (by rw [e']) (c₀ := c₀)
      (by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc)) (j := j) (funext fun i => by
        rw [← hσt i]
        simp only [Function.comp_apply, rat, hθ, map_div₀]
        exact mul_div_mul_left _ _ ha) (algebraicIndependent_Kb_iff.1 (htt _))
    exact ⟨(⟨_, Nat.lt_succ_of_le (dim_le f hM (hS.sub _ (hS.least p' hp').1.1).1)⟩, c₀,
      ⟨⟨_, Nat.lt_succ_of_le (dim_le f hM hW.1)⟩, j⟩), p', hp', e', rfl, h1.1, h1.2.1, h1.2.2.2⟩
  choose v p k1 k2 k3 k4 k5 k6 using key
  have hinj : ∀ W W', Par (θ (p W)) (θ (p W')) → W = W' := fun W W' h => Subtype.ext (by
    rw [← k2, ← k2]
    exact (((hP3 (RingEquiv.refl ℂ) rfl).2 _ _ ⟨k1 W, k1 W', h⟩).2 _ fun _ _ => rfl).1.symm)
  rw [← Fintype.card_coe]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := v) (fun _ _ => Finset.mem_univ _) n₀ fun u _ => hn _ ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · rw [← Finset.card_image_of_injective (f := p) _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩]
    exact hO _ (hV.fibre ⊤ (Set.subset_univ _) u.2.1 u.2.2.2 (tt u.2.2.1) fun _ => trivial) u.1 _ _
      (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ ⟨k4 W, k3 W, k6 W⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg p (hinj i i' h))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ k5 W)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun]
    generalize Fintype.card κ = m
    have : ∑ x : Fin (m + 1), m ^ (x : ℕ) ≤ (m + 1) * (m + 1) ^ m := by
      refine (Finset.sum_le_card_nsmul _ _ ((m + 1) ^ m) fun x _ => ?_).trans (by simp)
      exact (Nat.pow_le_pow_left (Nat.le_succ m) _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.lt_succ_iff.1 x.2))
    calc _ ≤ (m + 1) * ((m + 1) * ((m + 1) * (m + 1) ^ m)) := by gcongr; omega
      _ = _ := by ring

end SiegelEffective.FT
