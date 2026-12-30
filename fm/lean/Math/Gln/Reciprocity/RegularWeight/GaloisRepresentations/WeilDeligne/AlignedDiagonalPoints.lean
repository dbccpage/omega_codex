import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FrobeniusDegreeKernel
section

open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.TriangularMinors

namespace PhiModuleTheory.P.AlignedDiagonalPoints
noncomputable section
open A1 SubdivisionCharacterProduct
variable {p : ℕ} [Fact p.Prime] {n N : ℕ}
theorem gSum_sum {ι : Type} (s : Finset ι) (Λ : ι → Fin n → ℤ) (k) :
    gSum (fun l => ∑ i ∈ s, Λ i l) k = ∑ i ∈ s, gSum (Λ i) k := Finset.sum_comm
theorem inPolytope_sum_and_tight_sum_iff {ι : Type} (s : Finset ι) (Λ r : ι → Fin n → ℤ) (h : ∀ i, InP (Λ i) (r i)) :
    InP (fun l => ∑ i ∈ s, Λ i l) (fun l => ∑ i ∈ s, r i l) ∧
    ∀ I, Tight (fun l => ∑ i ∈ s, Λ i l) (fun l => ∑ i ∈ s, r i l) I ↔ ∀ i ∈ s, Tight (Λ i) (r i) I := by
  refine ⟨⟨?_, fun I => ?_⟩, fun I => ?_⟩
  · rw [Finset.sum_comm, Finset.sum_comm (f := fun l i => Λ i l)]
    exact Finset.sum_congr rfl fun i _ => (h i).1
  · rw [gSum_sum, Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => (h i).2 I
  · rw [Tight, gSum_sum, Finset.sum_comm, eq_comm, Finset.sum_eq_sum_iff_of_le fun i _ => (h i).2 I]
    simp only [Tight, eq_comm]
theorem step_tr {J J' : Type} {e : J' → J} (he : Function.Bijective e) {τ : J → J} {τ' : J' → J'}
    (c : ∀ ψ, e (τ' ψ) = τ (e ψ)) {q : ℕ} {Λ r r' : J → Fin n → ℤ} (h : Step q τ Λ r r') :
    Step q τ' (Λ ∘ e) (r ∘ e) (r' ∘ e) := by
  obtain ⟨h1, h2, ψ, ψ', x, y, a, b, rfl⟩ := h
  obtain ⟨ψ', rfl⟩ := he.2 ψ'
  refine ⟨fun _ => h1 _, fun _ => h2 _, τ' ψ', ψ', x, y, rfl, b, funext fun z => ?_⟩
  rw [← a, ← c]
  simp only [Function.comp, Pi.add_apply, Pi.sub_apply, Pi.single_apply, he.1.eq_iff]

def inverseRestrictedEmbedding (E : PadicCoeffField p) (γ : Γ p) : Sg E := (γ⁻¹ : Γ p).toAlgHom.comp E.val
theorem apply_sgOf_eq (E : PadicCoeffField p) (γ : Γ p) (a : E) : γ (inverseRestrictedEmbedding E γ a) = a := γ.apply_symm_apply _

theorem core (hPo : Pol) (hL : LettersLemma) (hM : Mvp) (hV : Vert) (hE : EndpointWithWeights p) (hC : Cyc p) (E : PadicCoeffField p)
    [FiniteDimensional ℚ_[p] E] (hne : ∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ) (lam : Sg E → Fin n → ℕ)
    (anti : ∀ σ, StrictAnti (lam σ)) (w w' : Sg E → Equiv.Perm (Fin n))
    (hT : ∀ I, (∀ σ, Low (fun l => (lam σ ((w σ)⁻¹ l) : ℤ)) I) ↔ ∀ σ, Low (fun l => (lam σ ((w' σ)⁻¹ l) : ℤ)) I) :
    ∃ (η η' : Fin n → Γ p → (Qp p)ˣ) (H H' : Subgroup (Γ p)),
      Chr H η (fun γ l => lam (inverseRestrictedEmbedding E γ) ((w (inverseRestrictedEmbedding E γ))⁻¹ l)) ∧
      Chr H' η' (fun γ l => lam (inverseRestrictedEmbedding E γ) ((w' (inverseRestrictedEmbedding E γ))⁻¹ l)) ∧ Rel (dgL η) (dgL η') := by
  have B := bas p
  have T := coeffAinfFacts_holds p
  have P := pts T smithF B.C (bdRPlusProperties_holds p)
  have M := mov' p
  have AL := attachedRepresentationLaws_of_Bas_FS B fs
  have := valRing (p := p) fl1
  have := T.fin E inferInstance
  obtain ⟨X⟩ := T.step E
  obtain ⟨N, st, rfl⟩ := ex_st lam fun σ => (anti σ).antitone
  obtain ⟨z, z1, z2⟩ := ex_pt fl1 (hC.1 E inferInstance).1 X st fun _ i => w (st i).1
  obtain ⟨t, v, t1, rfl, t3⟩ := P.dg E X n N st w z z1
  obtain ⟨δ, hδ⟩ := mkDat fl1 ai B.M B.D _ E n _ _ _ (B.N.fin E inferInstance).1 (M.ex E X n N st t t1 z2) t1.2
  obtain ⟨ρ, hρ⟩ := (AL.ex E E le_rfl n _ δ inferInstance).1
  have a1 : IsAttachedToMatrix (lamOf n st) (X.mat st t) ρ := ⟨δ, hδ, hρ⟩
  obtain ⟨η, H, r1, c1⟩ := hE E X n N st w t v ρ t1 z2 t3 a1
  let R : (Sg E → Equiv.Perm (Fin n)) → SpecialFibreComponents E → Fin n → ℤ := fun W ψ l =>
    ∑ σ with ψ = X.j σ, (lamOf n st σ ((W σ)⁻¹ l) : ℤ)
  have an : ∀ σ, StrictAnti fun l => (lamOf n st σ l : ℤ) := fun σ a b h => Int.ofNat_lt.2 (anti σ h)
  have hR := fun (W : Sg E → Equiv.Perm (Fin n)) (ψ : SpecialFibreComponents E) =>
    inPolytope_sum_and_tight_sum_iff (Finset.univ.filter fun σ => ψ = X.j σ) (fun σ l => (lamOf n st σ l : ℤ))
      (fun σ l => (lamOf n st σ ((W σ)⁻¹ l) : ℤ)) fun σ => (hV n _ (W σ) (an σ)).1
  have tt : ∀ (W : Sg E → Equiv.Perm (Fin n)) I, (∀ ψ, Tight (R 1 ψ) (R W ψ) I) ↔
      ∀ σ, Low (fun l => (lamOf n st σ ((W σ)⁻¹ l) : ℤ)) I := fun W I =>
    ⟨fun h σ => ((hV n _ (W σ) (an σ)).2 I).1 (((hR W _).2 I).1 (h (X.j σ)) σ (by simp)),
      fun h ψ => ((hR W ψ).2 I).2 fun σ _ => ((hV n _ (W σ) (an σ)).2 I).2 (h σ)⟩
  obtain ⟨m, m0, hs⟩ := hPo p n (SpecialFibreComponents E) frobeniusInvComponent (R 1) (R w) (R w') (Fact.out : p.Prime).two_le
    (hC.1 E inferInstance).1 (hC.1 E inferInstance).2 hne
    (fun ψ a b h => Finset.sum_lt_sum_of_nonempty (by
      obtain ⟨σ, hσ⟩ := j_surj fl1 X ψ
      exact ⟨σ, by simpa using hσ⟩) fun σ _ => an σ h)
    (fun ψ => (hR w ψ).1) (fun ψ => (hR w' ψ).1) fun I => by rw [tt, tt, hT]
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨E', _, hE', X', b, u, b1, b2, b3, b4, -, pt2, q4, sol⟩ := exists_subdivision_character_product B.D B.N T M X st t ρ t1 a1 m
  obtain ⟨z₂, r2, r3⟩ := exists_isDiagonal_subdivision hE' X X' b u st t (fun _ i => w (st i).1) z1
  obtain ⟨g, hg⟩ := z2
  have sol2 : (X'.sf n (stS b st)).Sol (tupleReduction X' _ (tS m hE' u st t)) :=
    ⟨fun ψ => g (AlgHom.comp ψ (inc hE')), sol g hg⟩
  have f' := T.fin E' inferInstance
  have : Finite (X'.sf n (stS b st)).J := f'
  have cc : ∀ W : Sg E → Equiv.Perm (Fin n), cs (X'.sf n (stS b st)) (fun ψ k => ψ = X'.j (stS b st k).1)
      (fun _ k => W (st k.divNat).1) = (((m + 1 : ℕ) : ℤ) • R W) ∘ fun ψ : SpecialFibreComponents E' => ψ.comp (inc hE') := fun W => by
    refine funext fun ψ : SpecialFibreComponents E' => funext fun l => ?_
    have a : ∀ σ c, ψ = X'.j (b (σ, c)) ↔ AlgHom.comp ψ (inc hE') = X.j σ := fun σ c =>
      ⟨fun e => e ▸ b1 σ c, fun e => b2.1 (e.trans (b1 σ c).symm)⟩
    simp only [cs, stS, XiGeneratorFamily.sf]
    rw [funext fun k : Fin (N * (m + 1)) => propext (a (st k.divNat).1 k.modNat), cT_divNat_eq_mul (m + 1) (fun i => AlgHom.comp ψ (inc hE') = X.j (st i).1) (fun i => (st i).2) fun i => W (st i).1,
      cT_eq_sum_lamOf]
    simp [R]
  obtain ⟨z₃, y1, y2, y3⟩ := related_of_reflTransGen_step (X'.sf n (stS b st)) hL hM (p := p) (X'.act' fl1 _)
    (hC.1 E' inferInstance).1 (Associated.refl _) (fun ψ h => hne (AlgHom.comp ψ (inc hE'))
      (congrArg (fun ψ : SpecialFibreComponents E' => ψ.comp (inc hE')) h))
    (fun _ k => w (st k.divNat).1) (fun _ k => w' (st k.divNat).1) (by
      rw [cc w, cc w', show (fun _ _ => 1) = fun _ (k : Fin (N * (m + 1))) =>
        (1 : Sg E → Equiv.Perm (Fin n)) (st k.divNat).1 from rfl, cc 1]
      exact hs.lift (· ∘ fun ψ : SpecialFibreComponents E' => ψ.comp (inc hE')) fun _ _ h => step_tr b2 (fun _ => rfl) h)
    z₂ r2 (r3.sol _ sol2)
  let W' : Sg E' → Equiv.Perm (Fin n) := fun σ' => w' (σ'.comp (IntermediateField.inclusion hE'))
  obtain ⟨t₃, v₃, x1, x2, x3⟩ := P.dg E' X' n _ (stS b st) W' z₃ (by simpa only [W', stS, b3] using y1)
  obtain ⟨t₄, x4, x5, x6⟩ := path P M X' _ (.head (.inl r3) y3) ρ ⟨_, pt2, rfl, q4⟩
  obtain ⟨η', H', r2, c2⟩ := hE E' X' n _ _ W' t₃ v₃ ρ x1 (x2 ▸ y2) x3 ((M.fam E' X' n _ _ t₄ t₃ x4 x1
    (by rw [x5, x2]; exact SpecialFibreDatum.isFamilyEndpoints_refl _ y2) ρ).1 x6)
  refine ⟨η, η', H, H', fun l => ⟨(c1 l).1, fun γ => (c1 l).2 γ _ (apply_sgOf_eq E γ)⟩,
    fun l => ⟨(c2 l).1, fun γ => ?_⟩, (AL.symm _ _ _ r1).trans r2⟩
  have := (c2 l).2 γ _ (apply_sgOf_eq E' γ)
  rw [b4] at this
  exact this
end
end PhiModuleTheory.P.AlignedDiagonalPoints
end
section

open scoped Matrix Classical
open PadicHodge

namespace PhiModuleTheory.P.PermutationAlignment
noncomputable section
open AlignedDiagonalPoints
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)} {χ : Fin n → Γ p → (Qp p)ˣ} {a : Γ p → Fin n → ℤ}
theorem low_eq {a : Fin n → ℤ} {I I' : Finset (Fin n)} (h : Low a I) (h' : Low a I') (c : I.card = I'.card) :
    I = I' := by
  refine Finset.eq_of_subset_of_card_le (fun i hi => by_contra fun hi' => ?_) c.ge
  have : I' ⊂ I := ⟨fun j hj => by_contra fun hj' => (h i hi j hj').not_gt (h' j hj i hi'), fun k => hi' (k hi)⟩
  exact (Finset.card_lt_card this).ne' c
theorem low_comp {a : Fin n → ℤ} {I : Finset (Fin n)} (π : Equiv.Perm (Fin n)) :
    Low (fun l => a (π l)) I ↔ Low a (I.map π.toEmbedding) := by
  constructor
  · intro h i hi j hj
    obtain ⟨i, rfl⟩ := π.surjective i
    obtain ⟨j, rfl⟩ := π.surjective j
    exact h i (by simpa using hi) j (by simpa using hj)
  · exact fun h i hi j hj => h _ (by simpa using hi) _ (by simpa using hj)
theorem ex_perm {a a' : Fin n → ℤ} (h : Function.Injective a) (e : Set.range a = Set.range a') :
    ∃ π : Equiv.Perm (Fin n), ∀ l, a' (π l) = a l := by
  choose f hf using fun l => (e ▸ Set.mem_range_self l : a l ∈ Set.range a')
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun x y k => h (by rw [← hf, ← hf, k])), hf⟩
theorem chr_dep (h : Chr H χ a) (γ : Γ p) {g} (hg : g ∈ H) : a (γ * g) = a γ := funext fun l => by
  have h1 := (h l).2 (γ * g) (a γ l)
  rw [(local_admissibility_laws p).dep _ _ _ γ g hg, ← (h l).2 γ, Multiset.count_singleton_self, Multiset.count_singleton] at h1
  by_contra c
  rw [if_neg (Ne.symm c)] at h1
  exact zero_ne_one h1
theorem chr_tw (h : Chr H χ a) (c : ℤ) : Chr H (fun l g => epsL g ^ (-c) * χ l g) fun γ l => a γ l + c := fun l => by
  have Tw := (local_admissibility_laws p).twist 1 H (dgL fun _ => χ l) _ (-c) fun g _ => tateTwist_val (-c) _ g
  rw [tateTwist_diagonal] at Tw
  refine ⟨Tw.1 (h l).1, fun γ i => ?_⟩
  rw [Tw.2.2.2, ← (h l).2 γ, Multiset.count_singleton, Multiset.count_singleton]
  exact if_congr (by beta_reduce; omega) rfl rfl
theorem chr_bdd (h : Chr H χ a) : ∃ c : ℤ, ∀ γ l, 0 ≤ a γ l + c := by
  choose c hc using fun l => weights_bdd (local_admissibility_laws p) (h l).1
  refine ⟨∑ l, c l, fun γ l => ?_⟩
  have h1 := (hc l γ (a γ l) (by rw [← (h l).2 γ]; simp)).1
  have h2 : (c l : ℤ) ≤ ∑ l, (c l : ℤ) :=
    Finset.single_le_sum (f := fun l => (c l : ℤ)) (by simp) (Finset.mem_univ l)
  omega
theorem chr_int (h : Chr H χ a) : IsIntegralRepOn H (dgL χ) := fun g hg i j => by
  by_cases e : i = j
  · obtain ⟨X, hX⟩ := (trans p).lat 1 H _ (h j).1.1
    have h1 := hX g hg 0 0
    have h2 : (X * X⁻¹).val 0 0 = 1 := by rw [mul_inv_cancel]; simp
    simp only [Units.val_mul, mul_apply_fin_one₂] at h1 h2
    rw [mul_right_comm, h2, one_mul] at h1
    simpa [dgL, e] using h1
  · simp [dgL, e]
theorem rel_perm (ho : IsOpen (H : Set (Γ p))) (h : Chr H χ a) (π : Equiv.Perm (Fin n)) :
    Rel (dgL fun l => χ (π l)) (dgL χ) := by
  have h' : Chr H (fun l => χ (π l)) fun γ l => a γ (π l) := fun l => h (π l)
  refine .single (.inl ⟨H, pmU _ π, (((local_admissibility_laws p).diag n H _ ho).1).2 fun l => (h' l).1, chr_int h', chr_int h,
    fun g _ => ?_⟩)
  rw [eq_mul_inv_iff_mul_eq]
  refine Units.ext ?_
  have := permMatrix_mul_diagonal π fun l => (χ (π l) g : Qp p)
  simpa [dgL, pmU] using this.symm

theorem pos (hPo : Pol) (hL : LettersLemma) (hM : Mvp) (hV : Vert) (hE : EndpointWithWeights p) (hC : Cyc p) (hS : Same p)
    (ho : IsOpen (H : Set (Γ p))) {χ' a'} (h : Chr H χ a) (h' : Chr H χ' a') (h0 : ∀ γ l, 0 ≤ a γ l)
    (inj : ∀ γ, Function.Injective (a γ)) (rg : ∀ γ, Set.range (a γ) = Set.range (a' γ))
    (br : ∀ I, (∀ γ, Low (a γ) I) ↔ ∀ γ, Low (a' γ) I) : Rel (dgL χ) (dgL χ') := by
  obtain ⟨E, _, e1, e2⟩ := hC.2 H ho
  have ex : ∀ σ : Sg E, ∃ γ : Γ p, inverseRestrictedEmbedding E γ = σ := fun σ =>
    ⟨(AlgEquiv.ofBijective (σ.liftNormal (Qp p)) (AlgHom.normal_bijective ℚ_[p] _ _ _))⁻¹,
      AlgHom.ext fun x => σ.liftNormal_commutes (Qp p) x⟩
  choose c hc using ex
  have dep : ∀ γ, ∃ g ∈ H, γ = c (inverseRestrictedEmbedding E γ) * g := fun γ =>
    ⟨(c (inverseRestrictedEmbedding E γ))⁻¹ * γ, e1 (inverseRestrictedEmbedding E γ) _ fun x => by
      rw [AlgEquiv.mul_apply, apply_sgOf_eq]
      exact congrArg (fun σ : Sg E => σ x) (hc (inverseRestrictedEmbedding E γ)), by simp⟩
  have d1 : ∀ γ, a γ = a (c (inverseRestrictedEmbedding E γ)) := fun γ => by
    obtain ⟨g, hg, e⟩ := dep γ
    exact (congrArg a e).trans (chr_dep h _ hg)
  have d2 : ∀ γ, a' γ = a' (c (inverseRestrictedEmbedding E γ)) := fun γ => by
    obtain ⟨g, hg, e⟩ := dep γ
    exact (congrArg a' e).trans (chr_dep h' _ hg)
  let w : Sg E → Equiv.Perm (Fin n) := fun σ => Tuple.sort fun l => -a (c σ) l
  let lam : Sg E → Fin n → ℕ := fun σ i => (a (c σ) (w σ i)).toNat
  have la : ∀ σ i, (lam σ i : ℤ) = a (c σ) (w σ i) := fun σ i => Int.toNat_of_nonneg (h0 _ _)
  choose τ hτ using fun σ => ex_perm (inj (c σ)) (rg _)
  have k1 : ∀ σ l, (lam σ ((w σ)⁻¹ l) : ℤ) = a (c σ) l := fun σ l => by simp [la]
  have k2 : ∀ σ l, (lam σ ((τ σ * w σ)⁻¹ l) : ℤ) = a' (c σ) l := fun σ l => by simp [la, ← hτ]
  obtain ⟨η, η', U, U', c1, c2, r⟩ := core hPo hL hM hV hE hC E e2 lam (fun σ i j hij => by
      have m1 : -a (c σ) (w σ i) ≤ -a (c σ) (w σ j) := Tuple.monotone_sort (fun l => -a (c σ) l) hij.le
      have m2 : a (c σ) (w σ i) ≠ a (c σ) (w σ j) := fun e => hij.ne ((w σ).injective (inj _ e))
      have := la σ i; have := la σ j
      omega) w (fun σ => τ σ * w σ) fun I => by
    simp only [k1, k2]
    exact ⟨fun k σ => (br I).1 (fun γ => d1 γ ▸ k _) _, fun k σ => (br I).2 (fun γ => d2 γ ▸ k _) _⟩
  simp only [k1, k2, ← d1, ← d2] at c1 c2
  exact ((hS n _ _ _ _ _ h c1).trans r).trans (hS n _ _ _ _ _ c2 h')

theorem pdp (hPo : Pol) (hL : LettersLemma) (hM : Mvp) (hV : Vert) (hE : EndpointWithWeights p) (hC : Cyc p) (hS : Same p) :
    PDp p := by
  intro n H χ χ' a a' h h' inj rg br
  rcases n with _ | n
  · rw [Subsingleton.elim χ χ']; exact .refl
  have ho := (h 0).1.1.1
  obtain ⟨π, hπ⟩ := ex_perm (inj 1) (rg 1)
  obtain ⟨c, hc⟩ := chr_bdd h
  have h'' : Chr H (fun l => χ' (π l)) fun γ l => a' γ (π l) := fun l => h' (π l)
  have := (pos hPo hL hM hV hE hC hS ho (chr_tw h c) (chr_tw h'' c) hc
    (fun γ i j e => inj γ (add_right_cancel e)) (fun γ => ?_) fun I => ?_).tw (local_admissibility_laws p) (- -c)
  · rw [← tateTwist_diagonal, ← tateTwist_diagonal, tateTwist_neg_tateTwist, tateTwist_neg_tateTwist] at this
    exact this.trans (rel_perm ho h' π)
  · change Set.range ((· + c) ∘ a γ) = Set.range ((· + c) ∘ a' γ ∘ π)
    rw [Set.range_comp, Set.range_comp, π.surjective.range_comp, rg]
  · simp only [Low, add_lt_add_iff_right]
    have e1 : (fun l => a' 1 (π l)) = a 1 := funext hπ
    constructor
    · intro k γ
      obtain ⟨I', i1, i2⟩ := (br _).1 ⟨I, rfl, k⟩
      have : I.map π.toEmbedding = I' := low_eq ((low_comp π).1 (e1 ▸ k 1)) (i2 1) (by simp [i1])
      exact (low_comp π).2 (this ▸ i2 γ)
    · intro k γ
      obtain ⟨I', i1, i2⟩ := (br _).2 ⟨_, rfl, fun γ => (low_comp π).1 (k γ)⟩
      have : I = I' := low_eq (e1 ▸ k 1) (i2 1) (by simp [i1])
      exact this ▸ i2 γ
end
end PhiModuleTheory.P.PermutationAlignment
end
section

open Polynomial PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TotallyRealModularity.FontaineLaffaille.e
open scoped Classical

namespace PhiModuleTheory.G.FrobeniusAtLevel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem frob_lvl {n : ℕ} (n0 : 0 < n) : ∃ Fr : Γ p, ∀ z : Fl p, z ^ p ^ n = z → σF Fr z = z ^ p := by
  obtain ⟨N, y, hN, N0, hy, hb⟩ := ex_root (p := p) n0
  obtain ⟨ω, F, G, pω, hFG, hF, hg, hc, hr⟩ := core N0 hy hb
  obtain ⟨Fr, hFr⟩ := hc (ω ^ p) (hr p (by
    have : tm (y ^ p) = φA (tm y) := (frobenius_teichmuller_ainf₂ y).symm
    rw [this, aeval_algHom_apply, hF, map_zero]))
  have hFr' : σF Fr y = y ^ p := (hg Fr p).2 hFr
  refine ⟨Fr, fun z hz => ?_⟩
  by_cases z0 : z = 0
  · subst z0; simp [(Fact.out : p.Prime).ne_zero]
  have hzN : z ^ N = 1 := by
    have : z ^ N * z = 1 * z := by rw [← pow_succ, hN, hz, one_mul]
    exact mul_right_cancel₀ z0 this
  have : NeZero N := ⟨N0.ne'⟩
  obtain ⟨k, -, rfl⟩ := hy.eq_pow_of_pow_eq_one hzN
  rw [map_pow, hFr', ← pow_mul, ← pow_mul, mul_comm]

theorem clo (z : Fl p) (hz : IsFrobeniusPeriodic z) (c : Fl p) : IsClosed {g : Γ p | σF g z = c} := by
  obtain ⟨n, h1, h2⟩ := hz
  obtain ⟨U, hU, h⟩ := ((PadicHodge.fl1 (p := p)).pi0_fix z n h1 h2).2
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun g0 hg0 => ?_)
  refine ⟨(fun g => g0⁻¹ * g) ⁻¹' U, fun g hg => ?_, hU.preimage (continuous_const.mul continuous_id),
    by simp⟩
  have e : g = g0 * (g0⁻¹ * g) := by group
  show σF g z ≠ c
  have h' : σF (g0⁻¹ * g) z = z := h _ hg
  rw [e, σF_mul, h']; exact hg0

theorem ex_frob : ∃ Fr : Γ p, ∀ z, IsFrobeniusPeriodic z → σF Fr z = z ^ p := by
  let t : ℕ → Set (Γ p) := fun m => ⋂ z ∈ {z : Fl p | z ^ p ^ (m.factorial) = z}, {g | σF g z = z ^ p}
  have htd : ∀ m, t (m + 1) ⊆ t m := fun m g hg => Set.mem_iInter₂.2 fun z hz => Set.mem_iInter₂.1 hg z (by
    show z ^ p ^ (m + 1).factorial = z
    rw [Nat.factorial_succ, mul_comm]; exact PadicHodge.pow_fix hz _)
  have htn : ∀ m, (t m).Nonempty := fun m =>
    let ⟨Fr, h⟩ := frob_lvl (p := p) (Nat.factorial_pos m); ⟨Fr, Set.mem_iInter₂.2 fun z hz => h z hz⟩
  have htc : ∀ m, IsClosed (t m) := fun m =>
    isClosed_biInter fun z hz => clo z ⟨m.factorial, Nat.factorial_pos m, hz⟩ _
  obtain ⟨Fr, hFr⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htc 0).isCompact htc
  refine ⟨Fr, fun z ⟨n, h1, h2⟩ => ?_⟩
  have hz : z ^ p ^ n.factorial = z := by rw [← Nat.mul_factorial_pred h1.ne']; exact PadicHodge.pow_fix h2 _
  exact Set.mem_iInter₂.1 (Set.mem_iInter.1 hFr n) z hz

end
end PhiModuleTheory.G.FrobeniusAtLevel
end
