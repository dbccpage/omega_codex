import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.AlternatingMapExtension
open Equiv
variable {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] {R b : ℕ}

def strictMonoTuples (b R : ℕ) : Finset (Fin b → Fin R) := Finset.univ.filter fun e : Fin b → Fin R => StrictMono e

def alternatingOfStrictMonoValues (f : (Fin b → Fin R) → M) : (Fin R → Λ) [⋀^Fin b]→ₗ[Λ] M :=
  ∑ E ∈ strictMonoTuples b R, (LinearMap.toSpanSingleton Λ M (f E)).compAlternatingMap
    ((Matrix.detRowAlternating (R := Λ) (n := Fin b)).compLinearMap (LinearMap.funLeft Λ Λ E))

theorem sum_alt_apply {A : Type} (s : Finset A) (f : A → (Fin R → Λ) [⋀^Fin b]→ₗ[Λ] M)
    (v : Fin b → (Fin R → Λ)) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

theorem alternatingOfStrictMonoValues_apply (f : (Fin b → Fin R) → M) (u : Fin b → Fin R → Λ) :
    alternatingOfStrictMonoValues f u = ∑ E ∈ strictMonoTuples b R, (Matrix.det (Matrix.of fun i j => u i (E j))) • f E := by
  unfold alternatingOfStrictMonoValues
  rw [sum_alt_apply]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply,
    LinearMap.toSpanSingleton_apply]
  rfl

theorem det_std (E E' : Fin b → Fin R) (hE : StrictMono E) (hE' : StrictMono E') :
    Matrix.det (Matrix.of fun i j => (Pi.single (E i) (1 : Λ) : Fin R → Λ) (E' j)) = if E' = E then 1 else 0 := by
  split_ifs with h
  · subst h
    have : (Matrix.of fun i j => (Pi.single (E' i) (1 : Λ) : Fin R → Λ) (E' j)) = 1 := by
      ext i j
      simp only [Matrix.of_apply, Matrix.one_apply, Pi.single_apply, hE'.injective.eq_iff]
      split_ifs <;> simp_all [eq_comm]
    rw [this, Matrix.det_one]
  · have hex : ∃ i, ∀ j, E' j ≠ E i := by
      by_contra hc
      push Not at hc
      apply h
      have hsub : Finset.univ.image E ⊆ Finset.univ.image E' := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, hj⟩ := hc i
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
      have hcard : (Finset.univ.image E').card ≤ (Finset.univ.image E).card := by
        rw [Finset.card_image_of_injective _ hE.injective, Finset.card_image_of_injective _ hE'.injective]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hr : Set.range E' = Set.range E := by
        have := congrArg (fun s : Finset (Fin R) => (s : Set (Fin R))) heq
        simpa [Finset.coe_image] using this.symm
      exact (hE'.range_inj hE).1 hr
    obtain ⟨i, hi⟩ := hex
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [Pi.single_apply, hi j]

theorem alternatingOfStrictMonoValues_single (f : (Fin b → Fin R) → M) (E : Fin b → Fin R) (hE : StrictMono E) :
    alternatingOfStrictMonoValues (Λ := Λ) f (fun i => Pi.single (E i) 1) = f E := by
  rw [alternatingOfStrictMonoValues_apply, Finset.sum_eq_single E]
  · rw [det_std E E hE hE, if_pos rfl, one_smul]
  · intro E' hE' hne
    rw [det_std E E' hE (Finset.mem_filter.1 hE').2, if_neg hne, zero_smul]
  · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE⟩) h

theorem alternatingOfStrictMonoValues_eq_self (Ψ : (Fin R → Λ) [⋀^Fin b]→ₗ[Λ] M) :
    alternatingOfStrictMonoValues (fun E => Ψ (fun i => Pi.single (E i) 1)) = Ψ := by
  refine (Pi.basisFun Λ (Fin R)).ext_alternating fun w hw => ?_
  simp only [Pi.basisFun_apply]
  have hE : StrictMono (w ∘ Tuple.sort w) :=
    (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)
  have hv : (fun i => Pi.single (w i) (1 : Λ) : Fin b → Fin R → Λ) =
      (fun i => Pi.single ((w ∘ Tuple.sort w) i) 1) ∘ ⇑(Tuple.sort w)⁻¹ := by
    funext i; simp
  rw [hv, AlternatingMap.map_perm, AlternatingMap.map_perm, alternatingOfStrictMonoValues_single _ _ hE]

variable {V : Type} [AddCommGroup V] [Module Λ V] {r : ℕ}

def basisMultilinearExtension (B : Module.Basis (Fin r) Λ V) (ψ : (Fin r → ℤ) [⋀^Fin b]→ₗ[ℤ] M) :
    MultilinearMap Λ (fun _ : Fin b => V) M :=
  ∑ w : Fin b → Fin r, (LinearMap.toSpanSingleton Λ M (ψ fun j => Pi.single (w j) 1)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap fun j => B.coord (w j))

theorem basisMultilinearExtension_apply (B : Module.Basis (Fin r) Λ V) (ψ : (Fin r → ℤ) [⋀^Fin b]→ₗ[ℤ] M) (u : Fin b → V) :
    basisMultilinearExtension B ψ u = ∑ w : Fin b → Fin r, (∏ j, B.coord (w j) (u j)) • ψ (fun j => Pi.single (w j) 1) := by
  simp [basisMultilinearExtension]

theorem basisMultilinearExtension_eq_zero_of_eq (B : Module.Basis (Fin r) Λ V) (ψ : (Fin r → ℤ) [⋀^Fin b]→ₗ[ℤ] M) (u : Fin b → V)
    (i j : Fin b) (hu : u i = u j) (hij : i ≠ j) : basisMultilinearExtension B ψ u = 0 := by
  rw [basisMultilinearExtension_apply]
  have hus : ∀ k, u (Equiv.swap i j k) = u k := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simp [hu]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hu]
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  refine Finset.sum_involution (fun w _ => w ∘ Equiv.swap i j) (fun w _ => ?_) (fun w _ hne => ?_)
    (fun w _ => Finset.mem_univ _) (fun w _ => ?_)
  · have hp : (∏ k, B.coord ((w ∘ Equiv.swap i j) k) (u k)) = ∏ k, B.coord (w k) (u k) := by
      rw [← Equiv.prod_comp (Equiv.swap i j) (fun k => B.coord (w k) (u k))]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Function.comp_apply, hus]
    have hs : ψ (fun k => Pi.single ((w ∘ Equiv.swap i j) k) 1) = -ψ (fun k => Pi.single (w k) 1) := by
      have := ψ.map_swap (fun k => (Pi.single (w k) 1 : Fin r → ℤ)) hij
      simpa [Function.comp_def] using this
    rw [hp, hs, smul_neg, add_neg_cancel]
  · intro heq
    apply hne
    have hw : w i = w j := by
      have := congrFun heq i
      simpa using this.symm
    rw [ψ.map_eq_zero_of_eq (fun k => (Pi.single (w k) 1 : Fin r → ℤ)) (by simp [hw]) hij, smul_zero]
  · funext k; simp

def extA (B : Module.Basis (Fin r) Λ V) (ψ : (Fin r → ℤ) [⋀^Fin b]→ₗ[ℤ] M) : V [⋀^Fin b]→ₗ[Λ] M :=
  { basisMultilinearExtension B ψ with map_eq_zero_of_eq' := fun u i j hu hij => basisMultilinearExtension_eq_zero_of_eq B ψ u i j hu hij }

theorem extA_apply (B : Module.Basis (Fin r) Λ V) (ψ : (Fin r → ℤ) [⋀^Fin b]→ₗ[ℤ] M) (u : Fin b → V) :
    extA B ψ u = basisMultilinearExtension B ψ u := rfl

theorem extA_basis (B : Module.Basis (Fin r) Λ V) (ψ : (Fin r → ℤ) [⋀^Fin b]→ₗ[ℤ] M) (w : Fin b → Fin r) :
    extA B ψ (fun j => B (w j)) = ψ (fun j => Pi.single (w j) 1) := by
  rw [extA_apply, basisMultilinearExtension_apply, Finset.sum_eq_single w]
  · simp [Module.Basis.coord_apply]
  · intro w' _ hne
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_smul]
    simp [Module.Basis.coord_apply, Ne.symm hj]
  · simp

end WeightedShifting.AlternatingMapExtension
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.CoboundaryGluing
variable {G G' A B : Type} [Group G] [Group G'] [AddCommGroup A] [AddCommGroup B]

def dA (act : G → A →+ A) (n : ℕ) (f : (Fin n → G) → A) (g : Fin (n + 1) → G) : A :=
  act (g 0) (f fun i => g i.succ) + ∑ j : Fin (n + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) • f (Fin.contractNth j (· * ·) g)

def IsAdditiveCoboundary (act : G → A →+ A) : (n : ℕ) → ((Fin n → G) → A) → Prop
  | 0, f => f = 0
  | n + 1, f => ∃ v, dA act n v = f

theorem neg_one_pow_smul' {R : Type} [CommRing R] [Module R A] (m : ℕ) (v : A) :
    (-1 : R) ^ m • v = (-1 : ℤ) ^ m • v := by
  rcases Nat.even_or_odd m with h | h <;> simp [h.neg_one_pow]

theorem dG_eq_dA {R : Type} [CommRing R] [Module R A] (ρ : Representation R G A) (n : ℕ) (f : (Fin n → G) → A) :
    ArithmeticGroupCohomology.LerayHirschCup.dG ρ n f = dA (fun g => (ρ g).toAddMonoidHom) n f := by
  funext g
  simp only [ArithmeticGroupCohomology.LerayHirschCup.dG, dA, neg_one_pow_smul']
  rfl

theorem contractNth_map_hom (φ : G' →* G) {n : ℕ} (j : Fin (n + 1)) (γ : Fin (n + 1) → G') (i : Fin n) :
    Fin.contractNth j (· * ·) (fun k => φ (γ k)) i = φ (Fin.contractNth j (· * ·) γ i) := by
  unfold Fin.contractNth
  split_ifs <;> simp [map_mul]

theorem dA_naturality (φ : G' →* G) (act : G → A →+ A) (act' : G' → B →+ B) (L : A →+ B)
    (hL : ∀ g x, L (act (φ g) x) = act' g (L x)) (n : ℕ) (F : (Fin n → G) → A) (γ : Fin (n + 1) → G') :
    dA act' n (fun ν => L (F fun i => φ (ν i))) γ = L (dA act n F fun i => φ (γ i)) := by
  simp only [dA, map_add, map_sum, map_zsmul, hL]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  exact congrArg F (funext fun i => (contractNth_map_hom φ j γ i).symm)

theorem cob_comp (φ : G' →* G) (act : G → A →+ A) (act' : G' → B →+ B) (L : A →+ B)
    (hL : ∀ g x, L (act (φ g) x) = act' g (L x)) (n : ℕ) (F : (Fin n → G) → A) (h : IsAdditiveCoboundary act n F) :
    IsAdditiveCoboundary act' n (fun ν => L (F fun i => φ (ν i))) := by
  cases n with
  | zero =>
    have h' : F = 0 := h
    show (fun ν : Fin 0 → G' => L (F fun i => φ (ν i))) = 0
    funext ν
    simp [h']
  | succ n =>
    obtain ⟨v, rfl⟩ := h
    exact ⟨fun ν => L (v fun i => φ (ν i)), funext fun γ => dA_naturality φ act act' L hL n v γ⟩

theorem dA_comp_eq_zero (φ : G' →* G) (act : G → A →+ A) (act' : G' → B →+ B) (L : A →+ B)
    (hL : ∀ g x, L (act (φ g) x) = act' g (L x)) (n : ℕ) (F : (Fin n → G) → A) (h : dA act n F = 0) :
    dA act' n (fun ν => L (F fun i => φ (ν i))) = 0 := by
  funext γ
  rw [dA_naturality φ act act' L hL, h]
  simp

theorem dA_map_sub (act : G → A →+ A) (n : ℕ) (f f' : (Fin n → G) → A) :
    dA act n (f - f') = dA act n f - dA act n f' := by
  funext g
  simp only [dA, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]
  abel

theorem dA_map_add (act : G → A →+ A) (n : ℕ) (f f' : (Fin n → G) → A) :
    dA act n (f + f') = dA act n f + dA act n f' := by
  funext g
  simp only [dA, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  abel

theorem cob_sub (act : G → A →+ A) (n : ℕ) (f f' : (Fin n → G) → A) (h : IsAdditiveCoboundary act n f) (h' : IsAdditiveCoboundary act n f') :
    IsAdditiveCoboundary act n (f - f') := by
  cases n with
  | zero =>
    have e : f = 0 := h
    have e' : f' = 0 := h'
    show f - f' = 0
    rw [e, e', sub_zero]
  | succ n =>
    obtain ⟨v, rfl⟩ := h
    obtain ⟨v', rfl⟩ := h'
    exact ⟨v - v', dA_map_sub act n v v'⟩

theorem cob_add (act : G → A →+ A) (n : ℕ) (f f' : (Fin n → G) → A) (h : IsAdditiveCoboundary act n f) (h' : IsAdditiveCoboundary act n f') :
    IsAdditiveCoboundary act n (f + f') := by
  cases n with
  | zero =>
    have e : f = 0 := h
    have e' : f' = 0 := h'
    show f + f' = 0
    rw [e, e', add_zero]
  | succ n =>
    obtain ⟨v, rfl⟩ := h
    obtain ⟨v', rfl⟩ := h'
    exact ⟨v + v', dA_map_add act n v v'⟩

theorem cob_glue {I : Type} {Bi : I → Type} [∀ i, AddCommGroup (Bi i)] (act : G → A →+ A)
    (acti : ∀ i, G → Bi i →+ Bi i) (L : ∀ i, A →+ Bi i) (hL : ∀ i g x, L i (act g x) = acti i g (L i x))
    (hinj : ∀ x y, (∀ i, L i x = L i y) → x = y) (hsurj : ∀ b : ∀ i, Bi i, ∃ x, ∀ i, L i x = b i)
    (n : ℕ) (W : (Fin n → G) → A) (h : ∀ i, IsAdditiveCoboundary (acti i) n (fun ν => L i (W ν))) : IsAdditiveCoboundary act n W := by
  cases n with
  | zero =>
    show W = 0
    funext ν
    refine hinj _ _ fun i => ?_
    have := congrFun (show (fun ν => L i (W ν)) = 0 from h i) ν
    simpa using this
  | succ n =>
    choose v hv using h
    choose w hw using fun ν => hsurj fun i => v i ν
    refine ⟨w, funext fun γ => hinj _ _ fun i => ?_⟩
    have h1 := dA_naturality (MonoidHom.id G) act (acti i) (L i) (hL i) n w γ
    simp only [MonoidHom.id_apply] at h1
    rw [← h1, ← congrFun (hv i) γ]
    congr 1
    funext ν
    exact hw ν i

end WeightedShifting.CoboundaryGluing
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRho)
open ArithmeticGroupCohomology.LerayHirschCup
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TopDegreeInvariantCocycles
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (W : Rep.{0} Λ Q) {R : ℕ}
  (ω : (Fin R → Γ) → W.V) (c : Λ)

theorem smul_eq_zero_of_cob_cupF (hinj : ∀ (M : Rep.{0} Λ Q) (f : W.V →ₗ[Λ] M.V),
    Cob (Representation.trivial Λ π.ker M.V) R (fun ν => f (ω fun i => (ν i : Γ))) → c • f = 0)
    (M : Rep.{0} Λ Q) (f : W.V →ₗ[Λ] M.V)
    (h : Cob (M.ρ.comp π) (R + 0) (cupHomCochain π W.ρ M.ρ ω (fun _ : Fin 0 → Q => f))) : c • f = 0 := by
  have h1 := cob_map (M.ρ.comp π) ((funRho Q M).comp π) (constL M) (fun g a => constL_equiv M (π g) a) _ _ h
  have h2 := cob_ev π M _ _ h1
  have e : (fun ν : Fin R → π.ker => f (ω fun i => (ν i : Γ))) = fun μ : Fin (R + 0) → π.ker =>
      constL M (cupHomCochain π W.ρ M.ρ ω (fun _ : Fin 0 → Q => f) (fun i => (μ i : Γ))) 1 := by
    funext ν
    rw [← cupHomCochain_postcompHom π W.ρ M.ρ (funRho Q M) (constL M) (fun g a => constL_equiv M g a), cup_ev]
    rfl
  exact hinj M f (e ▸ h2)

theorem dG_cupC_invMap_eq_zero (hω : dG (W.ρ.comp π) R ω = 0) (M : Rep.{0} Λ Q) (f : W.V →ₗ[Λ] M.V) :
    dG ((funRho Q M).comp π) R (cupHomCochainCast π W.ρ (funRho Q M) (Nat.add_zero R) ω (fun _ => invMap W.ρ M f)) = 0 := by
  have h1 := cupHomCochainCast_dG π W.ρ (funRho Q M) (Nat.add_zero R) ω (fun g => congrFun hω g) (fun _ => invMap W.ρ M f)
  rw [dG_const_eq_zero_of_invariant _ _ (invMap_inv W.ρ M f), cupHomCochainCast_zero] at h1
  have h2 := congrArg (fun t => (-1 : Λ) ^ R • t) h1
  simp only [smul_zero, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h2
  exact h2.symm

theorem surjC (hπ : Function.Surjective π) (hω : dG (W.ρ.comp π) R ω = 0)
    (hsrj : ∀ (M : Rep.{0} Λ Q) (z : (Fin R → π.ker) → M.V), dG (Representation.trivial Λ π.ker M.V) R z = 0 →
      ∃ f : W.V →ₗ[Λ] M.V, Cob (Representation.trivial Λ π.ker M.V) R (c • z - fun ν => f (ω fun i => (ν i : Γ))))
    (M : Rep.{0} Λ Q) (Y : (Fin R → Γ) → (Q → M.V)) (hY : dG ((funRho Q M).comp π) R Y = 0) :
    ∃ f : W.V →ₗ[Λ] M.V, Cob ((funRho Q M).comp π) R
      (c • Y - cupHomCochainCast π W.ρ (funRho Q M) (Nat.add_zero R) ω (fun _ => invMap W.ρ M f)) := by
  have h0 : dG (Representation.trivial Λ π.ker M.V) R (fun ν => Y (fun i => (ν i : Γ)) 1) = 0 := by
    funext ν
    rw [← ev_d π M R Y ν, hY]
    rfl
  obtain ⟨f, hf⟩ := hsrj M _ h0
  refine ⟨f, shapiro_injective π hπ M R _ (by rw [cochain_differential_sub, cochain_differential_smul, hY, dG_cupC_invMap_eq_zero π W ω hω M f, smul_zero, sub_zero]) ?_⟩
  have e2 : (fun ν : Fin R → π.ker => (c • Y - cupHomCochainCast π W.ρ (funRho Q M) (Nat.add_zero R) ω
      (fun _ => invMap W.ρ M f)) (fun i => (ν i : Γ)) 1) =
      (c • fun ν : Fin R → π.ker => Y (fun i => (ν i : Γ)) 1) - fun ν => f (ω fun i => (ν i : Γ)) := by
    funext ν
    have := cup_ev π W.ρ M ω (fun _ => invMap W.ρ M f) (fun i => ν (Fin.cast (Nat.add_zero R) i))
    simp only [invMap_one] at this
    simp only [Pi.sub_apply, Pi.smul_apply, cupHomCochainCast]
    rw [this]
    rfl
  rw [e2]
  exact hf

theorem cob_funRho_of_lt (hπ : Function.Surjective π)
    (hvan : ∀ (M : Rep.{0} Λ Q) (k : ℕ) (z : (Fin k → π.ker) → M.V), R < k →
      dG (Representation.trivial Λ π.ker M.V) k z = 0 → Cob (Representation.trivial Λ π.ker M.V) k z)
    (M : Rep.{0} Λ Q) (k : ℕ) (hk : R < k) (Y : (Fin k → Γ) → (Q → M.V)) (hY : dG ((funRho Q M).comp π) k Y = 0) :
    Cob ((funRho Q M).comp π) k Y :=
  shapiro_injective π hπ M k Y hY (hvan M k _ hk (by
    funext ν
    rw [← ev_d π M k Y ν, hY]
    rfl))

end TopDegreeInvariantCocycles
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRho)
open ArithmeticGroupCohomology.LerayHirschCup
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace DimensionShiftingSetup
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (W : Rep.{0} Λ Q) {R : ℕ}
  (ω : (Fin R → Γ) → W.V)

theorem cob_smul_of_cob_postL (hW : Module.Projective Λ W.V) (M : Rep.{0} Λ Q) (q : ℕ) (X : (Fin q → Q) → (W.V →ₗ[Λ] (Q → M.V)))
    (z : (Fin (q + 1) → Q) → (W.V →ₗ[Λ] M.V)) (s : Λ)
    (hX : dG (Representation.linHom W.ρ (funRho Q M)) q X = s • fun g => postcompHom (constL M) (z g))
    (hcob : Cob (Representation.linHom W.ρ (FunctionsModConstants M).ρ) q (fun g => postcompHom (pq M) (X g))) :
    Cob (Representation.linHom W.ρ M.ρ) (q + 1) (s • z) := by
  obtain ⟨E, hE1, hE2⟩ := lift_cob hW W.ρ M q X hcob
  choose w hw using fun g => factor_pt M (X g - E g) (hE1 g)
  have h1 : dG (Representation.linHom W.ρ (funRho Q M)) q (fun g => postcompHom (constL M) (w g)) =
      s • fun g => postcompHom (constL M) (z g) := by
    have : (fun g => postcompHom (constL M) (w g)) = X - E := funext hw
    rw [this, cochain_differential_sub, hE2, sub_zero, hX]
  rw [dG_postcomp_equivariant (Representation.linHom W.ρ M.ρ) (Representation.linHom W.ρ (funRho Q M)) (postcompHom (constL M))
    (postcompHom_linHom W.ρ _ _ _ (constL_equiv M)) q w] at h1
  have h2 : dG (Representation.linHom W.ρ M.ρ) q w = s • z := by
    funext g
    apply postcompHom_const_injective M
    have := congrFun h1 g
    simp only [Pi.smul_apply] at this ⊢
    rw [this, map_smul]
  exact ⟨w, h2⟩

theorem cob_smul {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (a : Λ) (f : (Fin (n + 1) → G) → A) (h : Cob ρ (n + 1) f) : Cob ρ (n + 1) (a • f) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨a • w, cochain_differential_smul ρ n a w⟩

theorem setup (hω : dG (W.ρ.comp π) R ω = 0) (M : Rep.{0} Λ Q) (q : ℕ)
    (z : (Fin (q + 1) → Q) → (W.V →ₗ[Λ] M.V)) (hz : dG (Representation.linHom W.ρ M.ρ) (q + 1) z = 0)
    (hS : Cob (M.ρ.comp π) (R + (q + 1)) (cupHomCochain π W.ρ M.ρ ω z)) :
    ∃ (u : (Fin q → Q) → (W.V →ₗ[Λ] (Q → M.V))) (Y : (Fin (R + q) → Γ) → (Q → M.V)),
      dG (Representation.linHom W.ρ (funRho Q M)) q u = (fun g => postcompHom (constL M) (z g)) ∧
      dG ((funRho Q M).comp π) (R + q) Y = 0 ∧
      cupHomCochain π W.ρ (FunctionsModConstants M).ρ ω (fun g => postcompHom (pq M) (((-1 : Λ) ^ R • u) g)) = fun γ => (-pq M) (Y γ) := by
  obtain ⟨y, hy⟩ : ∃ y : (Fin (R + q) → Γ) → M.V, dG (M.ρ.comp π) (R + q) y = cupHomCochain π W.ρ M.ρ ω z := hS
  have hcoc : dG (Representation.linHom W.ρ (funRho Q M)) (q + 1) (fun g => postcompHom (constL M) (z g)) = 0 := by
    rw [dG_postcomp_equivariant _ _ (postcompHom (constL M)) (postcompHom_linHom W.ρ _ _ _ (constL_equiv M)) (q + 1), hz]
    funext g
    exact map_zero _
  let u := hmt W.ρ M (fun g => postcompHom (constL M) (z g))
  have hu : dG (Representation.linHom W.ρ (funRho Q M)) q u = fun g => postcompHom (constL M) (z g) :=
    acyc_hom W.ρ M q _ hcoc
  have hd : cupHomCochain π W.ρ (funRho Q M) ω (dG (Representation.linHom W.ρ (funRho Q M)) q u) =
      (-1 : Λ) ^ R • dG ((funRho Q M).comp π) (R + q) (cupHomCochain π W.ρ (funRho Q M) ω u) :=
    cupHomCochainCast_dG π W.ρ (funRho Q M) rfl ω (fun g => congrFun hω g) u
  have hp : cupHomCochain π W.ρ (funRho Q M) ω (fun g => postcompHom (constL M) (z g)) = fun γ => constL M (cupHomCochain π W.ρ M.ρ ω z γ) :=
    funext fun γ => cupHomCochain_postcompHom π W.ρ M.ρ (funRho Q M) (constL M) (fun g a => constL_equiv M g a) ω z γ
  refine ⟨u, (fun γ => constL M (y γ)) - (-1 : Λ) ^ R • cupHomCochain π W.ρ (funRho Q M) ω u, hu, ?_, ?_⟩
  · rw [cochain_differential_sub, cochain_differential_smul, dG_postcomp_equivariant (M.ρ.comp π) ((funRho Q M).comp π) (constL M)
      (fun g a => constL_equiv M (π g) a) (R + q) y, hy, sub_eq_zero]
    refine Eq.trans hp.symm ?_
    rw [← hu, hd]
  · funext γ
    rw [cupHomCochain_postcompHom π W.ρ (funRho Q M) (FunctionsModConstants M).ρ (pq M) (fun g a => pq_funRho_equivariant M g a)]
    simp only [cupHomCochain_smul, Pi.sub_apply, Pi.smul_apply, LinearMap.neg_apply, map_sub, map_smul, pq_constL_eq_zero]
    rw [neg_zero, zero_sub, smul_neg, neg_neg]

end DimensionShiftingSetup
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRho)
open ArithmeticGroupCohomology.LerayHirschCup
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LerayHirschBaseCase
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (W : Rep.{0} Λ Q) {R : ℕ}
  (ω : (Fin R → Γ) → W.V) (c : Λ)

theorem sign_fix (s : Λ) : (-1 : Λ) ^ R * (s * (-1) ^ R) = s := by
  rw [mul_comm, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

theorem neg_pq_equivariant (M : Rep.{0} Λ Q) (g : Γ) (a : Q → M.V) :
    (-pq M) (((funRho Q M).comp π) g a) = (((FunctionsModConstants M).ρ).comp π) g ((-pq M) a) := by
  simp only [LinearMap.neg_apply, MonoidHom.comp_apply, map_neg]
  rw [pq_funRho_equivariant]

theorem e0_eq (g : Fin 0 → Q) : g = fun i => i.elim0 := funext fun i => i.elim0

theorem caseOne (hW : Module.Projective Λ W.V) (hπ : Function.Surjective π) (hω : dG (W.ρ.comp π) R ω = 0)
    (hinj : ∀ (M : Rep.{0} Λ Q) (f : W.V →ₗ[Λ] M.V),
      Cob (Representation.trivial Λ π.ker M.V) R (fun ν => f (ω fun i => (ν i : Γ))) → c • f = 0)
    (hsrj : ∀ (M : Rep.{0} Λ Q) (z : (Fin R → π.ker) → M.V), dG (Representation.trivial Λ π.ker M.V) R z = 0 →
      ∃ f : W.V →ₗ[Λ] M.V, Cob (Representation.trivial Λ π.ker M.V) R (c • z - fun ν => f (ω fun i => (ν i : Γ))))
    (M : Rep.{0} Λ Q) (z : (Fin (0 + 1) → Q) → (W.V →ₗ[Λ] M.V))
    (hz : dG (Representation.linHom W.ρ M.ρ) (0 + 1) z = 0) (hS : Cob (M.ρ.comp π) (R + (0 + 1)) (cupHomCochain π W.ρ M.ρ ω z)) :
    Cob (Representation.linHom W.ρ M.ρ) (0 + 1) ((c * c) • z) := by
  obtain ⟨u, Y, hu, hY, hq⟩ := DimensionShiftingSetup.setup π W ω hω M 0 z hz hS
  obtain ⟨f, hf⟩ := TopDegreeInvariantCocycles.surjC π W ω c hπ hω hsrj M Y hY
  let X2 : (Fin 0 → Q) → (W.V →ₗ[Λ] (Q → M.V)) := c • ((-1 : Λ) ^ R • u) + fun _ => invMap W.ρ M f
  have h1 := cob_map ((funRho Q M).comp π) ((FunctionsModConstants M).ρ.comp π) (-pq M) (neg_pq_equivariant π M) R _ hf
  have e1 : cupHomCochain π W.ρ (FunctionsModConstants M).ρ ω (fun _ : Fin 0 → Q => postcompHom (pq M) (X2 fun i => i.elim0)) =
      fun γ => (-pq M) ((c • Y - cupHomCochainCast π W.ρ (funRho Q M) (Nat.add_zero R) ω (fun _ => invMap W.ρ M f)) γ) := by
    have e2 : (fun _ : Fin 0 → Q => postcompHom (pq M) (X2 fun i => i.elim0)) = fun g => postcompHom (pq M) (X2 g) :=
      funext fun g => by rw [← e0_eq g]
    rw [e2]
    funext γ
    rw [cupHomCochain_postcompHom π W.ρ (funRho Q M) (FunctionsModConstants M).ρ (pq M) (fun g a => pq_funRho_equivariant M g a)]
    have e3 := congrFun hq γ
    rw [cupHomCochain_postcompHom π W.ρ (funRho Q M) (FunctionsModConstants M).ρ (pq M) (fun g a => pq_funRho_equivariant M g a)] at e3
    simp only [X2, cupHomCochain_add, cupHomCochain_smul, map_add, map_smul, Pi.sub_apply, Pi.smul_apply, map_sub, LinearMap.neg_apply]
    simp only [cupHomCochain_smul, map_smul] at e3
    rw [e3]
    simp only [LinearMap.neg_apply, smul_neg, sub_neg_eq_add]
    rfl
  have htop := TopDegreeInvariantCocycles.smul_eq_zero_of_cob_cupF π W ω c hinj (FunctionsModConstants M) (postcompHom (pq M) (X2 fun i => i.elim0)) (e1 ▸ h1)
  have hcob : Cob (Representation.linHom W.ρ (FunctionsModConstants M).ρ) 0 (fun g => postcompHom (pq M) ((c • X2) g)) := by
    funext g
    rw [e0_eq g]
    show postcompHom (pq M) (c • X2 fun i => i.elim0) = 0
    rw [map_smul]
    exact htop
  have hX : dG (Representation.linHom W.ρ (funRho Q M)) 0 (c • X2) =
      (c * c * (-1 : Λ) ^ R) • fun g => postcompHom (constL M) (z g) := by
    simp only [X2]
    rw [cochain_differential_smul, groupCoboundary_add, cochain_differential_smul, cochain_differential_smul, hu, dG_const_eq_zero_of_invariant _ _ (invMap_inv W.ρ M f), add_zero, smul_smul, smul_smul]
  have hb := DimensionShiftingSetup.cob_smul _ 0 ((-1 : Λ) ^ R) _ (DimensionShiftingSetup.cob_smul_of_cob_postL W hW M 0 (c • X2) z _ hX hcob)
  rwa [smul_smul, sign_fix] at hb

end LerayHirschBaseCase
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology.LerayHirschCup (dG Cob cupHomCochain)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LerayHirschCore

def Core : Prop := ∀ (Λ Γ Q : Type) [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (W : Rep.{0} Λ Q) (R : ℕ)
  (ω : (Fin R → Γ) → W.V) (c : Λ), Function.Surjective π → Module.Projective Λ W.V → dG (W.ρ.comp π) R ω = 0 →
  (∀ (M : Rep.{0} Λ Q) (f : W.V →ₗ[Λ] M.V),
    Cob (Representation.trivial Λ π.ker M.V) R (fun ν => f (ω fun i => (ν i : Γ))) → c • f = 0) →
  (∀ (M : Rep.{0} Λ Q) (z : (Fin R → π.ker) → M.V), dG (Representation.trivial Λ π.ker M.V) R z = 0 →
    ∃ f : W.V →ₗ[Λ] M.V, Cob (Representation.trivial Λ π.ker M.V) R (c • z - fun ν => f (ω fun i => (ν i : Γ)))) →
  (∀ (M : Rep.{0} Λ Q) (k : ℕ) (z : (Fin k → π.ker) → M.V), R < k →
    dG (Representation.trivial Λ π.ker M.V) k z = 0 → Cob (Representation.trivial Λ π.ker M.V) k z) →
  ∀ (M : Rep.{0} Λ Q) (q : ℕ) (z : (Fin q → Q) → (W.V →ₗ[Λ] M.V)),
    dG (Representation.linHom W.ρ M.ρ) q z = 0 → Cob (M.ρ.comp π) (R + q) (cupHomCochain π W.ρ M.ρ ω z) →
    Cob (Representation.linHom W.ρ M.ρ) q ((c * c) • z)

end LerayHirschCore
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRho)
open ArithmeticGroupCohomology.LerayHirschCup
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LerayHirschInduction
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (W : Rep.{0} Λ Q) {R : ℕ}
  (ω : (Fin R → Γ) → W.V) (c : Λ)

theorem caseSucc (hW : Module.Projective Λ W.V) (hπ : Function.Surjective π) (hω : dG (W.ρ.comp π) R ω = 0)
    (hvan : ∀ (M : Rep.{0} Λ Q) (k : ℕ) (z : (Fin k → π.ker) → M.V), R < k →
      dG (Representation.trivial Λ π.ker M.V) k z = 0 → Cob (Representation.trivial Λ π.ker M.V) k z)
    (k : ℕ) (ih : ∀ (M : Rep.{0} Λ Q) (z : (Fin (k + 1) → Q) → (W.V →ₗ[Λ] M.V)),
      dG (Representation.linHom W.ρ M.ρ) (k + 1) z = 0 → Cob (M.ρ.comp π) (R + (k + 1)) (cupHomCochain π W.ρ M.ρ ω z) →
      Cob (Representation.linHom W.ρ M.ρ) (k + 1) ((c * c) • z))
    (M : Rep.{0} Λ Q) (z : (Fin (k + 1 + 1) → Q) → (W.V →ₗ[Λ] M.V))
    (hz : dG (Representation.linHom W.ρ M.ρ) (k + 1 + 1) z = 0)
    (hS : Cob (M.ρ.comp π) (R + (k + 1 + 1)) (cupHomCochain π W.ρ M.ρ ω z)) :
    Cob (Representation.linHom W.ρ M.ρ) (k + 1 + 1) ((c * c) • z) := by
  obtain ⟨u, Y, hu, hY, hq⟩ := DimensionShiftingSetup.setup π W ω hω M (k + 1) z hz hS
  have hYc := TopDegreeInvariantCocycles.cob_funRho_of_lt π hπ hvan M (R + (k + 1)) (by omega) Y hY
  let X' := (-1 : Λ) ^ R • u
  have hX' : dG (Representation.linHom W.ρ (funRho Q M)) (k + 1) X' = (-1 : Λ) ^ R • fun g => postcompHom (constL M) (z g) := by
    simp only [X']
    rw [cochain_differential_smul, hu]
  have hz' : dG (Representation.linHom W.ρ (FunctionsModConstants M).ρ) (k + 1) (fun g => postcompHom (pq M) (X' g)) = 0 := by
    rw [dG_postcomp_equivariant _ _ (postcompHom (pq M)) (postcompHom_linHom W.ρ _ _ _ (pq_funRho_equivariant M)) (k + 1) X', hX']
    funext g
    refine LinearMap.ext fun w => ?_
    simp [postcompHom_apply, pq_constL_eq_zero]
  have hS' : Cob ((FunctionsModConstants M).ρ.comp π) (R + (k + 1)) (cupHomCochain π W.ρ (FunctionsModConstants M).ρ ω (fun g => postcompHom (pq M) (X' g))) := by
    rw [hq]
    exact cob_map _ _ (-pq M) (LerayHirschBaseCase.neg_pq_equivariant π M) _ _ hYc
  have hih := ih (FunctionsModConstants M) _ hz' hS'
  have hcob : Cob (Representation.linHom W.ρ (FunctionsModConstants M).ρ) (k + 1) (fun g => postcompHom (pq M) (((c * c) • X') g)) := by
    have e : (fun g => postcompHom (pq M) (((c * c) • X') g)) = (c * c) • fun g => postcompHom (pq M) (X' g) := by
      funext g
      simp only [Pi.smul_apply, map_smul]
    rw [e]
    exact hih
  have hX : dG (Representation.linHom W.ρ (funRho Q M)) (k + 1) ((c * c) • X') =
      (c * c * (-1 : Λ) ^ R) • fun g => postcompHom (constL M) (z g) := by
    rw [cochain_differential_smul, hX', smul_smul]
  have hb := DimensionShiftingSetup.cob_smul _ (k + 1) ((-1 : Λ) ^ R) _ (DimensionShiftingSetup.cob_smul_of_cob_postL W hW M (k + 1) _ z _ hX hcob)
  rwa [smul_smul, LerayHirschBaseCase.sign_fix] at hb

theorem core_holds : LerayHirschCore.Core := by
  intro Λ Γ Q _ _ _ π W R ω c hπ hW hω hinj hsrj hvan M q z hz hS
  cases q with
  | zero =>
    have e : z = fun _ => z fun i => i.elim0 := funext fun g => by rw [← LerayHirschBaseCase.e0_eq g]
    have h1 : Cob (M.ρ.comp π) (R + 0) (cupHomCochain π W.ρ M.ρ ω (fun _ : Fin 0 → Q => z fun i => i.elim0)) := by
      rw [← e]
      exact hS
    have h2 := TopDegreeInvariantCocycles.smul_eq_zero_of_cob_cupF π W ω c hinj M _ h1
    funext g
    rw [LerayHirschBaseCase.e0_eq g]
    show (c * c) • z (fun i => i.elim0) = 0
    rw [mul_smul, h2, smul_zero]
  | succ k =>
    induction k generalizing M with
    | zero => exact LerayHirschBaseCase.caseOne π W ω c hW hπ hω hinj hsrj M z hz hS
    | succ k ih => exact caseSucc π W ω c hW hπ hω hvan k ih M z hz hS

end LerayHirschInduction
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (headProd)
open ArithmeticGroupCohomology.LerayHirschCup (dG cupHomCochain)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace BilinearCupProduct

variable {S Γ W P N : Type} [CommRing S] [Group Γ] [AddCommGroup W] [Module S W] [AddCommGroup P] [Module S P]
  [AddCommGroup N] [Module S N] (ρW : Representation S Γ W) (ρP : Representation S Γ P) (ρN : Representation S Γ N)
  (B : W →ₗ[S] P →ₗ[S] N)

def bilinearCup {b q : ℕ} (ω : (Fin b → Γ) → W) (v : (Fin q → Γ) → P) (γ : Fin (b + q) → Γ) : N :=
  B (ω fun j => γ (Fin.castAdd q j)) (ρP (headProd γ b) (v fun i => γ (Fin.natAdd b i)))

def uOf {q : ℕ} (v : (Fin q → Γ) → P) : (Fin q → Γ) → (W →ₗ[S] N) := fun δ => B.flip (v δ)

variable {ρW ρP ρN B}

theorem cupF_id_eq_bilinearCup (hB : ∀ g w v, B (ρW g w) (ρP g v) = ρN g (B w v)) {b q : ℕ} (ω : (Fin b → Γ) → W)
    (v : (Fin q → Γ) → P) : cupHomCochain (MonoidHom.id Γ) ρW ρN ω (uOf B v) = bilinearCup ρP B ω v := by
  funext γ
  simp only [cupHomCochain, bilinearCup, uOf, MonoidHom.id_apply, LinearMap.flip_apply]
  rw [← hB, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem dG_uOf_comm (hB : ∀ g w v, B (ρW g w) (ρP g v) = ρN g (B w v)) {q : ℕ} (v : (Fin q → Γ) → P) :
    dG (Representation.linHom ρW ρN) q (uOf B v) = uOf B (dG ρP q v) := by
  funext g
  refine LinearMap.ext fun X => ?_
  simp only [dG, uOf, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, Representation.linHom_apply, LinearMap.comp_apply, map_add, map_sum, map_smul]
  congr 1
  rw [← hB, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem dG_bilinearCup (hB : ∀ g w v, B (ρW g w) (ρP g v) = ρN g (B w v)) {b q : ℕ} (ω : (Fin b → Γ) → W)
    (hω : ∀ g, dG ρW b ω g = 0) (v : (Fin q → Γ) → P) (γ : Fin (b + q + 1) → Γ) :
    dG ρN (b + q) (bilinearCup ρP B ω v) γ = (-1 : S) ^ b • bilinearCup ρP B ω (q := q + 1) (dG ρP q v) γ := by
  have h := ArithmeticGroupCohomology.LerayHirschCup.cup_d (MonoidHom.id Γ) ρW ρN ω (by rwa [MonoidHom.comp_id]) (uOf B v) γ
  rw [MonoidHom.comp_id, cupF_id_eq_bilinearCup hB, dG_uOf_comm hB, cupF_id_eq_bilinearCup hB] at h
  exact h

end BilinearCupProduct
end WeightedShifting
end
end
