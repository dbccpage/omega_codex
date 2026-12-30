import Gln.Results.AllFields.ProperMotives.Steps
import Gln.Results.Clauses.EtaleCohomology.Mixed.OpenClosedFunctors
import Gln.Results.Clauses.EtaleCohomology.Mixed.LongExactSequence
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExtTransport
import Gln.Results.Clauses.EtaleCohomology.Mixed.InverseLimits
import Gln.Results.Clauses.EtaleCohomology.Mixed.Devissage

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Function Filter MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Complete

namespace Free

theorem trace_sum {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] (A : Tower G ℓ) (g : G) {ι : Type} [Fintype ι] (N : ι → ∀ n, A.M n →ₗ[ℤ_[ℓ]] A.M n) (r : ℕ)
    (red : ∀ a n m (h : m ≤ n) x, A.red h (N a n x) = N a m (A.red h x)) (nil : ∀ a n x, (N a n)^[r] x = 0) (sum : ∀ n x, A.act g n x = ∑ a, N a n x) :
    LinearMap.trace ℚ_[ℓ] A.space.V (A.space.act g) = 0 := by
  have e : A.limMap A (A.act g) = ∑ a, A.limMap A (N a) := LinearMap.ext fun x => Subtype.ext (funext fun n => by
    rw [TowerLimits.app (fun n m h x => by rw [sum, sum, map_sum]; exact Finset.sum_congr rfl fun a _ => red a n m h x), sum, LinearMap.sum_apply,
      Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => (TowerLimits.app (red a) x n).symm)
  have it (a) (s : ℕ) (x n) : ((A.limMap A (N a))^[s] x).1 n = (N a n)^[s] (x.1 n) := by
    induction s with
    | zero => rfl
    | succ s ih => rw [iterate_succ_apply', iterate_succ_apply', TowerLimits.app (red a), ih]
  have z (a) : IsNilpotent (show Module.End ℤ_[ℓ] A.lim from A.limMap A (N a)) :=
    ⟨r, LinearMap.ext fun x => (Module.End.pow_apply _ r x).trans (Subtype.ext (funext fun n => (it a r x n).trans (nil a n _)))⟩
  change LinearMap.trace ℚ_[ℓ] _ (Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] A.lim (A.limMap A (A.act g))) = 0
  rw [e, map_sum, map_sum]
  exact Finset.sum_eq_zero fun a _ => (LinearMap.isNilpotent_trace_of_isNilpotent ((z a).map _)).eq_zero

theorem space_eq {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] (A : Tower G ℓ) (act) : (Tower.mk (G := G) A.M A.red act).space.V = A.space.V := rfl

section

variable {Λ : Type} [CommRing Λ] (H : RelativeCohomologyLaws Λ) {X Z : Scheme.{0}} (i : ℕ)
include H

theorem pull_left (γ : Z ⟶ X) {U V : X.Opens} {W : Z.Opens} (h : U ≤ V) (h' : γ ⁻¹ᵁ V ≤ W) (M : ModuleCat.{0} Λ) (x) :
    RelativeEtaleCohomology₂.pull γ V W M i (RelativeEtaleCohomology₂.pull (𝟙 X) U V M i x) = RelativeEtaleCohomology₂.pull γ U W M i x :=
  (H.pull_comp (𝟙 X) γ U V W M i x h h').symm.trans (congrArg (RelativeEtaleCohomology₂.pull · U W M i x) (Category.comp_id γ))

theorem pull_right (γ : Z ⟶ X) {U : X.Opens} {V W : Z.Opens} (h : γ ⁻¹ᵁ U ≤ V) (h' : V ≤ W) (M : ModuleCat.{0} Λ) (x) :
    RelativeEtaleCohomology₂.pull (𝟙 Z) V W M i (RelativeEtaleCohomology₂.pull γ U V M i x) = RelativeEtaleCohomology₂.pull γ U W M i x :=
  (H.pull_comp γ (𝟙 Z) U V W M i x h h').symm.trans (congrArg (RelativeEtaleCohomology₂.pull · U W M i x) (Category.id_comp γ))

theorem nilpotent (γ : X ⟶ X) {V : X.Opens} (hV : γ ⁻¹ᵁ V ≤ V) (W : ℕ → X.Opens) (h₀ : W 0 = V) (h : ∀ r, γ ⁻¹ᵁ W r = W (r + 1)) {r : ℕ} (hr : W r = ⊥)
    (M : ModuleCat.{0} Λ) (x) : (RelativeEtaleCohomology₂.pull γ V V M i)^[r] x = 0 := by
  have le (s : ℕ) : W s ≤ V := by
    induction s with
    | zero => exact h₀.le
    | succ s ih => exact fun y hy => hV (@ih (γ y) ((h s).ge hy))
  have key (s : ℕ) : ∃ y, (RelativeEtaleCohomology₂.pull γ V V M i)^[s] x = RelativeEtaleCohomology₂.pull (𝟙 X) (W s) V M i y := by
    induction s with
    | zero => subst h₀; exact ⟨x, (H.pull_id _ M i x).symm⟩
    | succ s ih =>
      obtain ⟨y, e⟩ := ih
      exact ⟨_, by rw [iterate_succ_apply', e, pull_left H i γ (le s) hV, pull_right H i γ (h s).le (le _)]⟩
  obtain ⟨y, e⟩ := key r
  have := H.bot _ M i hr
  rw [e, Subsingleton.elim y 0, map_zero]

variable (L : EtaleTripleLongExactSequence)
include L

theorem split {U U' V : X.Opens} (d : Disjoint U U') (hV : V = U ⊔ U') : ∃ π : ∀ M : ModuleCat.{0} Λ, RelativeEtaleCohomology₂ V M i →ₗ[Λ] RelativeEtaleCohomology₂ U M i,
    (∀ M N (a : M ⟶ N) x, RelativeEtaleCohomology₂.map U a i (π M x) = π N (RelativeEtaleCohomology₂.map V a i x)) ∧ (∀ M y, π M (RelativeEtaleCohomology₂.pull (𝟙 X) U V M i y) = y) ∧
      ∀ M x, π M x = 0 ↔ ∃ z, RelativeEtaleCohomology₂.pull (𝟙 X) U' V M i z = x := by
  obtain ⟨Z, j, hj, hr, -⟩ := Devissage₂.exists_closed (U' : Set X)ᶜ U'.2.isClosed_compl
  obtain ⟨δ, hδ⟩ := L Λ
  have le : U ≤ V := le_sup_left.trans hV.ge
  have le' : U' ≤ V := le_sup_right.trans hV.ge
  have w : j ⁻¹ᵁ V ≤ j ⁻¹ᵁ U := fun z hz => (TopologicalSpace.Opens.mem_sup.1 (hV.le hz)).resolve_right (hr.le ⟨z, rfl⟩)
  have t : IsTriple j U' V (j ⁻¹ᵁ U) := ⟨hj, by
    rw [hr]
    exact Set.ext fun x => ⟨fun hx => ⟨le' hx, fun h => h hx⟩, fun hx => not_not.1 hx.2⟩, le_antisymm (fun _ hx => le hx) w⟩
  have t' : IsTriple j ⊥ U (j ⁻¹ᵁ U) := ⟨hj, by
    rw [hr]
    exact Set.ext fun x => ⟨fun hx => hx.elim, fun hx => d.le_bot ⟨hx.1, not_not.1 hx.2⟩⟩, rfl⟩
  have bij (M : ModuleCat.{0} Λ) : Bijective (RelativeEtaleCohomology₂.pull j U (j ⁻¹ᵁ U) M i) := by
    obtain ⟨e, e', -⟩ := ((hδ j _ _ _ t').1 M).2 i
    have z (n) := H.bot (⊥ : X.Opens) M n rfl
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => (e' y).1 (Subsingleton.elim _ _)⟩
    obtain ⟨y, rfl⟩ := (e x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  obtain ⟨π, hπ⟩ : ∃ π : ∀ M : ModuleCat.{0} Λ, RelativeEtaleCohomology₂ V M i →ₗ[Λ] RelativeEtaleCohomology₂ U M i, ∀ M x, RelativeEtaleCohomology₂.pull j U (j ⁻¹ᵁ U) M i (π M x) = RelativeEtaleCohomology₂.pull j V (j ⁻¹ᵁ U) M i x :=
    ⟨fun M => (LinearEquiv.ofBijective _ (bij M)).symm.toLinearMap ∘ₗ RelativeEtaleCohomology₂.pull j V (j ⁻¹ᵁ U) M i,
      fun M x => (LinearEquiv.ofBijective _ (bij M)).apply_symm_apply _⟩
  refine ⟨π, fun M N a x => (bij N).1 ?_, fun M y => (bij M).1 ?_, fun M x => ?_⟩
  · rw [hπ, H.pull_map _ _ _ _ _ _ le_rfl, H.pull_map _ _ _ _ _ _ w, hπ]
  · rw [hπ, pull_left H i j le w]
  · rw [← map_eq_zero_iff _ (bij M).1, hπ]
    exact (((hδ j _ _ _ t).1 M).2 i).1 x

variable {ι : Type} {U : ι → X.Opens} (d : ∀ a b, a ≠ b → Disjoint (U a) (U b)) {V : X.Opens}
include d

theorem span (le : ∀ a, U a ≤ V) (M : ModuleCat.{0} Λ) (P : Submodule Λ (RelativeEtaleCohomology₂ V M i)) (hP : ∀ a y, RelativeEtaleCohomology₂.pull (𝟙 X) (U a) V M i y ∈ P) (S : Finset ι) :
    ∀ x, RelativeEtaleCohomology₂.pull (𝟙 X) (S.sup U) V M i x ∈ P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro x
    have := H.bot _ M i (Finset.sup_empty (f := U))
    rw [Subsingleton.elim x 0, map_zero]
    exact P.zero_mem
  | insert a S ha ih =>
    intro x
    have e : (insert a S).sup U = U a ⊔ S.sup U := Finset.sup_insert
    have le' : (insert a S).sup U ≤ V := Finset.sup_le fun b _ => le b
    obtain ⟨π, -, h₁, h₂⟩ := split H i L (Finset.disjoint_sup_right.2 fun b hb => d a b fun e => ha (e ▸ hb)) e
    obtain ⟨z, hz⟩ := (h₂ M (x - RelativeEtaleCohomology₂.pull (𝟙 X) (U a) _ M i (π M x))).1 (by rw [map_sub, h₁, sub_self])
    rw [← eq_sub_iff_add_eq.1 hz, map_add, pull_left H i (𝟙 X) (le_sup_right.trans e.ge) le', pull_left H i (𝟙 X) (le_sup_left.trans e.ge) le']
    exact P.add_mem (ih z) (hP a _)

theorem moves [Fintype ι] (hV : V = ⨆ a, U a) (γ : X ⟶ X) (hγ : γ ⁻¹ᵁ V ≤ V) (s : ι → ι) (hs : ∀ a, s a ≠ a ∧ γ ⁻¹ᵁ U a ≤ U (s a)) :
    ∃ N : ι → ∀ M : ModuleCat.{0} Λ, RelativeEtaleCohomology₂ V M i →ₗ[Λ] RelativeEtaleCohomology₂ V M i, (∀ a M M' (b : M ⟶ M') x, RelativeEtaleCohomology₂.map V b i (N a M x) = N a M' (RelativeEtaleCohomology₂.map V b i x)) ∧
      (∀ a M x, (N a M)^[2] x = 0) ∧ ∀ M x, RelativeEtaleCohomology₂.pull γ V V M i x = ∑ a, N a M x := by
  classical
  obtain rfl : V = Finset.univ.sup U := hV.trans (Finset.sup_univ_eq_iSup U).symm
  have le (a) : U a ≤ Finset.univ.sup U := Finset.le_sup (Finset.mem_univ a)
  choose π h₀ h₁ h₂ using fun a => split H i L (U := U a) (U' := (Finset.univ.erase a).sup U) (V := Finset.univ.sup U)
    (Finset.disjoint_sup_right.2 fun b hb => d a b (Finset.ne_of_mem_erase hb).symm) (by rw [← Finset.sup_insert, Finset.insert_erase (Finset.mem_univ a)])
  have h₃ (a b) (h : b ≠ a) (M y) : π a M (RelativeEtaleCohomology₂.pull (𝟙 X) (U b) _ M i y) = 0 :=
    (h₂ a M _).2 ⟨_, pull_left H i (𝟙 X) (Finset.le_sup (Finset.mem_erase.2 ⟨h, Finset.mem_univ b⟩)) (Finset.sup_mono (f := U) (Finset.subset_univ _)) M y⟩
  refine ⟨fun a M => RelativeEtaleCohomology₂.pull γ (U a) _ M i ∘ₗ π a M, fun a M M' b x => ?_, fun a M x => ?_, fun M x => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h₀, H.pull_map _ _ _ _ _ _ ((hs a).2.trans (le _))]
  · change RelativeEtaleCohomology₂.pull γ (U a) _ M i (π a M (RelativeEtaleCohomology₂.pull γ (U a) _ M i (π a M x))) = 0
    rw [← pull_right H i γ (hs a).2 (le _) M (π a M x), h₃ a _ (hs a).1, map_zero]
  · have := span H i L d le M (LinearMap.eqLocus (RelativeEtaleCohomology₂.pull γ _ _ M i) (∑ a, RelativeEtaleCohomology₂.pull γ (U a) (Finset.univ.sup U) M i ∘ₗ π a M)) (fun b y => by
      rw [LinearMap.mem_eqLocus, LinearMap.sum_apply, Finset.sum_eq_single b (fun a _ h => by rw [LinearMap.comp_apply, h₃ a b h.symm, map_zero])
        (fun h => (h (Finset.mem_univ b)).elim), LinearMap.comp_apply, h₁, pull_left H i γ (le b) hγ]) Finset.univ x
    rwa [H.pull_id, LinearMap.mem_eqLocus, LinearMap.sum_apply] at this

end

variable {k : CharactersWithLocalConditions.Fld} (A : Pair k)

theorem act_preimage (g) (U : A.X.Opens) : A.act g ⁻¹ᵁ fibreOpen A.f U = fibreOpen A.f ((show A.X ⟶ A.X from A.e) ⁻¹ᵁ U) :=
  (Scheme.Hom.comp_preimage _ _ _).trans ((congrArg (_ ⁻¹ᵁ ·) (Tr.gal_preimage U g)).trans (Tr.bcMap_preimage_fibreOpen _ A.comm U))

theorem tower_eq (V) (ℓ : ℕ) [Fact ℓ.Prime] (i) : A.tower V ℓ i = ⟨(relTower A.f V ℓ i).M, (relTower A.f V ℓ i).red, (A.tower V ℓ i).act⟩ := rfl

theorem tower_space (V) (ℓ : ℕ) [Fact ℓ.Prime] (i) : (A.tower V ℓ i).space.V = (relTower A.f V ℓ i).space.V :=
  (congrArg (fun T => T.space.V) (tower_eq A V ℓ i)).trans (space_eq _ _)

theorem trace_zero (V) (hV : A.Keeps V) (h : A.Moves V ∨ A.Leaves V) (ℓ : ℕ) [Fact ℓ.Prime] (i g) :
    LinearMap.trace ℚ_[ℓ] (A.tower V ℓ i).space.V ((A.tower V ℓ i).space.act g) = 0 := by
  have H := hrs subs ℤ_[ℓ]
  have hγ : A.act g ⁻¹ᵁ fibreOpen A.f V ≤ fibreOpen A.f V := (act_preimage A g V).le.trans fun _ hx => hV hx
  obtain ⟨ι, _, U, s, e, d, hs⟩ | ⟨r, hr⟩ := h
  · have := Fintype.ofFinite ι
    obtain ⟨N, h₀, h₁, h₂⟩ := moves H i (longExactSequence_of_openClosedFunctorLaws subs (hrs subs)) (U := fun a => fibreOpen A.f (U a)) (V := fibreOpen A.f V)
      (fun a b h => disjoint_iff_inf_le.2 fun _ hx => (d a b h).le_bot hx) (by rw [e]; exact Scheme.Hom.preimage_iSup _ U) (A.act g) hγ s
      fun a => ⟨(hs a).1, (act_preimage A g _).le.trans fun _ hx => (hs a).2 hx⟩
    exact trace_sum (A.tower V ℓ i) g (fun a n => N a (EtaleCohomologyTheory.Zn ℓ n)) 2 (fun a _ _ h x => h₀ a _ _ (EtaleCohomologyTheory.Zn.r h) x) (fun a n x => h₁ a _ x) fun n x => h₂ _ x
  · refine trace_sum (A.tower V ℓ i) g (fun _ : Unit => (A.tower V ℓ i).act g) r (fun _ _ _ h x => (H.pull_map _ _ _ (EtaleCohomologyTheory.Zn.r h) i x hγ).symm)
      (fun _ n x => nilpotent H i (A.act g) hγ (fun r => fibreOpen A.f ((show A.X ⟶ A.X from A.e ^ r) ⁻¹ᵁ V)) ?_ (fun r => ?_)
        (congrArg (fibreOpen A.f) hr) _ x) fun n x => (Fintype.sum_unique fun _ : Unit => (A.tower V ℓ i).act g n x).symm
    · exact congrArg (fun t : A.X ⟶ A.X => fibreOpen A.f (t ⁻¹ᵁ V)) (pow_zero A.e)
    · exact (act_preimage A g _).trans (congrArg (fun t : A.X ⟶ A.X => fibreOpen A.f (t ⁻¹ᵁ V)) (pow_succ A.e r)).symm

end Free

theorem free : St_Finiteness → St_Free := fun fin k A V hV h ℓ _ => by
  obtain ⟨_, G⟩ := fin k A.f A.proper V ℓ
  refine ⟨fun i n => G.finite i n, fun i => ?_, G.zero.mono fun i z => ?_, .of_forall fun _ g => Finset.sum_eq_zero fun i _ => ?_⟩
  · rw [Free.tower_space]
    exact G.fg i
  · rw [Free.tower_space]
    exact z
  · exact (congrArg (_ * ·) (Free.trace_zero A V hV h ℓ i g)).trans (mul_zero _)

end MainClauses.ArithmeticGeometry.Complete
