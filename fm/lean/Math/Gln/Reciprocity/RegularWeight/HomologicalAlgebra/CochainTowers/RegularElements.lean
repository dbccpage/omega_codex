import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Algebra.Polynomial.GroupRingAction
section

open NormFunctor (ratioNormIdeal diamondEliminationIdeal)
open Polynomial

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RegularModuloRelations
section
variable {R₁ R V₁ V ι : Type} [CommRing R₁] [CommRing R] [AddCommGroup V₁] [Module R₁ V₁] [AddCommGroup V] [Module R V]
abbrev relationSubmodule (u : ι → R) (S : Set ι) (V : Type) [AddCommGroup V] [Module R V] : Submodule R V := Ideal.span (u '' S) • ⊤
structure Spc (ev : R₁ →+* R) (p : V₁ →+ V) (t : R₁) : Prop where
  sr : Function.Surjective ev
  sp : Function.Surjective p
  lin : ∀ r v, p (r • v) = ev r • p v
  evt : ev t = 0
  reg : ∀ v : V₁, t • v = 0 → v = 0
  ker : ∀ v, p v = 0 → ∃ z, v = t • z
variable {ev : R₁ →+* R} {p : V₁ →+ V} {t : R₁}
theorem Spc.push (h : Spc ev p t) {I₁ : Ideal R₁} {I : Ideal R} (hI : ∀ x ∈ I₁, ev x ∈ I) (v : V₁)
    (hv : v ∈ (I₁ • ⊤ : Submodule R₁ V₁)) : p v ∈ (I • ⊤ : Submodule R V) :=
  Submodule.smul_induction_on hv (fun r hr n _ => by rw [h.lin]; exact Submodule.smul_mem_smul (hI r hr) trivial)
    fun x y hx hy => by rw [map_add]; exact add_mem hx hy
theorem Spc.pull (h : Spc ev p t) {I₁ : Ideal R₁} {I : Ideal R} (hI : I ≤ I₁.map ev) (v : V₁)
    (hv : p v ∈ (I • ⊤ : Submodule R V)) : ∃ z, v - t • z ∈ (I₁ • ⊤ : Submodule R₁ V₁) := by
  have : ∀ x ∈ (I • ⊤ : Submodule R V), ∃ i ∈ (I₁ • ⊤ : Submodule R₁ V₁), p i = x := fun x hx =>
    Submodule.smul_induction_on hx (fun r hr n _ => by
      obtain ⟨r₁, h1, rfl⟩ := (Ideal.mem_map_iff_of_surjective ev h.sr).1 (hI hr)
      obtain ⟨n₁, rfl⟩ := h.sp n
      exact ⟨r₁ • n₁, Submodule.smul_mem_smul h1 trivial, h.lin _ _⟩)
      fun x y ⟨i, hi, e⟩ ⟨j, hj, e'⟩ => ⟨i + j, add_mem hi hj, by rw [map_add, e, e']⟩
  obtain ⟨i, hi, e⟩ := this _ hv
  obtain ⟨z, hz⟩ := h.ker (v - i) (by rw [map_sub, e, sub_self])
  exact ⟨z, by rw [← hz, sub_sub_cancel]; exact hi⟩
theorem span_map (ev : R₁ →+* R) (u : ι → R₁) (S : Set ι) : (Ideal.span (u '' S)).map ev = Ideal.span ((fun l => ev (u l)) '' S) := by
  rw [Ideal.map_span, Set.image_image]
theorem mem_relS_insert_iff (u : ι → R₁) (l : ι) (S : Set ι) (v : V₁) : v ∈ relationSubmodule u (insert l S) V₁ ↔ ∃ z, v - u l • z ∈ relationSubmodule u S V₁ := by
  unfold relationSubmodule
  rw [Set.image_insert_eq, Ideal.span_insert, Submodule.sup_smul, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Submodule.ideal_span_singleton_smul] at ha
    obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ha
    exact ⟨z, by rwa [add_sub_cancel_left]⟩
  · rintro ⟨z, hz⟩
    exact ⟨u l • z, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial, _, hz, by abel⟩
theorem Spc.mem_relationSubmodule_of_smul_mem (h : Spc ev p t) (u N : ι → R₁) (hN : ∀ l, u l * N l = 0)
    (ct : ∀ (S : Set ι) l, l ∉ S → ∀ v : V, ev (u l) • v ∈ relationSubmodule (fun l => ev (u l)) S V →
      ∃ v', v - ev (N l) • v' ∈ relationSubmodule (fun l => ev (u l)) S V) (S : Finset ι) :
    ∀ v : V₁, t • v ∈ relationSubmodule u S V₁ → v ∈ relationSubmodule u S V₁ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro v hv
    simp only [relationSubmodule, Finset.coe_empty, Set.image_empty, Ideal.span_empty, Submodule.bot_smul, Submodule.mem_bot] at hv ⊢
    exact h.reg v hv
  | insert l S hl ih =>
    intro v hv
    rw [Finset.coe_insert, mem_relS_insert_iff] at hv ⊢
    obtain ⟨z, hz⟩ := hv
    have h1 := h.push (I := Ideal.span ((fun l => ev (u l)) '' S)) (fun x hx => span_map ev u S ▸ Ideal.mem_map_of_mem ev hx) _ hz
    rw [map_sub, h.lin, h.lin, h.evt, zero_smul, zero_sub, neg_mem_iff] at h1
    obtain ⟨v', hv'⟩ := ct S l (by simpa using hl) _ h1
    obtain ⟨z', rfl⟩ := h.sp v'
    rw [← h.lin, ← map_sub] at hv'
    obtain ⟨y, hy⟩ := h.pull (span_map ev u S).ge _ hv'
    refine ⟨y, ih _ ?_⟩
    have := add_mem hz (Submodule.smul_mem _ (u l) hy)
    convert this using 1
    rw [smul_sub, smul_sub, smul_sub, ← mul_smul (u l) (N l), hN, zero_smul, smul_comm t (u l)]; abel
end

section
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
theorem coeff_X_smul (v : PolynomialModule R V) (k : ℕ) : ((X : R[X]) • v).coeff (k + 1) = v.coeff k := by
  rw [← monomial_one_one_eq_X, PolynomialModule.monomial_smul_apply]; simp
theorem coeff_C_smul (c : R) (v : PolynomialModule R V) (k : ℕ) : ((C c : R[X]) • v).coeff k = c • v.coeff k := by
  rw [← monomial_zero_left, PolynomialModule.monomial_smul_apply]; simp
theorem specialization_eval (c : R) : Spc (evalRingHom c) (PolynomialModule.eval (M := V) c).toAddMonoidHom (X - C c) where
  sr r := ⟨C r, by simp⟩
  sp v := ⟨PolynomialModule.single R 0 v, by simp⟩
  lin r v := PolynomialModule.eval_smul r v c
  evt := by simp
  reg v hv := by
    have h1 : ∀ k, v.coeff k = c • v.coeff (k + 1) := fun k => by
      rw [sub_smul, sub_eq_zero] at hv
      rw [← coeff_X_smul, hv, coeff_C_smul]
    have h2 : ∀ n k, v.coeff k = c ^ n • v.coeff (k + n) := fun n k => by
      induction n with
      | zero => simp
      | succ n ih => rw [ih, h1 (k + n), pow_succ, mul_smul]; rfl
    refine PolynomialModule.coeff_injective (Finsupp.ext fun k => ?_)
    have : v.coeff (k + (v.coeff.support.sup id + 1)) = 0 := by
      by_contra hne
      have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
      simp only [id] at this; omega
    rw [h2 (v.coeff.support.sup id + 1) k, this, smul_zero]; rfl
  ker v hv := by
    have : ∀ v : PolynomialModule R V, ∃ z, v - PolynomialModule.single R 0 (PolynomialModule.eval c v) = (X - C c : R[X]) • z := by
      intro v
      induction v using PolynomialModule.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [map_add, PolynomialModule.single_add, smul_add, ← ha, ← hb]; abel⟩
      | single k m =>
        obtain ⟨g, hg⟩ := sub_dvd_pow_sub_pow (X : R[X]) (C c) k
        refine ⟨g • PolynomialModule.single R 0 m, ?_⟩
        rw [← mul_smul, ← hg, sub_smul, ← C_pow, ← monomial_one_right_eq_X_pow, ← monomial_zero_left,
          PolynomialModule.monomial_smul_single, PolynomialModule.monomial_smul_single]
        simp
    obtain ⟨z, hz⟩ := this v
    have hv' : PolynomialModule.eval c v = 0 := hv
    exact ⟨z, by rwa [hv', PolynomialModule.single_zero, sub_zero] at hz⟩
def cfM {V' : Type} [AddCommGroup V'] [Module R V'] (s : V →+ V') : PolynomialModule R V →+ PolynomialModule R V' :=
  ((PolynomialModule.coeffAddEquiv (R := R)).symm.toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom s)).comp
    (PolynomialModule.coeffAddEquiv (R := R)).toAddMonoidHom
theorem coeffMap_single₂ {V' : Type} [AddCommGroup V'] [Module R V'] (s : V →+ V') (k : ℕ) (v : V) :
    cfM s (PolynomialModule.single R k v) = PolynomialModule.single R k (s v) := by
  apply PolynomialModule.coeff_injective
  show Finsupp.mapRange s s.map_zero (Finsupp.single k v) = Finsupp.single k (s v)
  simp
theorem single_mem {I : Ideal R} {I₁ : Ideal R[X]} (hI : ∀ x ∈ I, C x ∈ I₁) (k : ℕ) (v : V) (hv : v ∈ (I • ⊤ : Submodule R V)) :
    PolynomialModule.single R k v ∈ (I₁ • ⊤ : Submodule R[X] (PolynomialModule R V)) :=
  Submodule.smul_induction_on hv (fun r hr n _ => by
      have : PolynomialModule.single R k (r • n) = (C r : R[X]) • PolynomialModule.single R k n := by
        rw [← monomial_zero_left, PolynomialModule.monomial_smul_single, zero_add]
      rw [this]; exact Submodule.smul_mem_smul (hI r hr) trivial)
    fun x y hx hy => by rw [PolynomialModule.single_add]; exact add_mem hx hy
end
end RegularModuloRelations
end Classicality
end
end
section

open MvPolynomial

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PolynomialRelationClosure
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] {σ : Type}
structure IsRingClosedRelation (G : ∀ n, R n → R' n → Prop) : Prop where
  zero : ∀ n, G n 0 0
  one : ∀ n, G n 1 1
  add : ∀ n a a' b b', G n a a' → G n b b' → G n (a + b) (a' + b')
  mul : ∀ n a a' b b', G n a a' → G n b b' → G n (a * b) (a' * b')
  neg : ∀ n a a', G n a a' → G n (-a) (-a')
variable {G : ∀ n, R n → R' n → Prop}
theorem IsRingClosedRelation.sub (hG : IsRingClosedRelation G) (n : ℕ) (a a' b b') (ha : G n a a') (hb : G n b b') : G n (a - b) (a' - b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hG.add n _ _ _ _ ha (hG.neg n _ _ hb)
theorem IsRingClosedRelation.sum (hG : IsRingClosedRelation G) (n : ℕ) {ι : Type} (s : Finset ι) (f : ι → R n) (f' : ι → R' n) (h : ∀ i ∈ s, G n (f i) (f' i)) :
    G n (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hG.zero n
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact hG.add n _ _ _ _ (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem polyRel_add (hG : IsRingClosedRelation G) {b b' d d'} (h1 : CoeffwiseRelated σ G b b') (h2 : CoeffwiseRelated σ G d d') : CoeffwiseRelated σ G (b + d) (b' + d') :=
  fun n m => by simpa only [Pi.add_apply, coeff_add] using hG.add n _ _ _ _ (h1 n m) (h2 n m)
theorem polyRel_sub (hG : IsRingClosedRelation G) {b b' d d'} (h1 : CoeffwiseRelated σ G b b') (h2 : CoeffwiseRelated σ G d d') : CoeffwiseRelated σ G (b - d) (b' - d') :=
  fun n m => by simpa only [Pi.sub_apply, coeff_sub] using hG.sub n _ _ _ _ (h1 n m) (h2 n m)
theorem polyRel_mul (hG : IsRingClosedRelation G) {b b' d d'} (h1 : CoeffwiseRelated σ G b b') (h2 : CoeffwiseRelated σ G d d') : CoeffwiseRelated σ G (b * d) (b' * d') :=
  fun n m => by
    classical
    simp only [Pi.mul_apply]
    rw [CompatibilityTheory.MvPolynomial.coeff_mul, CompatibilityTheory.MvPolynomial.coeff_mul]
    exact hG.sum n _ _ _ fun x _ => hG.mul n _ _ _ _ (h1 n x.1) (h2 n x.2)
theorem polyRel_zero (hG : IsRingClosedRelation G) : CoeffwiseRelated σ G 0 0 := fun n m => by simpa only [Pi.zero_apply, coeff_zero] using hG.zero n
theorem polyRel_one (hG : IsRingClosedRelation G) : CoeffwiseRelated σ G 1 1 := fun n m => by
  classical
  simp only [Pi.one_apply]
  rw [CompatibilityTheory.MvPolynomial.coeff_one, CompatibilityTheory.MvPolynomial.coeff_one]
  split_ifs
  · exact hG.one n
  · exact hG.zero n
theorem polyRel_C (hG : IsRingClosedRelation G) (r : ∀ n, R n) (r' : ∀ n, R' n) (h : ∀ n, G n (r n) (r' n)) :
    CoeffwiseRelated σ G (fun n => C (r n)) (fun n => C (r' n)) := fun n m => by
  classical
  rw [CompatibilityTheory.MvPolynomial.coeff_C, CompatibilityTheory.MvPolynomial.coeff_C]
  split_ifs
  · exact h n
  · exact hG.zero n
theorem polyRel_X (hG : IsRingClosedRelation G) (a : σ) : CoeffwiseRelated σ G (fun _ => X a) (fun _ => X a) := fun n m => by
  classical
  show G n ((monomial (Finsupp.single a 1) (1 : R n)).coeff m) ((monomial (Finsupp.single a 1) (1 : R' n)).coeff m)
  rw [_root_.CompatibilityTheory.MvPolynomial.coeff_monomial, _root_.CompatibilityTheory.MvPolynomial.coeff_monomial]
  split_ifs
  · exact hG.one n
  · exact hG.zero n
theorem exists_polyRel_lift (hG : IsRingClosedRelation G) (hs : ∀ n r', ∃ r, G n r r') (b' : ∀ n, MvPolynomial σ (R' n)) : ∃ b, CoeffwiseRelated σ G b b' := by
  classical
  let L : ∀ n, R' n → R n := fun n r' => if r' = 0 then 0 else Classical.choose (hs n r')
  have hL : ∀ n r', G n (L n r') r' := fun n r' => by
    by_cases h : r' = 0
    · simp only [L, if_pos h]; rw [h]; exact hG.zero n
    · simp only [L, if_neg h]; exact Classical.choose_spec (hs n r')
  have hL0 : ∀ n, L n 0 = 0 := fun n => by simp [L]
  refine ⟨fun n => ∑ d ∈ (b' n).support, monomial d (L n (coeff d (b' n))), fun n m => ?_⟩
  simp only [coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · exact hL n _
  · have h0 : coeff m (b' n) = 0 := by simpa [MvPolynomial.mem_support_iff] using h
    rw [h0]; exact hG.zero n
end PolynomialRelationClosure
end Classicality
end
end
section

open MvPolynomial

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OccurrenceTransfer
open PolynomialRelationClosure
section
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
theorem cl_intertwines_both_ways {𝒳 : PrimeToPFunctor A Γ U R} {𝒴 : PrimeToPFunctor A Γ U R'} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V)
    (τ' : ∀ n X, ((𝒴.F n).obj X).V →+ ((𝒳.F n).obj X).V) :
    IsRingClosedRelation (fun n r r' => IsIntertwined τ n r r' ∧ IsIntertwined τ' n r' r) where
  zero n := ⟨fun X v => by rw [zero_smul, zero_smul, map_zero], fun X v => by rw [zero_smul, zero_smul, map_zero]⟩
  one n := ⟨fun X v => by rw [one_smul, one_smul], fun X v => by rw [one_smul, one_smul]⟩
  add n a a' b b' ha hb := ⟨fun X v => by rw [add_smul, add_smul, map_add, ha.1 X v, hb.1 X v],
    fun X v => by rw [add_smul, add_smul, map_add, ha.2 X v, hb.2 X v]⟩
  mul n a a' b b' ha hb := ⟨fun X v => by rw [mul_smul, mul_smul, ha.1 X, hb.1 X v],
    fun X v => by rw [mul_smul, mul_smul, ha.2 X, hb.2 X v]⟩
  neg n a a' ha := ⟨fun X v => by rw [neg_smul, neg_smul, map_neg, ha.1 X v],
    fun X v => by rw [neg_smul, neg_smul, map_neg, ha.2 X v]⟩
end
end OccurrenceTransfer
theorem OccurrenceTransfer.occRel : T.OccurrenceTransferCorrespondence := by
  intro hK A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ R' _ 𝒴 τ τ' c M a u z G hz hτ hτ' hc hcz hsurj hs hocc
  have hG : PolynomialRelationClosure.IsRingClosedRelation G := OccurrenceTransfer.cl_intertwines_both_ways τ τ'
  have s1 : SemilinearNatMap 𝒳 𝒴 G τ := ⟨hτ.nat, hτ.rho, fun n X r r' v h => h.1 X v⟩
  have s2 : SemilinearNatMap 𝒴 𝒳 (fun n r' r => G n r r') τ' := ⟨hτ'.nat, hτ'.rho, fun n X r' r v h => h.2 X v⟩
  have hth : CoeffwiseRelated σ G (𝒳.th a u) (𝒴.th a u) :=
    PolynomialRelationClosure.polyRel_sub hG (PolynomialRelationClosure.polyRel_X hG a) (PolynomialRelationClosure.polyRel_C hG (fun n => 𝒳.s n u) (fun n => 𝒴.s n u) fun n => hs n u)
  have key : ∀ b b', CoeffwiseRelated σ G b b' → (∀ j, ((𝒴.cy P 𝒜 ℬ M).cone (𝒴.th a u)).KillsCohomology₂ U j b') → b ∈ z := by
    intro b b' h hk
    have h1 : cR σ c * b ∈ z := hocc _ fun j => hK A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ R' 𝒴 G τ τ' c M [(𝒳.th a u, 𝒴.th a u)] b b' j
      s1 s2 hc (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hth) h (hk j)
    exact (hz.mem_or_mem h1).resolve_left hcz
  have kz : ∀ j, ((𝒴.cy P 𝒜 ℬ M).cone (𝒴.th a u)).KillsCohomology₂ U j 0 := fun j i =>
    Filter.Eventually.of_forall fun n x => zero_smul _ x
  have diff : ∀ b b2 b', CoeffwiseRelated σ G b b' → CoeffwiseRelated σ G b2 b' → b - b2 ∈ z := by
    intro b b2 b' h h2
    have := PolynomialRelationClosure.polyRel_sub hG h h2
    rw [sub_self] at this
    exact key _ 0 this kz
  let z' : Ideal (∀ n, MvPolynomial σ (R' n)) :=
    { carrier := {b' | ∃ b, CoeffwiseRelated σ G b b' ∧ b ∈ z}
      add_mem' := fun {x y} ⟨b1, h1, m1⟩ ⟨b2, h2, m2⟩ => ⟨b1 + b2, PolynomialRelationClosure.polyRel_add hG h1 h2, z.add_mem m1 m2⟩
      zero_mem' := ⟨0, PolynomialRelationClosure.polyRel_zero hG, z.zero_mem⟩
      smul_mem' := fun r' {x} ⟨b, h, m⟩ => by
        obtain ⟨r, hr⟩ := PolynomialRelationClosure.exists_polyRel_lift hG hsurj r'
        exact ⟨r * b, PolynomialRelationClosure.polyRel_mul hG hr h, z.mul_mem_left r m⟩ }
  have hiff : ∀ b b', CoeffwiseRelated σ G b b' → (b ∈ z ↔ b' ∈ z') := by
    intro b b' h
    refine ⟨fun hb => ⟨b, h, hb⟩, fun ⟨b2, h2, m2⟩ => ?_⟩
    have := z.add_mem (diff b b2 b' h h2) m2
    rwa [sub_add_cancel] at this
  refine ⟨z', ⟨?_, ?_⟩, ?_, hiff⟩
  · rw [Ideal.ne_top_iff_one]
    intro h1
    exact hz.ne_top ((Ideal.eq_top_iff_one _).2 ((hiff 1 1 (PolynomialRelationClosure.polyRel_one hG)).2 h1))
  · intro x y hxy
    obtain ⟨bx, hx⟩ := PolynomialRelationClosure.exists_polyRel_lift hG hsurj x
    obtain ⟨b2, hy⟩ := PolynomialRelationClosure.exists_polyRel_lift hG hsurj y
    rcases hz.mem_or_mem ((hiff _ _ (PolynomialRelationClosure.polyRel_mul hG hx hy)).2 hxy) with h | h
    · exact Or.inl ((hiff _ _ hx).1 h)
    · exact Or.inr ((hiff _ _ hy).1 h)
  · intro b' hb'
    obtain ⟨b, hb⟩ := PolynomialRelationClosure.exists_polyRel_lift hG hsurj b'
    exact (hiff b b' hb).1 (key b b' hb hb')
end Classicality
end
end
section

open CategoryTheory
open NormFunctor (diamondEliminationIdeal)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IntertwinerDescent
theorem nat_apply {A k Γ : Type} [CommRing A] [CommRing k] [Group Γ] {F G : ModuleCat.{0} A ⥤ Rep.{0} k Γ} (τ : F ⟶ G)
    {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v) : (τ.app Y).hom ((F.map f).hom v) = (G.map f).hom ((τ.app X).hom v) :=
  congrArg (fun f => f.hom v) (τ.naturality f)
theorem hom_smul {k Γ : Type} [CommRing k] [Group Γ] {V V' : Rep.{0} k Γ} (f : V ⟶ V') (r : k) (v : V.V) :
    f.hom (r • v) = r • f.hom v := map_smul f.hom.toLinearMap r v
theorem tau_mem {R R' V V' ι : Type} [CommRing R] [CommRing R'] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R' V']
    (τ : V →+ V') (δ : ι → Rˣ) (P : ι → R) (N : Submodule R' V')
    (h : ∀ l v, τ (((δ l : R) - 1 - P l) • v) ∈ N) (w : V) (hw : w ∈ (diamondEliminationIdeal δ P • ⊤ : Submodule R V)) : τ w ∈ N := by
  have key : ∀ x ∈ diamondEliminationIdeal δ P, ∀ v, τ (x • v) ∈ N := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact h l
    | zero => intro v; rw [zero_smul, map_zero]; exact N.zero_mem
    | add x y _ _ hx hy => intro v; rw [add_smul, map_add]; exact N.add_mem (hx v) (hy v)
    | smul a x _ hx => intro v; rw [smul_eq_mul, mul_comm, mul_smul]; exact hx _
  exact Submodule.smul_induction_on hw (fun x hx v _ => key x hx v) fun w w' h1 h2 => by rw [map_add]; exact N.add_mem h1 h2
end IntertwinerDescent
theorem IntertwinerDescent.desc : T.Desc := by
  intro A Γ ι ι' W W' _ _ _ _ _ _ U R R' _ _ _ _ 𝒞 ℰ 𝒞' ℰ' M M' δ δ' P P' h h' τ π π' hτ hπ hπ' hδ
  have hN : ∀ n X w, w ∈ (diamondEliminationIdeal (δ n) (P n) • ⊤ : Submodule (R n) ((𝒞.F n).obj X).V) →
      ((π' n).app X).hom (τ n X w) = 0 := fun n X w hw =>
    hπ' n X _ (IntertwinerDescent.tau_mem (τ n X) (δ n) (P n) _ (hδ n X) w hw)
  let τE : ∀ n X, ((ℰ.F n).obj X).V →+ ((ℰ'.F n).obj X).V := fun n X =>
    AddMonoidHom.liftOfRightInverse ((π n).app X).hom.toLinearMap.toAddMonoidHom _
      (Function.rightInverse_surjInv (hπ n X).1)
      ⟨(((π' n).app X).hom.toLinearMap.toAddMonoidHom).comp (τ n X), fun w hw => by
        rw [AddMonoidHom.mem_ker] at hw ⊢
        exact hN n X w (((hπ n X).2 w).1 hw)⟩
  have hE : ∀ n X v, τE n X (((π n).app X).hom v) = ((π' n).app X).hom (τ n X v) := fun n X v =>
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ v
  have sE : SemilinearNatMap ℰ ℰ' (IsIntertwined τ) τE := by
    refine ⟨fun n X Y f v => ?_, fun n X γ v => ?_, fun n X r r' v hr => ?_⟩
    · obtain ⟨w, rfl⟩ := (hπ n X).1 v
      rw [← IntertwinerDescent.nat_apply, hE, hE, hτ.nat, IntertwinerDescent.nat_apply]
    · obtain ⟨w, rfl⟩ := (hπ n X).1 v
      rw [← Rep.hom_comm_apply, hE, hE, hτ.rho, Rep.hom_comm_apply]
    · obtain ⟨w, rfl⟩ := (hπ n X).1 v
      rw [← IntertwinerDescent.hom_smul, hE, hE, hτ.lin n X r r' w hr, IntertwinerDescent.hom_smul]
  refine ⟨τE, sE, hE, ?_⟩
  intro 𝒟 𝒟' s i s' i' hn hn' hsum
  have ex : ∀ n X v, ∃ v', i' n X v' = τE n X (i n X v) := by
    intro n X v
    obtain ⟨x, hx⟩ := (hn.rng n X (i n X v)).1 ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ := hsum n X x
    obtain ⟨y, hy⟩ := (hn'.rng n X _).2 ⟨v', rfl⟩
    exact ⟨y, by rw [hy, ← hv', hx]⟩
  choose τ0 hτ0 using ex
  let τD : ∀ n X, ((𝒟.F n).obj X).V →+ ((𝒟'.F n).obj X).V := fun n X =>
    { toFun := τ0 n X
      map_zero' := hn'.inj n X (by simp only [hτ0, map_zero])
      map_add' := fun v w => hn'.inj n X (by simp only [hτ0, map_add]) }
  have hD : ∀ n X v, τD n X v = τ0 n X v := fun _ _ _ => rfl
  refine ⟨τD, ⟨fun n X Y f v => ?_, fun n X γ v => ?_, fun n X r r' v hr => ?_⟩, fun n X v => hτ0 n X v⟩
  · apply hn'.inj n Y
    simp only [hD, hτ0, hn'.nat, hn.nat, sE.nat]
  · apply hn'.inj n X
    simp only [hD, hτ0, hn'.rho, hn.rho, sE.rho]
  · apply hn'.inj n X
    simp only [hD, hτ0, hn'.lin, hn.lin]
    exact hr X (i n X v)
end Classicality
end
end
