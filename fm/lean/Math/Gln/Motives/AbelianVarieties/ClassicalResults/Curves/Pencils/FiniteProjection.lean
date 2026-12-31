import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian MvPolynomial Pre

section Algebra
variable {A B S ι : Type} [CommRing A] [CommRing B] [CommRing S] [Fintype ι]

def monomialSpan (A : Type) [CommRing A] [Algebra A B] (p : ι → B) (m : ℕ) : Submodule A B :=
  Submodule.span A {x | ∃ e : ι → ℕ, ∑ i, e i ≤ m ∧ x = ∏ i, p i ^ e i}

theorem eval₂_mem_monomialSpan [Algebra A B] (χ : S →+* B) (hχ : ∀ s, χ s ∈ (algebraMap A B).range) (p : ι → B) {m : ℕ}
    {c : MvPolynomial ι S} (hc : c.totalDegree ≤ m) : eval₂ χ p c ∈ monomialSpan A p m := by
  rw [eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨a, ha⟩ := hχ (c.coeff d)
  rw [← ha, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, le_trans ?_ ((le_totalDegree hd).trans hc), rfl⟩)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]

theorem finite_adjoin_of_pow_mem [Algebra A B] (p : ι → B) {m : ℕ} (h : ∀ i, p i ^ (m + 1) ∈ monomialSpan A p m) :
    Module.Finite A (Algebra.adjoin A (Set.range p)) := by
  classical
  let W : Submodule A B := Submodule.span A (Set.range fun e : ι → Fin (m + 1) => ∏ i, p i ^ (e i : ℕ))
  have key : ∀ (N : ℕ) (d : ι → ℕ), ∑ i, d i = N → ∏ i, p i ^ d i ∈ W := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro d hd
    by_cases hlt : ∀ i, d i < m + 1
    · exact Submodule.subset_span ⟨fun i => ⟨d i, hlt i⟩, rfl⟩
    simp only [not_forall, not_lt] at hlt
    obtain ⟨i, hi⟩ := hlt
    obtain ⟨d', rfl⟩ : ∃ d' : ι → ℕ, d = (Pi.single i (m + 1) : ι → ℕ) + d' := by
      refine exists_add_of_le fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa using hi
      · simp [Pi.single_eq_of_ne hj]
    have e1 : ∏ j, p j ^ ((Pi.single i (m + 1) : ι → ℕ) j + d' j) = (∏ j, p j ^ d' j) * p i ^ (m + 1) := by
      rw [Finset.prod_congr rfl fun j _ => pow_add (p j) ((Pi.single i (m + 1) : ι → ℕ) j) (d' j), Finset.prod_mul_distrib, mul_comm,
        Finset.prod_eq_single i (f := fun j => p j ^ (Pi.single i (m + 1) : ι → ℕ) j)
        (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (by simp), Pi.single_eq_same]
    have e2 : m + 1 + ∑ j, d' j = N := by
      rw [← hd]; simp [Finset.sum_add_distrib]
    have hle : monomialSpan A p m ≤ W.comap (LinearMap.mulLeft A (∏ j, p j ^ d' j)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨e, he, rfl⟩
      have := ih (∑ j, (d' + e) j) (by simp only [Pi.add_apply, Finset.sum_add_distrib]; omega) (d' + e) rfl
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib] at this
      exact this
    simp only [Pi.add_apply]
    rw [e1]
    exact hle (h i)
  have hW : Subalgebra.toSubmodule (Algebra.adjoin A (Set.range p)) = W := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_range_eq_range_aeval] at hx
      obtain ⟨c, rfl⟩ := hx
      change eval₂ (algebraMap A B) p c ∈ W
      rw [eval₂_eq']
      refine Submodule.sum_mem _ fun d _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (key _ d rfl)
    · rintro _ ⟨e, rfl⟩
      exact Subalgebra.prod_mem (Algebra.adjoin A (Set.range p)) fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
  have : (Subalgebra.toSubmodule (Algebra.adjoin A (Set.range p))).FG := hW ▸ Submodule.fg_span (Set.finite_range _)
  exact Module.Finite.iff_fg.2 this

theorem finite_of_pow_mem [Algebra A B] (χ : S →+* B) (hχ : ∀ s, χ s ∈ (algebraMap A B).range) (p : ι → B) {m : ℕ}
    (hf : (eval₂Hom χ p).Finite) (h : ∀ i, p i ^ (m + 1) ∈ monomialSpan A p m) : Module.Finite A B := by
  have := finite_adjoin_of_pow_mem p h
  have hm : ∀ c, eval₂Hom χ p c ∈ Algebra.adjoin A (Set.range p) := fun c => by
    induction c using MvPolynomial.induction_on with
    | C a => obtain ⟨b, hb⟩ := hχ a; rw [eval₂Hom_C, ← hb]; exact Subalgebra.algebraMap_mem _ _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha => rw [map_mul, eval₂Hom_X']; exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)
  have : Module.Finite (Algebra.adjoin A (Set.range p)) B := RingHom.finite_algebraMap.1
    (RingHom.Finite.of_comp_finite (f := (eval₂Hom χ p).codRestrict (Algebra.adjoin A (Set.range p)) hm) hf)
  exact Module.Finite.trans (Algebra.adjoin A (Set.range p)) B

end Algebra

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n}

theorem pencil_relations (hM : M.IsModel g) (hN : HomogeneousNullstellensatzInFamily) {σ τ : V n R} {υ : Fin (g - 1) → V n R} (h : M.Pencil σ τ υ)
    {κ : Type} [Fintype κ] (l : κ → V n R) : ∃ m : ℕ, ∀ j, ∃ (a b : MvPolynomial (Fin (n + 1)) R)
      (c : Fin (g - 1) → MvPolynomial (Fin (n + 1)) R), a.totalDegree ≤ m ∧ b.totalDegree ≤ m ∧ (∀ k, (c k).totalDegree ≤ m) ∧
      ∀ (S : Type) [CommRing S] (φ : R →+* S) (p : V n S), M.IsOnCone φ p → lin φ (l j) p ^ (m + 1) =
        eval₂ φ p a * lin φ σ p + eval₂ φ p b * lin φ τ p + ∑ k, eval₂ φ p (c k) * lin φ (υ k) p := by
  choose e he using hM.homog
  let F : Fin M.k ⊕ Option (Option (Fin (g - 1))) → MvPolynomial (Fin (n + 1)) R :=
    Sum.elim M.G fun o => linearFormPolynomial₂ (o.elim σ fun o => o.elim τ υ)
  obtain ⟨m₀, hm₀⟩ := hN.all F (by
    intro K _ φ p hp
    by_contra hc
    simp only [not_exists, not_not] at hc
    rcases (h K φ p hp (fun a => hc (.inl a)) fun k => (eval_linearFormPolynomial₂ _ _ _).symm.trans (hc (.inr (some (some k))))).1 with e | e
    · exact e ((eval_linearFormPolynomial₂ _ _ _).symm.trans (hc (.inr none)))
    · exact e ((eval_linearFormPolynomial₂ _ _ _).symm.trans (hc (.inr (some none)))))
  have hr : ∀ j, ∃ m, linearFormPolynomial₂ (l j) ^ m ∈ Ideal.span (Set.range F) := fun j =>
    show linearFormPolynomial₂ (l j) ∈ (Ideal.span (Set.range F)).radical from
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ⟨m₀, hm₀ i⟩
  choose m hm using hr
  refine ⟨Finset.univ.sup m, fun j => ?_⟩
  obtain ⟨c, hc, hs⟩ := hN.coeff F (Sum.elim e fun _ => 1) (linearFormPolynomial₂ (l j) ^ (Finset.univ.sup m + 1)) (Finset.univ.sup m + 1)
    (by
      rintro (a | o)
      exacts [he a, isHomogeneous_linearFormPolynomial _])
    (by simpa using (isHomogeneous_linearFormPolynomial (l j)).pow (Finset.univ.sup m + 1))
    (Ideal.pow_mem_of_pow_mem _ (hm j) (Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ j))))
  refine ⟨c (.inr none), c (.inr (some none)), fun k => c (.inr (some (some k))), (hc _).1.totalDegree_le,
    (hc _).1.totalDegree_le, fun k => (hc _).1.totalDegree_le, fun S _ φ p hp => ?_⟩
  rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _] at hs
  have := congrArg (eval₂Hom φ p) hs
  simp only [map_pow, map_sum, map_add, map_mul, Fintype.sum_sum_type, Fintype.sum_option, F, Sum.elim_inl, Sum.elim_inr,
    Option.elim_none, Option.elim_some, coe_eval₂Hom, eval_linearFormPolynomial₂, hp _, mul_zero, Finset.sum_const_zero, zero_add] at this
  rw [this, add_assoc]

theorem rep_finite (hM : M.IsModel g) (hB : RepBasic M) {S L : Type} [CommRing S] {φ : R →+* S} {l : V n R} {μ : L → V n R}
    {N : ℕ} (hN : IsUnit (N : S)) (B : M.Rep φ l μ N) : (eval₂Hom (algebraMap S B.B) B.p).Finite := by
  obtain ⟨B₁⟩ := hB.nonempty φ l μ 1 (by simp)
  have hf : M.Fits l μ (1 • N • B.Q) B.p := by rw [one_smul]; exact B.fits
  obtain ⟨α, ⟨h1, h2⟩, -⟩ := B₁.univ B.B (algebraMap S B.B) _ (N • B.Q) B.p rfl hf
  have h3 := (hB.cover N B₁ B { α with commutes' := fun s => RingHom.congr_fun h1 s } (one_mul N).symm hN h2).1
  have h4 := hM.rep_p B₁ h2 hf.1 hf.2.1
  have h5 : eval₂Hom (algebraMap S B.B) B.p = α.comp (eval₂Hom (algebraMap S B₁.B) B₁.p) := by
    rw [comp_eval₂Hom, h1, ← h4]; rfl
  rw [h5]
  exact RingHom.Finite.comp h3 (RingHom.Finite.of_surjective _ (hB.one B₁).1)

theorem finite_of_mem_range (hM : M.IsModel g) (hN : HomogeneousNullstellensatzInFamily) (hB : RepBasic M) {σ τ : V n R} {υ : Fin (g - 1) → V n R}
    (h : M.Pencil σ τ υ) {S L A : Type} [CommRing S] [CommRing A] {φ : R →+* S} {μ : L → V n R} {N : ℕ} (hu : IsUnit (N : S))
    (B : M.Rep φ σ μ N) (f : A →+* B.B) (h1 : ∀ s, algebraMap S B.B s ∈ f.range) (h2 : B.fn τ ∈ f.range)
    (h3 : ∀ k, B.fn (υ k) ∈ f.range) : f.Finite := by
  let := f.toAlgebra
  obtain ⟨m, hm⟩ := pencil_relations hM hN h fun i : Fin (n + 1) => Pi.single i 1
  refine finite_of_pow_mem (m := m) (algebraMap S B.B) h1 B.p (rep_finite hM hB hu B) fun i => ?_
  obtain ⟨a, b, c, ha, hb, hc, e⟩ := hm i
  have e := e B.B ((algebraMap S B.B).comp φ) B.p (hM.has_on B.fits.1).2
  have hmem : ∀ (c : MvPolynomial (Fin (n + 1)) R) (x : B.B), c.totalDegree ≤ m → x ∈ f.range →
      eval₂ ((algebraMap S B.B).comp φ) B.p c * x ∈ monomialSpan A B.p m := by
    rintro c _ hc ⟨x, rfl⟩
    rw [mul_comm]
    exact Submodule.smul_mem _ x (eval₂_mem_monomialSpan _ (fun r => h1 (φ r)) B.p hc)
  rw [lin_single] at e
  rw [e]
  exact add_mem (add_mem (hmem _ _ ha (by rw [B.fits.2.1]; exact one_mem _)) (hmem _ _ hb h2))
    (Submodule.sum_mem _ fun k _ => hmem _ _ (hc k) (h3 k))

theorem pencilFinite_of (hM : M.IsModel g) (hN : HomogeneousNullstellensatzInFamily) (hB : RepBasic M) : PencilFinite M g := by
  intro σ τ υ h S _ φ N hu
  refine ⟨fun A => ?_, fun B => ⟨?_, ?_⟩⟩
  · exact finite_of_mem_range hM hN hB h hu A _ (fun s => ⟨C s, aeval_C _ _⟩) ⟨X none, aeval_X _ _⟩
      fun k => ⟨X (some k), aeval_X _ _⟩
  · exact finite_of_mem_range hM hN hB h hu B _ (fun s => ⟨.C s, Polynomial.aeval_C _ _⟩) ⟨.X, Polynomial.aeval_X _⟩
      fun k => ⟨0, (map_zero _).trans (B.fits.2.2 k).symm⟩
  · exact finite_of_mem_range hM hN hB h hu B _ (fun s => ⟨C s, aeval_C _ _⟩) ⟨X (), aeval_X _ _⟩
      fun k => ⟨0, (map_zero _).trans (B.fits.2.2 k).symm⟩

end AbelianMotives.ClassicalResults₂.Cv
