import Gln.Results.Clauses.Motives.ChowCohomology.PoincareDuality

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂ SP IsFiniteEtale)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow

namespace FiniteEtale

open Duality

variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {X Y Z : Scheme.{0}}

theorem card_fibre {P : Scheme.{0}} (c : X ⟶ Y) (φ : Y ⟶ Z) (q : P ⟶ Z) [Finite {x : P ⟶ X // x ≫ c ≫ φ = q}] [Finite {p : P ⟶ Y // p ≫ φ = q}]
    (e : ℚ_[ℓ]) (h : ∀ p : P ⟶ Y, Finite {x : P ⟶ X // x ≫ c = p} → (Nat.card {x : P ⟶ X // x ≫ c = p} : ℚ_[ℓ]) = e) :
    (Nat.card {x : P ⟶ X // x ≫ c ≫ φ = q} : ℚ_[ℓ]) = e * Nat.card {p : P ⟶ Y // p ≫ φ = q} := by
  have := Fintype.ofFinite {p : P ⟶ Y // p ≫ φ = q}
  have fin : ∀ p : {p : P ⟶ Y // p ≫ φ = q}, Finite {x : P ⟶ X // x ≫ c = p.1} := fun p =>
    Finite.of_injective (fun x => (⟨x.1, by rw [← Category.assoc, x.2, p.2]⟩ : {x : P ⟶ X // x ≫ c ≫ φ = q}))
      fun x y e => Subtype.ext (Subtype.mk.inj e)
  have E : (Σ p : {p : P ⟶ Y // p ≫ φ = q}, {x : P ⟶ X // x ≫ c = p.1}) ≃ {x : P ⟶ X // x ≫ c ≫ φ = q} :=
    { toFun := fun x => ⟨x.2.1, by rw [← Category.assoc, x.2.2, x.1.2]⟩
      invFun := fun x => ⟨⟨x.1 ≫ c, by rw [Category.assoc, x.2]⟩, x.1, rfl⟩
      left_inv := by
        rintro ⟨⟨p, hp⟩, x, rfl : x ≫ c = p⟩
        rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr E, Nat.card_sigma, Nat.cast_sum, Finset.sum_congr rfl fun p _ => h p.1 (fin p), Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Finset.card_univ, mul_comm]

theorem degree_at (degreeAt : St_degreeAt) (φ : Z ⟶ Space Qb d) [IsProper φ] {V : (Space Qb d).Opens} [Etale (φ ∣_ V)] {q : Sp Qb ⟶ Space Qb d}
    (hq : q ≫ Space.π Qb d = 𝟙 _) (hV : Set.range q ⊆ V) :
    Finite {x : Sp Qb ⟶ Z // x ≫ φ = q} ∧ HasDegree φ (Nat.card {x : Sp Qb ⟶ Z // x ≫ φ = q}) := by
  refine (degreeAt Qb d Z φ).2.1 q hq fun x hx => ⟨φ ⁻¹ᵁ V, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hV ⟨t, by rw [← hx, Scheme.Hom.comp_apply]⟩
  · rw [← morphismRestrict_ι]
    infer_instance

theorem prime_tr (S : St_cup ℓ) (hyper : St_hyper) (prime : St_prime) (proj : St_projection) (degreeAt : St_degreeAt) {f : Y ⟶ Sp Qb} (hf : SP d f)
    (pf : IsPrime d f) {c : X ⟶ Y} (hc : IsFiniteEtale c) (pc : IsPrime d (c ≫ f)) (w : H ℓ X (2 * d)) :
    primeTrace ℓ d f (tr c _ w) = primeTrace ℓ d (c ≫ f) w := by
  obtain ⟨tf, -, bf, -⟩ := (prime Qb ℓ cast_ne d _).1 f pf
  obtain ⟨tc, -, bc, -⟩ := (prime Qb ℓ cast_ne d _).1 _ pc
  obtain ⟨e, he⟩ : ∃ e : ℚ_[ℓ], tr c 0 (one ℓ X) = e • one ℓ Y := by
    obtain ⟨h⟩ := hyper Qb ℓ cast_ne
    obtain ⟨g, hg⟩ := bf.2 (prod d fun _ => h.h d)
    have gen : ∀ y, ∃ a : ℚ_[ℓ], y = a • g := fun y => ((h.top d).2 (primeTrace ℓ d f y)).imp fun a ha => bf.1 (by rw [map_smul, hg, ha])
    obtain ⟨e, he⟩ := gen (adicCupProduct _ (Nat.zero_add _) (tr c 0 (one ℓ X)) g)
    refine ⟨e, sub_eq_zero.1 (cup_nondeg S hf (Nat.zero_add _) _ fun y => ?_)⟩
    obtain ⟨a, rfl⟩ := gen y
    rw [map_smul, map_sub, LinearMap.sub_apply, he, map_smul, LinearMap.smul_apply, S.one_cup, sub_self, smul_zero]
  have trp : ∀ u : H ℓ Y (2 * d), tr c _ (pull c _ u) = e • u := fun u => by
    rw [← S.one_cup (Nat.zero_add _) (pull c _ u), tr_cup S hf hc, he, map_smul, LinearMap.smul_apply, S.one_cup]
  have cnt : ∀ p : Sp Qb ⟶ Y, Finite {x : Sp Qb ⟶ X // x ≫ c = p} → (Nat.card {x : Sp Qb ⟶ X // x ≫ c = p} : ℚ_[ℓ]) = e := fun p _ => by
    have := pull_tr_one S hc p
    rw [he, map_smul, S.pull_one] at this
    exact (smul_left_injective ℚ_[ℓ] (S.point Qb).1 this).symm
  obtain ⟨n, i, hi, rfl⟩ := pf.2.1
  obtain ⟨M, φ, V, ⟨hφ, -⟩, fφ, ne, et, dense, -⟩ := proj Qb d n Y i pf.2 ⊥ (by simp)
  obtain ⟨_, _⟩ := hc
  have := pc.1
  have et' : Etale ((c ≫ φ) ∣_ V) := by
    rw [morphismRestrict_comp]
    exact Etale.etale_comp (c ∣_ φ ⁻¹ᵁ V) (φ ∣_ V)
  have hφ' : (c ≫ φ) ≫ Space.π Qb d = c ≫ i ≫ Space.π Qb n := by rw [Category.assoc, hφ]
  obtain ⟨m, hm, pos⟩ := (degreeAt Qb d X (c ≫ φ)).2.2 V ne et'
  replace pos : (m : ℚ_[ℓ]) ≠ 0 := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := dense.inter_open_nonempty _ c.isOpenMap.isOpen_range (Set.range_nonempty _)
    exact Nat.cast_ne_zero.2 (pos ⟨⟨x, hx⟩⟩).ne'
  obtain ⟨x, rfl⟩ : ∃ x, w = pull (c ≫ φ) _ x :=
    ⟨(m : ℚ_[ℓ])⁻¹ • primeTrace ℓ d _ w, bc.1 (by rw [tc _ hφ' m hm, smul_inv_smul₀ pos])⟩
  obtain ⟨q, hq, hV⟩ := (degreeAt Qb d Y φ).1 V ne
  obtain ⟨_, d₁⟩ := degree_at degreeAt φ hq hV
  obtain ⟨_, d₂⟩ := degree_at degreeAt (c ≫ φ) hq hV
  rw [tc _ hφ' _ d₂, pull_comp, trp, map_smul, tf _ hφ _ d₁, card_fibre c φ q e cnt, mul_smul]

theorem trace_tr (S : St_cup ℓ) (sheets : SheetsOfFiniteMap) (hyper : St_hyper) (prime : St_prime) (proj : St_projection) (degreeAt : St_degreeAt)
    {f : X ⟶ Sp Qb} (hf : IsVariety d f) {c : Y ⟶ X} (hc : IsFiniteEtale c) (pc : IsPrime d (c ≫ f)) (w : H ℓ Y (2 * d)) :
    trace ℓ d f (tr c _ w) = primeTrace ℓ d (c ≫ f) w := by
  obtain ⟨fin, pr, op, -⟩ := (sheets Qb d X).2 f (isPure hf)
  replace op := op hf.1
  have := pc.1
  obtain ⟨C, hC, sub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible (Set.range c)
    (by rw [← Set.image_univ]; exact (IrreducibleSpace.isIrreducible_univ Y).image _ c.continuous.continuousOn)
  have o := op ⟨C, hC⟩
  obtain ⟨c', rfl⟩ : ∃ c', c' ≫ component ⟨C, hC⟩ = c :=
    ⟨IsOpenImmersion.lift (component ⟨C, hC⟩) c (by rw [range_component]; exact sub), IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨_, _⟩ := hc
  have hc' : IsFiniteEtale c' := ⟨IsFinite.of_comp c' (component ⟨C, hC⟩), Etale.of_comp c' (component ⟨C, hC⟩)⟩
  rw [Category.assoc] at pc ⊢
  rw [tr_comp S hf.sp (finiteEtale_component o) hc', trace_single f _ ⟨C, hC⟩ fun C' ne => pull_tr_ne hf.sp op ne _ _, pull_tr_self hf.sp op,
    prime_tr S hyper prime proj degreeAt (sp_comp hf.sp (finiteEtale_component o)) (pr _) hc' pc]

end FiniteEtale

open Duality FiniteEtale in
theorem st_finiteEtale (cup : Cup) (sheets : SheetsOfFiniteMap) (hyper : St_hyper) (prime : St_prime) (duality : St_duality) (proj : St_projection)
    (degreeAt : St_degreeAt) (_graph : St_graph) : St_finiteEtale := by
  intro ℓ _ d X Z f b hf hb fb eb i
  have S := cup ℓ
  obtain ⟨fin, pr, op, -⟩ := (sheets Qb d Z).2 _ (isPure hb)
  replace op := op hb.1
  have := Fintype.ofFinite (irreducibleComponents Z)
  have key : ∀ w : H ℓ Z (2 * d), trace ℓ d f (tr b _ w) = trace ℓ d (b ≫ f) w := fun w => by
    have e : w = ∑ C : irreducibleComponents Z, tr (component C) _ (pull (component C) _ w) :=
      sub_eq_zero.1 (eq_zero_of_parts S _ op (component_cover op) _ fun C => by
        rw [map_sub, map_sum (pull (component C) _), Fintype.sum_eq_single C fun C' ne => pull_tr_ne hb.sp op ne.symm _ _, pull_tr_self hb.sp op, sub_self])
    rw [trace_apply (b ≫ f), congrArg (tr b _) e, map_sum (tr b _), map_sum (trace ℓ d f)]
    refine Finset.sum_congr rfl fun C _ => ?_
    have o := op C
    rw [← tr_comp S hf.sp ⟨fb, eb⟩ (finiteEtale_component o), ← Category.assoc]
    exact trace_tr S sheets hyper prime proj degreeAt hf ⟨inferInstance, inferInstance⟩ (by rw [Category.assoc]; exact pr C) _
  have u := (duality ℓ d X f hf).2.2.1 Z b i
  refine u.unique (Classical.epsilon_spec u.exists) fun j h x y => ?_
  exact (congrArg (trace ℓ d f) (tr_cup S hf.sp ⟨fb, eb⟩ h x y).symm).trans (key _)

end MainClauses.ArithmeticGeometry.Chow
