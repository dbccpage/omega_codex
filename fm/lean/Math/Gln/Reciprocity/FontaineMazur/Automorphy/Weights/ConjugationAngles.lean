import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.ArchimedeanAngles
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.HeckeCharacter

open Filter Topology NumberField FontaineMazurTheory.Character FontaineMazurTheory.Local.Hodge FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory.Weights

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ w : ℕ} [Fact ℓ.Prime] {H T : Subgroup Gal(Ω/ℚ)}
  {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

private theorem signs {k x y : ℤ} : |k| + x ≤ y ↔ ∀ ε : ℤˣ, ε * k + x ≤ y :=
  ⟨fun l ε => by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> grind, fun l => by
    have := l 1; have := l (-1); simp only [Units.val_neg, Units.val_one] at *; grind⟩

section

variable {E : Subfield (PadicAlgCl ℓ)} {σ : PadicAlgCl ℓ →+* ℂ} {X : Hecke Ω E σ} {Θ : X.ι → (Gal(Ω/ℚ) → PadicAlgCl ℓ) → Multiset ℤ}
  (sub : T ≤ X.H) (d : Detects E T Θ) (h : ∀ j, IsAngles (Θ j)) (a : Arith T w τ) (split : τ ∈ splitOver w T E)

include sub d h a split

theorem exists_isolating (j : X.ι) (ε : ℤˣ) : ∃ t θ, Θ j (X.χ t) = {θ} ∧ ε * θ = X.w ∧
    ∀ m : ℕ, (∀ k ∈ Θ j τ, ε * k + 2 * m ≤ w) → Divides m T (τ * res T (X.χ t) ^ (m + 1)) := by
  have := a.finiteIndex
  have ar t : Arith X.H X.w (X.χ t) := ⟨_, X.arithmetic t⟩
  have one t : res T (X.χ t) 1 = 1 := (Set.indicator_of_mem T.one_mem _).trans (X.one t)
  choose θ eq using fun t j => Multiset.card_eq_one.1 (Nat.cast_eq_one.1 (((h j).card (ar t)).symm.trans (X.one t)))
  have eq' t j := ((h j).res (ar t) sub a.isOpen).trans (eq t j)
  have top t : ∃ x : X.ι × ℤˣ, x.2 * θ t x.1 = X.w := by
    by_contra! ne
    have r := (ar t).res sub a.isOpen
    refine X.not_divides t (.of_res (ar t).isTrace (d r (of_rank_one r.isTrace (one t)).2 (X.values t).res fun j k mem => ?_))
    obtain rfl : k = θ t j := by simpa [eq'] using mem
    obtain ⟨x, y, e, e'⟩ := (h j).exponents r _ mem
    have p := ne (j, 1)
    have q := ne (j, -1)
    simp only [Units.val_neg, Units.val_one] at p q
    rcases abs_choice (θ t j) with c | c <;> omega
  choose f hf using top
  have low {t t'} (ne : t ≠ t') : (f t').2 * θ t (f t').1 + 2 ≤ X.w := by
    have := signs.1 ((h (f t').1).abs_le ((ar t).mul (ar t')) (X.divides ne) (k := θ t (f t').1 + θ t' (f t').1)
      (by simp [(h _).mul (ar t) (ar t') (eq ..), eq])) (f t').2
    push_cast at this; linarith [hf t']
  have inj : Function.Injective f := fun t t' e => by_contra fun ne => by have := low ne; rw [← e, hf] at this; omega
  have onto := (inj.bijective_of_nat_card_le (by simpa [mul_comm] using X.card_le)).2
  obtain ⟨t, base⟩ := onto (j, ε)
  have here : ε * θ t j = X.w := by simpa only [base] using hf t
  refine ⟨t, _, eq t j, here, fun m le => ?_⟩
  have power j := (h j).pow ((ar t).res sub a.isOpen) (eq' t j) m
  refine d.divides_of_split h (a.mul (power j).1) (mul_mem_splitOver split (power j).1 (by simp [one]) ((X.values t).res.pow _)) fun j' => ?_
  rw [(h j').mul a (power j').1 (power j').2, Multiset.forall_mem_map_iff]
  refine fun k mem => signs.2 fun ε' => ?_
  obtain ⟨t', e⟩ := onto (j', ε')
  rcases eq_or_ne t t' with rfl | ne
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (base.symm.trans e)
    push_cast
    rw [← here]; linarith [le k mem]
  · have p := mul_le_mul_of_nonneg_left (e ▸ low ne) (show (0 : ℤ) ≤ m + 1 by positivity)
    have q := signs.1 ((h j').abs_le a a.divides_zero mem) ε'
    push_cast at p q ⊢; linarith

theorem IsPolarised.exists_le [T.Normal] (polarised : IsPolarised X) {ι : Ω →+* ℂ} {c : Gal(Ω/ℚ)} (hc : ComplexEmbedding.IsConj ι c) (j : X.ι) (ε : ℤˣ)
    {k' : ℤ} (mem : k' ∈ Θ j (conjugateBy c τ)) : ∃ k ∈ Θ j τ, ε * -k' ≤ ε * k := by
  have ar t : Arith X.H X.w (X.χ t) := ⟨_, X.arithmetic t⟩
  have b := arith_conjugateBy a c
  obtain ⟨t, θ, eq, here, isolates⟩ := exists_isolating sub d h a split j ε
  obtain ⟨t', conj, dual⟩ := polarised t ι c hc
  obtain ⟨θ', eq'⟩ := Multiset.card_eq_one.1 (Nat.cast_eq_one.1 (((h j).card (ar t')).symm.trans (X.one t')))
  obtain rfl : θ' = -θ := by
    have := (h j).abs_le ((ar t).mul (ar t')) dual (k := θ + θ') (by simp [(h j).mul (ar t) (ar t') eq', eq])
    grind
  have exponent {τ k} (a : Arith T w τ) (mem : k ∈ Θ j τ) (ε : ℤˣ) : ∃ m : ℕ, ε * k + 2 * m = w := by
    obtain ⟨x, y, rfl, rfl⟩ := (h j).exponents a k mem
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨y, by push_cast; ring⟩, ⟨x, by push_cast; ring⟩]
  obtain ⟨m, least⟩ := exponent b mem (-ε)
  rw [Units.val_neg, neg_mul_comm] at least
  by_contra! lt
  have first := isolates (m + 1) fun k mem => by obtain ⟨n, _⟩ := exponent a mem ε; have := lt k mem; omega
  have second : Divides (m + 1) T (conjugateBy c τ * res T (X.χ t') ^ (m + 1 + 1)) := by
    rw [← conj, ← conjugateBy_res]
    exact first.conjugate c fun _ => rfl
  have power := (h j).pow ((ar t').res sub a.isOpen) (((h j).res (ar t') sub a.isOpen).trans eq') (m + 1)
  have := signs.1 ((h j).abs_le (b.mul power.1) second (((h j).mul b power.1 power.2).symm ▸ Multiset.mem_map_of_mem _ mem)) (-ε)
  push_cast at this
  rw [← here] at this; linarith

end

variable [Inputs.EllipticCurves] [H.Normal] {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} (sys : ∀ σ : PadicAlgCl ℓ →+* ℂ, IsComplete σ 𝒮)
  (σ : PadicAlgCl ℓ →+* ℂ)

include sys

theorem exists_extremes {α : Type} [Finite α] {w : α → ℕ} {τ : α → Gal(Ω/ℚ) → PadicAlgCl ℓ} (ar : ∀ x, Arith H (w x) (τ x)) :
    ∃ Θ, IsTensorial 𝒮 σ Θ ∧ ∀ x {ι : Ω →+* ℂ} {c : Gal(Ω/ℚ)}, ComplexEmbedding.IsConj ι c → ∀ ε : ℤˣ,
      ∀ k' ∈ Θ (conjugateBy c (τ x)), ∃ k ∈ Θ (τ x), ε * -k' ≤ ε * k := by
  obtain ⟨bad, Ψ, hΨ⟩ := Arch.exists_isGaussian Ω ℓ
  choose s finite parts U near split using fun x => (ar x).exists_splitOver
  obtain ⟨F, _, _, _, j, c, hc, all, -⟩ := ComplexMultiplicationCharacters.exists_field ((Set.finite_iUnion finite).insert Ψ)
    (Set.forall_mem_insert.2 ⟨⟨_, _, _, hΨ.toIsArithmetic⟩, fun t mem => (Set.mem_iUnion.1 mem).elim fun x => parts x t⟩)
  obtain ⟨root, values⟩ := Set.forall_mem_insert.1 all
  obtain ⟨X, polarised⟩ := let _ := (IsAlgClosed.lift : F →ₐ[ℚ] Ω).toAlgebra; exists_isPolarised (Ω := Ω) hc j σ
  obtain ⟨Θ, h, detects⟩ := exists_isTensorial sys X.covers hΨ root
  refine ⟨Θ X.base, by simpa only [X.σ_base] using h X.base, fun x ι c hc ε => ?_⟩
  obtain ⟨t⟩ : Nonempty X.κ := Fintype.card_pos_iff.1 (by have := X.card_le; have := Fintype.card_pos_iff.2 ⟨X.base⟩; omega)
  obtain ⟨O, le, isOpen, one⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (near x) ((ar x).isOpen.mem_nhds H.one_mem))
    (inter_mem ((Arch.isOpen_gaussian Ω).mem_nhds (one_mem _)) ((X.arithmetic t).isOpen.mem_nhds X.H.one_mem)))
  obtain ⟨T, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  have small : T.toSubgroup ≤ H := fun _ g => (le (sub g)).1.2
  rw [← (h _).res (ar x) small T.isOpen, ← (h _).res (arith_conjugateBy (ar x) c) small T.isOpen, ← conjugateBy_res]
  exact fun _ => polarised.exists_le (fun _ g => (le (sub g)).2.2) (detects _ fun _ g => (le (sub g)).2.1) (fun j => (h j).toIsAngles)
    ((ar x).res small T.isOpen) (split x _ (fun t mem => values t (Set.mem_iUnion_of_mem x mem)) _ T.isOpen fun _ g => (le (sub g)).1.1) hc _ ε

theorem exists_symmetric_angles (ar : Arith H w τ) : ∃ Θ, IsTensorial 𝒮 σ Θ ∧ ∀ γ {ι : Ω →+* ℂ} {c : Gal(Ω/ℚ)}, ComplexEmbedding.IsConj ι c →
    Θ (conjugateBy (c * γ) τ) = (Θ (conjugateBy γ τ)).map Neg.neg := by
  have := ar.finiteIndex
  obtain ⟨r, rank⟩ := ar.exists_rank
  obtain ⟨Θ, h, extremes⟩ := exists_extremes sys σ fun x : (Gal(Ω/ℚ) ⧸ H) × Fin (r + 1) => arith_exteriorOn (arith_conjugateBy ar x.1.out) x.2
  refine ⟨Θ, h, fun γ ι c hc => ?_⟩
  have key γ (ε : ℤˣ) : Dominates ((Θ (conjugateBy γ τ)).map (ε * ·)) ((Θ (conjugateBy (c * γ) τ)).map (ε * -·)) := fun s le => by
    obtain ⟨n, image⟩ : ∃ n, s ∈ Multiset.powersetCard n _ := ⟨_, Multiset.mem_powersetCard.2 ⟨le, rfl⟩⟩
    obtain ⟨s, mem, rfl⟩ := Multiset.mem_map.1 (Multiset.powersetCard_map .. ▸ image)
    obtain ⟨sub, rfl⟩ := Multiset.mem_powersetCard.1 mem
    have card : r = (Θ (conjugateBy (c * γ) τ)).card := Nat.cast_injective <|
      rank.symm.trans ((congrArg τ (by group)).trans (h.card (arith_conjugateBy ar (c * γ))))
    have := extremes (γ, ⟨s.card, Nat.lt_succ_of_le (card ▸ Multiset.card_le_card sub)⟩) hc ε s.sum
    simp only [conjugateBy_out ar.isTrace, conjugateBy_exteriorOn, ← conjugateBy_mul, h.wedge _ (arith_conjugateBy ar _)] at this
    obtain ⟨_, image, le⟩ := this (Multiset.mem_map_of_mem _ mem)
    obtain ⟨t, mem', rfl⟩ := Multiset.mem_map.1 image
    rw [Multiset.mem_powersetCard] at mem'
    exact ⟨_, Multiset.map_le_map mem'.1, by simp [mem'.2], by rw [Multiset.sum_map_mul_left, Multiset.sum_map_mul_left]; simpa [Multiset.sum_map_neg'] using le⟩
  have square : c * (c * γ) = γ := AlgEquiv.ext fun x => ComplexEmbedding.isConj_apply_apply hc _
  exact Dominates.antisymm (by simpa [square] using key (c * γ) 1) (by simpa using key γ (-1))

end FontaineMazurTheory.Weights
