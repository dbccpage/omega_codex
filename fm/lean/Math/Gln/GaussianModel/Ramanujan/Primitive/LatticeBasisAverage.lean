import Gln.GaussianModel.Ramanujan.Primitive.Recurrence
import Gln.GaussianModel.Ramanujan.Primitive.ResidueLattices

noncomputable section

namespace RamanujanBound.Primitive

open Finset RamanujanBound.Lat Module
open scoped Classical Pointwise

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem exists_average (G : Type*) {S : Type*} [Group G] [Fintype G] [MulAction G S] [Fintype S] (Q : S → Prop) (P : S → S → Prop)
    [DecidableRel P] (hQ : ∀ (g : G) W, Q W → Q (g • W)) (hP : ∀ (g : G) W U, P (g • W) (g • U) ↔ P W U)
    (trans : ∀ W U W' U', Q W → P W U → Q W' → P W' U' → ∃ g : G, g • W = W' ∧ g • U = U') {w : S → S → ℝ}
    (pos : ∀ W U, 0 < w W U) : ∃ c ≠ (0 : ℂ), ∀ W, Q W → ∀ F : S → M,
      ∑ g : G, ∑ U with P (g⁻¹ • W) U, (w (g⁻¹ • W) U : ℂ) • F (g • U) = c • ∑ U with P W U, F U := by
  obtain ⟨c, ne, hc⟩ : ∃ c ≠ (0 : ℝ), ∀ W U, Q W → P W U → ∑ g : G, w (g⁻¹ • W) (g⁻¹ • U) = c := by
    by_cases h : ∃ W U, Q W ∧ P W U
    · obtain ⟨W, U, q, p⟩ := h
      refine ⟨∑ g : G, w (g⁻¹ • W) (g⁻¹ • U), (sum_pos (fun _ _ => pos ..) univ_nonempty).ne', fun W' U' q' p' => ?_⟩
      obtain ⟨g, rfl, rfl⟩ := trans W U W' U' q p q' p'
      exact Fintype.sum_equiv (.mulLeft g⁻¹) _ _ (by simp [mul_smul])
    · exact ⟨1, one_ne_zero, fun W U q p => (h ⟨W, U, q, p⟩).elim⟩
  refine ⟨c, by simpa, fun W q F => ?_⟩
  calc _ = ∑ g : G, ∑ U with P W U, (w (g⁻¹ • W) (g⁻¹ • U) : ℂ) • F U :=
        sum_congr rfl fun g _ => sum_equiv (MulAction.toPerm g) (fun U => by simp [← hP g (g⁻¹ • W)]) (by simp)
    _ = _ := by
      rw [sum_comm, smul_sum]
      exact sum_congr rfl fun U m => by rw [← hc W U q (mem_filter.1 m).2, Complex.ofReal_sum, sum_smul]

section

variable {κ E : Type*} [Field κ] [AddCommGroup E] [Module κ E] [FiniteDimensional κ E] {U U' W W' : Submodule κ E}

theorem finrank_equiv_smul (g : E ≃ₗ[κ] E) (U : Submodule κ E) : finrank κ (g • U : Submodule κ E) = finrank κ U := g.finrank_map_eq U

theorem equiv_smul_le (g : E ≃ₗ[κ] E) : g • U ≤ g • W ↔ U ≤ W := Submodule.map_le_map_iff_of_injective g.injective ..

theorem exists_smul_flag (l : U ≤ W) (l' : U' ≤ W') (u : finrank κ U = finrank κ U') (w : finrank κ W = finrank κ W') :
    ∃ g : E ≃ₗ[κ] E, g • U = U' ∧ g • W = W' := by
  let e := LinearEquiv.ofFinrankEq W W' w
  obtain ⟨f, hf⟩ := Submodule.exists_linearEquiv_restrict_eq <| LinearEquiv.ofFinrankEq ((U.comap W.subtype).map e.toLinearMap)
    (U'.comap W'.subtype) <| by
      rw [e.finrank_map_eq, (Submodule.comapSubtypeEquivOfLe l).finrank_eq, (Submodule.comapSubtypeEquivOfLe l').finrank_eq, u]
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (e.trans f)
  refine ⟨g, Submodule.eq_of_le_of_finrank_eq ?_ (by rwa [finrank_equiv_smul]), Submodule.eq_of_le_of_finrank_eq ?_ (by rwa [finrank_equiv_smul])⟩
  · rintro _ ⟨x, m, rfl⟩
    change g x ∈ U'
    rw [← hg ⟨x, l m⟩, LinearEquiv.trans_apply, ← hf ⟨e ⟨x, l m⟩, _, m, rfl⟩]
    exact Submodule.coe_mem (p := U'.comap W'.subtype) _
  · rintro _ ⟨x, m, rfl⟩
    exact (hg ⟨x, m⟩ ▸ Submodule.coe_mem _ : g x ∈ W')

end

variable {O K κ : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Finite (IsLocalRing.ResidueField O)] [Field κ] [Algebra O κ] [RingHomSurjective (algebraMap O κ)] [Finite κ] {n : ℕ}
  {D : Lat O K n → Lat O K n → M} {y : Lat O K n → M}

scoped instance instFintypeSubmoduleForallFin : Fintype (Submodule κ (Fin n → κ)) := .ofFinite _

abbrev hyperplanes (W : Submodule κ (Fin n → κ)) := univ.filter fun U : Submodule κ (Fin n → κ) => finrank κ U + 1 = n ∧ W ≤ U

abbrev lines (W : Submodule κ (Fin n → κ)) := univ.filter fun U : Submodule κ (Fin n → κ) => finrank κ U = 1 ∧ U ≤ W

variable (κ) in
def IsPluecker (D : Lat O K n → Lat O K n → M) (l : ℤ) (d : ℕ) (z : GL (Fin n) K → M) : Prop :=
  ∀ W : Submodule κ (Fin n → κ), finrank κ W = d → ∃ a b : Submodule κ (Fin n → κ) → ℝ, (∀ U, 0 < a U) ∧ (∀ U, 0 < b U) ∧
    ∀ g, (g • std O K n).level = l →
      z g = ∑ U ∈ hyperplanes W, (a U : ℂ) • D (ofSub O g U) (g • std O K n) +
        ∑ U ∈ lines W, (b U : ℂ) • D (g • std O K n) ((ofSub O g U).scale (-1))

theorem boundary_ofSub (a b : ℂ) (g : GL (Fin n) K) (W : Submodule κ (Fin n → κ)) : boundary D a b (ofSub O g W) (g • std O K n) =
    a • ∑ U ∈ hyperplanes W, D (ofSub O g U) (g • std O K n) +
      b • ∑ U ∈ lines W, D (g • std O K n) ((ofSub O g U).scale (-1)) := by
  rw [boundary, eq_comm]
  congr 2
  · refine sum_nbij (ofSub O g) (fun U => ?_) (fun _ _ _ _ => ofSub_inj.1) (fun B m => ?_) fun _ _ => rfl
    · simp [mem_down_iff, ofSub_le, le_ofSub]; grind
    · obtain ⟨s, l, e⟩ := mem_down_iff.1 (mem_filter.1 m).1
      obtain ⟨U, rfl⟩ := exists_ofSub κ s l
      exact ⟨U, mem_filter.2 ⟨mem_univ _, by rw [level_ofSub] at e; omega, ofSub_le_ofSub.1 (mem_filter.1 m).2⟩, rfl⟩
  · refine sum_nbij (fun U => (ofSub O g U).scale (-1)) (fun U => ?_) (fun _ _ _ _ e => by simpa using congr(scale 1 $e)) (fun B m => ?_)
      fun _ _ => rfl
    · simp [mem_up_one, ← scale_le_iff, le_ofSub]; grind
    · obtain ⟨s, l, e⟩ := mem_up.1 (mem_filter.1 m).1
      obtain ⟨U, h⟩ := exists_ofSub κ (scale_le_scale.2 s) l
      have := congr(level $h)
      rw [level_ofSub, level_scale] at this
      exact ⟨U, mem_filter.2 ⟨mem_univ _, by omega, ofSub_le_ofSub.1 (h.trans_le (mem_filter.1 m).2)⟩, by simp [h]⟩

theorem exists_bases : ∃ (G : Type) (_ : Fintype G) (_ : Nonempty G) (k : G → GL (Fin n) K), (∀ e, k e • std O K n = std O K n) ∧
    ∀ {l d j z}, d + j = n → IsPluecker κ D l d z → ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ g, (g • std O K n).level = l → ∀ W ∈ down j (g • std O K n), boundary D a b W (g • std O K n) = ∑ e, z (g * k e) := by
  let G := (Fin n → κ) ≃ₗ[κ] Fin n → κ
  have : Finite G := DFunLike.finite _
  have _ : Fintype G := .ofFinite _
  choose k fix hk using exists_ofSub_mul O K (κ := κ) (n := n)
  refine ⟨G, ‹_›, ⟨1⟩, k, fix, fun {l d j z} dj h => ?_⟩
  have (W : Submodule κ (Fin n → κ)) : ∃ W' : Submodule κ (Fin n → κ), finrank κ W' = d ∧ (finrank κ W = d → W' = W) := by
    by_cases e : finrank κ W = d
    · exact ⟨W, e, fun _ => rfl⟩
    · obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := κ) (M := Fin n → κ) (n := d) (by simp; omega)
      exact ⟨_, by simpa using finrank_span_eq_card hv, (absurd · e)⟩
  choose r dim same using this
  choose a b ha hb h using fun W => h _ (dim W)
  obtain ⟨x, x0, hx⟩ := exists_average (M := M) G (fun W : Submodule κ (Fin n → κ) => finrank κ W = d) (fun W U => finrank κ U + 1 = n ∧ W ≤ U)
    (fun g W => by rw [finrank_equiv_smul]; exact id) (fun g W U => by rw [finrank_equiv_smul, equiv_smul_le])
    (fun W U W' U' q p q' p' => exists_smul_flag p.2 p'.2 (by omega) (by omega)) ha
  obtain ⟨y, y0, hy⟩ := exists_average (M := M) G (fun W : Submodule κ (Fin n → κ) => finrank κ W = d) (fun W U => finrank κ U = 1 ∧ U ≤ W)
    (fun g W => by rw [finrank_equiv_smul]; exact id) (fun g W U => by rw [finrank_equiv_smul, equiv_smul_le])
    (fun W U W' U' q p q' p' => (exists_smul_flag p.2 p'.2 (by omega) (by omega)).imp fun _ => And.symm) hb
  refine ⟨x, y, x0, y0, fun g e B m => ?_⟩
  obtain ⟨s, le, e'⟩ := mem_down_iff.1 m
  obtain ⟨W, rfl⟩ := exists_ofSub κ s le
  have q : finrank κ W = d := by rw [level_ofSub] at e'; omega
  rw [boundary_ofSub, ← hx W q, ← hy W q, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [h (t⁻¹ • W) (g * k t) (by rwa [mul_smul, fix]), same _ (by rwa [finrank_equiv_smul])]
  simp only [hk, mul_smul, fix]
  rfl

theorem Sections.of_isPluecker (hn : 2 ≤ n) (first : ∀ A : Lat O K n, A.level = 1 → ∀ B ∈ down 1 A, D B A = 0)
    (last : ∀ A : Lat O K n, A.level = n → ∀ A' ∈ up 1 A, D A A' = 0)
    (h : ∀ i < n, ∃ (z z' : GL (Fin n) K → M) (u u' : ℂ), IsPluecker κ D (i + 1) i z ∧ IsPluecker κ D (i + 1) (i + 1) z' ∧
      ∀ g, (g • std O K n).level = i + 1 → y (g • std O K n) = u • z g + u' • z' g) : Sections D y := by
  obtain ⟨G, _, _, k, fix, hk⟩ := exists_bases (κ := κ) (D := D)
  refine ⟨first, last, fun i hi => ?_, fun i hi => ?_⟩ <;> obtain ⟨z, z', u, u', p, p', e⟩ := h i hi
  · obtain ⟨d, z, pos, lt, p⟩ : ∃ d z, 0 < d ∧ d < n ∧ IsPluecker κ D (i + 1) d z :=
      if h : i = 0 then ⟨_, _, by omega, by omega, p'⟩ else ⟨_, _, by omega, hi, p⟩
    obtain ⟨a, b, a0, b0, h⟩ := hk (j := n - d - 1 + 1) (by omega) p
    refine ⟨n - d - 1, a, b, by omega, a0, b0, fun A l => ?_⟩
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) A
    exact ⟨_, h g l⟩
  have key {d z} (le : d ≤ n) (p : IsPluecker κ D (i + 1) d z) : ∃ x y : ℂ, ∀ g, (g • std O K n).level = i + 1 →
      ∑ e, z (g * k e) = x • ∑ B ∈ down 1 (g • std O K n), D B (g • std O K n) + y • ∑ A' ∈ up 1 (g • std O K n), D (g • std O K n) A' := by
    obtain ⟨a, b, -, -, h⟩ := hk (j := n - d) (by omega) p
    obtain ⟨x, y, e⟩ := exists_sum_boundary D a b (n - d)
    obtain ⟨N, pos, hN⟩ : ∃ N : ℕ, (N : ℂ) ≠ 0 ∧ ∀ A : Lat O K n, #(down (n - d) A) = N :=
      ⟨_, Nat.cast_ne_zero.2 (qBinom_pos _ (by omega)).ne', fun _ => card_down_eq_qBinom⟩
    refine ⟨(N : ℂ)⁻¹ * x, (N : ℂ)⁻¹ * y, fun g l => ?_⟩
    rw [mul_smul, mul_smul, ← smul_add, ← e, sum_congr rfl (h g l), sum_const, hN, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ pos]
  obtain ⟨a, b, h⟩ := key hi.le p
  obtain ⟨a', b', h'⟩ := key hi p'
  refine ⟨(Fintype.card G : ℂ)⁻¹ * (u * a + u' * a'), (Fintype.card G : ℂ)⁻¹ * (u * b + u' * b'), fun A l => ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) A
  have := Fintype.sum_congr _ _ fun t => e (g * k t) (by rwa [mul_smul, fix])
  simp only [mul_smul, fix, sum_add_distrib, ← smul_sum, h g l, h' g l, sum_const, card_univ] at this
  rw [mul_smul, mul_smul, ← smul_add, eq_inv_smul_iff₀ (by simp), Nat.cast_smul_eq_nsmul, this]
  module

end RamanujanBound.Primitive
