import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.AlignedDiagonalPoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.Vertices
section

open scoped Classical

namespace PhiModuleTheory.P.SegmentsToUnitMoves
open PhiModuleTheory.P.RationalPolytopeTightness PhiModuleTheory.P.TightSetDecrease PhiModuleTheory.P.SlackRootDecomposition PhiModuleTheory.P.PolytopeFaceColumns
noncomputable section
variable {n : ℕ} {J : Type}

lemma seg_symm {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} {R R' : J → Fin n → ℚ}
    (h : IsRationalSegment p prev Λ R R') : IsRationalSegment p prev Λ R' R := by
  obtain ⟨g, g', ψ', x, y, t, hxy, ht, e⟩ := h
  refine ⟨g', g, ψ', y, x, t, hxy.symm, ht, ?_⟩
  have e1 : t • rationalRoot y x = (-1 : ℚ) • (t • rationalRoot x y) := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, rationalRoot, Pi.sub_apply]
    ring
  rw [e1, rationalColumnMove_smul, e]
  funext ψ a
  simp

lemma gSum_smul (m : ℤ) (Λ : Fin n → ℤ) (k : ℕ) : gSum (m • Λ) k = m * gSum Λ k := by
  unfold gSum
  rw [Finset.mul_sum]
  simp

lemma good_conv {Λ : J → Fin n → ℤ} {A B : J → Fin n → ℚ} {u : ℚ} (hA : Good Λ A) (hB : Good Λ B)
    (hu : 0 ≤ u) (hv : 0 ≤ 1 - u) : Good Λ (u • A + (1 - u) • B) := by
  have cv : ∀ Q, Good Λ Q → HasRationalSlack Λ (fun _ => False) Q 0 := fun Q h =>
    ⟨fun ψ => (h ψ).1, fun _ _ h => h.elim, fun ψ I _ => by simpa using (h ψ).2 I⟩
  exact sl_good (sl_conv (cv A hA) (cv B hB) hu hv) le_rfl

lemma inPolytope_smul_of_cast_eq {Λ : J → Fin n → ℤ} {Q : J → Fin n → ℚ} {m : ℕ} {z : J → Fin n → ℤ} (hQ : Good Λ Q)
    (hz : ratCastPoint₂ z = (m : ℚ) • Q) (ψ : J) : InP (((m : ℤ) • Λ) ψ) (z ψ) := by
  have e : ∀ I : Finset (Fin n), ((∑ l ∈ I, z ψ l : ℤ) : ℚ) = m * ∑ l ∈ I, Q ψ l := by
    intro I
    rw [Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    exact congrFun (congrFun hz ψ) l
  have eΛ : ((m : ℤ) • Λ) ψ = (m : ℤ) • Λ ψ := rfl
  rw [eΛ]
  refine ⟨?_, fun I => ?_⟩
  · have h1 : ((∑ l, z ψ l : ℤ) : ℚ) = ((∑ l, ((m : ℤ) • Λ ψ) l : ℤ) : ℚ) := by
      rw [e, (hQ ψ).1, ← gSum_n, gSum_smul]
      push_cast
      rfl
    exact_mod_cast h1
  · rw [gSum_smul]
    have h1 : (((m : ℤ) * gSum (Λ ψ) I.card : ℤ) : ℚ) ≤ ((∑ l ∈ I, z ψ l : ℤ) : ℚ) := by
      rw [e]
      push_cast
      exact mul_le_mul_of_nonneg_left ((hQ ψ).2 I) (Nat.cast_nonneg _)
    exact_mod_cast h1

def IntegerRootMove (p : ℕ) (prev : J → J) (ψ' : J) (x y : Fin n) : J → Fin n → ℤ :=
  Pi.single (prev ψ') (root x y) - Pi.single ψ' ((p : ℤ) • root x y)

lemma ratCastPoint_integerRootMove (p : ℕ) (prev : J → J) (ψ' : J) (x y : Fin n) :
    ratCastPoint₂ (IntegerRootMove p prev ψ' x y) = RationalColumnMove p prev ψ' (rationalRoot x y) := by
  funext ψ a
  simp only [ratCastPoint₂, IntegerRootMove, rationalColumnMove_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp [root, rationalRoot, Pi.single_apply]

lemma ratCastPoint_add_nsmul (z d : J → Fin n → ℤ) (i : ℕ) : ratCastPoint₂ (z + (i : ℤ) • d) = ratCastPoint₂ z + (i : ℚ) • ratCastPoint₂ d := by
  funext ψ a
  simp [ratCastPoint₂]

lemma scale_seg {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} {R R' : J → Fin n → ℚ}
    (h : IsRationalSegment p prev Λ R R') : ∃ m0 : ℕ, 0 < m0 ∧ ∀ m : ℕ, m0 ∣ m → ∀ z, ratCastPoint₂ z = (m : ℚ) • R →
      ∃ z', ratCastPoint₂ z' = (m : ℚ) • R' ∧ Relation.ReflTransGen (Step p prev ((m : ℤ) • Λ)) z z' := by
  obtain ⟨g, g', ψ', x, y, t, hxy, ht, e⟩ := h
  refine ⟨t.den, t.den_pos, ?_⟩
  rintro m ⟨k, rfl⟩ z hz
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 ht)
  set N : ℕ := k * a with hN
  have hNq : (N : ℚ) = ((t.den * k : ℕ) : ℚ) * t := by
    have h1 : t * t.den = t.num := Rat.mul_den_eq_num t
    rw [ha] at h1
    push_cast at h1 ⊢
    rw [hN]
    push_cast
    rw [← h1]
    ring
  set m : ℕ := t.den * k with hm
  set E := IntegerRootMove p prev ψ' x y with hE
  have cE : ratCastPoint₂ E = RationalColumnMove p prev ψ' (rationalRoot x y) := ratCastPoint_integerRootMove p prev ψ' x y
  have hend : (m : ℚ) • R' = (m : ℚ) • R + (N : ℚ) • ratCastPoint₂ E := by
    rw [e, cE, rationalColumnMove_smul, smul_add, smul_smul, hNq]
  have cl : ∀ i : ℕ, ratCastPoint₂ (z + (i : ℤ) • E) = (m : ℚ) • R + (i : ℚ) • ratCastPoint₂ E := fun i => by
    rw [ratCastPoint_add_nsmul, hz]
  refine ⟨z + (N : ℤ) • E, by rw [cl, hend], ?_⟩
  have inl : ∀ i : ℕ, i ≤ N → ∀ ψ, InP (((m : ℤ) • Λ) ψ) ((z + (i : ℤ) • E) ψ) := by
    intro i hi
    by_cases hN0 : N = 0
    · obtain rfl : i = 0 := by omega
      simpa using inPolytope_smul_of_cast_eq g hz
    have hNp : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hiq : (i : ℚ) ≤ N := by exact_mod_cast hi
    set u : ℚ := (i : ℚ) / N with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : 0 ≤ 1 - u := by
      have : u ≤ 1 := by rw [hu, div_le_one hNp]; exact hiq
      linarith
    have hg := good_conv g' g hu0 hu1
    refine inPolytope_smul_of_cast_eq hg ?_
    rw [cl]
    have hi2 : (i : ℚ) = u * N := by rw [hu]; field_simp
    have hq : (m : ℚ) • R' - (m : ℚ) • R = (N : ℚ) • ratCastPoint₂ E := by rw [hend]; abel
    funext ψ l
    have h3 := congrFun (congrFun hq ψ) l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h3 ⊢
    rw [hi2]
    linear_combination u * (-h3)
  have line : ∀ i : ℕ, i ≤ N → Relation.ReflTransGen (Step p prev ((m : ℤ) • Λ)) z (z + (i : ℤ) • E) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using Relation.ReflTransGen.refl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).tail ⟨inl i (by omega), inl (i + 1) hi, prev ψ', ψ', x, y, rfl, hxy, ?_⟩
      rw [hE]
      funext ψ a
      simp only [IntegerRootMove, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  exact line N le_rfl

lemma reflTransGen_segment_symm {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} {R R' : J → Fin n → ℚ}
    (h : Relation.ReflTransGen (IsRationalSegment p prev Λ) R R') : Relation.ReflTransGen (IsRationalSegment p prev Λ) R' R := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (seg_symm hbc) ih

lemma exists_reflTransGen_step_of_scale {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} {R R' : J → Fin n → ℚ}
    (h : Relation.ReflTransGen (IsRationalSegment p prev Λ) R R') :
    ∃ m0 : ℕ, 0 < m0 ∧ ∀ m : ℕ, m0 ∣ m → ∀ z, ratCastPoint₂ z = (m : ℚ) • R →
      ∃ z', ratCastPoint₂ z' = (m : ℚ) • R' ∧ Relation.ReflTransGen (Step p prev ((m : ℤ) • Λ)) z z' := by
  induction h with
  | refl => exact ⟨1, one_pos, fun m _ z hz => ⟨z, hz, .refl⟩⟩
  | tail _ hbc ih =>
    obtain ⟨m1, p1, h1⟩ := ih
    obtain ⟨m2, p2, h2⟩ := scale_seg hbc
    refine ⟨m1 * m2, Nat.mul_pos p1 p2, fun m hm z hz => ?_⟩
    obtain ⟨z1, e1, s1⟩ := h1 m (dvd_trans (dvd_mul_right _ _) hm) z hz
    obtain ⟨z2, e2, s2⟩ := h2 m (dvd_trans (dvd_mul_left _ _) hm) z1 e1
    exact ⟨z2, e2, s1.trans s2⟩

end
end PhiModuleTheory.P.SegmentsToUnitMoves

namespace PhiModuleTheory.P
open PhiModuleTheory.P.RationalPolytopeTightness PhiModuleTheory.P.TightSetDecrease PhiModuleTheory.P.SlackRootDecomposition PhiModuleTheory.P.PolytopeFaceColumns PhiModuleTheory.P.SegmentsToUnitMoves

theorem pol_thm : Pol := by
  intro p n J _ prev Λ r r' hp hinj hcyc hne hΛ hr hr' hI
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨ψ0⟩⟩
  · have e : ((1 : ℕ) : ℤ) • r = ((1 : ℕ) : ℤ) • r' := by
      funext ψ
      exact isEmptyElim ψ
    exact ⟨1, one_pos, by rw [e]⟩
  have gR : Good Λ (ratCastPoint₂ r) := fun ψ => inRationalPolytope_cast (hr ψ)
  have gR' : Good Λ (ratCastPoint₂ r') := fun ψ => inRationalPolytope_cast (hr' ψ)
  obtain ⟨R1, a1, g1, i1, c1⟩ := leave hp hcyc hne hΛ _ gR
  obtain ⟨R2, a2, g2, i2, c2⟩ := leave hp hcyc hne hΛ _ gR'
  have hcom : ∀ I, (∀ ψ, TgtAt Λ R1 ψ I) ↔ ∀ ψ, TgtAt Λ R2 ψ I := by
    intro I
    rw [← i1 I, ← i2 I]
    have e1 : ∀ (z : J → Fin n → ℤ) ψ, TgtAt Λ (ratCastPoint₂ z) ψ I ↔ Tight (Λ ψ) (z ψ) I := fun z ψ => tight_iff I
    simp only [e1]
    exact hI I
  have hmid : Relation.ReflTransGen (IsRationalSegment p prev Λ) R1 R2 := by
    refine inFace (T := fun I => ∀ ψ, TgtAt Λ R1 ψ I) hp (Finite.injective_iff_bijective.1 hinj) hne
      (fun ψ => isRationalTightSet_univ (g1 ψ)) (fun ψ => isRationalTightSet_empty _ _)
      (fun A B hA hB => comparable (hΛ ψ0) (g1 ψ0) (hA ψ0) (hB ψ0)) g1 g2
      (fun ψ I => ⟨fun h ψ2 => c1 ψ ψ2 I h, fun h => h ψ⟩)
      (fun ψ I => ⟨fun h => (hcom I).2 (fun ψ2 => c2 ψ ψ2 I h), fun h => (hcom I).1 h ψ⟩)
  obtain ⟨m, hm, hs⟩ := exists_reflTransGen_step_of_scale (a1.trans (hmid.trans (reflTransGen_segment_symm a2)))
  have cr : ∀ z : J → Fin n → ℤ, ratCastPoint₂ ((m : ℤ) • z) = (m : ℚ) • ratCastPoint₂ z := fun z => by
    funext ψ a
    simp [ratCastPoint₂]
  obtain ⟨z', e, st⟩ := hs m dvd_rfl _ (cr r)
  have hz : z' = (m : ℤ) • r' := by
    funext ψ a
    have h : (z' ψ a : ℚ) = ((((m : ℤ) • r') ψ a : ℤ) : ℚ) := congrFun (congrFun (e.trans (cr r').symm) ψ) a
    exact_mod_cast h
  exact ⟨m, hm, hz ▸ st⟩

end PhiModuleTheory.P
end
section

open scoped Matrix Classical
open Polynomial PadicHodge PadicHodge.TriangularMinors

namespace PhiModuleTheory.P.DiagonalFrobeniusSolution
noncomputable section
section ring
variable {T : Type} [CommRing T] {n N : ℕ}

theorem tuple_one_insertion (E : Fin N → Fin n → T) (q : ℕ) (hq : q ≤ N) (B z : GL (Fin n) T) :
    tup (fun i => ((if i.val = q then B else 1) * if i = Fin.last N then z else 1).val)
      (fun t => Matrix.diagonal (E t)) =
    Matrix.diagonal (∏ t : Fin N with 0 ≤ t.val ∧ t.val < q, E t) * B.val *
      Matrix.diagonal (∏ t : Fin N with q ≤ t.val ∧ t.val < N, E t) * z.val := by
  let P : ℕ → ℕ → Matrix (Fin n) (Fin n) T := fun a b =>
    Matrix.diagonal (∏ t : Fin N with a ≤ t.val ∧ t.val < b, E t)
  have P0 : ∀ a, P a a = 1 := fun a => by
    simp only [P]; rw [Finset.filter_false_of_mem (by intros; omega)]; simp
  have P1 : ∀ a (t : Fin N), a ≤ t.val → P a (t.val + 1) = P a t * Matrix.diagonal (E t) := fun a t h => by
    simp only [P, Matrix.diagonal_mul_diagonal]
    rw [show (Finset.univ.filter fun s : Fin N => a ≤ s.val ∧ s.val < t.val + 1) =
      insert t (Finset.univ.filter fun s : Fin N => a ≤ s.val ∧ s.val < t.val) by
        ext s; simp [Fin.ext_iff]; omega, Finset.prod_insert (by simp), mul_comm]
    rfl
  have := apply_last_eq_mul_tup_of_succ (fun i => ((if i.val = q then B else 1) * if i = Fin.last N then z else 1).val)
    (fun t => Matrix.diagonal (E t))
    (fun i => (if q ≤ i.val then P 0 q * B.val * P q i else P 0 i) *
      (if i = Fin.last N then z else 1).val) 1 ?_ fun t => ?_
  · rw [one_mul] at this
    rw [← this, if_pos (by simp [hq]), if_pos rfl]
    rfl
  · simp only [Units.val_mul, Fin.val_zero, one_mul, P0]
    congr 1
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp [P0]
    · simp [h.ne, h.not_ge]
  · simp only [Units.val_mul, Fin.val_succ, Fin.val_castSucc, Fin.castSucc_ne_last, if_false,
      Units.val_one, mul_one, ← Matrix.mul_assoc]
    congr 1
    by_cases h1 : t.val + 1 = q
    · rw [if_pos (by omega), if_neg (by omega), if_pos h1, h1, P0, ← h1, P1 _ _ (Nat.zero_le _)]
      simp
    by_cases h2 : q ≤ t.val
    · rw [if_pos (by omega), if_pos h2, if_neg h1, P1 _ _ h2]
      simp [Matrix.mul_assoc]
    · rw [if_neg (by omega), if_neg h2, if_neg h1, P1 _ _ (Nat.zero_le _)]
      simp

theorem conj_eq_conj_endpoints (w : Fin N → Equiv.Perm (Fin n)) (m : Fin (N + 1) → GL (Fin n) T) (c e : GL (Fin n) T)
    (j : Fin (N + 1)) :
    ((Fin.cons c (fun _ => 1) : Fin (N + 1) → GL (Fin n) T) j)⁻¹ * cj w m j *
        (Fin.snoc (fun _ => 1) e : Fin (N + 1) → GL (Fin n) T) j =
      cj w (fun j => ((Fin.cons c (fun _ => 1) : Fin (N + 1) → GL (Fin n) T) j)⁻¹ * m j *
        (Fin.snoc (fun _ => 1) e : Fin (N + 1) → GL (Fin n) T) j) j := by
  have a : Commute ((Fin.cons c (fun _ => 1) : Fin (N + 1) → GL (Fin n) T) j)
      ((Fin.cons 1 fun t => pmU T (w t) : Fin (N + 1) → _) j) := by
    induction j using Fin.cases <;> simp [Commute.one_right, Commute.one_left]
  have b : Commute ((Fin.snoc (fun t => pmU T (w t)) 1 : Fin (N + 1) → _) j)
      ((Fin.snoc (fun _ => 1) e : Fin (N + 1) → GL (Fin n) T) j) := by
    induction j using Fin.lastCases <;> simp [Commute.one_right, Commute.one_left]
  simp only [cj]
  have e1 := a.inv_inv.eq
  have e2 := b.eq
  calc _ = ((Fin.cons c (fun _ => 1) : Fin (N + 1) → GL (Fin n) T) j)⁻¹ *
        ((Fin.cons 1 fun t => pmU T (w t) : Fin (N + 1) → _) j)⁻¹ * m j *
        ((Fin.snoc (fun t => pmU T (w t)) 1 : Fin (N + 1) → _) j *
          (Fin.snoc (fun _ => 1) e : Fin (N + 1) → GL (Fin n) T) j) := by simp only [mul_assoc]
    _ = _ := by rw [e1, e2]; simp only [mul_assoc]

theorem exists_conj_eq_conj_diagonal_of_monomial (w w' : Fin N → Equiv.Perm (Fin n)) (m : Fin (N + 1) → GL (Fin n) T) (j : Fin (N + 1))
    (α β τ : Equiv.Perm (Fin n))
    (c1 : (Fin.cons 1 w' : Fin (N + 1) → _) j = α * (Fin.cons 1 w : Fin (N + 1) → _) j)
    (c2 : (Fin.snoc w' 1 : Fin (N + 1) → _) j = β * (Fin.snoc w 1 : Fin (N + 1) → _) j)
    (hm : Mono τ (m j)) (ht : α * τ * β⁻¹ = 1) :
    ∃ xv : Fin n → Tˣ, cj w m j = cj w' (fun _ => dgU xv) j := by
  obtain ⟨xv, hx⟩ := ((monomial_permUnit (T := T) α).mul hm).mul (monomial_permUnit (T := T) β).inv
  rw [ht, permUnit_one, mul_one] at hx
  refine ⟨xv, ?_⟩
  rw [permTwist_eq_inv_mul_mul, permTwist_eq_inv_mul_mul, c1, c2, ← hx, mul_inv_rev, permUnit_mul₂, permUnit_mul₂, permUnit_inv₂, permUnit_inv₂]
  simp only [mul_assoc, inv_mul_cancel_left]

theorem cons_intervalSwap_apply (w : Fin N → Equiv.Perm (Fin n)) (k r : ℕ) (i i' : Fin n) (j : Fin (N + 1)) :
    (Fin.cons 1 (sw w k r i i') : Fin (N + 1) → _) j =
      (if k < j.val ∧ j.val ≤ r then Equiv.swap i i' else 1) * (Fin.cons 1 w : Fin (N + 1) → _) j := by
  induction j using Fin.cases <;> simp [sw]

theorem snoc_intervalSwap_apply (w : Fin N → Equiv.Perm (Fin n)) (k r : ℕ) (rN : r ≤ N) (i i' : Fin n) (j : Fin (N + 1)) :
    (Fin.snoc (sw w k r i i') 1 : Fin (N + 1) → _) j =
      (if k ≤ j.val ∧ j.val < r then Equiv.swap i i' else 1) * (Fin.snoc w 1 : Fin (N + 1) → _) j := by
  induction j using Fin.lastCases <;> simp [sw, rN]

theorem monomial_permMatrix_conj {ρ ρ' τ : Equiv.Perm (Fin n)} {m : GL (Fin n) T} (h : Mono τ m) :
    Mono (ρ⁻¹ * τ * ρ') ((pmU T ρ)⁻¹ * m * pmU T ρ') :=
  ((monomial_permUnit ρ).inv.mul h).mul (monomial_permUnit ρ')

theorem ite_perm_mul_eq_one (σ : Equiv.Perm (Fin n)) (h : σ * σ = 1) (j q : ℕ) :
    (if 0 < j ∧ j ≤ q then σ else 1) * ((if j = 0 then σ else 1)⁻¹ * ((if j = q then σ⁻¹ else 1) * 1) * 1) *
      (if 0 ≤ j ∧ j < q then σ else 1)⁻¹ = 1 := by
  have hi : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left h
  split_ifs <;> first | omega | simp [hi, h]

theorem perm2 (σ : Equiv.Perm (Fin n)) (h : σ * σ = 1) (j q M : ℕ) (hj : j ≤ M) (hq : q ≤ M) :
    (if q < j ∧ j ≤ M then σ else 1) * (1⁻¹ * ((if j = q then σ else 1) * 1) * (if j = M then σ else 1)) *
      (if q ≤ j ∧ j < M then σ else 1)⁻¹ = 1 := by
  have hi : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left h
  split_ifs <;> first | omega | simp [hi, h]

theorem mul_diagonal_mul_inv_eq_diagonal (β γ : GL (Fin n) T) (Y A B : Fin n → T)
    (e : β.val * Matrix.diagonal (fun l => Y l * A l) = Matrix.diagonal (fun l => Y l * A l) * γ.val) :
    (β.val * Matrix.diagonal Y) * (Matrix.diagonal A * γ⁻¹.val * Matrix.diagonal B) =
      Matrix.diagonal fun l => Y l * (A l * B l) := by
  have d1 : Matrix.diagonal Y * Matrix.diagonal A = Matrix.diagonal fun l => Y l * A l :=
    Matrix.diagonal_mul_diagonal _ _
  calc _ = (β.val * (Matrix.diagonal Y * Matrix.diagonal A)) * γ⁻¹.val * Matrix.diagonal B := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun l => Y l * A l) * Matrix.diagonal B := by
        rw [d1, e, Matrix.mul_assoc (Matrix.diagonal _) γ.val, Units.mul_inv, Matrix.mul_one]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]; simp only [mul_assoc]

theorem mul_diagonal_eq_diagonal_mul (β γ : GL (Fin n) T) (Y A B : Fin n → T)
    (e : β.val * Matrix.diagonal (fun l => Y l * A l) = Matrix.diagonal (fun l => Y l * A l) * γ.val) :
    β.val * Matrix.diagonal (fun l => Y l * (A l * B l)) =
      Matrix.diagonal Y * (Matrix.diagonal A * γ.val * Matrix.diagonal B) := by
  have d1 : Matrix.diagonal Y * Matrix.diagonal A = Matrix.diagonal fun l => Y l * A l :=
    Matrix.diagonal_mul_diagonal _ _
  have d2 : (Matrix.diagonal fun l => Y l * (A l * B l)) =
      Matrix.diagonal (fun l => Y l * A l) * Matrix.diagonal B := by
    rw [Matrix.diagonal_mul_diagonal]; simp only [mul_assoc]
  rw [d2, ← Matrix.mul_assoc, e, ← d1]
  simp only [Matrix.mul_assoc]
end ring

section field
variable {V : Type} [CommRing V] [IsDomain V] {n N : ℕ} (S : SpecialFibreDatum V n N)

theorem φF_alg (a : V) : S.φF (algebraMap V (FractionRing V) a) = algebraMap V (FractionRing V) (S.φ a) :=
  by simp [SpecialFibreDatum.φF, IsFractionRing.map, IsLocalization.map_eq]

theorem diag_sol [Nonempty (Fin n)] {mm : S.J → Fin n → V} (hm : ∀ ξ l, mm ξ l ≠ 0)
    (g : S.J → GL (Fin n) (FractionRing V))
    (hg : ∀ ξ, (g (S.prev ξ)).val.map S.φF =
      (g ξ).val * (Matrix.diagonal (mm ξ)).map (algebraMap V (FractionRing V))) :
    ∃ yy : S.J → Fin n → FractionRing V, (∀ ξ l, yy ξ l ≠ 0) ∧
      ∀ ξ l, S.φF (yy (S.prev ξ) l) = yy ξ l * algebraMap V (FractionRing V) (mm ξ l) := by
  have col : ∀ ξ k l, S.φF ((g (S.prev ξ)).val k l) =
      (g ξ).val k l * algebraMap V (FractionRing V) (mm ξ l) := fun ξ k l => by
    have := congrFun (congrFun (hg ξ) k) l
    rwa [Matrix.map_apply, Matrix.diagonal_map (map_zero _), Matrix.mul_diagonal] at this
  have a0 : ∀ ξ l, algebraMap V (FractionRing V) (mm ξ l) ≠ 0 := fun ξ l h0 =>
    hm ξ l ((map_eq_zero_iff _ (IsFractionRing.injective V (FractionRing V))).1 h0)
  let k : S.J → Fin n → Fin n := fun ξ l => Classical.epsilon fun k => (g ξ).val k l ≠ 0
  have k0 : ∀ ξ l, (g ξ).val (k ξ l) l ≠ 0 := fun ξ l =>
    Classical.epsilon_spec (p := fun k => (g ξ).val k l ≠ 0) (by
      by_contra hc
      push Not at hc
      have := congrFun (congrFun (g ξ).inv_mul l) l
      simp [Matrix.mul_apply, hc] at this)
  have k1 : ∀ ξ l, k (S.prev ξ) l = k ξ l := fun ξ l => congrArg Classical.epsilon (funext fun j => by
    rw [eq_iff_iff, ← (map_ne_zero S.φF), col, mul_ne_zero_iff, and_iff_left (a0 ξ l)])
  exact ⟨fun ξ l => (g ξ).val (k ξ l) l, k0, fun ξ l => by simp only [k1, col]⟩
end field
end
end PhiModuleTheory.P.DiagonalFrobeniusSolution
end
section

open scoped Matrix Classical
open Polynomial PadicHodge PadicHodge.TriangularMinors

namespace PhiModuleTheory.P
namespace IntervalProductFamily
noncomputable section
open DiagonalFrobeniusSolution
variable {V : Type} [CommRing V] [IsDomain V] {n N : ℕ} (S : SpecialFibreDatum V n N)
  (w : S.J → Fin N → Equiv.Perm (Fin n))

def eFac (ξ : S.J) (t : Fin N) (l : Fin n) : V := if ((w ξ t)⁻¹ l).val < S.a t then S.d ξ t else 1
def intervalProduct (ξ : S.J) (k r : ℕ) : Fin n → V := ∏ t : Fin N with k ≤ t.val ∧ t.val < r, eFac S w ξ t

theorem intervalProduct_associated_pow {u : V} {act} (hA : S.Act u act) (ξ : S.J) (k r : ℕ) (l : Fin n) :
    Associated (intervalProduct S w ξ k r l) (u ^ cI (act ξ) S.a (w ξ) k r l) := by
  simp only [intervalProduct, Finset.prod_apply, cI, cn]
  rw [← Finset.prod_const, Finset.prod_filter, Finset.prod_filter]
  refine Associated.prod _ _ _ fun t _ => ?_
  by_cases c1 : k ≤ t.val ∧ t.val < r
  · by_cases c2 : ((w ξ t)⁻¹ l).val < S.a t
    · by_cases c3 : act ξ t
      · simpa only [eFac, c1, c2, c3, and_self, if_true] using (hA.2.2 ξ t).1 c3
      · simpa only [eFac, c1, c2, c3, and_self, if_true, false_and, and_false, if_false,
          associated_one_iff_isUnit] using (hA.2.2 ξ t).2 c3
    · simp only [eFac, c1, c2, and_self, if_true, and_false, if_false]; rfl
  · simp only [c1, false_and, if_false]; rfl

section fam
variable {T T' : Type} [CommRing T] [CommRing T']

theorem map_diagonalUnit_val (f : V →+* T) (v : Fin n → Vˣ) :
    (Matrix.GeneralLinearGroup.map f (dgU v)).val = Matrix.diagonal fun l => f (v l) := by
  ext a b; by_cases e : a = b <;> simp [dgU, e]

def mFam (qq : S.J → ℕ) (v : S.J → Fin n → Vˣ) (f : V →+* T) (B : S.J → GL (Fin n) T) (ξ : S.J)
    (j : Fin (N + 1)) : GL (Fin n) T :=
  (if j.val = qq ξ then B ξ else 1) *
    if j = Fin.last N then Matrix.GeneralLinearGroup.map f (dgU (v ξ)) else 1

theorem tuple_family_intervalProduct (qq : S.J → ℕ) (hq : ∀ ξ, qq ξ ≤ N) (v : S.J → Fin n → Vˣ) (f : V →+* T)
    (B : S.J → GL (Fin n) T) (ξ : S.J) :
    tup (fun j => (cj (w ξ) (mFam S qq v f B ξ) j).val) (fun t => Dm n (f (S.d ξ t)) (S.a t)) =
      Matrix.diagonal (fun l => f (intervalProduct S w ξ 0 (qq ξ) l)) * (B ξ).val *
        Matrix.diagonal (fun l => f (intervalProduct S w ξ (qq ξ) N l * v ξ l)) := by
  have pe : ∀ F : Finset (Fin N), (∏ t ∈ F, fun l => f (eFac S w ξ t l)) =
      fun l => f ((∏ t ∈ F, eFac S w ξ t) l) := fun F => by ext l; simp [Finset.prod_apply]
  have := tuple_one_insertion (fun t l => f (eFac S w ξ t l)) (qq ξ) (hq ξ) (B ξ)
    (Matrix.GeneralLinearGroup.map f (dgU (v ξ)))
  have dw : (fun t => PermutedDiagonal (f (S.d ξ t)) (S.a t) (w ξ t)) =
      fun t => Matrix.diagonal fun l => f (eFac S w ξ t l) := by
    funext t; simp only [PermutedDiagonal, eFac, apply_ite f, map_one]
  rw [tup_cj_Dm_eq_tup_Dw, dw]
  simp only [mFam]
  rw [this, pe, pe, Matrix.mul_assoc, map_diagonalUnit_val, Matrix.diagonal_mul_diagonal]
  simp only [intervalProduct, map_mul]

theorem map_fam (g : T →+* T') (qq : S.J → ℕ) (v : S.J → Fin n → Vˣ) (f : V →+* T)
    (B : S.J → GL (Fin n) T) (ξ : S.J) (j : Fin (N + 1)) :
    Matrix.GeneralLinearGroup.map g (mFam S qq v f B ξ j) =
      mFam S qq v (g.comp f) (fun ξ => Matrix.GeneralLinearGroup.map g (B ξ)) ξ j := by
  have : Matrix.GeneralLinearGroup.map g (Matrix.GeneralLinearGroup.map f (dgU (v ξ))) =
      Matrix.GeneralLinearGroup.map (g.comp f) (dgU (v ξ)) := Units.ext (by ext a b; simp)
  simp only [mFam, map_mul, apply_ite (Matrix.GeneralLinearGroup.map g), map_one, this]

variable {x y : Fin n}
def bFam (ne : x ≠ y) (ψ ψ' : S.J) (e : Vˣ) (f : V →+* T) (s : T) (ξ : S.J) : GL (Fin n) T :=
  if ξ = ψ then (transvectionProduct ne s (-s))⁻¹ else
    if ξ = ψ' then transvectionProduct ne (f e.val * s) (-(f e⁻¹.val * s)) else 1

theorem map_bFam (ne : x ≠ y) (g : T →+* T') (ψ ψ' : S.J) (e : Vˣ) (f : V →+* T) (s : T) (ξ : S.J) :
    Matrix.GeneralLinearGroup.map g (bFam S ne ψ ψ' e f s ξ) = bFam S ne ψ ψ' e (g.comp f) (g s) ξ := by
  simp only [bFam, apply_ite (Matrix.GeneralLinearGroup.map g), map_inv, generalLinearGroup_map_bet, map_one, map_mul,
    map_neg, RingHom.comp_apply]

theorem bFam_zero (ne : x ≠ y) (ψ ψ' : S.J) (e : Vˣ) (f : V →+* T) (ξ : S.J) :
    bFam S ne ψ ψ' e f 0 ξ = 1 := by
  simp [bFam, transvectionProduct_zero_zero]
end fam

theorem fam_sol {x y : Fin n} (ne : x ≠ y) {ψ ψ' : S.J} (hp : S.prev ψ' = ψ) (hne : ψ' ≠ ψ)
    (hinj : Function.Injective S.prev) (qq : S.J → ℕ) (hq : ∀ ξ, qq ξ ≤ N) (v : S.J → Fin n → Vˣ) (e : Vˣ)
    (hz : ∀ ξ k r l, intervalProduct S w ξ k r l ≠ 0)
    (yy : S.J → Fin n → FractionRing V) (y0 : ∀ ξ l, yy ξ l ≠ 0)
    (hy : ∀ ξ l, S.φF (yy (S.prev ξ) l) = yy ξ l * algebraMap V (FractionRing V)
      (intervalProduct S w ξ 0 (qq ξ) l * (intervalProduct S w ξ (qq ξ) N l * v ξ l)))
    (he : intervalProduct S w ψ' (qq ψ') N y * v ψ' y * S.φ (intervalProduct S w ψ 0 (qq ψ) y) * e =
      intervalProduct S w ψ' (qq ψ') N x * v ψ' x * S.φ (intervalProduct S w ψ 0 (qq ψ) x)) :
    S.SolX fun ξ => cj (w ξ) (mFam S qq v C (bFam S ne ψ ψ' e C X) ξ) := by
  have a0 : ∀ a : V, a ≠ 0 → (algebraMap V (FractionRing V)) a ≠ 0 := fun a h h0 =>
    h ((map_eq_zero_iff _ (IsFractionRing.injective V (FractionRing V))).1 h0)
  obtain ⟨P, hP⟩ : ∃ P : Fin n → FractionRing V, ∀ l, P l = yy ψ l * (algebraMap V (FractionRing V)) (intervalProduct S w ψ 0 (qq ψ) l) := ⟨_, fun _ => rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Fin n → FractionRing V, ∀ l, P' l = yy ψ' l * (algebraMap V (FractionRing V)) (intervalProduct S w ψ' 0 (qq ψ') l) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : Fin n → V, ∀ l, A l = intervalProduct S w ψ' (qq ψ') N l * v ψ' l * S.φ (intervalProduct S w ψ 0 (qq ψ) l) :=
    ⟨_, fun _ => rfl⟩
  have P0 : ∀ l, P l ≠ 0 := fun l => by rw [hP]; exact mul_ne_zero (y0 _ _) (a0 _ (hz _ _ _ _))
  have A0 : ∀ l, (algebraMap V (FractionRing V)) (A l) ≠ 0 := fun l => a0 _ (by
    rw [hAd]
    exact mul_ne_zero (mul_ne_zero (hz _ _ _ _) (v ψ' l).ne_zero) ((map_ne_zero_iff _ S.inj).2 (hz _ _ _ _)))
  have hA : A y * e.val = A x := by rw [hAd, hAd]; exact he
  obtain ⟨b, hb⟩ : ∃ b, b * P y = P x := ⟨P x / P y, div_mul_cancel₀ _ (P0 y)⟩
  have b0 : b ≠ 0 := fun h => P0 x (by rw [← hb, h, zero_mul])
  have hb' : b⁻¹ * P x = P y := by rw [← hb]; field_simp
  have hφ : ∀ l, S.φF (P l) = P' l * (algebraMap V (FractionRing V)) (A l) := fun l => by
    have := hy ψ' l
    rw [hp] at this
    rw [hP, hP', hAd, map_mul, this, φF_alg]
    simp only [map_mul]
    ring
  have h1 : S.φF b * P' y = P' x * (algebraMap V (FractionRing V)) e.val := by
    have t1 : S.φF b * S.φF (P y) = S.φF (P x) := by rw [← map_mul, hb]
    rw [hφ, hφ, ← hA, map_mul] at t1
    exact mul_right_cancel₀ (A0 y) (by linear_combination t1)
  have ae : (algebraMap V (FractionRing V)) e.val * (algebraMap V (FractionRing V)) e⁻¹.val = 1 := by rw [← map_mul]; simp
  have φb : S.φF b ≠ 0 := (_root_.map_ne_zero _).2 b0
  have h2 : (S.φF b)⁻¹ * P' x = P' y * (algebraMap V (FractionRing V)) e⁻¹.val := by
    have : P' x = S.φF b * P' y * (algebraMap V (FractionRing V)) e⁻¹.val := by rw [h1, mul_assoc, ae, mul_one]
    rw [this]; field_simp
  have hprev : S.prev ψ ≠ ψ := fun c => hne (hinj (hp.trans c.symm))
  let YU : S.J → Fin n → (FractionRing V)[X]ˣ := fun ξ l =>
    Units.map (C : FractionRing V →+* (FractionRing V)[X]).toMonoidHom (Units.mk0 (yy ξ l) (y0 ξ l))
  have dv : ∀ ξ, (dgU (YU ξ)).val = Matrix.diagonal fun l => C (yy ξ l) := fun ξ => by
    simp [dgU, YU]
  have lhs : ∀ ξ, (dgU (YU (S.prev ξ))).val.map (mapRingHom S.φF) = Matrix.diagonal fun l =>
      C (yy ξ l) * (C ((algebraMap V (FractionRing V)) (intervalProduct S w ξ 0 (qq ξ) l)) * C ((algebraMap V (FractionRing V)) (intervalProduct S w ξ (qq ξ) N l * v ξ l))) := fun ξ => by
    rw [dv, Matrix.diagonal_map (map_zero _)]
    congr 1; funext l
    simp only [coe_mapRingHom, map_C, hy, map_mul]
  have hmat : ∀ ξ, (S.familyFrobeniusMatrix (fun ξ => cj (w ξ) (mFam S qq v C (bFam S ne ψ ψ' e C X) ξ)) ξ).map
      (mapRingHom (algebraMap V (FractionRing V))) = Matrix.diagonal (fun l => C ((algebraMap V (FractionRing V)) (intervalProduct S w ξ 0 (qq ξ) l))) *
        (bFam S ne ψ ψ' e ((mapRingHom (algebraMap V (FractionRing V))).comp C) X ξ).val *
        Matrix.diagonal (fun l => C ((algebraMap V (FractionRing V)) (intervalProduct S w ξ (qq ξ) N l * v ξ l))) := fun ξ => by
    have t := tuple_family_intervalProduct S w qq hq v (C : V →+* V[X]) (bFam S ne ψ ψ' e C X) ξ
    simp only [SpecialFibreDatum.familyFrobeniusMatrix]
    rw [t, Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
    have t2 : (bFam S ne ψ ψ' e C X ξ).val.map (mapRingHom (algebraMap V (FractionRing V))) =
        (Matrix.GeneralLinearGroup.map (mapRingHom (algebraMap V (FractionRing V))) (bFam S ne ψ ψ' e C X ξ)).val := rfl
    rw [t2, map_bFam]
    simp
  refine ⟨fun ξ => (if ξ = ψ then transvectionProduct ne (C b * X) (-(C b⁻¹ * X)) else 1) * dgU (YU ξ), fun ξ => ?_⟩
  rw [hmat ξ]
  by_cases c1 : ξ = ψ
  · rw [c1]
    have bz : bFam S ne ψ ψ' e ((mapRingHom (algebraMap V (FractionRing V))).comp C) X ψ = (transvectionProduct ne X (-X))⁻¹ := if_pos rfl
    simp only [if_neg hprev, if_pos, one_mul, bz, Units.val_mul]
    rw [lhs, dv]
    refine (mul_diagonal_mul_inv_eq_diagonal _ _ _ _ _ (bet_mul_diagonal_eq_diagonal_mul_bet ne _ _ _ _ _ ?_ ?_)).symm
    · have := congrArg (C : _ →+* (FractionRing V)[X]) hb
      simp only [hP, C_mul] at this
      linear_combination X * this
    · have := congrArg (C : _ →+* (FractionRing V)[X]) hb'
      simp only [hP, C_mul] at this
      linear_combination (-X) * this
  by_cases c2 : ξ = ψ'
  · rw [c2]
    have bz : bFam S ne ψ ψ' e ((mapRingHom (algebraMap V (FractionRing V))).comp C) X ψ' =
        transvectionProduct ne (C ((algebraMap V (FractionRing V)) e.val) * X) (-(C ((algebraMap V (FractionRing V)) e⁻¹.val) * X)) := by
      simp [bFam, hne]
    have t3 : (transvectionProduct ne (C b * X) (-(C b⁻¹ * X))).val.map (mapRingHom S.φF) =
        (transvectionProduct ne (C (S.φF b) * X) (-(C (S.φF b)⁻¹ * X))).val := by
      have := congrArg Units.val (generalLinearGroup_map_bet (mapRingHom S.φF) ne (C b * X) (-(C b⁻¹ * X)))
      simpa using this
    simp only [if_pos hp, if_neg hne, one_mul, bz, Units.val_mul]
    rw [Matrix.map_mul, t3, lhs, dv]
    refine mul_diagonal_eq_diagonal_mul _ _ _ _ _ (bet_mul_diagonal_eq_diagonal_mul_bet ne _ _ _ _ _ ?_ ?_)
    · have := congrArg (C : _ →+* (FractionRing V)[X]) h1
      simp only [hP', C_mul] at this
      linear_combination X * this
    · have := congrArg (C : _ →+* (FractionRing V)[X]) h2
      simp only [hP', C_mul] at this
      linear_combination (-X) * this
  · have c3 : S.prev ξ ≠ ψ := fun c => c2 (hinj (c.trans hp.symm))
    have bz : bFam S ne ψ ψ' e ((mapRingHom (algebraMap V (FractionRing V))).comp C) X ξ = 1 := by simp [bFam, c1, c2]
    simp only [if_neg c1, if_neg c3, one_mul, bz]
    rw [lhs, dv]
    simp
end
end IntervalProductFamily

open DiagonalFrobeniusSolution IntervalProductFamily

theorem column_swap_via_frobenius : Mvp := by
  intro V _ _ n N p S u act hA hinj hφu w ψ ψ' x y q q' hp hne ne hq hq' bal h h1 h2
  obtain ⟨v, rfl⟩ := exists_eq_permTwist_diagonalUnit S h1
  have : Nonempty (Fin n) := ⟨x⟩
  have hprev : S.prev ψ ≠ ψ := fun c => hne (hinj (hp.trans c.symm))
  let qq : S.J → ℕ := fun ξ => if ξ = ψ then q else q'
  have q1 : qq ψ = q := if_pos rfl
  have q2 : qq ψ' = q' := if_neg hne
  have hqq : ∀ ξ, qq ξ ≤ N := fun ξ => by simp only [qq]; split_ifs <;> assumption
  have hz : ∀ ξ k r l, intervalProduct S w ξ k r l ≠ 0 := fun ξ k r l =>
    (intervalProduct_associated_pow S w hA ξ k r l).ne_zero_iff.2 (pow_ne_zero _ hA.1)
  have hAl : ∀ l, Associated (intervalProduct S w ψ' (qq ψ') N l * v ψ' l * S.φ (intervalProduct S w ψ 0 (qq ψ) l))
      (u ^ (p * cI (act ψ) S.a (w ψ) 0 q l + cI (act ψ') S.a (w ψ') q' N l)) := fun l => by
    have a1 := intervalProduct_associated_pow S w hA ψ' (qq ψ') N l
    have a2 := intervalProduct_associated_pow S w hA ψ 0 (qq ψ) l
    rw [q2] at a1
    rw [q1] at a2
    have a3 : Associated (S.φ (intervalProduct S w ψ 0 (qq ψ) l)) (u ^ (p * cI (act ψ) S.a (w ψ) 0 q l)) := by
      rw [q1, pow_mul]
      have := (a2.map S.φ.toMonoidHom)
      simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_pow] at this
      exact this.trans (hφu.pow_pow)
    have a4 := (associated_mul_unit_left _ _ (v ψ' l).isUnit).trans a1
    rw [add_comm, pow_add, q2]
    exact a4.mul_mul a3
  obtain ⟨e, he⟩ : Associated (intervalProduct S w ψ' (qq ψ') N y * v ψ' y * S.φ (intervalProduct S w ψ 0 (qq ψ) y))
      (intervalProduct S w ψ' (qq ψ') N x * v ψ' x * S.φ (intervalProduct S w ψ 0 (qq ψ) x)) :=
    (hAl y).trans (bal ▸ (hAl x).symm)
  have idm : ∀ x : GL (Fin n) V, Matrix.GeneralLinearGroup.map (RingHom.id V) x = x :=
    fun x => Units.ext (by ext; simp)
  have m0 : (fun ξ => cj (w ξ) fun j => if j = Fin.last N then dgU (v ξ) else 1) =
      fun ξ => cj (w ξ) (mFam S qq v (RingHom.id V) (bFam S ne ψ ψ' e (RingHom.id V) 0) ξ) := by
    funext ξ
    congr 1
    funext j
    simp [mFam, bFam_zero]
  rw [m0] at h2 ⊢
  obtain ⟨g, hg⟩ := id h2
  have hmat : ∀ ξ, S.mat (fun ξ => cj (w ξ) (mFam S qq v (RingHom.id V)
      (bFam S ne ψ ψ' e (RingHom.id V) 0) ξ)) ξ =
      Matrix.diagonal fun l => intervalProduct S w ξ 0 (qq ξ) l * (intervalProduct S w ξ (qq ξ) N l * v ξ l) := fun ξ => by
    have t := tuple_family_intervalProduct S w qq hqq v (RingHom.id V) (bFam S ne ψ ψ' e (RingHom.id V) 0) ξ
    simp only [RingHom.id_apply] at t
    simp only [SpecialFibreDatum.mat]
    rw [t, bFam_zero]
    simp [Matrix.diagonal_mul_diagonal]
  obtain ⟨yy, y0, hy⟩ := diag_sol S
    (mm := fun ξ l => intervalProduct S w ξ 0 (qq ξ) l * (intervalProduct S w ξ (qq ξ) N l * v ξ l))
    (fun ξ l => mul_ne_zero (hz _ _ _ _) (mul_ne_zero (hz _ _ _ _) (v ξ l).ne_zero)) g fun ξ => by
      rw [hg ξ, hmat ξ]
  have sx := fam_sol S w ne hp hne hinj qq hqq v e hz yy y0 hy he
  have mev : ∀ (s : V) ξ j, (mFam S qq v C (bFam S ne ψ ψ' e C X) ξ j).val.map (evalRingHom s) =
      (mFam S qq v (RingHom.id V) (bFam S ne ψ ψ' e (RingHom.id V) s) ξ j).val := fun s ξ j => by
    change (Matrix.GeneralLinearGroup.map (evalRingHom s) _).val = _
    have cc : (evalRingHom s).comp (C : V →+* V[X]) = RingHom.id V := by ext; simp
    rw [map_fam]
    simp only [map_bFam, cc, coe_evalRingHom, eval_X]
  have F : S.IsFamilyEndpoints (fun ξ => cj (w ξ) (mFam S qq v (RingHom.id V) (bFam S ne ψ ψ' e (RingHom.id V) 0) ξ))
      fun ξ => cj (w ξ) (mFam S qq v (RingHom.id V) (bFam S ne ψ ψ' e (RingHom.id V) 1) ξ) :=
    ⟨_, sx, fun ξ j => ⟨permTwist_map (evalRingHom (0 : V)) _ _ _ _ (mev 0 ξ j),
      permTwist_map (evalRingHom (1 : V)) _ _ _ _ (mev 1 ξ j)⟩⟩
  have hs : (Equiv.swap x y) * (Equiv.swap x y) = 1 := Equiv.swap_mul_self x y
  let w' : S.J → Fin N → Equiv.Perm (Fin n) :=
    Function.update (Function.update w ψ (sw (w ψ) 0 q x y)) ψ' (sw (w ψ') q' N x y)
  have hw1 : w' ψ = sw (w ψ) 0 q x y := by simp [w', hne.symm]
  have hw2 : w' ψ' = sw (w ψ') q' N x y := by simp [w']
  have hw3 : ∀ ξ, ξ ≠ ψ → ξ ≠ ψ' → w' ξ = w ξ := fun ξ a b => by simp [w', a, b]
  let cp : S.J → Equiv.Perm (Fin n) := fun ξ => if ξ = ψ then (Equiv.swap x y) else 1
  let cc : S.J → GL (Fin n) V := fun ξ => pmU V (cp ξ)
  let bp : S.J → Equiv.Perm (Fin n) := fun ξ => if ξ = ψ then (Equiv.swap x y)⁻¹ else if ξ = ψ' then (Equiv.swap x y) else 1
  have hφp : ∀ ρ : Equiv.Perm (Fin n), Matrix.GeneralLinearGroup.map S.φ (pmU V ρ) = pmU V ρ :=
    fun ρ => Units.ext (permMatrix_map_ringHom _ _)
  have hbp : ∀ ξ, Mono (bp ξ) (bFam S ne ψ ψ' e (RingHom.id V) 1 ξ) := fun ξ => by
    simp only [bp, bFam]
    split_ifs
    · simpa using (mono_swap_bet (T := V) ne 1).inv
    · simpa using mono_swap_bet ne e
    · exact mono_one
  have hm1 : ∀ ξ j, Mono ((if j.val = qq ξ then bp ξ else 1) * 1)
      (mFam S qq v (RingHom.id V) (bFam S ne ψ ψ' e (RingHom.id V) 1) ξ j) := fun ξ j => by
    have a1 : Mono (if j.val = qq ξ then bp ξ else 1)
        (if j.val = qq ξ then bFam S ne ψ ψ' e (RingHom.id V) 1 ξ else 1) := by
      split_ifs
      · exact hbp ξ
      · exact mono_one
    have a2 : Mono 1 (if j = Fin.last N then Matrix.GeneralLinearGroup.map (RingHom.id V) (dgU (v ξ)) else 1) := by
      split_ifs
      · rw [idm]; exact monomial_diagonalUnit _
      · exact mono_one
    exact a1.mul a2
  have mo : ∀ ξ j, ∃ xv : Fin n → Vˣ, cj (w ξ) (fun j =>
      ((Fin.cons (cc ξ) (fun _ => 1) : Fin (N + 1) → GL (Fin n) V) j)⁻¹ *
        mFam S qq v (RingHom.id V) (bFam S ne ψ ψ' e (RingHom.id V) 1) ξ j *
        (Fin.snoc (fun _ => 1) (Matrix.GeneralLinearGroup.map S.φ (cc (S.prev ξ))) :
          Fin (N + 1) → GL (Fin n) V) j) j = cj (w' ξ) (fun _ => dgU xv) j := fun ξ j => by
    have e1 : (Fin.cons (cc ξ) (fun _ => 1) : Fin (N + 1) → GL (Fin n) V) j =
        pmU V (if j.val = 0 then cp ξ else 1) := by
      induction j using Fin.cases <;> simp [permUnit_one, cc]
    have e2 : (Fin.snoc (fun _ => 1) (Matrix.GeneralLinearGroup.map S.φ (cc (S.prev ξ))) :
        Fin (N + 1) → GL (Fin n) V) j = pmU V (if j.val = N then cp (S.prev ξ) else 1) := by
      induction j using Fin.lastCases with
      | last => simp [hφp, cc]
      | cast i => simp [permUnit_one, i.isLt.ne]
    have hm := monomial_permMatrix_conj (ρ := if j.val = 0 then cp ξ else 1) (ρ' := if j.val = N then cp (S.prev ξ) else 1)
      (hm1 ξ j)
    rw [← e1, ← e2] at hm
    clear e1 e2
    have hjN : j.val ≤ N := Nat.lt_succ_iff.1 j.isLt
    by_cases c1 : ξ = ψ
    · rw [c1] at hm ⊢
      have b1 : cp ψ = (Equiv.swap x y) := if_pos rfl
      have b2 : cp (S.prev ψ) = 1 := if_neg hprev
      have b3 : bp ψ = (Equiv.swap x y)⁻¹ := if_pos rfl
      rw [b1, b2, b3, q1] at hm
      simp only [ite_self] at hm
      rw [hw1]
      exact exists_conj_eq_conj_diagonal_of_monomial _ _ _ j _ _ _ (cons_intervalSwap_apply _ 0 q x y j) (snoc_intervalSwap_apply _ 0 q hq x y j) hm (ite_perm_mul_eq_one _ hs j.val q)
    by_cases c2 : ξ = ψ'
    · rw [c2] at hm ⊢
      have b1 : cp ψ' = 1 := if_neg hne
      have b2 : cp (S.prev ψ') = (Equiv.swap x y) := by simp [cp, hp]
      have b3 : bp ψ' = (Equiv.swap x y) := by simp [bp, hne]
      rw [b1, b2, b3, q2] at hm
      simp only [ite_self] at hm
      rw [hw2]
      exact exists_conj_eq_conj_diagonal_of_monomial _ _ _ j _ _ _ (cons_intervalSwap_apply _ q' N x y j) (snoc_intervalSwap_apply _ q' N le_rfl x y j) hm
        (perm2 _ hs j.val q' N hjN hq')
    · have b1 : cp ξ = 1 := if_neg c1
      have b2 : cp (S.prev ξ) = 1 := if_neg fun c => c2 (hinj (c.trans hp.symm))
      have b3 : bp ξ = 1 := by simp [bp, c1, c2]
      rw [b1, b2, b3] at hm
      simp only [ite_self] at hm
      rw [hw3 ξ c1 c2]
      exact exists_conj_eq_conj_diagonal_of_monomial _ _ _ j 1 1 _ (by simp) (by simp) hm (by simp)
  choose xv hx using mo
  obtain ⟨h', d1, d2⟩ := exists_isDg_eqT_cj_dgU S w' xv
  have d3 : S.SameLatticeChain (fun ξ => cj (w ξ) (mFam S qq v (RingHom.id V) (bFam S ne ψ ψ' e (RingHom.id V) 1) ξ))
      fun ξ => cj (w' ξ) fun j => dgU (xv ξ j) := by
    refine ⟨cc, fun _ _ => 1, fun _ _ => 1, fun ξ t => by simp, fun ξ i => ?_⟩
    rw [conj_eq_conj_endpoints]
    exact (hx ξ i).symm
  obtain ⟨Hx, s1, s2⟩ := id F
  exact ⟨h', d1, d2.sol S (d3.sol S (sol_of_fam S s1 1 _ (map_one _) fun ξ i => (s2 ξ i).2)),
    ((Relation.ReflTransGen.single (.inr (.inl F))).tail (.inl d3)).tail (.inl d2)⟩
end PhiModuleTheory.P
end
section

open PadicHodge

namespace PhiModuleTheory.P
variable (p : ℕ) [Fact p.Prime]
theorem crystalline_character_sums_potentially_connected : PDp p :=
  PermutationAlignment.pdp pol_thm letters column_swap_via_frobenius vert (endpointWithWeights₂ (bas p) fl1 ai fs (coeffAinfFacts_holds p) zlift (mov' p)) (cyc_thm p) (same p)

variable {p} {n : ℕ}
theorem chr_of_crys {H : Subgroup (Γ p)} {χ : Fin n → Γ p → (Qp p)ˣ} (h : Crys H (dgL χ)) :
    ∃ a, Chr H χ a ∧ ∀ γ, HasHT H (dgL χ) γ (Finset.univ.val.map (a γ)) := by
  have L := local_admissibility_laws p
  have c := (L.diag n H χ h.1.1).1.1 h
  have t := fun l => L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ (c l))
  choose M m1 m2 using fun l => (t l).2
  choose a ha using fun γ l => Multiset.card_eq_one.1 (m1 l γ)
  exact ⟨a, fun l => ⟨c l, fun γ => ha γ l ▸ m2 l γ⟩,
    fun γ => (L.diag n H χ h.1.1).2.2 γ _ fun l => ⟨t l, ha γ l ▸ m2 l γ⟩⟩
theorem rel_ht {ρ ρ' : LRep p n} (r : Rel ρ ρ') {H : Subgroup (Γ p)} (h : Crys H ρ) :
    ∃ H', Crys H' ρ' ∧ ∀ γ M, HasHT H ρ γ M ↔ HasHT H' ρ' γ M := by
  have L := local_admissibility_laws p
  have k : ∀ {H H' : Subgroup (Γ p)} {σ : LRep p n}, Crys H σ → Crys H' σ →
      ∀ γ M, HasHT H σ γ M ↔ HasHT H' σ γ M := fun {H H' σ} a b γ M => by
    have o : IsOpen ((H ⊓ H' : Subgroup (Γ p)) : Set (Γ p)) := a.1.1.inter b.1.1
    have R := ((L.res n H _ σ σ 1 1 o (by simp; exact fun _ h _ => h) (by simp)).2.2.2.1
      (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ a))).2 γ M
    have R' := ((L.res n H' _ σ σ 1 1 o (by simp) (by simp)).2.2.2.1
      (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ b))).2 γ M
    rw [mul_one] at R R'
    exact R.trans R'.symm
  induction r with
  | refl => exact ⟨H, h, fun _ _ => Iff.rfl⟩
  | @tail b c _ s ih =>
    obtain ⟨H1, c1, e1⟩ := ih
    rcases s with ⟨U, X, h1, -, -, h4⟩ | ⟨U, X, 𝒜, r, M, x, y, -, -, -, -, -, h6, rfl, rfl⟩
    · have R := L.res n U U b c X 1 h1.1.1 (by simp) (by simpa using h4)
      refine ⟨U, R.1 h1, fun γ M => (e1 γ M).trans ((k c1 h1 γ M).trans ?_)⟩
      simpa using (R.2.2.2.1 (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ h1))).2 γ M
    · refine ⟨U, (h6 y).1, fun γ M' => (e1 γ M').trans ((k c1 (h6 x).1 γ M').trans ?_)⟩
      exact forall_congr' fun i => by rw [← (h6 x).2.2 γ i, ← (h6 y).2.2 γ i]
end PhiModuleTheory.P
end
