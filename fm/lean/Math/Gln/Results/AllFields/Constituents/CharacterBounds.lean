import Gln.Results.AllFields.Constituents.PerfectPairings
import Gln.Results.Clauses.Motives.ChowGeometry.SchemeDimension
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace MainClauses.ArithmeticGeometry.FiniteType

namespace Bound

open Mixed hiding cohomology
open Mixed.Gr Proper

variable {k : CharactersWithLocalConditions.Fld}

abbrev Family (k : CharactersWithLocalConditions.Fld) : Type 1 := ∀ (ℓ : ℕ) [Fact ℓ.Prime], OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]

def piece (Y : Variety k) (b : ℕ) : Piece k := ⟨Y.Y, Y.g, Y.d, b, 0, Y.variety⟩

def flip (d : ℕ) (t : Piece k) : Piece k := ⟨t.Y, t.g, t.e, 2 * t.e - t.b, d - t.e, t.variety⟩

def Plain (d : ℕ) (t : Piece k) : Prop := t.m = 0 ∧ t.e ≤ d ∧ t.b ≤ 2 * t.e

section

variable (ℓ : ℕ) [Fact ℓ.Prime]

def psi (t : Piece k) : Gal(CharactersWithLocalConditions.Qb/k) → ℚ_[ℓ] := character (negTateTwist (Mixed.cohomology t.g ℓ t.b) t.m)

def total (L : List (Piece k)) (g : Gal(CharactersWithLocalConditions.Qb/k)) : ℚ_[ℓ] := (L.map (psi ℓ · g)).sum

def virtualSumCharacter (C : List (Piece k × ℤ)) (g : Gal(CharactersWithLocalConditions.Qb/k)) : ℚ_[ℓ] := (C.map fun t => (t.2 : ℚ_[ℓ]) * psi ℓ t.1 g).sum

def tw (d : ℕ) (g : Gal(CharactersWithLocalConditions.Qb/k)) : ℚ_[ℓ] := (cyclotomic k ℓ g)⁻¹ ^ d

variable {ℓ}

theorem psi_eq (t : Piece k) (g) : psi ℓ t g = tw ℓ t.m g * character (Mixed.cohomology t.g ℓ t.b) g := by
  rw [tw, ← zpow_natCast]
  exact map_smul (LinearMap.trace _ _) _ _

theorem psi_piece (Y : Variety k) (b g) : psi ℓ (piece Y b) g = character (Mixed.cohomology Y.g ℓ b) g :=
  (psi_eq _ g).trans ((congrArg (· * _) (pow_zero _)).trans (one_mul _))

theorem total_append (L L' : List (Piece k)) (g) : total ℓ (L ++ L') g = total ℓ L g + total ℓ L' g := by
  rw [total, List.map_append, List.sum_append]
  rfl

theorem virtualCharacter_append (C C' : List (Piece k × ℤ)) (g) : virtualSumCharacter ℓ (C ++ C') g = virtualSumCharacter ℓ C g + virtualSumCharacter ℓ C' g := by
  rw [virtualSumCharacter, List.map_append, List.sum_append]
  rfl

theorem virtualCharacter_neg₃ (C : List (Piece k × ℤ)) (g) : virtualSumCharacter ℓ (C.map fun t => (t.1, -t.2)) g = -1 * virtualSumCharacter ℓ C g := by
  rw [virtualSumCharacter, virtualSumCharacter, List.map_map, ← List.sum_map_mul_left]
  exact congrArg _ (List.map_congr_left fun t _ => by simp)

theorem tw_one (d) : tw ℓ d (1 : Gal(CharactersWithLocalConditions.Qb/k)) = 1 := by
  have : cyclotomic k ℓ 1 = 1 := congrArg (fun u : ℤ_[ℓ]ˣ => ((u : ℤ_[ℓ]) : ℚ_[ℓ])) (map_one (cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ))
  rw [tw, this, inv_one, one_pow]

theorem tw_mul (d) (g h : Gal(CharactersWithLocalConditions.Qb/k)) : tw ℓ d (g * h) = tw ℓ d g * tw ℓ d h := by
  have : cyclotomic k ℓ (g * h) = cyclotomic k ℓ g * cyclotomic k ℓ h :=
    congrArg (fun u : ℤ_[ℓ]ˣ => ((u : ℤ_[ℓ]) : ℚ_[ℓ])) (map_mul (cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ) g.toRingEquiv h.toRingEquiv)
  rw [tw, this, mul_inv, mul_pow, tw, tw]

theorem eq_tw {d : ℕ} {g : Gal(CharactersWithLocalConditions.Qb/k)} {x y : ℚ_[ℓ]} (h : cyclotomic k ℓ g ^ d * x = y) : x = tw ℓ d g * y := by
  rw [← h, tw, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero d (show cyclotomic k ℓ g ≠ 0 from PadicInt.coe_ne_zero.2 (Units.ne_zero _)))]

end

def Bd (Q : Piece k → Prop) (H : Family k) : Prop :=
  ∃ L, (∀ t ∈ L, Q t) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], IsRep (H ℓ) ∧ IsCharacter fun g => total ℓ L g - character (H ℓ) g

namespace Bd

variable {Q Q' : Piece k → Prop} {A B C : Family k}

theorem rep (h : Bd Q A) (ℓ : ℕ) [Fact ℓ.Prime] : IsRep (A ℓ) := (h.choose_spec.2 ℓ).1

theorem mono (h : Bd Q A) (le : ∀ t, Q t → Q' t) : Bd Q' A := h.imp fun _ h => ⟨fun t ht => le t (h.1 t ht), h.2⟩

theorem bot (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subsingleton (A ℓ).V) : Bd Q A :=
  ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ _ => ⟨rep_zero, congr zero fun g => by rw [character_zero, sub_zero]; rfl⟩⟩

theorem sq (h : Bd Q A) (s : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (B ℓ).IsSubquotient (A ℓ)) : Bd Q B :=
  h.imp fun _ h => ⟨h.1, fun ℓ _ => ⟨(h.2 ℓ).1.sq (s ℓ), congr (add (h.2 ℓ).2 (subquotient (s ℓ) (h.2 ℓ).1)) fun _ => (sub_add_sub_cancel _ _ _).symm⟩⟩

theorem mid (hA : Bd Q A) (hC : Bd Q C) (r : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (B ℓ).act 1 = 1 ∧ ∀ g h, (B ℓ).act (g * h) = (B ℓ).act g * (B ℓ).act h)
    (e : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ φ ψ, (A ℓ).IsMap (B ℓ) φ ∧ (B ℓ).IsMap (C ℓ) ψ ∧ Exact φ ψ) : Bd Q B := by
  obtain ⟨L, q, h⟩ := hA
  obtain ⟨L', q', h'⟩ := hC
  refine ⟨L ++ L', fun t ht => (List.mem_append.1 ht).elim (q t) (q' t), fun ℓ _ => ?_⟩
  obtain ⟨φ, ψ, m, m', e⟩ := e ℓ
  refine ⟨⟨finite_mid e (h ℓ).1.1 (h' ℓ).1.1, r ℓ⟩, congr (add (add (h ℓ).2 (h' ℓ).2) (exact m m' e (h ℓ).1 (h' ℓ).1)) fun g => ?_⟩
  rw [total_append]
  ring

end Bd

structure Good (pr : Prop) (d : ℕ) (H : ℕ → Family k) : Prop where
  bd (i) : Bd (·.Fits pr d i) (H i)
  van (ℓ : ℕ) [Fact ℓ.Prime] (i) : 2 * d < i → Subsingleton (H i ℓ).V
  eul : ∃ C : List (Piece k × ℤ), (∀ t ∈ C, pr → Plain d t.1) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (N g), 2 * d < N → euler (H · ℓ) N g = virtualSumCharacter ℓ C g

theorem Good.iso {pr d} {H H' : ℕ → Family k} (h : Good pr d H) (e : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i), (H' i ℓ).Iso (H i ℓ)) : Good pr d H' where
  bd i := (h.bd i).sq fun ℓ _ => iso_sq (iso_symm (e ℓ i))
  van ℓ _ i hi :=
    have := h.van ℓ i hi
    (e ℓ i).choose.injective.subsingleton
  eul := h.eul.imp fun _ h => ⟨h.1, fun ℓ _ N g hN => (Finset.sum_congr rfl fun i _ => congrArg _ (iso_character (e ℓ i) g)).trans (h.2 ℓ N g hN)⟩

theorem Plain.succ {d} {t : Piece k} (h : Plain d t) : Plain (d + 1) t := ⟨h.1, h.2.1.trans d.le_succ, h.2.2⟩

variable (sp : ∀ (ℓ : ℕ) [Fact ℓ.Prime], St_Space k ℓ) {pr : Prop} {d : ℕ}
include sp

theorem triple {Q X Z} {f : X ⟶ Spec (.of k)} {i : Z ⟶ X} {V' V W} (h : IsSeparatedOfFiniteType f) (t : IsTriple i V' V W) (m)
    (hA : Bd Q fun ℓ _ => relative f V' ℓ m) (hC : Bd Q fun ℓ _ => relative (i ≫ f) W ℓ m) : Bd Q fun ℓ _ => relative f V ℓ m :=
  hA.mid hC (fun ℓ _ => (sp ℓ).rep f V m) fun ℓ _ =>
    have ⟨a, b, _, _, e⟩ := (sp ℓ).les f i V' V W h t
    ⟨a m, b m, (e m).1, (e m).2.1, (e m).2.2.2.1⟩

theorem stable (base : ∀ (Y : Variety k) {O} (j : O ⟶ Y.Y) [IsOpenImmersion j], (pr → IsIso j) → Good pr Y.d fun i ℓ _ => Mixed.cohomology (j ≫ Y.g) ℓ i) :
    IsStable (k := k) pr fun d _ f U => Good pr d fun i ℓ _ => relative f U ℓ i where
  bot f _ := ⟨fun i => .bot fun ℓ _ => (sp ℓ).bot f i, fun ℓ _ i _ => (sp ℓ).bot f i, [], fun _ h => absurd h List.not_mem_nil, fun ℓ _ N g _ =>
    euler_stable _ (fun i _ => (sp ℓ).bot f i) N.zero_le g⟩
  mono f U _ h := ⟨fun i => (h.bd i).mono fun t ⟨a, b, c, e⟩ => ⟨a, by omega, by omega, e⟩, fun ℓ _ i hi => h.van ℓ i (by omega),
    h.eul.imp fun C h => ⟨fun t ht p => (h.1 t ht p).succ, fun ℓ _ N g hN => h.2 ℓ N g (by omega)⟩⟩
  mid f i V' V W h t hA hC := by
    have bd (m) := triple sp h.1 t m (hA.bd m) (hC.bd m)
    obtain ⟨L, hL, eL⟩ := hA.eul
    obtain ⟨L', hL', eL'⟩ := hC.eul
    refine ⟨bd, fun ℓ _ m hm => ?_, L ++ L', fun t ht => (List.mem_append.1 ht).elim (hL t) (hL' t), fun ℓ _ N g hN => ?_⟩ <;>
      obtain ⟨a, b, δ, inj, e⟩ := (sp ℓ).les f i V' V W h.1 t
    · exact subsingleton_mid (e m).2.2.2.1 (hA.van ℓ m hm) (hC.van ℓ m hm)
    · rw [virtualCharacter_append, ← eL ℓ N g hN, ← eL' ℓ N g hN]
      exact @additive _ _ _ _ _ _ (fun m => ((hA.bd m).rep ℓ).1) (fun m => ((bd m).rep ℓ).1) (fun m => ((hC.bd m).rep ℓ).1) a b δ inj e N (hA.van ℓ N hN) g
  left {d} _ _ f i V' V W h t hC hB := by
    have van (ℓ : ℕ) [Fact ℓ.Prime] (m) (hm : 2 * (d + 1) < m) : Subsingleton (relative f V' ℓ m).V := by
      obtain ⟨a, b, δ, -, e⟩ := (sp ℓ).les f i V' V W h.1 t
      obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      exact subsingleton_mid (e m).2.2.2.2.2 (hC.van ℓ m (by omega)) (hB.van ℓ _ hm)
    have bd (m) : Bd (·.Fits pr (d + 1) m) fun ℓ _ => relative f V' ℓ m := by
      obtain - | m := m
      · refine (Bd.bot fun ℓ _ => (sp ℓ).bot f 0).mid (hB.bd 0) (fun ℓ _ => (sp ℓ).rep f V' 0) fun ℓ _ => ?_
        obtain ⟨a, b, δ, inj, e⟩ := (sp ℓ).les f i V' V W h.1 t
        exact ⟨0, a 0, fun _ _ => (map_zero _).symm, (e 0).1, (LinearMap.exact_zero_iff_injective _ _).2 inj⟩
      · refine ((hC.bd m).mono fun t ⟨a, b, c, e⟩ => ⟨by omega, by omega, by omega, e⟩).mid (hB.bd _) (fun ℓ _ => (sp ℓ).rep f V' _) fun ℓ _ => ?_
        obtain ⟨a, b, δ, -, e⟩ := (sp ℓ).les f i V' V W h.1 t
        exact ⟨δ m, a _, (e m).2.2.1, (e _).1, (e m).2.2.2.2.2⟩
    obtain ⟨L, hL, eL⟩ := hB.eul
    obtain ⟨L', hL', eL'⟩ := hC.eul
    refine ⟨bd, van, L ++ L'.map fun t => (t.1, -t.2), fun t ht => (List.mem_append.1 ht).elim (hL t) fun ht p => ?_, fun ℓ _ N g hN => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact (hL' u hu p).succ
    · obtain ⟨a, b, δ, inj, e⟩ := (sp ℓ).les f i V' V W h.1 t
      rw [virtualCharacter_append, virtualCharacter_neg₃, ← eL ℓ N g hN, ← eL' ℓ N g (by omega), neg_one_mul, eq_add_neg_iff_add_eq]
      exact (@additive _ _ _ _ _ _ (fun m => ((bd m).rep ℓ).1) (fun m => ((hB.bd m).rep ℓ).1) (fun m => ((hC.bd m).rep ℓ).1) a b δ inj e N (van ℓ N hN) g).symm
  exc f π V h _ p e g := g.iso fun ℓ _ i => (sp ℓ).exc f π V i h.1 p e
  base Y _ j _ h := (base Y j h).iso fun ℓ _ i => (sp ℓ).top _ i

theorem rep_top {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime] (i) (_ : Module.Finite ℚ_[ℓ] (Mixed.cohomology f ℓ i).V) :
    IsRep (Mixed.cohomology f ℓ i) :=
  IsRep.sq ⟨.equiv ((sp ℓ).top f i).choose.symm, (sp ℓ).rep f ⊤ i⟩ (iso_sq ((sp ℓ).top f i))

variable (pd : PoincareDualityWithGaloisAction)
include pd

theorem variety (Y : Variety k) : Good pr Y.d fun i ℓ _ => Mixed.cohomology Y.g ℓ i := by
  have van (ℓ : ℕ) [Fact ℓ.Prime] (i) (h : 2 * Y.d < i) : Subsingleton (Mixed.cohomology Y.g ℓ i).V := by
    have := (sp ℓ).vanish Y (𝟙 _) i h
    rwa [Category.id_comp] at this
  refine ⟨fun i => ?_, van, (Finset.range (2 * Y.d + 1)).toList.map fun i => (piece Y i, (-1) ^ i), fun t ht _ => ?_, fun ℓ _ N g hN => ?_⟩
  · obtain hi | hi := lt_or_ge (2 * Y.d) i
    · exact .bot fun ℓ _ => van ℓ i hi
    · refine ⟨[piece Y i], fun t ht => ?_, fun ℓ _ => ⟨rep_top sp _ ℓ i (pd k ℓ Y i (2 * Y.d - i) (by omega)).1, congr zero fun g => ?_⟩⟩
      · obtain rfl := List.mem_singleton.1 ht
        exact ⟨le_rfl, le_rfl, (add_comm i Y.d).le, hi, fun _ => rfl⟩
      · rw [total, List.map_singleton, List.sum_singleton, psi_piece, sub_self]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    exact ⟨rfl, le_rfl, Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_toList.1 hi))⟩
  · rw [euler_stable (n := 2 * Y.d + 1) _ (van ℓ) hN, virtualSumCharacter, List.map_map, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun i _ => by simp [psi_piece, character]

theorem psi_flip {t : Piece k} (h : Plain d t) (ℓ : ℕ) [Fact ℓ.Prime] (g) : psi ℓ (flip d t) g = tw ℓ d g * psi ℓ t g⁻¹ := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨-, -, β, bij, act⟩ := pd k ℓ ⟨t.Y, t.g, t.e, t.variety⟩ (2 * t.e - t.b) t.b (Nat.sub_add_cancel h₃)
  have e : character (Mixed.cohomology t.g ℓ (2 * t.e - t.b)) g = tw ℓ t.e g * character (Mixed.cohomology t.g ℓ t.b) g⁻¹ :=
    eq_tw ((pairing bij act (((variety (pr := True) sp pd ⟨t.Y, t.g, t.e, t.variety⟩).bd t.b).rep ℓ)).2 g)
  rw [psi_eq, psi_eq, h₁]
  change tw ℓ (d - t.e) g * character (Mixed.cohomology t.g ℓ (2 * t.e - t.b)) g = _
  rw [e, tw, tw, tw, tw, pow_zero, one_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h₂]

variable (dev : St_Devissage)
include dev

theorem proper {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProper f] (U : X.Opens) (h : topologicalKrullDim U ≤ d) : Good True d fun i ℓ _ => relative f U ℓ i :=
  have hf : IsSeparatedOfFiniteType f := ⟨inferInstance, inferInstance, inferInstance⟩
  (dev k f hf).2 True _ (stable sp fun Y _ j _ hj =>
    have := hj trivial
    (variety sp pd Y).iso fun ℓ _ i => (sp ℓ).iso Y.g j i) ⟨hf, fun _ => inferInstance⟩ d U h

theorem opens (Y : Variety k) {O} (j : O ⟶ Y.Y) [IsOpenImmersion j] : (Good False Y.d fun i ℓ _ => Mixed.cohomology (j ≫ Y.g) ℓ i) ∧
    ∀ i, Bd (fun t => i ≤ t.b + 2 * t.m) fun ℓ _ => Mixed.cohomology (j ≫ Y.g) ℓ i := by
  have := Y.variety.isProper
  have := Y.variety.1
  have h := proper sp pd dev Y.g j.opensRange ((topologicalKrullDim_subspace_le Y.Y j.opensRange).trans (Chow.Dimension.smooth_le Y.g Y.d))
  have du (ℓ : ℕ) [Fact ℓ.Prime] (i i') (e : i + i' = 2 * Y.d) : IsRep (Mixed.cohomology (j ≫ Y.g) ℓ i) ∧
      ∀ g, character (Mixed.cohomology (j ≫ Y.g) ℓ i) g = tw ℓ Y.d g * character (relative Y.g j.opensRange ℓ i') g⁻¹ := by
    obtain ⟨β, bij, act⟩ := (sp ℓ).dual Y O j i i' e
    have p := pairing bij act ((h.bd i').rep ℓ)
    exact ⟨rep_top sp _ ℓ i p.1, fun g => eq_tw (p.2 g)⟩
  have bd (i) : Bd (fun t => t.Fits False Y.d i ∧ i ≤ t.b + 2 * t.m) fun ℓ _ => Mixed.cohomology (j ≫ Y.g) ℓ i := by
    obtain hi | hi := lt_or_ge (2 * Y.d) i
    · exact .bot fun ℓ _ => (sp ℓ).vanish Y j i hi
    obtain ⟨i', e⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨L, q, b⟩ := h.bd i'
    refine ⟨L.map (flip Y.d), fun t ht => ?_, fun ℓ _ => ⟨(du ℓ i i' e.symm).1, congr (dual (b ℓ).2 (tw_one Y.d) (tw_mul Y.d)) fun g => ?_⟩⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := q u hu
      have := h₅ trivial
      simp only [Piece.Fits, flip]
      exact ⟨⟨by omega, by omega, by omega, by omega, False.elim⟩, by omega⟩
    · rw [mul_sub, (du ℓ i i' e.symm).2, total, total, List.map_map, ← List.sum_map_mul_left]
      exact congrArg (List.sum · - _) (List.map_congr_left fun t ht => psi_flip sp pd ⟨(q t ht).2.2.2.2 trivial, le_of_add_le_left (q t ht).2.1, (q t ht).2.2.2.1⟩ ℓ g)
  obtain ⟨C, q, e⟩ := h.eul
  refine ⟨⟨fun i => (bd i).mono fun _ => And.left, fun ℓ _ => (sp ℓ).vanish Y j, C.map fun t => (flip Y.d t.1, t.2), fun _ _ => False.elim, fun ℓ _ N g hN => ?_⟩,
    fun i => (bd i).mono fun _ => And.right⟩
  have v : virtualSumCharacter ℓ (C.map fun t => (flip Y.d t.1, t.2)) g = tw ℓ Y.d g * virtualSumCharacter ℓ C g⁻¹ := by
    rw [virtualSumCharacter, virtualSumCharacter, List.map_map, ← List.sum_map_mul_left]
    exact congrArg _ (List.map_congr_left fun t ht => (congrArg (_ * ·) (psi_flip sp pd (q t ht trivial) ℓ g)).trans (mul_left_comm _ _ _))
  rw [euler_stable (n := 2 * Y.d + 1) _ ((sp ℓ).vanish Y j) hN, v, ← e ℓ _ g⁻¹ (Nat.lt_succ_self _), euler, euler, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i' hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨i, hi'⟩ : ∃ i, i + i' = 2 * Y.d := ⟨2 * Y.d - i', by omega⟩
  rw [show 2 * Y.d + 1 - 1 - i' = i by omega, mul_left_comm]
  exact congrArg₂ _ (neg_one_pow_congr (by rw [← Nat.even_add, hi']; exact even_two_mul _)) ((du ℓ i i' hi').2 g)

end Bound

open FiniteType.Bound Mixed in
theorem bound (sp : St_Spaces) (dev : St_Devissage) (sm : St_Smooth) (pd : PoincareDualityWithGaloisAction) : St_Bound := by
  intro k _ X f U d hf hd
  replace sp := sp k
  obtain ⟨pr, hp, h⟩ : ∃ pr : Prop, (IsProper f → pr) ∧ Good pr d fun i ℓ _ => relative f U ℓ i := by
    by_cases hp : IsProper f
    · exact ⟨True, fun _ => trivial, proper sp pd dev f U hd⟩
    · exact ⟨False, hp, (dev k f hf).2 False _ (stable sp fun Y _ j _ _ => (opens sp pd dev Y j).1) ⟨hf, False.elim⟩ d U hd⟩
  have h' (i) : Bd (fun t => Smooth f ∧ U = ⊤ → i ≤ t.b + 2 * t.m) fun ℓ _ => relative f U ℓ i := by
    by_cases s : Smooth f ∧ U = ⊤
    · obtain ⟨s, rfl⟩ := s
      refine (sm k (fun f U => Bd (fun t => i ≤ t.b + 2 * t.m) fun ℓ _ => relative f U ℓ i) (fun f _ => .bot fun ℓ _ => (sp ℓ).bot f i)
        (fun f c V' V W hf t => triple sp hf t i) (fun f Y j _ π W hf s e m => ?_) f hf s).mono fun _ h _ => h
      exact ((opens sp pd dev Y j).2 i).sq fun ℓ _ => e ▸ (sp ℓ).inj f Y.d π W i hf s m
    · exact (h.bd i).mono fun _ _ s' => absurd s' s
  choose L q b using h.bd
  choose L' q' b' using h'
  obtain ⟨C, -, e⟩ := h.eul
  exact ⟨L, L', C, fun i t ht => (q i t ht).imp_right (.imp_right (.imp_right (.imp_right (· ∘ hp)))), q', fun ℓ _ =>
    ⟨fun i => ⟨(b i ℓ).2, (b' i ℓ).2⟩, fun g => e ℓ _ g (Nat.lt_succ_self _)⟩⟩

end MainClauses.ArithmeticGeometry.FiniteType
