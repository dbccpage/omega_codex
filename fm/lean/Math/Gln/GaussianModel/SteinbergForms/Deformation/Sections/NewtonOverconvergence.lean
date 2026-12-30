import Mathlib

namespace SteinbergForms.Deform.Sections
open Submodule MvPolynomial Algebra

variable {R O O' : Type} [CommRing R] [CommRing O] [CommRing O'] [Algebra R O] [Algebra R O'] {π c : R} {S S' U U' : Submodule R O}

def multiples (c : R) : Submodule R O := LinearMap.range (c • LinearMap.id)

theorem mem_multiples {x : O} : x ∈ multiples c ↔ ∃ y, c • y = x := .rfl

theorem mem_sup_multiples {x : O} : x ∈ S ⊔ multiples c ↔ ∃ y, x - c • y ∈ S :=
  mem_sup.trans ⟨fun ⟨a, h, _, ⟨y, e⟩, f⟩ => ⟨y, by simpa [← f, ← e]⟩, fun ⟨y, h⟩ => ⟨_, h, _, ⟨y, rfl⟩, by simp⟩⟩

@[simp] theorem multiples_one : (multiples (1 : R) : Submodule R O) = ⊤ := by simp [multiples]

@[simp] theorem multiples_zero : (multiples (0 : R) : Submodule R O) = ⊥ := by simp [multiples]

theorem multiples_le (h : π ∣ c) : (multiples c : Submodule R O) ≤ multiples π := by
  obtain ⟨d, rfl⟩ := h
  rintro _ ⟨y, rfl⟩; exact ⟨d • y, (mul_smul π d y).symm⟩

theorem mul_multiples (S : Submodule R O) (h : U ≤ multiples c) : S * U ≤ multiples c :=
  mul_le.2 fun x _ _ m => let ⟨y, e⟩ := h m; ⟨x * y, by simp [← e]⟩

theorem mul_le_mod (a : S ≤ S' ⊔ multiples c) (b : U ≤ U' ⊔ multiples c) : S * U ≤ S' * U' ⊔ multiples c := by
  grw [b, Submodule.mul_sup, mul_multiples S le_rfl, a, Submodule.sup_mul, mul_comm (multiples c), mul_multiples U' le_rfl]
  simp

theorem mul_le_gain (a : S ≤ S' ⊔ multiples c) (b : U ≤ multiples π) : S * U ≤ S' * U ⊔ multiples (c * π) := by
  grw [a, Submodule.sup_mul]
  refine sup_le_sup_left (mul_le.2 ?_) _
  rintro _ ⟨x, rfl⟩ _ m
  obtain ⟨y, rfl⟩ := b m
  exact ⟨x * y, by simp [smul_smul, mul_comm]⟩

theorem pow_le_mod (a : S ≤ S' ⊔ multiples c) (n : ℕ) : S ^ n ≤ S' ^ n ⊔ multiples c := by
  induction n with
  | zero => exact le_sup_left
  | succ n h => exact mul_le_mod h a

theorem adjoin_le_mod {A : Subalgebra R O} (h : S ≤ A.toSubmodule ⊔ multiples c) : (adjoin R (S : Set O)).toSubmodule ≤ A.toSubmodule ⊔ multiples c := by
  intro x m
  induction m using adjoin_induction with
  | mem x m => exact h m
  | algebraMap r => exact mem_sup_left (A.algebraMap_mem r)
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact A.isIdempotentElem_toSubmodule.eq ▸ mul_le_mod le_rfl le_rfl (mul_mem_mul a b)

theorem adjoin_le_one_sup (S : Submodule R O) : (adjoin R (S : Set O)).toSubmodule ≤ 1 ⊔ (adjoin R (S : Set O)).toSubmodule * S := by
  intro x m
  induction m using adjoin_induction with
  | mem x m => exact mem_sup_right (one_mul x ▸ mul_mem_mul (Subalgebra.one_mem _) m)
  | algebraMap r => exact mem_sup_left (Submodule.algebraMap_mem r)
  | add _ _ _ _ a b => exact add_mem a b
  | mul x y m _ a b =>
    obtain ⟨u, o, v, i, rfl⟩ := mem_sup.1 b
    obtain ⟨r, rfl⟩ := mem_one.1 o
    rw [mul_add, mul_comm x, ← Algebra.smul_def]
    refine add_mem (smul_mem _ _ a) (mem_sup_right ?_)
    rw [← (Subalgebra.isIdempotentElem_toSubmodule _).eq, mul_assoc]; exact mul_mem_mul m i

theorem adjoin_le_pow {E V : Submodule R O} (o : 1 ≤ V) (s : E ≤ multiples π)
    (h : E ≤ (R ∙ π • (1 : O)) * V ⊔ V * (adjoin R (E : Set O)).toSubmodule * E * E) (D : ℕ) :
    (adjoin R (E : Set O)).toSubmodule ≤ (V * V) ^ D ⊔ multiples (π ^ D) := by
  set p : Submodule R O := R ∙ π • (1 : O)
  have p1 : p ≤ 1 := (span_singleton_le_iff_mem ..).2 (smul_mem _ _ (one_le.1 le_rfl))
  have pm : p ≤ multiples π := (span_singleton_le_iff_mem ..).2 ⟨1, rfl⟩
  let A := adjoin R (V * V * p : Submodule R O).carrier
  have g : V * V * p ≤ A.toSubmodule := fun _ m => subset_adjoin m
  have i := A.isIdempotentElem_toSubmodule.eq
  have N : A.toSubmodule * V * p ≤ A.toSubmodule := calc
    _ = A.toSubmodule * (1 * V * p) := by ring
    _ ≤ _ := by grw [o, g, i]
  have k (j : ℕ) : E ≤ A.toSubmodule * V * p ⊔ multiples (π ^ j) := by
    induction j with
    | zero => simp
    | succ j k =>
      refine h.trans (sup_le (le_sup_of_le_left ?_) ((mul_le_gain (mul_le_mod (mul_le_mod le_sup_left (adjoin_le_mod (A := A)
        (k.trans (sup_le_sup_right N _)))) k) s).trans (sup_le ?_ (by simp [pow_succ]))))
      · rw [mul_assoc, mul_comm p]; exact le_mul_of_one_le_left' (one_le.2 A.one_mem)
      rw [mul_comm _ E, pow_succ]
      refine (mul_le_gain k (mul_multiples _ (mul_multiples _ pm))).trans (sup_le_sup_right ?_ _)
      calc _ = A.toSubmodule * A.toSubmodule * A.toSubmodule * (V * V * p) * V * p := by ring
        _ ≤ _ := by grw [g, i, i, i]
  refine (adjoin_le_mod ((k D).trans (sup_le_sup_right N _))).trans (sup_le ?_ le_sup_right)
  induction D with
  | zero => simp
  | succ D k =>
    refine (adjoin_le_one_sup _).trans (sup_le (le_sup_of_le_left (one_le_pow_of_one_le' (one_le_mul o o) _)) ?_)
    refine (mul_le_gain k (mul_multiples _ pm)).trans ?_
    grw [p1, mul_one, ← pow_succ, ← pow_succ]

def Simple (S : Subalgebra R O) (x : O) : Prop := ∃ (κ : Type) (z : Option κ → O) (P : MvPolynomial (Option κ) R),
  z none = x ∧ (∀ k, z (some k) ∈ S) ∧ aeval z P ∈ S ∧ IsUnit (aeval z (pderiv none P))

def Rigid (π : R) (y w : Set O) : Prop :=
  ∀ S : Subalgebra R O, y ⊆ S → (∀ x ∈ adjoin R w, π • x ∈ S) → (∀ x ∈ w, Simple S x → x ∈ S) → w ⊆ S

def Unramified (π : R) (y : Set O) (C : Subalgebra R O) : Prop := ∀ x ∈ C, ∃ w : Set O, w.Finite ∧ w ⊆ C ∧ x ∈ w ∧ Rigid π y w

variable {y w : Set O}

theorem Rigid.iUnion {κ : Type} {w : κ → Set O} (h : ∀ k, Rigid π y (w k)) : Rigid π y (⋃ k, w k) := fun S a b c =>
  Set.iUnion_subset fun k => h k S a (fun x m => b x (adjoin_mono (Set.subset_iUnion w k) m)) fun x m => c x (Set.subset_iUnion w k m)

theorem Rigid.insert (h : Rigid π y w) {f x : O} (u : IsUnit f) (m : f ∈ adjoin R w) (n : f * x ∈ adjoin R w) : Rigid π y (insert x w) := fun S a b c => by
  have := h S a (fun x m => b x (adjoin_mono (Set.subset_insert ..) m)) fun x m => c x (.inr m)
  exact Set.insert_subset (c x (.inl rfl) ⟨Unit, (·.elim x fun _ => f), X (some ()) * X none, rfl, fun _ => adjoin_le this m,
    by simpa using adjoin_le this n, by simpa⟩) this

theorem Unramified.eq_zero {C : Subalgebra R O} (h : Unramified π y C) (e : O →ₐ[R] O') (d : O →ₗ[R] O') (l : ∀ a b, d (a * b) = e a * d b + e b * d a)
    (p : algebraMap R O' π = 0) (z : ∀ x ∈ y, d x = 0) {x} (m : x ∈ C) : d x = 0 := by
  obtain ⟨w, -, -, m, r⟩ := h x m
  have o : d 1 = 0 := by simpa using l 1 1
  refine r (d.ker.toSubalgebra o (by simp +contextual [l])) z (fun x _ => show d _ = 0 by rw [map_smul, Algebra.smul_def, p, zero_mul]) ?_ m
  rintro _ - ⟨κ, z, P, rfl, s, a, u⟩
  have (P : MvPolynomial (Option κ) R) : d (aeval z P) = e (aeval z (pderiv none P)) * d (z none) := by
    induction P using MvPolynomial.induction_on with
    | C r => simp [Algebra.algebraMap_eq_smul_one, o]
    | add P Q a b => simp only [map_add, a, b, add_mul]
    | mul_X P k a =>
      rw [map_mul, l, a, aeval_X, pderiv_mul]
      obtain _ | k := k
      · simp only [pderiv_X_self, map_add, map_mul, map_one, aeval_X]; ring
      · simp only [show d (z (some k)) = 0 from s k, pderiv_X_of_ne (Option.some_ne_none k), map_add, map_mul, map_zero, aeval_X]; ring
  exact (u.map e).mul_right_eq_zero.1 ((this P).symm.trans a)

structure Local (π : R) (B : Subalgebra R O) : Prop where
  unit {x : O} (y : O) : IsUnit x → IsUnit (x - π • y)
  div {x : O} : π • x ∈ B → x ∈ B
  inv {x y : O} : x ∈ B → x * y = 1 → y ∈ B

theorem Rigid.mem_sup (h : Rigid π y w) {B : Subalgebra R O'} (l : Local π B) (ψ : O →ₐ[R] O') (hy : ∀ x ∈ y, ψ x ∈ B) {E : Submodule R O'}
    (s : E ≤ multiples π) (p : π • 1 ∈ E) (hw : ∀ x ∈ w, ∃ b ∈ B, ψ x - b ∈ E) {x} (m : x ∈ w) :
    ψ x ∈ B.toSubmodule ⊔ B.toSubmodule * (adjoin R (E : Set O')).toSubmodule * E * E := by
  let K := B ⊔ adjoin R (E : Set O')
  have k : K.toSubmodule ≤ B.toSubmodule ⊔ K.toSubmodule * E := by
    rw [← Subalgebra.mul_toSubmodule]
    exact (mul_le_mul_right (adjoin_le_one_sup E) _).trans (by rw [Submodule.mul_sup, mul_one, mul_assoc])
  rw [Subalgebra.mul_toSubmodule]
  set T := B.toSubmodule ⊔ K.toSubmodule * E * E
  have bk : B.toSubmodule ≤ K.toSubmodule := fun _ m => Algebra.mem_sup_left m
  have ek : E ≤ K.toSubmodule := fun _ m => Algebra.mem_sup_right (subset_adjoin m)
  have i := K.isIdempotentElem_toSubmodule.eq
  have tk : T ≤ K.toSubmodule := sup_le bk (by grw [ek, i, i])
  have kt {U} (u : U ≤ K.toSubmodule) : U * (K.toSubmodule * E * E) ≤ T := le_sup_of_le_right (by grw [u, ← mul_assoc, ← mul_assoc, i])
  have tt : T * T ≤ T := (Submodule.mul_sup ..).trans_le <| sup_le ((mul_comm ..).trans_le <| (Submodule.mul_sup ..).trans_le <|
    sup_le (B.isIdempotentElem_toSubmodule.eq.trans_le le_sup_left) (kt bk)) (kt tk)
  let S := T.toSubalgebra (Submodule.mem_sup_left B.one_mem) fun _ _ a b => tt (mul_mem_mul a b)
  have bs {x} (m : x ∈ B) : x ∈ S := Submodule.mem_sup_left m
  have es {i e} (a : i ∈ K.toSubmodule * E) (b : e ∈ E) : i * e ∈ S := Submodule.mem_sup_right (mul_mem_mul a b)
  have wk : adjoin R w ≤ K.comap ψ := adjoin_le fun x m => let ⟨b, m, e⟩ := hw x m; by simpa using K.add_mem (ek e) (bk m)
  refine h (S.comap ψ) (fun x m => bs (hy x m)) (fun x m => ?_) ?_ m
  · obtain ⟨b, m, i, n, e⟩ := Submodule.mem_sup.1 (k (wk m))
    simpa [← show _ = ψ x from e] using S.add_mem (bs (B.smul_mem m π)) (es n p)
  rintro _ m ⟨κ, z, P, rfl, t, a, u⟩
  obtain ⟨b, hb, e⟩ := hw _ m
  have zk : ψ (z none) ∈ K := wk (subset_adjoin m)
  have (P : MvPolynomial (Option κ) R) : ψ (aeval z (pderiv none P)) ∈ K ∧ ψ (aeval z P) - ψ (aeval z (pderiv none P)) * (ψ (z none) - b) ∈ S := by
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add P Q a b => simp only [map_add]; exact ⟨add_mem a.1 b.1, by convert add_mem a.2 b.2 using 1; ring⟩
    | mul_X P j a =>
      obtain _ | j := j
      · simp only [pderiv_mul, pderiv_X_self, map_add, map_mul, mul_one, aeval_X]
        refine ⟨add_mem (mul_mem a.1 zk) ?_, ?_⟩
        · convert K.add_mem (tk a.2) (K.mul_mem a.1 (ek e)) using 1; ring
        · convert S.sub_mem (S.mul_mem a.2 (bs hb)) (es (mul_mem_mul a.1 e) e) using 1; ring
      · simp only [pderiv_mul, pderiv_X_of_ne (Option.some_ne_none j), mul_zero, add_zero, map_mul, aeval_X]
        exact ⟨K.mul_mem a.1 (tk (t j)), by convert S.mul_mem a.2 (show ψ _ ∈ S from t j) using 1; ring⟩
  obtain ⟨d, m, i, n, f⟩ := Submodule.mem_sup.1 (k (this P).1)
  obtain ⟨j, g⟩ := mem_multiples.1 (mul_multiples _ s n)
  have v := l.unit j (u.map ψ)
  rw [← f, g, add_sub_cancel_right] at v
  obtain ⟨d', v⟩ := v.exists_right_inv
  change ψ _ ∈ S
  convert S.add_mem (bs hb) (S.mul_mem (bs (l.inv m v)) (S.sub_mem (S.sub_mem (show ψ _ ∈ S from a) (this P).2) (es n e))) using 1
  rw [← f]; linear_combination (b - ψ (z none)) * v

theorem Unramified.pow_le {C : Subalgebra R O} (h : Unramified π y C) {B : Subalgebra R O'} (l : Local π B) (ψ : O →ₐ[R] O') (hy : ∀ x ∈ y, ψ x ∈ B)
    (hc : ∀ x ∈ C, ψ x ∈ B.toSubmodule ⊔ multiples π) {W : Submodule R O} (fg : W.FG) (wc : W ≤ C.toSubmodule) {W' : Submodule R O'}
    (o : 1 ≤ W') (wb : W' ≤ B.toSubmodule) (le : W.map ψ.toLinearMap ≤ W' ⊔ multiples π) :
    ∃ V : Submodule R O', V.FG ∧ V ≤ B.toSubmodule ∧ ∀ n D : ℕ, W.map ψ.toLinearMap ^ n ≤ W' ^ n * V ^ D ⊔ multiples (π ^ D) := by
  obtain ⟨t, rfl⟩ := fg
  choose w f c m r using fun x : t => h x (wc (subset_span x.2))
  have (x) (m : x ∈ C) : ∃ e, ψ x - π • e ∈ B ∧ (x ∈ t → ψ x - π • e ∈ W') := by
    by_cases n : x ∈ t
    · exact (mem_sup_multiples.1 (le ⟨x, subset_span n, rfl⟩)).imp fun e m => ⟨wb m, fun _ => m⟩
    · exact (mem_sup_multiples.1 (hc x m)).imp fun e m => ⟨m, n.elim⟩
  choose! e eb ew using this
  let E := span R (insert (π • 1) ((π • e ·) '' ⋃ x, w x))
  have s : E ≤ multiples π := span_le.2 (by rintro _ (rfl | ⟨x, -, rfl⟩) <;> exact ⟨_, rfl⟩)
  have eE (x) (m : x ∈ ⋃ x, w x) : π • e x ∈ E := subset_span (.inr ⟨x, m, rfl⟩)
  set A := (adjoin R (E : Set O')).toSubmodule
  have a : E ≤ B.toSubmodule ⊔ B.toSubmodule * A * E * E := span_le.2 <| by
    rintro _ (rfl | ⟨x, n, rfl⟩)
    · exact Submodule.mem_sup_left (B.smul_mem B.one_mem _)
    simpa using sub_mem ((Rigid.iUnion r).mem_sup l ψ hy s (subset_span (.inl rfl))
      (fun x n => ⟨_, eb x (Set.iUnion_subset c n), by simpa using eE x n⟩) n) (Submodule.mem_sup_left (eb x (Set.iUnion_subset c n)))
  have b : E ≤ B.toSubmodule * ((R ∙ π • (1 : O')) ⊔ A * E * E) := fun x m => by
    obtain ⟨b, n, i, j, rfl⟩ := Submodule.mem_sup.1 (a m)
    obtain ⟨b, rfl⟩ := mem_multiples.1 ((add_mem_cancel_right (mul_multiples _ s j)).1 (s m))
    rw [Submodule.mul_sup, ← mul_assoc, ← mul_assoc]
    exact add_mem_sup (by simpa using mul_mem_mul (M := B.toSubmodule) (l.div n) (mem_span_singleton_self (π • (1 : O')))) j
  obtain ⟨V, g, vb, v⟩ : ∃ V : Submodule R O', V.FG ∧ V ≤ B.toSubmodule ∧ E ≤ V * ((R ∙ π • (1 : O')) ⊔ A * E * E) := by
    obtain ⟨u, k⟩ := IsCompactElement.exists_finset_of_le_iSup ((fg_iff_compact E).1 (fg_span (((Set.finite_iUnion f).image _).insert _)))
      (fun x : B => (R ∙ x.1) * ((R ∙ π • (1 : O')) ⊔ A * E * E))
      (b.trans (mul_le.2 fun x m y n => mem_iSup_of_mem ⟨x, m⟩ (mul_mem_mul (mem_span_singleton_self _) n)))
    exact ⟨span R (Subtype.val '' (u : Set B)), fg_span (Set.toFinite _), span_le.2 (by rintro _ ⟨x, -, rfl⟩; exact x.2),
      k.trans (iSup₂_le fun x m => mul_le_mul_left (span_mono (by simpa)) _)⟩
  have ob : 1 ⊔ V ≤ B.toSubmodule := sup_le (one_le.2 B.one_mem) vb
  have og : (1 ⊔ V).FG := .sup (one_eq_span (R := R) (A := O') ▸ fg_span_singleton _) g
  refine ⟨(1 ⊔ V) * (1 ⊔ V), og.mul og, (mul_le_mul' ob ob).trans B.isIdempotentElem_toSubmodule.le, fun n D => ?_⟩
  have k := adjoin_le_pow (V := 1 ⊔ V) le_sup_left s
    ((v.trans (mul_le_mul_left (le_sup_right (a := 1)) _)).trans (by rw [Submodule.mul_sup, mul_comm (1 ⊔ V), ← mul_assoc, ← mul_assoc])) D
  have oa : 1 ≤ A := one_le.2 (Subalgebra.one_mem _)
  have : (span R (t : Set O)).map ψ.toLinearMap ≤ W' * A := (map_span_le ..).2 fun x n => by
    have i := Set.mem_iUnion_of_mem _ (m ⟨x, n⟩)
    simpa using add_mem (le_mul_of_one_le_right' oa (ew x (wc (subset_span n)) n)) (le_mul_of_one_le_left' (a := A) o (subset_adjoin (eE x i)))
  refine le_trans ?_ (mul_le_mod le_sup_left k)
  grw [this, mul_pow]
  obtain _ | n := n
  · exact mul_le_mul_right oa _
  · rw [(Subalgebra.isIdempotentElem_toSubmodule _).pow_succ_eq]

end SteinbergForms.Deform.Sections
