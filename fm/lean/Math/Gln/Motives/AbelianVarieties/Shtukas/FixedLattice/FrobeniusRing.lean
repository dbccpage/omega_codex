import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.IdempotentRank
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.OrdinaryCriteria

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Speed
open Polynomial Filter Module TensorProduct

variable {I : Index} {q : I → ℕ}

structure Pair {A : Type} [Ring A] (q : I → ℕ) (x y σ : I → A) : Prop where
  mul (i) : x i * y i = q i
  comm (i) : Commute (x i) (y i)
  sep (i) : ∃ p : ℤ[X], (p.map (Int.castRingHom ℚ)).Separable ∧ aeval (x i) p = 0
  int : ∃ p : (Zm I)[X], p.Monic ∧ ∀ i, aeval (x i + y i) (p.map (Zm.ev i)) = 0
  poly : ∃ p : (Zm I)[X], ∀ i, σ i = aeval (x i + y i) (p.map (Zm.ev i))
  inv : ∃ w : Zm I, ∀ i, (x i + y i) * σ i = (1 + q i * w.1 i : ℤ)

namespace Pair
variable {A E : Type} [Ring A] [Ring E] {x y σ : I → A} (h : Pair q x y σ) {f : A → E}
include h

theorem left (i) : Commute (x i) (σ i) := h.poly.choose_spec i ▸ commute_aeval (.add_right rfl (h.comm i)) _
theorem right (i) : Commute (y i) (σ i) := h.poly.choose_spec i ▸ commute_aeval (.add_right (h.comm i).symm rfl) _

theorem map (a : IsAct f) : Pair q (fun i => f (x i)) (fun i => f (y i)) fun i => f (σ i) where
  mul i := by rw [← a.mul (h.comm i), h.mul, a.nat]
  comm i := a.commute (h.comm i)
  sep i := (h.sep i).imp fun p e => ⟨e.1, by rw [← a.aeval, e.2, a.zero]⟩
  int := h.int.imp fun p e => ⟨e.1, fun i => by rw [← a.add, ← a.aeval, e.2, a.zero]⟩
  poly := h.poly.imp fun p e i => by rw [e, a.aeval, a.add]
  inv := h.inv.imp fun w e i => by rw [← a.add, ← a.mul ((h.left i).add_left (h.right i)), e, a.int]

end Pair

variable {R : Type} [CommRing R]

theorem exists_pair {O : Type} [Ring O] [Algebra R O] {F F' : I → O} {C t : ℕ} (h : ∀ i, Ordinary R C (q i) (F i) (F' i) t)
    (m : I.Moderate fun i => q i) : ∃ σ, Pair q F F' σ ∧ ∀ i, ∃ n : ℤ, n ≡ t [ZMOD q i] ∧
      biTrace R (F i * σ i) (F' i * σ i) = n ∧ biTrace R (F' i * σ i) (F i * σ i) = n := by
  choose p mon dg co nd z n hn a b using fun i => (h i).poly
  have mc (k) : I.Moderate fun i => (p i).coeff k := (m.pow C).of_le (.of_forall fun i => by exact_mod_cast co i k)
  have q1 (i) : (1 : ℤ) ≤ q i := by exact_mod_cast (h i).prime.one_le
  have this (i) : ∃ c w : ℤ, |c| ≤ q i ∧ c * -(p i).coeff 0 = 1 + q i * w := by
    obtain ⟨w, c, e⟩ := ((Nat.prime_iff_prime_int.1 (h i).prime).coprime_iff_not_dvd.2 (nd i)).neg_right
    have := q1 i
    refine ⟨c % q i, c / q i * (p i).coeff 0 - w, ?_, by rw [Int.emod_def]; linear_combination e⟩
    rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]; exact (Int.emod_lt_of_pos _ this).le
  choose c w hc e using this
  have mc' : I.Moderate fun i => c i := m.of_le (.of_forall fun i => by exact_mod_cast hc i)
  have mw : w ∈ Zm I := ((mc'.mul (mc 0).neg).sub (.const 1)).abs.of_le (.of_forall fun i => by
    norm_cast
    rw [e, add_sub_cancel_left, abs_mul, Nat.abs_cast]; exact le_mul_of_one_le_left (abs_nonneg _) (q1 i))
  obtain ⟨P, hP⟩ := exists_lift (p := fun i => c i • (p i).divX) (n := C)
    (fun i => (natDegree_smul_le _ _).trans (natDegree_divX_le.trans (dg i))) fun k => by
      simpa [coeff_divX] using mc'.mul (mc (k + 1))
  refine ⟨fun i => c i • aeval (F i + F' i) (p i).divX, ⟨fun i => (h i).mul, fun i => (h i).mul.trans (h i).mul'.symm,
    fun i => (h i).semisimple, ?_, ⟨P, fun i => by rw [hP, map_zsmul]⟩, ⟨w, mw⟩, fun i => ?_⟩, fun i => ⟨c i ^ 2 * n i, ?_, ?_⟩⟩
  · exact (isIntegral_of (x := F + F') (fun i => ⟨mon i, dg i, z i⟩) mc).imp fun P e =>
      ⟨e.1, fun i => (aeval_apply (F + F') P i).symm.trans (congrFun e.2 i)⟩
  · rw [mul_smul_comm, mul_divX (z i), ← e]; simp
  · refine ((hn i).mul_left _).trans (Int.modEq_of_dvd ⟨t * w i * (c i * (p i).coeff 0 - 1), ?_⟩)
    linear_combination t * (c i * (p i).coeff 0 - 1) * e i
  · simp only [mul_smul_comm, biTrace_zsmul, a, b]; simp

variable [IsDomain R] [CharZero R] {H : Type*} [AddCommGroup H] {a : ℝ}

section
variable {M : Type} [AddCommGroup M] [Module R M] [Free R M] [Module.Finite R M] [Module (I → End R M) H]

theorem Pair.ss {x y σ : I → End R M} (h : Pair q x y σ) (i) (hq : q i ≠ 0) : IsGeometricallySemisimple (x i) ∧ IsGeometricallySemisimple (y i) := by
  obtain ⟨p, s, e⟩ := h.sep i
  have k := IsGeometricallySemisimple.of_separable s e
  obtain ⟨m, hm, g, e : aeval (x i) g = _⟩ := mem_satur (B := (aeval (R := ℤ) (x i)).toRingHom.range) hq (h.mul i)
    ⟨X, aeval_X _⟩ (fun z => s.ne_zero (by simp [z])) e
  have := k.aeval g
  rw [e, IsGeometricallySemisimple, map_zsmul, ← Int.cast_smul_eq_zsmul (FractionAlgebraicClosure₂ R)] at this
  exact ⟨k, (End.IsSemisimple_smul_iff (Int.cast_ne_zero.2 hm)).1 this⟩

theorem exists_family {Z : FilteredSubgroupSystem (I → End R M) H} (h : Z.Arith) (pr : ∀ i, (q i).Prime) (hq : I.HasSize (fun i => q i) a)
    (pos : 0 < a) {x y σ : Fin 4 → I → End R M} (p : ∀ k, Pair q (x k) (y k) (σ k))
    (c : ∀ j k i, Commute (x j i) (x k i) ∧ Commute (x j i) (y k i) ∧ Commute (y j i) (y k i))
    (o : ∀ k, x k ∈ Z.ops ∧ y k ∈ Z.ops)
    (rat : ∀ i (a b c d : ℕ), IsRat (LinearMap.trace R M (x 0 i ^ a * x 1 i ^ b * (x 2 i ^ c * x 3 i ^ d)))) :
    ∃ (S : Type) (_ : CommRing S) (π : S →+* (I → End R M)) (Q : S) (x' y' σ' : Fin 4 → S), Family Z π q Q a ∧
      ∀ k, π (x' k) = x k ∧ π (y' k) = y k ∧ π (σ' k) = σ k ∧ x' k * y' k = Q ∧ Q ∣ (x' k + y' k) * σ' k - 1 := by
  obtain ⟨S, _, _, π, inj, sub, ind⟩ := exists_ring (A := Zm I) {z | ∃ k, z = x k ∨ z = y k} (by
    rintro _ ⟨j, rfl | rfl⟩ _ ⟨k, rfl | rfl⟩ <;> refine funext fun i => ?_
    exacts [(c j k i).1, (c j k i).2.1, (c k j i).2.1.symm, (c j k i).2.2])
  choose x' hx using fun k => sub ⟨k, .inl rfl⟩
  choose y' hy using fun k => sub ⟨k, .inr rfl⟩
  choose P hP using fun k => (p k).poly
  let Q : Zm I := ⟨fun i => q i, by simpa [Zm] using hq.moderate⟩
  have eQ (i) : algebraMap (Zm I) (I → End R M) Q i = q i := (algebraMap_apply Q i).trans (Int.cast_natCast _)
  have xy (k) : x' k * y' k = algebraMap _ S Q := inj (by
    rw [map_mul, hx, hy, π.commutes]; exact funext fun i => ((p k).mul i).trans (eQ i).symm)
  have hσ (k) : π (aeval (x' k + y' k) (P k)) = σ k := by
    rw [← aeval_algHom_apply, map_add, hx, hy]; exact funext fun i => (aeval_apply _ _ i).trans (hP k i).symm
  refine ⟨S, _, π, algebraMap _ S Q, x', y', _, ⟨h, ind _ ?_ ?_ ?_, fun s => IsIntegral.map π ?_, ind _ ?_ ?_ ?_, fun s i => ?_,
    pr, hq, pos, (π.commutes Q).trans (funext eQ)⟩, fun k => ⟨hx k, hy k, hσ k, xy k, ?_⟩⟩
  all_goals try simp only [RingHom.coe_coe]
  · rintro s ⟨k, e | e⟩ <;> rw [e]; exacts [(o k).1, (o k).2]
  · exact fun m => π.commutes m ▸ m.2.imp fun _ => h.sized
  · exact fun _ _ u v => by rw [map_add, map_mul]; exact ⟨add_mem u v, mul_mem u v⟩
  · refine ind _ ?_ (fun _ => isIntegral_algebraMap) (fun _ _ u v => ⟨u.add v, u.mul v⟩) s
    rintro s ⟨k, e⟩
    have : IsIntegral (Zm I) (x' k + y' k) := (isIntegral_algHom_iff π inj).1 <| by
      rw [map_add, hx, hy]; exact (p k).int.imp fun P e => ⟨e.1, funext fun i => (aeval_apply _ P i).trans (e.2 i)⟩
    rw [← hx, ← hy, inj.eq_iff, inj.eq_iff] at e
    rcases e with rfl | rfl
    exacts [isIntegral_of_add (.all _ _) (xy k) this,
      isIntegral_of_add (.all _ _) ((mul_comm _ _).trans (xy k)) (add_comm (x' k) _ ▸ this)]
  · rintro s ⟨k, e | e⟩ i <;> rw [e]; exacts [((p k).ss i (pr i).ne_zero).1, ((p k).ss i (pr i).ne_zero).2]
  · exact fun m i => π.commutes m ▸ .int _
  · intro s t u v
    have c (i) : Commute (π s i) (π t i) := congrFun ((Commute.all s t).map π) i
    rw [map_add, map_mul]; exact ⟨fun i => .add (c i) (u i) (v i), fun i => .mul (c i) (u i) (v i)⟩
  · refine closure_four (x := (x · i)) (fun j k => (c j k i).1) (LinearMap.trace R M).toAddMonoidHom (rat i) ?_
    refine ind (fun s => π s i ∈ satur _) ?_ (fun m => π.commutes m ▸ intCast_mem _ _)
      (fun _ _ u v => by simp only [map_add, map_mul]; exact ⟨add_mem u v, mul_mem u v⟩) s
    rintro s ⟨k, e | e⟩ <;> rw [e]
    · exact le_satur _ (Subring.subset_closure ⟨k, rfl⟩)
    · obtain ⟨g, s, e⟩ := (p k).sep i
      exact mem_satur (pr i).ne_zero ((p k).mul i) (Subring.subset_closure ⟨k, rfl⟩) (fun z => s.ne_zero (by simp [z])) e
  · obtain ⟨w, e⟩ := (p k).inv
    refine ⟨algebraMap _ S w, inj ?_⟩
    rw [map_sub, map_mul, map_mul, map_add, map_one, hx, hy, hσ, π.commutes, π.commutes]
    funext i
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, e, eQ]
    rw [algebraMap_apply]; simp

end

variable {O₁ O₂ : Type} [Ring O₁] [Algebra R O₁] [Ring O₂] [Algebra R O₂]

variable (R) in
def sides (b b' : O₁) (c c' : O₂) : End R (O₁ ⊗[R] O₂) :=
  map (LinearMap.mulLeft R b * LinearMap.mulRight R b') (LinearMap.mulLeft R c * LinearMap.mulRight R c')

@[simp] theorem sides_tmul (b b' x : O₁) (c c' y : O₂) : sides R b b' c c' (x ⊗ₜ y) = (b * (x * b')) ⊗ₜ (c * (y * c')) := rfl

theorem sides_mul (b b' e e' : O₁) (c c' f f' : O₂) :
    sides R b b' c c' * sides R e e' f f' = sides R (b * e) (e' * b') (c * f) (f' * c') := by ext; simp [mul_assoc]

theorem sides_one : sides R (1 : O₁) 1 (1 : O₂) 1 = 1 := by ext; simp

theorem sides_pow (b b' : O₁) (c c' : O₂) (n : ℕ) : sides R b b' c c' ^ n = sides R (b ^ n) (b' ^ n) (c ^ n) (c' ^ n) := by
  induction n with
  | zero => simp [sides_one]
  | succ n ih => rw [pow_succ, ih, sides_mul, ← pow_succ, ← pow_succ, ← pow_succ', ← pow_succ']

variable (R O₁ O₂) in
def speed (t₁ t₂ : ℕ) : ℝ := t₁ * finrank R O₂ + t₂ * finrank R O₁ - 2 * t₁ * t₂

variable [Free R O₁] [Module.Finite R O₁] [Free R O₂] [Module.Finite R O₂]

theorem trace_sides (b b' : O₁) (c c' : O₂) : LinearMap.trace R _ (sides R b b' c c') = biTrace R b b' * biTrace R c c' :=
  LinearMap.trace_tensorProduct' _ _

theorem biTrace_one : biTrace R (1 : O₁) 1 = finrank R O₁ := by
  rw [biTrace, isAct_left.one, isAct_right.one, mul_one, LinearMap.trace_one]

theorem rank_sides [Module (I → End R (O₁ ⊗[R] O₂)) H] {Z : FilteredSubgroupSystem (I → End R (O₁ ⊗[R] O₂)) H} (h : Z.Arith)
    (hq : I.HasSize (fun i => q i) a) (pos : 0 < a) {F F' : I → O₁} {G G' : I → O₂} {C t₁ t₂ : ℕ}
    (h₁ : ∀ i, Ordinary R C (q i) (F i) (F' i) t₁) (h₂ : ∀ i, Ordinary R C (q i) (G i) (G' i) t₂)
    (o₁ : ∀ z, z = F ∨ z = F' → (fun i => sides R (z i) 1 1 1) ∈ Z.ops ∧ (fun i => sides R 1 (z i) 1 1) ∈ Z.ops)
    (o₂ : ∀ z, z = G ∨ z = G' → (fun i => sides R 1 1 (z i) 1) ∈ Z.ops ∧ (fun i => sides R 1 1 1 (z i)) ∈ Z.ops) :
    Z.rank ((fun i => (q i : End R _)) ^ 2) ((2 : ℕ) * a) (fun i => sides R (F i) (F' i) (G i) (G' i)) =
      speed R O₁ O₂ t₁ t₂ * a := by
  obtain ⟨σ, p₁, n₁⟩ := exists_pair h₁ hq.moderate
  obtain ⟨τ, p₂, n₂⟩ := exists_pair h₂ hq.moderate
  let four (u : I → O₁) (v : I → O₂) : Fin 4 → I → End R (O₁ ⊗[R] O₂) :=
    ![fun i => sides R (u i) 1 1 1, fun i => sides R 1 (u i) 1 1, fun i => sides R 1 1 (v i) 1, fun i => sides R 1 1 1 (v i)]
  have cm {u u' v v'} (j k i) (c : Commute (u i) (u' i)) (d : Commute (v i) (v' i)) :
      Commute (four u v j i) (four u' v' k i) := by
    fin_cases j <;> fin_cases k <;> simp [four, commute_iff_eq, sides_mul, c.eq, d.eq]
  obtain ⟨S, _, π, Q, x, y, s, fam, e⟩ := exists_family h (fun i => (h₁ i).prime) hq pos (x := four F G) (y := four F' G')
    (σ := four σ τ) (fun k => by
      fin_cases k
      on_goal 1 => refine p₁.map (f := (sides R · 1 1 1)) ?_
      on_goal 2 => refine p₁.map (f := (sides R 1 · 1 1)) ?_
      on_goal 3 => refine p₂.map (f := (sides R 1 1 · 1)) ?_
      on_goal 4 => refine p₂.map (f := (sides R 1 1 1 ·)) ?_
      all_goals exact ⟨sides_one, fun _ _ => by ext; simp [add_mul, mul_add, add_tmul, tmul_add],
        fun c => by simp [sides_mul, c.eq]⟩)
    (fun j k i => ⟨cm j k i rfl rfl, cm j k i (p₁.comm i) (p₂.comm i), cm j k i rfl rfl⟩)
    (fun k => by
      have u := o₁ F (.inl rfl); have u' := o₁ F' (.inr rfl); have v := o₂ G (.inl rfl); have v' := o₂ G' (.inr rfl)
      fin_cases k; exacts [⟨u.1, u'.1⟩, ⟨u.2, u'.2⟩, ⟨v.1, v'.1⟩, ⟨v.2, v'.2⟩])
    fun i a b c d => by simpa [four, sides_pow, sides_mul, trace_sides] using ((h₁ i).rational a b).mul ((h₂ i).rational c d)
  choose hx hy hs xy u using e
  have c₁ (i) := And.intro (p₁.left i).eq.symm (p₁.right i).eq.symm
  have c₂ (i) := And.intro (p₂.left i).eq.symm (p₂.right i).eq.symm
  have yx (k) := (mul_comm _ _).trans (xy k)
  have u' (k) := add_comm (x k) _ ▸ u k
  have key := fam.rank_four (x := ![x 0, y 1, x 2, y 3]) (y := ![y 0, x 1, y 2, x 3]) (σ := s)
    (fun k => by fin_cases k; exacts [xy 0, yx 1, xy 2, yx 3]) (fun k => by fin_cases k; exacts [u 0, u' 1, u 2, u' 3])
    (n := t₁ * t₂) (n' := (finrank R O₁ - t₁ - t₁) * t₂ + t₁ * (finrank R O₂ - t₂ - t₂))
    (a₁ := x 0 * s 0 * (y 1 * s 1)) (b₁ := y 0 * s 0 * (x 1 * s 1)) (a₂ := x 2 * s 2 * (y 3 * s 3))
    (b₂ := y 2 * s 2 * (x 3 * s 3)) rfl rfl rfl rfl (.of_forall fun i => by
      obtain ⟨n, e, a, -⟩ := n₁ i
      obtain ⟨n', e', a', -⟩ := n₂ i
      exact ⟨_, by simp [hx, hy, hs, four, sides_mul, trace_sides, a, a', c₁, c₂], e.mul e'⟩) (.of_forall fun i => by
      obtain ⟨n, e, a, b⟩ := n₁ i
      obtain ⟨n', e', a', b'⟩ := n₂ i
      refine ⟨_, ?_, (((e.sub_left _).sub e).mul e').add (e.mul ((e'.sub_left _).sub e'))⟩
      simp [hx, hy, hs, four, sub_mul, mul_sub, sides_mul, trace_sides, a, a', b, b', biTrace_one, c₁, c₂])
  rw [map_pow, fam.eq] at key
  convert key using 2
  · funext i; simp [Fin.prod_univ_four, hx, hy, four, sides_mul]
  · rw [speed]; push_cast; ring

end ShtukaTheory.Speed
