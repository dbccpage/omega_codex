import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.DiagramCubes
import Mathlib.Combinatorics.Pigeonhole

noncomputable section
namespace RamanujanBound.Average.Link
open CategoryTheory Limits Function

variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} {Γ : Type} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ] {K : Type} [Field K]
  {C D E : LenCat K} {S : Shape Γ} {s n k : ℕ} {ε : Fin s → ℝ} {R : Fin s → ℕ} {Z : (Fin s → Fin n) → Diagram 𝒞 C S} {t : Fin s → Fin n}

variable (D k ε R Z t) in
def HasCube : Prop := ∃ (χ : Fin s → ℕ → Bool) (Q : Cube D k ε Z), ∀ c a, (Q.F c).w a ≠ 0 → ∀ i : Fin s,
  (i < k → a i < R i ∧ χ i (a i) = c i) ∧ (k ≤ i → a i = t i)

theorem HasCube.map {Y : Type} [Fintype Y] (M : Avg Y D E) : HasCube D k ε R Z t → HasCube E k ε R Z t :=
  fun ⟨χ, Q, h⟩ => ⟨χ, .mean M fun _ => Q, fun c a w => (Avg.support_bind w).elim fun _ z => h c a z.2⟩

variable (𝒞 S) {p : ℕ} (F : Fld p) [IsHard F.L] [𝒞.FiniteEntropy Γ]

variable (s) in
theorem exists_line (m : ℕ) {η : ℝ} (pos : 0 < η) : ∃ r : ℕ, ∀ {K : Type} [Field K] {C D : LenCat K} {n : ℕ}
    {Z : (Fin s → Fin n) → Diagram 𝒞 C S} {ε : Fin s → ℝ} {R : Fin s → ℕ} {k : Fin s}, ε k = η → R k = r → R k ≤ n → (∀ l < k, R l ≤ m) → D.Over F →
    (∀ t, HasCube D k ε R Z t) → ∀ t, ∃ E : LenCat K, E.Over F ∧ HasCube E (k + 1) ε R Z t ∧ ∀ k t, HasCube D k ε R Z t → HasCube E k ε R Z t := by
  classical
  obtain ⟨r, step⟩ := exists_step 𝒞 (Fin s → Fin (m + 1)) S s F pos
  refine ⟨Fintype.card (Fin s → Fin m → Bool) * r, fun {K} _ C D n Z ε R k εk Rk le bdd ov h t => ?_⟩
  choose χ Q h using fun x : Fin (R k) => h (update t k (x.castLE le))
  obtain ⟨τ, many⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (fun x i (y : Fin m) => χ x i y) (n := r) (by rw [← Rk, Fintype.card_fin])
  obtain ⟨E, M, P, ov, disj, e⟩ := step (Y := {x // (fun i (y : Fin m) => χ x i y) = τ}) εk ov (by rwa [Fintype.card_subtype]) (Q ·.1)
    (fun a i => ⟨min (a i) m, by omega⟩) (fun b i => if z : i < k ∧ b i < n then ⟨b i, z.2⟩ else t i) fun y c a w i z => by
      obtain l | l := z.lt_or_gt
      · simp [l, ((h y c a w i).1 l).1.le.trans (bdd i l)]
      · simp [l.not_gt, (h y c a w i).2 l.le, z]
  refine ⟨E, ov, ⟨fun i x => if i = k then decide (∃ y, (M true).w y ≠ 0 ∧ y.1.1 = x) else if z : x < m then τ i ⟨x, z⟩ else false, P,
    fun c a w i => ?_⟩, fun _ _ => .map (M true)⟩
  obtain ⟨y, wy, w⟩ := Avg.support_bind (e c ▸ w)
  obtain ⟨early, late⟩ := h y _ a w i
  refine ⟨fun l => ?_, fun l => (late (by omega)).trans (update_of_ne (by omega) ..)⟩
  obtain rfl | l := (show i ≤ k from Nat.le_of_lt_succ l).eq_or_lt
  · simp only [late le_rfl, update_self, Fin.val_castLE, Fin.is_lt, ite_true, true_and, Fin.val_inj, Subtype.coe_inj, exists_eq_right]
    cases z : c i <;> rw [z] at wy
    exacts [decide_eq_false (not_not.2 ((disj y).resolve_right wy)), decide_eq_true wy]
  · obtain ⟨b, sign⟩ := early l
    exact ⟨b, by simpa [l.ne, b.trans_le (bdd i l), ← congrFun₂ y.2] using sign⟩

theorem exists_in_turn (f : Fin s → (Fin s → ℕ) → ℕ) (dep : ∀ i R R', (∀ l < i, R l = R' l) → f i R = f i R') : ∃ R : Fin s → ℕ, ∀ i, R i = f i R := by
  suffices ∀ k : ℕ, ∃ R : Fin s → ℕ, ∀ i : Fin s, i < k → R i = f i R from (this s).imp fun _ h i => h i i.2
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih => obtain ⟨R, h⟩ := ih; exact ⟨(f · R), fun i _ => dep _ _ _ fun l _ => h l (by omega)⟩

theorem exists_cube (η : Fin s → (Fin s → ℕ) → ℝ) (pos : ∀ i R, 0 < η i R) (dep : ∀ i R R', (∀ l < i, R l = R' l) → η i R = η i R') :
    ∃ (R : Fin s → ℕ) (n : ℕ), ∀ {K : Type} [Field K] {C : LenCat K}, C.Over F → ∀ Z : (Fin s → Fin n) → Diagram 𝒞 C S,
    ∃ (D : LenCat K) (Q : Cube D s (η · R) Z) (A : Fin s → Bool → Finset (Fin n)), D.Over F ∧ (∀ i, Disjoint (A i true) (A i false)) ∧
      (∀ i σ, (A i σ).card ≤ R i) ∧ ∀ c a, (Q.F c).w a ≠ 0 → ∀ i, a i ∈ A i (c i) := by
  choose r line using fun m (η : {x : ℝ // 0 < x}) => exists_line 𝒞 S s F m η.2
  obtain ⟨R, hR⟩ := exists_in_turn (fun i R => r ((Finset.Iio i).sup R) ⟨η i R, pos i R⟩) fun i R R' h =>
    congrArg₂ r (Finset.sup_congr rfl fun l m => h l (Finset.mem_Iio.1 m)) (Subtype.ext (dep i R R' h))
  obtain ⟨n, le⟩ := Finite.exists_le R
  refine ⟨R, n + 1, fun {K} _ C ov Z => ?_⟩
  have all (k) (l : k ≤ s) : ∃ D : LenCat K, D.Over F ∧ ∀ t, HasCube D k (η · R) R Z t := by
    induction k with
    | zero => exact ⟨C, ov, fun t => ⟨default, .point t, fun c a w i => by simp [show a = t by simpa [Cube.point, Avg.dirac] using w]⟩⟩
    | succ k ih =>
      suffices ∀ T : Finset _, ∃ D : LenCat K, D.Over F ∧ (∀ t, HasCube D k (η · R) R Z t) ∧ ∀ t ∈ T, HasCube D (k + 1) (η · R) R Z t from
        (this .univ).imp fun D h => ⟨h.1, fun t => h.2.2 t (Finset.mem_univ t)⟩
      intro T
      induction T using Finset.induction with
      | empty => exact (ih (by omega)).imp fun D h => ⟨h.1, h.2, by simp⟩
      | insert t T _ ih =>
        obtain ⟨D, ov, old, new⟩ := ih
        obtain ⟨E, ov, h, map⟩ := line _ _ (ε := (η · R)) (k := ⟨k, l⟩) (by rfl) (hR ⟨k, l⟩) ((le _).trans n.le_succ)
          (fun _ m => Finset.le_sup (Finset.mem_Iio.2 m)) ov old t
        exact ⟨E, ov, fun t => map _ t (old t), (Finset.forall_mem_insert ..).2 ⟨h, fun t m => map _ t (new t m)⟩⟩
  obtain ⟨D, ov, h⟩ := all s le_rfl
  obtain ⟨χ, Q, h⟩ := h 0
  refine ⟨D, Q, fun i σ => {x | x < R i ∧ χ i x = σ}, ov, fun i => by simp +contextual [Finset.disjoint_left], fun i σ => ?_,
    fun c a w i => by simpa using (h c a w i).1 i.2⟩
  exact (Finset.card_le_card_of_injOn (t := .range (R i)) Fin.val (fun x => by simp +contextual) Fin.val_injective.injOn).trans (by simp)

end RamanujanBound.Average.Link
