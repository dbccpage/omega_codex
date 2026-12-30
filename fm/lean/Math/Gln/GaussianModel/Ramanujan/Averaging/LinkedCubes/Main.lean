import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.DiagramGrid
import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.FaceApproximation

namespace RamanujanBound.Average

open CategoryTheory Limits Link

theorem Link.Avg.presents {K A ι : Type} [Field K] [Fintype A] {C D : LenCat K} (G : Avg A C D) {U V M J : A → C} (d : ∀ a, U a ⟶ V a)
    (q : ∀ a, kernel (d a) ⟶ M a) [∀ a, Epi (q a)] (r : ∀ a, ι → (U a ⟶ J a)) (j : ∀ a, ι → (M a ⟶ J a))
    (h : ∀ a x, q a ≫ j a x = kernel.ι (d a) ≫ r a x) : Presents (G.map d) (fun x => G.map (r · x)) fun x => G.map (j · x) where
  onto := ⟨_, G.map q, by simp [rank_of_epi], _, (G.kernel_iff d _).2 ⟨_, Category.id_comp _⟩, fun x => G.comm (h · x)⟩
  back u z := by
    obtain ⟨k, rfl⟩ := (G.kernel_iff d u).1 z
    exact ⟨k ≫ G.map q, fun x => by simp [G.comm (h · x)]⟩

theorem exists_linked {p : ℕ} (F : Fld p) [IsHard F.L] {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω) {Γ : Type} [Group Γ] [MulAction Γ Ω]
    [𝒞.Invariant Γ] [𝒞.FiniteEntropy Γ] {s : ℕ} (S N : Type) [Finite S] [Finite N] (Δ : Finset Γ) (c : ℝ) (η : Fin s → (Fin s → ℕ) → ℝ)
    (pos : ∀ i R, 0 < η i R) (dep : ∀ i R R', (∀ l < i, R l = R' l) → η i R = η i R') :
    ∃ (R : Fin s → ℕ) (n : ℕ), ∀ {K : Type} [Field K] {C : LenCat K}, C.Over F → ∀ (J : (Fin s → Fin n) → Coloured 𝒞 C)
      (M : S → (Fin s → Fin n) → C) (j : ∀ b a, Fin s → N → (M b a ⟶ (J a).obj)), (∀ a, (J a).density ≤ c) →
      (∀ b a, Defined Δ c (J a) fun x : Fin s × N => j b a x.1 x.2) → (∀ b a i {T : C} (f : T ⟶ M b a), (∀ x, f ≫ j b a i x = 0) → f = 0) →
      ∃ (D : LenCat K) (L : Linked J R D), D.Over F ∧
        ∀ b i, Accurate (fun c i x => (L.mean c).map fun a => j b a i x) L.φ i (η i R) := by
  classical
  have := Fintype.ofFinite N
  let shape : Shape Γ := {
    V := Option (S ⊕ S), X := S ⊕ S × Fin s × N, Δ := insert 1 Δ, one := by simp, c
    src := Sum.elim (fun b => some (.inl b)) fun x => some (.inl x.1), tgt := Sum.elim (fun b => some (.inr b)) fun _ => none }
  obtain ⟨B, pB, hB⟩ : ∃ B : ℝ, 0 < B ∧
    Fintype.card (Corner s × N) + Fintype.card (Corner s) + 2 * Fintype.card (Fin s × Corner s × Corner s × N) = B := ⟨_, by positivity, rfl⟩
  obtain ⟨R, n, h⟩ := exists_cube 𝒞 shape F (fun i R => η i R / B / (3 + Fintype.card (Fin s × N))) (fun i R => by have := pos i R; positivity)
    fun i R R' h => by rw [dep i R R' h]
  refine ⟨R, n, fun {K} _ C ov J M j dJ defined inj => ?_⟩
  choose U V d q dU dV ld epi r lr w using defined
  obtain ⟨D, Q, A, ov, disj, card, mem⟩ := h ov fun a => {
    E := fun v => v.elim (J a) (Sum.elim (U · a) (V · a))
    f := Sum.rec (d · a) fun x => r x.1 a x.2
    dense := fun v => Coloured.density_le_iff.1 (by rcases v with _ | b | b; exacts [dJ a, dU b a, dV b a])
    isLocal := fun x => isLocal_mono (Finset.subset_insert 1 Δ) (by rcases x with b | x; exacts [ld b a, lr x.1 a x.2]) }
  choose G e weight nat using fun c => (Q.F c).exists_mean
  have conj {c d} (f : ∀ a, (J a).obj ⟶ (J a).obj) {φ} (h : (Q.F c).map f ≫ φ = φ ≫ (Q.F d).map f) :
      (G c).map f ≫ (e c _).hom ≫ φ ≫ (e d _).inv = ((e c _).hom ≫ φ ≫ (e d _).inv) ≫ (G d).map f := by
    rw [← cancel_mono (e d _).hom]; simp [nat, reassoc_of% nat, h]
  refine ⟨D, ⟨A, disj, card, G, fun c => weight c ▸ mem c, fun c d => (e c _).hom ≫ Q.φ c d none ≫ (e d _).inv,
    fun c d B => conj _ (Q.coloured c d none B), fun {i _ _} f y z => conj _ (Q.linear i.2 y f z none)⟩, ov, fun b i => ?_⟩
  refine accurate_of_iso (j := fun c i x => (Q.F c).map (j b · i x)) (φ := (Q.φ · · none)) ?_ (e · _) (e · _) fun c _ _ => nat c _
  have nonneg := (div_pos (pos i R) pB).le
  have small : η i R / B / (3 + Fintype.card (Fin s × N)) ≤ η i R / B := div_le_self nonneg (by norm_cast; omega)
  refine Tight.accurate (δ := η i R / B) ⟨fun c => (Q.F c).jointly (fun x a => j b a i x) (inj b · i), fun y => ((Q.near i.2 y).iso none).trans small,
    fun {c c'} y => ?_, fun l w x y z => (Q.square i.2 l w x y z none).trans small⟩ nonneg (by rw [hB, mul_div_cancel₀ _ pB.ne'])
  have m := Q.near i.2 y
  have pr (c) := (Q.F c).presents (d b) (q b) (r b) _ (w b)
  rw [← mul_div_cancel₀ (η i R / B) (b := (3 : ℝ) + Fintype.card (Fin s × N)) (by positivity)]
  exact (pr c).pairs (pr c') (m.iso (some (.inl b))) (m.iso (some (.inr b))) (m.arrow (.inl b)) fun x => m.arrow (.inr (b, x))

end RamanujanBound.Average
