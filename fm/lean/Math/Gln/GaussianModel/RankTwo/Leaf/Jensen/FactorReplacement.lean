import Gln.GaussianModel.RankTwo.Leaf.Jensen.HighPowers

noncomputable section
namespace RankTwoForms.Leaf.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {ι P : Type} [Finite ι] {U : Set Site} {H : ℝ}

theorem exists_subspace {M N : K.Mod ι} (o : core M = ⊥) (u : U.Countable) (l : Lies Uᶜ (M.prod N)) : ∃ X, On Uᶜ X ∧ M ≤ N ⊔ M ⊓ sub X ∧ rk X ≤ gens M N := by
  obtain ⟨X, a, r⟩ : ∃ X, M ≤ N ⊔ M ⊓ sub X ∧ rk X ≤ gens M N := by
    obtain ⟨S, rfl⟩ := exists_image M
    obtain ⟨R, E, i, e⟩ := exists_graphIso_relImage S
    rw [show S.comap .inr = ⊥ by simpa [relImage_bot] using o] at i
    have j := i.hom sub
    have pre : (sub R).relPreimage N ≤ sub E := by simpa using j.symm.relImage_le (X := N)
    obtain ⟨X, a, b, r⟩ := exists_generators (lat E) ((sub R).relPreimage N)
    have g := gens_relImage e N 0
    rw [← relImage_lat_source, i.source] at e
    refine ⟨R.relImage (span X), ?_, ?_⟩
    · rw [← e]; nth_grw 1 [b]; rw [j.relImage_sup pre, j.relImage_relPreimage]
      exact sup_le_sup (by simp) (le_inf (by gcongr) (span_le_iff.1 (by simp)))
    · rw [twist_zero] at g
      grw [i.rk_relImage, inf_le_left, g]; simp [r, gens_lat, pre, i.source, lead]
  obtain ⟨⟨S, s, c, l⟩, T, t, x⟩ := And.intro (Lies.exists_countable l) (exists_lies (sub X))
  obtain ⟨g, f, d⟩ := exists_perm_disjoint c t u (by sites)
  exact ⟨perm g X, On.compl (On.image (lies_sub.1 x) g) d,
    by simpa [Lies.fixed (Lies.summands l).1 f, Lies.fixed (Lies.summands l).2 f, move_sub] using (move g).mono a, by simpa⟩

theorem generators_le_excess {M N : K.Mod ι} {X} (l : M ≤ N ⊔ sub X) (Z) : gens M (N ⊔ sub Z) ≤ exc X Z :=
  le_of_tendsto (tendsto_gens ..) <| eventually_nhdsWithin_of_forall fun t (p : 0 < t) => (div_le_iff₀' p).2 <| by
    simpa [sup_right_comm N (twist t M), len_of_le (le_sup_of_le_left l)] using len_sup_sub_le (L := M) p.le (le_sup_right (a := N)) X Z

variable {Q M M' : K.Mod Unit} {Z : K.Sub Unit}

theorem within_mul (q : Lies U Q) (l : Lies Uᶜ M) (l' : Lies Uᶜ M') (w : M ≲ M') : Q * M ≲ Q * M' := Within.rfl.mul w

theorem share_mul {X A : P → K.Sub Unit} {μ : Weight P} {c ρ B} (x : ∀ z, On B (X z)) (a : ∀ z, On Bᶜ (A z)) (r : ∀ z, exc ⊤ (X z) ≤ ρ) (c0 : 0 ≤ c)
    (h : ∀ Y, On Uᶜ Y → exc (span Q ⊓ Y) Z ≤ c * μ fun z => exc Y (X z ⊔ A z)) (N Y) (o : On (U ∪ B)ᶜ Y) :
    exc (span (Q * N) ⊓ Y) Z ≤ c * ρ * μ fun z => exc Y (A z) := by
  have (z : P) : exc Y (X z ⊔ A z) ≤ ρ * exc Y (A z) := by grw [← r z, ← Maass.excess_inf_sup_of_on_compl₂ (by sites) (x z) (by sites) (a z), top_inf_eq]; simp
  grw [span_mul, inf_le_left (a := span Q), h Y (by sites), μ.mono this]; simp [mul_assoc]

variable (o : core M = ⊥) (H0 : 0 ≤ H) (deep : twist H M ≤ M')
include o H0 deep

theorem len_factor_le {A a b} (u : U.Countable) (q : Lies U Q) (l : Lies Uᶜ (M.prod (M'.prod (sub A)))) (a0 : 0 ≤ a)
    (h : ∀ Y, On Uᶜ Y → exc (span Q ⊓ Y) Z ≤ a * exc Y A + b) : len (Q * M) (Q * M' ⊔ sub Z) ≤ a * len M (M' ⊔ sub A) + H * b := by
  have i := ((antitone_gens M (M' ⊔ sub A)).intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := H)).const_mul a
  rw [len_eq_integral_gens H0 (le_sup_of_le_left deep), len_eq_integral_gens H0 (le_sup_of_le_left (by rw [← mul_twist]; gcongr))]
  refine (intervalIntegral.integral_mono H0 (antitone_gens ..).intervalIntegrable (i.add (intervalIntegrable_const (c := b))) fun s => ?_).trans
    (by simp [intervalIntegral.integral_add i])
  obtain ⟨X, x, le, r⟩ := exists_subspace (M := twist s M) (N := M' ⊔ sub A) (by simpa) u (by sites)
  replace x : On Uᶜ (X ⊔ A) := Class.sup _ x (lies_sub.1 (Lies.summands (Lies.summands l).2).2)
  replace le : twist s M ≤ M' ⊔ sub (X ⊔ A) := by rw [Hom.map_sup]; order
  refine (generators_le_excess ?_ Z).trans ((h (X ⊔ A) (by sites)).trans ?_)
  · rw [← mul_twist, ← mul_sub_eq, ← mul_sup_eq]; gcongr
  · gcongr; exact r.trans' (by simpa [exc] using excess_le_rk₂ X A)

theorem len_power_le {S T g} (cp : Copies S T g) (t : T.Countable) {A : P → K.Sub Unit} (μ : Weight P) (y : P) (s : span M = ⊤) (s' : span M' = ⊤)
    (l : Lies T (M.prod M')) (a : ∀ z, On T (A z)) {ρ c : ℝ} (r : ∀ z, exc ⊤ (A z) ≤ ρ) (c0 : 0 ≤ c) (k : ℕ) (u : U.Countable) (q : Lies U Q)
    (d : ∀ i < k, Disjoint U (g i '' T)) (h : ∀ Y, On Uᶜ Y → exc (span Q ⊓ Y) Z ≤ c * μ fun z => exc Y (power g k (A z))) :
    ρ * len (Q * powerMod g k M) (Q * powerMod g k M' ⊔ sub Z) ≤ c * k * ρ ^ k * μ fun z => len M (M' ⊔ sub (A y)) + H * exc (A y) (A z) := by
  have ρ0 := (exc_nonneg ..).trans (r y)
  induction k generalizing Q U c with
  | zero => simp [powerMod, len_of_le]
  | succ k ih =>
    let B := ⋃ i < k, g i '' T
    have sub (i) (m : i ∈ range k) : g i '' T ⊆ B := Set.subset_iUnion₂ (s := fun i _ => g i '' T) i (mem_range.1 m)
    have on (z) : On B (power g k (A z)) := Class.finsetSup _ fun i m => On.mono (On.image (a z) _) (sub i m)
    have lies {M : K.Mod Unit} (l : Lies T M) : Lies B (powerMod g k M) := Lies.finsetProd fun i m => Lies.mono (Lies.image l _) (sub i m)
    have dis : Disjoint B (g k '' T) := Set.disjoint_iUnion₂_left.2 fun _ m => cp.pairwise m.ne
    have ⟨l₁, l₂⟩ := Lies.summands l
    have last {ι} [Finite ι] {M : K.Mod ι} (l : Lies T M) := Lies.compl (Lies.image l (g k)) ((d k k.lt_succ_self).union_left dis)
    have first {M} (l : Lies T M) := Lies.compl (lies l) ((Set.disjoint_iUnion₂_right.2 fun i (_ : i < k) => d i (by omega)).union_left dis.symm)
    have q₁ := Lies.mul (Lies.inl q) (Lies.inr (lies l₁))
    have q₂ := Lies.mul (Lies.inl q) (Lies.inr (Lies.image l₂ (g k)))
    have w : M ≲ M' := ⟨H, deep⟩
    have w' := within_mul q₂ (first l₁) (first l₂) (within_powerMod k cp l₁ l₂ w)
    simp only [power_succ] at h
    have x := len_factor_le (U := U ∪ B) (Z := Z) (A := perm (g k) (A y)) (M := move (g k) M) (M' := move (g k) M') (a := c * ρ ^ k * μ.mass)
      (b := c * ρ ^ k * μ fun z => exc (A y) (A z)) (by simp [o]) H0 (by simpa using (move (g k)).mono deep)
      (u.union (.biUnion (Set.to_countable _) fun _ _ => t.image _)) q₁ (by simpa [move_sub] using last (Class.prod _ l₁ (Class.prod _ l₂ (lies_sub.2 (a y)))))
      (by have := μ.mass_nonneg; positivity) fun Y o => by
        grw [share_mul on (fun z => On.compl (On.image (a z) _) dis) (fun z => (corank_power₂ k cp (a z)).trans_le (pow_le_pow_left₀ (by simp) (r z) k)) c0 h _ Y o,
          μ.mono fun z => excess_triangle₄ Y (perm (g k) (A y)) (perm (g k) (A z))]; simp; linarith
    replace ih := ih (c := c * ρ) (by positivity) (u.union (t.image _)) q₂ (fun i m => (d i (by omega)).union_left (cp.pairwise m.ne'))
      (share_mul (fun z => On.image (a z) _) (fun z => on_power k cp (a z)) (by simpa [exc] using r) c0 (by simpa only [sup_comm] using h) _)
    simp only [show ∀ M : K.Mod Unit, powerMod g (k + 1) M = powerMod g k M * move (g k) M from fun _ => prod_range_succ .., ← mul_assoc]
    simp only [mul_right_comm Q (move _ _)] at ih w'
    grw [len_triangle _ (Q * powerMod g k M * move (g k) M' ⊔ ValuedField.sub Z) _ ((within_mul q₁ (last l₁) (last l₂) (w.move _)).trans_le le_sup_left)
      (w'.sup_sup .rfl), len_sup_of_le le_sup_right, mul_add, x, ih, ← move_sub, ← Hom.map_sup, len_move]
    simp [pow_succ]; linarith

end RankTwoForms.Leaf.Jensen
