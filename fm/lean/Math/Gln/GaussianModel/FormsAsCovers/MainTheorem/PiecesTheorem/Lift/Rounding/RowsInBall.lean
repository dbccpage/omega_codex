import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.LocalReading

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Generic Finset Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open FormsAsCovers.Summit.Far.Lift (numbers)
open Split (nef_of)
open scoped NNReal

variable {d : ℕ} [NeZero d]

variable (d) in
noncomputable def steps (s : Bool) : ℕ := bif s then (numbers d).b else d + 1

theorem mem_ball {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 d} {A : FormsAsCovers.Language.Rich 𝔸}
    {p g z a e : G} {K o w i n : ℕ} (cp : p ∈ A.nef) (cg : g ∈ A.nef) (cz : z ∈ A.nef) (le : p - g ∈ A.nef) (dom : Dom A (K • p) a) (low : K ≤ o) (u : i ≤ K * w) (t : n ≤ K) :
    letI b := n • (g + w • z) + (a + o • p) + i • z
    b ∈ A.nef ∧ Dom A ((2 * K) • (p + w • z)) (b + (o * w - i) • z - o • (p + w • z)) ∧ b + e = n • (g + w • z) + (a + (o • p + e) + i • z) := by
  refine ⟨add_mem (add_mem (nsmul_mem (add_mem cg (nsmul_mem cz _)) n) (nef_of (add_mem dom.1 (nef_sub cp low)))) (nsmul_mem cz i), ?_, by abel⟩
  rw [sub_nsmul _ (u.trans (Nat.mul_le_mul_right _ low))]
  exact ⟨nef_of (add_mem (add_mem dom.1 (nsmul_mem cp K)) (add_mem (nsmul_mem cg n) (nsmul_mem cz ((2 * K + n) * w)))),
    nef_of (add_mem (add_mem dom.2 (nef_sub cp t)) (add_mem (nsmul_mem le n) (nef_sub cz (Nat.mul_le_mul_right w (show n ≤ 2 * K by omega)))))⟩

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_centre : ∃ C, ∀ᶠ K : ℕ in atTop, ∀ (l : Stage d) [HasStandard l.𝔸] {R : Type} {L : CountableRowsSections l.G l.B → Type} [Ring R] [Algebra ℚ R] [BigLength R] [∀ q, Ring (L q)]
    [∀ q, Algebra ℚ (L q)] [∀ q, BigLength (L q)] {T κ₀} {ν : l.Cx → ℝ} (Λ : ∀ q, Lifter T l.κ l.h (numbers d).N ν (L q)) {S : l.Cx} (has : l.κ.Has l.h S) {Z Γ : _ → GrMod l.𝒜 (ModuleCat.{0} R)}
    {U : ∀ q, GrMod l.𝒜 (ModuleCat.{0} (L q))} {V W₀ W₁ W₂} (f : ∀ q, Shadow (Z q) (Γ q) W₀) (u : ∀ q, Shadow (U q) ((rowModuleFunctor _ _).obj (First.module (Λ q) (First.rowsOf has))) W₁)
    (v : Shadow V ((rowModuleFunctor _ _).obj (coh 0 S)) W₂) {p g z e : l.G} {Ξ : Set l.G} {n : ℝ≥0} {ε η} {y : Axes.Form l.𝒜} {w o : ℕ}
    (_ : coh 0 S ≅ (coh 0 S).twist ((o * (w + 1)) • z)),
    letI h := p + (w + 1) • z; z ∈ l.A.nef → l.h = g + (w + 1) • z → First.Suits l K ν → IsAmple l.A h → g ∈ l.A.nef ∧ p - g ∈ l.A.nef ∧ (∀ a ∈ Ξ, a + (o • p + e) ∈ l.A.nef) →
    K ≤ o → Kind.Has κ₀ h S → l.κ.Has h S →
    Shrinks l h → l.κ.unit = {y} ∧ Split.Spares l.A h y → 1 ≤ n → 0 < η → 6 * η ≤ ε → IsLower l.A W₀ ∧ IsLower l.A W₁ ∧ IsLower l.A W₂ →
    (∀ k ≤ reach d, k • p ∈ Ξ) → (∀ a ∈ Ξ, Dom l.A (K • p) a) → (∀ a ∈ l.A.nef, elen (V.obj a) ≠ ⊤) →
    (∀ q, ∀ a ∈ Ξ, ∀ i : ℕ, ∃ m, error ((f q).app ⟨a + (o • p + e) + i • z, m⟩) ≤ ε / n) →
    AreAlike l Z Γ U n →
    (∀ a ∈ l.A.nef, ∀ j : ℕ, Dom l.A ((2 * K) • h) (a + j • z - o • h) → ∀ c, a + e = c → Transport.Frame.irreg S c ≤ η ∧ (∀ i < 0, S.obj.hl c i = 0) ∧
      (c ∈ l.A.nef → ∀ b ∈ Ξ, ∀ k ∈ ({0, steps d false, steps d true} : Finset ℕ), ∀ i : ℕ, k • g + (b + o • p) + i • z = a → ∃ m, error (v.app ⟨c, m⟩) ≤ η)) →
    (∀ q, ∀ a ∈ l.A.nef, (∀ k ∈ Icc 1 (numbers d).N, Transport.Frame.irreg S (k • l.h + a) ≤ η) → (∀ s, ∃ m, error (v.app ⟨steps d s • l.h + a, m⟩) ≤ η) → ∃ m, error ((u q).app ⟨a, m⟩) ≤ 6 * η) →
    Reads l T κ₀ ν Z V h ((w + 1) • z) (o • p + e) Ξ K n (C * ε) := by
  obtain ⟨C, -, reads⟩ := exists_reads d
  refine ⟨C, (reads.and (eventually_gt_atTop (reach d + steps d false + steps d true + (numbers d).N))).mono ?_⟩
  rintro K ⟨reads, big⟩ l _ R L _ _ _ _ _ _ T κ₀ ν Λ S has Z Γ U V _ _ _ f u v p g z e Ξ n ε η y w o period cz eq suits am ⟨cg, le, ce⟩ low has₀ has' any unit one pos large onto win ball fin miss same near cast
  have cp : p ∈ l.A.nef := nef_of (add_mem le cg)
  have less : η ≤ ε := by linarith only [large, pos]
  have key {a} (m : a ∈ Ξ) {i n : ℕ} (u : i ≤ K * (w + 1)) (t : n ≤ K) := have k := mem_ball (e := e) cp cg cz le (ball a m) low u t; near _ k.1 _ k.2.1 _ k.2.2
  rw [← eq] at key
  let Ω := {b | ∃ a ∈ Ξ, ∃ i ≤ K * (w + 1), a + (o • p + e) + i • z = b}
  have cv {b} : b ∈ Ω → b ∈ l.A.nef := by rintro ⟨a, m, i, -, rfl⟩; exact add_mem (ce a m) (nsmul_mem cz i)
  refine reads l Λ has f u v (Ω := Ω) period suits am (by rw [eq]; exact nef_of le) has₀ has' any unit one (pos.trans_le less) onto ⟨_, win 0 (by omega), 0, by simp, by simp⟩
    (by simpa using win) @cv fin (fun a l k u => ⟨a, l, _, Nat.mul_le_mul_right _ u, by module⟩) (by rintro q _ ⟨a, m, i, -, rfl⟩; exact miss q a m i)
    (fun q b m => ?_) (fun b m => ?_) same ?_ fun a m => ?_
  · have p := cv m
    obtain ⟨a, m, i, u, rfl⟩ := m
    exact (cast q _ p (fun n t => (key m u ((mem_Icc.1 t).2.trans (by omega))).1) fun s => (key (n := steps d s) m u (by cases s <;> omega)).2.2
      (add_mem (nsmul_mem l.ample.nef _) p) a m (steps d s) (by cases s <;> simp) (steps d s * (w + 1) + i) (by rw [eq]; module)).imp fun _ k => k.trans large
  · obtain ⟨a, m, i, u, rfl⟩ := m
    have k := (key (n := 0) m u (by omega)).2.2
    rw [zero_nsmul, zero_add, zero_add] at k
    exact (k (add_mem (ce a m) (nsmul_mem cz i)) a m 0 (by simp) i (by simp)).imp fun _ k => k.trans less
  · rintro _ ⟨a, m, i, u, rfl⟩ n t; exact (key m u t).1.trans less
  have k := near (a + o • (p + (w + 1) • z)) (nef_of (add_mem m.1 (nef_sub am.nef low))) 0
    ((Dom.of_le (y := (2 * K : ℕ)) am.nef m (mod_cast by omega)).congr (Nat.cast_smul_eq_nsmul ..) (by simp)) (a + (o • p + e + (o * (w + 1)) • z)) (by module)
  exact ⟨k.1.trans less, k.2.1⟩

end FormsAsCovers.Summit.Prime.Lift
