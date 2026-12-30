import Gln.Reciprocity.FontaineMazur.Local.Transport.Defs

noncomputable section

open MeasureTheory Set Real Filter Topology Function FontaineMazurTheory.Fine

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ}

def Transport.margin (k : ℕ) : ℝ := √√k

def Transport.recurrenceFilter₂ (κ : Measure (Pt K)) : Filter (Pt K) :=
  𝓟 (localSet κ) ⊓ (comap Pt.u atTop ⊓ comap Pt.sheet (𝓝 1))

def Sites.near (T : Sites K Λ) (v : T.Place) : Filter T.Place :=
  generate {A | ∃ O a, IsOpen O ∧ a < T.kernel v O ∧ A = {w | a < T.kernel w O}}

namespace Tower

open Transport

variable (T : Tower K Ω G) {q : ℕ} (v : T.Place) (N : ℕ → Level Ω) (P Q : Situation T.toSites q → Prop)

variable (q) in
def Compares (rel : ℕ → ℝ × Λ → ℝ × Λ → Prop) : Prop :=
  ∀ᶠ k in atTop, ∀ᶠ φ in recurrenceFilter₂ (T.kernel v), ∀ᶠ A in (T.near v).smallSets, T.IsBand q A →
    (∀ w ∈ A, IsPrimeKernel q (T.kernel w) ∧ T.kernel w (T.nontrivialOnLevelPoints (N k)) ≤ .ofReal (exp (margin k))) →
    ∀ r ≥ (0 : ℝ), ∀ᶠ u in atTop,
      rel k (u, exp (u - r - 2 * margin k) • T.depth A) (u + φ.u, exp (u + φ.u - r) • T.depth A)

structure Score where
  score : ℕ → ℝ × Λ → ℝ
  bound : ℕ → ℝ
  mem : ∀ k x, score k x ∈ Icc 0 (bound k)
  bounded : ∀ s : Situation T.toSites q, s.scale.Bounded bound
  rel : ℕ → ℝ × Λ → ℝ × Λ → Prop
  compares : T.Compares q v N rel
  rises : ∀ s s', P s → P s' → s'.filter = s.filter →
    (∀ᶠ k in s.filter, rel k (s.u k, s.depth k) (s'.u k, s'.depth k)) →
    (s.scale.Small fun k => score k (s'.u k, s'.depth k) - score k (s.u k, s.depth k)) ∧
    ((s.scale.Small fun k => score k (s.u k, s.depth k) - score k (s'.u k, s'.depth k)) → Q s)

variable {P Q} in
def Score.zero (h : ∀ s, P s → Q s) : T.Score v N P Q where
  score _ _ := 0
  bound _ := 0
  mem := by simp
  bounded s := (s.scale.small_const 0).bounded
  rel _ _ _ := True
  compares := by simp only [Compares, eventually_true, implies_true]
  rises s _ hs _ _ _ := ⟨s.scale.small_const _, fun _ => h s hs⟩

def stable : Filter (Situation T.toSites q) where
  sets := {Q | Nonempty (T.Score v N P (· ∈ Q))}
  univ_sets := ⟨.zero T v N fun _ _ => trivial⟩
  sets_of_superset := fun ⟨a⟩ le => ⟨{ a with rises := fun s s' h h' e r => (a.rises s s' h h' e r).imp_right (le <| · ·) }⟩
  inter_sets := fun ⟨a⟩ ⟨b⟩ => ⟨{
    score k x := a.score k x + b.score k x
    bound k := a.bound k + b.bound k
    mem k x := ⟨add_nonneg (a.mem k x).1 (b.mem k x).1, add_le_add (a.mem k x).2 (b.mem k x).2⟩
    bounded s := (a.bounded s).add (b.bounded s)
    rel k x y := a.rel k x y ∧ b.rel k x y
    compares := by
      filter_upwards [a.compares, b.compares] with k ha hb
      filter_upwards [ha, hb] with φ ha hb
      filter_upwards [ha, hb] with A ha hb band good r le using (ha band good r le).and (hb band good r le)
    rises s s' h h' e r := by
      obtain ⟨a₁, a₂⟩ := a.rises s s' h h' e (r.mono fun _ => And.left)
      obtain ⟨b₁, b₂⟩ := b.rises s s' h h' e (r.mono fun _ => And.right)
      exact ⟨(a₁.add b₁).mono fun _ => by linarith, fun c =>
        ⟨a₂ ((c.add b₁).mono fun _ => by linarith), b₂ ((c.add a₁).mono fun _ => by linarith)⟩⟩ }⟩

theorem stable_self : ∀ᶠ s in T.stable v N P, P s := ⟨.zero T v N fun _ => id⟩

end Tower

end FontaineMazurTheory.Local
