import Gln.GaussianModel.SteinbergForms.Cycles.SheafComplexes

namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι n n' : Type} [MulAction G P] [Fintype ι] [Finite n] [Finite n']
  {S : Variety Ω G P} {F : S.Ground} {U U' : Set Site} {v : ℝ} {Y : Term Ω G P ι n}

def Complex.IsExact (Y : Complex Ω G P ι n) (F : S.Ground) (U : Set Site) (v : ℝ) (a : ℕ) : Prop := ∀ w : ι → ℚ, (∀ i, v ≤ w i) →
  ∃ M : Tuple Ω G P ι, Disjoint U M.sites ∧ (∀ i, M.frame i ∈ F.frames ∧ ∀ b, (M.frame i).width b = w i) ∧ Y.gap M a = 0

variable (F v) in
inductive Split.Resolved : ∀ {n : Type} [Finite n], Term Ω G P ι n → ℕ → Prop
  | zero {n : Type} [Finite n] (Y : Term Ω G P ι n) : Resolved Y 0
  | le {n : Type} [Finite n] {Y : Term Ω G P ι n} {j k} : Resolved Y k → j ≤ k → Resolved Y j
  | path {n : Type} [Finite n] {Y : Term Ω G P ι n} {U u l} (k) : Y.Valid F U → Y.IsSlim F u → Y.rel = ⊥ → IsPath F u U l → (l.length + 1) * u ≤ v →
      Resolved (Y.along l) k
  | prod {n n' : Type} [Finite n] [Finite n'] {Y : Term Ω G P ι n} {X R : Ω.Sub n'} {k} : Resolved Y k → Resolved ⟨Y.toStop, X, R⟩ k →
      Resolved ⟨Y.toStop, Y.source.prod X, Y.rel.prod R⟩ k
  | coker {n : Type} [Finite n] {Y : Complex Ω G P ι n} {U a k} : Y.Valid F U → Y.IsSlim F v → Y.IsExact F U v (a + 1) → Resolved (Y.term a) (k + 1) →
      Resolved (Y.coker a) k → Resolved (Y.coker (a + 1)) (k + 1)

theorem Split.Resolved.mono {k v'} (h : Resolved F v Y k) (l : v ≤ v') : Resolved F v' Y k := by
  induction h with
  | zero Y => exact .zero Y
  | le _ a b => exact b.le a
  | path k a b c d e => exact .path k a b c d (e.trans l)
  | prod _ _ a b => exact a.prod b
  | coker o s e _ _ a b =>
    exact .coker o { s with width i a := (s.width i a).imp_right (·.trans l) } (fun w k => e w fun i => l.trans (k i)) a b

namespace Term

structure IsGood (Y : Term Ω G P ι n) (F : S.Ground) (v : ℝ) : Prop where
  slim : Y.IsSlim F v
  resolved : Split.Resolved F v Y (2 * G.m * Fintype.card ι)

theorem IsGood.mono (h : Y.IsGood F v) {v'} (l : v ≤ v') : Y.IsGood F v' :=
  ⟨{ h.slim with width i a := (h.slim.width i a).imp_right (·.trans l) }, h.resolved.mono l⟩

theorem isGood_along (o : Y.Valid F U) (s : Y.IsSlim F v) (e : Y.rel = ⊥) {l} (p : IsPath F v U l) : (Y.along l).IsGood F ((l.length + 1) * v) := by
  refine ⟨?_, .path _ o s e p le_rfl⟩
  have k : (Y.along l).IsSlim F v := by
    clear o e
    induction l generalizing Y U with
    | nil => exact s
    | cons T l ih => exact ih (Y := Y.hang T) p.1 p.2.2
  exact { k with width i a := have ⟨x, y⟩ := k.width i a; ⟨x, by nlinarith [l.length.cast_nonneg (α := ℝ)]⟩ }

theorem IsGood.prod {X R : Ω.Sub n'} (h : Y.IsGood F v) (k : (Term.mk Y.toStop X R).IsGood F v) :
    (Term.mk Y.toStop (Y.source.prod X) (Y.rel.prod R)).IsGood F v :=
  ⟨h.slim, h.resolved.prod k.resolved⟩

end Term

theorem Complex.Valid.isGood_coker {Y : Complex Ω G P ι n} (o : Y.Valid F U) (g : ∀ a, (Y.term a).IsGood F v) {b c : ℕ} (l : 2 * G.m * Fintype.card ι ≤ c)
    (e : ∀ a ∈ Ioc b (b + c), Y.IsExact F U v a) : (Y.coker (b + c)).IsGood F v := by
  have key (k) (h : k ≤ 2 * G.m * Fintype.card ι) : ∀ j, k ≤ j → j ≤ c → Split.Resolved F v (Y.coker (b + j)) k := by
    induction k with
    | zero => exact fun _ _ _ => .zero _
    | succ k ih =>
      rintro (_ | j) x y
      · omega
      exact .coker o (g 0).slim (e _ (by simp; omega)) ((g _).resolved.le h) (ih (by omega) j (by omega) (by omega))
  exact ⟨(g 0).slim, key _ le_rfl c l le_rfl⟩

end SteinbergForms.Cycle
