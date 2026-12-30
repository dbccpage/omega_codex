import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.PreparedCopies

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory QuaternionForms Grand.Limit RamanujanBound Finset Filter
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport (Same IsAmple Test Dom)

variable {P : Type} [Divisors P] {d : ℕ} (X : Summit.Model P d) {H : (convex P).Convex}

structure Rules (N : ℕ) (K : ℝ) (C : ℕ) (k h : Deg H) : Prop where
  ends {Y : X.Over} {M : Y.Mod H} {c} : Window X N K k h c → IsSheaf M → hilbert h c (⊥ : GradedSubmodules M) = 0 ∧ ∀ E : Y.Sheaf H, E.M = M → hilbert h c (⊤ : GradedSubmodules M) = E.cx.obj.chi
  dim {Y : X.Over} {M : Y.Mod H} {Z : GradedSubmodules M} {c δ} : Window X N K k h c → IsSheaf M → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
    ∀ a ∈ ray h c N, |hilbert h c Z a - (Rk (Z.1 a) ⊥).toReal| ≤ C * δ
  compare {Y : X.Over} {M M' : Y.Mod H} {U Z : GradedSubmodules M} {U' Z' : GradedSubmodules M'} {c s t A B κ ω δ} {f : M ⟶ M'.twist s} : Window X N K k h c → Window X N K k h (c + s) →
    IsTest X t k A B κ → IsSlim M k κ ω → IsSlim M' k κ ω → IsPair U Z h (ray h c N) δ → IsPair U' Z' h (ray h (c + s) N) δ → Matches f U Z U' Z' (ray h c N) δ →
    |t (hilbert h (c + s) Z' - hilbert h (c + s) U') - t (shift (-s) (hilbert h c Z - hilbert h c U))| ≤ C * (A * δ + B * ω)
  long {Y : X.Over} {R : ℕ} {M : ℕ → Y.Mod H} {M' : Y.Mod H} {U Z : ∀ j, GradedSubmodules (M j)} {V : ℕ → GradedSubmodules M'} {c t A B κ ω δ'} {s : ℕ → Deg H} {δ : ℕ → ℝ}
    {f : ∀ j, M j ⟶ M'.twist (s j)} : Window X N K k h c → IsTest X t k A B κ → IsSlim M' k κ ω → Monotone V → IsPair (V 0) (V R) h (ray h c N) δ' →
    (∀ j < R, Window X N K k h (c - s j) ∧ IsSlim (M j) k κ ω ∧ IsPair (U j) (Z j) h (ray h (c - s j) N) (δ j) ∧
      Matches (f j) (U j) (Z j) (V j) (V (j + 1)) (ray h (c - s j) N) (δ j)) →
    |t (hilbert h c (V R) - hilbert h c (V 0)) - ∑ j ∈ range R, t (shift (-s j) (hilbert h (c - s j) (Z j) - hilbert h (c - s j) (U j)))| ≤
      C * (A * (δ' + ∑ j ∈ range R, δ j) + B * ((R + 1) * ω))
  move {Y : X.Over} {M : Y.Mod H} {Z : GradedSubmodules M} {c c' t A B κ ω δ} : Window X N K k h c → Window X N K k h c' → IsTest X t k A B κ → IsSlim M k κ ω →
    (∀ j ≤ C, IsNear (GradedSubmodules.mod Z) h (ray h (c + (j / C : ℝ) • (c' - c)) N) δ) → |t (hilbert h c' Z) - t (hilbert h c Z)| ≤ C * (A * δ + B * ω)
  size {Y : X.Over} {M : Y.Mod H} {U Z : GradedSubmodules M} {c t A B κ ω m} : Window X N K k h c → IsTest X t k A B κ → IsSlim M k κ ω → IsPair U Z h (ray h c N) m →
    (∀ a ∈ ray h c N, (Rk (Z.1 a) (U.1 a)).toReal ≤ m) → letI p := hilbert h c Z - hilbert h c U
      |t p| ≤ C * (A * m + B * ω) ∧ ∀ ε ∈ Set.Icc 0 K, ∀ ⦃s⦄, Dom (X.self.all.rich H) (ε • k) s → |t (shift s p) - t p| ≤ ε * C * (A * m + B * ω)
  copy {Y Y' : X.Over} {M : Y.Mod H} {M' : Y'.Mod H} {Z : GradedSubmodules M} {Z' : GradedSubmodules M'} {w c t A B κ ω δ} {f : Copy w M M'} : Window X N K k h c → IsTest X t k A B κ →
    IsSlim M k κ ω → IsSlim M' k κ (w * ω) → f.IsSound → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ → f.Tracks Z Z' (ray h c N) (w * δ) →
    |t (hilbert h c Z') - w * t (hilbert h c Z)| ≤ w * C * (A * δ + B * ω)
  narrow {Y : X.Over} {M : Y.Mod H} {Z : GradedSubmodules M} {c h' c' t A B κ ω δ} : Window X N K k h c → IsSlim M k κ ω → IsAmple (X.self.all.rich H) h' → IsConvex (h - h').1 →
    Dom (X.self.all.rich H) h (c' - c) → IsTest X t h' A B κ → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ → |t (shift c' (hilbert h' c' Z - hilbert h c Z))| ≤ C * (A * δ + B * ω)
  off {Y : X.Over} {M : Y.Mod H} {Z : GradedSubmodules M} {c a δ} : Window X N K k h c → IsSheaf M → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ → Dom (X.self.all.rich H) h (a - c) →
    IsNear (GradedSubmodules.mod Z) h (ray h a N) δ → |hilbert h c Z a - (Rk (Z.1 a) ⊥).toReal| ≤ C * δ

theorem eventually_rules (d : ℕ) [NeZero d] : ∀ᶠ N in atTop, ∀ K, ∀ᶠ C in atTop, ∀ {P : Type} [Divisors P] (X : Summit.Model P d) {H : (convex P).Convex} (k h : Deg H),
    Rules X N K C k h := by
  obtain ⟨n, D, -, narrow⟩ := exists_move d
  filter_upwards [eventually_ge_atTop (n + 1), eventually_dim d, eventually_long d, eventually_move d, eventually_size d, eventually_copy d] with N big dims long move size copy K
  obtain ⟨D', -, narrow⟩ := narrow _ (le_max_left 1 K)
  obtain ⟨L, L0, long⟩ := ((eventually_ge_atTop 0).and (long K)).exists
  have real := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [real.eventually dims, move K, real.eventually (size K), copy K, real.eventually_ge_atTop (2 * L), real.eventually_ge_atTop D, real.eventually_ge_atTop D']
    with C dims move size copy l₁ l₂ l₃ P _ X H k h
  have zero (p : Deg H → ℝ) : shift 0 p = p := by ext; simp
  refine ⟨fun {Y M c} w s => ⟨(hilbert_ends (w.am Y) s.toSheaf w.one).1, fun E e => e ▸ (hilbert_ends (w.am Y) E w.one).2⟩, fun w s n a m => dims (w.am _) s w.one n a (.inl m),
    ?_, ?_, move, size, copy, fun w s am le dom test n => ?_, fun w s n m r => dims (w.am _) s w.one n _ (.inr ⟨m, r⟩)⟩
  · intro Y M M' U Z U' Z' c s t A B κ ω δ f w w' test slim slim' p p' m
    have := slim.lengths; have := slim'.lengths; have := slim.nonneg; have := p.left.nonneg (w.am Y)
    have := (long (g := 0) (R := 1) (U := fun _ => U) (Z := fun _ => Z) (V := fun j => if j = 0 then U' else Z') (δ := fun _ => δ) (f := fun _ => slide f) w' slim'
      (.zero (convex_smul w.ample.cv (by linarith only [w.one_le, d.cast_nonneg (α := ℝ)]))) p' fun j l => by
        obtain rfl : j = 0 := by omega
        rw [add_sub_cancel_right]; exact ⟨w, slim, p, m.step p.le p'.le⟩).mono (y := C * δ) (m' := C * ω) (by grw [← l₁, sum_range_one]; linarith only)
      (by rw [Nat.cast_one, one_mul]; gcongr; linarith only [l₁, L0]) test
    rw [zero, sum_range_one, add_sub_cancel_right, map_sub t] at this; exact this.trans_eq (by ring)
  · intro Y R M M' U Z V c t A B κ ω δ' s δ f w test slim mono p steps
    have := slim.lengths; have := slim.nonneg; have := p.left.nonneg (w.am Y)
    have : 0 ≤ ∑ j ∈ range R, δ j := sum_nonneg fun j m => have ⟨_, l, p, _⟩ := steps j (mem_range.1 m); have := l.lengths; p.left.nonneg (w.am Y)
    have le : L ≤ C := by linarith only [l₁, L0]
    have := (long (g := 0) (δ := δ) (f := fun j => slide (f j)) w slim (.zero (convex_smul w.ample.cv (by linarith only [w.one_le, d.cast_nonneg (α := ℝ)]))) p fun j l =>
      have ⟨w, s, p, m⟩ := steps j l; have := s.lengths; ⟨w, s, p, m.step p.le (mono j.le_succ)⟩).mono (y := C * (δ' + ∑ j ∈ range R, δ j)) (m' := C * ((R + 1) * ω))
      (by gcongr) (by gcongr; simp) test
    rw [zero, map_sub t, map_sum] at this; exact this.trans_eq (by ring)
  · have := s.lengths
    exact ((narrow w.big s w.ample am le dom (w.start _) ((max_eq_right w.one_le).symm ▸ w.centre) (n.mono ray_mono)).mono
      (mul_le_mul_of_nonneg_right l₂ (n.nonneg (w.am _))) (mul_le_mul_of_nonneg_right l₃ s.nonneg) test).trans_eq (by ring)

end FormsAsCovers.Summit.Products.Rough
