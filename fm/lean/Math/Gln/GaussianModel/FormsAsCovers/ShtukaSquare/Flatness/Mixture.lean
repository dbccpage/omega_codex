import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.MixedDegrees

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal

variable {R 𝔾 ι : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {E : Fin 2 → Fin 2 → R} {p q q' : ι → R} {s : R} {t T c : ℝ} {w : ι → ℝ}

structure IsPair (E : Fin 2 → Fin 2 → R) : Prop extends Hall.IsUnits E where
  const (i j : Fin 2) : E i j ∈ consts R

def Passes (E : Fin 2 → Fin 2 → R) (s : R) : Prop := ∀ i j, s * E i j = E i j * s

theorem Passes.mul {s' : R} (h : Passes E s) (k : Passes E s') : Passes E (s * s') := fun i j => Commute.mul_left (h i j) (k i j)

theorem exists_pair {F : Set R} (c : F.Countable) : ∃ E, IsPair E ∧ ∀ s ∈ F, Passes E s := by
  have := c.to_subtype
  obtain ⟨S, c, l⟩ := exists_lies fun f : F => f.1
  obtain ⟨E, u, h⟩ := exists_const_units R (Fin 2) c
  exact ⟨E, ⟨u, fun i j => (h i j).1⟩, fun s m i j => ((l.apply ⟨s, m⟩).apart (h i j).2 disjoint_compl_right).comm.eq⟩

variable (𝔾) in
inductive Mixture (p : ι → R) : (ι → R) → Prop
  | base (g : 𝔾) : Mixture p (g • p)
  | mix {E : Fin 2 → Fin 2 → R} {q q' : ι → R} :
    Mixture p q → Mixture p q' → IsPair E → (∀ i, Passes E (q i)) → (∀ i, Passes E (q' i)) → Mixture p fun i => E 0 0 * q i + E 1 1 * q' i

namespace Space
variable (Y : Space R) {A B W : Submodule Y.Λ Y.Amb} {X : ι → Submodule Y.Λ Y.Amb}

def Kept (E : Fin 2 → Fin 2 → R) (A : Submodule Y.Λ Y.Amb) : Prop := ∀ i j, Y.times (E i j) A ≤ A

variable {Y}

theorem Kept.times (h : Y.Kept E A) (k : Passes E s) : Y.Kept E (Y.times s A) := fun i j => by
  rw [← times_mul, ← k, times_mul]; exact Y.times_mono (h i j)
theorem Kept.iSup (h : ∀ k, Y.Kept E (X k)) : Y.Kept E (⨆ k, X k) := fun i j => (Y.times_iSup ..).trans_le (iSup_mono (h · i j))
theorem Kept.sup (h : Y.Kept E A) (k : Y.Kept E B) : Y.Kept E (A ⊔ B) := fun i j => (Y.times_sup ..).trans_le (sup_le_sup (h i j) (k i j))
theorem Kept.inf (h : Y.Kept E A) (k : Y.Kept E B) : Y.Kept E (A ⊓ B) := fun i j => (Submodule.map_inf_le _).trans (inf_le_inf (h i j) (k i j))
theorem Kept.comap (h : Y.Kept E A) (k : Passes E s) : Y.Kept E (A.comap (Y.act s)) := fun i j => Y.times_le.2 fun ξ m => by
  change s • E i j • ξ ∈ A; rw [← mul_smul, k, mul_smul]; exact Y.times_le.1 (h i j) _ m

variable (Y) (h : IsPair E)
include h

theorem kept_Γ (t) : Y.Kept E (Y.Γ t) := fun i j => Y.times_le.2 fun _ => Y.const_smul_mem (h.const i j)

theorem triangular (a : Y.Kept E A) (b : Y.Kept E B) (x : Y.times (E 0 0) A ≤ W) (y : Y.times (E 1 1) B ≤ Y.times (E 1 1) W) : Y.G A ⊥ + Y.G B ⊥ ≤ 2 * Y.G W ⊥ := by
  have mem {A} (a : Y.Kept E A) (i k ξ) (m : ξ ∈ A) : E i k • ξ ∈ Y.times (E i i) A := ⟨_, a i k ⟨ξ, m, rfl⟩, by simp [← mul_smul, h.mul]⟩
  rw [← Y.G.map_add_ker (Y.act (E 1 1)) W, mul_add, add_comm]
  exact add_le_add (Y.le_two_mul h.1 1 fun k ξ m => y (mem b 1 k ξ m)) (Y.le_two_mul h.1 0 fun k ξ m => ⟨x (mem a 0 k ξ m), by simp [← mul_smul, h.mul]⟩)

theorem corner_le (a : Y.Kept E A) (i) : 2 * Y.G (Y.times (E i i) A) ⊥ ≤ Y.G A ⊥ := by
  have le (j) : Y.G (Y.times (E i i) A) ⊥ ≤ Y.G (Y.times (E j j) A) ⊥ := by
    refine (Y.G.mono ?_ (Submodule.map_bot _).le).trans (Y.G.map_le (Y.act (E i j)) ..)
    exact Y.times_le.2 fun ξ m => ⟨_, ⟨_, a j i ⟨ξ, m, rfl⟩, rfl⟩, by simp [← mul_smul, h.mul]⟩
  rw [← Y.G.map_add_ker (Y.act (E 1 1)) A, two_mul]
  exact add_le_add (le 1) ((le 0).trans (Y.G.mono_left (le_inf (a 0 0) (Y.times_le.2 fun _ _ => by simp [← mul_smul, h.mul]))))

theorem len_mix (a : ∀ i, Passes E (q i)) (b : ∀ i, Passes E (q' i)) (k : ∀ i, Y.Kept E (X i)) :
    Y.G (⨆ i, Y.times (q i) (X i)) ⊥ + Y.G (⨆ i, Y.times (q' i) (X i)) ⊥ = 2 * Y.G (⨆ i, Y.times (E 0 0 * q i + E 1 1 * q' i) (X i)) ⊥ := by
  have x := Kept.iSup fun i => (k i).times (a i); have y := Kept.iSup fun i => (k i).times (b i)
  refine (Y.triangular h x y ?_ ?_).antisymm (le_trans ?_ (add_le_add (Y.corner_le h x 0) (Y.corner_le h y 1))) <;> simp only [times_iSup, ← times_mul]
  · refine iSup_mono fun i => le_of_eq_of_le ?_ (Y.times_mono (k i 0 0))
    simp [← times_mul, add_mul, mul_assoc, a i 0 0, b i 0 0, h.mul']
  · simp [mul_add, h.mul']
  · rw [← mul_add]
    refine mul_le_mul_right ((Y.G.mono_left (iSup_le fun i => Y.times_le.2 fun ξ m => ?_)).trans (Y.G.sup_le_add ..)) _
    rw [add_smul]; exact add_mem_sup (mem_iSup_of_mem i ⟨ξ, m, rfl⟩) (mem_iSup_of_mem i ⟨ξ, m, rfl⟩)

omit h in
structure Sources (w : ι → ℝ) (T : ℝ) (X : ι → Submodule Y.Λ Y.Amb) : Prop where
  le (i : ι) : X i ≤ Y.Γ (T - w i)
  kept {E : Fin 2 → Fin 2 → R} (i : ι) : IsPair E → Y.Kept E (X i)

omit h in
theorem sources_Γ (w : ι → ℝ) (T) : Y.Sources w T fun i => Y.Γ (T - w i) := ⟨fun _ => le_rfl, fun _ h => Y.kept_Γ h _⟩

omit h in
variable {Y} in
theorem Sources.iSup_le (h : Y.Sources w T X) (m : ∀ i, q i ∈ sec R (w i)) : ⨆ i, Y.times (q i) (X i) ≤ Y.Γ T :=
  _root_.iSup_le fun i => by simpa using (Y.times_mono (h.le i)).trans (Y.im_le (m i) _)

end Space

namespace Mixture
variable {Y : Space R} (sym : Y.Symmetric 𝔾) (h : Mixture 𝔾 p q)
include sym h

theorem smul (g : 𝔾) : Mixture 𝔾 p (g • q) := by
  induction h with
  | base g' => exact mul_smul g g' p ▸ base _
  | mix _ _ u a b i j =>
    have e (i j) := sym.const g (u.const i j)
    convert mix i j u (fun k i j => by simpa [e] using congrArg (g • ·) (a k i j)) fun k i j => by simpa [e] using congrArg (g • ·) (b k i j)
    simp [e]

theorem mem (m : ∀ i, p i ∈ sec R (w i)) (i) : q i ∈ sec R (w i) := by
  induction h with
  | base g => exact sym.sec g (m i)
  | mix _ _ u _ _ a b => exact add_mem (const_mul_mem (u.const ..) a) (const_mul_mem (u.const ..) b)

theorem exists_finset (m : ∀ i, p i ∈ sec R (w i)) (T) : ∃ F : Finset 𝔾, ∀ ⦃Y' : Space R⦄ ⦃X X'⦄, Y'.Sources w T X → Y'.Sources w T X' → ∃ g ∈ F,
    Y'.len (⨆ i, Y'.times (g • p i) (X i)) - Y'.len (⨆ i, Y'.times (g • p i) (X' i)) ≤ Y'.len (⨆ i, Y'.times (q i) (X i)) - Y'.len (⨆ i, Y'.times (q i) (X' i)) := by
  classical
  induction h with
  | base g => exact ⟨{g}, fun _ _ _ _ _ => ⟨g, by simp, le_rfl⟩⟩
  | @mix E q q' h h' u a b i j =>
    obtain ⟨F, i⟩ := i; obtain ⟨F', j⟩ := j
    refine ⟨F ∪ F', fun Y' X X' x x' => ?_⟩
    have this {X} (x : Y'.Sources w T X) := congrArg ENNReal.toReal (Y'.len_mix u a b (x.kept · u)) |>.symm.trans
      (ENNReal.toReal_add (Y'.ne_top (x.iSup_le (h.mem sym m))) (Y'.ne_top (x.iSup_le (h'.mem sym m))))
    obtain ⟨g, n, i⟩ := i x x'; obtain ⟨g', n', j⟩ := j x x'
    by_contra! k
    have a := this x; have b := this x'
    simp only [Space.len, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at *
    linarith [k g (F.mem_union_left _ n), k g' (Finset.mem_union_right F n')]

theorem exists_le (m : ∀ i, p i ∈ sec R (w i)) {Y' : Space R} {X X'} (x : Y'.Sources w T X) (x' : Y'.Sources w T X') : ∃ g : 𝔾,
    Y'.len (⨆ i, Y'.times (g • p i) (X i)) - Y'.len (⨆ i, Y'.times (g • p i) (X' i)) ≤ Y'.len (⨆ i, Y'.times (q i) (X i)) - Y'.len (⨆ i, Y'.times (q i) (X' i)) :=
  ((h.exists_finset sym m T).choose_spec x x').imp fun _ => And.right

theorem len_eq [Fintype ι] (strong : Y.Strong 𝔾) (m : ∀ i, p i ∈ sec R (w i)) (T) : Y.len (⨆ i, Y.im (q i) (T - w i)) = Y.len (⨆ i, Y.im (p i) (T - w i)) := by
  have bot : Y.Sources w T fun _ => ⊥ := ⟨fun _ => bot_le, fun _ _ _ _ => (Submodule.map_bot _).le⟩
  obtain ⟨g, a⟩ := h.exists_le sym m (Y.sources_Γ w T) bot
  obtain ⟨g', b⟩ := h.exists_le sym m bot (Y.sources_Γ w T)
  simp only [show ∀ s, Y.times s ⊥ = ⊥ from fun _ => Submodule.map_bot _] at a b
  linarith [strong.len g T m, strong.len g' T m]

omit sym in
theorem comp {κ : Type} (φ : κ → ι) : Mixture 𝔾 (fun k => p (φ k)) fun k => q (φ k) := by
  induction h with
  | base g => exact base g
  | mix _ _ u a b i j => exact mix i j u (fun _ => a _) fun _ => b _

end Mixture
end FormsAsCovers.Blur
