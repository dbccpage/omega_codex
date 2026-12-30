import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.TwistExactSequence

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Matrix

variable {σ : Type} {𝔅 : Bundles σ} {F G H A C : Cx 𝔅} {n : ℤ}

def Bundles.IsMap (𝔅 : Bundles σ) {a b : Type} (L : b → 𝔅.Line) (L' : a → 𝔅.Line) (f : Matrix a b 𝔅.R) : Prop := ∀ i j, f i j ∈ 𝔅.Hom (L j) (L' i)

variable (𝔅) in
structure Length where
  len {a b : Type} [Fintype a] [Fintype b] : (b → 𝔅.Line) → Matrix a b 𝔅.R → ℝ
  left {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {L L' L''} {f : Matrix b c 𝔅.R} {g : Matrix a b 𝔅.R} :
    𝔅.IsMap L L' f → 𝔅.IsMap L' L'' g → len L (g * f) ≤ len L f
  right {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {L L' L''} {f : Matrix b c 𝔅.R} {g : Matrix a b 𝔅.R} :
    𝔅.IsMap L L' f → 𝔅.IsMap L' L'' g → len L (g * f) ≤ len L' g
  blocks {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d] {L L' E E'} {f : Matrix a b 𝔅.R} {g : Matrix c d 𝔅.R} {h} :
    𝔅.IsMap L L' f → 𝔅.IsMap E E' g → 𝔅.IsMap E L' h →
      len (Sum.elim L E) (.fromBlocks f 0 0 g) = len L f + len E g ∧ len L f + len E g ≤ len (Sum.elim L E) (.fromBlocks f h 0 g)
  move {a b : Type} [Fintype a] [Fintype b] {L L'} {f : Matrix a b 𝔅.R} (g : Move) : 𝔅.IsMap L L' f → len (g • L ·) (f.map (g • ·)) = len L f

namespace Cx

theorem isMap {f} (h : f ∈ maps F G n) : 𝔅.IsMap F.line G.line f := fun i j => (h i j).1

def proj (F : Cx 𝔅) (n : ℤ) : Matrix F.ι F.ι 𝔅.R := diagonal fun i => if F.deg i = n then 1 else 0

theorem proj_maps (F : Cx 𝔅) (n) : F.proj n ∈ maps F F 0 := fun i j => by
  simp only [proj, diagonal_apply]; split_ifs with e <;> try exact zero_mem _
  simpa [e] using F.one_maps j j

theorem proj_mul {f} (h : f ∈ maps F G n) (k) : G.proj (k + n) * f = f * F.proj k := by
  ext i j; by_cases e : f i j = 0
  · simp [proj, e]
  · simp [proj, (h i j).2 e]

theorem proj_glue (δ : Cocycle C A) : (glue δ).proj n = fromBlocks (A.proj n) 0 0 (C.proj n) := by ext (i | i) (j | j) <;> simp [proj, diagonal_apply] <;> rfl
theorem proj_shift (k) : (F.shift k).proj n = F.proj (n + k) := by simp [proj, sub_eq_iff_eq_add]

theorem blocks_maps {δ : Cocycle C A} {θ : Cocycle G F} {a b c d} (p : a ∈ maps A F n) (q : b ∈ maps C F n) (r : c ∈ maps A G n) (s : d ∈ maps C G n) :
    fromBlocks a b c d ∈ maps (glue δ) (glue θ) n := Sum.rec (fun i => Sum.rec (p i) (q i)) fun i => Sum.rec (r i) (s i)

macro "graded" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact zero_mem _ | exact one_maps _ | exact mat_maps _ | apply neg_mem | apply blocks_maps | apply rows_maps | apply cols_maps)

end Cx

namespace Length
variable (ℓ : Length 𝔅)

def bounds (F : Cx 𝔅) : ℝ := ℓ.len F.line (F.d * F.proj 0)

theorem len_le {a f b g m k} (p : a ∈ maps G C m) (q : f ∈ maps F G n) (r : b ∈ maps A F k) (e : a * (f * b) = g) : ℓ.len A.line g ≤ ℓ.len F.line f :=
  e ▸ (ℓ.left (isMap (mul_maps q r rfl)) (isMap p)).trans (ℓ.right (isMap r) (isMap q))

theorem bounds_le (a b) (e : a * (G.d * b) = F.d) (p : a ∈ maps G F 0 := by graded) (q : b ∈ maps F G 0 := by graded) : ℓ.bounds F ≤ ℓ.bounds G :=
  ℓ.len_le p (mul_maps G.d_maps (G.proj_maps 0) rfl) q (by simp [← e, Matrix.mul_assoc, ← proj_mul q])

theorem bounds_glue (δ : Cocycle C A) : ℓ.bounds (A.sum C) = ℓ.bounds A + ℓ.bounds C ∧ ℓ.bounds A + ℓ.bounds C ≤ ℓ.bounds (glue δ) := by
  have m {F G : Cx 𝔅} {f} (h : f ∈ maps F G 1) := isMap (mul_maps h (F.proj_maps 0) rfl)
  simpa [bounds, proj_glue, fromBlocks_multiply] using ℓ.blocks (m A.d_maps) (m C.d_maps) (m δ.mem)

def ρ (f : F ⟶ G) : ℝ := ℓ.bounds (fib f) - ℓ.bounds (G.shift (-1)) - ℓ.bounds F

theorem ρ_congr {f g : F ⟶ G} : Null (f - g) → ℓ.ρ f ≤ ℓ.ρ g := fun ⟨h, m, e⟩ => by
  replace m : h ∈ maps F (G.shift (-1)) 0 := fun i j => Bundles.When.mono (m i j) (by dsimp; omega)
  rw [mat_sub, sub_eq_iff_eq_add] at e
  grw [ρ, ρ, ℓ.bounds_le (F := fib f) (G := fib g) (fromBlocks 1 h 0 1) (fromBlocks 1 (-h) 0 1) (by blocks [e]; abel)]

theorem ρ_comp (f : F ⟶ G) (g : G ⟶ H) : ℓ.ρ (f ≫ g) ≤ ℓ.ρ g := by
  let δ : Cocycle G (fib (f ≫ g)) := ⟨fromRows (mat g) 0, rows_maps (fibre g).mem (zero_mem _), by blocks [d_mat]⟩
  have := ℓ.bounds_le (F := glue δ) (G := (fib g).sum F) (fromBlocks (fromBlocks 1 0 0 0) (fromRows 0 1) (fromCols 0 1) (-mat f))
    (fromBlocks (fromBlocks 1 0 0 (mat f)) (fromRows 0 1) (fromCols 0 1) 0) (by ext ((i | i) | i) ((j | j) | j) <;> blocks [δ, d_mat])
  unfold ρ; linarith [(ℓ.bounds_glue δ).2, (ℓ.bounds_glue (split F (fib g))).1]

theorem ρ_ker (f : F ⟶ G) (g : G ⟶ H) : ℓ.ρ (ker (f ≫ g) ≫ f) + ℓ.ρ (f ≫ g) = ℓ.ρ f := by
  have m : mat g ∈ maps (G.shift (-1)) (H.shift (-1)) 0 := mat_maps (shiftMap g (-1))
  have a := ℓ.bounds_le (F := fib (ker (f ≫ g) ≫ f)) (G := (H.shift (-1)).sum (fib f))
    (fromBlocks 0 (fromCols 1 0) (fromRows 1 0) (fromBlocks (mat g) 0 0 1)) (fromBlocks (-mat g) (fromCols 1 0) (fromRows 1 0) (fromBlocks 0 0 0 1))
    (by ext (i | i | i) (j | j | j) <;> blocks [d_mat])
  have b := ℓ.bounds_le (G := fib (ker (f ≫ g) ≫ f)) (F := (H.shift (-1)).sum (fib f))
    (fromBlocks (-mat g) (fromCols 1 0) (fromRows 1 0) (fromBlocks 0 0 0 1)) (fromBlocks 0 (fromCols 1 0) (fromRows 1 0) (fromBlocks (mat g) 0 0 1))
    (by ext (i | i | i) (j | j | j) <;> blocks [d_mat])
  unfold ρ; linarith [(ℓ.bounds_glue (split (fib f) (H.shift (-1)))).1]

def theory : Theory 𝔅 where
  ρ := ℓ.ρ
  zero {F G} := by have : ℓ.bounds (fib (0 : F ⟶ G)) = _ := (ℓ.bounds_glue (split F (G.shift (-1)))).1; simp [ρ, this]
  congr h := (ℓ.ρ_congr h).antisymm (ℓ.ρ_congr (sub_mem_comm_iff.1 h))
  le_right := ℓ.ρ_comp
  kernel {_ F _ _ u f g} e := by
    have {A B : Cx 𝔅} {u : A ⟶ F} {v : B ⟶ F} (p : Exact u (f ≫ g)) (q : Exact v (f ≫ g)) : ℓ.ρ (u ≫ f) ≤ ℓ.ρ (v ≫ f) :=
      have ⟨w, n⟩ := q.lift u p.null; (ℓ.ρ_congr (by simpa using null_comp n f)).trans (ℓ.ρ_comp w _)
    rw [(this e (exact_ker _)).antisymm (this (exact_ker _) e), ρ_ker]
  move {F G} g f := by
    have m (F : Cx 𝔅) : ℓ.bounds (F.move g) = ℓ.bounds F := by
      rw [bounds, bounds, ← ℓ.move g (isMap (mul_maps F.d_maps (F.proj_maps 0) rfl))]; congr 1; ext; simp [proj]
    simp only [ρ, ← m (fib f), ← m (G.shift _), m F]
    congr 2 <;> unfold bounds <;> congr 1
    · ext (i | i) <;> rfl
    · congr 1; ext (i | i) (j | j) <;> simp
    · congr 1; ext; simp

theorem h_eq (F : Cx 𝔅) : ℓ.theory.h F = ℓ.len F.line (F.proj 0) - ℓ.len F.line (F.d * F.proj (-1)) - ℓ.len F.line (F.d * F.proj 0) := by
  have d (F : Cx 𝔅) (n) : F.d * F.proj n ∈ maps F F 1 := mul_maps F.d_maps (F.proj_maps n)
  have u : (1 : Matrix F.ι F.ι _) ∈ maps F (F.shift (-1)) 1 := (fibre (𝟙 F)).mem
  have v : (1 : Matrix F.ι F.ι _) ∈ maps (F.shift (-1)) F (-1) := fun i j => Bundles.When.mono (F.one_maps i j) (by simp)
  have e : F.proj 0 * F.d = F.d * F.proj (-1) := by simpa using proj_mul F.d_maps (-1)
  refine congrArg₂ (· - · - _) (le_antisymm ?_ ?_) ((ℓ.len_le (neg_mem u) (d F _) v (by simp [proj_shift])).antisymm
    (ℓ.len_le (neg_mem v) (d _ _) u (by simp [proj_shift])))
  · exact ℓ.len_le (C := fib (𝟙 F)) (rows_maps u F.d_maps) (F.proj_maps 0) (cols_maps (δ := fibre (𝟙 F)) (neg_mem (mul_maps F.d_maps v)) F.one_maps)
      (by rw [proj_glue]; ext (i | i) (j | j) <;> blocks [proj_shift, e])
  · exact ℓ.len_le (cols_maps v (zero_mem _)) (d (fib (𝟙 F)) 0) (rows_maps (zero_mem _) F.one_maps) (by rw [proj_glue]; blocks [])

end Length
end SteinbergForms.Round
