import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.StabilityCondition
import Gln.GaussianModel.SteinbergForms.Lifting.GradedModules

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Preadditive

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {r : ℕ} {C : Type*} [Category* C] [Abelian C] [SemiLength C] {θ t : ℝ}

def Spans {W W' : C} (m : Fin r → (W ⟶ W')) : Prop := ∀ ⦃Z⦄ (f : W' ⟶ Z), (∀ i, m i ≫ f = 0) → f = 0

omit [SemiLength C] in
theorem spans_iff {W W' : C} {m : Fin r → (W ⟶ W')} : Spans m ↔ Epi (biproduct.desc m) := by
  simp [epi_iff_cancel_zero, Spans, biproduct.hom_ext'_iff]

variable (C) in
structure Sector.Line (S : Sector D r) (K : ℝ) where
  O : C ⥤ D
  [additive : O.Additive]
  exact {T : ShortComplex C} : T.ShortExact → IsTri (O.map T.f) (O.map T.g)
  between (W) : S.σ.Between (-(1 / 100)) (1 / 100) (O.obj W)
  pos : 0 ≤ K
  mass_le (W) : S.σ.mass (O.obj W) ≤ K * len W
  untwist (E) : S.σ.mass E ≤ K * S.σ.mass (S.τ.obj E)

namespace Sector.Line

attribute [instance] additive

variable {S : Sector D r} {K : ℝ} (L : S.Line C K) {Z Z' : D}

theorem isTri {W W' : C} (f : W ⟶ W') [Epi f] : IsTri (L.O.map (kernel.ι f)) (L.O.map f) :=
  L.exact (T := .mk _ _ (kernel.condition f)) (.mk' (ShortComplex.exact_kernel f) inferInstance ‹_›)

theorem cancel {W W' : C} (f : W ⟶ W') [Epi f] (z : S.σ.above θ Z) {φ ψ : _ ⟶ Z} (e : L.O.map f ≫ φ = L.O.map f ≫ ψ) (l : -3 ≤ θ := by angles) :
    φ = ψ := (L.isTri f).cancel_right (((L.between _).2.shift (θ := θ) 1).perp z) e

section
variable {W W' : C} (m : Fin r → (W ⟶ W'))

def Next (φ : L.O.obj W ⟶ Z) (ψ : L.O.obj W' ⟶ S.τ.obj Z) : Prop := ∀ i, L.O.map (m i) ≫ ψ = φ ≫ S.x i Z

variable (W) in
def times : L.O.obj (⨁ fun _ : Fin r => W) ⟶ S.τ.obj (L.O.obj W) := ∑ i, L.O.map (biproduct.π _ i) ≫ S.x i _

variable {L m} {φ : L.O.obj W ⟶ Z} {ψ ψ' : L.O.obj W' ⟶ S.τ.obj Z}

theorem hom_ext {f g : L.O.obj (⨁ fun _ : Fin r => W) ⟶ Z} :
    f = g ↔ ∀ i, L.O.map (biproduct.ι (fun _ => W) i) ≫ f = L.O.map (biproduct.ι (fun _ => W) i) ≫ g :=
  ⟨by simp +contextual, fun h => by
    rw [← cancel_epi (L.O.map (𝟙 _)), ← biproduct.total]; simp only [Functor.map_sum, sum_comp, Functor.map_comp, Category.assoc, h]⟩

@[reassoc (attr := simp)] theorem ι_times (i) : L.O.map (biproduct.ι (fun _ => W) i) ≫ L.times W = S.x i _ := by
  simp [times, comp_sum, ← Functor.map_comp_assoc, biproduct.ι_π, apply_ite L.O.map, ite_comp]

theorem next_iff : L.Next m φ ψ ↔ L.O.map (biproduct.desc m) ≫ ψ = L.times W ≫ S.τ.map φ := by
  simp only [hom_ext, ← Functor.map_comp_assoc, biproduct.ι_desc, ι_times_assoc, ← S.comp_x, Next]

theorem ext (h : Spans m) (z : S.σ.above θ Z) {φ ψ : _ ⟶ Z} (e : ∀ i, L.O.map (m i) ≫ φ = L.O.map (m i) ≫ ψ) (l : -3 ≤ θ := by angles) : φ = ψ :=
  have := spans_iff.1 h
  L.cancel (biproduct.desc m) z (by simpa only [hom_ext, ← Functor.map_comp_assoc, biproduct.ι_desc])

theorem Next.unique (n : L.Next m φ ψ) (n' : L.Next m φ ψ') (h : Spans m) (z : S.σ.above θ Z) (l : -2 ≤ θ := by angles) : ψ = ψ' :=
  ext h (S.turns.above z) fun i => (n i).trans (n' i).symm

theorem Next.comp (n : L.Next m φ ψ) (u : Z ⟶ Z') : L.Next m (φ ≫ u) (ψ ≫ S.τ.map u) := fun i => by simp [reassoc_of% n i, S.comp_x i u]

theorem Next.zero : L.Next m (0 : _ ⟶ Z) 0 := by simp [Next]

theorem closed_next (h : Spans m) {H} (c : Closed S.σ (θ - 1 / 100) t H) (l : 1 / 100 ≤ t := by angles) (l' : t ≤ θ + 3 := by angles) :
    Closed S.σ θ (t + 1 / 100) fun Z φ => ∃ ψ, L.Next m φ ψ ∧ H (S.τ.obj Z) ψ := by
  have := spans_iff.1 h
  simpa only [next_iff] using S.closed_span c (L.isTri (biproduct.desc m)) (L.between _).2.mono (L.times W)

end

variable {W : ℕ → C} (m : ∀ a, Fin r → (W a ⟶ W (a + 1)))

def Long : ℕ → ∀ a {Z}, (L.O.obj (W a) ⟶ Z) → Prop
  | 0, _, _, _ => True
  | k + 1, a, _, φ => ∃ ψ, L.Next (m a) φ ψ ∧ Long k (a + 1) ψ

variable {L m} {k a : ℕ} {φ φ' : L.O.obj (W a) ⟶ Z}

theorem Long.comp (h : L.Long m k a φ) (u : Z ⟶ Z') : L.Long m k a (φ ≫ u) := by
  induction k generalizing a Z Z' with
  | zero => trivial
  | succ k i => obtain ⟨ψ, n, h⟩ := h; exact ⟨_, n.comp u, i h _⟩

theorem Long.pred (h : L.Long m (k + 1) a φ) : L.Long m k a φ := by
  induction k generalizing a Z with
  | zero => trivial
  | succ k i => obtain ⟨ψ, n, h⟩ := h; exact ⟨_, n, i h⟩

theorem Long.sum {φ : Fin r → (L.O.obj (W a) ⟶ Z)} (h : ∀ i, L.Long m k a (φ i)) : L.Long m k a (∑ i, φ i) := by
  induction k generalizing a Z with
  | zero => trivial
  | succ k i => choose ψ n h using h; exact ⟨_, fun j => by simp [comp_sum, sum_comp, n _ j], i h⟩

theorem closed_long (h : ∀ a, Spans (m a)) (k a : ℕ) (l : k / 50 - 2 ≤ θ := by angles) : Closed S.σ θ ((k + 1) / 100) fun _ φ => L.Long m k a φ := by
  induction k generalizing a θ with
  | zero => exact fun _ _ _ _ => trivial
  | succ k i => have := k.cast_nonneg (α := ℝ); push_cast at l; exact (closed_next (θ := θ) (h a) (i (θ := θ - 1 / 100) (a + 1) (by linarith))).mono

end Sector.Line
end SteinbergForms.Lifting
