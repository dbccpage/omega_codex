import Gln.GaussianModel.Foundations.Classes.LinearRelations

namespace RankTwoForms.Integers.Cells
open GaussianFoundations Lin.Sub Filter Topology

structure Gauge (α : Type*) where
  l : Filter α
  w : α → ℝ
  nonneg (s) : 0 ≤ w s

namespace Gauge
variable {α : Type*} (g : Gauge α) {Ω : α → Lin} [∀ s, Ranked (Ω s)] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {c d : ℝ}

def LeUpToNegligibleRank (X Y : ∀ s, (Ω s).Sub ι) : Prop := Tendsto (fun s => g.w s * exc (X s) (Y s)) g.l (𝓝 0)

def CorankTendsto (X : ∀ s, (Ω s).Sub ι) (c : ℝ) : Prop := Tendsto (fun s => g.w s * exc ⊤ (X s)) g.l (𝓝 c)

def Above (X : ∀ s, (Ω s).Sub ι) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ s in g.l, c - ε ≤ g.w s * exc ⊤ (X s)

variable {g} {X Y X' Y' Z : ∀ s, (Ω s).Sub ι} {A B : ∀ s, (Ω s).Sub κ} {U V : ∀ s, (Ω s).Sub μ}

namespace LeUpToNegligibleRank

theorem of_le (h : ∀ s, X s ≤ Y s) : g.LeUpToNegligibleRank X Y := by simp [LeUpToNegligibleRank, fun s => excess_eq_zero₂.2 (h s), tendsto_const_nhds]

protected theorem rfl : g.LeUpToNegligibleRank X X := of_le fun _ => le_rfl

theorem of_forall (h : ∀ ε > 0, ∀ᶠ s in g.l, g.w s * exc (X s) (Y s) ≤ ε) : g.LeUpToNegligibleRank X Y :=
  tendsto_order.2 ⟨fun _ n => .of_forall fun s => n.trans_le (mul_nonneg (g.nonneg s) (exc_nonneg ..)),
    fun _ p => (h _ (half_pos p)).mono fun _ h => h.trans_lt (half_lt_self p)⟩

theorem of_add (h : g.LeUpToNegligibleRank X Y) (k : g.LeUpToNegligibleRank A B) (l : ∀ s, exc (U s) (V s) ≤ exc (X s) (Y s) + exc (A s) (B s)) : g.LeUpToNegligibleRank U V :=
  squeeze_zero (fun s => mul_nonneg (g.nonneg s) (exc_nonneg ..)) (fun s => mul_le_mul_of_nonneg_left (l s) (g.nonneg s))
    (by simpa [mul_add] using Tendsto.add h k)

protected theorem trans (h : g.LeUpToNegligibleRank X Y) (k : g.LeUpToNegligibleRank Y Z) : g.LeUpToNegligibleRank X Z := h.of_add k fun _ => excess_triangle₄ ..

theorem mono (h : g.LeUpToNegligibleRank X Y) (x : ∀ s, X' s ≤ X s) (y : ∀ s, Y s ≤ Y' s) : g.LeUpToNegligibleRank X' Y' := (of_le x).trans (h.trans (of_le y))

protected theorem sup (h : g.LeUpToNegligibleRank X Y) (k : g.LeUpToNegligibleRank X' Y') : g.LeUpToNegligibleRank (fun s => X s ⊔ X' s) fun s => Y s ⊔ Y' s := h.of_add k fun _ => excess_sup_sup ..

protected theorem inf (h : g.LeUpToNegligibleRank X Y) (k : g.LeUpToNegligibleRank X' Y') : g.LeUpToNegligibleRank (fun s => X s ⊓ X' s) fun s => Y s ⊓ Y' s := h.of_add k fun _ => excess_inf_inf ..

theorem sup_le (h : g.LeUpToNegligibleRank X Z) (k : g.LeUpToNegligibleRank Y Z) : g.LeUpToNegligibleRank (fun s => X s ⊔ Y s) Z := h.of_add k fun _ => excess_sup_le₂ ..

theorem le_inf (h : g.LeUpToNegligibleRank X Y) (k : g.LeUpToNegligibleRank X Z) : g.LeUpToNegligibleRank X fun s => Y s ⊓ Z s := h.of_add k fun _ => excess_inf_le₂ ..

protected theorem map (h : g.LeUpToNegligibleRank X Y) (f : Mat ι κ) : g.LeUpToNegligibleRank (fun s => (X s).map f) fun s => (Y s).map f :=
  h.of_add h fun _ => le_add_of_le_of_nonneg (excess_map_le₃ ..) (exc_nonneg ..)

protected theorem comap (h : g.LeUpToNegligibleRank X Y) (f : Mat κ ι) : g.LeUpToNegligibleRank (fun s => (X s).comap f) fun s => (Y s).comap f :=
  h.of_add h fun _ => le_add_of_le_of_nonneg (excess_comap_le₄ ..) (exc_nonneg ..)

theorem le_comap {f : Mat ι κ} (h : g.LeUpToNegligibleRank (fun s => (X s).map f) A) : g.LeUpToNegligibleRank X fun s => (A s).comap f :=
  (of_le fun _ => map_le_iff.1 le_rfl).trans (h.comap f)

theorem symm_of_le (h : g.LeUpToNegligibleRank X Y) (l : ∀ ε > 0, ∀ᶠ s in g.l, g.w s * exc ⊤ (X s) ≤ g.w s * exc ⊤ (Y s) + ε) : g.LeUpToNegligibleRank Y X := of_forall fun ε p => by
  filter_upwards [l _ (half_pos p), Tendsto.eventually_le_const (half_pos p) h] with s a b
  simp only [excess_of_ge₂ le_top] at a
  rw [excess_swap₂]; linarith

protected theorem symm (h : g.LeUpToNegligibleRank X Y) (x : g.CorankTendsto X c) (y : g.CorankTendsto Y c) : g.LeUpToNegligibleRank Y X := h.symm_of_le fun _ p =>
  ((Tendsto.sub x y).eventually_le_const ((sub_self c).trans_lt p)).mono fun _ => sub_le_iff_le_add'.1

end LeUpToNegligibleRank

theorem CorankTendsto.congr (h : g.CorankTendsto X c) (l : g.LeUpToNegligibleRank X Y) (k : g.LeUpToNegligibleRank Y X) : g.CorankTendsto Y c := by
  have := (Tendsto.add h l).sub k
  rw [add_zero, sub_zero] at this
  exact this.congr fun s => by rw [excess_swap₂ (X s) (Y s)]; simp only [excess_of_ge₂ le_top]; ring

theorem CorankTendsto.above (h : g.CorankTendsto X c) : g.Above X c := fun _ p => Tendsto.eventually_const_le (sub_lt_self c p) h

theorem CorankTendsto.below (h : g.CorankTendsto X c) {ε} (p : 0 < ε) : ∀ᶠ s in g.l, g.w s * exc ⊤ (X s) ≤ c + ε := Tendsto.eventually_le_const (lt_add_of_pos_right c p) h

theorem Above.anti (h : g.Above Y c) (l : g.LeUpToNegligibleRank X Y) : g.Above X c := fun ε p => by
  filter_upwards [h _ (half_pos p), Tendsto.eventually_le_const (half_pos p) l] with s a b
  linarith [mul_le_mul_of_nonneg_left (excess_triangle₄ ⊤ (X s) (Y s)) (g.nonneg s)]

end Gauge
end RankTwoForms.Integers.Cells
