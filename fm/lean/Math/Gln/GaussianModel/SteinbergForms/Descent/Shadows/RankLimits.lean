import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Lattice

noncomputable section
namespace SteinbergForms.Descent.Shadow
open Filter Topology

variable {𝒰 : Ultrafilter ℕ}

theorem tendsto_limUnder {a : ℕ → ℝ} {M : ℝ} (z : ∀ i, 0 ≤ a i) (b : ∀ᶠ i in 𝒰, a i ≤ M) : Tendsto a 𝒰 (𝓝 (limUnder 𝒰 a)) :=
  let ⟨x, _, h⟩ := (isCompact_Icc (a := 0) (b := M)).ultrafilter_le_nhds' (𝒰.map a) (b.mono fun i h => ⟨z i, h⟩); tendsto_nhds_limUnder ⟨x, h⟩

theorem tendsto_of_le {a b : ℕ → ℝ} {M : ℝ} (t : Tendsto b 𝒰 (𝓝 M)) (z : ∀ i, 0 ≤ a i) (l : ∀ i, a i ≤ b i) : Tendsto a 𝒰 (𝓝 (limUnder 𝒰 a)) :=
  tendsto_limUnder z ((t.eventually_le_const (lt_add_one M)).mono fun i => (l i).trans)

section
variable {α β : ℕ → Type*} [∀ i, Lattice (α i)] [∀ i, BoundedOrder (α i)] [∀ i, Lattice (β i)] [∀ i, BoundedOrder (β i)]
  {r : ∀ i, α i → ℝ} {r' : ∀ i, β i → ℝ}

variable (𝒰 r) in
def limRank (U : ∀ i, α i) : ℝ := limUnder 𝒰 fun i => r i (U i)

variable (𝒰 r) in
structure AreRanks : Prop where
  rank (i) : IsRank (r i)
  bounded : ∃ M, Tendsto (fun i => r i ⊤) 𝒰 (𝓝 M)

namespace AreRanks
variable (h : AreRanks 𝒰 r)
include h

theorem tendsto (U : ∀ i, α i) : Tendsto (fun i => r i (U i)) 𝒰 (𝓝 (limRank 𝒰 r U)) :=
  let ⟨_, t⟩ := h.bounded; tendsto_of_le t (fun i => (h.rank i).nonneg _) fun i => (h.rank i).mono le_top

theorem isRank : IsRank (limRank 𝒰 r) where
  bot := tendsto_nhds_unique (h.tendsto ⊥) (tendsto_const_nhds.congr fun i => (h.rank i).bot.symm)
  mono l := le_of_tendsto_of_tendsto' (h.tendsto _) (h.tendsto _) fun i => (h.rank i).mono (l i)
  modular _ _ := tendsto_nhds_unique (((h.tendsto _).add (h.tendsto _)).congr fun i => (h.rank i).modular ..) ((h.tendsto _).add (h.tendsto _))

theorem isLinear (h' : AreRanks 𝒰 r') {f : ∀ i, α i → β i} {g : ∀ i, β i → α i} (l : ∀ i, IsLinear (r i) (r' i) (f i) (g i)) :
    IsLinear (limRank 𝒰 r) (limRank 𝒰 r') (Pi.map f) (Pi.map g) where
  gc _ _ := forall_congr' fun i => (l i).gc _ _
  exact _ _ := tendsto_nhds_unique (((h'.tendsto _).add (h.tendsto _)).congr fun i => (l i).exact ..) ((h.tendsto _).add (h'.tendsto _))

end AreRanks
end

variable {α β γ : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β] [Lattice γ] [BoundedOrder γ] {r s : α → ℝ} {r' s' : β → ℝ}
  {f : α → β} {g : β → α} {L : Sublattice α} {L' : Sublattice β}

theorem IsLinear.push (l : IsLinear r r' f g) (h : IsRank r') (a) : r' (f a) = r a - r (a ⊓ g ⊥) := by
  have := l.exact a ⊥; rw [sup_bot_eq, h.bot] at this; linarith

omit [BoundedOrder β] in
theorem IsLinear.pull (l : IsLinear r r' f g) (b) : r (g b) = r ⊤ + r' b - r' (f ⊤ ⊔ b) := by
  have := l.exact ⊤ b; rw [top_inf_eq] at this; linarith

theorem cut_between {r'' s'' : γ → ℝ} {i : γ → β} {j : β → γ} (hr : IsRank r) (hs : IsRank s) (hr' : IsRank r') (hs' : IsRank s')
    (hr'' : IsRank r'') (hs'' : IsRank s'') (fr : IsLinear r r' f g) (fs : IsLinear s s' f g) (ir : IsLinear r'' r' i j) (is : IsLinear s'' s' i j)
    {C D : α} {Y : γ} {κ δ : ℝ} (k : 0 ≤ κ) (l : C ≤ D) (q₁ : g ⊥ ≤ C) (q₂ : r C ≤ r (g ⊥) + δ) (q₃ : r' ⊤ ≤ r' (f ⊤) + δ)
    (s₁ : f D ≤ i ⊤) (s₂ : s' (i ⊤) ≤ s' (f D) + δ) (s₃ : s'' (j ⊥) ≤ δ) (min : ∀ U, s'' Y - κ * r'' Y ≤ s'' U - κ * r'' U + δ) :
    r C ≤ r (g (i Y) ⊓ C) + δ ∧ s (g (i Y) ⊔ D) ≤ s D + δ ∧ ∀ U, C ≤ U → U ≤ D → s (g (i Y)) - κ * r (g (i Y)) ≤ s U - κ * r U + (κ + 2) * δ := by
  have up (V) : s (g V) ≤ s (g ⊥) + s' V := by
    rw [fs.pull, fs.pull ⊥, sup_bot_eq, hs'.bot]; linarith [hs'.mono (le_sup_left (a := f ⊤) (b := V))]
  have down (V) : r (g ⊥) + r' V ≤ r (g V) + δ := by
    rw [fr.pull, fr.pull V, sup_bot_eq, hr'.bot]; linarith [hr'.mono (le_top (a := f ⊤ ⊔ V))]
  refine ⟨by linarith [hr.mono (le_inf (fr.gc.monotone_u (bot_le (a := i Y))) q₁)], ?_, fun U a b => ?_⟩
  · have := fs.push hs' D
    rw [inf_eq_right.2 (q₁.trans l)] at this
    linarith [up (i ⊤), hs.mono (sup_le (fr.gc.monotone_u (ir.gc.monotone_l (le_top (a := Y)))) (fr.gc.le_u s₁))]
  have u := (fr.gc.monotone_l b).trans s₁
  have m := min (j (f U))
  have x := ir.pull ⊥
  have y := is.pull ⊥
  rw [ir.pull, is.pull, sup_eq_left.2 u, fr.push hr', fs.push hs', inf_eq_right.2 (q₁.trans a)] at m
  simp only [sup_bot_eq, hr'.bot, hs'.bot] at x y
  linear_combination m + up (i Y) + is.push hs' Y + hs''.nonneg (Y ⊓ j ⊥) + s₃ - y +
    κ * (down (i Y) - ir.push hr' Y + x + hr''.mono (inf_le_right (a := Y) (b := j ⊥)))

variable (r s L) in
structure Nearly : Prop where
  left : IsRank r
  right : IsRank s
  bot : ⊥ ∈ L
  top : ⊤ ∈ L
  cuts : ∀ δ > 0, Cuts r s L δ

local notation "ℋ" => hyperfilter ℕ
local notation "♯" r:max => limRank ℋ fun _ => r

theorem IsRank.const (h : IsRank r) : AreRanks ℋ fun _ => r := ⟨fun _ => h, _, tendsto_const_nhds⟩

omit [Lattice α] [BoundedOrder α] in
theorem limRank_const (a : α) : (♯r) (fun _ => a) = r a := tendsto_const_nhds.limUnder_eq

theorem tendsto_inv : Tendsto (fun i : ℕ => 1 / (i + 1 : ℝ)) ℋ (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

namespace Nearly
variable (h : Nearly r s L)
include h

theorem tendsto_score_limit (U C : ℕ → α) (t) : Tendsto (fun i => score r s (U i) t (C i)) ℋ (𝓝 (score (♯r) (♯s) U t C)) :=
  have a := h.left.const.tendsto; ((a (U ⊓ C)).sub ((a C).const_mul t)).sub (((h.right.const.tendsto C).sub (a C)).const_mul 2)

theorem exact : Exact (♯r) (♯s) (.pi .univ fun _ => L) where
  left := h.left.const.isRank
  right := h.right.const.isRank
  bot _ _ := h.bot
  top _ _ := h.top
  cuts C c D d l κ k := by
    have a := h.left.const.tendsto
    have b := h.right.const.tendsto
    choose X x p q m using fun i : ℕ => h.cuts (1 / (i + 1)) (by positivity) _ (c i trivial) _ (d i trivial) (l i) κ k
    exact ⟨X, fun i _ => x i, le_of_tendsto_of_tendsto' (a _) ((a _).add tendsto_inv) p, le_of_tendsto_of_tendsto' (b _) ((b _).add tendsto_inv) q,
      fun U u v => le_of_tendsto_of_tendsto' ((b _).sub ((a _).const_mul κ)) (((b _).sub ((a _).const_mul κ)).add tendsto_inv) fun i => m i _ (u i) (v i)⟩
  max U t := by
    have (i : ℕ) : ∃ C ∈ L, ∀ X ∈ L, score r s (U i) t X ≤ score r s (U i) t C + 1 / (i + 1) := by
      have b : BddAbove (score r s (U i) t '' L) := ⟨(3 + |t|) * r ⊤, Set.forall_mem_image.2 fun X _ => by
        obtain ⟨_, _⟩ := h.left.bounds X
        unfold score; nlinarith [h.left.mono (le_top (a := U i ⊓ X)), h.right.nonneg X, neg_le_abs t, abs_nonneg t]⟩
      obtain ⟨_, ⟨C, c, rfl⟩, l⟩ := exists_lt_of_lt_csSup (.image (score r s (U i) t) ⟨_, h.bot⟩) (sub_lt_self _ (i.one_div_pos_of_nat (α := ℝ)))
      exact ⟨C, c, fun X x => by linarith [le_csSup b ⟨X, x, rfl⟩]⟩
    choose C c m using this
    exact ⟨C, fun i _ => c i, fun X x => by
      simpa using le_of_tendsto_of_tendsto' (h.tendsto_score_limit U X t) ((h.tendsto_score_limit U C t).add tendsto_inv) fun i => m i _ (x i trivial)⟩

theorem value_le (h' : Nearly r' s' L') (l : IsLinear r r' f g) (l' : IsLinear s s' f g) (mf : ∀ a ∈ L, f a ∈ L') (mg : ∀ b ∈ L', g b ∈ L)
    {U U'} (m : f U ≤ U') {μ v η S : ℝ} (μ0 : 0 ≤ μ) (v0 : 0 ≤ v) (lo : ∀ a, r a ≤ s a + η) (lo' : ∀ a, r' a ≤ s' a + η) (hi : s ⊤ ≤ r ⊤ + η)
    (bound : ∀ X ∈ L, ∃ B ∈ L, r (U ⊓ B) = r (U ⊓ X) ∧ r B = r X ∧ s B = s X ∧ ∀ C, f B ≤ C → μ * r B - r' C - v * (s' C - r' C) ≤ S) :
    μ * r U - r' U' - v * (s' U' - r' U') ≤ S + (4 * μ + 2) * η := by
  have a := h.left.const.tendsto
  have b := h.right.const.tendsto
  have a' := h'.left.const.tendsto
  have b' := h'.right.const.tendsto
  simpa only [limRank_const] using h.exact.value_le (U := fun _ => U) (U' := fun _ => U') (S := S) h'.exact
    (h.left.const.isLinear h'.left.const fun _ => l) (h.right.const.isLinear h'.right.const fun _ => l')
    (fun _ x i u => mf _ (x i u)) (fun _ x i u => mg _ (x i u)) (fun _ => m) μ0 v0
    (fun X => le_of_tendsto_of_tendsto' (a X) ((b X).add_const η) fun _ => lo _)
    (fun X => le_of_tendsto_of_tendsto' (a' X) ((b' X).add_const η) fun _ => lo' _)
    (le_of_tendsto_of_tendsto' (b ⊤) ((a ⊤).add_const η) fun _ => hi)
    (good := fun B => ∀ i C, f (B i) ≤ C → μ * r (B i) - r' C - v * (s' C - r' C) ≤ S)
    (fun t => by
      obtain ⟨X, x, k⟩ := h.exact.max (fun _ => U) t
      choose B m e₁ e₂ e₃ good using fun i => bound _ (x i trivial)
      exact ⟨B, good, fun i _ => m i, fun Y y => (k Y y).trans_eq (by simp only [score, limRank, Pi.inf_apply, e₁, e₂, e₃])⟩)
    fun B C good le => le_of_tendsto' ((((a B).const_mul μ).sub (a' C)).sub (((b' C).sub (a' C)).const_mul v)) fun i => good i _ (le i)

end Nearly
end SteinbergForms.Descent.Shadow
