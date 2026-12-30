import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.Defs

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function
open scoped NNReal

variable [Datum] {σ : Scale} {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] {α β γ : Type*}

section
variable {b : Map P Δ H Hs Γ G}

namespace Map.Slide.Level
variable {m : b.Slide} {f : P → α} {f' : P → β}

protected theorem radial (h : m.Level f) : m.Radial f := fun z y l => h z y (spread_of_logGap l)

protected theorem const (c : α) : m.Level fun _ => c := fun _ _ _ => rfl

protected theorem map (h : m.Level f) (F : α → β) : m.Level fun z => F (f z) := fun z y l => congrArg F (h z y l)

protected theorem map₂ (h : m.Level f) (k : m.Level f') (F : α → β → γ) : m.Level fun z => F (f z) (f' z) :=
  fun z y l => congrArg₂ F (h z y l) (k z y l)

protected theorem one [One α] : m.Level (1 : P → α) := .const _

protected theorem mul [Mul α] {f'} (h : m.Level f) (k : m.Level f') : m.Level (f * f') := h.map₂ k (· * ·)

protected theorem sup [Max α] {f'} (h : m.Level f) (k : m.Level f') : m.Level (f ⊔ f') := h.map₂ k (· ⊔ ·)

protected theorem pow [Pow α β] (h : m.Level f) (n : β) : m.Level (f ^ n) := h.map (· ^ n)

protected theorem smul [SMul β α] (h : m.Level f) (c : β) : m.Level (c • f) := h.map (c • ·)

protected theorem prod [CommMonoid α] {s : Finset β} {f : β → P → α} (h : ∀ c ∈ s, m.Level (f c)) : m.Level (∏ c ∈ s, f c) :=
  Finset.prod_induction _ _ (fun _ _ => .mul) .one h

protected theorem logWeight {c d : Map P Δ H Hs Γ G} (h : m.Level c.leaf) (k : m.Level d.leaf) (ψ) (i : σ) (g) : m.Level (logWeight c d ψ i g) :=
  fun z y l => by simp only [logWeight, graphProd, h z y l, k z y l]

end Map.Slide.Level

theorem IsTrop.level {f : P → ℝ} (h : IsTrop f) (m : b.Slide) : m.Level f := fun z y l => by
  obtain ⟨R, r⟩ := exists_region (z, m.toFun z y)
  obtain ⟨φ, k, e⟩ := h R
  rw [e (mem_region_prod.1 r).1, e (mem_region_prod.1 r).2]; clear e
  induction k with
  | unit k =>
    obtain ⟨u, k, rfl⟩ := k
    obtain ⟨_, c⟩ := m.exists_isFn k.1 z
    simpa [m.self, lg] using congrArg (fun r : ℝ≥0 => Real.logb ℓ r) (nnnorm_eq_of_spread c (fun _ => k.3 _) l).symm
  | sub _ _ x y => exact congrArg₂ (· - ·) x y
  | sup _ _ x y => exact congrArg₂ (· ⊔ ·) x y

theorem Line.level_ω (ν : Line P Δ H) (m : b.Slide) (g) : m.Level (ν.ω g) := ((ν.trop g).level m).map fun t => (ℓ : ℝ≥0) ^ t

theorem Line.level (ν : Line P Δ H) (m : b.Slide) (w) (i : σ) (g) : m.Level (ν.weight w i g) := (ν.level_ω m g).map (· ^ expo w i)

end

theorem Branch.mem_region (e : Branch P Δ H) {R z y} (m : z ∈ region P R) (l : spread (e.b.leaf z) y = 1) : e.slide.toFun z y ∈ region P R := by
  rwa [mem_region_iff_height, e.level z y l, ← mem_region_iff_height]

variable {ι κ A B : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype B] {d : κ → ℕ}

theorem IsForest.level {e : κ → Branch P Δ H} (h : IsForest e d) {c k} (n : k ≠ c) (l : d k ≤ d c) (i : σ) (g) : (e c).slide.Level ((e k).weight i g) :=
  .logWeight (fun z y _ => (h c k n l z y).1) (fun z y _ => (h c k n l z y).2) _ _ _

@[simps] def hsBranch {a b : ι} (n : a ≠ b) {ψ} (h : IsLogEdge ψ) : Branch (ι → Hs) (ι → Γ) (ι → G) where
  a := hsMap a
  b := hsMap b
  ψ := ψ
  edge := h
  slide := halfSpaceSlide b
  fixed := by simp [n]
  slide_slide := by simp
  level z y l := eq_of_forall_ge_iff fun C => by
    simp only [height_pi_le]
    refine and_congr_right' (forall_congr' fun c => ?_)
    obtain rfl | n := eq_or_ne c b
    exacts [by simp [← height_congr l], by simp [n]]

theorem isForest_hsBranch {a b : κ → ι} (n : ∀ c, a c ≠ b c) {ψ : κ → Gt → ℝ} (h : ∀ c, IsLogEdge (ψ c)) (i : Injective b)
    (l : ∀ c k, a k = b c → d c < d k) : IsForest (fun c => hsBranch (n c) (h c)) d :=
  fun c k n o _ _ => ⟨update_of_ne (fun e => (l c k e).not_ge o) .., update_of_ne (i.ne n) ..⟩

variable [TatePeriod] (B)

@[simps] def xBranch {a b : A} (n : a ≠ b) {ψ} (h : IsLogEdge ψ) : Branch (Pt A B) (ProductGroup A B) (Tr A B) where
  a := Map.x B a
  b := Map.x B b
  ψ := ψ
  edge := h
  slide := coordinateSlide B b
  fixed := by simp [n]
  slide_slide := by simp
  level z y l := eq_of_forall_ge_iff fun C => by
    simp only [height_pi_le, Sum.forall]
    refine and_congr_right' (and_congr_left' (forall_congr' fun c => ?_))
    change height (update z.x b y c) ≤ C ↔ height (z.x c) ≤ C
    obtain rfl | n := eq_or_ne c b
    exacts [by simp [← height_congr l], by simp [n]]

theorem isForest_xBranch {a b : κ → A} (n : ∀ c, a c ≠ b c) {ψ : κ → Gt → ℝ} (h : ∀ c, IsLogEdge (ψ c)) (i : Injective b)
    (l : ∀ c k, a k = b c → d c < d k) : IsForest (fun c => xBranch B (n c) (h c)) d :=
  fun c k n o z y => by simp [xBranch, i.ne n, mt (l c k) o.not_gt]

end SteinbergRankThree.Bundles
