import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Defs
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergRankThree.Descent.Copy

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter

variable {L : Lin} [Tensor L] {k : SubField L} {X Y Z W : L.Sub Unit} {ε δ η : ℝ} {S P U : Set Site}

variable (L) in
structure Spot where
  (Q R : L.Sub Unit)
  map : L.Map Unit Unit
  density : ℝ

instance : Nonempty (Spot L) := ⟨⊥, ⊥, 0, 0⟩

namespace Spot

variable (d : Spot L)

def gap (X Z : L.Sub Unit) : ℝ := d.density * rk Z + rk X * rk d.Q - 2 * rk (X ⊓ d.Q ⊓ d.map.preimage Z)

structure Sparse (k : SubField L) (S : Set Site) (ε : ℝ) : Prop where
  ne_bot : d.Q ≠ ⊥
  pos : 0 < d.density
  on_Q : On Sᶜ d.Q
  mem : k d.R
  le {Z : L.Sub Unit} : k Z → rk (d.Q ⊓ d.map.preimage Z) ≤ d.density * rk Z + ε * rk d.Q
  top : d.gap ⊤ d.R ≤ ε * rk d.Q

def Dense (k : SubField L) (ε : ℝ) (X : L.Sub Unit) : Prop := ∃ Z, k Z ∧ d.gap X Z ≤ ε * rk d.Q

def IsSupportedOn₃ (U : Set Site) : Prop := GaussianFoundations.On U d.Q ∧ GaussianFoundations.On U d.R ∧ GaussianFoundations.On U d.map.graph

theorem gap_sup_add_inf (X Y Z W) : d.gap (X ⊔ Y) (Z ⊔ W) + d.gap (X ⊓ Y) (Z ⊓ W) ≤ d.gap X Z + d.gap Y W := by
  have a := rk_sup_add_inf (X ⊓ d.Q ⊓ d.map.preimage Z) (Y ⊓ d.Q ⊓ d.map.preimage W)
  have b : X ⊓ d.Q ⊓ d.map.preimage Z ⊔ Y ⊓ d.Q ⊓ d.map.preimage W ≤ (X ⊔ Y) ⊓ d.Q ⊓ d.map.preimage (Z ⊔ W) := by
    apply sup_le <;> gcongr <;> simp
  rw [inf_inf_inf_comm, ← inf_inf_distrib_right, ← d.map.preimage_inf] at a
  unfold gap
  linarith [rk_mono b, congr(d.density * $(rk_sup_add_inf Z W)), congr($(rk_sup_add_inf X Y) * rk d.Q)]

variable {d}

theorem Dense.mono (h : d.Dense k δ X) (l : δ ≤ η) : d.Dense k η X := h.imp fun _ h => ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right l (rk_nonneg _))⟩

namespace Sparse

variable (h : d.Sparse k S ε)
include h

theorem mono (l : ε ≤ δ) : d.Sparse k S δ :=
  have := rk_nonneg d.Q
  { h with le z := (h.le z).trans (by gcongr), top := h.top.trans (by gcongr) }

theorem le_gap (u : d.IsSupportedOn₃ Pᶜ) (o : GaussianFoundations.On (S ∪ P) X) (z : k Z) : -(ε * rk d.Q) ≤ d.gap X Z := by
  have q : GaussianFoundations.On (S ∪ P)ᶜ d.Q := Set.compl_union .. ▸ GaussianFoundations.On.inter h.on_Q u.1
  have a : rk (X ⊓ d.Q ⊓ d.map.preimage Z) ≤ rk (X ⊓ d.Q) := rk_mono inf_le_left
  have b : rk (X ⊓ d.Q ⊓ d.map.preimage Z) ≤ rk (d.Q ⊓ d.map.preimage Z) := rk_mono (by order)
  rw [Indep.rk_inf (R := X) (by sites)] at a
  unfold gap; linarith [h.le z]

theorem sup_inf (u : d.IsSupportedOn₃ Pᶜ) (o : GaussianFoundations.On (S ∪ P) X) (p : GaussianFoundations.On (S ∪ P) Y) (x : d.Dense k δ X) (y : d.Dense k η Y) :
    d.Dense k (ε + δ + η) (X ⊔ Y) ∧ d.Dense k (ε + δ + η) (X ⊓ Y) := by
  obtain ⟨Z, z, a⟩ := x
  obtain ⟨W, w, b⟩ := y
  have := d.gap_sup_add_inf X Y Z W
  exact ⟨⟨_, k.sup z w, by linarith [h.le_gap u (Class.inf _ o p) (k.inf z w)]⟩,
    _, k.inf z w, by linarith [h.le_gap u (Class.sup _ o p) (k.sup z w)]⟩

theorem rational (e : 0 ≤ ε) (u : d.IsSupportedOn₃ U) (x : k X) (o : GaussianFoundations.On Uᶜ X) : d.Dense k ε X := by
  obtain ⟨q, r, g⟩ := u
  have p : GaussianFoundations.On U (d.map.preimage d.R) := Class.relPreimage _ g r
  have l : X ≤ d.map.preimage X := fun x m => by
    obtain ⟨z, ⟨g, p⟩, rfl⟩ := (map_inf_pow (f := .fst) (show Indep d.map.graph X by sites)).ge
      ⟨⟨Sum.elim x (d.map x), Lin.Map.mem_graph.2 rfl, by simp⟩, X.pow_unit.ge m⟩
    have := mem_pow.1 p (.inr ())
    have g := Lin.Map.mem_graph.1 g
    simp_all [Function.comp_def]
  refine ⟨X ⊓ d.R, k.inf x h.mem, le_trans (b := rk X * d.gap ⊤ d.R) ?_ ?_⟩
  · have a : X ⊓ (d.Q ⊓ d.map.preimage d.R) ≤ X ⊓ d.Q ⊓ d.map.preimage (X ⊓ d.R) := by rw [d.map.preimage_inf]; order
    have a := rk_mono a
    rw [Indep.rk_inf (R := X) (by sites)] at a
    rw [gap, gap, Indep.rk_inf (R := X) (Q := d.R) (by sites), top_inf_eq, rk_top, Nat.card_unique, Nat.cast_one]
    linarith
  · have := rk_nonneg X
    grw [h.top]
    exact mul_le_of_le_one_left (mul_nonneg e (rk_nonneg _)) (rk_le_one X)

theorem exists_spread (u : d.IsSupportedOn₃ Pᶜ) : ∃ s : Spread k S P ε, ∀ X, GaussianFoundations.On (S ∪ P) X → d.Dense k ε X → s.Dense k X := by
  obtain ⟨q, -, g⟩ := u
  have o : GaussianFoundations.On (S ∪ P)ᶜ d.Q := by have := h.on_Q; sites
  refine ⟨⟨d.Q, d.map, d.density, h.ne_bot, h.pos, o, g, h.le⟩, fun X x ⟨Z, z, l⟩ => ⟨Z, z, ?_⟩⟩
  rw [gap] at l
  dsimp only
  rw [excess_eq_rank_sub_rank_inf₂, Indep.rk_inf (R := X) (Q := d.Q) (by sites)]; linarith

end Sparse

end Spot

def IsDense (l : Filter ℕ) (k : SubField L) (d : ℕ → Spot L) (X : ℕ → L.Sub Unit) : Prop := ∀ ε > 0, ∀ᶠ n in l, (d n).Dense k ε (X n)

variable {l : Filter ℕ} {d : ℕ → Spot L} {X Y : ℕ → L.Sub Unit} (h : ∀ ε > 0, ∀ᶠ n in l, (d n).Sparse k S ε)
include h

theorem IsDense.inf (x : IsDense l k d X) (y : IsDense l k d Y) (u : ∀ n, (d n).IsSupportedOn₃ Pᶜ) (o : ∀ n, On (S ∪ P) (X n))
    (p : ∀ n, On (S ∪ P) (Y n)) : IsDense l k d (X ⊓ Y) := fun ε e => by
  replace e : 0 < ε / 3 := by positivity
  filter_upwards [h _ e, x _ e, y _ e] with n h x y
  exact add_thirds ε ▸ (h.sup_inf (u n) (o n) (p n) x y).2

end SteinbergRankThree.Descent.Copy
