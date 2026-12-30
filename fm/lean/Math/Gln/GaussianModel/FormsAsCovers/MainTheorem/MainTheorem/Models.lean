import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.ModelMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Gradings.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.Majorant

noncomputable section
noncomputable abbrev FormsAsCovers.Summit.legUnit : ℝ := 2 * Real.log 2

theorem FormsAsCovers.Summit.legUnit_mem : legUnit ∈ Set.Icc 1 2 :=
  ⟨by linarith [Real.one_sub_inv_le_log_of_pos two_pos, show legUnit = 2 * Real.log 2 from rfl], by linarith [Real.log_le_sub_one_of_pos two_pos, show legUnit = 2 * Real.log 2 from rfl]⟩

theorem FormsAsCovers.Summit.legUnit_pos : 0 < legUnit := one_pos.trans_le legUnit_mem.1
theorem FormsAsCovers.Summit.le_legUnit {x : ℝ} (p : 0 ≤ x) : x ≤ legUnit * x := le_mul_of_one_le_left p legUnit_mem.1

namespace FormsAsCovers.Summit.Main.Choices
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology Fibres
open Real (exp log)
open Twin (π)

variable {G : Given} (C : Choices G)

abbrev bandData := C.classes.kit
abbrev total := C.atlases.one.model
abbrev square := C.atlases.above.model

abbrev One := (C.T.P × ℝ) × ℝ
abbrev one := C.total.line.line

abbrev Two := (((Twin C.T.under × ℝ) × ℝ) × ℝ) × ℝ
abbrev two := C.square.line.line.line.line

abbrev Top := (C.Two × ℝ) × ℝ
abbrev top := C.two.line.line.finalBaseChange.model

abbrev twin (q : C.Two) : Twin C.T.under := q.1.1.1.1
abbrev down (q : C.Top) : C.Two := q.1.1
abbrev side (i : Fin 2) (q : C.Two) : C.One := ((π i (C.twin q), ![q.1.1.1.2, q.1.2] i), ![q.1.1.2, q.2] i)
abbrev nearLine (i : Fin 2) (q : C.Top) : ℝ := ![q.1.2, q.2] i
abbrev place (i : Fin 2) (q : C.Top) : C.T.P := π i (C.twin (C.down q))

abbrev fast (p : C.T.P) : ℝ := (C.pr p).det.z
abbrev slow (p : C.T.P) : ℝ := (C.pr p).det.mirror.z

def points (i : Fin 2) (q : C.Top) : ℝ := max (C.side i q.1.1).1.2 0 + max (C.side i q.1.1).2 0 + max (C.nearLine i q) 0

def farPoints (i : Fin 2) (q : C.Top) : ℝ := max (C.side i q.1.1).1.2 0 + max (C.side i q.1.1).2 0

def pencils : C.Top → ℝ := (C.fast + C.slow) ∘ C.place 0 + C.points 0 + C.points 1

abbrev signs : Finset ℂ := {1, .I}

abbrev axes₁ : Fin 3 → C.One → ℝ := ![(·.2) ⊔ 0, (·.1.2) ⊔ 0, (C.slow ·.1.1)]
abbrev axes₂ : Fin 5 → C.Two → ℝ := ![(·.2) ⊔ 0, (·.1.2) ⊔ 0, (·.1.1.2) ⊔ 0, (·.1.1.1.2) ⊔ 0, fun q => C.slow (π 0 (C.twin q))]

class HasGrids : Prop where
  one : C.total.IsGrid C.fast ![C.slow]
  two : C.square.IsGrid (C.fast ∘ π 0) ![C.slow ∘ π 0]

theorem lifting_total : Lifting C.total C.one (·.1.1) := (Lifting.toLine _).andThen (.toLine _)
theorem lifting_side (i) : Lifting C.one C.two (C.side i) :=
  have h i : Lifting C.total C.square (π i) := ⟨⟨C.atlases.above.over.hom i⟩, fun _ m => Twin.unit m i⟩
  match i with | 0 => (h 0).line.line.skip | 1 => (h 1).skip.line.line
theorem lifting_down : Lifting C.two C.top C.down := ((Lifting.toLine _).andThen (.toLine _)).andThen (σ := id) ⟨⟨Model.Over.toModel _⟩, fun _ => id⟩

theorem family : Infinity.True.IsFamily C.pr := ⟨C.T.places.chains, C.T.places.dets, _, C.T.pos, fun p => (C.T.mem_pairs p).1⟩

theorem unit_far : (fun q : C.One => q.1.2) ∈ units C.One := (Lifting.toLine C.total.line).unit _ Lifting.unit_snd

variable [C.HasGrids]

abbrev oneFactorWithLines (a : signs) : FactorWithLines C.pr C.total C.one where
  σ := (·.1.1)
  l := [(Prod.fst, a)]
  spare := [Prod.snd]
  s := C.axes₁
  i := 2
  lifting := C.lifting_total
  factors := have h := C.lifting_total.family C.family
    ⟨C.lifting_total.pulls, h, List.forall_mem_singleton.2 Lifting.unit_snd, List.forall_mem_singleton.2 ⟨(Lifting.toLine C.total.line).pulls, C.unit_far, h, fun _ => rfl, a.2⟩⟩
  few := by simp
  isSpare := C.atlases.spare.1.line.line
  grid := HasGrids.one.line.line |> Eq.subst (motive := C.one.IsGrid _) (by ext1 i; fin_cases i <;> rfl)
  slow := rfl
  coords := List.forall_mem_cons.2 ⟨⟨1, by decide, rfl⟩, List.forall_mem_singleton.2 ⟨0, by decide, rfl⟩⟩

abbrev wings (a : Fin 2 → signs) : FactorWithLines C.pr C.total C.two where
  σ q := π 0 (C.twin q)
  l := [((C.side 0 · |>.1), a 0), ((C.side 1 · |>.1), a 1)]
  spare := [(C.side 0 · |>.2), (C.side 1 · |>.2)]
  s := C.axes₂
  i := 4
  lifting := C.lifting_total.andThen (C.lifting_side 0)
  factors := by
    have h i := (C.lifting_total.andThen (C.lifting_side i)).family C.family
    exact ⟨(C.lifting_total.andThen (C.lifting_side 0)).pulls, h 0,
      (List.forall_mem_map (f := fun i q => (C.side i q).2) (l := [0, 1])).2 fun i _ => (C.lifting_side i).unit _ Lifting.unit_snd,
      (List.forall_mem_map (f := fun i => (fun q => (C.side i q).1, (a i).1)) (l := [0, 1])).2 fun i _ => ⟨((Lifting.toLine _).andThen (C.lifting_side i)).pulls,
        (C.lifting_side i).unit _ C.unit_far, h i, fun q => match i with | 0 => rfl | 1 => congrArg Prod.fst (C.twin q).same.symm, (a i).2⟩⟩
  few := le_rfl
  isSpare := (C.atlases.spare.2.square _).line.line.line.line
  grid := HasGrids.two.line.line.line.line |> Eq.subst (motive := C.two.IsGrid _) (by ext1 i; fin_cases i <;> rfl)
  slow := rfl
  coords := List.forall_mem_cons.2 ⟨⟨3, by decide, rfl⟩, List.forall_mem_cons.2 ⟨⟨1, by decide, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨2, by decide, rfl⟩, List.forall_mem_singleton.2 ⟨0, by decide, rfl⟩⟩⟩⟩

abbrev dim : ℕ := (fun {d} (_ : Summit.Model C.Top d) => d) C.top

structure FilterPositions where
  weights : Weights
  recovers (f) : C.recurrence.Holds C.Fr f → weights.Recovers f
  (y₀ y₁ : ℝ)
  rational : ∃ a b : ℚ, y₀ = a ∧ y₁ = b
  near : |y₀| ≤ 1 / 2
  avoids : ∀ y ∈ [y₀, y₁], ∀ 𝔭 ∈ C.S, ∀ j : ℤ, 4 * C.η ≤ |y - j * log (GaussianFoundations.Ideles.pnorm 𝔭)|

variable {C} (A : C.FilterPositions) (a : Fin 2 → signs)

namespace FilterPositions

abbrev profiles : Products.Profiles := C.tower.towerLevels.profiles (|A.y₁| + 1)

abbrev basic (i : Fin 2) := FactorWithLines.basic C.bandData A.weights A.y₀ A.y₁ fun s D => ((C.oneFactorWithLines (a i)).plan (C.side i ∘ C.down) C.bandData).test C.dim s (D ∘ C.place i)

structure Enough (𝓛 : Set (ℕ → PolarisedTester C.Top)) : Prop where
  plain : A.basic a 0 none ∈ 𝓛
  signed (i) : ∀ x ∈ thetas (C.tower.towerLevels.X i).toGraphs, ∀ᶠ ε in 𝓝[>] 0, A.basic a 0 (some (x.2, ε)) ∈ 𝓛

variable (C) in
abbrev towerLevels (i : Fin 2) := have h := (C.lifting_total.andThen (C.lifting_side i)).andThen C.lifting_down; C.tower.towerLevels.pull (σ := C.place i) h.pulls h.unit

abbrev First := Flight C.dim C.N G.φ C.recurrence (towerLevels C 1) ((C.oneFactorWithLines (a 1)).plan (C.side 1 ∘ C.down) C.bandData) (|A.y₁| + 1) .univ

structure FarTestFamily (𝓛 : Set (ℕ → PolarisedTester C.Top)) where
  first : Flight C.dim C.N G.φ C.recurrence (towerLevels C 1) ((C.oneFactorWithLines (a 1)).plan (C.side 1 ∘ C.down) C.bandData) (|A.y₁| + 1) .univ
  second : Flight C.dim C.N G.φ C.recurrence (towerLevels C 0) ((C.oneFactorWithLines (a 0)).plan (C.side 0 ∘ C.down) C.bandData) (|A.y₁| + 1) 𝓛
  both : Flight C.dim C.N G.φ C.recurrence (towerLevels C 0) ((C.wings a).plan C.down C.bandData) (|A.y₁| + 1) .univ
  plain : A.profiles.Ψ
  test_plain : both.test plain.1 = ((Grand.fdeg G.n : ℝ) / ∫ t, C.bandData.window (Grand.frank G.n) t) •
    FactorWithLines.basic C.bandData A.weights A.y₀ A.y₁ (fun s D => ((C.wings a).plan C.down C.bandData).test C.dim s (D ∘ C.place 0)) none

end FilterPositions

variable (C) in
structure Frame (Q : Fin 2 → C.T.P → ℝ) (H : (Summit.convex C.Top).Convex) where
  ι : Type
  countable : Countable ι
  frame : Products.Lat.Frame ι C.top H
  L : ι → ℕ
  (N N' c : ι → ℝ)
  pad : Fibres.Padding C.top C.pencils (C.slow ∘ C.place 0)
  pos (n) : 0 < N n ∧ 0 < N' n ∧ 0 < c n
  rational (n) : ∃ a b : ℚ, N n = a ∧ N' n = b
  lim : Tendsto (fun n => (L n, N n)) frame.𝒰 (atTop.curry atTop)
  small : Tendsto c frame.𝒰 (𝓝 0)
  early : ∃ γ : ℕ → ℝ, (∀ L, 0 < γ L) ∧ c = γ ∘ L
  between : Tendsto (fun n => N n / N' n) frame.𝒰 (𝓝 0) ∧ Tendsto (fun n => N' n / (exp (L n / 9) * N n)) frame.𝒰 (𝓝 0)
  one (n) : (frame.one.deg n).1 = Q 1 ∘ C.place 1 + (N n • C.farPoints 1 + N' n • (C.nearLine 1 ⊔ 0))
  two (n) : (frame.two.deg n).1 = Q 0 ∘ C.place 0 + (N n • C.farPoints 0 + N' n • (C.nearLine 0 ⊔ 0))
  fast (n) : (frame.fast.deg n).1 = (legUnit * N' n) • C.fast ∘ C.place 0
  slow (n) : (frame.slow.deg n).1 = (legUnit * ⌈exp (L n / 9)⌉₊ * N n) • C.slow ∘ C.place 0
  edge : ℕ → C.Top → ℝ
  edge_le : ∃ K > (0 : ℝ), ∀ L, (IsConvex (edge L) ∧ 0 ≤ edge L) ∧ C.top.Pseudo (K • (C.fast + C.slow) ∘ C.place 0 - edge L)
  round : ∃ R : C.T.P × ℝ → ℝ, IsConvex R ∧ 0 ≤ R ∧
    ∀ n, (frame.round n).1 = (R + N' n • C.classes.near.Z ∘ Prod.map (Exact.place C.k 0) id) ∘ (fun q => (C.place 0 q, C.nearLine 0 q)) + N' n • edge (L n)
  rest (n) : (frame.rest n).1 = pad.tiny (L n) + N n • pad.wall (L n) + c n • H.1

variable {A a} {Q : Fin 2 → C.T.P → ℝ} {H : (Summit.convex C.Top).Convex} (F : C.Frame Q H) {𝓛 : Set (ℕ → PolarisedTester C.Top)} (Φ : A.FarTestFamily a 𝓛)

namespace Frame

def Has (p : Fibres.Padding C.top C.pencils (C.slow ∘ C.place 0)) : Prop := ∀ L, IsConvex (F.pad.tiny L - p.tiny L) ∧ IsConvex (F.pad.wall L - p.wall L)

def scaled (k : ℕ) (t : ℕ → PolarisedTester C.Top) (n : F.ι) : Transport.Test H := (legUnit * ⌈exp (F.L n / 9)⌉₊ * F.N n ^ (k + 1)) • t (F.L n) H

def τ₁ (ψ : A.profiles.Ψ) := F.scaled 2 (Φ.first.test ψ.1)
def t₂ (ψ : A.profiles.Ψ) := F.scaled 2 (Φ.second.test ψ.1)
def τ₂ (ψ : A.profiles.Ψ) := F.scaled 4 (Φ.both.test ψ.1)

end Frame

variable (C) in
abbrev polytope (Θ : Robustness.Polytopes.Thetas G.n) (r : ℝ) (j : ℕ) : C.T.P → ℝ := r • Θ.Q (fun p => (C.pr p).chain) j

end FormsAsCovers.Summit.Main.Choices
