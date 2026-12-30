import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TameLines

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set MeasureTheory

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {p : Polarisation P Γ} {I : Type}

variable (P Γ H) in
def verticalFunctions : AddSubgroup (H → P → ℝ) := ⟨⟨⟨{δ | IsVertical Γ δ}, IsVertical.add⟩, IsVertical.zero⟩, IsVertical.neg⟩

theorem isVertical_val (δ : verticalFunctions P Γ H) : IsVertical Γ δ.1 := δ.2

instance : Lattice (verticalFunctions P Γ H) := Subtype.lattice (fun _ _ => IsVertical.sup) fun _ _ => IsVertical.inf

@[simp] theorem verticalFunctions_sup (δ ε : verticalFunctions P Γ H) : (δ ⊔ ε).1 = δ.1 ⊔ ε.1 := rfl

@[simp] theorem verticalFunctions_inf (δ ε : verticalFunctions P Γ H) : (δ ⊓ ε).1 = δ.1 ⊓ ε.1 := rfl

variable (H p) in
structure Code where
  line : Line P Γ H
  α : Set ℕ
  Z : α → Set H
  θ : α → P → Cl
  out : ∃ a b c d e f, (Sect.mk line α Z θ a b c d e f).line.Tame p

variable (H p) in
abbrev Gen : Type := Code H p ⊕ ℤ

def Gen.sect : Gen H p → Sect P Γ H
  | .inl ⟨μ, α, Z, θ, h⟩ => ⟨μ, α, Z, θ, h.fst, h.snd.fst, h.snd.snd.fst, h.snd.snd.snd.fst, h.snd.snd.snd.snd.fst, h.snd.snd.snd.snd.snd.fst⟩
  | .inr n => .const P Γ H n

theorem Gen.tame : ∀ c : Gen H p, c.sect.line.Tame p | .inl ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h | .inr _ => tame_vert ..

theorem Sect.exists_gen [IsFoliation P Γ H] (s : Sect P Γ H) (h : s.line.Tame p) :
    ∃ c : Gen H p, (c.sect.line = s.line ∧ s.supp ⊆ c.sect.supp) ∧ ∀ a, ∃ b, c.sect.Z a = s.Z b ∧ c.sect.θ a = s.θ b := by
  lamination_instances P Γ H
  let A := {a // (s.Z a).Nonempty ∧ Nonempty P}
  have : Countable A := Set.Countable.to_subtype (s := {a | _}) <| .mono (fun a ⟨⟨g, m⟩, ⟨z⟩⟩ => by
    obtain ⟨n, k⟩ := exists_mem_compactCovering g
    obtain ⟨R, r⟩ := exists_region z
    exact mem_iUnion.2 ⟨(R, ⌊lg (s.θ a z)⌋, n), ⟨g, m, k⟩, z, r, Int.floor_le _⟩)
    (countable_iUnion fun c : ℕ × ℤ × ℕ => (s.small c.1 c.2.1 (isCompact_compactCovering H c.2.2)).countable)
  obtain ⟨f, i⟩ := exists_injective_nat A
  let e := Equiv.ofInjective f i
  refine ⟨.inl ⟨s.line, range f, fun a => s.Z (e.symm a), fun a => s.θ (e.symm a), fun _ => s.measurable _, fun _ => s.unit _, s.le, fun γ => ?_,
    fun R T _ c => (s.small R T c).preimage (Subtype.val_injective.comp e.symm.injective).injOn,
    fun a b c d => e.symm.injective (Subtype.ext (s.apart a b c d)), h⟩,
    ⟨rfl, fun x ⟨a, k⟩ => ⟨e ⟨a, ⟨_, k.1⟩, ⟨x.2⟩⟩, by simpa [Gen.sect] using k⟩⟩, fun _ => ⟨_, rfl, rfl⟩⟩
  obtain ⟨π, k⟩ := s.permutes γ
  exact ⟨e.permCongr (π.subtypeEquiv (by simp [k])), fun a => by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]; exact k _⟩

variable (H p I) in
abbrev Scalars : Type := MvPolynomial (Gen H p ⊕ I × Fin 2) ℚ

inductive Rep : Scalars H p I → Sect P Γ H → Prop
  | gen (c : Gen H p) : Rep (.X (.inl c)) c.sect
  | one {δ : H → P → ℝ} (h : IsVertical Γ δ) (l : ∀ g z, 0 ≤ δ g z) : Rep 1 (.one h l)
  | mul {x y : Scalars H p I} {s t : Sect P Γ H} : Rep x s → Rep y t → Rep (x * y) (s.mul t)

theorem Rep.tame {x : Scalars H p I} {s} (h : Rep x s) : s.line.Tame p := by
  induction h with
  | gen c => exact c.tame
  | one => exact tame_vert ..
  | mul _ _ a b => exact a.add b

def IsUnitOn (x : Scalars H p I) (μ : Line P Γ H) (A : Set (H × P)) : Prop := ∃ s, Rep x s ∧ s.line = μ ∧ A ⊆ s.supp

variable (I) in
theorem Sect.exists_isUnitOn [IsFoliation P Γ H] (s : Sect P Γ H) (t : s.line.Tame p) : ∃ x : Scalars H p I, IsUnitOn x s.line s.supp :=
  let ⟨c, h, _⟩ := s.exists_gen t; ⟨_, _, .gen c, h⟩

namespace IsUnitOn

variable {x y : Scalars H p I} {μ ν : Line P Γ H} {A B : Set (H × P)}

theorem one {δ : H → P → ℝ} (h : IsVertical Γ δ) (l : ∀ g z, 0 ≤ δ g z) : IsUnitOn (1 : Scalars H p I) (vert Γ δ) {x | δ x.1 x.2 = 0} :=
  ⟨_, .one h l, rfl, by simp⟩

theorem const (n : ℤ) : IsUnitOn (.X (.inl (.inr n)) : Scalars H p I) (vert Γ fun _ _ => n) univ := ⟨_, .gen _, rfl, (Sect.supp_const n).ge⟩

theorem mul : IsUnitOn x μ A → IsUnitOn y ν B → IsUnitOn (x * y) (μ + ν) (A ∩ B) := by
  rintro ⟨s, a, rfl, h⟩ ⟨t, b, rfl, k⟩; exact ⟨_, a.mul b, rfl, s.supp_mul t ▸ inter_subset_inter h k⟩

theorem mono (h : IsUnitOn x μ A) (s : B ⊆ A) : IsUnitOn x μ B := h.imp fun _ k => ⟨k.1, k.2.1, s.trans k.2.2⟩

end IsUnitOn

variable (H p I) in
abbrev LinePencilWeight : Type := Line.tame H p × (I → ℤ)

open Classical in
def LinePencilWeight.pencil (i : I) : LinePencilWeight H p I := (0, Pi.single i 1)

@[simp] theorem LinePencilWeight.pencil_fst (i) : (pencil i : LinePencilWeight H p I).1 = 0 := rfl

@[simp] theorem LinePencilWeight.pencil_snd [DecidableEq I] (i) : (pencil i : LinePencilWeight H p I).2 = Pi.single i 1 := by unfold pencil; convert rfl

inductive IsMonomial : LinePencilWeight H p I → Scalars H p I → Prop
  | rep {x : Scalars H p I} {s : Sect P Γ H} (h : Rep x s) : IsMonomial (⟨s.line, h.tame⟩, 0) x
  | pencil (i : I) (k : Fin 2) : IsMonomial (.pencil i) (.X (.inr (i, k)))
  | mul {μ ν : LinePencilWeight H p I} {x y : Scalars H p I} : IsMonomial μ x → IsMonomial ν y → IsMonomial (μ + ν) (x * y)

theorem IsUnitOn.isMonomial {μ : Line.tame H p} {x : Scalars H p I} {A} : IsUnitOn x μ A → IsMonomial (μ, 0) x := by
  obtain ⟨μ, _⟩ := μ; rintro ⟨s, h, rfl, -⟩; exact .rep h

inductive IsNet : {n : ℕ} → LinePencilWeight H p I → (Fin n → Scalars H p I) → Prop
  | sectionSystem (W : BasePointFreeSections P Γ H) (t : W.line.Tame p) {x : Fin W.m → Scalars H p I} : (∀ c, Rep (x c) (W.sect c)) → IsNet (⟨W.line, t⟩, 0) x
  | pencil (i : I) : IsNet (.pencil i) fun k : Fin 2 => .X (.inr (i, k))

theorem exists_isNet {ι : Type*} [Finite ι] {μ : Line.tame H p} {x : ι → Scalars H p I} {A : ι → Set (H × P)} (h : ∀ a, IsUnitOn (x a) μ (A a))
    (k : ∀ z, ∃ a, z ∈ A a) : ∃ (n : ℕ) (e : Fin n → ι), IsNet (μ, 0) fun c => x (e c) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  choose s r l u using h
  exact ⟨m, e.symm, .sectionSystem ⟨μ, m, fun c => s (e.symm c), fun _ => l _, fun z => (e.symm.surjective.exists.1 (k z)).imp fun _ m => u _ m⟩ μ.2 fun _ => r _⟩

variable (I) in
theorem Line.Nef.exists_isUnitOn [IsFoliation P Γ H] {μ : Line P Γ H} (n : μ.Nef) (t : μ.Tame p) :
    ∃ (n : ℕ) (x : Fin n → Scalars H p I) (A : Fin n → Set (H × P)), (∀ c, IsUnitOn (x c) μ (A c)) ∧ ∀ z, ∃ c, z ∈ A c := by
  obtain ⟨W, rfl⟩ := n
  choose x h using fun c => (W.sect c).exists_isUnitOn I (W.line_sect c ▸ t)
  exact ⟨_, x, _, fun c => W.line_sect c ▸ h c, W.cover⟩

end SteinbergRankThree.Bundles
