import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Defs

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set Filter MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {P Γ H P' Γ' H' : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  [Leaf P'] [Group Γ'] [MulAction Γ' P'] [TopologicalSpace H'] [MeasureSpace H'] [MulAction Γ' H'] {δ ε : H → P → ℝ} {α : Type*}
  {μ ν : Line P Γ H} {A B : Set (H × P)} {p : Polarisation P Γ}

namespace IsVertical

theorem map₂ (a : IsVertical Γ δ) (b : IsVertical Γ ε) (F : ℝ → ℝ → ℝ) (t : ∀ g, IsTrop fun z => F (δ g z) (ε g z)) :
    IsVertical Γ fun g z => F (δ g z) (ε g z) :=
  ⟨by simp [a.smul, b.smul], fun R => (a.step R).map₂ (b.step R) fun x y z => F (x z) (y z), t⟩

protected theorem intCast (n : ℤ) : IsVertical Γ fun (_ : H) (_ : P) => (n : ℝ) := ⟨by simp, fun _ => .const _, fun _ => .intCast n⟩
protected theorem natCast (n : ℕ) : IsVertical Γ fun (_ : H) (_ : P) => (n : ℝ) := ⟨by simp, fun _ => .const _, fun _ => .natCast n⟩
protected theorem zero : IsVertical Γ fun (_ : H) (_ : P) => 0 := ⟨by simp, fun _ => .const _, fun _ => .zero⟩
protected theorem one : IsVertical Γ fun (_ : H) (_ : P) => 1 := ⟨by simp, fun _ => .const _, fun _ => .one⟩

variable (a : IsVertical Γ δ) (b : IsVertical Γ ε)

section
include a b
protected theorem add : IsVertical Γ fun g z => δ g z + ε g z := a.map₂ b _ fun g => (a.trop g).add (b.trop g)
protected theorem sub : IsVertical Γ fun g z => δ g z - ε g z := a.map₂ b _ fun g => (a.trop g).sub (b.trop g)
protected theorem sup : IsVertical Γ fun g z => δ g z ⊔ ε g z := a.map₂ b _ fun g => (a.trop g).sup (b.trop g)
protected theorem inf : IsVertical Γ fun g z => δ g z ⊓ ε g z := a.map₂ b _ fun g => (a.trop g).inf (b.trop g)
end

section
include a
protected theorem neg : IsVertical Γ fun g z => -δ g z := by simpa using IsVertical.zero.sub a
theorem int_mul (n : ℤ) : IsVertical Γ fun g z => n * δ g z := a.map₂ a (fun x _ => n * x) fun g => (a.trop g).int_mul n
theorem nat_mul (n : ℕ) : IsVertical Γ fun g z => n * δ g z := by simpa using a.int_mul n
end

protected theorem sum {s : Finset α} {δ : α → H → P → ℝ} (h : ∀ a ∈ s, IsVertical Γ (δ a)) : IsVertical Γ fun g z => ∑ a ∈ s, δ a g z := by
  simp only [← Finset.sum_apply]; exact Finset.sum_induction δ (IsVertical Γ) (fun _ _ => .add) .zero h

end IsVertical

macro "vertical" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact IsVertical.zero | exact IsVertical.one | apply IsVertical.natCast | apply IsVertical.intCast | apply IsVertical.add
  | apply IsVertical.sub | apply IsVertical.sup | apply IsVertical.inf | apply IsVertical.neg | apply IsVertical.nat_mul | apply IsVertical.int_mul
  | (apply IsVertical.sum; intro _ _) | solve_by_elim (maxDepth := 2) -constructor)

@[simp] theorem factor_vert (γ z) : (vert Γ δ).factor γ z = 1 := by unfold vert; split <;> rfl

@[simp] theorem log_vert (h : IsVertical Γ δ) : (vert Γ δ).log = δ := by simp [vert, h]

@[simp] theorem vert_zero : vert Γ (fun (_ : H) (_ : P) => 0) = 0 := by ext <;> simp [IsVertical.zero]

theorem vert_add (a : IsVertical Γ δ) (b : IsVertical Γ ε) : vert Γ (fun g z => δ g z + ε g z) = vert Γ δ + vert Γ ε := by ext <;> simp [a, b, a.add b]

theorem vert_sub (a : IsVertical Γ δ) (b : IsVertical Γ ε) : vert Γ (fun g z => δ g z - ε g z) = vert Γ δ - vert Γ ε := by ext <;> simp [a, b, a.sub b]

theorem vert_neg (a : IsVertical Γ δ) : vert Γ (fun g z => -δ g z) = -vert Γ δ := by ext <;> simp [a, a.neg]

theorem vert_int_mul (a : IsVertical Γ δ) (n : ℤ) : vert Γ (fun g z => n * δ g z) = n • vert Γ δ := by ext <;> simp [a, a.int_mul n]

theorem vert_nat_mul (a : IsVertical Γ δ) (n : ℕ) : vert Γ (fun g z => n * δ g z) = n • vert Γ δ := by simpa using vert_int_mul a n

theorem vert_sum {s : Finset α} {δ : α → H → P → ℝ} (h : ∀ a ∈ s, IsVertical Γ (δ a)) : vert Γ (fun g z => ∑ a ∈ s, δ a g z) = ∑ a ∈ s, vert Γ (δ a) := by
  ext <;> simp +contextual [h, IsVertical.sum h]

namespace Line

theorem isVertical (h : ∀ γ z, μ.factor γ z = 1) : IsVertical Γ μ.log := ⟨fun γ g z => by simpa [h] using μ.keeps γ⁻¹ g z, μ.step, μ.trop⟩

theorem vert_log (h : ∀ γ z, μ.factor γ z = 1) : vert Γ μ.log = μ := by ext <;> simp [isVertical h, h]

variable (μ)

theorem log_smul (γ : Γ) (g z) : μ.log (γ • g) (γ • z) = lg (μ.factor γ (γ • z)) + μ.log g z := by simpa using (μ.keeps γ (γ • g) (γ • z)).symm

theorem exists_le (R) {C : Set H} (c : IsCompact C) : ∃ T, ∀ g ∈ C, ∀ z ∈ region P R, |μ.log g z| ≤ T := by
  simpa using ((μ.step R).eventually c subset_rfl (l := atTop) (fun T f => ∀ z, |f z| ≤ T) fun g _ =>
    let ⟨T, l⟩ := (μ.trop g).exists_le R; (eventually_ge_atTop T).mono fun _ k z => (l z z.2).trans k).exists

@[simp] theorem ω_pos (g z) : 0 < μ.ω g z := NNReal.rpow_pos ell_pos
@[simp] theorem ω_ne_zero (g z) : μ.ω g z ≠ 0 := (μ.ω_pos g z).ne'
@[simp] theorem ω_zero (g z) : (0 : Line P Γ H).ω g z = 1 := by simp [ω]
@[simp] theorem ω_add (g z) : (μ + ν).ω g z = μ.ω g z * ν.ω g z := NNReal.rpow_add ell_pos.ne' _ _
@[simp] theorem ω_neg (g z) : (-μ).ω g z = (μ.ω g z)⁻¹ := NNReal.rpow_neg _ _

theorem keeps_ω (γ : Γ) (g z) : ‖μ.factor γ z‖₊ * μ.ω (γ⁻¹ • g) (γ⁻¹ • z) = μ.ω g z := by
  rw [ω, ω, ← μ.keeps γ g z, NNReal.rpow_add ell_pos.ne', rpow_logNorm (by simp)]

end Line

namespace Sect

variable (s t : Sect P Γ H)

theorem smul_mem {x} (h : x ∈ s.supp) (γ : Γ) : γ • x ∈ s.supp := by
  obtain ⟨e, k⟩ := s.permutes γ
  obtain ⟨a, m, h⟩ := h
  exact ⟨e a, by simpa [(k a).1], by simp [(k a).2, logNorm_mul₃, (s.unit a).3, Line.log_smul, h]⟩

@[simp] theorem smul_mem_iff {x} {γ : Γ} : γ • x ∈ s.supp ↔ x ∈ s.supp := ⟨fun h => by simpa using s.smul_mem h γ⁻¹, (s.smul_mem · γ)⟩

@[simps] def mul : Sect P Γ H where
  line := s.line + t.line
  α := s.α × t.α
  Z a := s.Z a.1 ∩ t.Z a.2
  θ a z := s.θ a.1 z * t.θ a.2 z
  measurable _ := (s.measurable _).inter (t.measurable _)
  unit _ := (s.unit _).mul (t.unit _)
  le m z := (logNorm_mul₃ ((s.unit _).3 z) ((t.unit _).3 z)).trans_le (add_le_add (s.le m.1 z) (t.le m.2 z))
  permutes γ := by
    obtain ⟨e, h⟩ := s.permutes γ
    obtain ⟨f, k⟩ := t.permutes γ
    exact ⟨e.prodCongr f, fun a => by simp [h, k, smul_set_inter, mul_mul_mul_comm]⟩
  small R T C c := by
    obtain ⟨x, h⟩ := s.line.exists_le R c
    obtain ⟨y, k⟩ := t.line.exists_le R c
    refine ((s.small R (T - y) c).prod (t.small R (T - x) c)).subset fun a ⟨⟨g, m, n⟩, z, r, l⟩ => ?_
    rw [logNorm_mul₃ ((s.unit _).3 z) ((t.unit _).3 z)] at l
    exact ⟨⟨⟨g, m.1, n⟩, z, r, by linarith [t.le m.2 z, le_of_abs_le (k g n z r)]⟩, ⟨g, m.2, n⟩, z, r, by linarith [s.le m.1 z, le_of_abs_le (h g n z r)]⟩
  apart {a b g z} m n h k := by
    rw [logNorm_mul₃ ((s.unit _).3 z) ((t.unit _).3 z), Line.log_add] at h k
    exact Prod.ext (s.apart (z := z) m.1 n.1 (by linarith [t.le m.2 z]) (by linarith [t.le n.2 z]))
      (t.apart (z := z) m.2 n.2 (by linarith [s.le m.1 z]) (by linarith [s.le n.1 z]))

@[simp] theorem supp_mul : (s.mul t).supp = s.supp ∩ t.supp := by
  have e a b z := logNorm_mul₃ ((s.unit a).3 z) ((t.unit b).3 z)
  refine Set.ext fun x => ⟨fun ⟨a, m, h⟩ => ?_, fun ⟨⟨a, m, h⟩, b, n, k⟩ => ⟨(a, b), ⟨m, n⟩, (e a b _).trans (congrArg₂ _ h k)⟩⟩
  have := (add_eq_add_iff_eq_and_eq (s.le m.1 x.2) (t.le m.2 x.2)).1 ((e _ _ _).symm.trans h)
  exact ⟨⟨_, m.1, this.1⟩, _, m.2, this.2⟩

@[simps] def one (h : IsVertical Γ δ) (p : ∀ g z, 0 ≤ δ g z) : Sect P Γ H where
  line := vert Γ δ
  α := Unit
  Z _ := univ
  θ _ _ := 1
  measurable _ := .univ
  unit _ := .one
  le := by simp [h, p]
  permutes _ := ⟨.refl _, by simp⟩
  small _ _ _ _ := toFinite _
  apart := by simp

@[simp] theorem supp_one (h : IsVertical Γ δ) (p) : (one h p).supp = {x | δ x.1 x.2 = 0} :=
  Set.ext fun x => show (∃ _ : Unit, _) ↔ _ by simp [h, eq_comm]

variable (P Γ H) in
@[simps] def const (n : ℤ) : Sect P Γ H where
  line := vert Γ fun _ _ => n
  α := Unit
  Z _ := univ
  θ _ _ := ℓ ^ (-n)
  measurable _ := .univ
  unit _ := .zpow .ell _
  le := by simp [IsVertical.intCast]
  permutes _ := ⟨.refl _, by simp⟩
  small _ _ _ _ := toFinite _
  apart := by simp

@[simp] theorem supp_const (n) : (const P Γ H n).supp = univ := eq_univ_of_forall fun _ => ⟨(), trivial, by simp [const, IsVertical.intCast]⟩

end Sect

namespace Line

theorem Nef.of_finite {ι : Type*} [Finite ι] (s : ι → Sect P Γ H) (l : ∀ c, (s c).line = μ) (k : ∀ x, ∃ c, x ∈ (s c).supp) : μ.Nef :=
  let ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι; ⟨⟨μ, m, fun c => s (e.symm c), fun _ => l _, fun x => e.symm.surjective.exists.1 (k x)⟩, rfl⟩

protected theorem Nef.zero : (0 : Line P Γ H).Nef := .of_finite (fun _ : Unit => .one .zero fun _ _ => le_rfl) (by simp) (by simp)

protected theorem Nef.add : μ.Nef → ν.Nef → (μ + ν).Nef := by
  rintro ⟨V, rfl⟩ ⟨W, rfl⟩
  exact .of_finite (fun c : _ × _ => (V.sect c.1).mul (W.sect c.2)) (by simp [BasePointFreeSections.line_sect]) fun x => by simp [V.cover, W.cover]

protected theorem Nef.nsmul (h : μ.Nef) (n : ℕ) : (n • μ).Nef := n.rec .zero fun _ k => k.add h

protected theorem Nef.sum {s : Finset α} {μ : α → Line P Γ H} (h : ∀ a ∈ s, (μ a).Nef) : (∑ a ∈ s, μ a).Nef := Finset.sum_induction _ _ (fun _ _ => .add) .zero h

protected theorem Under.add : μ.Under p → ν.Under p → (μ + ν).Under p := fun ⟨_, k, a, e⟩ ⟨_, l, b, f⟩ =>
  ⟨_, k + l, a.add b, fun γ z => by rw [pow_add, ← e, ← f]; exact mul_mul_mul_comm ..⟩

protected theorem Tame.congr (h : μ.Tame p) (e : ∀ γ z, ν.factor γ z = μ.factor γ z) : ν.Tame p := by simpa [Tame, Under, e] using h

protected theorem Tame.zero : (0 : Line P Γ H).Tame p := by constructor <;> exact ⟨0, 0, .zero, by simp⟩

protected theorem Tame.add (a : μ.Tame p) (b : ν.Tame p) : (μ + ν).Tame p := ⟨a.1.add b.1, neg_add μ ν ▸ a.2.add b.2⟩

protected theorem Tame.neg (a : μ.Tame p) : (-μ).Tame p := ⟨a.2, by simpa using a.1⟩

protected theorem Tame.sub (a : μ.Tame p) (b : ν.Tame p) : (μ - ν).Tame p := a.add b.neg

@[simp] theorem _root_.SteinbergRankThree.Bundles.tame_vert (p : Polarisation P Γ) (δ : H → P → ℝ) : (vert Γ δ).Tame p := Tame.zero.congr (by simp)

variable (H p) in
def tame : AddSubgroup (Line P Γ H) := ⟨⟨⟨{μ | μ.Tame p}, Tame.add⟩, Tame.zero⟩, Tame.neg⟩

@[simp] theorem mem_tame : μ ∈ tame H p ↔ μ.Tame p := .rfl

protected theorem Tame.nsmul (a : μ.Tame p) (n : ℕ) : (n • μ).Tame p := (tame H p).nsmul_mem a n

namespace TrivialOn

theorem tame : μ.TrivialOn p A → μ.Tame p := fun ⟨_, _, a, b, e, _⟩ => by simpa [e] using a.sub b

theorem of_orbit (h : μ.TrivialOn p A) (k : ∀ x ∈ B, ∃ γ : Γ, γ • x ∈ A) : μ.TrivialOn p B :=
  let ⟨s, t, a, b, e, u, v⟩ := h
  ⟨s, t, a, b, e, fun x m => s.smul_mem_iff.1 (u (k x m).choose_spec), fun x m => t.smul_mem_iff.1 (v (k x m).choose_spec)⟩

theorem mono (h : μ.TrivialOn p A) (k : B ⊆ A) : μ.TrivialOn p B := h.of_orbit fun x m => ⟨1, by simpa using k m⟩

protected theorem zero : (0 : Line P Γ H).TrivialOn p A := ⟨.one .zero fun _ _ => le_rfl, .one .zero fun _ _ => le_rfl, by simp [Tame.zero]⟩

protected theorem add : μ.TrivialOn p A → ν.TrivialOn p A → (μ + ν).TrivialOn p A := fun ⟨s, t, a, b, e, u, v⟩ ⟨s', t', a', b', e', u', v'⟩ =>
  ⟨s.mul s', t.mul t', a.add a', b.add b', by simp [e, e', add_add_add_comm], by simp [u, u'], by simp [v, v']⟩

protected theorem neg : μ.TrivialOn p A → (-μ).TrivialOn p A := fun ⟨s, t, a, b, e, u, v⟩ => ⟨t, s, b, a, by simp [e], v, u⟩

end TrivialOn

variable (p) in
def trivialOn (A : Set (H × P)) : AddSubgroup (Line P Γ H) := ⟨⟨⟨{μ | μ.TrivialOn p A}, TrivialOn.add⟩, TrivialOn.zero⟩, TrivialOn.neg⟩

@[simp] theorem mem_trivialOn : μ ∈ trivialOn p A ↔ μ.TrivialOn p A := .rfl

end Line

theorem IsVertical.trivialOn (h : IsVertical Γ δ) (p : Polarisation P Γ) (e : ∀ x ∈ A, δ x.1 x.2 = 0) : (vert Γ δ).TrivialOn p A :=
  have a := h.sup .zero
  ⟨.one a (by simp), .one (a.sub h) (by simp), tame_vert .., tame_vert .., by simp [vert_sub a h], fun x m => by simp [e x m], fun x m => by simp [e x m]⟩

namespace Map

variable (f : Map P' Γ' H' P Γ H)

abbrev pt (x : H' × P') : H × P := (f.base x.1, f.leaf x.2)

theorem step (h : ∀ R, IsStep fun g (z : region P R) => δ g z) (R) : IsStep fun g (z : region P' R) => δ (f.base g) (f.leaf z) :=
  let ⟨R', m⟩ := f.isFn.exists_mapsTo R
  ((h R').comp f.continuous f.measurable).map fun x (z : region P' R) => x ⟨_, m z.2⟩

@[simps!] def line : Line P Γ H →+ Line P' Γ' H' := .mk' (fun μ =>
  { factor γ z := μ.factor (f.hom γ) (f.leaf z)
    log g z := μ.log (f.base g) (f.leaf z)
    unit _ := (μ.unit _).comp f.isFn
    mul := by simp [μ.mul, f.leaf_smul]
    keeps := by simp [f.leaf_smul, f.base_smul, μ.keeps]
    step := f.step μ.step
    trop _ := (μ.trop _).comp f.isFn }) fun _ _ => rfl

@[simp] theorem ω_line (g z) : (f.line μ).ω g z = μ.ω (f.base g) (f.leaf z) := rfl

theorem isVertical (h : IsVertical Γ δ) : IsVertical Γ' fun g z => δ (f.base g) (f.leaf z) :=
  ⟨by simp [f.leaf_smul, f.base_smul, h.smul], f.step h.step, fun _ => (h.trop _).comp f.isFn⟩

theorem line_vert (h : IsVertical Γ δ) : f.line (vert Γ δ) = vert Γ' fun g z => δ (f.base g) (f.leaf z) := by ext <;> simp [h, f.isVertical h]

@[simps] def sect (s : Sect P Γ H) : Sect P' Γ' H' where
  line := f.line s.line
  α := s.α
  Z a := f.base ⁻¹' s.Z a
  θ a z := s.θ a (f.leaf z)
  measurable a := f.measurable (s.measurable a)
  unit a := (s.unit a).comp f.isFn
  le m _ := s.le m _
  permutes γ := (s.permutes (f.hom γ)).imp fun _ h a => ⟨by ext; simp [(h a).1, mem_smul_set_iff_inv_smul_mem, f.base_smul], by simp [(h a).2, f.leaf_smul]⟩
  small R T _ c := let ⟨R', r⟩ := f.isFn.exists_mapsTo R
    (s.small R' T (c.image f.continuous)).subset fun _ ⟨⟨g, x, y⟩, _, m, l⟩ => ⟨⟨_, x, g, y, rfl⟩, _, r m, l⟩
  apart := s.apart

@[simp] theorem supp_sect (s : Sect P Γ H) : (f.sect s).supp = f.pt ⁻¹' s.supp := rfl

@[reducible] def sectionSystem (W : BasePointFreeSections P Γ H) : BasePointFreeSections P' Γ' H' := ⟨f.line W.line, W.m, fun c => f.sect (W.sect c), by simp [W.line_sect], fun x => W.cover (f.pt x)⟩

theorem nef : μ.Nef → (f.line μ).Nef := fun ⟨W, e⟩ => ⟨f.sectionSystem W, congrArg f.line e⟩

end Map

end SteinbergRankThree.Bundles
