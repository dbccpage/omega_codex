import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Basic
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Gln.GaussianModel.Ramanujan.Variety.Points.Topology

noncomputable section

namespace RamanujanBound.Formal.Example

open TopologicalSpace Filter Topology Variety

variable {k : Type} [Field k] {X : Variety k} {I J : Ideal X.A} {s : X.Form} {a : X.A} {g : X.G} {N M : ℕ}

variable (I) in
abbrev Pt : Type := {x : X.Point // x ∈ X.zeros I ∧ IsMax x}

variable {x : Pt I}

variable (I) in
def opens (s : X.Form) : Opens (Pt I) := ⟨{x | s.val ∉ x.1.ideal}, s.isOpen_chart.preimage continuous_subtype_val⟩

@[simp] theorem mem_opens : x ∈ opens I s ↔ s.val ∉ x.1.ideal := .rfl

theorem opens_mul (s t : X.Form) : opens I (s * t) = opens I s ⊓ opens I t := by
  ext x; simp [x.1.isPrime.mul_mem_iff_mem_or_mem]

theorem exists_opens {P : Pt I → Prop} (h : ∀ᶠ y in 𝓝 x, P y) : ∃ s : X.Form, s.val ∈ X.irr ∧ x ∈ opens I s ∧ ∀ y ∈ opens I s, P y := by
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  obtain ⟨U, h, o, m⟩ := eventually_nhds_iff.1 h
  exact (exists_chart o m).imp fun s ⟨a, b, c⟩ => ⟨a, b, fun y m => h _ (c m) y rfl⟩

theorem exists_pow_mem [X.Projective] [X.Homog I] (hs : s.val ∈ X.irr.radical) (l : I ^ N ≤ J)
    (h : ∀ x ∈ opens I s, ∃ u, x ∈ opens I u ∧ u.val ∈ J) : ∃ m, s.val ^ m ∈ J := by
  have : X.zeros (X.core J) ⊆ X.zeros (.span {s.val}) := fun ξ z => by
    by_contra n
    obtain ⟨y, le, max, n⟩ := Point.exists_isMax_notMem (x := ξ) (a := s.val) (by simpa using n)
    have z := mem_zeros_of_le z le
    obtain ⟨u, a, b⟩ := h ⟨y, Ideal.IsPrime.le_of_pow_le ((le_core.2 l).trans z), max⟩ n
    exact a (z ((mem_core u.mem).2 b))
  obtain ⟨n, hs⟩ := hs
  obtain ⟨m, e⟩ := zeros_subset_iff.1 this (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hs)
  exact ⟨(n + 1) * m, core_le (by rwa [pow_mul, pow_succ'])⟩

variable (x)

def denominators : Submonoid X.A where
  carrier := {a | ∃ s, x ∈ opens I s ∧ s.val = a}
  one_mem' := ⟨1, x.1.ideal.one_notMem, rfl⟩
  mul_mem' := by rintro _ _ ⟨s, a, rfl⟩ ⟨t, b, rfl⟩; exact ⟨s * t, x.1.isPrime.mul_notMem a b, rfl⟩

def Stalk : Type := ∀ N : ℕ, Localization (denominators x) ⧸ (I ^ N).map (algebraMap X.A (Localization (denominators x)))
deriving CommRing, Algebra X.A

instance : Algebra k (Stalk x) := .compHom _ (algebraMap k X.A)
instance : IsScalarTower k X.A (Stalk x) := .of_algebraMap_eq fun _ => rfl

def small (N : ℕ) : Ideal (Stalk x) where
  carrier := {f | ∀ n ≤ N, f n = 0}
  zero_mem' _ _ := rfl
  add_mem' {f g} a b n l := show f n + g n = 0 by rw [a n l, b n l, add_zero]
  smul_mem' c f a n l := show c n * f n = 0 by rw [a n l, mul_zero]

variable {x}

theorem small_anti (l : M ≤ N) : small x N ≤ small x M := fun _ h n m => h n (m.trans l)

theorem algebraMap_mem_small : algebraMap X.A (Stalk x) a ∈ small x N ↔ a ∈ x.1.near (I ^ N) := by
  have this (n : ℕ) : algebraMap X.A (Stalk x) a n = 0 ↔ a ∈ x.1.near (I ^ n) :=
    Ideal.Quotient.eq_zero_iff_mem.trans <| (IsLocalization.algebraMap_mem_map_algebraMap_iff (denominators x) _ _ _).trans
      ⟨fun ⟨_, ⟨s, a, e⟩, b⟩ => ⟨s, a, e ▸ b⟩, fun ⟨s, a, b⟩ => ⟨_, ⟨s, a, rfl⟩, b⟩⟩
  exact ⟨fun h => (this N).1 (h N le_rfl), fun h n l => (this n).2 (Point.near_mono (Ideal.pow_le_pow_right l) h)⟩

theorem isUnit_stalk (h : x ∈ opens I s) : IsUnit (algebraMap X.A (Stalk x) s.val) :=
  Pi.isUnit_iff.2 fun _ => (IsLocalization.map_units (Localization (denominators x)) (⟨_, s, h, rfl⟩ : denominators x)).map (Ideal.Quotient.mk _)

theorem eq_zero_of_small {f : Stalk x} (h : ∀ N, f ∈ small x N) : f = 0 := funext fun N => h N N le_rfl

theorem exists_limit {f : ℕ → Stalk x} (h : ∀ M N, M ≤ N → f N - f M ∈ small x M) : ∃ g, ∀ N, g - f N ∈ small x N :=
  ⟨fun n => f n n, fun N n l => show f n n - f N n = 0 from sub_eq_zero.2 (sub_eq_zero.1 (h n N l n le_rfl)).symm⟩

variable [X.Projective] [IsAlgClosed k]

variable (x) in
def value : X.A →ₐ[k] k := (Point.exists_coords x.2.2).choose.eval

theorem value_eq_zero (h : a ∈ X.deg g) : value x a = 0 ↔ a ∈ x.1.ideal := by
  rw [value, ← Coords.mem_pt _ h, (Point.exists_coords x.2.2).choose_spec]

theorem value_ne_zero : value x s.val ≠ 0 ↔ x ∈ opens I s := (value_eq_zero s.mem).not

theorem value_of_mem (h : a ∈ x.1.ideal) : value x a = 0 := le_of_forms (J := RingHom.ker (value x)) (fun s => (value_eq_zero s.mem).2) h

variable (x) in
theorem exists_evaluation : ∃ φ : Stalk x →ₐ[k] k, (∀ a, φ (algebraMap X.A _ a) = value x a) ∧ ∀ f ∈ small x 1, φ f = 0 := by
  let ψ : Localization (denominators x) →+* k := IsLocalization.lift (M := denominators x) (g := (value x).toRingHom)
    (by rintro ⟨_, s, h, rfl⟩; exact (value_ne_zero.2 h).isUnit)
  have e (a) : ψ (algebraMap X.A _ a) = value x a := IsLocalization.lift_eq ..
  have l : (I ^ 1).map (algebraMap X.A _) ≤ RingHom.ker ψ :=
    Ideal.map_le_iff_le_comap.2 fun a h => (e a).trans (value_of_mem (x.2.1 (by simpa using h)))
  let χ := Ideal.Quotient.lift _ ψ l
  exact ⟨⟨χ.comp (Pi.evalRingHom _ 1), fun c => (e (algebraMap k _ c)).trans ((value x).commutes c)⟩, e,
    fun f h => (congrArg χ (h 1 le_rfl)).trans χ.map_zero⟩

attribute [irreducible] small

end RamanujanBound.Formal.Example
