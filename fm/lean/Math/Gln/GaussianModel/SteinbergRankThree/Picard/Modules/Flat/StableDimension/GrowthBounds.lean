import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.Points

namespace SteinbergRankThree.Hodge.Family

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} (𝓕 : Family V) {X X' Y Y' Z B L L' : ℕ → Sys Ω} {w σ Λ η : ℝ}

structure Mild (X : ℕ → Sys Ω) : Prop where
  «over» : 𝓕.Over X
  out {Y : ℕ → Sys Ω} : 𝓕.Modest Y → 𝓕.Modest (Y * X)

structure IsProductOfWidth (η : ℝ) (q : ℕ → Sys Ω) : Prop where
  width : ∀ᶠ n in 𝓕.𝒰, V.Width (q n) (η * 𝓕.unit n)
  full : ∃ c > 0, c ≤ 𝓕.hull q c

variable {𝓕}

theorem Over.of_width (h : ∀ᶠ n in 𝓕.𝒰, V.Width (X n) (w * 𝓕.unit n)) : 𝓕.Over X := h.mono fun _ => V.width_over

theorem nonneg_of_width (h : ∀ᶠ n in 𝓕.𝒰, V.Width (X n) (w * 𝓕.unit n)) : 0 ≤ w :=
  let ⟨n, h⟩ := h.exists; nonneg_of_mul_nonneg_left (V.width_nonneg h) (𝓕.unit_pos n)

theorem Modest.finiteDim (x : 𝓕.Modest X) : 𝓕.FiniteDim X :=
  x.le.imp fun _ h => by simpa using h 1 0 (.of_forall fun _ => by simpa using V.width_one)

theorem Mild.one : 𝓕.Mild 1 := ⟨.one, fun y => by simpa⟩

theorem Mild.mul (x : 𝓕.Mild X) (y : 𝓕.Mild Y) : 𝓕.Mild (X * Y) := ⟨x.over.mul y.over, fun z => mul_assoc _ X Y ▸ y.out (x.out z)⟩

theorem Mild.pow (x : 𝓕.Mild X) : ∀ j : ℕ, 𝓕.Mild (X ^ j)
  | 0 => by simpa using .one
  | j + 1 => pow_succ X j ▸ (x.pow j).mul x

theorem Mild.prod {α : Type*} {s : Finset α} {X : α → ℕ → Sys Ω} (h : ∀ a ∈ s, 𝓕.Mild (X a)) : 𝓕.Mild (∏ a ∈ s, X a) :=
  Finset.prod_induction _ _ (fun _ _ => .mul) .one h

theorem Mild.of_width (h : ∀ᶠ n in 𝓕.𝒰, V.Width (X n) (w * 𝓕.unit n)) : 𝓕.Mild X := by
  refine ⟨.of_width h, fun {Y} ⟨y, c, k⟩ => ⟨y.mul (.of_width h), |c| * (1 + w) ^ 2, fun M t m Λ l => ?_⟩⟩
  have a := nonneg_of_width h; have b := nonneg_of_width m
  grw [mul_assoc, k (X * M) (w + t) (by filter_upwards [h, m] with n h m using add_mul w t _ ▸ V.width_mul h m) Λ l, mul_assoc, ← mul_pow]
  gcongr; exacts [le_abs_self c, by nlinarith]

theorem Equivalent.refl (x : 𝓕.Over X) : 𝓕.Equivalent X X := ⟨x, x, fun _ _ => rfl⟩

theorem Equivalent.symm (e : 𝓕.Equivalent X Y) : 𝓕.Equivalent Y X := ⟨e.right, e.left, fun y l => (e.hull_eq y l).symm⟩

theorem Equivalent.trans (e : 𝓕.Equivalent X Y) (f : 𝓕.Equivalent Y Z) : 𝓕.Equivalent X Z :=
  ⟨e.left, f.right, fun y l => (e.hull_eq y l).trans (f.hull_eq y l)⟩

theorem Equivalent.mul_left (e : 𝓕.Equivalent X X') (z : 𝓕.Mild Z) : 𝓕.Equivalent (Z * X) (Z * X') :=
  ⟨z.over.mul e.left, z.over.mul e.right, fun y l => by simpa only [mul_assoc] using e.hull_eq (z.out y) l⟩

theorem Equivalent.mul_right (e : 𝓕.Equivalent X X') (z : 𝓕.Mild Z) : 𝓕.Equivalent (X * Z) (X' * Z) := by
  simpa only [mul_comm] using e.mul_left z

theorem Equivalent.mild (e : 𝓕.Equivalent X X') (x : 𝓕.Mild X) : 𝓕.Mild X' :=
  ⟨e.right, fun y => ⟨y.over.mul e.right, (x.out y).le.imp fun c h M w m Λ l => by
    rw [mul_right_comm, ← e.hull_eq ((Mild.of_width m).out y) l, mul_right_comm]; exact h M w m Λ l⟩⟩

theorem Equivalent.mul (e : 𝓕.Equivalent X X') (f : 𝓕.Equivalent Y Y') (x : 𝓕.Mild X) (y : 𝓕.Mild Y) : 𝓕.Equivalent (X * Y) (X' * Y') :=
  (e.mul_right y).trans (f.mul_left (e.mild x))

theorem Equivalent.prod {α : Type*} {s : Finset α} {X Y : α → ℕ → Sys Ω} (e : ∀ a ∈ s, 𝓕.Equivalent (X a) (Y a)) (x : ∀ a ∈ s, 𝓕.Mild (X a)) :
    𝓕.Equivalent (∏ a ∈ s, X a) (∏ a ∈ s, Y a) := by
  induction s using Finset.cons_induction with
  | empty => exact .refl .one
  | cons a s _ h =>
    simp only [Finset.forall_mem_cons, Finset.prod_cons] at *
    exact e.1.mul (h e.2 x.2) x.1 (.prod x.2)

theorem Equivalent.pow (e : 𝓕.Equivalent X Y) (x : 𝓕.Mild X) (j : ℕ) : 𝓕.Equivalent (X ^ j) (Y ^ j) := by
  simpa using Equivalent.prod (s := .range j) (fun _ _ => e) fun _ _ => x

theorem Inverse.symm (i : 𝓕.Inverse L L') : 𝓕.Inverse L' L := ⟨i.right, i.left, mul_comm L L' ▸ i.equivalent⟩

variable (𝓕) in
theorem eventually_mild (p : 0 < η) : ∀ᶠ W in 𝓕.pads (η * 𝓕.unit ·), 𝓕.Mild fun n => (W n).1 := by
  obtain ⟨C, h⟩ := V.pad_width
  filter_upwards [pads_of_eventually (.of_forall fun n => h _ (mul_pos p (𝓕.unit_pos n)))] with W h
  exact .of_width (w := C * η) (h.mono fun _ h => mul_assoc C η _ ▸ h.1)

variable [Complete Ω]

theorem Modest.covers (x : 𝓕.Modest X) (c : 𝓕.Covers X Y) (y : 𝓕.Over Y) : 𝓕.Modest Y :=
  ⟨y, x.le.imp fun _ h M w m Λ l => ((c.mul_right (.of_width m)).hull_le (x.over.mul (.of_width m)) (y.mul (.of_width m)) l).trans (h M w m Λ l)⟩

theorem Modest.sub (x : 𝓕.Modest X) (s : 𝓕.HasShare B X σ) (p : 0 < σ) : 𝓕.Modest B :=
  let ⟨c, h⟩ := x.le; ⟨s.over x.over p, c / σ, fun M w m Λ l => by
    rw [div_mul_eq_mul_div, le_div_iff₀' p]
    exact ((s.mul_right (.of_width m)).hull_le (x.over.mul (.of_width m)) l).trans (h M w m Λ l)⟩

theorem Mild.covers (x : 𝓕.Mild X) (c : 𝓕.Covers X Y) (y : 𝓕.Over Y) : 𝓕.Mild Y :=
  ⟨y, fun z => (x.out z).covers (c.mul_left z.over) (z.over.mul y)⟩

theorem Null.equivalent (x : 𝓕.Null X) : 𝓕.Equivalent X 1 := ⟨x.over, .one, fun y l => by rw [x.hull_mul y.over l, mul_one]⟩

theorem Null.mild (x : 𝓕.Null X) : 𝓕.Mild X := x.equivalent.symm.mild .one

theorem Null.equivalent_mul (y : 𝓕.Null Y) (x : 𝓕.Over X) : 𝓕.Equivalent (X * Y) X :=
  ⟨x.mul y.over, x, fun z l => by rw [← mul_assoc, y.hull_mul (z.over.mul x) l]⟩

theorem Inverse.mild (i : 𝓕.Inverse L L') : 𝓕.Mild L := by
  have := 𝓕.neBot_pads 𝓕.unit_pos
  obtain ⟨W, e, m⟩ := (i.equivalent.and (by simpa using 𝓕.eventually_mild one_pos)).exists
  exact (e.symm.mild m).covers (covers_mul (.of_forall i.left) (.of_forall i.right)) (.of_forall i.left)

theorem Mild.modest_of (x : 𝓕.Mild X) (y : 𝓕.Modest Y) : 𝓕.Modest X := (x.out y).covers (mul_comm X Y ▸ covers_mul x.over y.over) x.over

variable (V) in
class _root_.SteinbergRankThree.Hodge.Variety.HasWidths : Prop where
  le {X : Sys Ω} {w η ε : ℝ} : V.Width X w → 0 < η → 0 < ε →
    ∀ᶠ p in V.pads η, ∀ Λ ≥ 0, (p.1 * X).hull V.const (p.2 * Λ) / p.2 ≤ (η + w) ^ 2 + ε + ε * Λ

instance [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed] (s : v.Stage) : s.variety.HasWidths :=
  ⟨fun x n e => s.eventually_pads.2 fun T m t => (Surface.Var.Width.hull_le s.small n x e).mono fun _ h Λ l => by
    simpa [mul_comm, div_eq_mul_inv] using h T m t Λ l⟩

variable [V.HasWidths]

theorem hull_le_of_width (h : ∀ᶠ n in 𝓕.𝒰, V.Width (X n) (w * 𝓕.unit n)) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ w ^ 2 := by
  have x := (Over.of_width h).sourced
  refine ge_of_tendsto ((Continuous.tendsto' (f := fun η => (η + w) ^ 2 + η + η * Λ) (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := .Ioi 0) fun η (e : 0 < η) => (hull_le_hullAt x e l).trans (hullAt_le_of_eventually x e l ?_))
  filter_upwards [h, 𝓕.one_le] with n h u
  filter_upwards [Variety.HasWidths.le h (mul_pos e (𝓕.unit_pos n)) e] with p h
  rw [term, ← div_div, div_le_iff₀ (by positivity), mul_assoc]
  linarith [h (𝓕.unit n ^ 2 * Λ) (by positivity), le_mul_of_one_le_right e.le (one_le_pow₀ u (n := 2))]

theorem Modest.one : 𝓕.Modest 1 := ⟨.one, 1, fun M w m Λ l => by grw [one_mul, hull_le_of_width m l]; linarith [nonneg_of_width m]⟩

theorem Mild.modest (x : 𝓕.Mild X) : 𝓕.Modest X := x.modest_of .one

end SteinbergRankThree.Hodge.Family
