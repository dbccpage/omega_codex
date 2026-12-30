import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.GermsWithCoefficients

namespace RamanujanBound.Formal.Count
open TopologicalSpace Filter Topology Space
open MvPowerSeries (C)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {R : Type} [Ring R] [Algebra k R]
  {𝔞 𝔟 : 𝔛.Z → Ideal 𝔛.Series} {e l n : ℤ} {x : 𝔛.Z} {f g : Fn 𝔛} {N : ℕ} {F G : Over 𝔛 R} (𝒰 𝒱 : 𝔛.LocalSystem R) {𝒲 : 𝔛.LocalSystem R}

variable (𝔛 R) in
@[simps] def triv : 𝔛.LocalSystem R := ⟨fun _ _ => 1, by simp⟩

noncomputable def twist (x : 𝔛.Z) (F : Over 𝔛 R) : Over 𝔛 R := fun y => C (𝒰.move x y).val * (F y * C (𝒱.move x y)⁻¹.val)

def hom (𝔞 : 𝔛.Z → Ideal 𝔛.Series) (x : 𝔛.Z) (n : ℤ) : AddSubgroup (Over 𝔛 R) where
  carrier := {F | Reg 𝔞 x n (twist 𝒰 𝒱 x F)}
  zero_mem' := .null (by simp [twist])
  add_mem' a b := (Reg.add a b).congr (by simp [twist, mul_add, add_mul])
  neg_mem' a := ((Reg.const (-1)).mul a (zero_add n)).congr (by simp [twist])

variable {𝒰 𝒱}

theorem twist_smul : twist 𝒰 𝒱 x (g • F) = g • twist 𝒰 𝒱 x F := funext fun _ => by simp [twist]

omit [Fact p.Prime] [CharP k p] [IsAlgClosed k] [Algebra k R] in
@[simp] theorem C_cancel (u : Rˣ) (t : 𝔛.SeriesOver R) : C u⁻¹.val * (C u.val * t) = t ∧ C u.val * (C u⁻¹.val * t) = t := by simp [← mul_assoc, ← map_mul]

theorem hom_triv : F ∈ hom (triv 𝔛 R) (triv 𝔛 R) 𝔞 x n ↔ Reg 𝔞 x n F := (congrArg (Reg 𝔞 x n) (funext fun _ => by simp [twist])).to_iff

theorem hom_null (h : ∀ᶠ y in 𝓝 x, F y ∈ idealWithCoefficients R (𝔞 y)) : F ∈ hom 𝒰 𝒱 𝔞 x n := Reg.null (h.mono fun _ h => mul_mem_nul_left (mul_mem_nul_right h _) _)

theorem hom_mul (a : F ∈ hom 𝒰 𝒱 𝔞 x e) (b : G ∈ hom 𝒱 𝒲 𝔞 x n) (d : e + n = l := by first | rfl | (push_cast; ring)) : F * G ∈ hom 𝒰 𝒲 𝔞 x l :=
  (Reg.mul a b d).congr (by simp [twist, mul_assoc])

theorem hom_scalar (h : g ∈ mod 𝔞 x n) : g • 1 ∈ hom 𝒱 𝒱 𝔞 x n := (Reg.tmul h (1 : R)).congr (by simp [twist, ← map_mul])

theorem hom_smul (h : g ∈ mod 𝔞 x e) (a : F ∈ hom 𝒰 𝒱 𝔞 x n) (d : e + n = l := by first | rfl | (push_cast; ring)) : g • F ∈ hom 𝒰 𝒱 𝔞 x l := by
  convert hom_mul (hom_scalar h) a d using 1; exact funext fun _ => by simp

theorem hom_div (c : IsCoherent 𝔞) (hg : g ∈ mod 𝔞 x e) (r : ∀ᶠ y in 𝓝 x, ∀ φ, g y * φ ∈ 𝔞 y → φ ∈ 𝔟 y) (h : g • F ∈ hom 𝒰 𝒱 𝔞 x l)
    (d : e + n = l := by first | rfl | (push_cast; ring)) : F ∈ hom 𝒰 𝒱 𝔟 x n := Reg.div c hg r (by rw [← twist_smul, d]; exact h)

variable (𝒰 𝒱 x) in
theorem eventually_hom : ∀ᶠ y in 𝓝 x, ∀ {𝔞 n F}, F ∈ hom 𝒰 𝒱 𝔞 y n ↔ Reg 𝔞 y n (twist 𝒰 𝒱 x F) := by
  filter_upwards [𝒰.move_mul x, 𝒱.move_mul x] with y u v 𝔞 n F
  have (a b : R) {F} (h : Reg 𝔞 y n F) := (Reg.const a).mul (h.mul (.const b) (add_zero n)) (zero_add n)
  exact ⟨fun h => (this (𝒰.move x y) (𝒱.move x y)⁻¹.val h).congr ((u.and v).mono fun z h => by simp [twist, ← h.1, ← h.2, mul_assoc]),
    fun h => (this (𝒰.move x y)⁻¹.val (𝒱.move x y) h).congr ((u.and v).mono fun z h => by
      simp [twist, eq_inv_mul_of_mul_eq h.1, eq_inv_mul_of_mul_eq h.2, mul_assoc])⟩

theorem hom_eventually (h : F ∈ hom 𝒰 𝒱 𝔞 x n) : ∀ᶠ y in 𝓝 x, F ∈ hom 𝒰 𝒱 𝔞 y n := ((eventually_hom x 𝒰 𝒱).and (Reg.eventually h)).mono fun _ h => h.1.2 h.2

theorem hom_vanish (z : N ≠ 0) (hg : g ∈ sec (𝔛.idealAt ^ N) e) (h : ∀ y, IsUnit (g y) → F y = 0) :
    ∀ᶠ m : ℕ in atTop, ∀ y, F ∈ hom 𝒰 𝒱 (𝔛.idealAt ^ N) y n → g y ^ m • F y ∈ idealWithCoefficients R (𝔛.idealAt y ^ N) := by
  refine (Eventually.curry ((NoetherianSpace.isCompact {y | F ∈ hom 𝒰 𝒱 (𝔛.idealAt ^ N) y n}).mem_prod_nhdsSet_of_forall
    (s := {z : ℕ × _ | g z.2 ^ z.1 • F z.2 ∈ idealWithCoefficients R (𝔛.idealAt z.2 ^ N)}) fun x m => ?_)).mono fun _ h => h.self_of_nhdsSet
  filter_upwards [Reg.vanish z (hg x) m fun y u => by simp [twist, h y u]] with ⟨m, y⟩ v
  simpa [twist, mul_assoc, ← map_mul] using mul_mem_nul_left (mul_mem_nul_right v (C (𝒱.move x y).val)) (C (𝒰.move x y)⁻¹.val)

theorem eventually_solve (z : N ≠ 0) (hg : g ∈ sec (𝔛.idealAt ^ N) e) {F : 𝔛.Z → Over 𝔛 R}
    (c : ∀ x, ∀ᶠ y in 𝓝 x, F x - F y ∈ hom 𝒰 𝒱 (𝔛.idealAt ^ N) y n) (r : ∀ y, IsUnit (g y) → F y ∈ hom 𝒰 𝒱 (𝔛.idealAt ^ N) y n) :
    ∀ᶠ m : ℕ in atTop, ∃ E : Over 𝔛 R, (∀ y, IsUnit (g y) → E y = 0) ∧ ∀ x, g ^ m • F x - E ∈ hom 𝒰 𝒱 (𝔛.idealAt ^ N) x (m * e + n) := by
  classical
  let P (m : ℕ) (E y) := g ^ m • F y - E ∈ hom 𝒰 𝒱 (𝔛.idealAt ^ N) y (m * e + n)
  have up {m E y} (h : P m E y) (j) : P (m + j) (g ^ j • E) y := by
    simpa only [P, smul_sub, smul_smul, ← pow_add, add_comm j] using hom_smul (l := (m + j : ℕ) * e + n) (sec_pow hg j rfl y) h
  have near {m E x} (h : P m E x) : ∀ᶠ y in 𝓝 x, P m E y := ((hom_eventually h).and (c x)).mono fun y h => by
    simpa [P, smul_sub] using sub_mem h.1 (hom_smul (sec_pow hg m rfl y) h.2 rfl)
  have all {m E} {K : Set 𝔛.Z} (v : ∀ y, IsUnit (g y) → E y = 0) (h : ∀ y ∈ K, P m E y) :
      ∀ᶠ m in atTop, ∃ E : Over 𝔛 R, (∀ y, IsUnit (g y) → E y = 0) ∧ ∀ y ∈ K, P m E y := (eventually_ge_atTop m).mono fun j l => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
    exact ⟨g ^ j • E, fun y u => by simp [v y u], fun y i => up (h y i) j⟩
  suffices ∀ᶠ m in atTop, ∃ E : Over 𝔛 R, (∀ y, IsUnit (g y) → E y = 0) ∧ ∀ y ∈ Set.univ, P m E y by simpa only [Set.mem_univ, true_imp_iff]
  refine isCompact_univ.induction_on (all (m := 0) (E := 0) (by simp) (by simp)) (fun K L l h => ?_) (fun K L a b => ?_) fun x _ => ?_
  · exact h.mono fun _ ⟨E, v, h⟩ => ⟨E, v, fun y i => h y (l i)⟩
  · obtain ⟨m, ⟨E, v, a⟩, E', v', b⟩ := (a.and b).exists
    obtain ⟨j, h⟩ := (hom_vanish (𝒰 := 𝒰) (𝒱 := 𝒱) (n := m * e + n) (F := E' - E) z hg fun y u => by simp [v y u, v' y u]).exists
    have cg {E E' x} (h : P (m + j) E x) (d : ∀ᶠ y in 𝓝 x, (E - E') y ∈ idealWithCoefficients R (𝔛.idealAt y ^ N)) : P (m + j) E' x := by
      simpa only [sub_add_sub_cancel] using add_mem h (hom_null d)
    refine all (m := m + j) (E := g ^ j • fun y => if P m E y then E y else E' y) (fun y u => by simp [v y u, v' y u]) fun x i => ?_
    obtain i | i := i
    · exact cg (up (a x i) j) ((near (a x i)).mono fun y q => by simp [q])
    · refine cg (up (b x i) j) ((near (b x i)).mono fun y q => ?_)
      by_cases o : P m E y
      · simpa [o, smul_sub] using h y (by simpa using sub_mem o q)
      · simp [o]
  · obtain ⟨m, G, h, v⟩ := Reg.extend (n := n) (F := twist 𝒰 𝒱 x (F x)) z (hg x)
      (((eventually_hom x 𝒰 𝒱).and (c x)).mono fun y h u => h.1.1 (by simpa using add_mem h.2 (r y u)))
    have : P m (g ^ m • F x - fun y => C (𝒰.move x y)⁻¹.val * (G y * C (𝒱.move x y).val)) x :=
      h.congr (by simp [twist, mul_assoc, ← map_mul])
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (near this), all (fun y u => by simp [v y u, twist, mul_assoc, ← map_mul]) fun _ h => h⟩

variable (𝒱 𝔞) in
structure Factor where
  (m e : ℕ)
  w : ℤ
  f : Fin m → Fn 𝔛
  (col row : Fin m → Over 𝔛 R)
  cover : IsCover 𝔞 e f
  col_mem (a x) : col a ∈ hom 𝒱 (triv 𝔛 R) 𝔞 x w
  row_mem (a x) : row a ∈ hom (triv 𝔛 R) 𝒱 𝔞 x (e - w)
  mul (a) (F : Over 𝔛 R) : F * col a * row a - f a • F ∈ null R 𝔞

variable (𝒱) in
theorem nonempty_factor (le : 𝔛.idealAt ^ N ≤ 𝔞) : Nonempty (Factor 𝔞 𝒱) := by
  replace le : 𝔛.idealAt ^ (N + 1) ≤ 𝔞 := fun y => (Ideal.pow_le_pow_right N.le_succ).trans (le y)
  obtain ⟨m, e, f, c, h⟩ := exists_cover (N + 1) fun x => (eventually_hom x 𝒱 (triv 𝔛 R)).and (eventually_hom x (triv 𝔛 R) 𝒱)
  choose x h using h
  obtain ⟨j, pos, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun a =>
    (eventually_solve (F := fun _ y => C (𝒱.move (x a) y)⁻¹.val) N.succ_ne_zero (c.mem a) (by simp)
      fun y u => (h a y u).1.2 ((Reg.const 1).congr (by simp [twist, ← map_mul]))).and
    (eventually_solve (F := fun _ y => C (𝒱.move (x a) y).val) N.succ_ne_zero (c.mem a) (by simp)
      fun y u => (h a y u).2.2 ((Reg.const 1).congr (by simp [twist, ← map_mul]))))).exists
  have (a : _) : ∃ F G : Over 𝔛 R, (∀ x, F ∈ hom 𝒱 (triv 𝔛 R) (𝔛.idealAt ^ (N + 1)) x (j * e + 0)) ∧
      (∀ x, G ∈ hom (triv 𝔛 R) 𝒱 (𝔛.idealAt ^ (N + 1)) x (j * e + 0)) ∧ ∀ y, IsUnit (f a y) → (F * G - f a ^ (j + j) • 1 : Over 𝔛 R) y = 0 :=
    let ⟨⟨_, v, s⟩, _, w, t⟩ := h a; ⟨_, _, s, t, fun y u => by simp [v y u, w y u, ← map_mul, pow_add, mul_smul]⟩
  choose F G mF mG v using this
  obtain ⟨i, v⟩ := (eventually_all.2 fun a => hom_vanish (𝒰 := 𝒱) (𝒱 := 𝒱) (n := (j + j : ℕ) * e) N.succ_ne_zero (c.mem a) (v a)).exists
  have d := c.pow (N := i + (j + j)) (by omega)
  refine ⟨m, _, j * e + 0, _, F, fun a => f a ^ i • G a, ⟨d.pos, fun a x => mod_mono le (d.mem a x), d.unit⟩, fun a x => Reg.mono (mF a x) le,
    fun a x => Reg.mono (hom_smul (sec_pow (c.mem a) i rfl x) (mG a x)) le, fun a E => null_mono le fun y => ?_⟩
  have := mul_mem_nul_left (v a y (sub_mem (hom_mul (mF a y) (mG a y)) (hom_scalar (sec_pow (c.mem a) _ rfl y)))) (E y)
  simpa [mul_sub, smul_sub, mul_assoc, pow_add _ i, mul_smul] using this

def rows (𝒱 : 𝔛.LocalSystem R) (𝔞 : 𝔛.Z → Ideal 𝔛.Series) (n : ℤ) (x : 𝔛.Z) : Submodule R (Over 𝔛 R) where
  __ := hom (triv 𝔛 R) 𝒱 𝔞 x n
  smul_mem' r F a := by
    rw [show r • F = (fun _ => C r) * F from funext fun _ => MvPowerSeries.smul_eq_C_mul ..]
    exact hom_mul (hom_triv.2 (.const r)) a

theorem mem_rows : F ∈ rows 𝒱 𝔞 n x ↔ F ∈ hom (triv 𝔛 R) 𝒱 𝔞 x n := .rfl

end RamanujanBound.Formal.Count
