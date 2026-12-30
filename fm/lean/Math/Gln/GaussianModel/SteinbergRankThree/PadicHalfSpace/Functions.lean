import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Defs

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups
open Function Set

variable [Datum] {P Q S : Type} [Leaf P] [Leaf Q] [Leaf S] {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Leaf (A i)] {𝕜 𝕜' : Coef}
  {f g : P → Cl} {α : Type*}

theorem isFn_of_mem (h : f ∈ generators P) : IsFn 𝕜 f := mem_Fn.1 (Algebra.subset_adjoin h)
@[fun_prop] theorem isFn_coord (i : Var P) : IsFn 𝕜 fun z : P => coord z i := isFn_of_mem (.inl ⟨i, rfl⟩)
theorem isFn_wall_inv {a} (h : a ∈ walls (P := P)) : IsFn 𝕜 fun z : P => (a (coord z))⁻¹ := isFn_of_mem (.inr ⟨a, h, rfl⟩)

theorem isFn_iff {f : P → Q} :
    IsFn 𝕜 f ↔ (∀ i, IsFn 𝕜 fun z => coord (f z) i) ∧ ∀ a ∈ walls (P := Q), IsFn 𝕜 fun z => (a (coord (f z)))⁻¹ := by
  rw [IsFn]; simp only [generators, mem_union, or_imp, forall_and, forall_mem_range, forall_mem_image, mem_Fn]; rfl

@[fun_prop] theorem isFn_id : IsFn 𝕜 fun z : P => z := fun _ h => Algebra.subset_adjoin h
@[fun_prop] theorem isFn_const {c : Cl} (h : c ∈ 𝕜) : IsFn 𝕜 fun _ : P => c := mem_Fn.1 ((Fn 𝕜 P).algebraMap_mem ⟨c, h⟩)
theorem isFn_zero : IsFn 𝕜 fun _ : P => (0 : Cl) := isFn_const (by simp)
theorem isFn_one : IsFn 𝕜 fun _ : P => (1 : Cl) := isFn_const (by simp)
theorem isFn_natCast (n : ℕ) : IsFn 𝕜 fun _ : P => (n : Cl) := isFn_const (by simp)
theorem isFn_intCast (n : ℤ) : IsFn 𝕜 fun _ : P => (n : Cl) := isFn_const (by simp)
theorem isFn_algebraMap (a : ℚ_[ℓ]) : IsFn 𝕜 fun _ : P => algebraMap ℚ_[ℓ] Cl a := isFn_const (by simp)
theorem isFn_field (c : 𝕜.field) : IsFn 𝕜 fun _ : P => (c : Cl) := isFn_const c.2
theorem isFn_int (c : 𝕜.int) : IsFn 𝕜 fun _ : P => (c : Cl) := isFn_const c.2.1

@[simp] theorem Coef.field_mem (c : 𝕜.field) : (c : Cl) ∈ 𝕜 := c.2
@[simp] theorem Coef.int_mem (c : 𝕜.int) : (c : Cl) ∈ 𝕜 := c.2.1

macro "is_fn" : tactic => `(tactic| fun_prop (disch := first
  | (with_reducible assumption) | (simp only [zero_mem, one_mem, natCast_mem, intCast_mem, ofNat_mem, Coef.algebraMap_mem, Coef.field_mem,
      Coef.int_mem, inv_mem_iff, neg_mem_iff, pow_mem, zpow_mem, mul_mem, add_mem, sub_mem, div_mem, *]; done)))

namespace IsFn

@[fun_prop] theorem add (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) : IsFn 𝕜 fun z => f z + g z := mem_Fn.1 (add_mem (mem_Fn.2 a) (mem_Fn.2 b))
@[fun_prop] theorem mul (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) : IsFn 𝕜 fun z => f z * g z := mem_Fn.1 (mul_mem (mem_Fn.2 a) (mem_Fn.2 b))
@[fun_prop] theorem sub (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) : IsFn 𝕜 fun z => f z - g z := mem_Fn.1 (sub_mem (mem_Fn.2 a) (mem_Fn.2 b))
@[fun_prop] theorem neg (a : IsFn 𝕜 f) : IsFn 𝕜 fun z => -f z := mem_Fn.1 (neg_mem (mem_Fn.2 a))
@[fun_prop] theorem pow (a : IsFn 𝕜 f) (n : ℕ) : IsFn 𝕜 fun z => f z ^ n := mem_Fn.1 (pow_mem (mem_Fn.2 a) n)
@[fun_prop] theorem div (a : IsFn 𝕜 f) (b : IsFn 𝕜 fun z => (g z)⁻¹) : IsFn 𝕜 fun z => f z / g z := by
  simpa only [div_eq_mul_inv] using a.mul b
@[fun_prop] theorem smul (a : IsFn 𝕜 f) (c : ℚ_[ℓ]) : IsFn 𝕜 fun z => c • f z := by
  simpa only [Algebra.smul_def] using (isFn_algebraMap c).mul a
@[fun_prop] theorem sum {s : Finset α} {f : α → P → Cl} (h : ∀ i ∈ s, IsFn 𝕜 (f i)) : IsFn 𝕜 fun z => ∑ i ∈ s, f i z := by
  simpa only [mem_Fn, Finset.sum_fn] using sum_mem fun i m => mem_Fn.2 (h i m)
@[fun_prop] theorem prod {s : Finset α} {f : α → P → Cl} (h : ∀ i ∈ s, IsFn 𝕜 (f i)) : IsFn 𝕜 fun z => ∏ i ∈ s, f i z := by
  simpa only [mem_Fn, Finset.prod_fn] using prod_mem fun i m => mem_Fn.2 (h i m)

@[elab_as_elim] theorem induction {p : ∀ f : P → Cl, IsFn 𝕜 f → Prop} (const : ∀ c (h : c ∈ 𝕜), p _ (isFn_const h))
    (coord : ∀ i, p _ (isFn_coord i)) (wall : ∀ a (h : a ∈ walls (P := P)), p _ (isFn_wall_inv h))
    (add : ∀ f g a b, p f a → p g b → p _ (a.add b)) (mul : ∀ f g a b, p f a → p g b → p _ (a.mul b)) (h : IsFn 𝕜 f) : p f h := by
  have k := mem_Fn.2 h
  induction k using Algebra.adjoin_induction with
  | mem _ m => obtain ⟨i, rfl⟩ | ⟨a, m, rfl⟩ := m; exacts [coord i, wall a m]
  | algebraMap c => exact const c c.2
  | add f g a b x y => exact add f g _ _ (x (mem_Fn.1 a)) (y (mem_Fn.1 b))
  | mul f g a b x y => exact mul f g _ _ (x (mem_Fn.1 a)) (y (mem_Fn.1 b))

theorem mono {f : P → Q} (h : IsFn 𝕜 f) (l : 𝕜 ≤ 𝕜') : IsFn 𝕜' f := fun g m => mem_Fn.2 <|
  (mem_Fn.1 (h g m)).induction (p := fun f _ => IsFn 𝕜' f) (fun _ h => isFn_const (l h)) isFn_coord (fun _ => isFn_wall_inv)
    (fun _ _ _ _ => add) fun _ _ _ _ => mul

@[fun_prop] theorem comp {g : Q → S} {f : P → Q} (a : IsFn 𝕜 g) (b : IsFn 𝕜 f) : IsFn 𝕜 fun z => g (f z) := fun u m => mem_Fn.2 <|
  (mem_Fn.1 (a u m)).induction (p := fun u _ => IsFn 𝕜 fun z => u (f z)) (fun _ h => isFn_const h) (isFn_iff.1 b).1 (isFn_iff.1 b).2
    (fun _ _ _ _ => add) fun _ _ _ _ => mul

end IsFn

theorem IsWall.isFn {a : (ι → Cl) → Cl} (h : IsWall a) {f : P → ι → Cl} (k : ∀ i, IsFn 𝕜 (f · i)) : IsFn 𝕜 fun z => a (f z) := by
  obtain ⟨c, -, e⟩ := h
  simp only [e]; exact (isFn_algebraMap _).add (.sum fun i _ => (k i).smul _)

theorem IsWall.mem {a : (ι → Cl) → Cl} (h : IsWall a) {x : ι → Cl} (k : ∀ i, x i ∈ 𝕜) : a x ∈ 𝕜 := by
  obtain ⟨c, -, e⟩ := h
  rw [e]; exact add_mem (by simp) (sum_mem fun i _ => 𝕜.field.smul_mem (k i))

theorem isFn_wall {a} (h : a ∈ walls (P := P)) : IsFn 𝕜 fun z : P => a (coord z) := (Leaf.isWall a h).isFn isFn_coord

@[fun_prop] theorem isFn_point {y : Q} (h : 𝕜.Has y) : IsFn 𝕜 fun _ : P => y :=
  isFn_iff.2 ⟨fun i => isFn_const (h i), fun a m => isFn_const (inv_mem ((Leaf.isWall a m).mem h))⟩

theorem Coef.eventually_has (z : P) : ∀ᶠ 𝕜 : Coef in Filter.atTop, 𝕜.Has z := Filter.eventually_all.2 fun _ => Coef.eventually_mem _

theorem IsFn.apply_mem (h : IsFn 𝕜 f) {z : P} (m : 𝕜.Has z) : f z ∈ 𝕜 :=
  h.induction (p := fun f _ => f z ∈ 𝕜) (fun _ h => h) m (fun a k => inv_mem ((Leaf.isWall a k).mem m)) (fun _ _ _ _ => add_mem)
    fun _ _ _ _ => mul_mem

theorem IsFn.has {f : P → Q} (h : IsFn 𝕜 f) {z : P} (m : 𝕜.Has z) : 𝕜.Has (f z) := fun i => ((isFn_iff.1 h).1 i).apply_mem m

@[fun_prop] theorem isFn_fst : IsFn 𝕜 fun z : P × Q => z.1 :=
  isFn_iff.2 ⟨fun i => isFn_coord (P := P × Q) (Sum.inl i), fun a m => isFn_wall_inv (P := P × Q) (.inl ⟨a, m, rfl⟩)⟩
@[fun_prop] theorem isFn_snd : IsFn 𝕜 fun z : P × Q => z.2 :=
  isFn_iff.2 ⟨fun i => isFn_coord (P := P × Q) (Sum.inr i), fun a m => isFn_wall_inv (P := P × Q) (.inr ⟨a, m, rfl⟩)⟩
@[fun_prop] theorem IsFn.prodMk {f : S → P} {g : S → Q} (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) : IsFn 𝕜 fun z => (f z, g z) := by
  rw [isFn_iff] at a b ⊢
  refine ⟨Sum.rec a.1 b.1, ?_⟩
  rintro _ (⟨u, m, rfl⟩ | ⟨u, m, rfl⟩); exacts [a.2 u m, b.2 u m]
@[fun_prop] theorem isFn_apply (i : ι) : IsFn 𝕜 fun z : ∀ i, A i => z i :=
  isFn_iff.2 ⟨fun j => isFn_coord (P := ∀ i, A i) (Sigma.mk i j : Σ i, Var (A i)), fun a m => isFn_wall_inv (P := ∀ i, A i) (mem_iUnion.2 ⟨i, a, m, rfl⟩)⟩
@[fun_prop] theorem isFn_pi {f : S → ∀ i, A i} (h : ∀ i, IsFn 𝕜 fun z => f z i) : IsFn 𝕜 fun z i => f z i := by
  refine isFn_iff.2 ⟨fun i => (isFn_iff.1 (h i.1)).1 i.2, fun a m => ?_⟩
  obtain ⟨i, u, k, rfl⟩ := mem_iUnion.1 m
  exact (isFn_iff.1 (h i)).2 u k

@[fun_prop] theorem isFn_val : IsFn 𝕜 fun z : Clˣ => z.1 := isFn_coord (P := Clˣ) ()
theorem isFn_units {f : P → Clˣ} : IsFn 𝕜 f ↔ (IsFn 𝕜 fun z => (f z).1) ∧ IsFn 𝕜 fun z => (f z).1⁻¹ := by rw [isFn_iff]; simp [walls]

namespace Hs

@[fun_prop] theorem isFn_vec (i) : IsFn 𝕜 fun z : Hs => z.vec i := by
  fin_cases i; exacts [isFn_coord (P := Hs) (0 : Fin 2), isFn_coord (P := Hs) (1 : Fin 2), by simpa using isFn_one]

@[fun_prop] theorem isFn_form {f : P → Hs} (h : IsFn 𝕜 f) (a) : IsFn 𝕜 fun z => (f z).form a := by
  simp only [form_apply]; exact .sum fun i _ => ((isFn_vec i).comp h).smul _

theorem isFn_form_inv {f : P → Hs} (h : IsFn 𝕜 f) (a) : IsFn 𝕜 fun z => ((f z).form a)⁻¹ := by
  obtain rfl | n := eq_or_ne a 0
  · simpa using isFn_zero
  obtain ⟨c, n, e⟩ := exists_norm_smul n
  have k := ((isFn_iff.1 h).2 _ ⟨_, e, rfl⟩).smul c
  simp only [wall_coord', map_smul] at k
  simpa only [Algebra.smul_def, mul_inv, mul_inv_cancel_left₀ ((map_ne_zero (algebraMap ℚ_[ℓ] Cl)).2 n)] using k

@[fun_prop] theorem isFn_factor (γ) : IsFn 𝕜 (factor γ) := isFn_form isFn_id _
theorem isFn_factor_inv {f : P → Hs} (h : IsFn 𝕜 f) (γ) : IsFn 𝕜 fun z => (factor γ (f z))⁻¹ := isFn_form_inv h _

@[fun_prop] theorem isFn_smul {f : P → Hs} (h : IsFn 𝕜 f) (γ : GL (Fin 3) ℚ_[ℓ]) : IsFn 𝕜 fun z => γ • f z := by
  refine isFn_iff.2 ⟨fun i => by simpa only [coord_eq, vec_smul] using (isFn_factor_inv h γ).mul (isFn_form h _), ?_⟩
  rintro _ ⟨a, -, rfl⟩
  simp only [wall_coord', form_smul, mul_inv, inv_inv]; exact (isFn_form h _).mul (isFn_form_inv h _)

@[fun_prop] theorem isFn_sl_smul {f : P → Hs} (h : IsFn 𝕜 f) (γ : SL(3, ℚ_[ℓ])) : IsFn 𝕜 fun z => γ • f z := isFn_smul h _

end Hs

variable (𝕜) in
@[fun_prop] def IsInv (f : P → Cl) : Prop := IsFn 𝕜 fun z => (f z)⁻¹

namespace IsInv

@[fun_prop] theorem isFn (h : IsInv 𝕜 f) : IsFn 𝕜 fun z => (f z)⁻¹ := h
@[fun_prop] theorem const {c : Cl} (h : c ∈ 𝕜) : IsInv 𝕜 fun _ : P => c := isFn_const (inv_mem h)
@[fun_prop] theorem inv (h : IsFn 𝕜 f) : IsInv 𝕜 fun z => (f z)⁻¹ := by simpa [IsInv]
@[fun_prop] theorem mul (a : IsInv 𝕜 f) (b : IsInv 𝕜 g) : IsInv 𝕜 fun z => f z * g z := by simpa only [IsInv, mul_inv] using a.isFn.mul b
@[fun_prop] theorem div (a : IsInv 𝕜 f) (b : IsFn 𝕜 g) : IsInv 𝕜 fun z => f z / g z := by simpa only [IsInv, inv_div] using b.div a
@[fun_prop] theorem pow (a : IsInv 𝕜 f) (n : ℕ) : IsInv 𝕜 fun z => f z ^ n := by simpa only [IsInv, inv_pow] using a.isFn.pow n
@[fun_prop] theorem prod {s : Finset α} {f : α → P → Cl} (h : ∀ i ∈ s, IsInv 𝕜 (f i)) : IsInv 𝕜 fun z => ∏ i ∈ s, f i z := by
  simpa only [IsInv, Finset.prod_inv_distrib] using IsFn.prod fun i m => (h i m).isFn
@[fun_prop] theorem form {f : P → Hs} (h : IsFn 𝕜 f) (a) : IsInv 𝕜 fun z => (f z).form a := Hs.isFn_form_inv h a
@[fun_prop] theorem factor {f : P → Hs} (h : IsFn 𝕜 f) (γ) : IsInv 𝕜 fun z => (f z).factor γ := Hs.isFn_factor_inv h γ
@[fun_prop] theorem val {f : P → Clˣ} (h : IsFn 𝕜 f) : IsInv 𝕜 fun z => (f z).1 := (isFn_units.1 h).2

end IsInv

@[fun_prop] theorem IsFn.zpow (a : IsFn 𝕜 f) (b : IsInv 𝕜 f) (n : ℤ) : IsFn 𝕜 fun z => f z ^ n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  exacts [by simpa using a.pow n, by simpa using b.isFn.pow n]

example (γ : SL(3, ℚ_[ℓ])) (a) (c : Cl) (h : c ∈ 𝕜) (n : ℤ) : IsFn 𝕜 fun z : (Fin 2 → Hs) × Cl =>
    ((γ • z.1 0).vec 1 - c * z.2) ^ 3 / ((z.1 1).form a * c) + (z.1 0).factor γ.toGL ^ n + (ℓ : Cl) ^ 2 := by is_fn

theorem region_mono : Monotone (region P) := fun _ _ l _ h =>
  ⟨fun i => (h.1 i).trans (pow_le_pow_right' one_lt_ell.le l), fun a m => (h.2 a m).trans (pow_le_pow_right' one_lt_ell.le l)⟩

theorem mem_region {z : P} {R} : z ∈ region P R ↔ ∀ g ∈ generators P, ‖g z‖₊ ≤ ℓ ^ R := by
  simp only [generators, mem_union, or_imp, forall_and, forall_mem_range, forall_mem_image]; rfl

@[simp] theorem mem_region_prod {z : P × Q} {R} : z ∈ region _ R ↔ z.1 ∈ region P R ∧ z.2 ∈ region Q R := by
  simp only [region, mem_ofPred_eq, coord_inl, coord_inr, Sum.forall, walls, mem_union, or_imp, forall_and, forall_mem_image]; exact and_and_and_comm

@[simp] theorem mem_region_pi {z : ∀ i, A i} {R} : z ∈ region _ R ↔ ∀ i, z i ∈ region _ R := by
  simp only [region, mem_ofPred_eq, coord_pi, Sigma.forall, forall_and]
  refine and_congr_right' ⟨fun h i a m => h (fun x => a fun j => x ⟨i, j⟩) (mem_iUnion.2 ⟨i, a, m, rfl⟩), fun h a m => ?_⟩
  obtain ⟨i, u, k, rfl⟩ := mem_iUnion.1 m
  exact h i u k

@[simp] theorem mem_region_line {z : Cl} {R} : z ∈ region Cl R ↔ ‖z‖₊ ≤ ℓ ^ R := by simp [region, walls]

theorem height_le {z : P} {C} : height z ≤ C ↔ 1 ≤ C ∧ ∀ g ∈ generators P, ‖g z‖₊ ≤ C := by
  rw [height, sup_le_iff, ciSup_le_iff', Subtype.forall]
  obtain ⟨B, b⟩ := Leaf.bdd z
  refine ⟨‖coord z‖₊ ⊔ B, ?_⟩
  rintro _ ⟨⟨_, ⟨i, rfl⟩ | ⟨a, h, rfl⟩⟩, rfl⟩; exacts [le_sup_of_le_left (nnnorm_le_pi_nnnorm _ i), le_sup_of_le_right (b a h)]

@[simp] theorem one_le_height (z : P) : 1 ≤ height z := le_sup_left
@[simp] theorem height_pos (z : P) : 0 < height z := one_pos.trans_le (one_le_height z)
theorem le_height (h : g ∈ generators P) (z : P) : ‖g z‖₊ ≤ height z := (height_le.1 le_rfl).2 g h
theorem coord_le_height (z : P) (i) : ‖coord z i‖₊ ≤ height z := le_height (g := (coord · i)) (.inl ⟨i, rfl⟩) z

theorem mem_region_iff_height {z : P} {R} : z ∈ region P R ↔ height z ≤ ℓ ^ R := by
  rw [height_le, mem_region, and_iff_right (one_le_pow₀ one_lt_ell.le)]

theorem exists_region (z : P) : ∃ R, z ∈ region P R := (pow_unbounded_of_one_lt _ one_lt_ell).imp fun _ h => mem_region_iff_height.2 h.le

theorem IsFn.exists_bound (h : IsFn 𝕜 f) : ∃ n : ℕ, ∀ R, ∀ z ∈ region P R, ‖f z‖₊ ≤ ℓ ^ (n * (R + 1)) := by
  have l {a b : ℕ} (h : a ≤ b) := pow_le_pow_right' one_lt_ell.le h
  induction h using IsFn.induction with
  | const c => exact (pow_unbounded_of_one_lt ‖c‖₊ one_lt_ell).imp fun n h R _ _ => h.le.trans (l (by nlinarith))
  | coord i => exact ⟨1, fun R z h => (h.1 i).trans (l (by simp))⟩
  | wall a m => exact ⟨1, fun R z h => (h.2 a m).trans (l (by simp))⟩
  | add f g _ _ a b =>
    obtain ⟨⟨m, a⟩, n, b⟩ := And.intro a b
    exact ⟨m + n, fun R z h => (IsUltrametricDist.nnnorm_add_le_max ..).trans
      (max_le ((a R z h).trans (l (by nlinarith))) ((b R z h).trans (l (by nlinarith))))⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨m, a⟩, n, b⟩ := And.intro a b
    exact ⟨m + n, fun R z h => by rw [nnnorm_mul, add_mul, pow_add]; exact mul_le_mul' (a R z h) (b R z h)⟩

variable {Y Y' : Set P} {ρ ρ' : P → ℝ≥0}

theorem Sec_mono (s : Y' ⊆ Y) (l : ∀ z ∈ Y', ρ z ≤ ρ' z) : Sec 𝕜 Y ρ ≤ Sec 𝕜 Y' ρ' := fun _ h => ⟨h.1, fun z m => (h.2 z (s m)).trans (l z m)⟩
theorem Sec_congr (e : EqOn ρ ρ' Y) : Sec 𝕜 Y ρ = Sec 𝕜 Y ρ' := (Sec_mono .rfl fun _ m => (e m).le).antisymm (Sec_mono .rfl fun _ m => (e m).ge)
theorem Sec_union : Sec 𝕜 (Y ∪ Y') ρ = Sec 𝕜 Y ρ ⊓ Sec 𝕜 Y' ρ := by ext; simp only [Submodule.mem_inf, mem_Sec]; grind
theorem Sec_inf : Sec 𝕜 Y (ρ ⊓ ρ') = Sec 𝕜 Y ρ ⊓ Sec 𝕜 Y ρ' := by ext; simp only [Submodule.mem_inf, mem_Sec, Pi.inf_apply, le_inf_iff]; grind

theorem mul_mem_Sec (a : f ∈ Sec 𝕜 Y ρ) (b : g ∈ Sec 𝕜 Y ρ') : f * g ∈ Sec 𝕜 Y (ρ * ρ') :=
  ⟨a.1.mul b.1, fun z m => (nnnorm_mul (f z) (g z)).trans_le (mul_le_mul' (a.2 z m) (b.2 z m))⟩

theorem pow_mem_Sec (a : f ∈ Sec 𝕜 Y ρ) (n : ℕ) : f ^ n ∈ Sec 𝕜 Y (ρ ^ n) :=
  ⟨a.1.pow n, fun z m => (nnnorm_pow (f z) n).trans_le (pow_le_pow_left' (a.2 z m) n)⟩

theorem Integral.mul_mem_Sec (a : f ∈ Integral 𝕜 Y) (b : g ∈ Sec 𝕜 Y ρ) : f * g ∈ Sec 𝕜 Y ρ := one_mul ρ ▸ Half.mul_mem_Sec a b
theorem Integral_anti (s : Y' ⊆ Y) : Integral 𝕜 Y ≤ Integral 𝕜 Y' := fun _ h => ⟨h.1, fun z m => h.2 z (s m)⟩

end SteinbergRankThree.Half
