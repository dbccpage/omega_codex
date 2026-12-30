import Gln.GaussianModel.SteinbergForms.Canonical.Forms.MatrixLengths

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent

class Sited (A : Type) [Ring A] extends MulSemiringAction Laurent.Sym A, Nominal A where
  commute {x y : A} : x ⫫ y → Commute x y

variable {m : ℕ} {A a b I : Type} [Ring A] [Sited A] {x y : A} {S : Set Site} {v w : Width}

instance instNominalMatrixOfCountable [Countable a] [Countable b] : Nominal (Matrix a b A) := inferInstanceAs (Nominal (a → b → A))

variable (A) in
def sited (S : Set Site) : Subring A where
  carrier := {x | Lies S x}
  zero_mem' := .of_fixed smul_zero
  one_mem' := .of_fixed smul_one
  add_mem' h k := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)
  mul_mem' h k := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)
  neg_mem' h := Lies.of h (by simp +contextual)

theorem mem_sited : x ∈ sited A S ↔ Lies S x := .rfl
theorem commute_of (h : Lies S x) (k : Lies Sᶜ y) : Commute x y := Sited.commute ⟨S, h, k⟩

abbrev Filtered.top (R : Type) [Ring R] : Filtered R := ⟨⊤, monotone_const, trivial, fun _ _ => trivial, fun _ => ⟨0, trivial⟩⟩

variable [Filtered A]

def Len.rest [Fintype b] (ℓ : Len m A) (w : b → Width) (x : b → A) (v : Width) : ℝ := vol m v - ℓ.len (v - w ·) (of fun _ : Unit => x)

def drop (m : ℕ) (l : List Width) : Width → ℝ := l.foldr (fun w V u => V u - V (u - w)) (vol m)

structure Len.Toric (ℓ : Len m A) : Prop where
  onto {v w : Width} : (∀ k, 0 < v k) → 0 ≤ w → ∀ᶠ N in atTop, ∃ x : Fin N → A, (∀ i, x i ∈ form w) ∧ vol m (v + w) ≤ ℓ.row v x
  pair {w : Width} : 0 ≤ w → ∃ x ∈ form w, ∀ v, 2 * vol m v ≤ vol m (v - w) + ℓ.row v (cond · x 1)
  chain : ∃ P : ∀ {k}, (Fin k → Width) → (Fin k → A) → Prop, P ![] ![] ∧ ∀ {k w} {x : Fin k → A}, P w x →
    (∀ v ≥ ∑ i, w i, ℓ.rest w x v ≤ drop m (.ofFn w) v) ∧
      ∀ s, ∀ t ≥ 0, ∃ y ∈ form (Pi.single s t), ∀ g : Laurent.Sym, P (vecCons (Pi.single s t) w) (vecCons (g • y) x)

variable (A) in
class Space (m : outParam ℕ) where
  ℓ : Len m A
  γ : A → ℝ
  smul_form (g : Laurent.Sym) {w : Width} {x : A} : x ∈ form w → g • x ∈ form w
  len_smul {a b : Type} [Fintype a] [Fintype b] (g : Laurent.Sym) (v : b → Width) (f : Matrix a b A) : ℓ.len v (g • f) = ℓ.len v f
  le_row (v : Width) (x : A) : vol m v * γ x ≤ ℓ.row v fun _ : Unit => x
  row_le (v : Width) {w : Width} {x : A} : x ∈ form w → (ℓ.row v fun _ : Unit => x) ≤ vol m (v + w) * γ x
  solve {b : Type} [Fintype b] (w : Width) (x : A) (v : Width) (y : b → A) : ∃ c ∈ form w, ∃ u : b → A, (∀ j, u j ∈ form v) ∧ x * c = y ⬝ᵥ u ∧
    vol m w + ℓ.row v y ≤ ℓ.len (Option.elim · w fun _ => v) (of fun (_ : Unit) (j : Option b) => j.elim x y) + vol m w * γ c
  toric : ℓ.Toric

export Space (ℓ γ smul_form len_smul)

structure IsUnits [Fintype I] [DecidableEq I] (e : I → I → A) : Prop where
  mul (i j k l) : e i j * e k l = if j = k then e i l else 0
  sum : ∑ i, e i i = 1

variable (A) in
class Constants where
  const : Subring A
  const_form {x : A} : x ∈ const → x ∈ form 0
  smul_const (g : Laurent.Sym) {x : A} : x ∈ const → g • x ∈ const
  units (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : ∃ e : I → I → A, (∀ i j, e i j ∈ const) ∧ IsUnits e

export Constants (const const_form smul_const)

variable [Space A m] [Fintype a] [Fintype b] [Fintype I] [DecidableEq I]

@[simp] theorem row_smul (g : Laurent.Sym) (v) (x : b → A) : ℓ.row v (g • x) = ℓ.row v x := len_smul g _ (of fun _ => x)

@[simp] theorem vol_one : vol m 1 = 1 := by simp [vol]

theorem γ_le (x : A) : γ x ≤ 1 := by simpa using (Space.le_row 1 x).trans (ℓ.le_source ..)

theorem tendsto_vol (m w) : Tendsto (fun t => vol m (dg t + w) / vol m (dg t)) atTop (𝓝 1) := by
  refine ((Continuous.tendsto' (f := fun s : ℝ => vol m (1 + s • w)) (by fun_prop) 0 1 (by simp)).comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t p
  simp only [Function.comp, vol, ← div_pow, ← prod_div_distrib]
  congr 2 with k; simp [p.le, ← max_div_div_right p.le]; congr 1; field_simp

theorem tendsto_γ (x : A) (v) : Tendsto (fun t => (ℓ.row (dg t + v) fun _ : Unit => x) / vol m (dg t)) atTop (𝓝 (γ x)) := by
  obtain ⟨w, h⟩ := Filtered.exists_form x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (one_mul (γ x) ▸ (tendsto_vol m v).mul_const (γ x)) (one_mul (γ x) ▸ (tendsto_vol m (v + w)).mul_const (γ x))
    (fun t => ?_) fun t => ?_ <;> simp only [div_mul_eq_mul_div, one_mul] <;> refine div_le_div_of_nonneg_right ?_ (vol_nonneg ..)
  exacts [Space.le_row .., add_assoc _ v w ▸ Space.row_le _ h]

@[simp] theorem γ_smul (g : Laurent.Sym) (x : A) : γ (g • x) = γ x :=
  tendsto_nhds_unique (tendsto_γ _ 0) ((tendsto_γ x 0).congr fun _ => congrArg (· / _) (row_smul g ..).symm)

theorem γ_nonneg (x : A) : 0 ≤ γ x := ge_of_tendsto' (tendsto_γ x 0) fun _ => div_nonneg (ℓ.nonneg ..) (vol_nonneg ..)

@[simp] theorem γ_one : γ (1 : A) = 1 := (γ_le _).antisymm (by simpa using! (ℓ.unit 1).ge.trans (Space.row_le 1 (Filtered.one_mem (A := A))))

theorem le_γ_mul (x y : A) : γ y + γ x ≤ 1 + γ (x * y) := by
  obtain ⟨w, h⟩ := Filtered.exists_form y
  refine le_of_tendsto_of_tendsto' ((tendsto_γ y 0).add (tendsto_γ x w)) ((tendsto_vol m w).add (tendsto_γ _ 0)) fun t => ?_
  rw [← add_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ (vol_nonneg ..)
  simpa using (ℓ.row_mul (dg t) (fun _ : Unit => x) fun _ (_ : Unit) => h).trans (add_le_add_right (ℓ.sub (f := of fun _ _ : Unit => x * y) (v := fun _ => dg t) id (·.1) fun _ _ => rfl) _)

theorem γ_mul_le (x y z : A) : γ (x * y * z) ≤ γ y := have ⟨w, h⟩ := Filtered.exists_form z
  le_of_tendsto_of_tendsto' (tendsto_γ _ 0) (tendsto_γ _ w) fun _ => div_le_div_of_nonneg_right (ℓ.row_le x (fun _ _ => z) (fun _ _ => h) (by simp [mul_assoc])) (vol_nonneg ..)

omit [Space A m] in
theorem exists_off {β γ : Type*} [MulAction Laurent.Sym β] [Nominal β] [MulAction Laurent.Sym γ] [Nominal γ] (c : S.Countable) (x : β) (z : γ) :
    ∃ g : Laurent.Sym, Lies Sᶜ (g • x) ∧ g • x ⫫ z := by
  obtain ⟨T, d, l⟩ := exists_lies z
  obtain ⟨g, -, h⟩ := (Lies.of_fixed (x := ()) fun _ => rfl).exists_copy (c.union d) (Nominal.lies x)
  exact ⟨g, h.mono (by grind), h.apart l (by grind)⟩

theorem exists_units (A I : Type) [Ring A] [Sited A] [Filtered A] [Constants A] [Fintype I] [DecidableEq I] [Nonempty I] {β : Type*} [MulAction Laurent.Sym β]
    [Nominal β] (c : S.Countable) (z : β) : ∃ e : I → I → A, (∀ i j, e i j ∈ const) ∧ IsUnits e ∧ Lies Sᶜ e ∧ e ⫫ z := by
  obtain ⟨e, h, u⟩ := Constants.units (A := A) I
  obtain ⟨g, k⟩ := exists_off c e z
  refine ⟨_, fun i j => smul_const g (h i j), ⟨fun _ _ _ _ => ?_, by simp [← smul_sum, u.sum]⟩, k⟩
  simp only [Pi.smul_apply, ← smul_mul', u.mul]; split <;> simp

def exchange (b : Type) [DecidableEq b] (e : I → I → A) : Matrix (I × b) (I × b) A := of fun i j => if i.2 = j.2 then e j.1 i.1 else 0

variable {e : I → I → A}

omit [Sited A] [Filtered A] in
theorem IsUnits.square [DecidableEq b] (u : IsUnits e) : exchange b e * exchange b e = 1 := by
  ext i j; simp [exchange, mul_apply, Fintype.sum_prod_type, u.mul, u.sum, one_apply, Prod.ext_iff]; grind

omit [Sited A] [Fintype b] [Fintype I] [DecidableEq I] in
theorem maps_exchange [DecidableEq b] (h : ∀ i j, e i j ∈ form 0) (v : b → Width) : Maps (v ·.2) (v ·.2) (exchange b e) := fun i j => by
  dsimp [exchange]; split <;> simp [*]

theorem IsUnits.pack (u : IsUnits e) (ℓ : Len m A) (h : ∀ i j, e i j ∈ form 0) (v : b → Width) {M : Matrix (I × a) (I × b) A} (p : e ⫫ M) :
    ℓ.len (v ·.2) M = Fintype.card I * ℓ.len v (of fun r s => ∑ x, ∑ y, M (x, r) (y, s) * e x y) := by
  classical
  have c x y i j := Sited.commute ((((p.apply x).apply y).symm.apply i).apply j).symm
  rw [← ℓ.copies]
  refine .trans (b := ℓ.len (v ·.2) (exchange a e * (M * exchange b e))) (le_antisymm (ℓ.le (exchange a e) _ (maps_exchange h v) ?_) (ℓ.le _ _ (maps_exchange h v) rfl)) ?_
  · simp only [Matrix.mul_assoc, u.square]; simp [← Matrix.mul_assoc, u.square]
  · congr 1; ext; simp [exchange, mul_apply, Fintype.sum_prod_type, Finset.mul_sum, (c ..).left_comm, u.mul]

end SteinbergForms.Canonical.Forms
