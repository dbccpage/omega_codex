import Gln.GaussianModel.SteinbergForms.Descent.Complexes.Basic

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations Lin.Sub Filter

variable {Ω Ω' : Lin} {J J₁ J₂ J' I κ κ' M : Type} [Preorder J] [Preorder J₁] [Preorder J₂] [Preorder J'] [DecidableEq I] [AddCommGroup M]

theorem app_eq_zero {f : Mat κ κ'} {x : κ → M} {b} (h : ∀ a, f.row b a ≠ 0 → x a = 0) : f.app x b = 0 :=
  (app_eq_sum ..).trans (Finset.sum_eq_zero fun a m => by rw [h a (Finsupp.mem_support_iff.1 m), smul_zero])

theorem of_row_ne_zero {f : Mat κ κ'} {a b} (r : f.row b a ≠ 0) (p : κ → Prop) (h : ∀ x : κ → ℤ, (∀ a, p a → x a = 0) → f.app x b = 0) : p a := by
  classical
  by_contra n
  exact r (by simpa [Mat.app_single] using h (Pi.single a 1) fun c m => Pi.single_eq_of_ne (by rintro rfl; exact n m) _)

theorem app_smul (f : Mat κ κ') (c : ℤ) (x : κ → M) : f.app (fun a => c • x a) = fun b => c • f.app x b := map_zsmul f.app c x

namespace Cx

variable {A E Q : Cx Ω J}

variable (A E) in
structure Iso extends A.Hom E where
  inv : Mat E.ι A.ι
  left {M : Type} [AddCommGroup M] (x : A.ι → M) : inv.app (mat.app x) = x
  right {M : Type} [AddCommGroup M] (x : E.ι → M) : mat.app (inv.app x) = x
  inv_mem {n j x} : x ∈ E.sub n j → inv.app x ∈ A.sub n j

namespace Iso

variable (e : A.Iso E)

variable (E) in
def refl : E.Iso E := ⟨.id E, 1, by simp, by simp, by simp⟩

def symm : E.Iso A := ⟨⟨e.inv, fun x => by rw [← e.left (A.d.app _), ← e.comm, e.right], e.inv_mem⟩, e.mat, e.right, e.left, e.mem⟩

def trans (f : E.Iso Q) : A.Iso Q :=
  ⟨f.comp e.toHom, e.inv.comp f.inv, by simp [e.left, f.left], by simp [e.right, f.right], fun h => by simpa using e.inv_mem (f.inv_mem h)⟩

theorem isQuasi : e.IsQuasi := .of_iso e.inv e.left e.right e.inv_mem

theorem sub_eq (n j) : E.sub n j = (A.sub n j).map e.mat := le_antisymm (fun x h => ⟨_, e.inv_mem h, e.right x⟩) (map_le_iff.2 fun _ => e.mem)

include e in
theorem isIn {P : J → Class Ω} (a : A.In P) : E.In P := fun n j => e.sub_eq n j ▸ Class.map _ (a n j)

end Iso

variable (Ω J) in
abbrev one : Cx Ω J := single (fun _ => (⊤ : Ω.Sub Unit)) monotone_const

end Cx

structure FreeIntComplex where
  κ : Type
  [finite : Finite κ]
  deg : κ → ℤ
  d : Mat κ κ
  dd {M : Type} [AddCommGroup M] (x : κ → M) : d.app (d.app x) = 0
  support {a b} : d.row b a ≠ 0 → deg b = deg a + 1

attribute [instance] FreeIntComplex.finite
attribute [simp] FreeIntComplex.dd

namespace FreeIntComplex

variable (B B' : FreeIntComplex)

def sign (a : B.κ) : ℤ := (B.deg a).negOnePow

@[simp] theorem sign_sign (a) (x : M) : B.sign a • B.sign a • x = x := by simp [sign, smul_smul]

theorem d_smul (c : ℤ → ℤ) (x : B.κ → M) (b) : B.d.app (fun a => c (B.deg a) • x a) b = c (B.deg b - 1) • B.d.app x b := by
  simp only [app_eq_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a m => by simp [B.support (Finsupp.mem_support_iff.1 m), smul_comm (B.d.row b a)]

theorem d_sign (x : B.κ → M) (b) : B.d.app (fun a => B.sign a • x a) b = -(B.sign b • B.d.app x b) := by
  simpa [sign, Int.negOnePow_sub] using B.d_smul (·.negOnePow) x b

def total (d : Mat κ κ) : Mat (κ × B.κ) (κ × B.κ) :=
  .of (fun x p => B.sign p.2 • d.app (fun i => x (i, p.2)) p.1 + B.d.app (fun a => x (p.1, a)) p.2) fun g _ _ => by simp [Mat.app_natural]

@[simp] theorem total_app (d : Mat κ κ) (x : κ × B.κ → M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (Mat.app (ι := no_index _) (κ := no_index _) (M := M) (B.total d)) x =
      fun p => B.sign p.2 • d.app (fun i => x (i, p.2)) p.1 + B.d.app (fun a => x (p.1, a)) p.2 := Mat.of_app ..

theorem total_app_total_app_eq_zero {d : Mat κ κ} (dd : ∀ x : κ → M, d.app (d.app x) = 0) (x : κ × B.κ → M) : (B.total d).app ((B.total d).app x) = 0 := by
  ext ⟨i, b⟩; simp [Mat.app_fun_add, d_sign, app_smul, dd, d.app_comm B.d fun i a => x (i, a)]

abbrev mul : FreeIntComplex where
  κ := B.κ × B'.κ
  deg p := B.deg p.1 + B'.deg p.2
  d := B'.total B.d
  dd := B'.total_app_total_app_eq_zero B.dd
  support {_ b} r := of_row_ne_zero r (fun a => B.deg b.1 + B'.deg b.2 = B.deg a.1 + B'.deg a.2 + 1) fun x h => by
    simp only [total_app]
    rw [app_eq_zero fun a r => h _ (by have := B.support r; simp only; omega), app_eq_zero fun a r => h _ (by have := B'.support r; simp only; omega)]; simp

theorem sign_mul (p) : (B.mul B').sign p = B.sign p.1 * B'.sign p.2 := by simp [sign, Int.negOnePow_add]

end FreeIntComplex

variable {B B' : FreeIntComplex}

structure Oper (Ω : Lin) (B : FreeIntComplex) (J J' : Type) [Preorder J] [Preorder J'] where
  sub : J' → Ω.Sub B.κ
  corner : B.κ → J' → J
  sub_mono : Monotone sub
  corner_mono (a) : Monotone (corner a)
  support {a b} : B.d.row b a ≠ 0 → corner a ≤ corner b
  d_mem {j x} : x ∈ sub j → B.d.app x ∈ sub j
  graded {j x} (c : ℤ → J → ℤ) : x ∈ sub j → (fun a => c (B.deg a) (corner a j) • x a) ∈ sub j

namespace Oper

variable (T : Oper Ω B J J') {A E G : Cx Ω J}

def apply [Finite κ] (X : ℤ → J → Ω.Sub κ) (j : J') : Ω.Sub (κ × B.κ) :=
  (T.sub j).right _ ⊓ inter fun a => (X (B.deg a) (T.corner a j)).comap (.pull (·, a))

@[simp] theorem mem_apply [Finite κ] {X : ℤ → J → Ω.Sub κ} {j x} :
    Membership.mem (α := no_index (κ × B.κ → Ω.M)) (γ := no_index _) (T.apply X j) x ↔
      (∀ i, (fun a => x (i, a)) ∈ T.sub j) ∧ ∀ a, (fun i => x (i, a)) ∈ X (B.deg a) (T.corner a j) := by simp [apply]

theorem apply_mono [Finite κ] {X : ℤ → J → Ω.Sub κ} (m : ∀ n, Monotone (X n)) : Monotone (T.apply X) := fun _ _ l _ h =>
  T.mem_apply.2 ⟨fun i => T.sub_mono l ((T.mem_apply.1 h).1 i), fun a => m _ (T.corner_mono a l) ((T.mem_apply.1 h).2 a)⟩

theorem total_mem [Finite κ] {X X' : ℤ → J → Ω.Sub κ} {d : Mat κ κ} {j x} (m : ∀ n i j, i ≤ j → X n i ≤ X' (n + 1) j)
    (k : ∀ {n j x}, x ∈ X n j → d.app x ∈ X' n j) (h : x ∈ T.apply X j) : (B.total d).app x ∈ T.apply X' j := by
  simp only [mem_apply, FreeIntComplex.total_app] at h ⊢
  refine ⟨fun i => add_mem (s := T.sub j) (T.graded (fun n _ => n.negOnePow) (app_mem d h.1 i)) (T.d_mem (h.1 i)), fun b =>
    add_mem (s := X' _ _) (zsmul_mem (k (h.2 b)) (B.sign b)) ?_⟩
  convert sum_mem (S := X' (B.deg b) (T.corner b j)) (t := (B.d.row b).support) (f := fun a => B.d.row b a • fun i => x (i, a)) fun a r => zsmul_mem ?_ _
  · simp [app_eq_sum]
  rw [Finsupp.mem_support_iff] at r
  rw [B.support r]; exact m _ _ _ (T.support r j) (h.2 a)

abbrev act (G : Cx Ω J) : Cx Ω J' where
  ι := G.ι × B.κ
  d := B.total G.d
  sub n := T.apply fun m => G.sub (n - m)
  dd := B.total_app_total_app_eq_zero G.dd
  mono _ := T.apply_mono fun _ => G.mono _
  d_mem := T.total_mem (fun _ _ _ l => by simpa using G.mono _ l) fun h => by rw [add_sub_right_comm]; exact G.d_mem h
  bounded := by
    filter_upwards [eventually_all.2 fun a => (sub_left_injective (b := B.deg a)).tendsto_cofinite.eventually G.bounded] with n h S
    refine le_bot_iff.1 fun x m => mem_bot.2 (funext fun p => ?_)
    have := (T.mem_apply.1 m).2 p.2
    rw [h] at this; exact congrFun (Lin.Sub.mem_bot.1 this) p.1

theorem isIn_act {P : J' → Class Ω} (t : ∀ j, P j (T.sub j)) (g : ∀ n a j, P j (G.sub n (T.corner a j))) : (T.act G).In P :=
  fun _ j => Class.inf _ (Class.right _ (t j)) (Class.inter _ fun a => Class.comap _ (g _ a j))

@[simps] def actHom (f : A.Hom E) : (T.act A).Hom (T.act E) where
  mat := f.mat.left _
  comm x := by ext ⟨i, b⟩; simp [Mat.app_fun_add, app_smul, f.mat.app_comm B.d fun i a => x (i, a), f.comm]
  mem h := by rw [mem_apply] at h; simpa using ⟨app_mem f.mat h.1, fun a => f.mem (h.2 a)⟩

def actIso (e : A.Iso E) : (T.act A).Iso (T.act E) :=
  ⟨T.actHom e.toHom, e.inv.left _, fun _ => by ext; simp [e.left], fun _ => by ext; simp [e.right], (T.actHom e.symm.toHom).mem⟩

def coneIso (f : A.Hom E) : (T.act f.cone).Iso (T.actHom f).cone where
  mat := .pair (.of fun x p => B.sign p.2 • x (.inl p.1, p.2)) (.pull fun p => (.inr p.1, p.2))
  inv := .of (fun x p => p.1.elim (fun i => B.sign p.2 • x (.inl (i, p.2))) fun i => x (.inr (i, p.2))) (by rintro _ _ _ _ _ _ ⟨_ | _, _⟩ <;> simp)
  left x := by ext ⟨i | i, a⟩ <;> simp
  right x := by ext (i | i) <;> simp
  comm x := by ext (p | p) <;> simp [app_smul, FreeIntComplex.d_sign] <;> abel
  mem {n j x} h := by
    simp only [mem_apply, mem_prod, Sum.forall] at h
    simpa using ⟨⟨fun i => T.graded (fun n _ => n.negOnePow) (h.1.1 i), fun a => add_sub_right_comm n 1 _ ▸ zsmul_mem (h.2 a).1 (B.sign a)⟩, h.1.2,
      fun a => (h.2 a).2⟩
  inv_mem {n j x} h := by
    simp only [mem_apply, mem_prod] at h
    simpa using ⟨⟨fun i => T.graded (fun n _ => n.negOnePow) (h.1.1 i), h.2.1⟩, fun a =>
      ⟨add_sub_right_comm n 1 _ ▸ zsmul_mem (h.1.2 a) (B.sign a), h.2.2 a⟩⟩

@[simps] def comp (T : Oper Ω B J J₁) (U : Oper Ω B' J₁ J') : Oper Ω (B.mul B') J J' where
  sub := U.apply fun _ => T.sub
  corner p j := T.corner p.1 (U.corner p.2 j)
  sub_mono := U.apply_mono fun _ => T.sub_mono
  corner_mono _ := (T.corner_mono _).comp (U.corner_mono _)
  support {_ b} r j := of_row_ne_zero r (fun a => T.corner a.1 (U.corner a.2 j) ≤ T.corner b.1 (U.corner b.2 j)) fun x h => by
    simp only [FreeIntComplex.total_app]
    rw [app_eq_zero fun a r => h _ (T.support r _), app_eq_zero fun a r => h (b.1, a) (T.corner_mono _ (U.support r j))]; simp
  d_mem := U.total_mem (fun _ _ _ l => T.sub_mono l) T.d_mem
  graded {j _} c h := U.mem_apply.2 ⟨fun a => U.graded (fun n i => c (B.deg a + n) (T.corner a i)) ((U.mem_apply.1 h).1 a),
    fun b => T.graded (fun n i => c (n + B'.deg b) i) ((U.mem_apply.1 h).2 b)⟩

def compIso (T : Oper Ω B J J₁) (U : Oper Ω B' J₁ J') (G : Cx Ω J) : (U.act (T.act G)).Iso ((T.comp U).act G) where
  mat := .pull fun p => ((p.1, p.2.1), p.2.2)
  inv := .pull fun p => (p.1.1, p.1.2, p.2)
  left := by simp
  right := by simp
  comm x := by ext p; simp [FreeIntComplex.sign_mul, add_assoc, mul_smul, smul_comm (B.sign _)]
  mem h := by simp_all [sub_sub, add_comm]
  inv_mem h := by simp_all [sub_sub, add_comm]

variable (κ B B') in
def swap : Mat ((κ × B.κ) × B'.κ) ((κ × B'.κ) × B.κ) := .of fun x p => ((B.deg p.2 * B'.deg p.1.2).negOnePow : ℤ) • x ((p.1.1, p.2), p.1.2)

theorem swap_swap (x : (κ × B.κ) × B'.κ → M) : (swap κ B' B).app ((swap κ B B').app x) = x := by ext; simp [swap, smul_smul, mul_comm (B'.deg _)]

structure Commute (T : Oper Ω B J J₁) (U : Oper Ω B' J₁ J') (U' : Oper Ω B' J J₂) (T' : Oper Ω B J₂ J') : Prop where
  first (b j) : T.sub (U.corner b j) = T'.sub j
  second (a j) : U'.sub (T'.corner a j) = U.sub j
  corner (a b j) : T.corner a (U.corner b j) = U'.corner b (T'.corner a j)

namespace Commute

variable {T : Oper Ω B J J₁} {U : Oper Ω B' J₁ J'} {U' : Oper Ω B' J J₂} {T' : Oper Ω B J₂ J'} (c : Commute T U U' T')
include c

theorem symm : Commute U' T' T U := ⟨c.second, c.first, fun _ _ _ => (c.corner ..).symm⟩

theorem swap_mem {n j x} (h : x ∈ (U.act (T.act G)).sub n j) : (swap _ B B').app x ∈ (T'.act (U'.act G)).sub n j := by
  simp only [mem_apply, swap, Mat.of_app, c.first, c.second, c.corner] at h ⊢
  exact ⟨fun p => T'.graded (fun m _ => (m * B'.deg p.2).negOnePow) ((h.2 p.2).1 p.1), fun a =>
    ⟨fun i => U.graded (fun m _ => (B.deg a * m).negOnePow) (h.1 (i, a)), fun b =>
      sub_right_comm n _ _ ▸ zsmul_mem ((h.2 b).2 a) ((B.deg a * B'.deg b).negOnePow : ℤ)⟩⟩

def iso (G : Cx Ω J) : (U.act (T.act G)).Iso (T'.act (U'.act G)) where
  mat := swap _ B B'
  inv := swap _ B' B
  left := swap_swap
  right := swap_swap
  mem := c.swap_mem
  inv_mem := c.symm.swap_mem
  comm x := by
    ext ⟨⟨i, b⟩, a⟩
    simp only [swap, Mat.of_app, FreeIntComplex.total_app, app_smul, B.d_smul fun m => (m * B'.deg b).negOnePow, B'.d_smul fun m => (B.deg a * m).negOnePow]
    simp only [mul_sub, sub_mul, Int.negOnePow_sub, FreeIntComplex.sign, mul_one, one_mul]
    rcases Int.units_eq_one_or (B.deg a).negOnePow with e | e <;> rcases Int.units_eq_one_or (B'.deg b).negOnePow with f | f <;> simp [e, f] <;> abel

end Commute

@[simps] def map (φ : GaussianFoundations.Hom Ω Ω') : Oper Ω' B J J' :=
  { T with
    sub j := φ (T.sub j)
    sub_mono _ _ l := φ.mono (T.sub_mono l)
    d_mem h := φ.le_comap (f := B.d) (fun _ => T.d_mem) h
    graded {j x} c h := by
      let f : Mat B.κ B.κ := .of fun x a => c (B.deg a) (T.corner a j) • x a
      have e {M : Type} [AddCommGroup M] (x : B.κ → M) : f.app x = fun a => c (B.deg a) (T.corner a j) • x a := Mat.of_app ..
      simpa only [Lin.Sub.mem_comap, e] using φ.le_comap (f := f) (Y := T.sub j) (fun _ m => by simpa only [Lin.Sub.mem_comap, e] using T.graded c m) h }

abbrev test [Fintype I] (T : Oper Ω B (Finset I) J') (j : J') : Test Ω I :=
  { B with
    coins := .univ
    corner a := T.corner a j
    sub := T.sub j
    corner_subset := by simp
    support r := ⟨B.support r, T.support r j⟩
    d_mem := T.d_mem
    graded n S h := by simpa using T.graded (fun m U => if m = n ∧ U = S then 1 else 0) h }

end Oper

namespace Test

variable (T U : Test Ω I) {A E : Cx Ω (Finset I)}

abbrev amb : FreeIntComplex := { T with support r := (T.support r).1 }

@[simps] def oper : Oper Ω T.amb (Finset I) (Finset I) where
  sub _ := T.sub
  corner a S := S \ T.coins ∪ T.corner a
  sub_mono := monotone_const
  corner_mono _ _ _ l := Finset.union_subset_union_left (Finset.sdiff_subset_sdiff l le_rfl)
  support r _ := Finset.union_subset_union_right (T.support r).2
  d_mem := T.d_mem
  graded {j _} c h := by
    have := Fintype.ofFinite T.κ
    convert sum_mem (t := Finset.univ.image fun a => (T.deg a, T.corner a)) fun p _ => zsmul_mem (T.graded p.1 p.2 h) (c p.1 (j \ T.coins ∪ p.2)) with a
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))] <;> aesop

theorem oper_act (G) : T.oper.act G = T.act G := rfl

def coneIso (f : A.Hom E) : (T.act f.cone).Iso (T.actHom f).cone := by
  have e : T.actHom f = T.oper.actHom f := by unfold actHom Oper.actHom; congr 1; ext; simp
  exact e ▸ T.oper.coneIso f

def commIso (d : Disjoint T.coins U.coins) (G) : (U.act (T.act G)).Iso (T.act (U.act G)) :=
  Oper.Commute.iso (T := T.oper) (U := U.oper) (U' := U.oper) (T' := T.oper) ⟨fun _ _ => rfl, fun _ _ => rfl, fun a b S => by
    have := T.corner_subset a; have := U.corner_subset b; have := Finset.disjoint_left.1 d; simp only [oper_corner]; grind⟩ G

end Test

namespace Cx

variable (A E : Cx Ω J)

@[irreducible] def degrees : Finset ℤ := (eventually_cofinite.1 E.bounded).toFinset

theorem eq_zero_of_notMem {n j x} (h : x ∈ E.sub n j) (m : n ∉ E.degrees) : x = 0 := by simp_all [degrees]

theorem d_app_d_app_eq_zero (x : E.ι → M) (i) : E.d.app (fun k => E.d.app x k) i = 0 := congrFun (E.dd x) i

def at' (x : E.degrees × E.ι → M) (n : ℤ) : E.ι → M := if h : n ∈ E.degrees then fun i => x (⟨n, h⟩, i) else 0

abbrev amb : FreeIntComplex where
  κ := E.degrees × E.ι
  deg p := p.1
  d := .tuple fun n => if h : n.1 - 1 ∈ E.degrees then E.d.comp (.pull (⟨_, h⟩, ·)) else 0
  dd x := by ext ⟨n, i⟩; simp only [Mat.tuple_app]; split <;> simp; split <;> simp; rename_i h; rw [d_app_d_app_eq_zero E fun k => x (⟨_, h⟩, k)]
  support {_ b} r := of_row_ne_zero r (fun a => b.1.1 = a.1.1 + 1) fun x h => by simp only [Mat.tuple_app]; split <;> simp [h]

theorem ambient_differential_apply (x : E.degrees × E.ι → M) : E.amb.d.app x = fun p => E.d.app (E.at' x (p.1 - 1)) p.2 := by
  ext p; simp only [Mat.tuple_app, at']; split <;> simp

@[simps] def oper : Oper Ω E.amb J J where
  sub j := Lin.Sub.pi fun n => E.sub n j
  corner _ j := j
  sub_mono _ _ l _ h := Lin.Sub.mem_pi.2 fun n => E.mono _ l (Lin.Sub.mem_pi.1 h n)
  corner_mono _ := monotone_id
  support _ := le_rfl
  d_mem {j x} h := by
    rw [ambient_differential_apply, Lin.Sub.mem_pi]; refine fun n => d_mem_pred (x := E.at' x (n - 1)) ?_
    unfold at'; split; exacts [Lin.Sub.mem_pi.1 h ⟨_, ‹_›⟩, zero_mem _]
  graded {j _} c h := Lin.Sub.mem_pi.2 fun n => zsmul_mem (Lin.Sub.mem_pi.1 h n) (c n j)

abbrev mul : Cx Ω J := E.oper.act A

end Cx

end SteinbergForms.Descent
