import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Basic

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Lin.Sub Filter

variable {Ω Ω' : Lin} {J I Λ : Type} [Preorder J] [DecidableEq I]

namespace Kernel
variable {ι κ M : Type} [AddCommGroup M]

@[simp] theorem app_units (f : Mat ι κ) (c : ℤˣ) (x : ι → M) : f.app (fun a => c • x a) = fun b => c • f.app x b := app_smul f c x

@[simp] theorem app_neg (f : Mat ι κ) (x : ι → M) : f.app (fun a => -x a) = fun b => -f.app x b := map_neg f.app x

@[simp] theorem units_mem {X : Ω.Sub ι} (c : ℤˣ) {x : ι → Ω.M} : (fun a => c • x a) ∈ X ↔ x ∈ X := by
  rcases Int.units_eq_one_or c with rfl | rfl <;> simp [← Pi.neg_def]

@[simp] theorem fun_neg_mem {X : Ω.Sub ι} {x : ι → Ω.M} : (fun a => -x a) ∈ X ↔ x ∈ X := neg_mem_iff (x := x)

end Kernel

@[simps] def Cx.Iso.ofSigns {A E : Cx Ω J} (e : E.ι ≃ A.ι) (s : E.ι → ℤˣ)
    (c : ∀ {M : Type} [AddCommGroup M] (x : A.ι → M) i, E.d.app (fun i => s i • x (e i)) i = s i • A.d.app x (e i))
    (m : ∀ {n S x}, (fun i => s i • x (e i)) ∈ E.sub n S ↔ x ∈ A.sub n S) : A.Iso E where
  mat := .of (fun x i => s i • x (e i)) (by simp [Units.smul_def])
  comm x := by simpa [funext_iff] using c x
  mem h := by simpa using m.2 h
  inv := .of (fun x i => s (e.symm i) • x (e.symm i)) (by simp [Units.smul_def])
  left := by simp [smul_smul]
  right := by simp [smul_smul]
  inv_mem h := m.1 (by simpa [smul_smul] using h)

namespace Family.Iso
variable {F F' F'' : Family Ω J Λ} (f : F.Iso F') (g : F'.Iso F'')

def twist (j : Λ → ℤ) : (F.twist j).Iso (F'.twist j) := .ofSigns f.e f.sign f.comm f.mem_iff

@[simp] theorem twist_toHom (j) : (f.twist j).toHom = f.hom j := rfl

include f in
theorem h_eq [Ranked Ω] (j) : (F.twist j).h = (F'.twist j).h := (f.twist j).isQuasi.h_eq

@[simps] def trans : F.Iso F'' where
  e := g.e.trans f.e
  sign i := g.sign i * f.sign (g.e i)
  comm x i := by simp [mul_smul, g.comm fun i => f.sign i • x (f.e i), f.comm]
  mem_iff {_ _ _ _} := by rw [← f.mem_iff, ← g.mem_iff]; simp [mul_smul]
  e_move := by simp [e_move]
  sign_move := by simp [e_move, sign_move]

end Family.Iso

namespace Kernel
variable {K K' K'' : Kernel Ω I Λ} (s s' : Form Ω Λ) (C C' : Finset I) {L : Set Λ}

namespace Iso
variable (f : K.Iso K') (g : K'.Iso K'')

variable (K) in
def refl : K.Iso K := by refine ⟨.refl _, 1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem symm_move (a i) : f.e.symm (K.move a i) = K'.move a (f.e.symm i) := by simp [Equiv.symm_apply_eq, e_move]

def symm : K'.Iso K where
  e := f.e.symm
  sign i := f.sign (f.e.symm i)
  coins := f.coins.symm
  deg := by simp [f.deg]
  corner := by simp [f.corner]
  box := by simp [f.box]
  comm x i := by
    have := f.comm (fun i => f.sign (f.e.symm i) • x (f.e.symm i)) (f.e.symm i)
    simp [smul_smul] at this; simp [this, smul_smul]
  mem_iff {x} := by rw [← f.mem_iff]; simp [smul_smul]
  e_move := f.symm_move
  sign_move := by simp [symm_move, sign_move]

def trans : K.Iso K'' where
  e := g.e.trans f.e
  sign i := g.sign i * f.sign (g.e i)
  coins := g.coins.trans f.coins
  deg := by simp [f.deg, g.deg]
  corner := by simp [f.corner, g.corner]
  box := by simp [f.box, g.box]
  comm x i := by simp [mul_smul, g.comm fun i => f.sign i • x (f.e i), f.comm]
  mem_iff {x} := by rw [← f.mem_iff, ← g.mem_iff]; simp [mul_smul]
  e_move := by simp [e_move]
  sign_move := by simp [e_move, sign_move]

@[simps] def act (G : Cx Ω (Finset I)) : (K.act G).Iso (K'.act G) where
  e := .prodCongr (.refl _) f.e
  sign p := f.sign p.2
  comm x p := by simp [f.comm fun a => x (p.1, a), Test.sign, f.deg, smul_comm (f.sign _)]
  mem_iff {j n S x} := by
    simp only [mem_inf, mem_right, mem_inter, mem_within, Lin.Sub.mem_comap, Mat.pull_app]
    exact and_congr (forall_congr' fun i => and_congr (f.mem_iff (x := fun a => x (i, a))) (f.e.forall_congr (by simp [f.box, smul_eq_zero_iff_eq])))
      (f.e.forall_congr (by simp [f.deg, f.corner, f.coins]))
  e_move := by simp [e_move]
  sign_move := by simp [sign_move]

theorem act_natural {A E : Cx Ω (Finset I)} (u : A.Hom E) (j) {M : Type} [AddCommGroup M] (x : A.ι × K.κ → M) :
    ((K'.twist j).actHom u).mat.app (((f.act A).hom j).mat.app x) = ((f.act E).hom j).mat.app (((K.twist j).actHom u).mat.app x) := by
  simp [Test.actHom]

def cone : (K.cone s C).Iso (K'.cone s C) where
  e := .sumCongr (.prodCongr f.e (.refl _)) f.e
  sign := Sum.elim (f.sign ·.1) f.sign
  coins := by simp [f.coins]
  deg := by simp [f.deg]
  corner := by simp [f.corner]
  box := by simp [f.box]
  comm x := by
    rintro (p | i)
    · simp [f.comm fun a => x (.inl (a, p.2))]
    · simp [f.comm fun a => x (.inr a), e_move, sign_move, Finset.smul_sum]
  mem_iff {x} := by simp [← f.mem_iff]; exact fun _ _ => f.e.forall_congr fun _ => .rfl
  e_move := by simp [e_move]
  sign_move := by simp [sign_move]

def test (s : I → Form Ω Λ) : ∀ l, (K.test s l).Iso (K'.test s l)
  | [] => f
  | _ :: l => (test s l).cone _ _

end Iso

variable (K K') (σ : I → Form Ω Λ) {l l' : List I}

@[simp] theorem coins_test (l) : (K.test σ l).coins = l.toFinset ∪ K.coins := by induction l <;> simp [*]

theorem test_append (l l') : K.test σ (l ++ l') = (K.test σ l').test σ l := List.foldr_append

theorem test_congr {σ τ : I → Form Ω Λ} (h : ∀ k ∈ l, σ k = τ k) : K.test σ l = K.test τ l := by induction l <;> simp_all

def coneComm : ((K.cone s C).cone s' C').Iso ((K.cone s' C').cone s C) where
  e :=
    { toFun := Sum.elim (fun p => p.1.elim (fun q => .inl (.inl (q.1, p.2), q.2)) fun i => .inr (.inl (i, p.2))) (Sum.map (Prod.map .inr id) .inr)
      invFun := Sum.elim (fun p => p.1.elim (fun q => .inl (.inl (q.1, p.2), q.2)) fun i => .inr (.inl (i, p.2))) (Sum.map (Prod.map .inr id) .inr)
      left_inv := by rintro (⟨_ | _, _⟩ | _ | _) <;> rfl
      right_inv := by rintro (⟨_ | _, _⟩ | _ | _) <;> rfl }
  sign := Sum.elim (·.1.elim (-1) 1) 1
  coins := Finset.union_left_comm ..
  deg := by simp
  corner := by simp [Finset.union_left_comm]
  box := by simp [sub_right_comm]
  comm x := by rintro (⟨_ | _, _⟩ | _ | _) <;> simp <;> abel
  mem_iff {x} := by simp [forall_and]; aesop
  e_move := by simp
  sign_move := by simp

theorem test_perm (p : l.Perm l') : Nonempty ((K.test σ l).Iso (K.test σ l')) := by
  induction p with
  | nil => exact ⟨.refl _⟩
  | cons _ _ h => exact ⟨h.some.cone _ _⟩
  | swap => exact ⟨coneComm ..⟩
  | trans _ _ h k => exact ⟨h.some.trans k.some⟩

@[simps] def actCone {k : I} (m : k ∉ K.coins) (G : Cx Ω (Finset I)) : ((K.cone s {k}).act G).Iso ((K.act G).coin s k) where
  e := (Equiv.sumCongr (.prodAssoc ..) (.refl _)).trans (Equiv.prodSumDistrib ..).symm
  sign _ := 1
  comm x := by rintro (⟨⟨_, _⟩, _⟩ | ⟨_, _⟩) <;> simp [Test.sign, Int.negOnePow_sub] <;> abel
  mem_iff {j n S x} := by
    have e : S \ insert k K.coins = S.erase k \ K.coins := by grind
    have e' (a) : insert k (S.erase k \ K.coins ∪ K.corner a) = insert k S \ K.coins ∪ K.corner a := by grind
    simp [e, e', forall_and, sub_sub_eq_add_sub]; aesop
  e_move := by simp
  sign_move := by simp

def mulComm : (K.mul K').Iso (K'.mul K) where
  e := .prodComm ..
  sign p := (K'.deg p.1 * K.deg p.2).negOnePow
  coins := Finset.union_comm ..
  deg _ := add_comm ..
  corner _ := Finset.union_comm ..
  box _ _ := and_comm
  comm x := fun (b, a) => by
    simp only [Mat.of_app, Units.smul_def]
    erw [K'.amb.d_smul fun m => (m * K.deg a).negOnePow, K.amb.d_smul fun m => (K'.deg b * m).negOnePow]
    simp only [mul_sub, sub_mul, Int.negOnePow_sub, Test.sign, mul_one, one_mul]
    rcases Int.units_eq_one_or (K.deg a).negOnePow with e | e <;> rcases Int.units_eq_one_or (K'.deg b).negOnePow with f | f <;> simp [e, f] <;> abel
  mem_iff {x} := by
    have h {K K' : Kernel Ω I Λ} {x} (m : x ∈ K.sub.tens K'.sub) : (fun p => (K'.deg p.1 * K.deg p.2).negOnePow • x p.swap) ∈ K'.sub.tens K.sub :=
      mem_tens.2 ⟨fun a => smul_mem K'.toTest (fun n _ => (n * K.deg a).negOnePow) ((mem_tens.1 m).2 a),
        fun b => smul_mem K.toTest (fun n _ => (K'.deg b * n).negOnePow) ((mem_tens.1 m).1 b)⟩
    exact ⟨fun m => by simpa [smul_smul, mul_comm] using h m, h⟩
  e_move := by simp
  sign_move := by simp

variable {K} in
def mulCone (o : K.Only L) (w : ∀ l ∈ L, s.width l = 0) : ((K.mul K').cone s C).Iso (K.mul (K'.cone s C)) where
  e := (Equiv.prodSumDistrib ..).trans (.sumCongr (Equiv.prodAssoc ..).symm (.refl _))
  sign _ := 1
  coins := Finset.union_left_comm ..
  deg := by simp [add_sub_assoc]
  corner := by simp [Finset.union_left_comm]
  box j := by simp [o.box (j := j - s.width) (j' := j) (by simpa using w)]
  comm x := by
    have this (c) := o.move (a := s.exp c) fun l m => le_antisymm (w l m ▸ s.exp_le c l) (s.exp_nonneg c l)
    rintro ⟨_, _ | _⟩ <;> simp [this, Test.sign, Int.negOnePow_sub] <;> abel
  mem_iff {x} := by simp [forall_and]; aesop
  e_move := by simp
  sign_move := by simp

variable {K K'}

theorem Only.cone (o : K.Only L) : (K.cone s C).Only L :=
  ⟨fun h => by simp [o.move h], fun {j j'} h => by simp [o.box h, o.box (j := j - s.width) (j' := j' - s.width) (by simpa using h)]⟩

theorem Only.test (o : K.Only L) : ∀ l, (K.test σ l).Only L
  | [] => o
  | _ :: l => (o.test l).cone _ _

theorem Only.map (o : K.Only L) (φ : GaussianFoundations.Hom Ω Ω') : (K.map φ).Only L := ⟨o.1, o.2⟩

theorem Only.mono {L'} (o : K.Only L) (h : L ⊆ L') : K.Only L' := ⟨fun e => o.1 fun l m => e l (h m), fun e => o.2 fun l m => e l (h m)⟩

theorem test_mul_right (o : K.Only L) (K') (w : ∀ k ∈ l, ∀ i ∈ L, (σ k).width i = 0) : Nonempty (((K.mul K').test σ l).Iso (K.mul (K'.test σ l))) := by
  induction l with
  | nil => exact ⟨.refl _⟩
  | cons k l h => exact ⟨((h fun k m => w k (.tail _ m)).some.cone _ _).trans (mulCone _ _ _ o (w k (.head _)))⟩

theorem test_mul {L'} (o : K.Only L) (o' : K'.Only L') (w : ∀ k ∈ l, ∀ i ∈ L', (σ k).width i = 0) (w' : ∀ k ∈ l', ∀ i ∈ L, (σ k).width i = 0) :
    Nonempty (((K.mul K').test σ (l ++ l')).Iso ((K.test σ l).mul (K'.test σ l'))) := by
  rw [test_append]
  exact ⟨((((test_mul_right σ o K' w').some.trans (mulComm ..)).test σ l).trans (test_mul_right σ (o'.test σ l') K w).some).trans (mulComm ..)⟩

@[simps!] def actMul (d : Disjoint K.coins K'.coins) (j : Λ → ℤ) (G : Cx Ω (Finset I)) :
    (((K.mul K').twist j).act G).Iso ((K'.twist j).act ((K.twist j).act G)) :=
  .ofSigns (.prodAssoc ..) (fun _ => 1) (fun x p => by simp [Test.sign, Int.negOnePow_add, add_assoc, smul_smul, mul_comm]) fun {n S x} => by
    have e (a b) : (S \ K'.coins ∪ K'.corner b) \ K.coins ∪ K.corner a = S \ (K.coins ∪ K'.coins) ∪ (K.corner a ∪ K'.corner b) := by
      have := K'.corner_subset b; have := Finset.disjoint_left.1 d; grind
    have f (a b) : n - K'.deg b - K.deg a = n - (K.deg a + K'.deg b) := by ring
    simp only [mem_inf, mem_right, mem_inter, mem_within, mem_tens, Lin.Sub.mem_comap, Mat.pull_app, e, f, Prod.forall, one_smul, Equiv.prodAssoc_apply,
      not_and_or, or_imp, forall_and]
    aesop

end Kernel
end SteinbergForms.Descent
