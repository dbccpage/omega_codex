import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.Bonferroni
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.LengthRules

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Forms
open Submodule LinearMap
universe u
variable {M : Weights} {R : Type u} [Ring R]

variable (M) in
@[ext] structure Sect where
  val : M.S
  deg : M.nef
  mem : val ∈ M.sec deg

instance : Mul (Sect M) := ⟨fun x y => ⟨x.val * y.val, x.deg + y.deg, M.mul_mem x.mem y.mem⟩⟩
instance : One (Sect M) := ⟨⟨1, 0, M.one_mem⟩⟩

variable {x y : Sect M} {xs ys : Multiset (Sect M)} {a b c : M.nef}

@[simp] theorem Sect.val_mul : (x * y).val = x.val * y.val := rfl
@[simp] theorem Sect.deg_mul : (x * y).deg = x.deg + y.deg := rfl
@[simp] theorem Sect.val_one : (1 : Sect M).val = 1 := rfl
@[simp] theorem Sect.deg_one : (1 : Sect M).deg = 0 := rfl

instance : CommMonoid (Sect M) where
  mul_assoc _ _ _ := Sect.ext (mul_assoc ..) (add_assoc ..)
  one_mul _ := Sect.ext (one_mul _) (zero_add _)
  mul_one _ := Sect.ext (mul_one _) (add_zero _)
  mul_comm _ _ := Sect.ext (mul_comm ..) (add_comm ..)

theorem Sect.mem_sub (x : Sect M) (e : a + x.deg = b) : x.val ∈ M.sec (b - a) := by simpa [← e] using x.mem

variable (P : NefGradedModule M R)

@[simps!] def actHom (a b : M.nef) : M.sec (b - a) →+ P.obj a →ₗ[R] P.obj b := .mk' (P.act a b ·) fun s t => LinearMap.ext (P.act_add s.2 t.2)

instance (a) : IsAddTorsionFree (P.obj a) := ⟨fun n z x y e => by
  let s : M.sec (a - a) := ⟨(n : ℚ)⁻¹ • 1, smul_mem _ _ (by simp [M.one_mem])⟩
  have h (x) : actHom P a a s (n • x) = x := by
    rw [map_nsmul, ← LinearMap.smul_apply, ← map_nsmul, actHom_apply, ← Nat.cast_smul_eq_nsmul ℚ]; simp [s, smul_smul, z]
  rw [← h x, ← h y]; exact congrArg _ e⟩

def into (X : Submodule R (P.obj a)) (Y : Submodule R (P.obj b)) : Submodule ℚ M.S where
  carrier := {s | s ∈ M.sec (b - a) ∧ ∀ x ∈ X, P.act a b s x ∈ Y} ∩ {s | ∀ q : ℚ, ∀ x ∈ X, P.act a b (q • s) x ∈ Y}
  zero_mem' := by simp [show P.act a b 0 = 0 from (actHom P a b).map_zero]
  add_mem' h k := ⟨⟨add_mem h.1.1 k.1.1, fun x m => P.act_add h.1.1 k.1.1 x ▸ add_mem (h.1.2 x m) (k.1.2 x m)⟩, fun q x m => by
    rw [smul_add, P.act_add (smul_mem _ q h.1.1) (smul_mem _ q k.1.1)]; exact add_mem (h.2 q x m) (k.2 q x m)⟩
  smul_mem' q _ h := ⟨⟨smul_mem _ q h.1.1, h.2 q⟩, fun r => by rw [smul_smul]; exact h.2 _⟩

variable {P} in
theorem mul_mem_into {X : Submodule R (P.obj a)} {Y : P.Sub} {s t} (h : s ∈ M.sec (c - a)) (k : t ∈ M.sec (b - c))
    (l : ∀ x ∈ X, P.act a c s x ∈ Y.obj c) : s * t ∈ into P X (Y.obj b) :=
  have e {t} (k : t ∈ M.sec (b - c)) (x m) : P.act a b (s * t) x ∈ Y.obj b := by rw [mul_comm, ← P.act_act k h]; exact Y.act_mem k (l x m)
  ⟨⟨by simpa using M.mul_mem h k, e k⟩, fun q => by rw [← mul_smul_comm]; exact e (smul_mem _ q k)⟩

variable {P} in
theorem mul_mem_into_top {Y : Submodule R (P.obj b)} {s t} (h : s ∈ M.sec (b - c)) (k : t ∈ M.sec (c - a)) (l : range (P.act c b s) ≤ Y) :
    s * t ∈ into P (⊤ : Submodule R (P.obj a)) Y :=
  have e {t} (k : t ∈ M.sec (c - a)) (x) : P.act a b (s * t) x ∈ Y := l ⟨_, P.act_act h k x⟩
  ⟨⟨by simpa using M.mul_mem h k, fun x _ => e k x⟩, fun q x _ => by rw [← mul_smul_comm]; exact e (smul_mem _ q k) x⟩

def mult (x : Sect M) (b : M.nef) : Submodule R (P.obj b) := ⨆ (a) (_ : a + x.deg = b), range (P.act a b x.val)

variable {P}

theorem mult_eq (e : a + x.deg = b) : mult P x b = range (P.act a b x.val) := by subst e; simp [mult]

theorem mult_mul_le : mult P (x * y) b ≤ mult P x b := iSup₂_le fun a e => by
  have k : a + y.deg + x.deg = b := by rw [← e, Sect.deg_mul]; abel
  rw [mult_eq k]; rintro _ ⟨z, rfl⟩; exact ⟨_, P.act_act (x.mem_sub k) (y.mem_sub rfl) z⟩

theorem map_mult (e : a + x.deg = b) : (mult P y a).map (P.act a b x.val) ≤ mult P (x * y) b := map_le_iff_le_comap.2 <| iSup₂_le fun c k => by
  rw [mult_eq (a := c) (b := b) (by rw [← e, ← k, Sect.deg_mul]; abel)]
  rintro _ ⟨z, rfl⟩; exact ⟨z, (P.act_act (x.mem_sub e) (y.mem_sub k) z).symm⟩

variable (A : P.Sub) {B : P.Sub}

def ideal (xs : Multiset (Sect M)) (b : M.nef) : Submodule R (P.obj b) := A.obj b ⊔ ⨆ x ∈ xs, mult P x b

@[simp] theorem ideal_zero : ideal A 0 b = A.obj b := by simp [ideal]
theorem ideal_cons : ideal A (x ::ₘ xs) b = mult P x b ⊔ ideal A xs b := by simp [ideal, iSup_or, iSup_sup_eq, sup_left_comm]

theorem map_ideal (e : a + x.deg = b) : (ideal A xs a).map (P.act a b x.val) ≤ ideal A xs b := by
  induction xs using Multiset.induction with
  | empty => simpa using map_le_iff_le_comap.2 fun _ => A.act_mem (x.mem_sub e)
  | cons y xs h => grw [ideal_cons, ideal_cons, Submodule.map_sup, h, map_mult e, mul_comm, mult_mul_le]

variable [Length R]

def colength (xs : Multiset (Sect M)) (b : M.nef) : ℝ := rlen (⊤ : Submodule R (P.obj b)) - rlen (ideal A xs b)

def cut (xs : Multiset (Sect M)) (a : M.nef) : ℝ := colength A xs (a + total Sect.deg xs)

theorem cut_eq (b) (e : a + total Sect.deg xs = b) : cut A xs a = colength A xs b := e ▸ rfl

variable [∀ a, Short R (P.obj a)]

theorem colength_nonneg (xs b) : 0 ≤ colength A xs b := sub_nonneg.2 (realLength_mono le_top)

theorem colength_le_add (e : a + x.deg = b) (h : (ideal A ys a).map (P.act a b x.val) ≤ ideal A xs b) :
    colength A xs b ≤ colength A ys a + colength A (x ::ₘ xs) b := by
  have := length_map_sup_sub_le _ h ⊤
  simp only [colength, ideal_cons, mult_eq e]; simp only [Submodule.map_top, top_sup_eq] at this; linarith

theorem defect_nonneg (x xs a) : 0 ≤ defect Sect.deg (cut A) x xs a := by
  have e : a + total Sect.deg xs + x.deg = a + x.deg + total Sect.deg xs := by abel
  rw [defect, cut_eq A (xs := x ::ₘ xs) (a + x.deg + total Sect.deg xs) (by simp [add_assoc])]
  exact sub_nonneg.2 (colength_le_add A e (map_ideal A e))

theorem cut_one : cut A (1 ::ₘ xs) a = 0 := by
  rw [cut, colength, ideal_cons, mult_eq (x := 1) (add_zero _), Sect.val_one, range_eq_top.2 fun z => ⟨z, P.act_one ..⟩]; simp

theorem cut_mul_le : cut A ((x * y) ::ₘ xs) a ≤ cut A (x ::ₘ xs) a + cut A (y ::ₘ xs) (a + x.deg) := by
  have e : a + total Sect.deg (x ::ₘ xs) + y.deg = a + total Sect.deg ((x * y) ::ₘ xs) := by simp; abel
  rw [cut_eq A (xs := y ::ₘ xs) (a + total Sect.deg ((x * y) ::ₘ xs)) (by simp [add_assoc])]
  refine (colength_le_add A (ys := x ::ₘ xs) e ?_).trans_eq (congrArg _ ?_)
  · grw [ideal_cons, ideal_cons, Submodule.map_sup, map_ideal A e, map_mult e, mul_comm y]
  · simp only [colength, ideal_cons, ← sup_assoc, sup_eq_left.2 (mul_comm y x ▸ mult_mul_le (P := P) (x := y) (y := x))]

theorem le_cut_mul : cut A (x ::ₘ xs) (a + y.deg) + cut A (y ::ₘ xs) (a + x.deg) ≤ cut A ((x * y) ::ₘ xs) a + cut A (y ::ₘ x ::ₘ xs) a := by
  let b := a + x.deg + y.deg + total Sect.deg xs
  rw [cut_eq A b, cut_eq A b, cut_eq A b, cut_eq A b]
  · have h := length_sup_add_inf₂ (ideal A (y ::ₘ xs) b) (ideal A (x ::ₘ xs) b)
    have k : ideal A ((x * y) ::ₘ xs) b ≤ ideal A (y ::ₘ xs) b ⊓ ideal A (x ::ₘ xs) b := by
      simp only [ideal_cons]; exact le_inf (by grw [mul_comm, mult_mul_le]) (by grw [mult_mul_le])
    rw [show ideal A (y ::ₘ xs) b ⊔ ideal A (x ::ₘ xs) b = ideal A (y ::ₘ x ::ₘ xs) b by simp only [ideal_cons]; ac_rfl] at h
    unfold colength; linarith [realLength_mono k]
  all_goals simp only [total_cons, Sect.deg_mul, b]; abel

theorem deg_prod (p : List (Sect M)) : p.prod.deg = total Sect.deg (p : Multiset _) := by induction p <;> simp [*, ← Multiset.cons_coe]

theorem cut_prod_le (xs a) (p : List (Sect M)) : cut A (p.prod ::ₘ xs) a ≤ cut A xs (a + p.prod.deg) - cut A xs a + along Sect.deg (cut A) xs a p := by
  induction p generalizing a with
  | nil => simp [cut_one]
  | cons x p h => grw [List.prod_cons, cut_mul_le, h, along, defect, Sect.deg_mul, add_assoc a]; linarith

theorem le_cut_prod (xs a) (p : List (Sect M)) :
    cut A xs (a + p.prod.deg) - cut A xs a + along Sect.deg (cut A) xs a p - cuts Sect.deg (cut A) xs a p ≤ cut A (p.prod ::ₘ xs) a := by
  induction p generalizing a with
  | nil => simp [cut_one]
  | cons x p h =>
    rw [List.prod_cons, along, cuts, defect, Sect.deg_mul, ← add_assoc a]
    linarith [h (a + x.deg), cut_prod_le A (x ::ₘ xs) a p, le_cut_mul A (x := x) (y := p.prod) (xs := xs) (a := a)]

theorem along_cut_le (xs a p) : along Sect.deg (cut A) xs a p ≤ cut A xs a + cuts Sect.deg (cut A) xs a p := by
  have : cut A (p.prod ::ₘ xs) a ≤ cut A xs (a + p.prod.deg) := by
    rw [cut_eq A (a + p.prod.deg + total Sect.deg xs) (by simp [add_assoc]), cut, colength, colength, ideal_cons]; gcongr; exact le_sup_right
  linarith [le_cut_prod A xs a p]

variable {A}

theorem cut_anti (l : ∀ a, A.obj a ≤ B.obj a) (xs a) : cut B xs a ≤ cut A xs a := by unfold cut colength ideal; grw [l]

theorem along_cut_sub_le (l : ∀ a, A.obj a ≤ B.obj a) (xs a p) :
    along Sect.deg (cut A) xs a p - cut A xs a - cuts Sect.deg (cut A) xs a p ≤ along Sect.deg (cut B) xs a p - cut B xs a := by
  suffices cut A (p.prod ::ₘ xs) a - cut B (p.prod ::ₘ xs) a ≤ cut A xs (a + p.prod.deg) - cut B xs (a + p.prod.deg) by
    linarith [le_cut_prod A xs a p, cut_prod_le B xs a p]
  have e : a + total Sect.deg (p.prod ::ₘ xs) = a + p.prod.deg + total Sect.deg xs := by simp [add_assoc]
  have := length_map_sup_sub_le .id (B := ideal A xs (a + p.prod.deg + total Sect.deg xs)) (B' := ideal B xs _)
    (by rw [map_id]; unfold ideal; grw [l]) (mult P p.prod _)
  rw [cut_eq A _ e, cut_eq B _ e]; simp only [cut, colength, ideal_cons, map_id] at this ⊢; linarith

end SteinbergRankThree.Bundles.Curves.Forms
