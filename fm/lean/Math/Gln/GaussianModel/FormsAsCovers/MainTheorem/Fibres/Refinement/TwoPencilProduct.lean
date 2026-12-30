import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.RegularTensor

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Grand.Limit RamanujanBound Finset Filter TensorProduct

variable {P P' A A' : Type} [Divisors P] [Divisors P'] [Ring A] [Ring A'] [Algebra ℚ A] [Algebra ℚ A'] {d d' : ℕ}

def square (u : units P × units P) (ρ : ℕ) (i k : ℤ) : P → ℝ := ρ • (|u.1.1| + |u.2.1|) + i • u.1.1 + k • u.2.1

section
variable {u : units P × units P} {ρ ρ' : ℕ} {i k i' k' : ℤ}

theorem convex_abs (u : units P) : IsConvex |u.1| := Divisors.sup_mem (Divisors.unit_mem u.2) (Divisors.unit_mem (neg_mem u.2))

theorem convex_square : IsConvex (square u ρ i k) :=
  ((((convex_abs _).plus (convex_abs _)).nsmul' ρ).plus (Divisors.unit_mem (zsmul_mem u.1.2 i))).plus (Divisors.unit_mem (zsmul_mem u.2.2 k))

theorem square_add : square u (ρ + ρ') (i + i') (k + k') = square u ρ i k + square u ρ' i' k' := by unfold square; module

theorem square_mono (l : ρ ≤ ρ') : square u ρ i k ≤ square u ρ' i k := by unfold square; gcongr

theorem square_succ : square u (ρ + 1) i k = square u ρ 0 k + |u.2.1| + (-u.1.1)⁺ + u.1.1⁺ + i • u.1.1 := by
  rw [square, square, ← posPart_add_negPart u.1.1, posPart_neg]; module

end

variable (F : Tests.Filtration (convex P) d A) (F' : Tests.Filtration (convex P') d' A')

structure Product where
  whole : IsWhole F
  whole' : IsWhole F'
  u : ℕ → units P × units P
  v : ℕ → units P' × units P'
  x : (P → ℝ) → Fin (d + 1) → Subring.center A
  exact {L : P → ℝ} : IsConvex L → (∀ i, (x L i).1 ∈ F.sec L) ∧ ∀ Q, IsConvex Q → IsExact (x L) fun n => F.sec (Q + n • L)

variable {F F'} {Λ : Type} [AddCommGroup Λ]

def Series (M Λ : Type) [Ring M] : Type := AddMonoidAlgebra M (ℤ × Λ)

namespace Series
variable {M : Type} [Ring M] {k j : ℤ × Λ} {a b : M} {p p' : Series M Λ}

instance instRing : Ring (Series M Λ) := inferInstanceAs (Ring (AddMonoidAlgebra ..))

def single (k : ℤ × Λ) : M →+ Series M Λ := AddMonoidAlgebra.singleAddHom k
def coeff (k : ℤ × Λ) : Series M Λ →+ M := .mk' (AddMonoidAlgebra.coeff · k) fun _ _ => rfl
def support (p : Series M Λ) : Finset (ℤ × Λ) := (AddMonoidAlgebra.coeff p).support

@[simp] theorem single_mul : single k a * single j b = single (k + j) (a * b) := AddMonoidAlgebra.single_mul_single ..
theorem single_one : single 0 1 = (1 : Series M Λ) := rfl
theorem mem_support : k ∈ p.support ↔ coeff k p ≠ 0 := Finsupp.mem_support_iff
theorem sum_single (p : Series M Λ) : ∑ k ∈ p.support, single k (coeff k p) = p := AddMonoidAlgebra.sum_coeff_single p
theorem ext (h : ∀ k, coeff k p = coeff k p') : p = p' := AddMonoidAlgebra.ext (Finsupp.ext h)
@[simp] theorem coeff_self : coeff k (single k a) = a := Finsupp.single_eq_same
theorem coeff_ne (h : k ≠ j) : coeff j (single k a) = 0 := Finsupp.single_eq_of_ne' h

theorem coeff_mul : coeff (k + j) (single k a * p) = a * coeff j p := (AddMonoidAlgebra.coeff_single_mul_apply ..).trans (by rw [neg_add_cancel_left]; rfl)

theorem commute (h : ∀ b, Commute a b) : Commute (single k a) p := p.sum_single ▸ .sum_right _ _ _ fun _ _ => by simp [commute_iff_eq, add_comm, (h _).eq]

@[simps] def const : M →+* Series M Λ := ⟨⟨⟨single 0, rfl⟩, by simp⟩, map_zero (single 0), map_add (single 0)⟩

theorem exists_lift {N : Type} [AddCommGroup N] (f : ℤ × Λ → M →+ N) : ∃ φ : Series M Λ →+ N, ∀ k a, φ (single k a) = f k a :=
  ⟨(Finsupp.liftAddHom f).comp (.mk' AddMonoidAlgebra.coeff fun _ _ => rfl), Finsupp.liftAddHom_apply_single f⟩

attribute [irreducible] single coeff support

end Series

open Series

variable (A A' Λ) in
abbrev Terms := Series (A ⊗[ℚ] A') Λ

@[simps] def central (k : ℤ × Λ) (x : Subring.center A) : Subring.center (ℕ → Terms A A' Λ) :=
  ⟨fun _ => single k (left A' x).1, Subring.mem_center_iff.2 fun _ => funext fun _ => (commute fun p => (Subring.mem_center_iff.1 (left A' x).2 p).symm).symm⟩

instance : Module (Subring.center (ℕ → Terms A A' Λ)) (ℕ → Terms A A' Λ) := (fun (M : Type) [Ring M] => (inferInstance : Module (Subring.center M) M)) _

namespace Product
variable (X : Product F F') {D D' : P → ℝ} {q ρ ρ' : ℕ} {i k : ℤ} {p p' : Terms A A' Λ}

def column (q : ℕ) (D : P → ℝ) (ρ : ℕ) (k : ℤ) : AddSubgroup (A ⊗[ℚ] A') := ⨆ i, tens (F.sec (D + square (X.u q) ρ (-i) (-k))) (F'.sec (square (X.v q) ρ i k))

def level (q : ℕ) (D : P → ℝ) (ρ : ℕ) : AddSubgroup (Terms A A' Λ) where
  carrier := {p | ∀ k, coeff k p ∈ X.column q D ρ k.1}
  zero_mem' _ := by rw [map_zero]; exact zero_mem _
  add_mem' a b k := by rw [map_add]; exact add_mem (a k) (b k)
  neg_mem' a k := by rw [map_neg]; exact neg_mem (a k)

variable {X}

theorem column_le {N} : X.column q D ρ k ≤ N ↔ ∀ i, ∀ a ∈ F.sec (D + square (X.u q) ρ (-i) (-k)), ∀ b ∈ F'.sec (square (X.v q) ρ i k), a ⊗ₜ b ∈ N := by
  simp only [column, iSup_le_iff, tens_le]

theorem single_mem {k : ℤ × Λ} {a b} (i) (x : a ∈ F.sec (D + square (X.u q) ρ (-i) (-k.1))) (y : b ∈ F'.sec (square (X.v q) ρ i k.1)) :
    single k (a ⊗ₜ b) ∈ X.level q D ρ := fun j => by
  obtain rfl | e := eq_or_ne k j
  exacts [by simpa using column_le.1 le_rfl i a x b y, by simp [coeff_ne e]]

theorem level_le {N : AddSubgroup (Terms A A' Λ)}
    (h : ∀ k i, ∀ a ∈ F.sec (D + square (X.u q) ρ (-i) (-Prod.fst k)), ∀ b ∈ F'.sec (square (X.v q) ρ i k.1), single k (a ⊗ₜ b) ∈ N) : X.level q D ρ ≤ N :=
  fun p m => p.sum_single ▸ sum_mem fun k _ => (column_le (N := N.comap (single k))).2 (h k) (m k)

theorem level_mono (m : p ∈ X.level q D ρ) (l : ρ ≤ ρ') : p ∈ X.level q D ρ' :=
  level_le (fun _ i _ x _ y => single_mem i (sec_mono x (add_le_add le_rfl (square_mono l))) (sec_mono y (square_mono l))) m

theorem level_mul (m : p ∈ X.level q D ρ) (m' : p' ∈ X.level q D' ρ') : p * p' ∈ X.level q (D + D') (ρ + ρ') := by
  refine level_le (N := .comap (.mulRight p') (X.level q (D + D') (ρ + ρ'))) (fun k i a x b y => level_le 
    (N := .comap (.mulLeft (single k (a ⊗ₜ b))) (X.level q (D + D') (ρ + ρ'))) (fun k' i' a' x' b' y' => ?_) m') m
  simpa using single_mem (X := X) (D := D + D') (k := k + k') (i + i') (sec_congr (F.mul x x') (by rw [Prod.fst_add, neg_add, neg_add, square_add]; abel))
    (sec_congr (F'.mul y y') square_add.symm)

variable (X Λ) in
def sec (D : P → ℝ) : AddSubgroup (ℕ → Terms A A' Λ) where
  carrier := {s | ∀ᶠ ρ in atTop, ∀ q, s q ∈ X.level q D ρ}
  zero_mem' := .of_forall fun _ _ => zero_mem _
  add_mem' a b := (Eventually.and a b).mono fun _ k q => add_mem (k.1 q) (k.2 q)
  neg_mem' a := Eventually.mono a fun _ k q => neg_mem (k q)

theorem mem_sec {s} (ρ) (h : ∀ q, s q ∈ X.level q D ρ) : s ∈ X.sec Λ D := (eventually_ge_atTop ρ).mono fun _ l q => level_mono (h q) l

theorem left_mem {a} (l : Λ) (m : a ∈ F.sec D) : (fun _ => single (0, l) (a ⊗ₜ 1)) ∈ X.sec Λ D :=
  mem_sec 0 fun _ => single_mem 0 (by simpa [square]) (F'.one (by simp [square]))

theorem one_mem (l : 0 ≤ D) : 1 ∈ X.sec Λ D := Set.mem_of_eq_of_mem (funext fun _ => single_one.symm) (left_mem 0 (F.one l))

theorem mul_mem {s t} (a : s ∈ X.sec Λ D) (b : t ∈ X.sec Λ D') : s * t ∈ X.sec Λ (D + D') :=
  let ⟨_, a, b⟩ := (Eventually.and a b).exists; mem_sec _ fun q => level_mul (a q) (b q)

theorem exact_column {Q L} (c : IsConvex L) (h : IsConvex Q) : IsExact (left A' <| X.x L ·) fun n => X.column q (Q + n • L) (ρ + 1) k := by
  have := exact_chain X.whole X.whole' (X.exact c).1 c (X.exact c).2
    (h.plus (((convex_square (u := X.u q) (ρ := ρ) (i := 0) (k := -k)).plus (convex_abs (X.u q).2)).plus (convex_pos (X.u q).1.2)))
    (((convex_square (u := X.v q) (ρ := ρ) (i := 0) (k := k)).plus (convex_abs (X.v q).2)).plus (convex_pos (neg_mem (X.v q).1.2))) (neg_mem (X.u q).1.2) (X.v q).1.2
  refine (congrArg _ (funext fun n => iSup_congr fun i => congrArg₂ tens (congrArg F.sec ?_) (congrArg F'.sec square_succ))).mpr this
  rw [square_succ]; module

set_option maxHeartbeats 600000 in
theorem isExact {Q L} (c : IsConvex L) (k : IsConvex Q) : IsExact (fun i => central 0 (X.x L i)) fun n => X.sec Λ (Q + n • L) := by
  classical
  intro s m z
  obtain ⟨ρ, m⟩ := ((tendsto_add_atTop_nat 1).eventually (eventually_all.2 m)).exists
  have comm (q j) (s : _ → ℕ → Terms A A' Λ) (T) : coeff j (Koszul.d (fun i => central (A' := A') (0 : ℤ × Λ) (X.x L i)) s T q) =
      Koszul.d (left A' <| X.x L ·) (fun T => coeff j (s T q)) T :=
    Tests.map_koszul ((coeff j).comp (Pi.evalAddMonoidHom (fun _ : ℕ => Terms A A' Λ) q)) (fun i s => by simpa only [zero_add] using! coeff_mul (k := 0) (j := j) (a := (left A' (X.x L i)).1) (p := s q)) s T
  have key (q) (j : ℤ × Λ) : ∃ b : _ → A ⊗[ℚ] A', (∀ T, b T ∈ X.column q (Q + #T • L) (ρ + 1) j.1) ∧ Koszul.d (left A' <| X.x L ·) b = fun T => coeff j (s T q) :=
    exact_column c k (fun T => coeff j (s T q)) (m · q j) (funext fun T => by rw [← comm, z]; exact map_zero (coeff j))
  choose b mem eq using key
  obtain ⟨t, e⟩ : ∃ t : _ → ℕ → Terms A A' Λ, ∀ T q j, coeff j (t T q) = if j ∈ univ.biUnion fun T => (s T q).support then b q j T else 0 :=
    ⟨fun T q => ∑ j ∈ univ.biUnion fun T => (s T q).support, single j (b q j T), fun T q j => by
      rw [map_sum, ← sum_ite_eq' _ j (b q · T)]; exact sum_congr rfl fun i _ => by split <;> simp [coeff_ne, *]⟩
  refine ⟨t, fun T => mem_sec (ρ + 1) fun q j => ?_, funext₂ fun T q => Series.ext fun j => ?_⟩
  · rw [e]; split; exacts [mem q j T, zero_mem _]
  by_cases o : j ∈ univ.biUnion fun T => (s T q).support <;> simp only [comm, e, o, ite_true, ite_false, eq]
  exact (congrFun (map_zero (Koszul.d _)) T).trans (by simp [mem_support] at o; exact (o T).symm)

theorem eq_zero_of_steady {s : ℕ → Terms A A' Λ} (h : (1 - central (1, 0) 1 : Subring.center (ℕ → Terms A A' Λ)) • s = 0) : s = 0 := by
  rw [sub_smul, one_smul, sub_eq_zero] at h
  refine funext fun q => (s q).sum_single ▸ sum_eq_zero fun j m => ?_
  obtain ⟨j, m, top⟩ := exists_max_image _ Prod.fst ⟨j, m⟩
  have e : coeff ((1, 0) + j) (s q) = coeff j (s q) := congr(coeff _ ($h q)).trans (coeff_mul.trans (one_mul _))
  exact absurd (top ((1, 0) + j) (by simpa only [mem_support, e] using m)) (by simp)

theorem step_mem : (1 - central (1, 0) 1 : Subring.center (ℕ → Terms A A' Λ)).1 ∈ X.sec Λ 0 :=
  sub_mem (one_mem le_rfl) <| mem_sec 1 fun q => single_mem 0 (F.one fun p => by simp [square]; grind) (F'.one fun p => by simp [square]; grind)

variable (X Λ) in
def all : Tests.Filtration (convex P) d (ℕ → Terms A A' Λ) where
  sec := X.sec Λ
  one := one_mem
  mul := mul_mem
  X := 1 - central (1, 0) 1
  mem := step_mem
  IsChart L x := x = fun i => central 0 (X.x L i)
  params {L} c := ⟨_, rfl, fun i => left_mem 0 ((X.exact c).1 i), fun Q k s e m m' z => by
    obtain ⟨f, mf, rfl⟩ := isExact c k e m' (funext fun T => eq_zero_of_steady (by simpa only [map_smul, Koszul.d_d] using! congr(Koszul.d (fun i => central (A' := A') (0 : ℤ × Λ) (X.x L i)) $z.symm T)))
    obtain ⟨b, mb, e⟩ := isExact c k (s - (1 - central (1, 0) 1 : Subring.center (ℕ → Terms A A' Λ)) • f) (fun T => sub_mem (m T) (by simpa only [zero_add] using! mul_mem step_mem (mf T)))
      (by rw [map_sub, z, map_smul, sub_self])
    exact ⟨b, f, mb, mf, by rw [e, sub_add_cancel]⟩⟩
  skoda {U V s} x y m := by
    obtain ⟨ρ, m⟩ := Eventually.exists m
    have key (q) : s q ∈ X.level q (U + d • (U ⊔ V)) ρ ⊔ X.level q (V + d • (U ⊔ V)) ρ := level_le (fun k i a m b n => by
      obtain ⟨a, m₁, a', m', rfl⟩ := skoda_one X.whole.zero (convex_square (u := X.u q) (ρ := ρ) (i := -i) (k := -k.1)) x y (sec_congr m (add_comm ..))
      rw [add_tmul, map_add]
      exact AddSubgroup.add_mem_sup (single_mem i (sec_congr m₁) n) (single_mem i (sec_congr m') n)) (m q)
    choose a i b j e using fun q => AddSubgroup.mem_sup.1 (key q)
    exact ⟨a, mem_sec ρ i, b, mem_sec ρ j, 0, zero_mem _, by rw [smul_zero, add_zero]; exact funext e⟩

end Product
end FormsAsCovers.Summit.Fibres.Finer
