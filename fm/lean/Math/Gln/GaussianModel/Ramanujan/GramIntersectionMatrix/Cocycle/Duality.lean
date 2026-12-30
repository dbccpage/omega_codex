import Gln.GaussianModel.Ramanujan.Primitive.FramesIrreducible

noncomputable section
namespace RamanujanBound.Gram.Cocycle
open Matrix Tube
variable {ι S T : Type} [Fintype ι] [DecidableEq ι] [CommRing S] [CommRing T] {r : ℕ} {I : Finset ι} {M N : Matrix ι ι S} {A : GL ι S}

class IsFrobenius (S : Type) [CommRing S] (r : ℕ) : Prop where
  ne : r ≠ 0
  add (x y : S) : (x + y) ^ r = x ^ r + y ^ r

variable (S) in
theorem isFrobenius (F : Local) [Algebra F.𝔽 S] (h : r ∣ F.q) : IsFrobenius S r := by
  obtain ⟨n, -, rfl⟩ := (Nat.dvd_prime_pow F.p_prime).1 (F.q_eq ▸ h)
  refine ⟨by simp, fun x y => ?_⟩
  nontriviality S
  have := charP_of_injective_algebraMap (algebraMap F.𝔽 S).injective F.p
  exact add_pow_char_pow ..

variable (r) in
def frobeniusGL [h : IsFrobenius S r] : GL ι S →* GL ι S := GeneralLinearGroup.map ⟨powMonoidHom r, zero_pow h.ne, h.add⟩

@[simp] theorem frobeniusGL_apply [IsFrobenius S r] (i j) : (frobeniusGL r A).1 i j = A.1 i j ^ r := rfl
theorem map_frobeniusGL [IsFrobenius S r] [IsFrobenius T r] (f : S →+* T) : (frobeniusGL r A).map f = frobeniusGL r (A.map f) := by ext; simp

def dualGL : GL ι S →* GL ι S :=
  .mk' (fun A => ⟨A⁻¹.1ᵀ, A.1ᵀ, by simp [← transpose_mul], by simp [← transpose_mul]⟩) fun _ _ => Units.ext (transpose_mul ..)

theorem dualGL_apply (i j) : (dualGL A).1 i j = A⁻¹.1 j i := rfl
theorem frobeniusGL_dualGL [IsFrobenius S r] : frobeniusGL r (dualGL A) = dualGL (frobeniusGL r A) := rfl

theorem keeps_dual : Keeps Iᶜ (dualGL A).1 ↔ Keeps I A.1 :=
  ⟨fun h => Keeps.inv (A := A⁻¹) fun i a j b => h j (by simpa) i (by simpa), fun h i a j b => h.inv j (by simpa using b) i (by simpa using a)⟩

theorem keeps_pow [h : IsFrobenius S r] (k : Keeps I A.1) : Keeps I (frobeniusGL r A).1 := k.map (f := (· ^ r)) (zero_pow h.ne)

theorem keeps_of_mul {B C D : GL ι S} (b : Keeps I B.1) (c : Keeps I C.1) (d : Keeps I D.1) (e : A = B * C * D⁻¹) : Keeps I A.1 :=
  e ▸ (b.mul c).mul d.inv

omit [DecidableEq ι] in
theorem mul_keeps (h : Keeps I N) (i) {j} (m : j ∈ I) : (M * N) i j = ∑ l : I, M i l * N l j :=
  ((Finset.sum_coe_sort I fun l => M i l * N l j).trans (Finset.sum_subset I.subset_univ fun l _ n => by simp [h l n j m])).symm

variable {m r' : ℕ} {I : Finset (Fin (m + 1))}

theorem insert_compl (zero : 0 ∉ I) : insert 0 (insert 0 I)ᶜ = Iᶜ := Finset.insert_compl_insert zero

variable [IsFrobenius S r] [IsFrobenius S r'] [IsFrobenius T r] [IsFrobenius T r'] (w : Frame S r r' I) {w' : Frame S r r' I}

def up : GL (Fin (m + 1)) S := w.B⁻¹ * frobeniusGL r w.A
def low : GL (Fin (m + 1)) S := w.A⁻¹ * frobeniusGL r' w.B
def turn : GL (Fin (m + 1)) S := w.B⁻¹ * frobeniusGL r (frobeniusGL r' w.B)

omit [IsFrobenius S r'] in
theorem keeps_up : Keeps (insert 0 I) (up w).1 := w.upper
omit [IsFrobenius S r] in
theorem keeps_low : Keeps I (low w).1 := w.lower

theorem turn_map (f : S →+* T) : turn (w.map f) = (turn w).map f := by simp only [turn, map_mul, map_inv, map_frobeniusGL, Frame.map_B]

theorem turn_corner {i j} (a : i ∉ insert 0 I) (b : j ∈ I) : (turn w).1 i j = 0 := by
  rw [show turn w = up w * frobeniusGL r (low w) by simp [turn, up, low, mul_assoc], Units.val_mul, mul_keeps (keeps_pow (keeps_low w)) i b]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left (keeps_up w i a l (by simp)) _

theorem keeps_turn (zero : 0 ∉ I) : Keeps I (turn w).1 ↔ ∀ j : I, (turn w).1 0 j = 0 := by
  refine ⟨fun h j => h 0 zero j j.2, fun h i a j b => ?_⟩
  obtain rfl | n := eq_or_ne i 0
  exacts [h ⟨j, b⟩, turn_corner w (by simp [a, n]) b]

def dual (zero : 0 ∉ I) : Frame S r' r (insert 0 I)ᶜ where
  A := dualGL w.B
  B := dualGL w.A
  upper := by have := keeps_dual.2 (keeps_low w); rwa [low, map_mul, ← insert_compl zero] at this
  lower := by have := keeps_dual.2 (keeps_up w); rwa [up, map_mul] at this

def slope (zero : 0 ∉ I) : I ⊕ ↥(insert 0 I)ᶜ → S := Sum.elim (fun j => (turn w).1 0 j) fun j => (turn (dual w zero)).1 0 j

variable {w} {zero : 0 ∉ I}

theorem slope_map (f : S →+* T) (i) : slope (w.map f) zero i = f (slope w zero i) := by
  obtain i | i := i
  exacts [congr(($(turn_map w f)).1 0 i), congr(($(turn_map (dual w zero) f)).1 0 i)]

theorem slope_eq_zero : slope w zero = 0 ↔ Keeps I (turn w).1 ∧ Keeps (insert 0 I) (w.A⁻¹ * frobeniusGL r' (frobeniusGL r w.A)).1 := by
  rw [funext_iff, Sum.forall, ← keeps_dual (I := insert 0 I), map_mul]
  exact ((keeps_turn w zero).and (keeps_turn (dual w zero) (by simp))).symm

theorem same_of_pow (h : slope w zero = 0) (h' : slope w' zero = 0) (a : frobeniusGL r w.A = frobeniusGL r w'.A) (b : frobeniusGL r' w.B = frobeniusGL r' w'.B) : w.Same w' := by
  rw [slope_eq_zero] at h h'
  refine ⟨keeps_of_mul (C := 1) (keeps_low w) .one (keeps_low w') ?_, keeps_of_mul (C := 1) h.2 .one h'.2 ?_,
    keeps_of_mul (C := 1) h.1 .one h'.1 ?_, keeps_of_mul (C := 1) (keeps_up w) .one (keeps_up w') ?_⟩ <;> simp [low, up, turn, a, b, mul_assoc]

theorem exists_same (w : Frame S r r' I) {P Q : GL _ S} (a : Keeps I P.1) (a' : Keeps (insert 0 I) P.1) (b : Keeps I Q.1) (b' : Keeps (insert 0 I) Q.1) :
    ∃ w', w.Same w' ∧ w'.A = w.A * P ∧ w'.B = w.B * Q :=
  ⟨⟨w.A * P, w.B * Q, keeps_of_mul (A := (w.B * Q)⁻¹ * frobeniusGL r (w.A * P)) b'.inv (keeps_up w) (keeps_pow (r := r) a').inv (by simp [up, mul_assoc]),
    keeps_of_mul (A := (w.A * P)⁻¹ * frobeniusGL r' (w.B * Q)) a.inv (keeps_low w) (keeps_pow (r := r') b).inv (by simp [low, mul_assoc])⟩,
    by constructor <;> rwa [inv_mul_cancel_left], rfl, rfl⟩

theorem same_iff [IsReduced S] : w.Same w' ↔ Keeps I (w.A⁻¹ * w'.A).1 ∧ Keeps (insert 0 I) (w.A⁻¹ * w'.A).1 := by
  refine ⟨fun h => ⟨h.A, h.A'⟩, fun h => ⟨h.1, h.2, fun i a j b => ?_, keeps_of_mul (keeps_up w) (keeps_pow (r := r) h.2) (keeps_up w') (by simp [up, mul_assoc])⟩⟩
  exact IsReduced.eq_zero _ ⟨r', keeps_of_mul (A := frobeniusGL r' (w.B⁻¹ * w'.B)) (keeps_low w).inv h.1 (keeps_low w').inv (by simp [low, mul_assoc]) i a j b⟩
end RamanujanBound.Gram.Cocycle
