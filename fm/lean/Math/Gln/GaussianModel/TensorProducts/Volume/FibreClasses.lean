import Gln.GaussianModel.TensorProducts.Volume.Defs
import Gln.GaussianModel.TensorProducts.LocalCalculus.Rules

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.Limit Finset

variable {I P ι A : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R Q : ι → ℝ} {G S T : ι → Set P} {u v x X U V W B θ η : ι → P → ℝ} {C a a' b b' : ι → Cls P}

variable (R) in
abbrev whole (G : ι → Set P) : Theory R P := ⟨G, fun _ _ => 0, fun _ => majorant⟩

theorem good_of_near (h : Normed R v) (e : (whole R G).Near u v) : (whole R G).Good u := ⟨v, h.actual (whole R G), e⟩

theorem slim_of_normed_of_near (h : Normed R v) (e : (whole R G).Near u v) (z : ∀ i, ∀ p ∈ G i, 0 ≤ u i p) : (whole R G).Slim u :=
  ⟨good_of_near h e, (good_of_near h e).size, z⟩

theorem negligibleOn_bounded_mul (b : Bounded R Q) (l : ∀ i, ∀ p ∈ G i, |θ i p| ≤ Q i) (h : NegligibleOn R G u) : NegligibleOn R G fun i p => θ i p * u i p :=
  (h.mul b).of_le fun i p m => by simp only [norm_mul]; gcongr; exact (l i p m).trans (le_abs_self _)

theorem negligibleOn_of_inter_of_diff (S : ι → Set P) (a : NegligibleOn R (fun i => G i ∩ S i) u) (b : NegligibleOn R (fun i => G i \ S i) u) : NegligibleOn R G u :=
  (a.union b).mono (by simp)

namespace HasPrime
variable (h : HasPrime R G)
include h

theorem exists_fibre : ∃ Z, Normed R Z ∧ (∀ i, ∀ p ∉ G i, Z i p = 0) ∧ ∀ {a : ι → Cls P}, (IsNegligibleClass R fun i => a i * cl (Z i)) → IsNegligibleClass R fun i => cl z * a i := by
  obtain ⟨q, b, k⟩ := h
  have l (i) : Real.log 2 ≤ Real.log (q i) := Real.log_le_log two_pos (mod_cast (k i).1.two_le)
  have two := Real.log_pos one_lt_two
  refine ⟨fun i => zp (q i), .of_convex (fun _ => isConvex_zp₃ _) (boundedSize_zp b), fun i p m => (fibreWeight_nonneg ..).eq_of_not_lt' (mt ((k i).2 p) m),
    fun h => (h.smul (Bounded.inv_of_le two l).ofReal).congr fun i => ?_⟩
  rw [class_fibreAt (k i).1.ne_zero, mul_smul_comm, Complex.ofReal_inv, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (two.trans_le (l i)).ne'), mul_comm]

theorem err (k : Err R S B a) (e : NegligibleOn R (fun i => G i \ S i) B) : IsNegligibleClass R fun i => cl z * a i := by
  obtain ⟨Z, b, zero, l⟩ := h.exists_fibre
  refine l (k.kill (.cl b .refl) (negligibleOn_of_inter_of_diff G ((e.mono fun i p m => ⟨m.2, m.1⟩).of_le fun i p _ => ?_) (.of_eq_zero fun i p m => by simp [zero i p m.2])))
  simp [abs_of_nonneg]

theorem supp (k : Supp R B a) (e : NegligibleOn R G B) : IsNegligibleClass R fun i => cl z * a i := by
  obtain ⟨Z, b, zero, l⟩ := h.exists_fibre
  refine l (k.apart (.cl b .refl) (NegligibleOn.size (e.of_le fun i p _ => by simp [abs_of_nonneg]) fun i p => not_imp_comm.1 fun m => by simp [zero i p m]))

theorem near (a : Normed R u) (b : Normed R v) (e : (whole R G).Near u v) : IsNegligibleClass R fun i => cl z * (cl (u i) - cl (v i)) := by
  simpa only [cl_sub] using h.supp (.cl (a.sub b) .refl) e

end HasPrime

variable (R) in
structure Agree (C a b : ι → Cls P) : Prop where
  left : Bdd R a
  right : Bdd R b
  negl : IsNegligibleClass R fun i => C i * (a i - b i)

namespace Agree

theorem refl (h : Bdd R a) : Agree R C a a := ⟨h, h, .of_eq (by simp)⟩

theorem mul (h : Agree R C a b) (k : Agree R C a' b') : Agree R C (fun i => a i * a' i) fun i => b i * b' i :=
  ⟨h.1.mul k.1, h.2.mul k.2, ((h.3.mul k.1).add (k.3.mul h.2)).congr fun _ => by ring⟩

theorem neg (h : Agree R C a b) : Agree R C (fun i => -a i) fun i => -b i := ⟨h.1.neg, h.2.neg, h.3.neg.congr fun _ => by ring⟩

theorem prod {s : Finset A} {a b : A → ι → Cls P} (h : ∀ j ∈ s, Agree R C (a j) (b j)) : Agree R C (fun i => ∏ j ∈ s, a j i) fun i => ∏ j ∈ s, b j i := by
  induction s using cons_induction with
  | empty => exact .refl .one
  | cons j s _ ih => rw [forall_mem_cons] at h; simpa only [prod_cons] using h.1.mul (ih h.2)

theorem pow (h : Agree R C a b) (k : ℕ) : Agree R C (fun i => a i ^ k) fun i => b i ^ k := by simpa using prod (s := range k) fun _ _ => h

end Agree

theorem HasPrime.agree (h : HasPrime R G) (k : Normed R V) (a : Normed R u) (b : Normed R v) (e : NegligibleOn R G fun i p => min |V i p| |u i p - v i p|) :
    Agree R (fun i => cl z * cl (V i)) (fun i => cl (u i)) fun i => cl (v i) :=
  ⟨.cl a, .cl b, by simpa only [cl_sub, mul_assoc] using h.supp (.inter (.cl k .refl) (.cl (a.sub b) .refl)) e⟩

variable (R G) in
def Within (S : ι → Set P) (a : ι → Cls P) : Prop := ∃ B, Supp R B a ∧ NegligibleOn R (fun i => G i \ S i) B

namespace Within

theorem of_near (b : Normed R v) (e : (whole R G).Near u v) : Within R G (fun i => {p | u i p ≠ 0}) fun i => cl (v i) :=
  ⟨v, .cl b .refl, (NegligibleOn.mono e.symm fun _ => Set.sdiff_subset).congr fun i p m => by simp [not_not.1 m.2]⟩

theorem mono (h : Within R G S a) (l : ∀ i, ∀ p ∈ G i, p ∈ S i → p ∈ T i) : Within R G T a := h.imp fun _ => .imp_right (·.mono fun i p m => ⟨m.1, mt (l i p m.1) m.2⟩)

theorem mul : Within R G S a → Within R G T b → Within R G (fun i => S i ∩ T i) fun i => a i * b i
  | ⟨_, a, x⟩, ⟨_, b, y⟩ => ⟨_, a.inter b, (NegligibleOn.union (x.of_le (by simp [abs_of_nonneg])) (y.of_le (by simp [abs_of_nonneg]))).mono fun _ => Set.sdiff_inter.le⟩

theorem mul_prod {s : Finset A} {T : A → ι → Set P} {b : A → ι → Cls P} (h : Within R G S a) (k : ∀ j, Within R G (T j) (b j)) :
    Within R G (fun i => {p ∈ S i | ∀ j ∈ s, p ∈ T j i}) fun i => a i * ∏ j ∈ s, b j i := by
  induction s using cons_induction with
  | empty => simpa
  | cons j s _ ih =>
    simp only [prod_cons, mul_left_comm (a _), forall_mem_cons]
    exact ((k j).mul ih).mono fun _ _ _ m => ⟨m.2.1, m.1, m.2.2⟩

theorem isNegligibleClass_cl_mul : Within R G S a → HasPrime R G → (∀ i, ∀ p ∈ G i, p ∉ S i) → IsNegligibleClass R fun i => cl z * a i
  | ⟨_, a, x⟩, h, l => h.supp a (x.mono fun i p m => ⟨m, l i p m⟩)

end Within

variable (R G) in
structure Moves (V : ι → P → ℝ) (a : ι → Cls P) (θ : ι → P → ℝ) (b : ι → Cls P) : Prop where
  left : Bdd R a
  right : Bdd R b
  bound : ∃ Q, Bounded R Q ∧ ∀ i, ∀ p ∈ G i, |θ i p| ≤ Q i
  out {W : ι → P → ℝ} : Normed R W → Under R W V → ∃ W', Normed R W' ∧ Under R W' W ∧ (whole R G).Near (fun i p => θ i p * W i p) W' ∧
    IsNegligibleClass R fun i => cl z * (cl (W i) * a i - cl (W' i) * b i)

namespace Moves

theorem refl (h : Bdd R a) : Moves R G V a (fun _ _ => 1) a :=
  ⟨h, h, ⟨_, .const 1, by simp⟩, fun b _ => ⟨_, b, .refl, .of_eq (by simp), .of_eq (by simp)⟩⟩

theorem near (h : Moves R G V a θ b) (e : (whole R G).Near u v) : (whole R G).Near (fun i p => θ i p * u i p) fun i p => θ i p * v i p :=
  let ⟨_, b, l⟩ := h.bound; (negligibleOn_bounded_mul b l e).congr fun _ _ _ => mul_sub ..

theorem mul (h : Moves R G V a θ b) (k : Moves R G V a' η b') : Moves R G V (fun i => a i * a' i) (fun i p => θ i p * η i p) fun i => b i * b' i where
  left := h.1.mul k.1
  right := h.2.mul k.2
  bound := let ⟨_, b, l⟩ := h.bound; let ⟨_, b', l'⟩ := k.bound; ⟨_, b.mul b', fun i p m => norm_mul_le_of_le (α := ℝ) (l i p m) (l' i p m)⟩
  out b u := by
    obtain ⟨W₁, b₁, u₁, e₁, n₁⟩ := k.out b u
    obtain ⟨W₂, b₂, u₂, e₂, n₂⟩ := h.out b₁ (u₁.trans u)
    exact ⟨W₂, b₂, u₂.trans u₁, by simpa only [mul_assoc] using (h.near e₁).trans e₂, ((n₁.mul h.1).add (n₂.mul k.2)).congr fun _ => by ring⟩

theorem neg (h : Moves R G V a θ b) : Moves R G V (fun i => -a i) θ fun i => -b i :=
  ⟨h.1.neg, h.2.neg, h.3, fun b u => (h.out b u).imp fun _ k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.neg.congr fun _ => by ring⟩⟩

theorem prod {s : Finset A} {a b : A → ι → Cls P} {θ : A → ι → P → ℝ} (h : ∀ j ∈ s, Moves R G V (a j) (θ j) (b j)) :
    Moves R G V (fun i => ∏ j ∈ s, a j i) (fun i p => ∏ j ∈ s, θ j i p) fun i => ∏ j ∈ s, b j i := by
  induction s using cons_induction with
  | empty => exact .refl .one
  | cons j s _ ih => rw [forall_mem_cons] at h; simpa only [prod_cons] using h.1.mul (ih h.2)

theorem pow (h : Moves R G V a θ b) (k : ℕ) : Moves R G V (fun i => a i ^ k) (fun i p => θ i p ^ k) fun i => b i ^ k := by
  simpa using prod (s := range k) fun _ _ => h

end Moves

theorem HasPrime.moves (h : HasPrime R G) (l : (whole R S).Label U fun i p => θ i p) (pos : ∀ i, ∀ p ∈ S i, 0 < U i p)
    (null : (whole R S).Null fun i => cut (U i) * (dv (u i) - lab (fun p => θ i p) * dv (x i))) (bv : Normed R v) (ev : (whole R S).Near u v) (bX : Normed R X)
    (eX : (whole R S).Near x X) (le : (whole R S).Below V U) (out : NegligibleOn R (fun i => G i \ S i) V) :
    Moves R G V (fun i => cl (v i)) (fun i => (S i).indicator (θ i)) fun i => cl (X i) := by
  obtain ⟨Q, bQ, top⟩ := l.bounded
  replace top (i p) (m : p ∈ S i) : |θ i p| ≤ |Q i| := le_abs.2 (.inl (by simpa using top i p m (pos i p m)))
  have all (i p) : |(S i).indicator (θ i) p| ≤ |Q i| := by by_cases m : p ∈ S i <;> simp [m, top]
  refine ⟨.cl bv, .cl bX, ⟨_, bQ.abs, fun i p _ => all i p⟩, fun {W} bW ⟨K, δ, bK, d, under⟩ => ?_⟩
  have below (S) : (whole R S).Below W V := ⟨K, δ, bK, d, fun i p _ => under i p⟩
  replace out : NegligibleOn R (fun i => G i \ S i) W := (below _).idle out
  obtain ⟨K, δ, bK, d, le⟩ := (below S).trans le
  obtain ⟨w, ew, small⟩ : ∃ w, (whole R S).Near w W ∧ ∀ i, ∀ p ∈ S i, |w i p| ≤ |K i| * U i p := by
    refine ⟨fun i p => clip (|K i| * |U i p|) (W i p), .symm (Theory.Below.idle ⟨K, _, bK, d.abs, fun i p m => ?_⟩ .zero),
      fun i p m => (abs_clip_le (by positivity)).trans_eq (by rw [abs_of_pos (pos i p m)])⟩
    have := majorant_pos p
    rw [abs_sub_clamp (by positivity)]
    exact max_le (by grw [le i p m, ← le_abs_self (K i), ← le_abs_self (δ i)]; simp) (by simp; positivity)
  have gw := good_of_near bW ew
  obtain ⟨W₁, b₁, e₁⟩ : (whole R S).Good fun i p => θ i p * w i p := by simpa using (l.good gw bK.abs small).re
  have bB := bW.abs.const_mul bQ.abs
  have eB := (ew.max ew.neg).const_mul bQ.abs
  obtain ⟨W', b', e', top'⟩ : ∃ W', Normed R W' ∧ (whole R S).Near (fun i p => θ i p * w i p) W' ∧ ∀ i p, |W' i p| ≤ |Q i| * |W i p| := by
    refine ⟨_, bB.neg.max (bB.min b₁.normed), .trans (.of_eq fun i p m => ?_) (eB.neg.max (eB.min e₁)), fun i p =>
      abs_le.2 ⟨le_max_left .., max_le (neg_le_self (by positivity)) (min_le_left ..)⟩⟩
    have := abs_le.1 (show |θ i p * w i p| ≤ |Q i| * |w i p| by grw [abs_mul, top i p m])
    rw [← abs_eq_max_neg, min_eq_right this.2, max_eq_right this.1]
  have u' : Under R W' W := ⟨_, _, bQ.abs, .zero, by simpa using top'⟩
  have on : (whole R S).Near (fun i p => θ i p * W i p) W' := .trans ((negligibleOn_bounded_mul bQ.abs top ew.symm).congr fun _ _ _ => mul_sub ..) e'
  have low : (whole R S).Below w U := .of_le_mul bK.abs small
  have test : (whole R S).IsTest U fun i => dv (x i) * 1 := (Theory.IsTest.dv l.slim (good_of_near bX eX)).mul (.one l.slim)
  have one := (Evals.label_iff test low l gw bK.abs small bW (Theory.Below.refl.near ew) .refl).1 (((Normed.evals_one bW ew .refl).divisor_mul₃ bv ev).null l.slim (by simpa only [mul_one]) low)
  refine ⟨W', b', u', negligibleOn_of_inter_of_diff S ((NegligibleOn.mono on fun _ => Set.inter_subset_right).congr fun i p m => by simp [m.2])
    ((negligibleOn_bounded_mul bQ.abs (fun i p _ => all i p) out).sub ((out.mul bQ).of_le fun i p _ => by simpa using top' i p)), ?_⟩
  exact (h.err (one.unique ((Normed.evals_one b' e' u').divisor_mul₃ bX eX)) out).congr fun _ => by ring

end GaussianTensorProducts.Volume
