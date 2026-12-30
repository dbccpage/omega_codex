import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.Defs
import Gln.GaussianModel.AllRanks.Variety.SolvingEquations

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety

section Sites
variable {R : Type*} [Ring R] [MulSemiringAction 𝔖 R] {T : Set Site} {x y : R}

theorem lies_mul (a : Lies T x) (b : Lies T y) : Lies T (x * y) := (lies_prod.2 ⟨a, b⟩).of (by simp +contextual)
theorem lies_sub (a : Lies T x) (b : Lies T y) : Lies T (x - y) := (lies_prod.2 ⟨a, b⟩).of (by simp +contextual [smul_sub])
theorem lies_one : Lies T (1 : R) := .of_fixed (by simp)

theorem lies_sum {ι : Type} [Fintype ι] {x : ι → R} (h : ∀ i, Lies T (x i)) : Lies T (∑ i, x i) :=
  (lies_pi.2 h).of fun g e => by rw [Finset.smul_sum]; exact congr(∑ i, $e i)

theorem exists_move {α : Type*} [MulAction 𝔖 α] {S U : Set Site} (s : S.Countable) (t : T.Countable) (d : Disjoint S T) {a : α} (l : Lies U a) :
    ∃ g : 𝔖, (∀ u ∈ S, g u = u) ∧ Lies Tᶜ (g • a) := by
  obtain ⟨U, -, u, l⟩ := l.exists_countable
  obtain ⟨g, f, k⟩ := GaussianFoundations.exists_copy s (u.mono (Set.sdiff_subset (t := S))) t Set.disjoint_sdiff_right
  refine ⟨g, f, (l.image g).mono ?_⟩
  rintro _ ⟨a, m, rfl⟩ n
  by_cases h : a ∈ S
  exacts [Set.disjoint_left.1 d h (f a h ▸ n), Set.disjoint_left.1 k n ⟨a, ⟨m, h⟩, rfl⟩]

theorem lies_smul {α : Type*} [MulAction 𝔖 α] {a : α} {g : 𝔖} (l : Lies Tᶜ a) (f : ∀ u ∈ T, g u = u) : Lies Tᶜ (g • a) :=
  (l.image g).mono <| by rintro _ ⟨u, m, rfl⟩ n; exact m (g.injective (f _ n) ▸ n)

end Sites

section Ranks
variable {R : Type} [OpField R]

theorem exists_fill (x c : R) : ∃ b, ‖x - x * c * b‖ ≤ ‖x‖ - ‖x * c‖ := by
  obtain ⟨y, h⟩ := OpField.regular (x * c)
  have := rank_one_sub_mul (e := x * c * y) (x := x) (y := c * y) (by rw [← mul_assoc, h]) (mul_assoc ..).symm
  exact ⟨y * x, by rw [← rank_mul_quasi h, ← this]; exact le_of_eq (by congr 1; noncomm_ring)⟩

theorem exists_kernel (x : R) : ∃ y, ‖y * x‖ = ‖x‖ ∧ x * (1 - y * x) = 0 := by
  obtain ⟨y, h⟩ := OpField.regular x
  exact ⟨y, rank_quasi_mul h, by rw [mul_sub, ← mul_assoc, h]; simp⟩

theorem exists_fill_left (c x : R) : ∃ b, ‖x - b * (c * x)‖ ≤ ‖x‖ - ‖c * x‖ := by
  obtain ⟨y, -, h⟩ := exists_kernel (c * x)
  have := rank_frobenius c x (1 - y * (c * x))
  rw [h, norm_zero, mul_sub, mul_one, ← mul_assoc x] at this
  exact ⟨x * y, by linarith⟩

end Ranks

variable {K F G : Type} [OpField K] [OpField F] [Consts K F] (C : Cells K F G)

def fn : F →+* (C.ι → F) := Pi.constRingHom _ _

def cs : K →+* (C.ι → F) := (fn C).comp (emb K F).toRingHom

def Low (η : ℝ) (x : C.ι → F) : Prop := ∃ z : K, ‖z‖ ≤ η ∧ ∀ᶠ k in C.thin, ‖x k * emb K F (1 - z)‖ ≤ (η - ‖z‖) * ‖C.p k‖

def ShareGeRelativeRankOn (A : Set F) : Prop :=
  ∀ t, ∀ η > 0, ∀ᶠ i in C.thin, ∀ z ∈ A, ‖C.p i‖ * ‖emb K F (C.V t) * z‖ ≤ (‖C.V t‖ + η) * ‖C.e i * (emb K F (C.V t) * z)‖

structure Even : Prop where
  target (i) : emb K F (C.p i) * C.e i = C.e i
  retract (i) : C.e i * emb K F (C.p i) = emb K F (C.p i)
  pos (i) : 0 < ‖C.p i‖
  tiny {η} : 0 < η → ∀ᶠ i in C.thin, ‖C.p i‖ ≤ η
  full : ∃ t, C.V t = 1
  fair : ShareGeRelativeRankOn C (.range (emb K F))

variable {C} {η η' : ℝ} {x y : C.ι → F} {a z : K} {s : F} {T : Set Site}

@[simp] theorem fn_apply (k) : fn C s k = s := rfl
@[simp] theorem cs_apply (k) : cs C a k = emb K F a := rfl
@[simp] theorem smul_fn (g : 𝔖) : g • fn C s = fn C (g • s) := rfl
@[simp] theorem smul_cs (g : 𝔖) : g • cs C a = cs C (g • a) := funext fun _ => (map_smul (emb K F) g a).symm
theorem fn_emb : fn C (emb K F a) = cs C a := rfl
theorem lies_fn (h : Lies T s) : Lies T (fn C s) := h.of (by simp +contextual)
theorem lies_cs (h : Lies T a) : Lies T (cs C a) := h.of (by simp +contextual)
theorem lies_emb (h : Lies T a) : Lies T (emb K F a) := (emb K F).lies_iff.2 h

theorem lies_e (h : C.S ⊆ T) : Lies T C.e := ((lies_iff C.countable).2 fun _ f => funext fun k => (C.lies_e k).fixed f).mono h
theorem lies_at (h : C.S ⊆ T) {i} : Lies T (C.e i) := (C.lies_e i).mono h
theorem lies_V (h : C.S ⊆ T) {v} : Lies T (C.V v) := (C.lies_V v).mono h
theorem lies_p (h : C.S ⊆ T) {i} : Lies T (C.p i) := (C.lies_p i).mono h

macro "sited" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact lies_one | apply lies_mul | apply lies_sub | (apply lies_sum; intro) | apply lies_fn | apply lies_cs | apply lies_emb
  | apply lies_e | apply lies_at | apply lies_V | apply lies_p | exact Set.Subset.refl _ | apply Lies.image | apply_assumption -exfalso)

theorem comm (h : Lies T x) (k : Lies Tᶜ y) : x * y = y * x := funext fun i => (Apart.commute ⟨T, h.apply i, k.apply i⟩).eq

theorem comm' {R : Type} [OpField R] {x y : R} (h : Lies T x) (k : Lies Tᶜ y) : Commute x y := Apart.commute ⟨T, h, k⟩

namespace Low

theorem nonneg (h : Low C η x) : 0 ≤ η := h.elim fun _ k => (norm_nonneg _).trans k.1

theorem mono (h : Low C η x) (l : η ≤ η') : Low C η' x := h.imp fun _ k => ⟨k.1.trans l, k.2.mono fun _ k => by grw [k, l]⟩

theorem of (h : Low C η x) (e : y = x) (l : η ≤ η' := by linarith) : Low C η' y := e ▸ h.mono l

theorem of_share (p : 0 ≤ η) (h : ∀ᶠ k in C.thin, ‖x k‖ ≤ η * ‖C.p k‖) : Low C η x := ⟨0, by simpa, by simpa⟩

theorem zero : Low C 0 0 := of_share le_rfl (by simp)

theorem const (y : C.ι → F) (z : K) : Low C ‖z‖ (y * cs C z) := by
  obtain ⟨a, r, e⟩ := exists_kernel z
  exact ⟨a * z, r.le, .of_forall fun k => by rw [Pi.mul_apply, cs_apply, mul_assoc, ← map_mul, e]; simp [r]⟩

theorem left (h : Low C η x) (y : C.ι → F) : Low C η (y * x) :=
  h.imp fun _ k => ⟨k.1, k.2.mono fun _ k => by rw [Pi.mul_apply, mul_assoc]; exact (rank_mul_le_right ..).trans k⟩

theorem rank_le (e : z * a = 0) : ‖s * emb K F a‖ ≤ ‖s * emb K F (1 - z)‖ :=
  le_trans (by rw [mul_assoc, ← map_mul, sub_mul, e]; simp) (rank_mul_le_left _ (emb K F a))

theorem right (h : Low C η x) (c : K) : Low C η (x * cs C c) := by
  obtain ⟨z, l, h⟩ := h
  obtain ⟨a, r, e⟩ := exists_kernel (z * c)
  replace r := r.trans_le (rank_mul_le_left ..)
  refine ⟨_, r.trans l, h.mono fun k h => ?_⟩
  rw [Pi.mul_apply, cs_apply, mul_assoc, ← map_mul]
  grw [rank_le ((mul_assoc ..).symm.trans e), h, r]

theorem add (h : Low C η x) (k : Low C η' y) : Low C (η + η') (x + y) := by
  obtain ⟨z, l, h⟩ := h; obtain ⟨z', l', k⟩ := k
  obtain ⟨a, r, e⟩ := exists_kernel (z' * (1 - z))
  replace r := r.trans_le (rank_mul_le_left ..)
  generalize a * _ = b at *
  have n : ‖z + (1 - z) * b‖ ≤ ‖z‖ + ‖z'‖ := by grw [norm_add_le, rank_mul_le_right, r]
  refine ⟨_, n.trans (by linarith), ?_⟩
  filter_upwards [h, k] with i h k
  rw [show 1 - (z + (1 - z) * b) = (1 - z) * (1 - b) by noncomm_ring, Pi.add_apply, add_mul]
  grw [norm_add_le, rank_le (s := y i) ((mul_assoc ..).symm.trans e), k, map_mul, ← mul_assoc, rank_mul_le_left, h, n]
  linarith

theorem neg (h : Low C η x) : Low C η (-x) := (h.left (-1)).of (by simp)

theorem sub (h : Low C η x) (k : Low C η' y) : Low C (η + η') (x - y) := (h.add k.neg).of (sub_eq_add_neg ..)

theorem symm (h : Low C η (x - y)) : Low C η (y - x) := h.neg.of (by simp)

theorem trans {w} (h : Low C η (x - y)) (k : Low C η' (y - w)) : Low C (η + η') (x - w) := (h.add k).of (by simp)

theorem sum {ι : Type} [Fintype ι] {x : ι → C.ι → F} (h : ∀ r, Low C η (x r)) : Low C (Fintype.card ι * η) (∑ r, x r) := by
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simpa using zero
  | cons r s n ih => exact ((h r).add ih).of (Finset.sum_cons n) (by simp; linarith)

theorem smul (h : Low C η x) (g : 𝔖) : Low C η (g • x) := by
  obtain ⟨z, l, h⟩ := h
  refine ⟨g • z, by simpa, h.mono fun k h => ?_⟩
  rw [← rank_smul g, smul_mul', ← map_smul] at h
  simpa [smul_sub] using h

theorem off (h : Low C η x) (t : T.Countable) (o : Lies Tᶜ x) :
    ∃ z : K, Lies Tᶜ z ∧ ‖z‖ ≤ η ∧ ∀ᶠ k in C.thin, ‖x k * emb K F (1 - z)‖ ≤ (η - ‖z‖) * ‖C.p k‖ := by
  obtain ⟨z, l, h⟩ := h
  obtain ⟨g, e, o⟩ := o.exists_copy t (OpField.lies z)
  refine ⟨g • z, o, by simpa, h.mono fun k h => ?_⟩
  rw [← rank_smul g, smul_mul', ← map_smul, show g • x k = x k from congrFun e k] at h
  simpa [smul_sub] using h

theorem scale (h : Low C η x) (t : T.Countable) (o : Lies Tᶜ x) (k : Lies T a) (i : a * a = a) : Low C (η * ‖a‖) (x * cs C a) := by
  obtain ⟨z, oz, l, h⟩ := h.off t o
  have r : ‖a * z‖ = ‖a‖ * ‖z‖ := Apart.rank_mul ⟨T, k, oz⟩
  refine ⟨a * z, by grw [r, l, mul_comm], h.mono fun j h => ?_⟩
  have := o.apply j
  rw [Pi.mul_apply, cs_apply, mul_assoc, ← map_mul, show a * (1 - a * z) = (1 - z) * a by rw [mul_sub, ← mul_assoc, i, (comm' k oz).eq]; noncomm_ring,
    map_mul, ← mul_assoc, Apart.rank_mul (.symm ⟨T, lies_emb k, by sited⟩), r, OpHom.rank_map]
  grw [h]; linarith

theorem small (h : Low C η x) : C.Small η x :=
  h.imp fun z k => ⟨k.1, k.2.mono fun i k => ⟨x i, by
    rw [map_sub, map_one, mul_sub, mul_one] at k
    exact k.trans (by gcongr; simp)⟩⟩

end Low

namespace Even
variable (h : Even C)
include h

theorem rank_e (i) : ‖C.e i‖ ≤ ‖C.p i‖ := by rw [← h.target]; exact (rank_mul_le_left ..).trans (by simp)

theorem faithful {c : ℝ} (p : 0 ≤ c) (k : ∀ᶠ i in C.thin, ‖C.e i * emb K F z‖ ≤ c * ‖C.p i‖) : ‖z‖ ≤ c := by
  obtain ⟨t, e⟩ := h.full
  refine le_of_forall_pos_le_add fun ε q => ?_
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt q c
  obtain ⟨i, k, f⟩ := (k.and (h.fair t δ d)).exists
  specialize f _ ⟨z, rfl⟩
  simp only [e, map_one, one_mul, OpHom.rank_map, OpField.norm_one] at f
  grw [k] at f
  have := le_of_mul_le_mul_left (f.trans_eq (show _ = ‖C.p i‖ * ((1 + δ) * c) by ring)) (h.pos i)
  linarith

theorem le_of_low (k : Low C η (C.e * cs C a)) : ‖a‖ ≤ η := by
  obtain ⟨z, l, k⟩ := k
  have := h.faithful (z := a * (1 - z)) (sub_nonneg.2 l) (by simpa only [Pi.mul_apply, cs_apply, mul_assoc, map_mul] using k)
  have e := norm_add_le (a * (1 - z)) (a * z)
  rw [← mul_add, sub_add_cancel, mul_one] at e
  linarith [rank_mul_le_right a z]

theorem low_fn (o : Lies C.Sᶜ s) : Low C ‖s‖ (fn C s * C.e) :=
  .of_share (norm_nonneg _) (.of_forall fun k => (Apart.rank_mul (.symm ⟨_, C.lies_e k, o⟩)).trans_le (by gcongr; exact h.rank_e k))

theorem exchange {c : K} (k : Low C η (x - y * cs C z)) (l : Low C η' (x * cs C c - C.e * cs C a)) :
    ∃ b, Low C (‖z‖ - ‖a‖ + 2 * η + 2 * η') (x - C.e * cs C (a * b)) := by
  obtain ⟨b, f⟩ := exists_fill z c
  have := h.le_of_low (a := a) ((((k.right c).add (.const y (z * c))).sub l).of (by simp only [map_mul]; noncomm_ring) le_rfl)
  exact ⟨b, (((k.right (1 - c * b)).add (.const y (z - z * c * b))).add (l.right b)).of (by simp only [map_mul, map_sub, map_one]; noncomm_ring)⟩

theorem le_of_low_fn [Serves K F] (o : Lies C.Sᶜ s) (l : Lies C.S a) (k : Low C η (fn C s * (C.e * cs C a))) : ‖s‖ * ‖a‖ ≤ (1 + ‖s‖) * η := by
  have η0 := k.nonneg
  obtain e | p := (norm_nonneg s).eq_or_lt
  · simpa [← e]
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, 1 ≤ n * ‖s‖ ∧ n * ‖s‖ ≤ 1 + ‖s‖ := ⟨⌈1 / ‖s‖⌉₊, (div_le_iff₀ p).1 (Nat.le_ceil _), by
    grw [(Nat.ceil_lt_add_one (by positivity)).le]; field_simp; rfl⟩
  obtain ⟨α, β, e⟩ := exists_compression lo
  obtain ⟨z, m, d⟩ := exists_sample K (Set.finite_range (α · * s))
  obtain ⟨w, inv⟩ : z ∣ 1 := e ▸ Finset.dvd_sum fun j _ => (d _ ⟨j, rfl⟩).mul_right _
  obtain ⟨y, inv⟩ := (isUnit_iff_rank.2 ((rank_le_one z).antisymm (by simpa [← inv] using rank_mul_le_left z w))).exists_left_inv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
  obtain ⟨b, c, e⟩ : ∃ (b : Fin n → F) (c : Fin n → K), ∑ j, b j * s * emb K F (c j) = 1 :=
    ⟨(y * α ·), (c · |>.unop), by rw [← inv, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]; exact congrArg _ (mul_assoc ..).symm⟩
  obtain ⟨g, f, off⟩ := o.exists_copy C.countable (lies_pi.2 fun j => OpField.lies (c j))
  replace e := congrArg (g • fn C ·) e
  simp only [map_sum, map_mul, Finset.smul_sum, smul_mul', fn_emb, smul_fn, smul_cs, f, map_one, smul_one] at e
  have := h.le_of_low (a := a) ((Low.sum fun j => (k.right (g • c j)).left (fn C (g • b j))).of (by
    conv_lhs => rw [← one_mul (C.e * _), ← e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc (fn C s), comm (x := C.e * _) (T := C.S) (by sited) (lies_cs (a := g • c j) (off.apply j))]; simp only [mul_assoc]) le_rfl)
  grw [this, ← hi, Fintype.card_fin]; linarith

end Even
end FormsAsCovers.Near.Diagonal
