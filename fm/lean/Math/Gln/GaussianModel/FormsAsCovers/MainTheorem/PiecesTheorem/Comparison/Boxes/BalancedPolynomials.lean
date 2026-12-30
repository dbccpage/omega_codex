import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.CellPacking

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Matrix
open Fintype (card)

variable {K F α β ι : Type} [OpField K] [OpField F] [Consts K F] [Fintype α] [Fintype β] [Fintype ι] {a b μ : ℝ} {v : ℝ × ℝ}

variable (K F) in
structure Boxed where
  ring : Subring F
  mem (c : K) : emb K F c ∈ ring
  R : Type
  [field : OpField R]
  ρ : ring →+* R
  le (x : ring) : ‖ρ x‖ ≤ ‖x.1‖

namespace Boxed
attribute [instance] field
variable (Q : Boxed K F)

def const : K →+* Q.ring := (emb K F).toRingHom.codRestrict _ Q.mem

@[simp] theorem val_const (c) : (Q.const c).1 = emb K F c := rfl

theorem exists_fold (x : ι → Matrix α α Q.ring) : ∃ w : α × α → K, ∀ (l) {R : Type} [OpField R] (ρ : Q.ring →+* R),
    Mx.rk ((x l).map ρ) = card α * ‖ρ (∑ p, x l p.1 p.2 * Q.const (w p))‖ := by
  classical
  cases isEmpty_or_nonempty α
  · exact ⟨0, fun l _ _ ρ => by rw [Subsingleton.elim ((x l).map ρ) 0]; simp⟩
  let y (l) := (x l).map Q.ring.subtype
  obtain ⟨_, P, -, -, tot, -, off⟩ := Mx.exists_full (k := K) (ι := α) y
  have comm {c : K} : c ⫫ y → ∀ l i j, Commute (emb K F c) (x l i j).1 := fun ⟨T, a, b⟩ l i j => Apart.commute ⟨T, (emb K F).lies_iff.2 a, ((b.apply l).apply i).apply j⟩
  obtain ⟨V, e⟩ : ∃ V : Matrix α α Q.ring, V.map Q.ring.subtype = (P.map (emb K F)).swap := ⟨P.swap.map Q.const, Matrix.ext fun i j => map_mul (emb K F) (P.inj j) (P.proj i)⟩
  replace tot : ∑ i, (P.map (emb K F)).inj i * (P.map (emb K F)).proj i = 1 := by simpa using! congrArg (emb K F) tot
  have inj {A B : Matrix α α Q.ring} (h : A.map Q.ring.subtype = B.map Q.ring.subtype) : A = B := Matrix.map_injective Subtype.val_injective h
  have sq : V * V = 1 := inj (by rw [Matrix.map_mul, e, Mx.Packing.Full.swap_swap tot]; simp)
  refine ⟨fun p => P.inj p.1 * P.proj p.2, fun l _ _ ρ => ?_⟩
  have fold : V * x l * V = diagonal fun _ => ∑ p : α × α, x l p.1 p.2 * Q.const (P.inj p.1 * P.proj p.2) := inj <| by
    rw [Matrix.map_mul, Matrix.map_mul, e, Fintype.sum_prod_type, diagonal_map (map_zero _)]
    refine (Mx.Packing.swap_conj (P.map (emb K F)) ?_).trans ?_
    · exact fun _ _ _ => ⟨comm (off _).1 l .., comm (off _).2 l ..⟩
    simp only [map_sum, _root_.map_mul, Subring.coe_subtype, val_const, ← mul_assoc, ← (comm (off _).1 _ _ _).eq]; rfl
  have le (Z : Matrix α α Q.ring) : Mx.rk ((V * Z * V).map ρ) ≤ Mx.rk (Z.map ρ) := by
    rw [Matrix.map_mul, Matrix.map_mul]; exact (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)
  have k := le (V * x l * V)
  rw [show V * (V * x l * V) * V = V * V * x l * (V * V) by simp only [mul_assoc], sq, one_mul, _root_.mul_one] at k
  rw [k.antisymm (le _), fold, diagonal_map ρ.map_zero, Mx.rk_diagonal]; simp

theorem rk_le (A : Matrix α β Q.ring) : Mx.rk (A.map Q.ρ) ≤ Mx.rk (A.map Q.ring.subtype) := by
  have pad {R : Type} [OpField R] (ρ : Q.ring →+* R) : Mx.rk (((fromBlocks A 0 0 (0 : Matrix β α _)).submatrix id Sum.swap).map ρ) = Mx.rk (A.map ρ) :=
    (Mx.rk_submatrix ((fromBlocks A 0 0 (0 : Matrix β α _)).map ρ) (.refl _) (.sumComm ..)).trans (by simp [fromBlocks_map, Mx.rk_fromBlocks])
  obtain ⟨w, e⟩ := Q.exists_fold fun _ : Unit => (fromBlocks A 0 0 (0 : Matrix β α _)).submatrix id Sum.swap
  rw [← pad, ← pad Q.ring.subtype, e (), e ()]; gcongr; exact Q.le _

theorem le_rk {e : Q.ring} {V : K} (h : ∀ z, V * z = z → a * ‖z‖ - b ≤ ‖Q.ρ (e * Q.const z)‖) {P : Matrix α β K} (k : ∀ i j, V * P i j = P i j) :
    a * Mx.rk P - card α * b ≤ Mx.rk ((e • P.map Q.const).map Q.ρ) := by
  obtain ⟨P', reg, -⟩ := Mx.regular P
  obtain ⟨w, fold⟩ := Q.exists_fold fun l : Bool => cond l ((P * P').map Q.const) (e • (P * P').map Q.const)
  specialize h (∑ p : α × α, (P * P') p.1 p.2 * w p) (by simp only [mul_apply, Finset.mul_sum, ← mul_assoc, k])
  have x : Mx.rk P = card α * ‖∑ p : α × α, (P * P') p.1 p.2 * w p‖ := by
    rw [(reg ▸ Mx.rk_mul_le_left (P * P') P :).antisymm (Mx.rk_mul_le_left P P'), ← Mx.rk_map (φ := emb K F) (emb K F).rank_map, ← (emb K F).rank_map]
    exact (fold true Q.ring.subtype).trans (by simp only [map_sum, _root_.map_mul]; rfl)
  have y : card α * ‖Q.ρ (e * Q.const (∑ p : α × α, (P * P') p.1 p.2 * w p))‖ ≤ Mx.rk ((e • P.map Q.const).map Q.ρ) := by
    refine le_trans (le_of_eq ?_) (Mx.rk_mul_le_left _ ((P'.map Q.const).map Q.ρ))
    rw [← Matrix.map_mul, Matrix.smul_mul, ← Matrix.map_mul]
    exact .trans (by simp only [map_sum Q.const, _root_.map_mul Q.const, Finset.mul_sum, ← mul_assoc]; rfl) (fold false Q.ρ).symm
  grw [← y, ← h, x]; exact le_of_eq (by ring)

theorem le_scaled [Serves K F] {e x : Q.ring} {V p : K} {T : Set Site} {𝔅 : Subring Q.ring} {n : ℕ} (count : T.Countable) (le : Lies T e.1) (lV : Lies T V) (lp : Lies Tᶜ p)
    (idem : p * p = p) (const : ∀ c, Q.const c ∈ 𝔅) (a0 : 0 ≤ a) (h : ∀ x ∈ 𝔅, Q.const V * x = x → ‖e.1 * x.1‖ + a * ‖x.1‖ - b ≤ ‖Q.ρ (e * x)‖) (m : x ∈ 𝔅)
    (hV : Q.const V * x = x) (hp : emb K F p * x.1 = x.1) (l : n * ‖p‖ ≤ 1) : n * (‖e.1 * x.1‖ + a * ‖x.1‖) - b ≤ n * ‖Q.ρ (e * x)‖ := by
  obtain ⟨J, off⟩ := exists_avoid count
  obtain ⟨P, on⟩ := exists_packing_on (α := Fin n) idem (by simpa) lp J
  replace on := lies_prod.1 (on.mono (Set.union_subset .rfl off.subset_compl_right))
  have comm {c : K} (o : Lies Tᶜ c) : Commute e (Q.const c) := Subtype.ext (Apart.commute ⟨T, le, (emb K F).lies_iff.2 o⟩)
  obtain ⟨w, t, eq⟩ := exists_sample K (.of fun (_ : Unit) l => emb K F (P.inj l) * x.1)
  obtain ⟨y, ey⟩ : ∃ y, y = ∑ l, Q.const (P.inj l) * x * Q.const (w l ()) := ⟨_, rfl⟩
  replace eq (l) : y.1 * t () l = emb K F (P.inj l) * x.1 := by simpa [mul_apply, ey] using congrFun₂ eq () l
  have big {s : F} (c : ∀ {c}, Lies Tᶜ c → Commute s (emb K F c)) : n * ‖s * x.1‖ ≤ ‖s * y.1‖ := by
    refine le_trans (le_of_eq (.trans (b := Mx.rk (diagonal fun _ : Fin n => s * x.1)) (by simp [Mx.rk_diagonal]) (congrArg _ (Matrix.ext fun i j => ?_))))
      ((Mx.rk_mul_le_right (.of fun l (_ : Unit) => emb K F (P.proj l)) _).trans ((Mx.rk_mul_le_left _ t).trans (Mx.rk_unit (.of fun _ _ => s * y.1)).le))
    simp only [mul_apply, of_apply, Fintype.sum_unique, mul_assoc]
    rw [eq, ← (c (on.2.apply i)).left_comm, ← mul_assoc _ _ x.1, ← _root_.map_mul]
    obtain rfl | ne := eq_or_ne i j
    exacts [by simp [P.proj_inj, hp], by simp [ne, P.proj_inj_of_ne ne]]
  have small : ‖Q.ρ (e * y)‖ ≤ n * ‖Q.ρ (e * x)‖ := by
    rw [ey, Finset.mul_sum, map_sum]
    refine (norm_sum_le_of_le _ (n := fun _ => ‖Q.ρ (e * x)‖) fun l _ => ?_).trans (by simp)
    rw [← mul_assoc, (comm (on.1.apply l)).left_comm, _root_.map_mul, _root_.map_mul]; exact (Laurent.rank_mul_le_left ..).trans (Laurent.rank_mul_le_right ..)
  specialize h y (ey ▸ sum_mem fun _ _ => mul_mem (mul_mem (const _) m) (const _)) (by
    rw [ey, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, ((Apart.commute ⟨T, lV, on.1.apply l⟩).map Q.const).left_comm, hV])
  have one := mul_le_mul_of_nonneg_left (big (s := 1) fun _ => .one_left _) a0
  simp only [one_mul] at one; linarith [big (s := e.1) fun o => (comm o).map Q.ring.subtype]

end Boxed

def weight (μ : ℝ) (v : ℝ × ℝ) : ℝ := (μ * v.1)⁻¹ + (v.1 * v.2)⁻¹

theorem weight_pos (m : 0 < μ) (a : 0 < v.1) (b : 0 < v.2) : 0 < weight μ v := by unfold weight; positivity

structure Thin.IsBalanced (C : Thin K F) (Q : Boxed K F) (μ : ℝ) : Prop where
  mem (N i) : C.pad N i ∈ Q.ring
  le (N : ℕ) {v : ℝ × ℝ} {η} : 0 < v.1 → 0 < v.2 → v ≤ (1 / 2, 1 / 2) → 0 < η → ∀ᶠ i in C.thin, ∀ z, C.V v * z = z →
    ‖C.p i‖ * weight (μ / (N + 1)) v * ‖z‖ - ‖C.p i‖ * (v.2 / (μ / (N + 1)) + η) ≤ ‖Q.ρ (⟨_, mem N i⟩ * Q.const z)‖

structure Pads.IsBalanced (S : Pads K F) (Q : Boxed K F) (μ : ℝ) : Prop where
  pos : 0 < μ
  mem (q l) : S.E q l ∈ Q.ring
  le {v : ℝ × ℝ} {η} : 0 < v.1 → 0 < v.2 → 0 < η → ∀ᶠ q in tripleUltrafilter, ∀ {α β : Type} [Fintype α] [Fintype β] (P : Matrix (α × Fin (S.n q)) β K), (∀ i j, S.V q v * P i j = P i j) →
    weight μ v * (Mx.rk P / S.κ q) - card α * (v.2 / μ + η) ≤ Mx.rk ((of fun a b => ∑ l, ⟨_, mem q l⟩ * Q.const (P (a, l) b)).map Q.ρ)

theorem Thin.IsBalanced.pads {C : Thin K F} {Q} (h : C.IsBalanced Q μ) (pos : 0 < μ) (L : C.Layout) : L.pads.IsBalanced Q μ := by
  classical
  refine ⟨pos, fun _ _ => mul_mem (Q.mem _) (h.mem ..), fun {v η} x y p => C.eventually ((eventually_shrink v).mono fun N l => .of_forall fun _ =>
    (h.le N (v := shrink N v) (mul_pos (by positivity) x) (mul_pos (by positivity) y) l p).mono ?_)⟩
  rintro _ k q rfl - rfl α β _ _ P fix
  refine le_trans (sub_le_sub ?_ ?_) ((Q.le_rk k fix).trans ?_)
  · have := C.κ_pos q; have := Mx.rk_nonneg P; have := weight_pos pos x y
    refine (le_mul_of_one_le_right (by positivity) (C.κ_mul q).1).trans_eq ?_
    simp only [weight, shrink, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp
  · refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (by positivity) (C.n_mul q).2)
    simp only [shrink, Prod.smul_snd, smul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; field_simp
  refine le_trans (le_of_eq (congrArg _ ?_)) (Mx.rk_mul_le_right ((of fun (i : α × Fin (C.n q)) a => if i.1 = a then Q.const ((L.u q).proj i.2) else 0).map Q.ρ) _)
  rw [← Matrix.map_mul]
  refine congrArg (Matrix.map · _) (Matrix.ext fun i b => ?_)
  simp only [mul_apply, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Q.ring.subtype_injective ?_
  simp only [map_sum, _root_.map_mul, Matrix.smul_apply, smul_eq_mul, map_apply, Subring.coe_subtype, Boxed.val_const]
  simp only [Finset.mul_sum, ← mul_assoc, ← _root_.map_mul]
  rw [Fintype.sum_eq_single i.2 fun a n => by simp [(L.u q).proj_inj_of_ne n.symm], (L.u q).proj_inj, C.target]

end FormsAsCovers.Summit.Prime.Yoneda
