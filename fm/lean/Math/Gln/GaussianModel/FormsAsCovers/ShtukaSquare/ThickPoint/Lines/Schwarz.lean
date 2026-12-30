import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Schwarz

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand GaussianFoundations GaussianFoundations.Motives Maass RankTwoForms.Planes Finset FormsAsCovers.Blur.Gauss
open scoped BigOperators

variable {ι σ P : Type} [Finite ι] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {q D N δ : ℝ} {M : ℕ}

variable (W p) in
def Obeys (q D N δ : ℝ) (Z : Qbar → L.Sub ι) : Prop :=
    ∃ B : Finset Qbar, #B ≤ N ∧ (∀ c ∉ B, Gauss.corank₃ (Z c) ≤ q * (1 + δ)) ∧ ∀ (d : Depth W p) (C : L.Sub ι) {S U : Finset Qbar} {n : ℕ} {t}, Disjoint S B → Disjoint U B → #S = n → #U = n →
      3 * N ≤ δ ^ 4 * n → Spaced W p t S → Spaced W p 0 U → D * t ≤ δ ^ 3 * n * d.θ → ∑ c ∈ S, d.miss (Z c) C ≤ ∑ c ∈ U, d.miss (Z c) C + n * (q * (25 * δ))

open Classical in
theorem obeys_of {Z : Qbar → L.Sub ι} {T : Set Site} {B : Finset Qbar} (count : T.Countable) (on : ∀ c, On T (Z c)) (q0 : 0 < q) (D0 : 0 < D) (N1 : 1 ≤ N) (d0 : 0 < δ) (d1 : δ ≤ 1 / 20)
    (few : #B ≤ N) (co : ∀ {c}, c ∉ B → q * (1 - δ) ≤ Gauss.corank₃ (Z c) ∧ Gauss.corank₃ (Z c) ≤ q * (1 + δ))
    (h : ∀ {Q : Width τ} [Q.Linear] (F : Frame W Q), Q.scale = D / δ ^ 2 → T ⊆ F.sitesᶜ → ∀ n : ℕ, N ≤ n →
      ∃ A, Gauss.corank₃ A ≤ q * (1 + 2 * δ) ∧ ∀ c ∉ B, exc A (Z c ⊔ (cells F (n : ℝ)⁻¹ {c}).pow ι) ≤ (n : ℝ)⁻¹ * (7 * q * δ)) : Obeys W p q D N δ Z := by
  have sq : δ ^ 2 ≤ δ / 20 := by nlinarith
  have qs := mul_le_mul_of_nonneg_left sq q0.le
  have qd := mul_pos q0 d0
  refine ⟨B, few, fun _ n => (co n).2, fun d C S U n t s u cs cu many small big deep => ?_⟩
  obtain ⟨T', c', o'⟩ := exists_on C
  obtain ⟨Λ, fresh⟩ := Levels.exists_fresh (W := W) (count.union c')
  have l0 : 0 < D / δ ^ 2 := by positivity
  have sc := Λ.scale_width l0
  simp only [← Λ.sites_frame (D / δ ^ 2), Set.union_subset_iff, ← Set.subset_compl_iff_disjoint_right] at fresh
  generalize Λ.frame (D / δ ^ 2) = F at fresh
  have z c := On.mono (on c) fresh.1
  have n0 : (0 : ℝ) < n := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith) many) (by positivity)
  have big' : N ≤ n := by nlinarith [pow_le_one₀ (n := 4) d0.le (by linarith)]
  have k : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (N1.trans big')
  obtain ⟨A, a, b⟩ := h F sc fresh.1 n big'
  have gap {S t} (h : Spaced W p t S) (e : #S = n) c (m : c ∈ S) := let ⟨a, _, b, k⟩ := h c m
    show _ ≤ (n : ℝ)⁻¹ * (2 * (n : ℝ)⁻¹ * _ * t / d.θ) from d.corank_cells_le F k (inv_pos.2 n0).le (notMem_erase c S)
      (by rw [← Nat.cast_add_one, card_erase_add_one m, e]; exact mul_inv_le_one) a (fun u m => (h u (mem_of_mem_erase m)).1) b rfl
  have I : (n : ℝ)⁻¹ ∈ Set.Icc 0 1 := ⟨by positivity, by linarith⟩
  have first := d.sum_miss_le F z (On.mono o' fresh.2) I (fun c m => b c (disjoint_left.1 s m)) (fun c m => (co (disjoint_left.1 s m)).2) (g := 2 * δ)
    fun c m => (gap small cs c m).trans (by have := d.pos; rw [sc]; field_simp; linarith)
  have second := d.miss_le_sum F z (On.mono o' fresh.2) I (fun c m => b c (disjoint_left.1 u m)) (by rw [cu, mul_inv_cancel₀ n0.ne'])
    (fun c m => (co (disjoint_left.1 u m)).1) fun c m => by simpa using gap big cu c m
  rw [cs, mul_inv_cancel₀ n0.ne'] at first
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 n0)
  rw [mul_add, inv_mul_cancel_left₀ n0.ne']
  linarith

theorem Obeys.sum_le {Z : Qbar → L.Sub ι} (h : Obeys W p q D N δ Z) (q0 : 0 < q) {d : Depth W p} {ε : Root p} (f : Fits d ε M D N δ) (C : L.Sub ι) (w : ℤ)
    {S : Finset (ZMod p)} (l : #S ≤ M) :
    ∑ a ∈ S, 𝔼 b : ZMod p, d.defect q (Z (a.val + ε.val * b.val)) C ≤ M * (𝔼 a : ZMod p, d.defect q (Z (a.val + ε.val * w)) C + 28 * δ) := by
  classical
  have M0 := f.side_pos
  obtain ⟨S, sub, rfl⟩ := exists_superset_card_eq l (by simpa using f.side_lt.le)
  refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (expect_mem fun _ => d.defect_mem q0 ..).1).trans ?_
  obtain ⟨D0, N1, d0, d1, deep, room⟩ := f
  obtain ⟨B, few, co, key⟩ := h
  have N2 : N ≤ δ * (N / δ ^ 4) := by field_simp; exact pow_le_one₀ d0.le (by linarith)
  have N0 : 0 < N / δ ^ 4 := by positivity
  rw [mul_div_assoc] at room
  obtain ⟨k, lo, hi⟩ : ∃ k : ℕ, 3 * (N / δ ^ 4) ≤ #S * k ∧ #S * k ≤ 3 * (N / δ ^ 4) + #S := ⟨⌈3 * (N / δ ^ 4) / #S⌉₊, (div_le_iff₀' (by positivity)).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity)]; exact le_of_eq (by field_simp)⟩
  have val (a : ZMod p) : ((a.val : ℤ) : ZMod p) = a := by simp
  have pick {c : ZMod p → Qbar} (inj : c.Injective) {f : ZMod p → ℝ} (b : ∀ a, f a ∈ Set.Icc 0 1) {n : ℕ} (l : n ≤ #S * k) :
      ∃ U : Finset _, (∀ a ∈ U, c a ∉ B) ∧ #U = n ∧ ∑ a ∈ U, f a ≤ n * (𝔼 a, f a + δ) := by
    have : (#{a | c a ∈ B} : ℝ) ≤ N := le_trans (mod_cast card_le_card_of_injOn c (fun _ => by simp) inj.injOn) few
    have l : (n : ℝ) ≤ #S * k := mod_cast l
    exact (exists_low b (B := {a | c a ∈ B}) (k := n) (δ := δ) (by rw [ZMod.card, ← Nat.cast_le (α := ℝ)]; push_cast; nlinarith)
      (by rw [ZMod.card]; nlinarith [(#S).cast_nonneg (α := ℝ)])).imp fun U => .imp_left fun h a m => by simpa using disjoint_left.1 h m
  have inj : Function.Injective fun a : ZMod p => (a.val : Qbar) := Nat.cast_injective.comp (ZMod.val_injective _)
  obtain ⟨U, out, cu, big⟩ := pick ((add_left_injective (ε.val * w)).comp inj) (fun a => d.defect_mem q0 (Z (a.val + ε.val * w)) C) le_rfl
  choose T out' ct small using fun a : ZMod p => pick ((add_right_injective (a.val : Qbar)).comp ((mul_right_injective₀ (ε.hasDepth (W := W)).ne).comp inj))
    (fun b => Set.Icc.one_sub_mem (d.defect_mem q0 (Z (a.val + ε.val * b.val)) C)) (Nat.le_mul_of_pos_left k M0)
  obtain ⟨c₁, s₁⟩ := ε.spaced W (S := S.sigma T) (a := fun x => x.1.val) (b := fun x => x.2.val) (k := k)
    (by rintro ⟨a, b⟩ - ⟨a', b'⟩ -; simp only [val]; rintro n rfl; simpa using n) fun x _ => (card_le_card (t := .sigma {x.1} T) (by
      intro y; simp only [val]; simp +contextual)).trans (by simp [ct])
  obtain ⟨c₂, s₂⟩ := ε.spaced W (S := U) (a := fun x => x.val) (b := fun _ => w) (k := 0) (by simp +contextual only [val]; simp) fun x _ => by
    simp only [val]; simp; grind
  have := key d C (n := #S * k) (disjoint_left.2 <| forall_mem_image.2 fun x m => by simpa [-ZMod.natCast_val] using out' _ _ (mem_sigma.1 m).2)
    (disjoint_left.2 <| forall_mem_image.2 fun x m => by simpa [-ZMod.natCast_val] using out _ m) (c₁.trans (by simp [ct])) (c₂.trans cu)
    (by push_cast; grw [← lo]; exact le_of_eq (by field_simp)) s₁ (by simpa only [Nat.cast_zero, zero_mul] using s₂) (by push_cast; linear_combination (k : ℝ) * deep)
  rw [sum_image (by convert card_image_iff.1 c₁), sum_image (by convert card_image_iff.1 c₂), sum_sigma] at this
  simp only [Int.cast_natCast] at this
  replace this := ((sum_le_sum fun a _ => sum_le_sum fun b _ => show q * d.defect q _ C ≤ _ from (le_div_iff₀' q0).1 (min_le_left ..)).trans this).trans
    (add_le_add_left (sum_le_sum fun a m => show _ ≤ q * (d.defect q (Z (a.val + ε.val * w)) C + δ) by
      rw [← div_le_iff₀' q0, Depth.defect, ← min_add_add_right]
      exact le_min (by linarith) ((div_le_iff₀' q0).2 (d.miss_le.trans (co _ (out a m))))) _)
  replace small := sum_le_sum (s := S) fun a _ => small a
  simp only [sum_add_distrib, sum_sub_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_sum, sum_const, ct, cu, nsmul_eq_mul, Nat.cast_mul] at this small big
  refine le_of_mul_le_mul_left ?_ (mul_pos q0 (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) lo) (by positivity)))
  linear_combination this + q * small + q * big

theorem sum_defect_le [Fintype σ] [DecidableEq σ] [Fintype P] (Λ : Lifts p σ δ) {ε : Root p} {d : Depth W p} {Z : (σ → Qbar) → L.Sub ι}
    (h : ∀ x i (J : Finset σ) d, Obeys W p q D N δ fun c => Z (ε.point (Λ.lift x i) (J.piecewise (Λ.u i) 0) + c • d)) (q0 : 0 < q) (f : Fits d ε M D N δ) (C : L.Sub ι)
    (few : M ≤ δ * p) {a : P → σ → ZMod p} (simple : Zero.IsSimple M a) : ∑ j, 𝔼 i, d.defect q (Z (ε.point (Λ.lift (a j) i) (Λ.u i))) C ≤
    M ^ Fintype.card σ * (𝔼 x, 𝔼 i, d.defect q (Z (ε.point (Λ.lift x i) 0)) C + Fintype.card σ * (61 * δ)) := by
  refine (Λ.sum_le (e := 28 * δ) (Φ := fun a u => d.defect q (Z (ε.point a u)) C) (fun _ _ => d.defect_mem q0 ..) (fun x i J v w S l => ?_) (by linarith [f.pos])
    f.side_pos f.side_lt simple).trans ?_
  · convert (h x i J (v ·)).sum_le q0 f C w l <;> ext <;> simp [Root.point, -ZMod.natCast_val] <;> ring
  gcongr _ * (_ + _ * ?_); linarith [(div_le_iff₀ (Nat.cast_pos.2 p.2.pos)).2 few]

end FormsAsCovers.Blur.Thick.Lines
