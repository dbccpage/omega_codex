import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Cells
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Lifts
import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.Defs

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand GaussianFoundations GaussianFoundations.Motives Maass RankTwoForms.Planes Finset
open scoped BigOperators

variable {ι α σ P : Type} [Finite ι] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {q D N δ : ℝ} {e : Qbar} {k M : ℕ}

theorem exists_low [Fintype α] {f : α → ℝ} (h : ∀ a, f a ∈ Set.Icc 0 1) {B : Finset α} (l : k + #B ≤ Fintype.card α) (few : #B ≤ δ * Fintype.card α) :
    ∃ U, Disjoint U B ∧ #U = k ∧ ∑ a ∈ U, f a ≤ k * (𝔼 a, f a + δ) := by
  classical
  cases isEmpty_or_nonempty α
  · exact ⟨∅, by simp_all⟩
  have k1 : k ≤ #Bᶜ := by rw [card_compl]; omega
  clear l
  induction k1 using Nat.decreasingInduction with
  | self =>
    refine ⟨Bᶜ, disjoint_compl_left, rfl, le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Fintype.card_pos (α := α)))⟩
    have a : ∑ a ∈ Bᶜ, f a ≤ Fintype.card α * 𝔼 a, f a := by rw [Fintype.card_mul_expect]; exact sum_le_univ_sum_of_nonneg fun a => (h a).1
    have b : ∑ a ∈ Bᶜ, f a ≤ #Bᶜ := by simpa using sum_le_card_nsmul Bᶜ f 1 fun a _ => (h a).2
    have c : (#B + #Bᶜ : ℝ) = Fintype.card α := mod_cast card_add_card_compl B
    linear_combination (#Bᶜ : ℝ) * a + (#B : ℝ) * b + (#Bᶜ : ℝ) * few - (∑ a ∈ Bᶜ, f a) * c
  | of_succ k _ ih =>
    obtain ⟨U, d, c, s⟩ := ih
    obtain ⟨a, m, top⟩ := U.exists_max_image f (card_pos.1 (by omega))
    have c' : #(U.erase a) = k := by simp [m, c]
    refine ⟨U.erase a, d.mono_left (erase_subset ..), c', ?_⟩
    rcases le_total (f a) (𝔼 a, f a + δ) with l | l
    · simpa only [c', nsmul_eq_mul] using sum_le_card_nsmul (U.erase a) f _ fun b m => (top b (mem_of_mem_erase m)).trans l
    · rw [sum_erase_eq_sub m]; push_cast at s; linarith

variable (W p) in
def whole : Subring Qbar where
  carrier := {c | Whole W p c}
  zero_mem' := .of_isIntegral isIntegral_zero
  one_mem' := .of_isIntegral isIntegral_one
  add_mem' := Powers.add
  mul_mem' := Powers.mul
  neg_mem' h := by rw [← neg_one_mul]; exact (Powers.of_isIntegral isIntegral_one.neg).mul h

variable (p) in
structure Root where
  val : Qbar
  order : ℕ
  ne : order ≠ 0
  pow_eq : val ^ order = (p : ℕ)

namespace Root
variable (ε : Root p)

def depth : ℝ := Real.log p / ε.order

theorem depth_pos : 0 < ε.depth := div_pos (Real.log_pos (mod_cast p.2.one_lt)) (mod_cast ε.ne.bot_lt)
theorem hasDepth : HasDepth W p ε.depth ε.val := hasDepth_root ε.ne ε.pow_eq

variable (W) in
def int : whole W p := ⟨ε.val, ε.hasDepth.whole⟩

theorem isUnit_add {a : ℤ} (n : (a : ZMod p) ≠ 0) (b : ℤ) : IsUnit (a + ε.int W * b) := by
  have n' : ((a ^ ε.order - (p : ℕ) * (-b) ^ ε.order : ℤ) : ZMod p) ≠ 0 := by simp [n]
  refine isUnit_of_dvd_unit (y := (a ^ ε.order - (p : ℕ) * (-b) ^ ε.order : ℤ)) ?_ ?_
  · convert sub_dvd_pow_sub_pow (a : whole W p) (ε.int W * -b) ε.order using 1
    · ring
    · rw [mul_pow, show ε.int W ^ ε.order = (p : ℕ) from Subtype.ext ε.pow_eq]; simp
  generalize a ^ ε.order - (p : ℕ) * (-b) ^ ε.order = c at *
  have z : c ≠ 0 := by rintro rfl; simp at n'
  exact .of_mul_eq_one ⟨_, Powers.of_den (r := 1) (W.splitting.div_nonneg p) (one_smul ..).ge (y := (c : ℚ)⁻¹)
    (by simpa [z, ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd])⟩ (Subtype.ext (by simp [z]))

open Classical in
variable (W) in
theorem spaced {S : Finset α} {a b : α → ℤ} (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (a x : ZMod p) = a y → a x = a y ∧ (b x : ZMod p) ≠ b y)
    (few : ∀ x ∈ S, #{y ∈ S.erase x | (a x : ZMod p) = a y} ≤ k) :
    #(S.image fun x => a x + ε.val * b x) = #S ∧ Spaced W p (k * ε.depth) (S.image fun x => a x + ε.val * b x) := by
  have dvd {x y} (m : x ∈ S) (k : y ∈ S) (n : x ≠ y) : a x + ε.int W * b x - (a y + ε.int W * b y) ∣ if (a x : ZMod p) = a y then ε.int W else 1 := by
    split_ifs with e
    · convert (ε.isUnit_add (W := W) (a := b x - b y) (by simpa [sub_eq_zero] using (sep x m y k n e).2) 0).mul_right_dvd.2 (dvd_refl (ε.int W)) using 1
      rw [(sep x m y k n e).1]; push_cast; ring
    · convert (ε.isUnit_add (W := W) (a := a x - a y) (by simpa [sub_eq_zero]) (b x - b y)).dvd using 1; push_cast; ring
  have inj : Set.InjOn (fun x => a x + ε.val * b x) S := fun x m y k e => by_contra fun n => by
    have := dvd m k n
    rw [show a x + ε.int W * b x = a y + ε.int W * b y from Subtype.ext e, sub_self, zero_dvd_iff] at this
    split_ifs at this; exacts [(ε.hasDepth (W := W)).ne (congrArg Subtype.val this), one_ne_zero this]
  refine ⟨card_image_of_injOn inj, forall_mem_image.2 fun x m => ⟨(a x + ε.int W * b x).2, ?_⟩⟩
  obtain ⟨f, e⟩ := (prod_dvd_prod_of_dvd (s := S.erase x) _ _ fun y k => dvd m (mem_of_mem_erase k) (ne_of_mem_erase k).symm).trans
    (show _ ∣ ε.int W ^ k by rw [← prod_filter, prod_const]; exact pow_dvd_pow _ (few x m))
  refine ⟨f, f.2, ?_⟩
  convert (ε.hasDepth (W := W)).pow k
  rw [erase_eq, ← image_singleton (fun x => a x + ε.val * b x), ← image_sdiff_of_injOn inj (by simpa), prod_image (inj.mono (by simp)), ← erase_eq, mul_comm]
  simpa [int] using congrArg Subtype.val e.symm

end Root

def Depth.defect (d : Depth W p) (q : ℝ) (X C : L.Sub ι) : ℝ := min (d.miss X C / q) 1

theorem Depth.defect_mem (d : Depth W p) (z : 0 < q) (X C : L.Sub ι) : d.defect q X C ∈ Set.Icc 0 1 :=
  ⟨le_min (div_nonneg d.miss_nonneg z.le) zero_le_one, min_le_right ..⟩

structure Fits (d : Depth W p) (ε : Root p) (M : ℕ) (D N δ : ℝ) : Prop where
  degree_pos : 0 < D
  one_le : 1 ≤ N
  pos : 0 < δ
  le : δ ≤ 1 / 20
  deep : D * ε.depth ≤ δ ^ 3 * M * d.θ
  room : M + 4 * N / δ ^ 4 ≤ p

namespace Fits
variable {d : Depth W p} {ε : Root p} (f : Fits d ε M D N δ)
include f
theorem side_pos : 0 < M := Nat.pos_of_ne_zero fun z => (mul_pos f.degree_pos ε.depth_pos).not_ge (by simpa [z] using f.deep)
theorem side_lt : M < p := by have := f.pos; have := f.one_le; exact_mod_cast (lt_add_of_pos_right (M : ℝ) (by positivity)).trans_le f.room
end Fits

theorem IsPencil.sum_le {Z : Qbar → L.Sub ι} (h : IsPencil W q D N δ Z) (q0 : 0 < q) {d : Depth W p} {ε : Root p} (f : Fits d ε M D N δ) (C : L.Sub ι) (w : ℤ)
    {S : Finset (ZMod p)} (l : #S ≤ M) :
    ∑ a ∈ S, 𝔼 b : ZMod p, d.defect q (Z (a.val + ε.val * b.val)) C ≤ M * (𝔼 a : ZMod p, d.defect q (Z (a.val + ε.val * w)) C + 28 * δ) := by
  classical
  have M0 := f.side_pos
  obtain ⟨S, sub, rfl⟩ := exists_superset_card_eq l (by simpa using f.side_lt.le)
  refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (expect_mem fun _ => d.defect_mem q0 ..).1).trans ?_
  obtain ⟨D0, N1, d0, d1, deep, room⟩ := f
  obtain ⟨B, few, co, key⟩ := h.schwarz q0 D0 N1 d0 d1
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

variable [Fintype σ] [DecidableEq σ] [Fintype P]

def Root.point (ε : Root p) (a u : σ → ℤ) : σ → Qbar := fun j => a j + ε.val * u j

def Lifts.Ruled (Λ : Lifts p σ δ) (W : AllFields τ L) (ε : Root p) (q D N : ℝ) (Z : (σ → Qbar) → L.Sub ι) : Prop :=
  ∀ x i (J : Finset σ) d, IsPencil W q D N δ fun c => Z (ε.point (Λ.lift x i) (J.piecewise (Λ.u i) 0) + c • d)

namespace Lifts.Ruled
variable {Λ : Lifts p σ δ} {ε : Root p} {d : Depth W p} {Z : (σ → Qbar) → L.Sub ι} (h : Λ.Ruled W ε q D N Z) (q0 : 0 < q) (f : Fits d ε M D N δ) (C : L.Sub ι)
include h q0 f

theorem schwarzAt (x i) (J : Finset σ) : SchwarzAt p M (28 * δ) (fun a u => d.defect q (Z (ε.point a u)) C) (Λ.lift x i) (J.piecewise (Λ.u i) 0) := fun v w S l => by
  convert (h x i J (v ·)).sum_le q0 f C w l <;> ext <;> simp [Root.point, -ZMod.natCast_val] <;> ring

theorem expect_le : 𝔼 x, 𝔼 i, d.defect q (Z (ε.point (Λ.lift x i) (Λ.u i))) C ≤ 𝔼 x, 𝔼 i, d.defect q (Z (ε.point (Λ.lift x i) 0)) C + Fintype.card σ * (30 * δ) := by
  have := Λ.expect_mean_le (fun _ _ => d.defect_mem q0 ..) (h.schwarzAt q0 f C) f.side_pos f.side_lt univ
  simp only [mean, piecewise_univ, card_univ] at this
  exact this.trans_eq (by ring)

theorem sum_le (few : M ≤ δ * p) {a : P → σ → ZMod p} (simple : Zero.IsSimple M a) : ∑ j, 𝔼 i, d.defect q (Z (ε.point (Λ.lift (a j) i) (Λ.u i))) C ≤
    M ^ Fintype.card σ * (𝔼 x, 𝔼 i, d.defect q (Z (ε.point (Λ.lift x i) 0)) C + Fintype.card σ * (61 * δ)) := by
  refine (Λ.sum_le (fun _ _ => d.defect_mem q0 ..) (h.schwarzAt q0 f C) (by linarith [f.pos]) f.side_pos f.side_lt simple).trans ?_
  gcongr _ * (_ + _ * ?_); linarith [(div_le_iff₀ (Nat.cast_pos.2 p.2.pos)).2 few]

end Lifts.Ruled
end FormsAsCovers.Blur.Gauss
