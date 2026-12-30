import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.HermiteNormalForm

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}

open Hermite
open scoped Pointwise

namespace Hermite

theorem isPrimeIdele_unif (v : Place k) : IsPrimeIdele v (unif v) := ⟨unif_fst v, fun _ => unif_of_ne, val_unif v⟩

theorem cong_refl (a : G k n) : a * a⁻¹ ∈ congruence n {v} 0 := by
  rw [mul_inv_cancel]; exact (Cong k n _ _).one_mem

theorem isReps_iff {R : Finset (G k n)} : IsReps v j R ↔ Lists v j R id :=
  ⟨fun h => ⟨h.mem, fun a ha _ hb e => (h.unique a (h.mem a ha)).unique ⟨ha, cong_refl a⟩ ⟨hb, e⟩, fun a ha => (h.unique a ha).exists⟩,
    fun h => ⟨h.mem, fun a ha => let ⟨b, hb, e⟩ := h.surj a ha
      ⟨b, ⟨hb, e⟩, fun c hc => h.inj c hc.1 b hb (cong_trans (cong_symm hc.2) e)⟩⟩⟩

theorem coset_eq {a b : G k n} : a • congruence n {v} 0 = b • congruence n {v} 0 ↔ a⁻¹ * b ∈ congruence n {v} 0 :=
  leftCoset_eq_iff (Cong k n {v} 0)

end Hermite

variable (n v j) in
theorem exists_isReps : ∃ R : Finset (G k n), IsReps v j R ∧
    ∀ F g, heckeT v j F g = (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)))⁻¹ * ∑ a ∈ R, F (g * a⁻¹) := by
  classical
  let X := (· • congruence n {v} 0) '' {a : G k n | a⁻¹ ∈ orderSet n v j}
  have fin : X.Finite := by
    refine (((Finset.piAntidiag (.univ : Finset (Fin n)) j).sigma (box v)).finite_toSet.image
      fun p => (herm (unif v) p.1 p.2)⁻¹ • congruence n {v} 0).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨p, hp, e⟩ := (lists_herm (isPrimeIdele_unif v) n j).surj _ ha
    exact ⟨p, hp, (coset_eq.2 e).symm⟩
  let f (C : Set (G k n)) := Classical.epsilon (· ∈ C)
  have near (a : G k n) : a⁻¹ * f (a • congruence n {v} 0) ∈ congruence n {v} 0 :=
    (mem_leftCoset_iff a).1 (Classical.epsilon_spec (p := (· ∈ a • congruence n {v} 0)) ⟨a * 1, 1, (Cong k n _ _).one_mem, rfl⟩)
  have self : ∀ C ∈ X, f C • congruence n {v} 0 = C := by
    rintro _ ⟨a, -, rfl⟩; exact (coset_eq.2 (near a)).symm
  refine ⟨fin.toFinset.image fun C => (f C)⁻¹, isReps_iff.2 ⟨?_, ?_, fun a ha => ?_⟩, fun F g => ?_⟩
  · simp only [Finset.forall_mem_image, Set.Finite.mem_toFinset]
    rintro _ ⟨a, ha, rfl⟩
    simpa using mul_mem_orderSet (mem_cong.1 ((Cong k n _ _).inv_mem (near a))) ha
  · simp only [Finset.forall_mem_image, Set.Finite.mem_toFinset, id, inv_inv]
    intro C hC C' hC' e
    rw [← coset_eq, self C hC, self C' hC'] at e
    rw [e]
  · exact ⟨_, Finset.mem_image_of_mem _ (fin.mem_toFinset.2 ⟨a⁻¹, by simpa using ha, rfl⟩), by simpa using near a⁻¹⟩
  · rw [Finset.sum_image fun C hC C' hC' e => by
      rw [← self C (by simpa using hC), ← self C' (by simpa using hC'), inv_injective e]]
    simp only [inv_inv]
    rw [← finsum_mem_eq_finite_toFinset_sum _ fin]
    rfl

theorem Hermite.Lists.heckeT_eq {ι : Type} {S : Finset ι} {a : ι → G k n} (h : Lists v j S a) {F : G k n → ℂ}
    (hF : Fixed (congruence n {v} 0) F) (g) :
    heckeT v j F g = (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)))⁻¹ * ∑ i ∈ S, F (g * (a i)⁻¹) := by
  obtain ⟨R, hR, e⟩ := exists_isReps n v j
  rw [e, h.sum_eq (isReps_iff.1 hR) (fun a => F (g * a⁻¹)) fun a b e => by rw [← hF _ e]; group]
  rfl

theorem IsReps.heckeT_eq {R : Finset (G k n)} (h : IsReps v j R) {F : G k n → ℂ} (hF : Fixed (congruence n {v} 0) F) (g) :
    heckeT v j F g = (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)))⁻¹ * ∑ a ∈ R, F (g * a⁻¹) := (isReps_iff.1 h).heckeT_eq hF g

theorem IsReps.card_le {R : Finset (G k n)} (h : IsReps v j R) : R.card ≤ (ResidueFieldSize v ^ j) ^ (2 * n) := by
  have two : 1 < ResidueFieldSize v := NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [Finset.card_eq_sum_ones, (isReps_iff.1 h).sum_eq (lists_herm (isPrimeIdele_unif v) n j) (fun _ => 1) fun _ _ _ => rfl,
    ← Finset.card_eq_sum_ones, Finset.card_sigma, two_mul, pow_add]
  have le : ∀ d ∈ Finset.piAntidiag (.univ : Finset (Fin n)) j, ∀ i, d i ≤ j := fun d hd i =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Finset.mem_piAntidiag.1 hd).1.le
  refine (Finset.sum_le_card_nsmul _ _ ((ResidueFieldSize v ^ j) ^ n) fun d hd => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · rw [box, Fintype.card_piFinset]
    refine (Finset.prod_le_prod₀ (g := fun p : Fin n × Fin n => ResidueFieldSize v ^ d p.2) (fun _ _ => Nat.zero_le _) fun p _ => ?_).trans ?_
    · split_ifs
      · exact card_res.le
      · exact Nat.one_le_pow _ _ (by omega)
    · rw [Fintype.prod_prod_type]; simp [Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.1 hd).1]
  · refine (Finset.card_le_card (t := Fintype.piFinset fun _ => Finset.range (ResidueFieldSize v ^ j)) fun d hd => ?_).trans (by simp)
    simpa using fun i => (le d hd i).trans_lt (Nat.lt_pow_self two)

theorem Hermite.vecMul_at (x : Fin n → Adele k) (a : G k n) (i) :
    ((x ᵥ* a.1) i).2 v = ((fun l => (x l).2 v) ᵥ* (locPart v a).1) i := (compAt v).map_vecMul _ _ _

theorem exists_isResidues {a : G k n} (ha : a ∈ orderSet n v j) : ∃ C, IsResidues v a C ∧ C.card = ResidueFieldSize v ^ j := by
  classical
  obtain ⟨κ, hκ, d, rfl, t⟩ := exists_isTri ha
  have key (x : Fin n → Adele k) : (∀ i, Divides v 0 ((x ᵥ* (a⁻¹).1) i)) ↔
      ∃ y : Fin n → v.adicCompletion k, (∀ i, Valued.v (y i) ≤ 1) ∧ ∀ i, (y ᵥ* (locPart v (κ * a)).1) i = (x i).2 v := by
    simp only [divides_zero, vecMul_at]
    constructor
    · refine fun h => ⟨_, val_vecMul h (val_entry (mem_cong.1 ((Cong k n _ _).inv_mem hκ))), fun i => ?_⟩
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
        inv_mul_cancel_left, inv_mul_cancel, map_one, Units.val_one, Matrix.vecMul_one]
    · rintro ⟨y, hy, e⟩
      rw [← funext e, Matrix.vecMul_vecMul, ← Units.val_mul, ← map_mul, mul_inv_cancel_right]
      exact val_vecMul hy (val_entry (mem_cong.1 hκ))
  refine ⟨(Fintype.piFinset fun i => res v (d i)).image fun c i => singleAt v (c i), ⟨?_, fun x hx => ?_⟩, ?_⟩
  · simp only [Finset.forall_mem_image, Fintype.mem_piFinset]
    exact fun c hc i => ⟨by simp, fun w hw => by simp [hw], by simpa [divides_zero] using res_le (hc i)⟩
  · obtain ⟨y, hy, -, h⟩ := t.reduce (x := fun i => (x i).2 v) (fun i => divides_zero.1 (hx i)) 0
    generalize (locPart v (κ * a)).1 = b at t key h
    refine ⟨_, ⟨Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => h i (Nat.zero_le _)), (key _).2 ⟨y, hy, by simp⟩⟩, ?_⟩
    rintro _ ⟨hc', e'⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨y', hy', e⟩ := (key _).1 e'
    have eq (i) : ((y - y') ᵥ* b) i = c i - ((x i).2 v - (y ᵥ* b) i) := by
      simp [Matrix.sub_vecMul, e]; ring
    have := t.eq_zero (val_sub hy hy') fun i le => by
      rw [eq] at le ⊢; exact sub_eq_zero.2 (res_inj (Fintype.mem_piFinset.1 hc i) (h i (Nat.zero_le _)) le)
    exact funext fun i => congrArg _ (sub_eq_zero.1 ((eq i).symm.trans (congrFun this i)))
  · rw [Finset.card_image_of_injective _ fun c c' e => funext fun i => by simpa using congrArg (fun x => (x i).2 v) e]
    simp [card_res, Finset.prod_pow_eq_pow_sum]

namespace Hermite
variable (e : r + s = n) {a₁ : G k r} {a₂ : G k s} {x : Matrix (Fin s) (Fin r) (Adele k)}

theorem block_int : (∀ i l, Divides v 0 (block e a₁ x a₂ i l)) ↔
    (∀ i l, Divides v 0 (a₁ i l)) ∧ (∀ i l, Divides v 0 (x i l)) ∧ ∀ i l, Divides v 0 (a₂ i l) := by
  have : Divides v 0 (0 : Adele k) := by simp [Divides]
  simp [forall_split e, forall_and, this, and_assoc]

theorem block_mem {i} (h₁ : a₁ ∈ orderSet r v i) (h₂ : a₂ ∈ orderSet s v j)
    (hx : ∀ i l, (x i l).1 = 0 ∧ (∀ w ≠ v, (x i l).2 w = 0) ∧ Divides v 0 (x i l)) : block e a₁ x a₂ ∈ orderSet n v (i + j) := by
  classical
  refine ⟨mem_At_iff_part.2 ?_, (block_int e).2 ⟨h₁.2.1, fun i l => (hx i l).2.2, h₂.2.1⟩, ?_⟩
  · rw [part_block, mem_At_iff_part.1 h₁.1, mem_At_iff_part.1 h₂.1]
    congr 1
    refine Matrix.ext fun i l => adele_ext (by simp [(hx i l).1]) fun w => ?_
    by_cases h : w = v
    · simp [h]
    · simp [(hx i l).2.1 w h]
  · rw [det_block, Prod.snd_mul, fin_mul_apply, map_mul, h₁.2.2, h₂.2.2, ← WithZero.exp_add]; congr 1; omega

theorem block_div (b₁ : G k r) (b₂ : G k s) (y) : block e a₁ x a₂ * (block e b₁ y b₂)⁻¹ =
    block e (a₁ * b₁⁻¹) ((a₂ * b₂⁻¹).1 * (((b₂ * a₂⁻¹).1 * x - y) * (b₁⁻¹).1)) (a₂ * b₂⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul, block_mul, inv_mul_cancel_right, inv_mul_cancel_right, Matrix.mul_assoc, Matrix.mul_assoc,
    Units.inv_mul, Matrix.mul_one, ← Matrix.mul_add, sub_add_cancel, ← Matrix.mul_assoc, ← Units.val_mul,
    show a₂ * b₂⁻¹ * (b₂ * a₂⁻¹) = 1 by group, Units.val_one, Matrix.one_mul]

theorem exists_block_cong (a : G k n) (h : a ∈ orderSet n v j) : ∃ i ≤ j, ∃ a₁ ∈ orderSet r v i, ∃ a₂ ∈ orderSet s v (j - i),
    ∃ x : Matrix _ _ _, (∀ i l, Divides v 0 (x i l)) ∧ block e a₁ x a₂ ∈ orderSet n v j ∧
      a * (block e a₁ x a₂)⁻¹ ∈ congruence n {v} 0 := by
  obtain ⟨h₁, x, h₂, κ, hκ, eq⟩ := iwasawa_block e a⁻¹
  have κ0 : part {some v} κ ∈ orderSet n v 0 := ⟨part_mem_At _ _, (part_mem_maximalCompact _ hκ).2 v⟩
  obtain ⟨a₁, m₁, a₂, m₂, x, eq⟩ : ∃ a₁ ∈ SubgroupAtPlaces k r {some v}, ∃ a₂ ∈ SubgroupAtPlaces k s {some v}, ∃ x, block e a₁ x a₂ = part {some v} κ * a := by
    have : (block e h₁ x h₂)⁻¹ = κ * a := by rw [inv_eq_iff_eq_inv.1 eq]; group
    have := congrArg (part {some v}) this
    rw [block_inv, part_block, map_mul, mem_At_iff_part.1 h.1] at this
    exact ⟨_, part_mem_At _ _, _, part_mem_At _ _, _, this⟩
  have mem : block e a₁ x a₂ ∈ orderSet n v j := by simpa [eq] using mul_mem_orderSet κ0 h
  obtain ⟨i₁, ix, i₂⟩ := (block_int e).1 mem.2.1
  obtain ⟨i, o₁⟩ := exists_hasOrder i₁
  obtain ⟨l, o₂⟩ := exists_hasOrder i₂
  have := mem.2.2
  rw [det_block, Prod.snd_mul, fin_mul_apply, map_mul, o₁.2, o₂.2, ← WithZero.exp_add, WithZero.exp_inj] at this
  obtain rfl : l = j - i := by omega
  exact ⟨i, by omega, a₁, ⟨m₁, o₁⟩, a₂, ⟨m₂, o₂⟩, x, ix, mem, cong_symm (by rw [eq, mul_inv_cancel_right]; exact mem_cong.2 κ0)⟩

theorem mul_int {α β γ : Type} [Fintype β] {x : Matrix α β (Adele k)} {y : Matrix β γ (Adele k)}
    (hx : ∀ i l, Divides v 0 (x i l)) (hy : ∀ i l, Divides v 0 (y i l)) (i l) : Divides v 0 ((x * y) i l) := by
  simp only [divides_zero, Matrix.mul_apply, Prod.snd_sum, fin_sum_apply] at *
  exact Valuation.map_sum_le (Valued.v (R := v.adicCompletion k)) fun m _ => by simpa using mul_le_one' (hx i m) (hy m l)

end Hermite

theorem heckeT_block (e : r + s = n) {R₁ : ℕ → Finset (G k r)} {R₂ : ℕ → Finset (G k s)}
    {C : G k r → Finset (Fin r → Adele k)} (h₁ : ∀ i, IsReps v i (R₁ i)) (h₂ : ∀ i, IsReps v i (R₂ i))
    (hC : ∀ i, ∀ a ∈ R₁ i, IsResidues v a (C a)) {F : G k n → ℂ} (hF : Fixed (congruence n {v} 0) F) (j : ℕ) (g) :
    heckeT v j F g = (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)))⁻¹ * ∑ i ∈ Finset.range (j + 1), ∑ a₁ ∈ R₁ i, ∑ a₂ ∈ R₂ (j - i),
      ∑ c ∈ Fintype.piFinset fun _ : Fin s => C a₁, F (g * (block e a₁ (.of c) a₂)⁻¹) := by
  suffices Lists v j ((Finset.range (j + 1)).sigma fun i => (R₁ i).sigma fun a => (R₂ (j - i)).sigma fun _ =>
      Fintype.piFinset fun _ : Fin s => C a) fun p => block e p.2.1 (.of p.2.2.2) p.2.2.1 by
    rw [this.heckeT_eq hF]; simp only [Finset.sum_sigma]
  replace h₁ := fun i => isReps_iff.1 (h₁ i)
  replace h₂ := fun i => isReps_iff.1 (h₂ i)
  constructor <;> simp only [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_range]
  · rintro ⟨i, a₁, a₂, c⟩ ⟨hi, m₁, m₂, hc⟩
    dsimp only at *
    have := block_mem e (x := .of c) ((h₁ _).mem _ m₁) ((h₂ _).mem _ m₂) fun l => (hC i a₁ m₁).mem _ (hc l)
    rwa [show i + (j - i) = j by omega] at this
  · rintro ⟨i, a₁, a₂, c⟩ ⟨hi, m₁, m₂, hc⟩ ⟨i', b₁, b₂, c'⟩ ⟨hi', n₁, n₂, hc'⟩ h
    dsimp only at *
    rw [block_div] at h
    obtain ⟨i₁, ix, i₂⟩ := (block_int e).1 (mem_cong.1 h).2.1
    have := order_le ((h₁ _).mem _ m₁).2 ((h₁ _).mem _ n₁).2 i₁
    have := order_le ((h₂ _).mem _ m₂).2 ((h₂ _).mem _ n₂).2 i₂
    obtain rfl : i = i' := by omega
    obtain rfl := (h₁ _).inj _ m₁ _ n₁ (div_mem_cong ((h₁ _).mem _ m₁) ((h₁ _).mem _ n₁) i₁)
    obtain rfl := (h₂ _).inj _ m₂ _ n₂ (div_mem_cong ((h₂ _).mem _ m₂) ((h₂ _).mem _ n₂) i₂)
    rw [mul_inv_cancel, Units.val_one, Matrix.one_mul, Matrix.one_mul] at ix
    obtain rfl : c = c' := funext fun l =>
      ((hC i a₁ m₁).unique (c l) fun m => ((hC i a₁ m₁).mem _ (hc l) m).2.2).unique ⟨hc l, by simp [Divides]⟩ ⟨hc' l, ix l⟩
    rfl
  · intro a ha
    obtain ⟨i, hi, a₁, o₁, a₂, o₂, x, hx, mem, h⟩ := exists_block_cong e a ha
    obtain ⟨b₁, n₁, e₁⟩ := (h₁ _).surj _ o₁
    obtain ⟨b₂, n₂, e₂⟩ := (h₂ _).surj _ o₂
    choose c hc int using fun l =>
      ((hC i b₁ n₁).unique (((b₂ * a₂⁻¹).1 * x) l) (mul_int (mem_cong.1 (cong_symm e₂)).2.1 hx l)).exists
    have := block_mem e (x := .of c) ((h₁ _).mem _ n₁) ((h₂ _).mem _ n₂) fun l => (hC i b₁ n₁).mem _ (hc l)
    rw [show i + (j - i) = j by omega] at this
    refine ⟨⟨i, b₁, b₂, c⟩, ⟨Nat.lt_succ_of_le hi, n₁, n₂, hc⟩, cong_trans h (div_mem_cong mem this ?_)⟩
    rw [block_div, block_int]
    exact ⟨(mem_cong.1 e₁).2.1, mul_int (mem_cong.1 e₂).2.1 int, (mem_cong.1 e₂).2.1⟩

end AutomorphicGLn.Family
