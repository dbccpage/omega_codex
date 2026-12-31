import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Matrices
import Mathlib.RingTheory.Idempotents

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations Maass Planes Filter Topology Matrix Function Finset
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} [RingClosed R] {L L' : Lin} {κ : Type} [Finite κ]
  {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} {𝒥 : Acts (Q.mul Q') R L} {w w' : τ → ℕ → ℕ → Qbar} {ϖ : L.Map Unit Unit}

variable (Q R) in
def IsDiag (w : τ → ℕ → ℕ → Qbar) : Prop := ∀ (c : ℕ) (u v : τ → ℕ), (∀ᶠ i in τ.𝒰, u i ≤ c * Q i) → R fun i => w i (u i) (v i)

theorem isDiag_ite (p : τ → ℕ → ℕ → Prop) [∀ i u v, Decidable (p i u v)] : IsDiag Q R fun i u v => if p i u v then 1 else 0 :=
  fun _ _ _ _ => zero_one _

omit [RingClosed R] in
theorem IsWeight.diag {w} (h : IsWeight R w) : IsDiag Q R fun i _ => w i := fun _ _ v _ => h v

theorem IsDiag.mul (h : IsDiag Q R w) (h' : IsDiag Q R w') : IsDiag Q R fun i u v => w i u v * w' i u v :=
  fun c u v l => RingClosed.mul (h c u v l) (h' c u v l)

omit [RingClosed R] in
theorem IsDiag.shear (h : IsDiag Q R w) : IsDiag Q R fun i u v => w i u (u + v) := fun c u _ => h c u _

theorem IsDiag.entries (h : IsDiag Q R w) {c : ℕ} : Entries R fun i => diagonal fun p : Fin (c * Q i) × Fin (Q' i) => w i p.1 p.2 :=
  entries_diagonal (w := fun i p => w i p.1 p.2) (fun _ => Prod.map Fin.val Fin.val) fun _ m => h c _ _ (m.mono fun _ ⟨p, e⟩ => e ▸ p.1.2.le)

theorem diag_mul (h : IsDiag Q R w) (h' : IsDiag Q R w') : diag κ 𝒥 w * diag κ 𝒥 w' = diag κ 𝒥 fun i u v => w i u v * w' i u v :=
  (𝒥.op_comp _ _ _ h.entries h'.entries).trans (by simp [diag])

theorem diag_mul_shear (h : IsDiag Q R w) : diag κ 𝒥 w * shear κ 𝒥 = shear κ 𝒥 * diag κ 𝒥 fun i u v => w i u (u + v) := by
  refine (𝒥.op_comp _ _ _ h.entries (entries_ite _)).trans (.trans ?_ (𝒥.op_comp _ _ _ (entries_ite _) h.shear.entries).symm)
  refine congrArg _ (funext fun i => Matrix.ext fun u v => ?_)
  simp +contextual

theorem IsJoint.each_weight [Ranked L] (j : IsJoint 𝒜 ℬ 𝒥) {w} (h : IsWeight R w) : each κ (weight ℬ w) = diag κ 𝒥 fun i _ => w i := by
  have := j.op (.monomials Q κ) (.block Q') .one h.entries
  rw [op_monomials_one, one_mul, Acts.op_block] at this
  exact this.symm.trans (by simp only [← diagonal_one, diagonal_kronecker_diagonal, one_mul]; rfl)

theorem diag_eq_one [Ranked L] (r : Q'.Ratio Q 0) (p : τ → ℕ → ℕ → Prop) [∀ i u v, Decidable (p i u v)]
    (h : ∀ i, ∀ u < Nat.card κ * Q i, ∀ v, u + v < Q' i → p i u v) : (diag κ 𝒥 fun i u v => if p i u v then 1 else 0) = 1 := by
  refine eq_one_of_rk (by simp +contextual [diag_mul (isDiag_ite p) (isDiag_ite p)]) <| le_of_tendsto_of_tendsto'
    (f := fun i => Nat.card κ * (1 - Nat.card κ * (Q i / Q' i : ℝ))) (by simpa using ((r.const_mul _).const_sub 1).const_mul (Nat.card κ : ℝ))
    (ratio_indicator 𝒥 (plane Q Q' κ) fun i x => p i x.1 x.2) fun i => ?_
  have a := Fintype.card_le_of_injective (β := {x : Fin (Nat.card κ * Q i) × Fin (Q' i) // p i x.1 x.2})
    (fun x : Fin (Nat.card κ * Q i) × Fin (Q' i - Nat.card κ * Q i) => ⟨(x.1, x.2.castLE (Nat.sub_le ..)), h i _ x.1.2 x.2 (by omega)⟩)
    fun _ _ => by simp [Prod.ext_iff]
  have b : (Q' i : ℝ) ≤ (Q' i - Nat.card κ * Q i : ℕ) + Nat.card κ * Q i := mod_cast le_tsub_add
  have := Q.pos i; have := Q'.pos i
  dsimp only; grw [← a]; simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Width.mul_val]
  grw [← sub_le_iff_le_add.2 b]; apply le_of_eq; field_simp

section
variable [Ranked L] (r : Q'.Ratio Q 0)
include r

theorem inverseShear_mul_shear : inverseShear κ 𝒥 * shear κ 𝒥 = 1 := by
  refine (𝒥.op_comp _ _ _ (entries_ite _) (entries_ite _)).trans (.trans ?_ (diag_eq_one (𝒥 := 𝒥) r (fun i u v => u + v < Q' i) fun _ _ _ _ h => h))
  refine congrArg (𝒥.op _ _) (funext fun i => Matrix.ext fun u v => ?_)
  simp only [Matrix.mul_apply, of_apply, diagonal_apply]
  by_cases l : u.1.1 + u.2 < Q' i
  · rw [Fintype.sum_eq_single (u.1, ⟨_, l⟩) (by grind)]; grind
  · rw [Fintype.sum_eq_zero _ (by grind)]; simp [l]

theorem bijective_shear : Bijective (shear κ 𝒥) :=
  have i : Injective (shear κ 𝒥) := LeftInverse.injective (g := inverseShear κ 𝒥) fun x => by rw [← Lin.Map.mul_apply, inverseShear_mul_shear r, Lin.Map.one_apply]
  ⟨i, (Lin.Map.injective_iff_surjective _ rfl).1 i⟩

theorem shear_mul_inverseShear : shear κ 𝒥 * inverseShear κ 𝒥 = 1 :=
  (Lin.Map.isUnit_iff.2 (bijective_shear (𝒥 := 𝒥) r)).mul_left_inj.1 (by simp [mul_assoc, inverseShear_mul_shear r])

theorem sum_carry : ∑ j ∈ range (Nat.card κ + 1), carry κ 𝒥 j = 1 := by
  refine (𝒥.op_sum _ _ fun _ _ => entries_indicator _).symm.trans <| .trans ?_ <|
    diag_eq_one (𝒥 := 𝒥) r (fun i u v => (u + v % Q i) / Q i ∈ range (Nat.card κ + 1)) fun i u l v _ => ?_
  · refine congrArg _ (funext fun i => Matrix.ext fun u v => ?_)
    by_cases e : u = v <;> simp [Matrix.sum_apply, e]
  · have := v.mod_lt (Q.pos i); rw [mem_range, Nat.div_lt_iff_lt_mul (Q.pos i)]; linarith

end

theorem orthogonal_carry : OrthogonalIdempotents (carry κ 𝒥) := OrthogonalIdempotents.iff_mul_eq.2 fun j k => by
  rw [carry, carry, diag_mul (isDiag_ite _) (isDiag_ite _)]
  by_cases e : j = k; · simp +contextual [e]
  simp +contextual [e, Ne.symm e, diag]

theorem hasMap_carry {P : Class L} (h : ∀ {a}, Entries R a → P.HasMap (𝒥.act a)) (j) : P.HasMap (carry κ 𝒥 j) :=
  𝒥.hasMap_op _ _ fun _ _ => h ((entries_indicator _).part ..)

theorem hasMap_shear {P : Class L} (h : ∀ {a}, Entries R a → P.HasMap (𝒥.act a)) : P.HasMap (shear κ 𝒥) :=
  𝒥.hasMap_op _ _ fun _ _ => h ((entries_ite _).part ..)

section
omit [RingClosed R]
@[simp] theorem carry_map (φ : Hom L L') (j) : carry κ (𝒥.map φ) j = φ.onMap (carry κ 𝒥 j) := by simp [carry, diag, Acts.op, Acts.blocks]
@[simp] theorem shear_map (φ : Hom L L') : shear κ (𝒥.map φ) = φ.onMap (shear κ 𝒥) := by simp [shear, Acts.op, Acts.blocks]
@[simp] theorem inverseShear_map (φ : Hom L L') : inverseShear κ (𝒥.map φ) = φ.onMap (inverseShear κ 𝒥) := by simp [inverseShear, Acts.op, Acts.blocks]
end

theorem sum_mul_sum_orthogonal {A α : Type*} [Ring A] {e x : α → A} (h : OrthogonalIdempotents e) (c : ∀ j k, Commute (x j) (e k)) (y : α → A)
    (s : Finset α) : (∑ j ∈ s, e j * x j) * ∑ j ∈ s, e j * y j = ∑ j ∈ s, e j * (x j * y j) := by
  classical simp +contextual [sum_mul_sum, (c _ _).mul_mul_mul_comm, h.mul_eq]

variable [Ranked L] (r : Q'.Ratio Q 0) (c : ∀ j, Commute (each κ ϖ) (carry κ 𝒥 j))
include r c

theorem codilation_mul_dilation : codilation κ 𝒥 ϖ * dilation κ 𝒥 ϖ = each κ ϖ ^ Nat.card κ := by
  rw [codilation, dilation, mul_assoc, ← mul_assoc (inverseShear ..), inverseShear_mul_shear r, one_mul,
    sum_mul_sum_orthogonal orthogonal_carry fun _ k => (c k).pow_left _,
    sum_congr rfl fun j m => by rw [pow_sub_mul_pow _ (mem_range_succ_iff.1 m)], ← sum_mul, sum_carry r, one_mul]

theorem dilation_mul_codilation (s : Commute (each κ ϖ) (shear κ 𝒥)) : dilation κ 𝒥 ϖ * codilation κ 𝒥 ϖ = each κ ϖ ^ Nat.card κ := by
  rw [codilation, dilation, ← mul_assoc, mul_assoc (shear ..), sum_mul_sum_orthogonal orthogonal_carry fun _ k => (c k).pow_left _,
    sum_congr rfl fun j m => by rw [pow_mul_pow_sub _ (mem_range_succ_iff.1 m)], ← sum_mul, sum_carry r, one_mul, ← (s.pow_left _).eq,
    mul_assoc, shear_mul_inverseShear r, mul_one]

theorem bijective_dilation (b : Bijective ϖ) : Bijective (dilation κ 𝒥 ϖ) :=
  have i : Injective (dilation κ 𝒥 ϖ) := .of_comp (f := codilation κ 𝒥 ϖ)
    (Lin.Map.isUnit_iff.1 (codilation_mul_dilation r c ▸ (Lin.Map.isUnit_iff.2 (bijective_each (κ := κ) b)).pow (Nat.card κ))).1
  ⟨i, (Lin.Map.injective_iff_surjective _ rfl).1 i⟩

theorem dilation_mem {M : Submonoid (L.Map κ κ)} (h : ∀ j, carry κ 𝒥 j * each κ ϖ + (1 - carry κ 𝒥 j) ∈ M) :
    (shear κ 𝒥 ∈ M → dilation κ 𝒥 ϖ ∈ M) ∧ (inverseShear κ 𝒥 ∈ M → codilation κ 𝒥 ϖ ∈ M) := by
  let N : AddSubmonoid (ℕ → ℕ) := ⟨⟨{n | ∑ j ∈ range (Nat.card κ + 1), carry κ 𝒥 j * each κ ϖ ^ n j ∈ M}, fun a b => by
    have := M.mul_mem a b
    rw [sum_mul_sum_orthogonal orthogonal_carry fun _ k => (c k).pow_left _] at this; simpa [pow_add] using this⟩, by simp [sum_carry r]⟩
  have k (n : ℕ → ℕ) : n ∈ N := by
    refine (congrArg (· ∈ M) (sum_congr rfl fun j m => ?_)).mp <| N.sum_mem (t := range (Nat.card κ + 1)) fun j m =>
      N.nsmul_mem (x := Pi.single j 1) ((congrArg (· ∈ M) ?_).mp (h j)) (n j)
    · congr 2; simp [Pi.single_apply, -mem_range, m]
    · rw [← sum_carry (𝒥 := 𝒥) r, ← sum_erase_eq_sub m, ← add_sum_erase _ _ m]
      exact congrArg₂ _ (by simp) (sum_congr rfl (by simp +contextual))
  exact ⟨fun s => mul_mem s (k _), mul_mem (k _)⟩

end RankTwoForms.Integers.Gauss
