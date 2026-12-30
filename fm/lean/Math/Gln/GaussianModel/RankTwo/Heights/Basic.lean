import Gln.GaussianModel.RankTwo.Heights.Defs
import Gln.GaussianModel.MaassForms.Variety.Hull.Minimiser

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Lin.Sub

variable {Ω E : Lin} [Tensor Ω] {ι κ α : Type} [Finite ι] [Finite κ] {β : Type*} {i : Fin 2} {H H' Λ ε ε' : ℝ} {T : Set Site}

theorem inf_inf_sup {N A N' A' : Ω.Sub Unit} (n : On T N) (a : On T A) (n' : On Tᶜ N') (a' : On Tᶜ A') :
    N ⊓ N' ⊓ (A ⊔ A') = N ⊓ A ⊓ N' ⊔ N ⊓ (N' ⊓ A') := by
  refine (eq_of_le_of_rk_le (by simp only [sup_le_iff, le_inf_iff]; (repeat' constructor) <;> order) ?_).symm
  have e := excess_inf_sup_of_on_compl₂ n a n' a'
  have m := rk_sup_add_inf (N ⊓ A ⊓ N') (N ⊓ (N' ⊓ A'))
  rw [show N ⊓ A ⊓ N' ⊓ (N ⊓ (N' ⊓ A')) = N ⊓ A ⊓ (N' ⊓ A') by order, Indep.rk_inf (R := N ⊓ A) (by sites), Indep.rk_inf (R := N ⊓ A) (by sites),
    Indep.rk_inf (Q := N' ⊓ A') (by sites)] at m
  simp only [excess_eq_rank_sub_rank_inf₂, (On.indep_compl n n').rk_inf] at e
  linarith

theorem _root_.RankTwoForms.Member.sizeIn_pos (m : Member) (i) : 0 < m.sizeIn i := mul_pos (m.pos i) (by linarith [m.skew_nonneg])

theorem _root_.RankTwoForms.Member.scale_le_sizeIn (m : Member) (i) : m.scale i ≤ m.sizeIn i := le_mul_of_one_le_right (m.pos i).le (by linarith [m.skew_nonneg])

theorem _root_.RankTwoForms.Member.sizeIn_mul_le (m u : Member) (i) : (m * u).sizeIn i ≤ m.sizeIn i * u.sizeIn i := by
  have : (m * u).skew ≤ m.skew + u.skew := by
    simp only [Member.skew, Member.mul_scale, mul_div_mul_comm]
    rw [Real.log_mul (div_pos (m.pos 0) (m.pos 1)).ne' (div_pos (u.pos 0) (u.pos 1)).ne']; exact abs_add_le ..
  rw [Member.sizeIn, Member.sizeIn, Member.sizeIn, mul_mul_mul_comm, ← Member.mul_scale]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg m.skew_nonneg u.skew_nonneg]) ((m * u).pos i).le

variable [Complete Ω] [Tensor E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)

@[simp] theorem prod_zero : prod S j 0 = 1 := rfl
@[simp] theorem prod_cons (m s) : prod S j (m ::ₘ s) = sys ⊤ (fn S j (S.member m)) * prod S j s := by simp [prod]
@[simp] theorem prod_add (s t) : prod S j (s + t) = prod S j s * prod S j t := by simp [prod]
@[simp] theorem prod_replicate (n m) : prod S j (.replicate n m) = sys ⊤ (fn S j (S.member m)) ^ n := by simp [prod]
@[simp] theorem prod_nsmul (n : ℕ) (s) : prod S j (n • s) = prod S j s ^ n := by simp [prod, Multiset.map_nsmul, Multiset.prod_nsmul]

variable [Complete E] [IsRich E]

theorem surface_const : (surface S j).const = (Fun.const E).range := (S.surf.map j).const_eq

@[simp] theorem const_mem (X : E.Sub ι) : (surface S j).const (Fun.const E X) := surface_const S j ▸ ⟨X, trivial, rfl⟩

@[simp] theorem const_mem_field (X : E.Sub ι) : (surface S j).field (Fun.const E X) := (surface S j).le (const_mem S j X)

variable {S j} {𝒮 : Sizes S j}

namespace Sizes

namespace Sized
variable {X X' A : (Fun E).Sub ι} {Y : (Fun E).Sub κ} {N : E.Sub ι}

protected theorem top : 𝒮.Sized i 0 (⊤ : (Fun E).Sub ι) := by simpa using 𝒮.of_neutral (𝒮.neutral.top (ι := ι)) i
protected theorem bot : 𝒮.Sized i 0 (⊥ : (Fun E).Sub ι) := by simpa using 𝒮.of_neutral (𝒮.neutral.toClass.bot (ι := ι)) i

section
variable (h : 𝒮.Sized i H X)
include h

protected theorem field : (surface S j).field X := 𝒮.field h
protected theorem nonneg : 0 ≤ H := 𝒮.nonneg h
protected theorem mono (l : H ≤ H') : 𝒮.Sized i H' X := 𝒮.mono h l
protected theorem inf (k : 𝒮.Sized i H' X') : 𝒮.Sized i (H + H') (X ⊓ X') := 𝒮.inf h k
protected theorem map (f : Mat ι κ) : 𝒮.Sized i H (X.map f) := 𝒮.map h f
protected theorem comap (f : Mat κ ι) : 𝒮.Sized i H (X.comap f) := 𝒮.comap h f
protected theorem perm (g) : 𝒮.Sized i H (GaussianFoundations.perm g X) := 𝒮.perm h g
protected theorem reindex (e : ι ≃ κ) : 𝒮.Sized i H (X.reindex e) := h.comap _
protected theorem prod (k : 𝒮.Sized i H' Y) : 𝒮.Sized i (H + H') (X.prod Y) := (h.comap _).inf (k.comap _)
protected theorem sup (k : 𝒮.Sized i H' X') : 𝒮.Sized i (H + H') (X ⊔ X') := by rw [Lin.Sub.sup_eq_map]; exact (h.prod k).map _
protected theorem relImage {R : (Fun E).Sub (ι ⊕ κ)} (k : 𝒮.Sized i H' R) : 𝒮.Sized i (H + H') (R.relImage X) := ((h.comap _).inf k).map _
protected theorem relPreimage {R : (Fun E).Sub (κ ⊕ ι)} (k : 𝒮.Sized i H' R) : 𝒮.Sized i (H + H') (R.relPreimage X) := ((h.comap _).inf k).map _
theorem neutral_inf (n : 𝒮.neutral N) : 𝒮.Sized i H (Fun.const E N ⊓ X) := ((𝒮.of_neutral n i).inf h).mono (zero_add _).le
theorem sup_neutral (n : 𝒮.neutral N) : 𝒮.Sized i H (X ⊔ Fun.const E N) := (h.sup (𝒮.of_neutral n i)).mono (add_zero _).le

end

protected theorem relSymm {R : (Fun E).Sub (ι ⊕ κ)} (h : 𝒮.Sized i H R) : 𝒮.Sized i H R.relSymm := h.comap _

protected theorem relComp {μ : Type} [Finite μ] {R : (Fun E).Sub (κ ⊕ μ)} {R' : (Fun E).Sub (ι ⊕ κ)} (h : 𝒮.Sized i H R) (k : 𝒮.Sized i H' R') :
    𝒮.Sized i (H + H') (R.relComp R') := by rw [add_comm]; exact ((k.comap _).inf (h.relSymm.comap _)).map _

@[simp] theorem perm_iff {g} : 𝒮.Sized i H (GaussianFoundations.perm g X) ↔ 𝒮.Sized i H X := ⟨fun h => by simpa using h.perm g⁻¹, (·.perm g)⟩

protected theorem finsetInf {s : Finset β} {X : β → (Fun E).Sub ι} {H : β → ℝ} (h : ∀ a ∈ s, 𝒮.Sized i (H a) (X a)) : 𝒮.Sized i (∑ a ∈ s, H a) (s.inf X) := by
  induction s using Finset.cons_induction with
  | empty => exact .top
  | cons a s _ k => rw [Finset.forall_mem_cons] at h; rw [Finset.sum_cons, Finset.inf_cons]; exact h.1.inf (k h.2)

protected theorem finsetSup {s : Finset β} {X : β → (Fun E).Sub ι} {H : β → ℝ} (h : ∀ a ∈ s, 𝒮.Sized i (H a) (X a)) : 𝒮.Sized i (∑ a ∈ s, H a) (s.sup X) := by
  induction s using Finset.cons_induction with
  | empty => exact .bot
  | cons a s _ k => rw [Finset.forall_mem_cons] at h; rw [Finset.sum_cons, Finset.sup_cons]; exact h.1.sup (k h.2)

protected theorem inter [Fintype α] {X : α → (Fun E).Sub ι} {H : α → ℝ} (h : ∀ a, 𝒮.Sized i (H a) (X a)) : 𝒮.Sized i (∑ a, H a) (inter X) := by
  unfold inter; convert Sized.finsetInf (s := .univ) fun a _ => h a

protected theorem pi [Fintype α] {X : α → (Fun E).Sub ι} {H : α → ℝ} (h : ∀ a, 𝒮.Sized i (H a) (X a)) : 𝒮.Sized i (∑ a, H a) (.pi X) :=
  .inter fun a => (h a).comap _

protected theorem sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, (Fun E).Sub (ι a)} {H : α → ℝ} (h : ∀ a, 𝒮.Sized i (H a) (X a)) :
    𝒮.Sized i (∑ a, H a) (.sigma X) := .inter fun a => (h a).comap _

theorem inter_const {X : κ → (Fun E).Sub ι} (h : ∀ a, 𝒮.Sized i H (X a)) : 𝒮.Sized i (Nat.card κ * H) (inter X) := by
  cases nonempty_fintype κ; simpa using Sized.inter h

protected theorem left (h : 𝒮.Sized i H X) (κ) [Finite κ] : 𝒮.Sized i (Nat.card κ * H) (X.left κ) := inter_const fun _ => h.comap _
protected theorem right (h : 𝒮.Sized i H X) (κ) [Finite κ] : 𝒮.Sized i (Nat.card κ * H) (X.right κ) := inter_const fun _ => h.comap _
protected theorem pow {X : (Fun E).Sub Unit} (h : 𝒮.Sized i H X) (κ) [Finite κ] : 𝒮.Sized i (Nat.card κ * H) (X.pow κ) := inter_const fun _ => h.comap _

theorem tens_neutral {M : E.Sub κ} (h : 𝒮.Sized i H X) (n : 𝒮.neutral M) (x : On T X) (m : On Tᶜ M) : 𝒮.Sized i (rk M * H) (X.tens (Fun.const E M)) := by
  simpa using 𝒮.mul 𝒮.neutral.top n (by simp) bot_le (Class.top _) x m (Class.bot _) h .bot

theorem inf_pow_neutral {M : E.Sub Unit} (h : 𝒮.Sized i H X) (n : 𝒮.neutral M) (x : On T X) (m : On Tᶜ M) : 𝒮.Sized i (rk M * H) (X ⊓ (Fun.const E M).pow ι) :=
  tens_unit X _ ▸ (h.tens_neutral n x m).reindex _

theorem mul_pow {N' : E.Sub Unit} {A'} (h : 𝒮.Sized i H A) (k : 𝒮.Sized i H' A') (n : 𝒮.neutral N) (n' : 𝒮.neutral N') (l : A ≤ Fun.const E N)
    (l' : A' ≤ Fun.const E N') (o : On T N) (a : On T A) (o' : On Tᶜ N') (a' : On Tᶜ A') :
    𝒮.Sized i ((rk N' - rk A') * H + (rk N - rk A) * H') (A ⊓ (Fun.const E N').pow ι ⊔ Fun.const E N ⊓ A'.pow ι) := by
  simpa only [reindex_sup, tens_unit] using (𝒮.mul n n' l l' o a o' a' h k).reindex (.prodPUnit ι)

theorem sup_pow {Z : (Fun E).Sub Unit} (h : 𝒮.Sized i H X) (k : 𝒮.Sized i H' Z) (x : On T X) (z : On Tᶜ Z) :
    𝒮.Sized i ((1 - rk Z) * H + (Nat.card ι - rk X) * H') (X ⊔ Z.pow ι) := by
  simpa using h.mul_pow k 𝒮.neutral.top 𝒮.neutral.top (by simp) (by simp) (Class.top _) x (Class.top _) z

end Sized

theorem exists_minimiser_near {H : Fin 2 → ℝ} {N : E.Sub ι} {A q} (n : 𝒮.neutral N) (h : ∀ i, 𝒮.Sized i (H i) (Fun.const E N ⊓ A)) (p : 0 < Λ) (q0 : 0 < q) (q1 : q ≤ 1) :
    ∃ Λ' ∈ Set.Icc Λ ((1 + q) * Λ), ∃ J ≤ N, IsMinimiser (surface S j).const Λ' (Fun.const E N) A (Fun.const E J) ∧
      (∀ T, On T N → On T A → On T J) ∧ ∀ i, 𝒮.Sized i (9 * Λ * H i / q) (Fun.const E J) := by
  obtain ⟨Λ', m, s⟩ := 𝒮.minimiser_near n inf_le_left h p q0 q1
  have z := p.le.trans m.1
  have k := isMinimiser (const_mem S j N) z (Fun.const E N ⊓ A)
  obtain ⟨J, -, e⟩ := (surface_const S j).le k.mem
  replace e : Fun.const E J = _ := e
  rw [← e] at k s
  refine ⟨Λ', m, J, by simpa using k.le, ⟨z, k.source, k.mem, k.le, ?_⟩, fun T o a => ?_, s⟩
  · rw [← unnormalisedHull_inf_kernel k.source z, k.eq, excess_eq_rank_sub_rank_inf₂ _ (_ ⊓ A), ← inf_assoc, inf_eq_left.2 k.le, ← excess_eq_rank_sub_rank_inf₂]
  · have o : On T (Fun.const E N) := by simpa
    simpa [← e] using on_minimiser (k := (surface S j).const) z o (Class.inf _ o a)

theorem exists_minimiser {H : Fin 2 → ℝ} {N : E.Sub ι} {A} (n : 𝒮.neutral N) (h : ∀ i, 𝒮.Sized i (H i) (Fun.const E N ⊓ A)) (p : 0 < Λ) :
    ∃ Λ' ∈ Set.Icc Λ (2 * Λ), ∃ J ≤ N, IsMinimiser (surface S j).const Λ' (Fun.const E N) A (Fun.const E J) ∧
      (∀ T, On T N → On T A → On T J) ∧ ∀ i, 𝒮.Sized i (9 * Λ * H i) (Fun.const E J) := by
  simpa only [one_add_one_eq_two, div_one] using exists_minimiser_near n h p one_pos le_rfl

variable (𝒮) in
theorem neutral_isRich : 𝒮.neutral.Rich := ⟨𝒮.packings, 𝒮.swaps.mono le_rfl le_top⟩

variable (𝒮) in
theorem const_compatibility (X : E.Sub ι) : old 𝒮.neutral X := le_baseConstants_of_swaps 𝒮.swaps trivial

variable (𝒮) in
theorem surface_field_le_neutral_image : (surface S j).field ≤ old (𝒮.neutral.image (Fun.const E)) :=
  (le_baseConstants_of_swaps (surface S j).swaps).trans (auxiliary_comparison ((surface_const S j).trans_le (le_baseConstants_of_swaps (𝒮.swaps.image _))))

namespace BothSizesLeCost
variable {X X' N : E.Sub ι} {Y : E.Sub κ}

protected theorem neutral (n : 𝒮.neutral X) : 𝒮.BothSizesLeCost 0 X := 𝒮.of_neutral n

section
variable (h : 𝒮.BothSizesLeCost H X)
include h

protected theorem nonneg : 0 ≤ H := (h 0).nonneg
protected theorem mono (l : H ≤ H') : 𝒮.BothSizesLeCost H' X := fun i => (h i).mono l
protected theorem inf (k : 𝒮.BothSizesLeCost H' X') : 𝒮.BothSizesLeCost (H + H') (X ⊓ X') := fun i => by simpa using (h i).inf (k i)
protected theorem sup (k : 𝒮.BothSizesLeCost H' X') : 𝒮.BothSizesLeCost (H + H') (X ⊔ X') := fun i => by simpa using (h i).sup (k i)
protected theorem map (f : Mat ι κ) : 𝒮.BothSizesLeCost H (X.map f) := fun i => by simpa using (h i).map f
protected theorem comap (f : Mat κ ι) : 𝒮.BothSizesLeCost H (X.comap f) := fun i => by simpa using (h i).comap f
protected theorem perm (g) : 𝒮.BothSizesLeCost H (GaussianFoundations.perm g X) := fun i => by simpa using h i
protected theorem reindex (e : ι ≃ κ) : 𝒮.BothSizesLeCost H (X.reindex e) := h.comap _
protected theorem prod (k : 𝒮.BothSizesLeCost H' Y) : 𝒮.BothSizesLeCost (H + H') (X.prod Y) := (h.comap _).inf (k.comap _)
protected theorem relImage {R : E.Sub (ι ⊕ κ)} (k : 𝒮.BothSizesLeCost H' R) : 𝒮.BothSizesLeCost (H + H') (R.relImage X) := ((h.comap _).inf k).map _
protected theorem relPreimage {R : E.Sub (κ ⊕ ι)} (k : 𝒮.BothSizesLeCost H' R) : 𝒮.BothSizesLeCost (H + H') (R.relPreimage X) := ((h.comap _).inf k).map _
protected theorem left (κ) [Finite κ] : 𝒮.BothSizesLeCost (Nat.card κ * H) (X.left κ) := fun i => by simpa using (h i).left κ
protected theorem right (κ) [Finite κ] : 𝒮.BothSizesLeCost (Nat.card κ * H) (X.right κ) := fun i => by simpa using (h i).right κ

theorem tens_neutral (n : 𝒮.neutral Y) (x : On T X) (y : On Tᶜ Y) : 𝒮.BothSizesLeCost (rk Y * H) (X.tens Y) := fun i => by
  simpa [tens] using (h i).tens_neutral n (by simpa) y

theorem inf_pow_neutral {M : E.Sub Unit} (n : 𝒮.neutral M) (x : On T X) (m : On Tᶜ M) : 𝒮.BothSizesLeCost (rk M * H) (X ⊓ M.pow ι) :=
  tens_unit X _ ▸ (h.tens_neutral n x m).reindex _

theorem sup_pow {Z : E.Sub Unit} (k : 𝒮.BothSizesLeCost H' Z) (x : On T X) (z : On Tᶜ Z) : 𝒮.BothSizesLeCost ((1 - rk Z) * H + (Nat.card ι - rk X) * H') (X ⊔ Z.pow ι) := fun i => by
  simpa using (h i).sup_pow (T := T) (k i) (by simpa) (by simpa)

end

protected theorem relSymm {R : E.Sub (ι ⊕ κ)} (h : 𝒮.BothSizesLeCost H R) : 𝒮.BothSizesLeCost H R.relSymm := h.comap _

protected theorem relComp {μ : Type} [Finite μ] {R : E.Sub (κ ⊕ μ)} {R' : E.Sub (ι ⊕ κ)} (h : 𝒮.BothSizesLeCost H R) (k : 𝒮.BothSizesLeCost H' R') :
    𝒮.BothSizesLeCost (H + H') (R.relComp R') := by rw [add_comm]; exact ((k.comap _).inf (h.relSymm.comap _)).map _

protected theorem pow {X : E.Sub Unit} (h : 𝒮.BothSizesLeCost H X) (κ) [Finite κ] : 𝒮.BothSizesLeCost (Nat.card κ * H) (X.pow κ) := fun i => by simpa using (h i).pow κ

protected theorem pi [Fintype α] {X : α → E.Sub ι} {H : α → ℝ} (h : ∀ a, 𝒮.BothSizesLeCost (H a) (X a)) : 𝒮.BothSizesLeCost (∑ a, H a) (.pi X) := fun i => by
  rw [Lax.map_pi]; exact .pi (h · i)

protected theorem finsetInf {s : Finset β} {X : β → E.Sub ι} {H : β → ℝ} (h : ∀ a ∈ s, 𝒮.BothSizesLeCost (H a) (X a)) : 𝒮.BothSizesLeCost (∑ a ∈ s, H a) (s.inf X) := fun i => by
  simpa [Function.comp_def] using Sized.finsetInf (h · · i)

protected theorem finsetSup {s : Finset β} {X : β → E.Sub ι} {H : β → ℝ} (h : ∀ a ∈ s, 𝒮.BothSizesLeCost (H a) (X a)) : 𝒮.BothSizesLeCost (∑ a ∈ s, H a) (s.sup X) := fun i => by
  simpa [Function.comp_def] using Sized.finsetSup (h · · i)

end BothSizesLeCost

variable {X Y : Sys (Fun E)} {N M : E.Sub Unit} {A : (Fun E).Sub Unit}

theorem hasSize_sys : 𝒮.HasSize i H (sys (Fun.const E N) A) ↔
    𝒮.neutral N ∧ (surface S j).field A ∧ 0 < exc (Fun.const E N) A ∧ 𝒮.Sized i (H * exc (Fun.const E N) A) (Fun.const E N ⊓ A) := by
  obtain ⟨g, n, a⟩ := Sys.exists_perm (Fun.const E N) A
  refine (show _ ↔ _ ∧ _ from ⟨fun h : 𝒮.HasSize i H _ => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩).trans ?_
  rw [n, a, ← Hom.map_inf, Sized.perm_iff]
  simp [and_assoc]

namespace HasSize

theorem isOver (h : 𝒮.HasSize i H X) : X.Over (surface S j).const (surface S j).field :=
  ⟨let ⟨_, _, e⟩ := h.over.1; e ▸ const_mem S j _, h.over.2, h.over.3⟩

theorem exists_source {N} (h : 𝒮.HasSize i H (sys N A)) : ∃ M, Fun.const E M = N := let ⟨M, _, e⟩ := (Sys.over_sys.1 h.over).1; ⟨M, e⟩

theorem exists_off (h : 𝒮.HasSize i H X) (c : T.Countable) :
    ∃ (N A : _) (U : Set Site), U.Countable ∧ Disjoint T U ∧ On U N ∧ On U A ∧ sys (Fun.const E N) A = X := by
  obtain ⟨N, A, U, u, d, n, a, rfl⟩ := X.exists_off c
  obtain ⟨N, rfl⟩ := h.exists_source
  exact ⟨N, A, U, u, d, by simpa using n, a, rfl⟩

protected theorem nonneg (h : 𝒮.HasSize i H X) : 0 ≤ H := nonneg_of_mul_nonneg_left h.sized.nonneg h.over.pos

protected theorem mono (h : 𝒮.HasSize i H X) (l : H ≤ H') : 𝒮.HasSize i H' X := ⟨h.over, h.sized.mono (mul_le_mul_of_nonneg_right l X.rank_nonneg)⟩

theorem const (n : 𝒮.neutral N) (p : 0 < rk N) : 𝒮.HasSize i 0 (sys (Fun.const E N) ⊥) := hasSize_sys.2 ⟨n, Class.bot _, by simpa, by simpa using Sized.bot⟩

protected theorem one : 𝒮.HasSize i 0 1 := by simpa [Sys.one_def] using const (i := i) 𝒮.neutral.top (by simp)

protected theorem mul (h : 𝒮.HasSize i H X) (k : 𝒮.HasSize i H' Y) : 𝒮.HasSize i (H + H') (X * Y) := by
  obtain ⟨N, A, N', A', T, -, n, a, n', a', rfl, rfl⟩ := X.exists_pair Y
  obtain ⟨⟨N, rfl⟩, N', rfl⟩ := And.intro h.exists_source k.exists_source
  obtain ⟨⟨c, f, p, s⟩, c', f', p', s'⟩ := And.intro (hasSize_sys.1 h) (hasSize_sys.1 k)
  have e : Fun.const E (N ⊓ N') = Fun.const E N ⊓ Fun.const E N' := by simp
  rw [sys_mul n a n' a', ← e, hasSize_sys, e, excess_inf_sup_of_on_compl₂ n a n' a', inf_inf_sup n a n' a']
  refine ⟨𝒮.neutral.inf c c', Class.sup _ f f', mul_pos p p', ?_⟩
  have := s.mul_pow s' c c' inf_le_left inf_le_left (by simpa using n) (Class.inf _ n a) (by simpa using n') (Class.inf _ n' a')
  rw [pow_unit, pow_unit] at this
  exact this.mono (le_of_eq (by simp [excess_eq_rank_sub_rank_inf₂]; ring))

protected theorem pow (h : 𝒮.HasSize i H X) : ∀ n : ℕ, 𝒮.HasSize i (n * H) (X ^ n)
  | 0 => by simpa using .one
  | n + 1 => by simpa [add_mul, pow_succ] using (h.pow n).mul h

theorem multiset {s : Multiset β} {X : β → Sys (Fun E)} {H : β → ℝ} (h : ∀ a ∈ s, 𝒮.HasSize i (H a) (X a)) : 𝒮.HasSize i (s.map H).sum (s.map X).prod := by
  induction s using Multiset.induction with
  | empty => exact .one
  | cons a s k => rw [Multiset.forall_mem_cons] at h; simpa using h.1.mul (k h.2)

protected theorem prod {s : Finset β} {X : β → Sys (Fun E)} {H : β → ℝ} (h : ∀ a ∈ s, 𝒮.HasSize i (H a) (X a)) : 𝒮.HasSize i (∑ a ∈ s, H a) (∏ a ∈ s, X a) := multiset h

theorem sub (h : 𝒮.HasSize i H (sys (Fun.const E N) A)) (m : 𝒮.neutral M) (l : M ≤ N) (p : 0 < exc (Fun.const E M) A)
    (k : H * exc (Fun.const E N) A ≤ H' * exc (Fun.const E M) A) : 𝒮.HasSize i H' (sys (Fun.const E M) A) := by
  obtain ⟨-, f, -, s⟩ := hasSize_sys.1 h
  have := (s.neutral_inf m).mono k
  rw [← inf_assoc, inf_eq_left.2 (by simpa : Fun.const E M ≤ _)] at this
  exact hasSize_sys.2 ⟨m, f, p, this⟩

theorem of_sized (h : 𝒮.Sized i ((1 - rk A) * H) A) (p : rk A < 1) : 𝒮.HasSize i H (sys ⊤ A) := by
  simpa using (hasSize_sys (N := ⊤) (H := H)).2 ⟨𝒮.neutral.top, h.field, by simpa [exc], by simpa [exc, mul_comm] using h⟩

end HasSize

variable (𝒮)

theorem member_weight : ∃ C, ∀ i (m : Member), 𝒮.Sized i (C * (m.size * Lattices.size m.g)) (fn S j (S.member m)) := by
  obtain ⟨C, p, h⟩ := 𝒮.members
  refine ⟨C, fun i m => (h i m).mono ?_⟩
  have := m.skew_nonneg; have := Lattices.size_pos m.g
  rw [mul_right_comm, mul_assoc, Member.size, Member.sizeIn]; gcongr
  fin_cases i <;> simp [(m.pos _).le]

theorem exists_hasSize_prod (t : Finset Lattices.G) :
    ∃ C ≥ 1, ∀ i (s : Multiset Member), (∀ m ∈ s, m.g ∈ t) → 𝒮.HasSize i (C * (s.map (·.sizeIn i)).sum) (prod S j s) := by
  choose C h using 𝒮.member
  obtain ⟨D, o, d⟩ := ((eventually_ge_atTop 1).and (t.eventually_all.2 fun g _ => eventually_ge_atTop (2 * C g))).exists
  refine ⟨D, o, fun i s k => ?_⟩
  rw [← Multiset.sum_map_mul_left]
  refine .multiset fun m a => .of_sized ((h _ i m rfl).mono ?_) (by norm_num)
  norm_num; nlinarith [d _ (k m a), m.sizeIn_pos i]

variable {y y' z z' : ℝ}

theorem isBaseAt_mono {V : Variety (Fun E) (Fin 2)} {t t' O κ} (h : V.IsBaseAt t y z ε O κ) (s : t' ⊆ t) (l : y' ≤ y := by rfl) : V.IsBaseAt t' y' z ε O κ :=
  { h with lower x a := h.lower x fun i => ⟨(a i).1, (a i).2.trans l⟩, upper m := h.upper (s m) }

theorem eventually_iff_isBaseAt_hasSize {p : Sys (Fun E) × ℝ → Prop} : (∀ᶠ x in 𝒮.late y z ε, p x) ↔
    ∃ t, ∀ O κ, (surface S j).IsBaseAt t y z ε O κ → (∀ i, 𝒮.HasSize i z O) → p (O, κ) := by
  classical
  rw [late, (hasBasis_iInf_principal _).eventually_iff]
  · simp [-Fin.forall_fin_two]
  · exact fun s t => ⟨s ∪ t, fun _ => .imp_left (isBaseAt_mono · Finset.subset_union_left), fun _ => .imp_left (isBaseAt_mono · Finset.subset_union_right)⟩

theorem eventually_isBaseAt (t) : ∀ᶠ x in 𝒮.late y z ε, (surface S j).IsBaseAt t y z ε x.1 x.2 := 𝒮.eventually_iff_isBaseAt_hasSize.2 ⟨t, fun _ _ h _ => h⟩

theorem eventually_hasSize : ∀ᶠ x in 𝒮.late y z ε, ∀ i, 𝒮.HasSize i z x.1 := 𝒮.eventually_iff_isBaseAt_hasSize.2 ⟨∅, fun _ _ _ => id⟩

theorem antitone_first_parameter (l : y' ≤ y) : 𝒮.late y z ε ≤ 𝒮.late y' z ε := iInf_mono fun _ => principal_mono.2 fun _ => .imp_left (isBaseAt_mono · subset_rfl l)

end Sizes
end RankTwoForms.Heights
