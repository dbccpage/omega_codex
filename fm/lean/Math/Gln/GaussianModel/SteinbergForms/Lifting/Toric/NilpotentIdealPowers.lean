import Gln.GaussianModel.SteinbergForms.Lifting.Toric.RationalWeights
import Gln.GaussianModel.SteinbergForms.Lifting.Toric.GeneratedSubmodules

noncomputable section
namespace SteinbergForms.Lifting.Toric
open CategoryTheory Limits RamanujanBound Finset Degrees Exp Scheme Filter
open scoped NNRat

variable {C : LenCat ℚ} [CauchyComplete C]

theorem Steps.exists_chain {G : Type} [AddCancelCommMonoid G] {A : Forms G} (T : Steps A) (N : A.Mod C) :
    ∃ X : T.Chain N, (∀ a, len (X.Q 0 a) = 0) ∧ ∀ L, N.Kills (T.I 0 L) → ∀ a, Mono (X.π L a) := by
  choose Q π epi h using fun i a => exists_cokernel fun x : {x : G × G × A.B // x.1 + x.2.1 = a ∧ x.2.2 ∈ T.I 0 i x.2.1} => N.act x.1.1 a x.1.2.2
  have z {i a b d s} (e : b + d = a) (m : s ∈ T.I 0 i d) : N.act b a s ≫ π i a = 0 := (h i a _).1 ⟨_, Category.comp_id _⟩ ⟨(b, d, s), e, m⟩
  refine ⟨⟨Q, π, epi, fun a m => (h ..).2 ?_⟩, fun a => ?_, fun L k a => ?_⟩
  · rintro ⟨⟨b, c, t⟩, rfl, p⟩
    rw [← Category.assoc, ← N.act_mul (Forms.mem_hom (T.le m)) (Forms.mem_hom (T.le p))]; exact z (by abel) (T.mul_mem m p)
  · have : π 0 a = 0 := by simpa using z (add_zero a) (T.back le_rfl A.one_mem)
    rw [← rank_of_epi (π 0 a), this, rank_zero]
  · obtain ⟨u, e⟩ := (h L a (𝟙 _)).2 (by rintro ⟨⟨b, c, t⟩, rfl, p⟩; simpa using k b c t p); exact mono_of_mono_fac e

variable {n j : ℕ} {Y : Scheme n} {z : Fin n → Y.B} {w d : Weight} {s : Y.B}

variable (z w) in
inductive Power : ℕ → Weight → Y.B → Prop
  | sec {d : Weight} {s : Y.B} : s ∈ Y.sec d → Power 0 d s
  | gen (i : Fin n) : Power 1 w (z i)
  | mul {j k l : ℕ} {d e : Weight} {s t : Y.B} : Power j d s → Power k e t → l ≤ j + k → Power l (d + e) (s * t)
  | zero {j : ℕ} {d : Weight} : Power j d 0
  | add {j : ℕ} {d : Weight} {s t : Y.B} : Power j d s → Power j d t → Power j d (s + t)

theorem Power.mono {l} (h : Power z w j d s) (le : l ≤ j) : Power z w l d s := by simpa using h.mul (.sec Y.forms.one_mem) le

variable (z w) in
def power (j : ℕ) (d : Weight) : Submodule ℚ Y.B where
  carrier := {s | Power z w j d s}
  zero_mem' := .zero
  add_mem' := .add
  smul_mem' c _ h := by simpa using Power.mul h (.sec (Submodule.smul_mem _ c Y.forms.one_mem)) le_rfl

variable (mem : ∀ i, z i ∈ Y.sec w)
include mem

theorem Power.mem_sec (h : Power z w j d s) : s ∈ Y.sec d := by
  induction h
  exacts [‹_›, mem _, Y.forms.mul_mem ‹_› ‹_›, zero_mem _, add_mem ‹_› ‹_›]

theorem Power.mem_low (tame : ∀ η > 0, Tame Y.sec fun _ => η) (h : Power z w j d s) :
    ∀ l ≤ j, ∀ η > 0, s ∈ low (power z w l) (l • w + fun _ => η) d := by
  have base {d s η} (m : s ∈ Y.sec d) (p : 0 < η) : s ∈ low (power z w 0) (0 • w + fun _ => η) d :=
    low_map .id (tame η p d m) fun _ _ _ l m => mul_mem_low (le_add_left l) (Power.sec m)
  induction h with intro l le η p
  | sec m => exact Nat.le_zero.1 le ▸ base m p
  | gen i =>
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 le
    exacts [base (mem i) p, Toric.mem_low (by simp) (Power.gen i)]
  | zero => exact zero_mem _
  | add _ _ a b => exact add_mem (a l le η p) (b l le η p)
  | @mul j k _ _ _ s t _ _ _ u v =>
    obtain ⟨a, b, x, y, rfl⟩ : ∃ a b, a ≤ j ∧ b ≤ k ∧ l = a + b := ⟨min l j, l - j, by omega⟩
    refine low_map (.mulRight ℚ t) (u a x (η / 2) (by positivity)) fun e c s l m h =>
      low_map (.mulLeft ℚ _) (v b y (η / 2) (by positivity)) fun e' c' t l' m' h' => ?_
    rw [LinearMap.mulLeft_apply, (Y.mono_comm e' s).symm.mul_mul_mul_comm, ← Y.mono_add]
    exact mul_mem_low ((add_le_add l l').trans_eq (by ext1; simp; ring)) (Power.mul m m' le_rfl) (by rw [deg_add, add_add_add_comm, h, h'])

def steps (L : ℕ) : Steps Y.forms where
  I i j := power z w (min (j - i) L)
  le := @fun _ _ _ _ h => Power.mem_sec mem h
  back _ _ m := (Power.sec m).mono (by omega)
  mul_mem p q := Power.mul p q (by omega)

theorem tame_steps (tame : ∀ η > 0, Tame Y.sec fun _ => η) {L : ℕ} {b} (l : L • w ≤ b) (i j) : Tame ((steps mem L).I i j) (b + 1) := fun _ _ m =>
  low_map .id (Power.mem_low mem tame m _ le_rfl 1 one_pos) fun _ _ _ p =>
    mul_mem_low (p.trans (add_le_add ((nsmul_le_nsmul_left zero_le (min_le_right ..)).trans l) le_rfl))

omit mem in
theorem Power.deep {q t} (γ : Y.Cut q) (mem : ∀ i, z i ∈ ⨆ p, γ.ideal p t w) (h : Power (Y := inner Y) z w (2 * j) d s) (l : 1 ≤ j * t) :
    s ∈ ⨆ p, γ.ideal p 1 d := by
  have key {j d s} (h : Power (Y := inner Y) z w j d s) :
      s ∈ Submodule.span ℚ {s | ∃ a : Bool → ℕ, j ≤ a true + a false ∧ ∀ p, s ∈ γ.ideal p (a p * t) d} := by
    induction h with
    | sec m => exact Submodule.subset_span ⟨0, by simpa [γ.ideal_zero] using m.1⟩
    | gen i =>
      refine SetLike.le_def.1 (iSup_le fun p s m => ?_) (mem i)
      refine Submodule.subset_span ⟨Pi.single p 1, by cases p <;> simp, fun o => ?_⟩
      by_cases e : o = p
      exacts [by simpa [e], by simpa [e, γ.ideal_zero] using (γ.isIdeal p t).le _ m]
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | mul _ _ _ a b =>
      refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul a b))
      rintro _ ⟨_, ⟨a, _, u⟩, _, ⟨b, _, v⟩, rfl⟩
      exact ⟨a + b, by simp only [Pi.add_apply]; omega, fun p => by simpa [add_mul] using γ.mul_mem (u p) (v p)⟩
  refine Submodule.span_le.2 ?_ (key h); rintro s ⟨a, _, m⟩
  obtain ⟨p, o⟩ : ∃ p, j ≤ a p := Bool.exists_bool.2 (by omega)
  exact Submodule.mem_iSup_of_mem p (γ.ideal_anti p d (by grw [l, o]) (m p))

end SteinbergForms.Lifting.Toric
