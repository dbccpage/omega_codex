import Gln.Reciprocity.FontaineMazur.Traces.Representation

noncomputable section

open Finset Real

namespace FontaineMazurTheory.Traces.Deficiency

section

variable {I I' J J' N : Type} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']

theorem norm_sum_zsmul_le {w : J → ℤ} {c : J → UnitAddCircle} {H ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∑ a, |(w a : ℝ)| ≤ H) (hc : ∀ a, ‖c a‖ ≤ ε) : ‖∑ a, w a • c a‖ ≤ H * ε := by
  grw [← hw, sum_mul]
  refine norm_sum_le_of_le _ fun a _ => (norm_zsmul_le _ _).trans ?_
  rw [Int.norm_eq_abs]
  gcongr
  exact hc a

def Presents (x : I → N → ℤ) (w : J → N → ℤ) (ε : ℝ) : Prop :=
  ∀ c : J → UnitAddCircle, ∃ y : I → UnitAddCircle, ∀ ν, ‖∑ i, x i ν • y i - ∑ a, w a ν • c a‖ ≤ ε

theorem Presents.mul {x : I → N → ℤ} {w : J → N → ℤ} {x' : I' → N → ℤ} {w' : J' → N → ℤ}
    {ε ε' H H' η : ℝ} (h : Presents x w ε) (h' : Presents x' w' ε') (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hw : ∀ ν, ∑ a, |(w' a ν : ℝ)| ≤ H') (hx : ∀ ν, ∑ i, |(x i ν : ℝ)| ≤ H)
    (le : H * ε' + H' * ε ≤ η) :
    Presents (fun (i : I × I') ν => x i.1 ν * x' i.2 ν) (fun (a : J × J') ν => w a.1 ν * w' a.2 ν) η := by
  intro c
  choose y hy using fun a' => h fun a => c (a, a')
  choose y' hy' using fun i => h' fun a' => y a' i
  refine ⟨fun i => y' i.1 i.2, fun ν => le_trans (le_of_eq ?_) ((norm_add_le_of_le
    (norm_sum_zsmul_le hε' (hx ν) (hy' · ν)) (norm_sum_zsmul_le hε (hw ν) (hy · ν))).trans le)⟩
  congr 1
  simp only [smul_sub, smul_sum, sum_sub_distrib, smul_smul, mul_comm (w' _ ν)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right,
    sum_comm (f := fun i a' => (x i ν * w' a' ν) • y a' i)]
  abel

theorem sum_abs_mul_le {x : I → ℤ} {x' : I' → ℤ} {a b c : ℕ} (h : ∑ i, |(x i : ℝ)| ≤ exp a)
    (h' : ∑ i, |(x' i : ℝ)| ≤ exp b) (le : a + b ≤ c) :
    ∑ i : I × I', |((x i.1 * x' i.2 : ℤ) : ℝ)| ≤ exp c := by
  simp only [Int.cast_mul, abs_mul, Fintype.sum_prod_type, ← sum_mul_sum]
  grw [h, h', ← exp_add, ← le, Nat.cast_add]

end

variable (R : Rep)

abbrev jointLevel (n : ℕ) : Subgroup R.Γ := (matrixMod R.ρ n).ker ⊓ (characterMod R.χ n).ker

theorem jointLevel_antitone : Antitone (jointLevel R) := by
  rintro m n le g ⟨h₁, h₂⟩
  let f := ZMod.castHom (pow_dvd_pow R.ℓ le) (ZMod (R.ℓ ^ m))
  have e₁ : matrixMod R.ρ m g = f.mapMatrix (matrixMod R.ρ n g) := by
    ext i j
    exact (PadicInt.cast_toZModPow m n le _).symm
  have e₂ : characterMod R.χ m g = f (characterMod R.χ n g) := (PadicInt.cast_toZModPow m n le _).symm
  rw [MonoidHom.mem_ker.1 h₁, map_one] at e₁
  rw [MonoidHom.mem_ker.1 h₂, map_one] at e₂
  exact ⟨e₁, e₂⟩

instance (n : ℕ) : (jointLevel R n).FiniteIndex := by
  rw [jointLevel, ← MonoidHom.ker_toHomUnits (matrixMod R.ρ n),
    ← MonoidHom.ker_toHomUnits (characterMod R.χ n)]
  infer_instance

structure Node (d : ℕ) where
  p : ℕ
  j : ℕ
  g : R.Γ
  good : R.Good p
  le : (p : ℝ) ^ j ≤ exp d
  isConj : IsConj (R.frob p) g

def Presented (d : ℕ) (V : Submodule ℂ (ℕ × ℕ → ℂ)) (Λ : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (w : J → ℕ × ℕ → ℤ),
    V ≤ .span ℂ (.range fun a t => (w a t : ℂ)) ∧
    (∀ ν : Node R d, ∑ a, |(w a (ν.p, ν.j) : ℝ)| ≤ exp Λ) ∧
    ∀ s : ℕ, 0 < s → ∃ (I : Type) (_ : Fintype I) (x : I → R.Γ → ℤ), Fintype.card I ≤ Λ ∧
      (∀ g, ∑ i, |(x i g : ℝ)| ≤ exp (Λ * s : ℕ)) ∧
      (∀ i g, ∀ h ∈ jointLevel R (Λ * s), x i (g * h) = x i g) ∧
      ∀ h, Presents (fun i (ν : Node R d) => x i (h * ν.g ^ ν.j)) (fun a ν => w a (ν.p, ν.j)) (exp (-s))

def Tame (W : Submodule ℂ (ℕ × ℕ → ℂ)) : Prop :=
  ∃ P : Polynomial ℕ, ∀ d, Presented R d (W ^ d) (P.eval d)

theorem tame_one : Tame R 1 := by
  refine ⟨1, fun d => ⟨Unit, inferInstance, fun _ _ => 1, ?_, by simp, fun s _ =>
    ⟨Unit, inferInstance, fun _ _ => 1, by simp, by simp, by simp, fun _ c =>
      ⟨c, by simp [exp_nonneg]⟩⟩⟩⟩
  rw [one_pow, Submodule.one_le]
  exact Submodule.subset_span ⟨(), by ext; simp⟩

variable {R} {d Λ Λ' : ℕ} {V V' : Submodule ℂ (ℕ × ℕ → ℂ)}

theorem Presented.mono (h : Presented R d V Λ) (le : Λ ≤ Λ') : Presented R d V Λ' := by
  obtain ⟨J, _, w, span, small, h⟩ := h
  refine ⟨J, _, w, span, fun ν => (small ν).trans (by gcongr), fun s hs => ?_⟩
  obtain ⟨I, _, x, card, short, level, presents⟩ := h s hs
  exact ⟨I, _, x, card.trans le, fun g => (short g).trans (by gcongr),
    fun i g k hk => level i g k (jointLevel_antitone R (by gcongr) hk), presents⟩

theorem Presented.mul (h : Presented R d V Λ) (h' : Presented R d V' Λ) (pos : 0 < Λ) :
    Presented R d (V * V') (8 * Λ ^ 3) := by
  obtain ⟨J, _, w, span, small, h⟩ := h
  obtain ⟨J', _, w', span', small', h'⟩ := h'
  have one : Λ ≤ Λ ^ 2 := Nat.le_self_pow (by simp) _
  have two : Λ ^ 2 ≤ Λ ^ 3 := Nat.pow_le_pow_right pos (by simp)
  refine ⟨J × J', inferInstance, fun a t => w a.1 t * w' a.2 t, ?_,
    fun ν => (sum_abs_mul_le (c := 8 * Λ ^ 3) (small ν) (small' ν) (by omega) :), fun s hs => ?_⟩
  · grw [span, span', Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨a', rfl⟩, rfl⟩
    exact ⟨(a, a'), by ext; simp⟩
  obtain ⟨I, _, x, card, short, level, presents⟩ := h (3 * Λ * s) (by positivity)
  obtain ⟨I', _, x', card', short', level', presents'⟩ := h' (5 * Λ ^ 2 * s) (by positivity)
  have total : Λ * (3 * Λ * s) + Λ * (5 * Λ ^ 2 * s) ≤ 8 * Λ ^ 3 * s := by nlinarith
  have half {a b : ℕ} (le : a + s + 1 ≤ b) : exp a * exp (-b) ≤ exp (-s) / 2 := by
    rw [le_div_iff₀ two_pos]
    grw [exp_one_gt_two, ← exp_add, ← exp_add, ← le]
    apply le_of_eq; push_cast; ring_nf
  refine ⟨I × I', inferInstance, fun i g => x i.1 g * x' i.2 g, ?_,
    fun g => (sum_abs_mul_le (short g) (short' g) total :), fun i g k hk => ?_, fun k =>
    Presents.mul (x := fun i (ν : Node R d) => x i (k * ν.g ^ ν.j))
      (x' := fun i ν => x' i (k * ν.g ^ ν.j)) (w := fun a ν => w a (ν.p, ν.j))
      (w' := fun a ν => w' a (ν.p, ν.j)) (presents k) (presents' k) (exp_nonneg _) (exp_nonneg _) small'
      (fun ν => short (k * ν.g ^ ν.j)) ?_⟩
  · grw [Fintype.card_prod, card, card']; nlinarith
  · exact congrArg₂ _ (level _ _ _ (jointLevel_antitone R (by omega) hk))
      (level' _ _ _ (jointLevel_antitone R (by omega) hk))
  · have : s ≤ Λ ^ 2 * s := Nat.le_mul_of_pos_left _ (by positivity)
    exact (add_le_add (half (by nlinarith)) (half (by nlinarith))).trans (add_halves _).le

theorem Tame.mul (h : Tame R V) (h' : Tame R V') : Tame R (V * V') := by
  obtain ⟨P, h⟩ := h
  obtain ⟨P', h'⟩ := h'
  refine ⟨8 * (P + P' + 1) ^ 3, fun d => ?_⟩
  simpa [mul_pow] using Presented.mul (Λ := P.eval d + P'.eval d + 1) ((h d).mono (by omega))
    ((h' d).mono (by omega)) (by omega)

theorem Tame.exists_ge (h : Tame R V) (h' : Tame R V') (one : 1 ∈ V) (one' : 1 ∈ V') :
    ∃ W, Tame R W ∧ V ≤ W ∧ V' ≤ W :=
  ⟨_, h.mul h', fun _ hf => by simpa using Submodule.mul_mem_mul hf one',
    fun _ hf => by simpa using Submodule.mul_mem_mul one hf⟩

variable (R) in
def tame : Subalgebra ℂ (ℕ × ℕ → ℂ) where
  carrier := {f | ∃ W, Tame R W ∧ 1 ∈ W ∧ f ∈ W}
  mul_mem' := fun ⟨_, h, one, hf⟩ ⟨_, h', one', hg⟩ =>
    ⟨_, h.mul h', by simpa using Submodule.mul_mem_mul one one', Submodule.mul_mem_mul hf hg⟩
  add_mem' := fun ⟨_, h, one, hf⟩ ⟨_, h', one', hg⟩ =>
    have ⟨W, hW, le, le'⟩ := h.exists_ge h' one one'
    ⟨W, hW, le one, add_mem (le hf) (le' hg)⟩
  algebraMap_mem' c := ⟨1, tame_one R, Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem c⟩

theorem exists_tame {s : Set (ℕ × ℕ → ℂ)} (finite : s.Finite) (h : s ⊆ tame R) :
    ∃ W, Tame R W ∧ 1 ∈ W ∧ s ⊆ W := by
  induction s, finite using Set.Finite.induction_on with
  | empty => exact ⟨1, tame_one R, Submodule.one_le.1 le_rfl, Set.empty_subset _⟩
  | insert _ _ ih =>
    obtain ⟨⟨V, hV, one, mem⟩, rest⟩ := Set.insert_subset_iff.1 h
    obtain ⟨V', hV', one', sub⟩ := ih rest
    obtain ⟨W, hW, le, le'⟩ := hV.exists_ge hV' one one'
    exact ⟨W, hW, le one, Set.insert_subset (le mem) (sub.trans le')⟩

end FontaineMazurTheory.Traces.Deficiency
