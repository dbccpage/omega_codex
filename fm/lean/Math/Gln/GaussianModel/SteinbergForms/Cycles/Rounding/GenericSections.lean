import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.PermutationAction
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.Derivative
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Independence

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Matrix GaussianFoundations GaussianFoundations.Laurent Move Filter
open Fintype (card)

variable {σ : Type} {𝔅 : Bundles σ} {a b c d I : Type} {T : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d]
  [DecidableEq d] {L L' : {L // 1 ∈ 𝔅.Hom L L}} {F G A B : Cx 𝔅} {w : σ → ℝ}

def Cx.form (x : a → b → 𝔅.R) (h : ∀ i j, x i j ∈ 𝔅.Hom L L') : free L b 0 ⟶ free L' a 0 := hom (.of x) (fun i j => ⟨h i j, fun _ => rfl⟩) (by simp)

@[simp] theorem Cx.mat_form (x : a → b → 𝔅.R) (h : ∀ i j, x i j ∈ 𝔅.Hom L L') (i j) : mat (form x h) i j = x i j := rfl

abbrev Cx.pattern (p : a → b → Prop) [∀ i j, Decidable (p i j)] : free L b 0 ⟶ free L a 0 :=
  form (fun i j => if p i j then 1 else 0) fun _ _ => by split <;> simp [L.2]

theorem Theory.triangular [DecidableEq T] (K : Theory 𝔅) (f : F ⟶ G) (y : free L b 0 ⟶ free L' a 0) (r : T → a → c) (k : T → b → d) (ω : T → ℕ)
    (S : Finset T) (x : free L d 0 ⟶ free L' c 0)
    (h : ∀ t ∈ S, ∀ s ∈ S, ω s ≤ ω t → ∀ i j, mat x (r t i) (k s j) = if s = t then mat y i j else 0) : S.card * K.ρ (f ⊡ y) ≤ K.ρ (f ⊡ x) := by
  induction S using Finset.induction_on_max_value ω generalizing x with
  | empty => simp
  | insert t S n top i =>
    classical
    let D : free L d 0 ⟶ free L d 0 := pattern fun u v => u = v ∧ ∃ s ∈ S, ∃ j, k s j = v
    let P : free L' c 0 ⟶ free L' a 0 := pattern fun u v => r t u = v
    have o u v : mat (D ≫ x) u v = if ∃ s ∈ S, ∃ j, k s j = v then mat x u v else 0 := by simp [D, mul_apply, ite_and]
    have A := i (D ≫ x) fun u a s b l i j => by rw [o, ite_eq_left ⟨s, b, j, rfl⟩]; apply h <;> simp [*]
    have B := K.le_of_eq₂ f (x := y) (y := x ≫ P) (pattern fun u v => u = k t v) (𝟙 _) (by ext; simp [P, mul_apply, h])
    have C : D ≫ x ≫ P = 0 := by
      rw [← Category.assoc]; ext u v; rw [mat_comp]; simp only [mul_apply, o]; simp [P]
      rintro s m j rfl; rw [h t (by simp) s (by simp [m]) (top s m)]; grind
    have := K.frobenius (𝟙 _ ⊡ D) (f ⊡ x) (𝟙 _ ⊡ P)
    simp [C, n] at this ⊢; linarith

def Coefficients [Fintype I] [DecidableEq I] (x : ℕ → ℕ → 𝔅.Hom L L') (W : ℕ → ℕ → I → I → 𝔅.Hom L L') : Prop := ∃ (u : I → I → 𝔅.R) (r : ℕ → ℕ → 𝔅.R),
  (∀ a b, u a b ∈ 𝔅.Hom L L ∧ u a b ∈ 𝔅.Hom L' L') ∧ ∀ i j a b, ∑ k, u k a * x i j * u b k = W i j a b + if a = b then r i j else 0

theorem exists_coefficients (y : A ⟶ B) (s : A.Pure 0 0) (t : B.Pure w 0) {p q : ℕ} (h : card A.ι * p = card B.ι * q) (n : ℕ) :
    ∃ W : ℕ → ℕ → B.ι × Fin (n + 2) → _ → 𝔅.Hom (𝔅.O 0) (𝔅.O w), ∀ x, Coefficients x W → ∀ (K : Theory 𝔅) {F G : Cx 𝔅} (f : F ⟶ G),
      (n + 1) * (p * K.ρ (f ⊡ y)) ≤ (n + 2) * (card B.ι * K.ρ (f ⊡ form (fun (i : Fin p) (j : Fin q) => x i j) fun i j => (x i j).2)) := by
  have e : A.ι × Fin p ≃ B.ι × Fin q := Fintype.equivOfCardEq (by simpa)
  obtain ⟨z, l⟩ : ∃ z : free (𝔅.O 0) A.ι 0 ⟶ free (𝔅.O w) B.ι 0, ∀ (K : Theory 𝔅) {F G : Cx 𝔅} (f : F ⟶ G), K.ρ (f ⊡ y) ≤ K.ρ (f ⊡ z) :=
    ⟨(pure_free 0 A.ι 0).map s 1 ≫ y ≫ t.map (pure_free w B.ι 0) 1, fun K _ _ f => K.le_of_eq₂ f (s.map (pure_free 0 A.ι 0) 1) ((pure_free w B.ι 0).map t 1) (by
      simp only [Category.assoc]; rw [Pure.map_comp, ← Category.assoc, Pure.map_comp]; simp)⟩
  refine ⟨fun i j a b => if h : j < q then if a.2.1 = b.2.1 + 1 ∧ (e.symm (b.1, ⟨j, h⟩)).2 = i then ⟨_, (mat_maps z a.1 (e.symm (b.1, ⟨j, h⟩)).1).1⟩ else 0 else 0,
    fun x ⟨u, r, m, k⟩ K _ _ f => ?_⟩
  let U k : free (𝔅.O w) (Fin p) 0 ⟶ free (𝔅.O w) ((B.ι × Fin (n + 2)) × Fin p) 0 :=
    form (fun i j => if i.2 = j then u k i.1 else 0) fun _ _ => by split; exacts [(m ..).2, zero_mem _]
  let V k : free (𝔅.O 0) ((B.ι × Fin (n + 2)) × Fin q) 0 ⟶ free (𝔅.O 0) (Fin q) 0 :=
    form (fun i j => if j.2 = i then u j.1 k else 0) fun _ _ => by split; exacts [(m ..).1, zero_mem _]
  have := K.triangular (T := Fin (n + 1) × Fin p) f z (fun t a => ((a, t.1.succ), t.2)) (fun t b => (((e (b, t.2)).1, t.1.castSucc), (e (b, t.2)).2)) (·.1) .univ
    (∑ k, V k ≫ form (fun (i : Fin p) (j : Fin q) => x i j) (fun i j => (x i j).2) ≫ U k) fun t _ s _ l i j => by
      have : t.1.succ ≠ s.1.castSucc := (Fin.castSucc_lt_succ_iff.2 l).ne'
      simp [Matrix.sum_apply, mul_apply, U, V, k, this, Fin.val_inj, Prod.ext_iff, eq_comm (a := t.1), apply_ite Subtype.val]
  grw [← l, Cx.tensor_sum, K.sum_le, Finset.sum_le_sum fun _ _ => K.le_of_eq₂ f _ _ rfl] at this
  simp at this; linarith

theorem Cx.exists_factor (h : ∀ {L f t}, f ∈ 𝔅.Hom 1 L → 1 ∈ 𝔅.Hom L L → 0 < t → (∀ s, t ≤ 𝔅.width L s) → ∃ E, 1 ∈ 𝔅.Hom E E ∧ (𝔅.width E = fun _ => t) ∧
    ∃ (n : ℕ) (y z : Fin n → 𝔅.R), (∀ i, y i ∈ 𝔅.Hom E L ∧ z i ∈ 𝔅.Hom 1 E) ∧ ∑ i, y i * z i = f) {w t : ℝ} (x : A ⟶ B) (a : A.Pure 0 0)
    (b : B.Pure (fun _ => w) 0) (p : 0 < t) (l : t ≤ w) : ∃ (C : Cx 𝔅) (y : A ⟶ C) (z : C ⟶ B), C.Pure (fun _ => t) 0 ∧ y ≫ z = x := by
  choose u hu v hv o using fun j => 𝔅.exists_iso 𝔅.one_mem (A.one_mem j) (𝔅.width_one.trans (a.width j).symm)
  choose E one width n y z m e using fun i j => h (𝔅.comp_mem (mat_maps x i j).1 (hu j)) (B.one_mem i) p fun s => l.trans (congrFun (b.width i) s).ge
  let C : Cx 𝔅 := ⟨Σ i j, Fin (n i j), fun k => E k.1 k.2.1, 0, 0, fun _ => one .., fun _ _ => by rw [Matrix.zero_apply]; exact zero_mem _, by simp⟩
  refine ⟨C, hom (.of fun k j => if k.2.1 = j then z _ _ k.2.2 * v j else 0) (fun k j => ⟨?_, by simp [a.deg, C]⟩) ((Matrix.zero_mul _).trans (by rw [a.d, Matrix.mul_zero])),
    hom (.of fun i k => if k.1 = i then y _ _ k.2.2 else 0) (fun i k => ⟨?_, by simp [b.deg, C]⟩) (.trans (by rw [b.d, Matrix.zero_mul]) (Matrix.mul_zero _).symm), ⟨fun _ => width .., fun _ => rfl⟩, ?_⟩
  · rw [of_apply]; split_ifs with q; exacts [q ▸ 𝔅.comp_mem (m ..).2 (hv _), zero_mem _]
  · rw [of_apply]; split_ifs with q; exacts [q ▸ (m ..).1, zero_mem _]
  ext i j
  change ∑ k : Σ i j, Fin (n i j), (if k.1 = i then y _ _ k.2.2 else 0) * (if k.2.1 = j then z _ _ k.2.2 * v j else 0) = _
  rw [← mul_one (mat x i j), ← (o j).2, ← mul_assoc, ← e, Fintype.sum_sigma,
    Fintype.sum_eq_single i fun _ n => by simp only [n, ite_false, zero_mul, Finset.sum_const_zero], Fintype.sum_sigma,
    Fintype.sum_eq_single j fun _ n => by simp only [n, ite_false, mul_zero, Finset.sum_const_zero]]
  simp only [ite_true, Finset.sum_mul, mul_assoc]

theorem Grid.beats_of {w N} {x : Grid 𝔅 w} {t : Sec 𝔅 w N} (k : ∀ p q, card t.A.ι * p = card t.B.ι * q → ∀ (K : Theory 𝔅) {F G : Cx _} (f : F ⟶ G),
    p * K.ρ (f ⊡ t.x) ≤ card t.B.ι * K.ρ (f ⊡ form (fun (i : Fin p) (j : Fin q) => x i j) fun i j => (x i j).2)) : x.Beats t := fun p q n e K _ _ f => by
  rw [Theory.rank, Theory.rank, div_le_div_iff₀ (by positivity) (by simp [n.pos])]
  rw [Fintype.card_fin, mul_comm, mul_comm (K.ρ _)]; exact k p q (Nat.cast_injective (R := NNReal) (by simp [t.ratio, e]; ring)) K f

namespace Placed

structure Rich (𝒮 : Placed σ) : Prop where
  units (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : ∃ u : I → I → 𝒮.R, (∀ i j, u i j ∈ 𝒮.Hom 1 1) ∧
    (∀ i j k l, u i j * u k l = if j = k then u i l else 0) ∧ ∑ i, u i i = 1
  sum {L L' : 𝒮.Line} (w : ℕ → 𝒮.R) (V : ℕ → Set Site) : (∀ n, w n ∈ 𝒮.Hom L L') → ∃ x ∈ 𝒮.Hom L L', ∀ k, (∀ n ≠ k, Lies (V k) (w n)) → Lies (V k) (x - w k)
  factor {L : 𝒮.Line} {f t} : f ∈ 𝒮.Hom 1 L → 1 ∈ 𝒮.Hom L L → 0 < t → (∀ s, t ≤ 𝒮.width L s) → ∃ E, 1 ∈ 𝒮.Hom E E ∧ (𝒮.width E = fun _ => t) ∧
    ∃ (n : ℕ) (y z : Fin n → 𝒮.R), (∀ i, y i ∈ 𝒮.Hom E L ∧ z i ∈ 𝒮.Hom 1 E) ∧ ∑ i, y i * z i = f

variable {𝒮 : Placed σ} (h : 𝒮.Rich)
include h

theorem Rich.exists_sum [Countable T] {I : T → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] [∀ t, Nonempty (I t)] {L L' : {L // 1 ∈ 𝒮.bundles.Hom L L}}
    (W : ∀ t, ℕ → ℕ → I t → I t → 𝒮.bundles.Hom L L') : ∃ x, ∀ t, Coefficients x (W t) := by
  have : Nominal 𝒮.R := ⟨fun x => (Supported.out x).imp fun _ h => ⟨by simp, h⟩⟩
  choose u mem mul sum using fun t => h.units (I t)
  choose U c o using fun t => exists_lies (u t)
  choose V d l using fun t => exists_lies (W t · · · · |>.1)
  obtain ⟨g, copies, off⟩ := exists_copies T Set.countable_empty (Set.countable_iUnion c)
    ((Set.countable_iUnion d).union ((𝒮.supports L).1.union (𝒮.supports L').1)) (by simp)
  let S t := g t '' ⋃ t, U t
  replace o t a b : Lies (S t) (g t • u t a b) := ((((o t).apply a).apply b).mono (Set.subset_iUnion U t)).image _
  replace l s t i j a b : Lies (S s)ᶜ (W t i j a b).1 := (((((l t).apply i).apply j).apply a).apply b).mono
    ((Set.subset_iUnion V t).trans (Set.subset_union_left.trans (off s).subset_compl_right))
  have m t a b : g t • u t a b ∈ 𝒮.Hom L L ∧ g t • u t a b ∈ 𝒮.Hom L' L' := by
    obtain ⟨X, x, y⟩ := o t a b
    have {L} (k : 1 ∈ 𝒮.Hom L L) (d : Disjoint (𝒮.sites L) (S t)) : g t • u t a b ∈ 𝒮.Hom L L := by
      simpa using 𝒮.tensor_mem (V := ∅) (𝒮.smul_mem (g t) (mem t a b)) k y ⟨by simp, by simp⟩ (by simpa [𝒮.sites_one] using d.symm.mono_left x)
    exact ⟨this L.2 ((off t).mono_left (by grind)), this L'.2 ((off t).mono_left (by grind))⟩
  let w i j t := ∑ a, ∑ b, W t i j a b * g t • u t a b
  obtain ⟨e, inj⟩ := exists_injective_nat T
  have ext {P : 𝒮.R → Prop} (i j n) (z : P 0) (h : ∀ t, e t = n → P (w i j t)) : P (Function.extend e (w i j) 0 n) := by
    by_cases k : ∃ t, e t = n
    · obtain ⟨t, rfl⟩ := k; simpa [inj.extend_apply] using h t rfl
    · rwa [Function.extend_apply' _ _ _ k]
  choose x hx lim using fun i j => h.sum (L := L) (L' := L') (Function.extend e (w i j) 0) (Function.extend e (S ·)ᶜ fun _ => ∅) fun n =>
    ext i j n (zero_mem _) fun t _ => sum_mem fun a _ => sum_mem fun b _ => 𝒮.comp_mem (W t i j a b).2 (m t a b).1
  refine ⟨fun i j => ⟨_, hx i j⟩, fun t => ⟨_, fun i j => x i j - w i j t, m t, fun i j a b => ?_⟩⟩
  have add {x y : 𝒮.R} (a : Lies (S t)ᶜ x) (b : Lies (S t)ᶜ y) : Lies (S t)ᶜ (x + y) ∧ Lies (S t)ᶜ (x * y) := by
    constructor <;> exact (lies_prod.2 ⟨a, b⟩).of (by simp +contextual)
  have zero : Lies (S t)ᶜ (0 : 𝒮.R) := .of_fixed smul_zero
  have r := lim i j (e t)
  simp only [inj.extend_apply] at r
  replace r := r fun n k => ext i j n zero fun s q => Finset.sum_induction _ _ (fun _ _ a b => (add a b).1) zero fun a _ =>
    Finset.sum_induction _ _ (fun _ _ a b => (add a b).1) zero fun b _ => (add (l ..) ((o s a b).mono (copies.pairwise (by grind)).subset_compl_right)).2
  have comm {y : 𝒮.R} (k : Lies (S t)ᶜ y) (a b) : Commute (g t • u t a b) y :=
    have ⟨_, p, q⟩ := o t a b; have ⟨_, r, s⟩ := k; 𝒮.commute q s (disjoint_compl_right.mono p r)
  replace mul a b c d : g t • u t a b * g t • u t c d = if b = c then g t • u t a d else 0 := by rw [← smul_mul', mul]; split <;> simp
  replace sum : ∑ k, g t • u t k k = 1 := by rw [← Finset.smul_sum, sum, smul_one]
  obtain ⟨y, q⟩ : ∃ y, x i j = w i j t + y := ⟨_, (add_sub_cancel ..).symm⟩
  simp only [q, add_sub_cancel_left] at r ⊢
  simp [w, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, (comm (l ..) _ _).left_comm, (comm r _ _).eq, mul_assoc, mul, Finset.sum_add_distrib]
  simp [← Finset.mul_sum, sum]

theorem Rich.exists_generic [Countable T] {A B : T → Cx 𝒮.bundles} (y : ∀ t, A t ⟶ B t) [∀ t, Nonempty (B t).ι] (a : ∀ t, (A t).Pure 0 0)
    (b : ∀ t, (B t).Pure w 0) : ∃ x : ℕ → ℕ → 𝒮.bundles.Hom (𝒮.bundles.O 0) (𝒮.bundles.O w), ∀ t p q, card (A t).ι * p = card (B t).ι * q →
      ∀ (K : Theory 𝒮.bundles) {F G : Cx _} (f : F ⟶ G),
        p * K.ρ (f ⊡ y t) ≤ card (B t).ι * K.ρ (f ⊡ form (fun (i : Fin p) (j : Fin q) => x i j) fun i j => (x i j).2) := by
  choose W k using fun t : {t : T × ℕ × ℕ // card (A t.1).ι * t.2.1 = card (B t.1).ι * t.2.2} × ℕ => exists_coefficients (y _) (a _) (b _) t.1.2 t.2
  obtain ⟨x, c⟩ := h.exists_sum W
  refine ⟨x, fun t p q e K _ _ f => ?_⟩
  have {u v : ℝ} (h : ∀ n : ℕ, (n + 1) * u ≤ (n + 2) * v) : u ≤ v := le_of_not_gt fun l => by
    obtain ⟨n, k⟩ := exists_nat_gt (v / (u - v)); rw [div_lt_iff₀ (sub_pos.2 l)] at k; linarith [h n]
  exact this fun n => k (⟨(t, p, q), e⟩, n) x (c _) K f

theorem Rich.perfect : 𝒮.bundles.Perfect where
  exists_beats T c := by
    have := c.to_subtype
    obtain ⟨x, k⟩ := h.exists_generic (fun t : T => t.1.2.x) (fun t => t.1.2.source) fun t => t.1.2.target
    exact ⟨x, fun t m => Grid.beats_of (k ⟨t, m⟩)⟩
  exists_factor := Cx.exists_factor h.factor

end Placed
end SteinbergForms.Round
