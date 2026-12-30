import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace RamanujanBound
open GaussianFoundations Lin.Sub MeasureTheory
open scoped BigOperators

variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def axes (A : Set ι) : L.Sub ι := ker (.pull (Subtype.val : {i // i ∉ A} → ι))

@[simp] theorem mem_axes {A : Set ι} {x} : x ∈ (axes A : L.Sub ι) ↔ ∀ i ∉ A, x i = 0 := by simp [axes, funext_iff]

variable [Ranked L]

@[simp] theorem rk_axes (A : Set ι) : rk (axes A : L.Sub ι) = A.ncard := by
  classical
  have h := rk_exact (L := L) (.pull (Subtype.val : {i // i ∉ A} → ι)) ⊤
  have e : map (L := L) (.pull (Subtype.val : {i // i ∉ A} → ι)) ⊤ = ⊤ :=
    top_unique fun x _ => mem_map.2 ⟨fun i => if h : i ∉ A then x ⟨i, h⟩ else 0, mem_top, by ext i; simp [i.2]⟩
  rw [top_inf_eq, e, rk_top, rk_top, ← Set.ncard_add_ncard_compl A, Nat.cast_add] at h
  exact add_right_cancel h

def obs (f : ι → ℝ) : GaussianFoundations.Flag (L.Sub ι) :=
  letI : MeasurableSpace ι := ⊤
  .ofVar (P := .count) (X := f) (fun t => axes {i | t ≤ f i})
    (fun _ _ l _ h => mem_axes.2 fun i n => mem_axes.1 h i fun k => n (l.trans k)) .of_discrete
    (by simp [Measure.real, ENat.card_eq_coe_natCard]) fun t => by
      simp [Measure.real, Measure.count_apply_finite _ (Set.toFinite _), Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

@[simp] theorem observable_apply (f : ι → ℝ) (t : ℝ) : obs (L := L) f t = axes {i | t ≤ f i} := rfl

variable (κ) in
def repMap : Flag.Map (L.Sub ι) (L.Sub (κ × ι)) :=
  .ofScale (right κ) (fun _ _ h _ m => mem_right.2 fun k => h (mem_right.1 m k)) (by ext; simp) _ rk_right

def moveMap (e : ι ≃ κ) : Flag.Map (L.Sub ι) (L.Sub κ) := .ofRk (reindex e) (fun _ _ => comap_mono _) rfl (rk_reindex e)

variable (κ) in
def rep (y : GaussianFoundations.Flag (L.Sub ι)) : GaussianFoundations.Flag (L.Sub (κ × ι)) := y.map (repMap κ)

def move (e : ι ≃ κ) (y : GaussianFoundations.Flag (L.Sub ι)) : GaussianFoundations.Flag (L.Sub κ) := y.map (moveMap e)

@[simp] theorem rep_apply (y : GaussianFoundations.Flag (L.Sub ι)) (t : ℝ) : rep κ y t = (y t).right κ := rfl
@[simp] theorem move_apply (e : ι ≃ κ) (y : GaussianFoundations.Flag (L.Sub ι)) (t : ℝ) : move e y t = (y t).reindex e := rfl

def normalisedDist (y z : GaussianFoundations.Flag (L.Sub ι)) : ℝ := y.d2 z / √(Nat.card ι)

def wid (y : GaussianFoundations.Flag (L.Sub ι)) (f : ι → ℝ) : ℝ := -(y.pair (obs f) + y.pair (obs (-f))) / Nat.card ι

def IsBdd (y : GaussianFoundations.Flag (L.Sub ι)) : Prop := ∃ B, y (-B) = ⊤ ∧ y B = ⊥

@[simps] def question {α σ : Type} (π : α → Equiv.Perm σ) : Equiv.Perm ((σ → Bool) × α) where
  toFun p := (p.1 ∘ π p.2, p.2)
  invFun p := (p.1 ∘ (π p.2).symm, p.2)
  left_inv p := by simp [Function.comp_def]
  right_inv p := by simp [Function.comp_def]

def matchSum {σ : Type} [Fintype σ] {n : ℕ} (ξ s : σ → Fin n → Bool) (π : Equiv.Perm σ) : ℝ :=
  (∑ i, ∑ l, if ξ i l = s (π i) l then 1 else -1) / √(Fintype.card σ)

structure HardFlag (L : Lin) [Ranked L] (K : ℝ) (n : ℕ) where
  σ : Type
  [fintype : Fintype σ]
  [decEq : DecidableEq σ]
  α : Type
  [finite : Fintype α]
  [nonempty : Nonempty α]
  π : α → Equiv.Perm σ
  ν : GaussianFoundations.Flag (L.Sub α)
  word : σ → Fin n → Bool
  bdd : IsBdd ν
  norm_le : normalisedDist ν 0 ≤ 1
  still : normalisedDist (rep (σ → Bool) ν) (move (question π) (rep (σ → Bool) ν)) ≤ K / √n
  wide : √n / K ≤ 𝔼 ξ, wid ν fun a => matchSum ξ word (π a)

attribute [instance] HardFlag.fintype HardFlag.decEq HardFlag.finite HardFlag.nonempty

def HardWith (L : Lin) [Ranked L] (K : ℝ) : Prop := 1 ≤ K ∧ ∃ᶠ n in Filter.atTop, Nonempty (HardFlag L K n)

class IsHard (L : Lin) [Ranked L] : Prop where
  out : ∃ K, HardWith L K

variable {L' : Lin} [Ranked L'] (φ : Emb L L')

abbrev extend (y : GaussianFoundations.Flag (L.Sub ι)) : GaussianFoundations.Flag (L'.Sub ι) := y.map (.ofEmb φ)

@[simp] theorem emb_axes (A : Set ι) : φ (axes A) = axes A := by simp [axes]
@[simp] theorem extend_observable (f : ι → ℝ) : extend φ (obs f) = obs f := by ext1; simp
theorem extend_rep (y : GaussianFoundations.Flag (L.Sub ι)) : extend φ (rep κ y) = rep κ (extend φ y) := by ext1; simp
theorem extend_move (e : ι ≃ κ) (y : GaussianFoundations.Flag (L.Sub ι)) : extend φ (move e y) = move e (extend φ y) := by ext1; simp

@[simp] theorem normalisedDist_extend (y z : GaussianFoundations.Flag (L.Sub ι)) : normalisedDist (extend φ y) (extend φ z) = normalisedDist y z := by
  rw [normalisedDist, (Flag.Map.isEmb_ofEmb φ).d2, normalisedDist]

@[simp] theorem width_extend (y : GaussianFoundations.Flag (L.Sub ι)) (f : ι → ℝ) : wid (extend φ y) f = wid y f := by
  rw [wid, ← extend_observable φ, ← extend_observable φ, (Flag.Map.isEmb_ofEmb φ).pair, (Flag.Map.isEmb_ofEmb φ).pair, wid]

def HardFlag.map {K : ℝ} {n : ℕ} (H : HardFlag L K n) : HardFlag L' K n where
  __ := H
  ν := extend φ H.ν
  bdd := H.bdd.imp fun B h => by simp [h]
  norm_le := by simpa using (normalisedDist_extend φ H.ν 0).trans_le H.norm_le
  still := by rw [← extend_rep, ← extend_move, normalisedDist_extend]; exact H.still
  wide := by simpa using H.wide

include φ

theorem HardWith.map {K : ℝ} (h : HardWith L K) : HardWith L' K := ⟨h.1, h.2.mono fun _ => .map (.map φ)⟩

theorem IsHard.map [h : IsHard L] : IsHard L' := ⟨h.out.imp fun _ => .map φ⟩

end RamanujanBound
