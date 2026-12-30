import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ColumnModules
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.TranslateMeans
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Generators

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal

variable {R 𝔾 Ω I : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Fintype Ω] [Fintype I] [DecidableEq I] {E : I → I → R} {n : Ω → R}

variable (I) in
theorem exists_passing [Nonempty I] {F : Set R} (c : F.Countable) :
    ∃ E : I → I → R, Hall.IsUnits E ∧ (∀ i j, E i j ∈ consts R) ∧ ∀ s ∈ F, ∀ i j, Commute s (E i j) := by
  have := c.to_subtype
  obtain ⟨S, c, l⟩ := exists_lies fun f : F => f.1
  obtain ⟨E, u, h⟩ := exists_const_units R I c
  exact ⟨E, u, fun i j => (h i j).1, fun s m i j => ((l.apply ⟨s, m⟩).apart (h i j).2 disjoint_compl_right).comm⟩

def packed (E : I → I → R) (α : Ω ↪ I) (j : I) (n : Ω → R) : R := ∑ ω, E (α ω) j * n ω

namespace Space
variable (Y : Space R) (α : Ω ↪ I) (o : I) {X : Submodule Y.Λ Y.Amb} {A B : Submodule Y.Λ (Ω → Y.Amb)}

def pack (E : I → I → R) : (Ω → Y.Amb) →ₗ[Y.Λ] Y.Amb := ∑ ω, Y.act (E (α ω) o) ∘ₗ .proj ω

omit [Fintype I] [DecidableEq I] in
theorem pack_apply (ξ) : Y.pack α o E ξ = ∑ ω, E (α ω) o • ξ ω := by simp [pack]

variable {Y}

def Stable {V : Type} [AddCommGroup V] [Module Y.Λ V] [Module R V] [SMulCommClass R Y.Λ V] (E : I → I → R) (A : Submodule Y.Λ V) : Prop :=
  ∀ i j, A ≤ A.comap (DistribSMul.toLinearMap Y.Λ V (E i j))

section
omit [Fintype I] [DecidableEq I] [Fintype Ω]

theorem Stable.iSup {κ : Sort*} {A : κ → Submodule Y.Λ (Ω → Y.Amb)} (h : ∀ k, Stable E (A k)) : Stable E (⨆ k, A k) :=
  fun i j => iSup_le fun k => (h k i j).trans (comap_mono (le_iSup A k))

theorem Stable.sup (a : Stable E A) (b : Stable E B) : Stable E (A ⊔ B) :=
  fun i j => sup_le ((a i j).trans (comap_mono le_sup_left)) ((b i j).trans (comap_mono le_sup_right))

theorem Stable.column (h : Stable E X) (c : ∀ ω i j, Commute (n ω) (E i j)) : Stable E (X.map (column _ _ n)) := by
  rintro i j _ ⟨ξ, m, rfl⟩; exact ⟨_, h i j m, funext fun ω => by simp [← mul_smul, (c ω i j).eq]⟩

end

variable (u : Hall.IsUnits E)
include u

theorem len_pack (a : Stable E A) (b : Stable E B) : Y.G A B = Fintype.card I * Y.G (A.map (Y.pack α o E)) (B.map (Y.pack α o E)) := by
  classical
  let Ψ : (Ω → Y.Amb) →ₗ[Y.Λ] I → Y.Amb := .pi fun j => Y.pack α j E
  have inj : Function.Injective Ψ := Function.LeftInverse.injective (g := fun η ω => ∑ j, E j (α ω) • η j) fun ξ => funext fun ω => by
    simp [Ψ, pack_apply, Finset.smul_sum, ← mul_smul, u.mul, ← Finset.sum_smul, u.sum]
  have this {A : Submodule Y.Λ (Ω → Y.Amb)} (a : Stable E A) : A.map Ψ = .pi .univ fun _ => A.map (Y.pack α o E) := by
    refine le_antisymm (map_le_iff_le_comap.2 fun ξ m j _ => ⟨_, a o j m, by simp [Ψ, pack_apply, ← mul_smul, u.mul]⟩) fun η m => ?_
    choose ξ m e using fun j => m j trivial
    refine ⟨∑ j, E j o • ξ j, sum_mem fun j _ => a j o (m j), funext fun j => ?_⟩
    simp [Ψ, ← e, pack_apply, ← mul_smul, u.mul]
  rw [← Y.G.map_eq inj, this a, this b]; simp

theorem times_packed (h : Stable E X) (c : ∀ ω i j, Commute (n ω) (E i j)) (j) : Y.times (packed E α j n) X = (X.map (column _ _ n)).map (Y.pack α o E) := by
  have le (i j) : Y.times (packed E α j n) X ≤ Y.times (packed E α i n) X := Y.times_le.2 fun ξ m =>
    ⟨_, h i j m, by simp [← mul_smul, packed, Finset.sum_mul, mul_assoc, (c _ i j).eq, u.mul']⟩
  rw [(le o j).antisymm (le j o), ← map_comp, times]
  congr 1; ext; simp [packed, pack_apply, Finset.sum_smul, mul_smul]

theorem times_sum_packed {γ : Type} [Fintype γ] (β : γ ↪ I) {n : γ → Ω → R} (h : Stable E X) (c : ∀ k ω i j, Commute (n k ω) (E i j)) :
    Y.times (∑ k, packed E α (β k) (n k)) X = ⨆ k, (X.map (column _ _ (n k))).map (Y.pack α o E) := by
  classical
  simp only [← fun k => times_packed α o u h (c k) (β k)]
  refine le_antisymm (Y.times_le.2 fun ξ m => ?_) (iSup_le fun k => Y.times_le.2 fun ξ m => ⟨_, h (β k) (β k) m, ?_⟩)
  · rw [Finset.sum_smul]; exact sum_mem fun k _ => mem_iSup_of_mem k ⟨ξ, m, rfl⟩
  · simp [← mul_smul, packed, Finset.sum_mul, mul_assoc, (c _ _ _ _).eq, u.mul']

theorem pack_pi {α : I ↪ I} (e : ∀ i, α i = i) (h : Stable E X) : (Submodule.pi .univ fun _ => X).map (Y.pack α o E) = X :=
  le_antisymm (map_le_iff_le_comap.2 fun ξ m => by rw [mem_comap, pack_apply]; exact sum_mem fun i _ => h _ _ (m i trivial)) fun ξ m =>
    ⟨fun i => E o i • ξ, fun i _ => h o i m, by simp [pack_apply, e, ← mul_smul, u.mul, ← Finset.sum_smul, u.sum]⟩

end Space

theorem spanOf_map {R Λ V 𝔻 Ω : Type} [Ring R] [Ring Λ] [AddCommGroup V] [Module R V] [Module Λ V] [SMulCommClass R Λ V] [AddCommGroup 𝔻]
    (Γ : 𝔻 → Submodule Λ V) (φ : R → R) (𝓢 : Set (𝔻 × (Ω → R))) (D) :
    spanOf Γ (mapColumns φ 𝓢) D = ⨆ p : 𝓢, (Γ (D - p.1.1)).map (column Λ V fun ω => φ (p.1.2 ω)) := by rw [spanOf, mapColumns, iSup_image, iSup_subtype]

@[simp] theorem mapColumns_one {𝔻 Ω : Type} (𝓢 : Set (𝔻 × (Ω → R))) : mapColumns (fun s => s) 𝓢 = 𝓢 := Set.image_id' _

theorem Space.Quotient.const {Y : Space R} (M : Y.Quotient) {c : R} {ξ t} (h : c ∈ consts R) (m : ξ ∈ M.Z t) : c • ξ ∈ M.Z t := zero_add t ▸ M.stable (const_mem h) m

theorem Space.len_const_mod (Y : Space R) {K : Type} [OpField K] (j : K →+* R) (e : K) {X Z : Submodule Y.Λ Y.Amb} {t} (l : Z ≤ X) (k : X ≤ Y.Γ t)
    (z : ∀ c {ξ}, ξ ∈ Z → j c • ξ ∈ Z) (x : ∀ c {ξ}, ξ ∈ X → j c • ξ ∈ X) : (Y.G (Y.times (j e) X) (Y.times (j e) Z)).toReal = ‖e‖ * (Y.G X Z).toReal := by
  have this {X : Submodule Y.Λ Y.Amb} (k : X ≤ Y.Γ t) (x : ∀ c {ξ}, ξ ∈ X → j c • ξ ∈ X) : Y.len (Y.times (j e) X) = ‖e‖ * Y.len X := by
    let ρ : K →+* Module.End Y.Λ X := .mk' ⟨⟨fun c => (Y.act (j c)).restrict fun _ => x c, by ext; simp⟩,
      fun a b => by ext x; exact (map_mul j a b ▸ mul_smul .. : j (a * b) • x.1 = j a • j b • x.1)⟩
      fun a b => by ext x; exact (map_add j a b ▸ add_smul .. : j (a + b) • x.1 = j a • x.1 + j b • x.1)
    have := len_range Y.G (by simpa using Y.ne_top k) ρ e
    rw [Y.G.top_bot_subtype, ← Y.G.map_eq X.injective_subtype, Submodule.map_bot, ← LinearMap.range_comp] at this
    rw [len, times]; nth_rw 1 [← X.range_subtype]; rw [← LinearMap.range_comp]; exact this
  have sub : Y.times (j e) X ≤ Y.Γ t := Y.times_le.2 fun _ m => k (x e m)
  have a := Y.len_sup ((Y.times_mono l).trans sub) sub
  have b := Y.len_sup (l.trans k) k
  rw [sup_eq_right.2 l] at b; rw [sup_eq_right.2 (Y.times_mono l), this k x, this (l.trans k) z, b] at a
  linarith

variable {Y : Geometry R} {C t T r ε : ℝ} (sym : Y.Symmetric 𝔾) (strong : Y.Strong 𝔾) (hom : Y.Uniform 𝔾 C) (M : Y.Quotient)
include sym strong hom

theorem mean_upper_row {κ : Type} [Fintype κ] {p : Option κ → R} {w : Option κ → ℝ} (mem : ∀ i, p i ∈ sec R (w i)) (pos : 0 < t) (le : C * t ≤ T) (hi : r ≤ 1)
    (count : Y.G (Y.im (p none) t) (Y.rels p w t) < .ofReal (r * Y.len (Y.Γ t))) (pε : 0 < ε) :
    InMean (fun g : 𝔾 => M.G (M.im (g • p none) T) (M.rels (g • p) w T ⊔ M.times (g • p none) (M.Z T))) (.ofReal (r * M.size T + ε)) := by
  replace count := ENNReal.toReal_lt_of_lt_ofReal count
  obtain ⟨e, i, rfl⟩ := exists_idempotent (QuaternionForms.Const R) (pos_of_mul_pos_left (ENNReal.toReal_nonneg.trans_lt count) (Y.len_nonneg _)).le hi
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε |M.mult|
  obtain ⟨q, h, c, x, near⟩ := exists_mixture (S := {T}) sym strong hom mem e.mem (congrArg Const.val i) pos (by simpa) (Y.len_const e.mem t ▸ count) pη
  replace near := ENNReal.toReal_le_of_le_ofReal pη.le (near T (by simp))
  have ce := mul_mem x e.mem
  have this {q} (h : Mixture 𝔾 p q) (Y : Space R) :
      (Y.G (Y.im (q none) T) (Y.reach q w (c * e) T)).toReal = Y.len (Y.reach q w 1 T) - Y.len (Y.reach q w (c * e) T) := by
    rw [eq_sub_iff_add_eq', ← Y.len_sup (Y.reach_le (h.mem sym mem) ce T) (Y.im_le (h.mem sym mem _) T)]
    simp only [Space.reach, sup_assoc, sup_eq_right.2 (Y.im_mul_const_le _ ce T), mul_one]
  obtain ⟨I, _, ne, γ, mean⟩ := h.exists_mean sym mem
  refine ⟨I, ‹_›, ne, γ, fun g => ?_⟩
  have same {c} (x : c ∈ consts R) : Y.len (Y.reach (g • q) w c T) = Y.len (Y.reach q w c T) := by
    rw [Y.reach_eq, Y.reach_eq, ← strong.len g (s := fun i : Option κ => i.elim (q none * c) (q ·)) (w := w) _
      (Option.rec (mul_const_mem (h.mem sym mem _) x) (h.mem sym mem ·))]
    simp [iSup_option, sym.const g x]
  rw [this h, ← same ce, ← same (one_mem _), ← this (h.smul sym g)] at near
  replace mean := @mean g M.toSpace (w none + T)
  replace h := h.smul sym g
  simp only [← Pi.smul_apply g q] at mean
  clear same; generalize g • q = q at h near mean
  have mq := h.mem sym mem
  replace near : (M.G (M.im (q none) T) (M.reach q w (c * e) T)).toReal ≤ ε := by
    have eq {c} (x : c ∈ consts R) : M.len (M.reach q w c T) = M.mult * Y.len (Y.reach q w c T) := by
      simpa only [Space.reach_eq] using M.len_eq (s := fun i : Option κ => i.elim (q none * c) (q ·)) (w := w) _ (Option.rec (mul_const_mem (mq _) x) (mq ·))
    grw [this h, eq (one_mem _), eq ce, ← mul_sub, ← this h, le_abs_self M.mult, near, small]
  have l := congrArg₂ (· - ·) (mean (M.sources_Γ ..)) <| mean (X := (·.elim (M.Z T) fun k => M.Γ (w none + T - w k)))
    ⟨Option.rec (by simpa using M.le T) fun _ => le_rfl, Option.rec (fun u i j => M.times_le.2 fun _ m => M.const (u.const i j) m) fun _ u => M.kept_Γ u _⟩
  have diff {q : Option κ → R} (m : ∀ i, q i ∈ sec R (w i)) : M.len (⨆ i, M.times (q i) (M.Γ (w none + T - w i))) -
      M.len (⨆ i, M.times (q i) (i.elim (M.Z T) fun k => M.Γ (w none + T - w k))) = (M.G (M.im (q none) T) (M.rels q w T ⊔ M.times (q none) (M.Z T))).toReal := by
    have z := M.times_mono (s := q none) (M.le T)
    have := M.len_sup (sup_le (le_sup_left.trans (M.reach_le m x T)) (z.trans (M.im_le (m _) T))) (M.im_le (m _) T)
    rw [sup_assoc, sup_eq_right.2 z] at this
    simpa [iSup_option, Space.rels, sup_comm, sub_eq_iff_eq_add'] using this
  simp only [← mul_sub, ← Finset.sum_sub_distrib, diff mq, fun g => diff fun i => sym.sec g (mem i)] at l
  rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.2 fun _ _ => M.ne_top (M.im_le (sym.sec _ (mem _)) T)), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp),
    ENNReal.toReal_sum fun _ _ => M.ne_top (M.im_le (sym.sec _ (mem _)) T)]
  refine ENNReal.ofReal_le_ofReal (l.trans_le (mul_le_mul_of_nonneg_left ?_ (by simp)))
  grw [ENNReal.toReal_le_add (M.G.triangle _ (M.reach q w (c * e) T) _) (M.ne_top (M.im_le (mq _) T)) (M.ne_top (M.reach_le mq ce T)), near, add_comm]
  refine add_le_add_left (le_trans (ENNReal.toReal_mono (M.ne_top (M.im_le (const_mem e.mem) T)) ?_) 
    (M.len_const_mod (Const.incl R).toRingHom e (M.le T) le_rfl (M.const ·.mem) (M.const_smul_mem ·.mem)).le) _
  grw [Space.reach, M.G.sup_sup, M.G.self, zero_add, ← mul_assoc, Space.im, M.times_mul]
  exact (M.G.anti_right (M.times_le.2 <| by rintro _ ⟨ξ, m, rfl⟩; exact ⟨_, M.const ce m, by simp [mul_smul]⟩)).trans (M.G.map_le _ _ (M.times e (M.Z T)))

end FormsAsCovers.Blur
