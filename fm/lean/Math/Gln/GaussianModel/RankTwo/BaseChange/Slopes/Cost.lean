import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Defs
import Gln.GaussianModel.Foundations.Slopes.Degree

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {k : SubField Ω} {X Y C : Ω.Sub ι} {B Q : Ω.Sub Unit} {Λ c d : ℝ} {R T : Set Site}

class Plenty (k : SubField Ω) : Prop where
  rich : k.Rich
  old {ι : Type} [Finite ι] (X : Ω.Sub ι) : old k X

theorem exists_keeping (t : T.Countable) (r : R.Countable) (Z : Ω.Sub ι) : ∃ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) ∧ On (T ∪ Rᶜ) (perm g Z) :=
  let ⟨g, _, f, _, _, d, o⟩ := exists_perm_fresh t r Z
  ⟨g, f, On.mono o (Set.union_subset_union_right _ d.subset_compl_left)⟩

theorem off_of_keeping {g : Equiv.Perm Site} (f : ∀ s ∈ T, g s = s) (o : On Tᶜ X) (o' : On (T ∪ Rᶜ) (perm g X)) : On Rᶜ (perm g X) := by
  have := On.image o g
  rw [Equiv.image_compl, Site.image_of_fix f] at this
  exact On.mono (On.inter this o') fun _ h => h.2.resolve_left h.1

omit [Tensor Ω] in
theorem class_prod_iff {P : Class Ω} {Z : Ω.Sub κ} : P (X.prod Z) ↔ P X ∧ P Z :=
  ⟨fun h => ⟨by simpa using P.map (f := .fst) h, by simpa using P.map (f := .snd) h⟩, fun h => P.prod h.1 h.2⟩

theorem sup_pow_le (f : Mat ι κ) (Q : Ω.Sub Unit) : (Q.pow ι).map f ≤ Q.pow κ := map_le_iff.2 (by simpa using comap_inf_pow ⊤ Q f)

theorem excess_inf_comap_add_excess_map_sup_le (f : Mat ι κ) (N K : Ω.Sub ι) (N' K' : Ω.Sub κ) :
    exc (N ⊓ N'.comap f) (K ⊓ K'.comap f) + exc (N.map f ⊔ N') (K.map f ⊔ K') ≤ exc N K + exc N' K' := by
  have a : rk (N ⊓ K ⊓ (N' ⊓ K').comap f) ≤ rk (N ⊓ N'.comap f ⊓ (K ⊓ K'.comap f)) := rk_mono (by rw [Lin.Sub.comap_inf, inf_inf_inf_comm])
  have b : rk ((N ⊓ K).map f ⊔ N' ⊓ K') ≤ rk ((N.map f ⊔ N') ⊓ (K.map f ⊔ K')) := rk_mono (le_inf (by gcongr <;> simp) (by gcongr <;> simp))
  simp only [excess_eq_rank_sub_rank_inf₂]
  linarith [rk_fibre f N N', rk_fibre f (N ⊓ K) (N' ⊓ K')]

theorem rawHull_fibre (l : 0 ≤ Λ) (f : Mat ι κ) (N A : Ω.Sub ι) (N' A' : Ω.Sub κ) :
    rawHull k Λ (N ⊓ N'.comap f) (A ⊓ A'.comap f) + rawHull k Λ (N.map f ⊔ N') (A.map f ⊔ A') ≤ rawHull k Λ N A + rawHull k Λ N' A' := by
  refine sub_le_iff_le_add.1 (le_rawHull fun K c => sub_le_comm.1 (le_rawHull fun K' c' => ?_))
  linear_combination rawHull_le (N := N ⊓ N'.comap f) (A := A ⊓ A'.comap f) l (k.inf c (k.comap (f := f) c')) +
    rawHull_le (N := N.map f ⊔ N') (A := A.map f ⊔ A') l (Class.sup _ (k.map (f := f) c) c') + excess_inf_comap_add_excess_map_sup_le f N K N' K' + Λ * excess_inf_comap_add_excess_map_sup_le f K A K' A'

theorem le_mul_rawHull {N A : Ω.Sub ι} (c0 : 0 ≤ c) (h : ∀ K, k K → d ≤ c * (exc N K + Λ * exc K A)) : d ≤ c * rawHull k Λ N A := by
  obtain rfl | c0 := c0.eq_or_lt
  exacts [by simpa using h _ k.top, (div_le_iff₀' c0).1 (le_rawHull fun K m => (div_le_iff₀' c0).2 (h K m))]

theorem excess_sup_pow_of_indep (i : Indep X B) (j : Indep X Q) : exc (X ⊔ B.pow ι) (X ⊔ Q.pow ι) = (Nat.card ι - rk X) * exc B Q := by
  rw [exc, ← sup_sup_distrib_left, ← Lin.Sub.pow_sup, rk_sup_pow (i.sup_right j), rk_sup_pow j, exc]; ring

theorem rawHull_pow (l : 0 ≤ Λ) (B : Ω.Sub Unit) : rawHull k Λ ⊤ (B.pow ι) = Nat.card ι * rawHull k Λ ⊤ B := by
  classical
  refine le_antisymm (le_mul_rawHull (by positivity) fun K c => (rawHull_le l (Class.pow _ c)).trans_eq ?_) ?_
  · rw [← Lin.Sub.pow_top, excess_pow, excess_pow]; ring
  have := Fintype.ofFinite ι
  have H (s : Finset ι) : rawHull k Λ (s.inf fun a => ker (.pull fun _ : Unit => a)) (B.pow ι) + s.card * rawHull k Λ ⊤ B ≤ rawHull k Λ ⊤ (B.pow ι) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s n ih =>
      have := (add_le_add (unnormalisedHull_mono l le_rfl (inf_comm ..).le inf_le_left) (unnormalisedHull_mono (N := ⊤) (A := B) l le_rfl ?_ ?_)).trans
        (rawHull_fibre (k := k) l (.pull fun _ : Unit => a) (s.inf fun a => ker (.pull fun _ : Unit => a)) (B.pow ι) ⊥ ⊥)
      · rw [unnormalisedHull_eq_zero (Class.bot _) l le_rfl] at this
        rw [Finset.inf_cons, Finset.card_cons]; push_cast; linarith
      · refine le_sup_of_le_left fun x _ => ⟨Pi.single a (x ()), mem_finsetInf.2 fun b m => ?_, by simp⟩
        simp [funext_iff, ne_of_mem_of_not_mem m n]
      · simpa using sup_pow_le (.pull fun _ : Unit => a) B
  simpa using (le_add_of_nonneg_left (unnormalisedHull_nonneg l)).trans (H .univ)

variable [Complete Ω]

theorem rawHull_const_sup (l : 0 ≤ Λ) (c : k C) (i : Indep C B) : rawHull k Λ ⊤ (C ⊔ B.pow ι) ≤ (Nat.card ι - rk C) * rawHull k Λ ⊤ B := by
  have m := isMinimiser k.top l B
  have j := (indep_minimiser (k := k) (N := ⊤) l .top_left i.symm).symm
  have := excess_sup_pow_of_indep (Indep.top_right (X := C)) j
  rw [Lin.Sub.pow_top, sup_top_eq] at this
  exact (rawHull_le l (Class.sup _ c (Class.pow _ m.mem))).trans_eq (by rw [this, excess_sup_pow_of_indep j i, m.eq]; ring)

theorem rawHull_sup_const (l : 0 ≤ Λ) (c : k Q) (i : Indep X Q) : rawHull k Λ ⊤ (X ⊔ Q.pow ι) ≤ (1 - rk Q) * rawHull k Λ ⊤ X := by
  have m := isMinimiser k.top l X
  have j := indep_minimiser (k := k) (N := ⊤) l .top_left i
  have := excess_sup_pow₂ .top_left j
  rw [top_sup_eq] at this
  exact (rawHull_le l (Class.sup _ m.mem (Class.pow _ c))).trans_eq (by rw [this, excess_sup_pow₂ j i, m.eq]; ring)

variable [Plenty k]

variable (k) in
theorem exists_compl {Z : Ω.Sub κ} (i : Indep X Z) : ∃ C, k C ∧ Indep C Z ∧ IsCompl X C ∧ rk C = Nat.card ι - rk X := by
  obtain ⟨C, c, h⟩ := Plenty.rich.exists_isCompl (Plenty.old (k := k) X)
  obtain ⟨g, e, j⟩ := exists_away i C
  have a := congr(perm g $h.inf_eq_bot); have b := congr(perm g $h.sup_eq_top)
  simp only [Hom.map_inf, Hom.map_sup, e, Lax.map_top, Lax.map_bot] at a b
  exact ⟨_, k.perm_mem g c, j, .of_eq a b, by have := rk_sup_add_inf X (perm g C); rw [a, b, rk_top, rk_bot] at this; linarith⟩

theorem le_rawHull_right (l : 0 ≤ Λ) (i : Indep X B) : (Nat.card ι - rk X) * rawHull k Λ ⊤ B ≤ rawHull k Λ ⊤ (X ⊔ B.pow ι) := by
  obtain ⟨C, c, j, h, r⟩ := exists_compl k i
  have s := (le_add_of_nonneg_left (unnormalisedHull_nonneg l)).trans (unnormalisedHull_submodular (k := k) l ⊤ (X ⊔ B.pow ι) ⊤ (C ⊔ B.pow ι))
  rw [← inf_sup_pow i j, h.inf_eq_bot, bot_sup_eq, inf_idem, rawHull_pow l] at s
  linarith [r ▸ rawHull_const_sup l c j]

theorem le_rawHull_left (l : 0 ≤ Λ) (i : Indep X B) : (1 - rk B) * rawHull k Λ ⊤ X ≤ rawHull k Λ ⊤ (X ⊔ B.pow ι) := by
  obtain ⟨C, c, j, h, r⟩ := exists_compl k i.symm
  have s := (le_add_of_nonneg_left (unnormalisedHull_nonneg l)).trans (unnormalisedHull_submodular (k := k) l ⊤ (X ⊔ B.pow ι) ⊤ (X ⊔ C.pow ι))
  rw [Nat.card_unique, Nat.cast_one] at r
  have e := excess_sup_pow_of_indep i j.symm
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, h.inf_eq_bot, rk_bot, rk_sup_pow i] at e
  rw [← eq_of_le_of_rk_le (le_inf (le_sup_left (b := B.pow ι)) (le_sup_left (a := X) (b := C.pow ι))) (by linarith), inf_idem] at s
  linarith [r ▸ rawHull_sup_const l c j.symm]

variable (k) in
structure Gauge (u v : ℝ) (t : ∀ {ι : Type} [Finite ι], Ω.Sub ι → ℝ) : Prop where
  bot : t (⊥ : Ω.Sub Unit) = 0
  fibre {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : Ω.Sub ι) (Z : Ω.Sub κ) : t (X ⊓ Z.comap f) + t (X.map f ⊔ Z) ≤ t X + t Z
  le_add {ι : Type} [Finite ι] (X Y : Ω.Sub ι) : t Y ≤ t X + u * exc X Y + v * exc Y X
  perm {ι : Type} [Finite ι] (g) (X : Ω.Sub ι) : t (perm g X) = t X
  const_sup {ι : Type} [Finite ι] {C : Ω.Sub ι} {B} : k C → Indep C B → t (C ⊔ pow ι B) ≤ (Nat.card ι - rk C) * t B
  sup_const {ι : Type} [Finite ι] {X : Ω.Sub ι} {Q} : k Q → Indep X Q → t (X ⊔ pow ι Q) ≤ (1 - rk Q) * t X
  le_right {ι : Type} [Finite ι] {X : Ω.Sub ι} {B} : Indep X B → (Nat.card ι - rk X) * t B ≤ t (X ⊔ pow ι B)
  le_left {ι : Type} [Finite ι] {X : Ω.Sub ι} {B} : Indep X B → (1 - rk B) * t X ≤ t (X ⊔ pow ι B)

def Frames.IsLimit (𝓐 : Frames k ⊤) (u y : ℝ) (t : ∀ {ι : Type} [Finite ι], Ω.Sub ι → ℝ) : Prop := ∃ l ≤ 𝓐.pad y, l.NeBot ∧
  ∀ {ι : Type} [Finite ι] (Y : Ω.Sub ι), Tendsto (fun P : Pad Ω => P.cost k (y + u) Y) l (𝓝 (y * (Nat.card ι - rk Y) + t Y))

theorem Frames.IsLimit.gauge {𝓐 : Frames k ⊤} {u y : ℝ} {t} (h : 𝓐.IsLimit u y @t) (u0 : 0 ≤ u) (y0 : 0 < y) : Gauge k u y @t := by
  obtain ⟨l, le, _, T⟩ := h
  have p (P : Pad Ω) : 0 ≤ (y + u) * P.κ := mul_nonneg (by positivity) P.κ_pos.le
  have q (P : Pad Ω) := mul_pos P.κ_pos P.r_pos
  have ind {ι : Type} [Finite ι] (Y : Ω.Sub ι) := (𝓐.indep y Y).filter_mono le
  refine ⟨?_, fun f X Z => ?_, fun X Y => ?_, fun g X => ?_, fun {ι _ C B} c i => ?_, fun {ι _ X Q} c i => ?_, fun {ι _ X B} i => ?_, fun {ι _ X B} i => ?_⟩
  · simpa [rk_bot] using tendsto_nhds_unique (T (⊥ : Ω.Sub Unit)) ((𝓐.tendstoCostBot₂ y0 (by linarith)).mono_left le)
  · have := le_of_tendsto_of_tendsto ((T (X ⊓ Z.comap f)).add (T (X.map f ⊔ Z))) ((T X).add (T Z)) <| ((ind X).and (ind Z)).mono fun P ⟨i, j⟩ => by
      simp only [Pad.cost, ← add_div, div_le_div_iff_of_pos_right (q P)]
      refine le_trans (add_le_add (unnormalisedHull_mono (p P) le_rfl (by simp) ?_) (unnormalisedHull_mono (p P) le_rfl (by simp) ?_)) (rawHull_fibre (p P) f ..)
      · rw [comap_sup_pow j, inf_sup_pow i (by indep)]
      · grw [Lin.Sub.map_sup, sup_pow_le]; order
    linear_combination this + y * rk_fibre f X Z
  · have := le_of_tendsto_of_tendsto (T Y) ((T X).add_const ((y + u) * exc X Y)) <| ((ind X).and (ind Y)).mono fun P ⟨i, j⟩ => by
      simp only [Pad.cost, div_add' _ _ _ (q P).ne', div_le_div_iff_of_pos_right (q P)]
      exact (unnormalisedHull_le_add_kernel (p P) _ _ (X ⊔ P.A.pow _)).trans_eq (by rw [excess_sup_pow₂ i j, Pad.r]; ring)
    linear_combination this - y * excess_swap₂ X Y
  · have := tendsto_nhds_unique (T (perm g X)) <| (T X).congr' <| by
      obtain ⟨R, c, o⟩ := exists_on X
      filter_upwards [le (𝓐.off y (c.union (c.image g)))] with P a
      obtain ⟨U, d, c', a⟩ := On.exists_countable a
      rw [Set.subset_compl_iff_disjoint_left, Set.disjoint_union_left] at d
      obtain ⟨σ, e, e'⟩ := Site.exists_glue₂ c c' g 1 d.1 (by simpa using d.2)
      rw [Pad.cost, ← unnormalisedHull_perm σ]
      simp [Pad.cost, On.congr o e, On.congr a e']
    simpa using this
  · have := le_of_tendsto_of_tendsto (T (C ⊔ B.pow ι)) ((T B).const_mul (Nat.card ι - rk C)) <| (ind C).mono fun P j => by
      simp only [Pad.cost, ← mul_div_assoc, div_le_div_iff_of_pos_right (q P), sup_assoc, ← Lin.Sub.pow_sup, pow_unit]
      exact rawHull_const_sup (p P) c (i.sup_right j)
    simp only [rk_sup_pow i, Nat.card_unique, Nat.cast_one] at this
    linarith
  · have := le_of_tendsto_of_tendsto (T (X ⊔ Q.pow ι)) ((T X).const_mul (1 - rk Q)) <| (ind Q).mono fun P j => by
      simp only [Pad.cost, ← mul_div_assoc, div_le_div_iff_of_pos_right (q P), sup_right_comm X (Q.pow ι)]
      exact rawHull_sup_const (p P) c (have := j.symm; by indep)
    rw [rk_sup_pow i] at this
    linarith
  · have := le_of_tendsto_of_tendsto ((T B).const_mul (Nat.card ι - rk X)) (T (X ⊔ B.pow ι)) <| (ind X).mono fun P j => by
      simp only [Pad.cost, ← mul_div_assoc, div_le_div_iff_of_pos_right (q P), sup_assoc, ← Lin.Sub.pow_sup, pow_unit]
      exact le_rawHull_right (p P) (i.sup_right j)
    simp only [rk_sup_pow i, Nat.card_unique, Nat.cast_one] at this
    linarith
  · have := le_of_tendsto_of_tendsto ((T X).const_mul (1 - rk B)) (T (X ⊔ B.pow ι)) <| (ind B).mono fun P j => by
      simp only [Pad.cost, ← mul_div_assoc, div_le_div_iff_of_pos_right (q P), sup_right_comm X (B.pow ι)]
      exact le_rawHull_left (p P) (have := j.symm; by indep)
    rw [rk_sup_pow i] at this
    linarith

end RankTwoForms.Slopes
