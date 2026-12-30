import Gln.GaussianModel.Foundations.Motives.Recurrence.Balls
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Conjugates
import Gln.GaussianModel.Foundations.Galois.Roots.Specialisation

noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Finset Equiv Integers.Criterion
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {K : SubField L} {R S W : Set Site} {A I O I' O' X Y Z : L.Sub Unit} {r r' : ℝ} {β : Type*}

namespace Ball

theorem mono (h : Ball R X Y r I O) (l : S ⊆ R) (i : On S I) (o : On S O) : Ball S X Y r I O :=
  have k {D t I} (h : IsStep R D t I) : IsStep S (L := L) D t I := fun ε e =>
    have ⟨g, J, k, f, h⟩ := h ε e; ⟨g, J, k, fun i s m => f i s (l m), h⟩
  ⟨h.1, h.2, k h.3, k h.4, ⟨⟨i, h.5.1.2⟩, o, h.5.2.2⟩, ⟨i, h.6.1.2⟩, o, h.6.2.2⟩

theorem triangle (h : Ball S X Y r I O) (k : Ball S X Z r' I' O') (x : Thin S X) (y : On Sᶜ Y) (z : On Sᶜ Z) :
    (2 * r + 2 * r' < dist Y Z → I ≤ O') ∧ (dist Y Z + 2 * r < 2 * r' → I ≤ I') := by
  have parts := le_parts k.isCompl.1 (h.commute k.isCompl k.left (k.left.imp (fun v => ⟨v.1, rk_inf_pow (On.indep_compl v.1 y).symm⟩)
    fun v => ⟨v.1, rk_inf_pow (On.indep_compl v.1 y).symm⟩)).1
  have e {V} (v : Even S X V) : Even S Y V ∧ Even S Z V ∧ dist (Y ⊓ V) (Z ⊓ V) = dist Y Z * rk V :=
    have a := (On.indep_compl v.1 y).symm; have b := (On.indep_compl v.1 z).symm
    ⟨⟨v.1, rk_inf_pow a⟩, ⟨v.1, rk_inf_pow b⟩, by simpa using dist_inf_pow a b⟩
  refine ⟨fun l => ?_, fun l => ?_⟩
  · have v := (x.even h.left.1 k.left.1).2
    obtain ⟨a, b, d⟩ := e v
    have : rk (I ⊓ I') = 0 := (rk_nonneg _).antisymm' <| by
      nlinarith [h.near v a inf_le_left, k.near v b inf_le_right, dist_triangle_left (Y ⊓ (I ⊓ I')) (Z ⊓ (I ⊓ I')) (X ⊓ (I ⊓ I'))]
    simpa [rk_eq_zero.1 this] using parts
  · have v := (x.even h.left.1 k.left.2).2
    obtain ⟨a, b, d⟩ := e v
    have : rk (I ⊓ O') = 0 := (rk_nonneg _).antisymm' <| by
      nlinarith [h.near v a inf_le_left, k.far v b inf_le_right, dist_triangle (X ⊓ (I ⊓ O')) (Y ⊓ (I ⊓ O')) (Z ⊓ (I ⊓ O'))]
    simpa [rk_eq_zero.1 this] using parts

theorem exists_partition {Y I O : β → L.Sub Unit} (h : ∀ b, Ball S X (Y b) r (I b) (O b)) (x : Thin S X) (y : ∀ b, On Sᶜ (Y b)) (s : Finset β) :
    ∃ (Q : β → L.Sub Unit) (C : L.Sub Unit), (∀ b, Q b ≤ I b ∧ Even S X (Q b)) ∧ s.sup Q = s.sup I ∧ ∑ b ∈ s, rk (Q b) = rk (s.sup I) ∧
      IsCompl (s.sup I) C ∧ Even S X (s.sup I) ∧ Even S X C := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨⊥, ⊤, by simp [isCompl_bot_top]⟩
  | cons b s n ih =>
    obtain ⟨Q, C, q, e, sum, c, v⟩ := ih
    obtain ⟨i, o⟩ := (h b).commute c v (v.imp (fun v => ⟨v.1, rk_inf_pow (On.indep_compl v.1 (y b)).symm⟩)
      fun v => ⟨v.1, rk_inf_pow (On.indep_compl v.1 (y b)).symm⟩)
    replace i := le_parts c.1 i; replace o := le_parts c.1 o
    have old a (m : a ∈ s) : Function.update Q b (I b ⊓ C) a = Q a := Function.update_of_ne (ne_of_mem_of_not_mem m n) ..
    have eq : I b ⊓ C ⊔ s.sup I = I b ⊔ s.sup I := le_antisymm (by order) (sup_le (i.trans (by order)) le_sup_right)
    refine ⟨Function.update Q b (I b ⊓ C), O b ⊓ C, fun a => ?_, ?_⟩
    · obtain rfl | ne := eq_or_ne a b
      exacts [by simpa using (x.even (h a).left.1 v.2).2, by simpa [ne] using q a]
    simp only [sup_cons, sum_cons, Function.update_self, sup_congr rfl old, sum_congr rfl fun a m => congrArg rk (old a m), e, sum]
    refine ⟨eq, ?_, .of_le ?_ ((h b).isCompl.2.top_le.trans (sup_le (by order) (o.trans (by order)))), (x.even (h b).left.1 v.1).1, (x.even (h b).left.2 v.2).2⟩
    · rw [← rk_sup_add_inf, eq, inf_assoc, c.symm.inf_eq_bot]; simp
    · rw [← eq, inf_left_comm, sup_inf_assoc_of_le _ inf_le_right, c.inf_eq_bot]; exact (h b).isCompl.1.le_bot.trans' (by order)

end Ball

theorem Imitation.specialise (e : Imitation K S) (σ : SitedFieldEmbedding L Ω) {Z : Ω.Sub Unit} (n : Z ≠ ⊤)
    (z : ∀ {ι : Type} [Finite ι] {E : L.Sub ι}, On Sᶜ E → Even S (σ (e E)) Z) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (j : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding L Ω'), Agree K τ (j.comp σ) ∧
      ∀ {X : L.Sub Unit} {Y}, On Sᶜ X → On Sᶜ Y → σ (e X) ≤ Y ⊔ Z → τ X ≤ j Y := by
  obtain ⟨u, d⟩ := exists_missing e.countable
  obtain ⟨N, _, i, hi⟩ := exists_absorb Ω u
  have off {L : Lin} [Sited L] {ι : Type} [Finite ι] (X : L.Sub ι) : On Sᶜ (shift u X) := On.compl (on_shift u (on_univ X)) (by simpa using d)
  obtain ⟨α, hα⟩ : ∃ α : SitedFieldEmbedding Ω N, ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), α X = i (shift u X) :=
    ⟨⟨i.comp (shift u), by simp [hi, shift_perm]⟩, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : SitedFieldEmbedding L N, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), β X = i (σ (e (shift u X))) :=
    ⟨⟨i.comp (σ.toEmb.comp (e.compEmb (shift u) fun _ _ => off)), fun g X => by
      simp [hi, shift_perm, e.map_perm (off X) fun _ m => g.viaEmbedding_apply_of_notMem u _ (d.notMem_of_mem_left m)]⟩, fun _ => rfl⟩
  have o := (z (E := (⊤ : L.Sub Unit)) (by simp)).1
  obtain ⟨Ω', _, _, j, τ, H⟩ := Galois.specialise α β (Z := i Z) ((on_iff Set.countable_empty).2 fun g _ => by rw [hi, perm_via d o])
    (fun t => n (i.eq_iff.1 (t.trans i.map_top.symm)))
    (fun ι κ _ _ S X B x b => by
      have := rk_tens (On.indep (on_shift u x) (σ.on (e.on (off B) (on_shift u b))) <| Set.disjoint_union_right.2
        ⟨d.symm.mono_left (Set.image_subset_range ..), Set.disjoint_image_of_injective u.injective disjoint_compl_right⟩)
      rw [← i.rk_eq, tens, i.map_inf] at this
      simpa [hα, hβ, tens, e.rk_eq (off B)] using this)
    (fun ι _ X => by rw [hα, ← i.map_pow, ← i.map_inf, i.rk_eq, rk_inf_pow (On.indep_compl o (off X)).symm, i.rk_eq, Emb.rk_eq])
    fun ι _ B => by rw [hβ, ← i.map_pow, ← i.map_inf, i.rk_eq, (z (off B)).2]; simp [e.rk_eq (off B)]
  refine ⟨Ω', _, j, τ, fun ι _ X k => eq_of_le_of_rk_le ((H _ _).2 (le_sup_of_le_left ?_)) (by simp), fun {X Y} x y l => (H _ _).2 ?_⟩
  · obtain ⟨S, cS, o⟩ := exists_on X
    obtain ⟨g, f⟩ := Site.exists_extend cS u.injective.injOn
    rw [hα, hβ, e.fix (off X) (shift_eq o f ▸ K.perm_mem g k), map_shift]
  obtain ⟨T, t, cT, a⟩ := On.exists_countable x; obtain ⟨R, r, cR, b⟩ := On.exists_countable y
  obtain ⟨k, f⟩ := Site.exists_extend (cT.union cR) u.injective.injOn
  obtain ⟨g, fix, eq⟩ := Site.exists_glue₂ e.countable (cT.union cR) 1 k (Set.subset_compl_iff_disjoint_left.1 (Set.union_subset t r))
    (by simpa using d.mono_right (Set.image_congr f ▸ Set.image_subset_range ..))
  replace f s m := (eq s m).trans (f s m)
  simpa [hα, hβ, shift_eq (On.inl a) f, shift_eq (On.inr b) f, e.map_perm x fix, On.fixed o fix] using i.mono ((perm g).mono l)

structure Imitation.Mixed (e : Imitation K S) (W : Set Site) (A : L.Sub Unit) : Prop where
  countable : W.Countable
  disjoint : Disjoint S W
  on : On W A
  mixes : Mixes S W (e A) A 1 1
  near : ∀ η > 0, ∃ π > 0, Mixes S W (e A) A η π

namespace Imitation.Mixed
variable {e : Imitation K S} (h : e.Mixed W A) {σ τ : SitedFieldEmbedding L Ω}
include h

theorem off : On Sᶜ A := On.compl h.on h.disjoint

theorem triangle (a : Agree K σ τ) (b : Ball S (e A) A r I O) (b' : Ball S (e A) A r' I' O') :
    (2 * r + 2 * r' < dist (σ A) (τ A) → σ I ≤ τ O') ∧ (dist (σ A) (τ A) + 2 * r < 2 * r' → σ I ≤ τ I') :=
  (b.emb σ).triangle (a (e.mem h.off) ▸ b'.emb τ) (e.thin σ h.off h.off) (σ.on h.off) (τ.on h.off)

variable [Complete L] (pos : 0 < r)
include pos

theorem exists_ball' (small : r ≤ rk A) (l : S ⊆ R) (c : R.Countable) (d : Disjoint R W) :
    ∃ I O, Ball R (e A) A r I O ∧ On S I ∧ On S O ∧ 0 < rk I := by
  obtain ⟨π, p, near⟩ := h.near r pos
  obtain ⟨I, O, k, s, t, i, o, large⟩ := exists_steps h.mixes near (e.rk_eq h.off) (e.on h.off h.on) h.on l c h.countable d pos small
  have a {V} (v : On S V) : Even R A V := ⟨On.mono v l, rk_inf_pow (On.indep_compl v h.off).symm⟩
  exact ⟨I, O, ⟨e.rk_eq h.off, k, s, t, ⟨⟨(a i).1, (e.even h.off s l (.inr rfl) i h.off).2⟩, (a o).1, (e.even h.off t l (.inl rfl) o h.off).2⟩, a i, a o⟩,
    i, o, p.trans_le large⟩

theorem exists_ball (small : r ≤ rk A) : ∃ I O, Ball S (e A) A r I O ∧ 0 < rk I :=
  have ⟨I, O, b, _, _, p⟩ := h.exists_ball' pos small le_rfl e.countable h.disjoint; ⟨I, O, b, p⟩

theorem exists_bound (small : r ≤ rk A) : ∃ n : ℕ, ∀ {Ω : Lin} [Tensor Ω] (σ : ℕ → SitedFieldEmbedding L Ω), (∀ a b, Agree K (σ a) (σ b)) →
    ∃ b < n, ∃ a < b, dist (σ a A) (σ b A) ≤ 4 * r := by
  obtain ⟨I, O, b, p⟩ := h.exists_ball pos small
  obtain ⟨n, l⟩ := exists_lt_nsmul p 1
  refine ⟨n, fun σ a => ?_⟩
  by_contra! far
  suffices rk ((range n).sup (σ · I)) = n • rk I from l.not_ge (this ▸ rk_le_one _)
  clear l
  induction n with
  | zero => simp
  | succ n ih =>
    have := (b.emb (σ n)).isCompl.1.mono_right (Finset.sup_le (s := range n) fun i m =>
      (h.triangle (a i n) b b).1 (by linarith [far n n.lt_succ_self i (mem_range.1 m)]))
    simpa [this.eq_bot, range_add_one, ih fun b l => far b (by omega), add_mul, add_comm] using rk_sup_add_inf (σ n I) ((range n).sup (σ · I))

theorem exists_inclusion (small : 3 * r ≤ rk A) : ∃ (I O I₁ O₁ : L.Sub Unit) (k : Perm Site), Ball S (e A) A (3 * r) I O ∧ Ball S (e A) A r I₁ O₁ ∧
    On Sᶜ (perm k I₁) ∧ On Sᶜ (perm k O₁) ∧ e (perm k I₁) ≤ perm k O₁ ⊔ I := by
  obtain ⟨k, fix, d⟩ := exists_copy h.countable e.countable e.countable h.disjoint.symm
  have d' : Disjoint (k '' S) W := Site.image_of_fix fix ▸ Set.disjoint_image_of_injective k.injective h.disjoint
  have c := e.countable.union (e.countable.image k)
  have dR := h.disjoint.union_left d'
  have sub : S ⊆ k ⁻¹' (S ∪ k '' S) := fun s m => .inr ⟨s, m, rfl⟩
  obtain ⟨I, O, b, i, o, -⟩ := h.exists_ball' (by positivity) small Set.subset_union_left c dR
  obtain ⟨I₁, O₁, b₁, i₁, o₁, -⟩ := h.exists_ball' pos (by linarith) sub (c.preimage k.injective)
    (Set.disjoint_right.2 fun s m => by rw [Set.mem_preimage, fix s m]; exact dR.notMem_of_mem_right m)
  have i' := On.image i₁ k; have o' := On.image o₁ k
  have x : On Sᶜ (perm k (e A)) := On.compl (On.image (e.on h.off h.on) k) (by simp [Set.image_union, d, Site.image_of_fix fix, h.disjoint])
  refine ⟨I, O, I₁, O₁, k, b.mono Set.subset_union_left i o, b₁.mono sub i₁ o₁, On.compl i' d, On.compl o' d, ?_⟩
  have b' := b₁.copy k
  rw [k.image_preimage, On.fixed h.on fix] at b'
  have ex := e.fix x (K.perm_mem k (e.mem h.off))
  have tA : Thin (S ∪ k '' S) A := .of_on (On.compl h.on dR)
  have tB : Thin (S ∪ k '' S) (e A) := e.thin (.id L) h.off (On.compl h.on dR)
  have tX : Thin (S ∪ k '' S) (perm k (e A)) := fun V v => by
    simpa [← (perm k).rk_eq (e A ⊓ _)] using e.thin (.id L) h.off (T := Wᶜ) (by simpa using h.on)
      (on_compl_of_fix (g := k⁻¹) (On.compl v dR.symm) fun s m => Perm.inv_eq_iff_eq.2 (fix s m).symm)
  generalize perm k (e A) = X, perm k I₁ = I', perm k O₁ = O' at *
  have b₂ := b'.map e.toPartialRankEmbedding x h.off (On.compl i' d) (On.compl o' d) (fun v o => On.mono (e.on v o) (by simp))
    fun v g f => ⟨on_compl_of_fix v fun s m => f s (.inl m), e.map_perm v fun s m => f s (.inl m)⟩
  rw [ex] at b₂
  have vB {V} (v : On (k '' S) V) : Even (S ∪ k '' S) (e A) V := ⟨On.inr v, rk_inf_pow (On.indep (e.on h.off h.on) v (d.union_left d'.symm))⟩
  have vX {V} (v : On S V) : Even (S ∪ k '' S) X V := ⟨On.inl v, rk_inf_pow (On.indep_compl v x).symm⟩
  have vA {V} (v : Even (S ∪ k '' S) X V) : Even (S ∪ k '' S) A V := ⟨v.1, rk_inf_pow (On.indep h.on v.1 dR.symm)⟩
  have zero : e I' ⊓ I' ⊓ O = ⊥ := rk_eq_zero.1 <| (rk_nonneg _).antisymm' <| by
    have x := (tX.even (tX.even b₂.left.1 b'.left.1).2 (vX o)).2
    have y := (tB.even (tB.even b₂.right.1 (vB i')).2 b.left.2).2
    nlinarith [b₂.near x y (by order), b'.near x (vA x) (by order), b.far y (vA x) inf_le_right,
      dist_triangle_left (e A ⊓ (e I' ⊓ I' ⊓ O)) (A ⊓ (e I' ⊓ I' ⊓ O)) (X ⊓ (e I' ⊓ I' ⊓ O))]
  have p₁ := le_parts b'.isCompl.1 (b₂.commute b'.isCompl b'.left ⟨vB i', vB o'⟩).1
  have p₂ := le_parts b.isCompl.1 (b₂.commute b.isCompl ⟨vX i, vX o⟩ b.left).1
  have p₃ := le_parts b.isCompl.1 (b'.commute b.isCompl ⟨vX i, vX o⟩ b.right).1
  have cut {V} (p : V ≤ V ⊓ I ⊔ V ⊓ O) : (V ⊔ I) ⊓ O ≤ V := (inf_le_inf_right O (show V ⊔ I ≤ V ⊓ O ⊔ I from sup_le (p.trans (by order)) le_sup_right)).trans
    (by simp [sup_inf_assoc_of_le I (inf_le_right : V ⊓ O ≤ O), b.isCompl.inf_eq_bot])
  have : (I ⊔ O) ⊓ (e I' ⊓ I' ⊔ I) ≤ I := by
    rw [sup_inf_assoc_of_le O le_sup_right]
    exact sup_le le_rfl ((le_inf (le_inf ((cut p₂).trans' (by order)) ((cut p₃).trans' (by order))) inf_le_left).trans (zero.trans_le bot_le))
  rw [b.isCompl.sup_eq_top, top_inf_eq] at this
  exact p₁.trans (sup_le (le_sup_of_le_right (le_sup_left.trans this)) (le_sup_of_le_left inf_le_right))

theorem exists_cover (small : 3 * r ≤ rk A) {c : β → SitedFieldEmbedding L Ω} (a : ∀ b, Agree K (c b) σ) (s : Finset β)
    (all : ∀ (Ω' : Lin) [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding L Ω'), Agree K τ (j.comp σ) → ∃ b ∈ s, dist (j (c b A)) (τ A) ≤ r) :
    ∃ I O, Ball S (e A) A (3 * r) I O ∧ s.sup (c · I) = ⊤ := by
  obtain ⟨I, O, I₁, O₁, k, b, b₁, i, o, l⟩ := h.exists_inclusion pos small
  obtain ⟨I₀, O₀, b₀, p⟩ := h.exists_ball (r := r / 3) (by positivity) (by linarith)
  refine ⟨I, O, b, by_contra fun n => ?_⟩
  obtain ⟨Ω', _, j, τ, same, H⟩ := e.specialise σ n fun o => sup_induction even_bot (fun _ u _ v => ((e.thin σ o o).even u v).1) fun t _ => by
    have v := e.even h.off b.inner le_rfl (.inr rfl) b.left.1.1 o
    exact ⟨(c t).on v.1, by simp only [← a t (e.mem o), ← Lax.map_pow, ← Hom.map_inf, Emb.rk_eq, v.2]⟩
  obtain ⟨t, m, near⟩ := all Ω' j τ same
  have far := H i ((c t).on o) (by
    rw [← a t (e.mem i)]; exact ((c t).mono l).trans ((Hom.map_sup ..).trans_le (sup_le_sup_left (le_sup (f := (c · I)) m) _)))
  simp only [SitedFieldEmbedding.map_perm, Emb.le_iff] at far
  have := (b₁.emb (j.comp (c t))).isCompl.1 ((h.triangle (σ := j.comp (c t)) (fun _ _ _ _ => rfl) b₀ b₁).2 (by rw [dist_self]; linarith))
    (((h.triangle (σ := j.comp (c t)) (τ := τ) (fun _ _ _ k => by simp [same k, a t k]) b₀ b₁).2 (by rw [SitedFieldEmbedding.comp_apply]; linarith)).trans far)
  exact p.not_ge (by simpa using rk_mono this)

end Imitation.Mixed
end GaussianFoundations.Motives.Recurrence
