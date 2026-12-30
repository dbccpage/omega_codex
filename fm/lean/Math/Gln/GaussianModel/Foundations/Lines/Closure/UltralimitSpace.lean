import Gln.GaussianModel.Foundations.Lines.Closure.Specialisation

noncomputable section
namespace GaussianFoundations.NewPoints
open Galois Lin.Sub Equiv Filter Topology
open Lines (halves leftHalf rightHalf isCompl_halves)
variable {Ω : Lin} [Tensor Ω] {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] [Finite α]

def onLeft (σ : Site ↪ Site) : Site ↪ Site := (halves.symm.toEmbedding.trans (σ.sumMap (.refl _))).trans halves.toEmbedding
@[inherit_doc onLeft] def half : Perm Site →* Perm Site := .mk' (fun g => halves.permCongr (g.sumCongr 1)) fun g h => by
  ext s; obtain ⟨_ | _, rfl⟩ := halves.surjective s <;> simp

@[simp] theorem onLeft_left (σ s) : onLeft σ (leftHalf s) = leftHalf (σ s) := by simp [onLeft, leftHalf]
@[simp] theorem onLeft_right (σ s) : onLeft σ (rightHalf s) = rightHalf s := by simp [onLeft, rightHalf]
@[simp] theorem half_left (g s) : half g (leftHalf s) = leftHalf (g s) := by simp [half, leftHalf]
@[simp] theorem half_right (g s) : half g (rightHalf s) = rightHalf s := by simp [half, rightHalf]

theorem forall_halves {p : Site → Prop} : (∀ s, p s) ↔ (∀ s, p (leftHalf s)) ∧ ∀ s, p (rightHalf s) := halves.surjective.forall.trans Sum.forall

theorem perm_half_fst (g) (X : Ω.Sub ι) : perm (half g) (fst X) = fst (perm g X) :=
  ((isShift_perm _).comp isShift_fst).congr (isShift_fst.comp (isShift_perm g)) (on_univ X) (by simp)

theorem perm_half_right (g) {X : Ω.Sub ι} (o : On (.range rightHalf) X) : perm (half g) X = X := On.fixed o (by simp)

theorem indep_fst (X : Ω.Sub ι) {Y : Ω.Sub κ} (o : On (.range rightHalf) Y) : Indep (fst X) Y := On.indep (on_fst X) o isCompl_halves.disjoint

variable (Ω) in
abbrev halfSited : Sited Ω := ⟨fun g => perm (half g), by simp, by simp [perm_mul], fun X =>
  let ⟨_, c, o⟩ := exists_on X; ⟨_, c.preimage leftHalf.injective, fun g f => On.fixed o (forall_halves.2 (by simpa using f))⟩⟩

variable (Ω α) in
structure Factor extends Subquot Ω α where
  on_bot : On (.range rightHalf) bot
  on_top : On (.range rightHalf) top

namespace Factor
variable (B : Factor Ω α)

theorem on_empty {X : Ω.Sub ι} (o : On (.range rightHalf) X) : @On Ω (halfSited Ω) ∅ _ _ X := ⟨∅, le_rfl, by simp, fun g _ => perm_half_right g o⟩

instance : Sited B.lin := @subquotSited Ω α _ (halfSited Ω) B.toSubquot (on_empty B.on_bot) (on_empty B.on_top)

theorem lift_perm (g) (Y : B.lin.Sub ι) : B.lift (perm g Y) = perm (half g) (B.lift Y) :=
  @lift_induce_perm Ω ι α _ _ (halfSited Ω) B.toSubquot (on_empty B.on_bot) (on_empty B.on_top) g Y

theorem perm_induce (g) (X : Ω.Sub (ι × α)) : perm g (B.induce X) = B.induce (perm (half g) X) := by
  rw [← B.lift_inj, lift_perm]; simp [B.lift_induce, perm_half_right, B.on_bot, B.on_top]

theorem rk_lax (X : Ω.Sub ι) : rk (B.lax (fst X)) = rk X := mul_left_cancel₀ B.size_pos.ne' (by
  rw [B.lax_apply, B.rk_induce, ← tens, ← tens, rk_tens (indep_fst X B.on_top), rk_tens (indep_fst X B.on_bot), Subquot.size, Emb.rk_eq]; ring)

theorem exists_flat : ∃ i : SitedFieldEmbedding Ω B.lin, Flat i ∧ ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), i X = B.lax (fst X) := by
  obtain ⟨i, e⟩ := exists_emb_of_sup (fun X => B.lax (fst X)) B.rk_lax (fun l => B.lax.le_comap (fst.le_comap l)) fun X Y => by
    simp only [← B.lift_inj, B.lift_sup, B.lax_apply, B.lift_induce, Hom.map_sup]
    rw [← tens, sup_tens (indep_fst X B.on_top) (indep_fst Y B.on_top)]; exact sup_sup_distrib_right ..
  let j : SitedFieldEmbedding Ω B.lin := ⟨i, fun g X => by simp [e, B.lax_apply, perm_induce, perm_half_fst]⟩
  refine ⟨j, fun ι _ X κ _ Y d => ?_, e⟩
  obtain ⟨U, T, u, t, d, x, y⟩ := d.exists_countable
  obtain ⟨V, v, o⟩ := exists_on (B.lift Y)
  obtain ⟨g, f, off⟩ := Site.exists_move_off t (v.preimage leftHalf.injective) u d.symm
  replace x : On (leftHalf '' U) (fst X) := by
    obtain ⟨k, q⟩ := Site.exists_extend u leftHalf.injective.injOn
    rw [isShift_fst.eq (j.on_iff.1 x) q, ← Set.image_congr q]; exact On.image (j.on_iff.1 x) k
  have ind : Indep (fst X) (B.lift Y) := by
    rw [← On.fixed y f, lift_perm]
    refine On.indep x (On.image o _) (Set.disjoint_right.2 (Set.forall_mem_image.2 (forall_halves.2 ⟨fun s m => ?_, ?_⟩)))
    · simpa using Set.disjoint_right.1 off ⟨s, m, rfl⟩
    · simp only [half_right]; simp [leftHalf, rightHalf]
  have key (Y : B.lin.Sub κ) : rk (((fst X).left κ).left α ⊓ B.lift (Y.right ι)) = rk ((fst X).tens (B.lift Y)) := by
    rw [← rk_reindex (.prodAssoc ι κ α), reindex_inf, lift_right, tens]; congr 2; ext; simpa using forall_comm
  have h := B.rk_induce (B.lift (Y.right ι) ⊓ ((fst X).left κ).left α)
  rw [B.induce_inf (B.le_lift _), B.induce_lift, ← B.lax_apply, Lax.map_left, inf_comm, ← tens, inf_comm (B.lift _), inf_assoc, inf_assoc,
    inf_eq_left.2 (B.lift_le (Y.right ι)), inf_eq_right.2 (B.le_lift (Y.right ι)), key, rk_tens ind, ← B.lift_bot, ← right_bot, key,
    B.lift_bot, rk_tens (indep_fst X ((On _).right B.on_bot)), B.rk_lift, rk_right, Emb.rk_eq, ← e] at h
  exact mul_left_cancel₀ B.size_pos.ne' (h.trans (by rw [Emb.rk_eq]; ring))

theorem excess_induce₂ (X Y : Ω.Sub (ι × α)) : exc (B.induce X) (B.induce Y) = exc (X ⊓ B.top.right ι) (Y ⊔ B.bot.right ι) / B.size := by
  rw [eq_div_iff B.size_pos.ne', mul_comm, ← B.excess_subquotient_lift, exc, B.lift_induce X, sup_assoc, sup_eq_right.2 (B.le_lift (B.induce Y)), ← exc, B.lift_induce',
    excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, inf_right_comm]

theorem tens_le {X : Ω.Sub (ι × α)} {U : Ω.Sub κ} (d : Indep X (fst U)) (e : ι × κ ≃ μ) :
    ((B.induce X).tens (B.lax (fst U))).reindex e ≤ B.induce ((X.tens (fst U)).comap (.pull fun p => (e (p.1.1, p.2), p.1.2))) := by
  intro x m
  simp only [mem_reindex, mem_tens] at m
  choose t u q using fun i => B.mem_induce.1 (m.2 i)
  obtain rfl : B.cls (fun p => t (e.symm p).1 (e.symm p).2) = x := funext fun p => (congrFun (q _) (e.symm p).2).trans (by simp)
  have : (fun p => (t p.1.1 p.2).1 p.1.2) ∈ (X ⊔ B.bot.right ι).tens (fst U) := mem_tens.2 ⟨fun k =>
    (B.cls_mem_induce (t := (t · k))).1 (by convert m.1 k using 1; exact funext fun i => congrFun (q i) k), fun p => mem_left.1 (u p.1) p.2⟩
  rw [sup_tens d (indep_fst U ((On _).right B.on_bot)).symm, mem_sup_iff_sub] at this
  obtain ⟨y, a, b⟩ := this
  refine B.cls_mem_induce.2 (mem_sup_iff_sub.2 ⟨fun p => y (((e.symm p.1).1, p.2), (e.symm p.1).2), by simpa using a, mem_right.2 fun p => ?_⟩)
  exact mem_right.1 ((mem_tens.1 b).1 (e.symm p).2) (e.symm p).1

end Factor

variable {α : ℕ → Type} [∀ n, Finite (α n)] (B : ∀ n, Factor Ω (α n))

structure Mean where
  N : Lin
  [sited : Sited N]
  i : SitedFieldEmbedding Ω N
  flat : Flat i
  lim {ι : Type} [Finite ι] : (∀ n, Ω.Sub (ι × α n)) → N.Sub ι
  old {ι : Type} [Finite ι] (X : Ω.Sub ι) : i X = lim fun _ => (fst X).left _
  perm_lim {ι : Type} [Finite ι] (g) (X : ∀ n, Ω.Sub (ι × α n)) : perm g (lim X) = lim fun n => perm (half g) (X n)
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X Y : ∀ n, Ω.Sub (_ × α n)} :
    (∀ n, X n ≤ (Y n).comap (f.left _)) → lim X ≤ (lim Y).comap f
  inf_le {ι : Type} [Finite ι] {X Y Z : ∀ n, Ω.Sub (ι × α n)} :
    (∀ n, (X n ⊔ (B n).bot.right ι) ⊓ Y n ⊓ (B n).top.right ι ≤ Z n ⊔ (B n).bot.right ι) → lim X ⊓ lim Y ≤ lim Z
  tendsto_excess₂ {ι : Type} [Finite ι] (X Y : ∀ n, Ω.Sub (ι × α n)) :
    Tendsto (fun n => exc (X n ⊓ (B n).top.right ι) (Y n ⊔ (B n).bot.right ι) / (B n).size) (hyperfilter ℕ) (𝓝 (exc (lim X) (lim Y)))
  tens_le {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X : ∀ n, Ω.Sub (ι × α n)} {U : Ω.Sub κ} (e : ι × κ ≃ μ) : (∀ n, Indep (X n) (fst U)) →
    ((lim X).tens (i U)).reindex e ≤ lim fun n => ((X n).tens (fst U)).comap (.pull fun p => (e (p.1.1, p.2), p.1.2))

attribute [instance] Mean.sited

instance : Nonempty (Mean B) := by
  obtain ⟨N, _, Λ, _⟩ := Ultra.exists_sited (hyperfilter ℕ) fun n => (B n).lin
  choose i flat e using fun n => (B n).exists_flat
  let j : SitedFieldEmbedding Ω N := ⟨Λ.limEmb (fun n => (i n).toEmb) fun _ => trivial, by simp⟩
  have old {ι : Type} [Finite ι] (X : Ω.Sub ι) : j X = Λ.lim fun n => i n X := rfl
  refine ⟨N, j, fun ι _ X κ _ Y ⟨S, x, y⟩ => ?_, fun X => Λ.lim fun n => (B n).induce (X n), by simp [old, e, Subquot.lax_apply],
    by simp [← Factor.perm_induce], fun {_ _ _ _ f _ _} h => ?_, fun {ι _ X Y Z} h => ?_, fun X Y => ?_, fun q d => ?_⟩
  · obtain ⟨Y, rfl⟩ := Λ.surjective Y
    obtain ⟨g, h, T, a, b, o⟩ := Λ.exists_apart trivial trivial x y
    rw [old, ← a, ← b, ← Λ.lim_tens trivial trivial]
    exact tendsto_nhds_unique ((Λ.tendsto_rk _).congr fun n => (flat n X).perm g ⟨T, o n⟩) ((Λ.tendsto_rk _).mul (Λ.tendsto_rk _))
  · rw [← Λ.lim_comap f trivial]
    exact Λ.lim_mono (.of_forall fun n => (B n).induce_le_comap fun x m => by simpa using h n m)
  · rw [← Λ.lim_inf trivial trivial]
    refine Λ.lim_mono (.of_forall fun n x m => ?_)
    obtain ⟨t, y, rfl⟩ := (B n).mem_induce.1 m.2
    exact (B n).cls_mem_induce.2 (h n ⟨⟨(B n).cls_mem_induce.1 m.1, y⟩, (B n).flat_mem t⟩)
  · exact (Λ.tendsto_excess₂ ..).congr fun n => (B n).excess_induce₂ ..
  · rw [old, ← Λ.lim_tens trivial trivial, ← Λ.lim_reindex q trivial]
    exact Λ.lim_mono (.of_forall fun n => by rw [e]; exact (B n).tens_le (d n) q)

namespace Mean
variable {B} (M : Mean B) {X Y : ∀ n, Ω.Sub (ι × α n)}

theorem mono (h : ∀ n, X n ⊓ (B n).top.right ι ≤ Y n) : M.lim X ≤ M.lim Y :=
  (inf_idem _).ge.trans (M.inf_le fun n _ m => mem_sup.2 ⟨_, h n ⟨m.1.2, m.2⟩, 0, zero_mem _, add_zero _⟩)

theorem shift {σ : Site ↪ Site} {s : Emb M.N M.N} {t : Emb Ω Ω} (h : IsShift σ s) (k : IsShift (onLeft σ) t) (X : ∀ n, Ω.Sub (ι × α n)) :
    s (M.lim X) = M.lim fun n => t (X n) := by
  obtain ⟨S, c, o⟩ := exists_on (M.lim X)
  obtain ⟨V, v, x⟩ := exists_on_family X
  obtain ⟨g, e⟩ := Site.exists_extend (c.union (v.preimage leftHalf.injective)) σ.injective.injOn
  rw [h.eq o fun s m => e s (.inl m), perm_lim]
  exact congrArg _ (funext fun n => (k.eq (x n) (forall_halves.2 ⟨fun s m => by simpa using e s (.inr m), by simp⟩)).symm)

end Mean
end GaussianFoundations.NewPoints
