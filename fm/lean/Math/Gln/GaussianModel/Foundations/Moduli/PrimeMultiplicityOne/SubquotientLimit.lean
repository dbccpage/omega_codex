import Gln.GaussianModel.Foundations.Galois.Roots.Specialisation

noncomputable section
namespace GaussianFoundations.Moduli.Once
open Lin.Sub Filter Topology Galois Equiv
variable {F N : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem tendsto_of_le {f : ℕ → ℝ} (n : ∀ k, 0 ≤ f k) (C : ℝ) (h : ∀ ε > 0, ∀ᶠ k in atTop, f k ≤ C * ε) : Tendsto f atTop (𝓝 0) :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun k => l.trans_le (n k), fun _ p =>
    let ⟨ε, p, l⟩ := exists_pos_mul_lt p C; (h ε p).mono fun _ h => h.trans_lt l⟩

section
variable [Ranked F] {β : ℕ → Type} [∀ k, Finite (β k)] {X Y Z : ∀ k, F.Sub (β k)}

variable (X Y) in
def Nearly : Prop := Tendsto (fun k => exc (X k) (Y k)) atTop (𝓝 0)

namespace Nearly

theorem of_le (h : ∀ᶠ k in atTop, X k ≤ Y k) : Nearly X Y := tendsto_const_nhds.congr' (h.mono fun _ h => (excess_eq_zero₂.2 h).symm)

theorem trans (h : Nearly X Y) (h' : Nearly Y Z) : Nearly X Z := squeeze_zero (by simp) (fun k => excess_triangle₄ _ (Y k) _) (by simpa using h.add h')

theorem mono {X' Y' : ∀ k, F.Sub (β k)} (h : Nearly X Y) (l : ∀ k, X' k ≤ X k) (l' : ∀ k, Y k ≤ Y' k) : Nearly X' Y' :=
  squeeze_zero (by simp) (fun k => excess_mono₃ (l k) (l' k)) h

theorem sup (h : Nearly X Z) (h' : Nearly Y Z) : Nearly (fun k => X k ⊔ Y k) Z := squeeze_zero (by simp) (fun _ => excess_sup_le₂ ..) (by simpa using h.add h')

theorem le (h : Nearly X Y) {ε : ℝ} (p : 0 < ε) : ∀ᶠ k in atTop, exc (X k) (Y k) ≤ ε := h.eventually_le_const p

end Nearly
end

open scoped Classical
variable [Tensor F] {R S : Set Site} {e : Site ≃ {s // s ∉ R}} {K M : ∀ k : ℕ, F.Sub (Fin k)}

variable (N e K M) in
structure Space [Sited N] where
  lim {ι : Type} [Finite ι] : (∀ k, F.Sub (Fin k × ι)) → N.Sub ι
  lim_perm {ι : Type} [Finite ι] (g : Perm Site) (X : ∀ k, F.Sub (Fin k × ι)) : lim (fun k => perm (g.extendDomain e) (X k)) = perm g (lim X)
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X Y} : (∀ k, X k ≤ comap (f.right _) (Y k)) → lim X ≤ (lim Y).comap f
  le {ι : Type} [Finite ι] {X Y} : Nearly (fun k => X k ⊓ (M k).left ι) (fun k => Y k ⊔ (K k).left ι) → lim X ≤ lim Y
  inf {ι : Type} [Finite ι] (X Y) : lim X ⊓ lim Y = lim fun k => (X k ⊔ (K k).left ι) ⊓ (Y k ⊔ (K k).left ι)
  sup {ι : Type} [Finite ι] (X Y) : lim X ⊔ lim Y = lim fun k => X k ⊓ (M k).left ι ⊔ Y k
  rk_eq {ι : Type} [Finite ι] {X} {b : ℝ} :
    Tendsto (fun k => rk (X k ⊓ (M k).left ι) - rk (X k ⊓ (K k).left ι) - b * (rk (M k) - rk (K k))) atTop (𝓝 0) → rk (lim X) = b

variable (e) in
theorem exists_action {α : Type} [Finite α] (S : Subquot F α) (hb : On R S.bot) (ht : On R S.top) :
    ∃ (N : Lin) (_ : Sited N) (a : Emb S.lin N), ∀ {ι : Type} [Finite ι] (g : Perm Site) (X : F.Sub (ι × α)),
      a (S.induce (perm (g.extendDomain e) X)) = perm g (a (S.induce X)) := by
  have fix (g : Perm Site) t (m : t ∈ R) : g.extendDomain e t = t := g.extendDomain_apply_not_subtype e (not_not.2 m)
  have key {ι : Type} [Finite ι] (g : Perm Site) (X : F.Sub (ι × α)) :
      S.induce (perm (g.extendDomain e) X) = S.induce (perm (g.extendDomain e) (S.lift (S.induce X))) := by
    rw [← S.induce_lift (S.induce (perm _ X))]; congr 1; simp [S.lift_induce, On.fixed hb (fix g), On.fixed ht (fix g)]
  have b g := On.fixed hb (fix g); have t g := On.fixed ht (fix g)
  let new : Sited F := ⟨fun g => perm (g.extendDomain e), by simp, by simp [← perm_mul], fun X => by
    obtain ⟨S, c, o⟩ := exists_on X
    refine ⟨_, c.preimage (Subtype.val_injective.comp e.injective), fun g f => On.fixed o fun t m => ?_⟩
    obtain r | ⟨s, rfl⟩ : t ∈ R ∨ ∃ s, e s = t := (em _).imp_right fun m => ⟨e.symm ⟨t, m⟩, by simp⟩
    exacts [fix g _ r, by simp [f s m]]⟩
  exact ⟨_, @subquotSited F α _ new S ⟨∅, le_rfl, Set.countable_empty, fun g _ => b g⟩ ⟨∅, le_rfl, Set.countable_empty, fun g _ => t g⟩, .id _, key⟩

variable (e) in
theorem exists_space (hK : ∀ k, On R (K k)) (hM : ∀ k, On R (M k)) (l : ∀ k, K k ≤ M k) (big : ¬Nearly M K) :
    ∃ (N : Lin) (_ : Sited N), Nonempty (Space N e K M) := by
  obtain ⟨δ, p, big⟩ : ∃ δ > 0, ∃ᶠ k in atTop, 1 * δ < exc (M k) (K k) := by contrapose! big; exact tendsto_of_le (by simp) 1 big
  obtain ⟨w, mono, big⟩ := extraction_of_frequently_atTop big
  simp only [one_mul, excess_of_ge₂ (l _)] at big
  let S n : Subquot F (Fin (w n)) := ⟨K (w n), M (w n), (l _).lt_of_ne fun h => by linarith [h ▸ big n]⟩
  choose N _ a act using fun n => exists_action e (S n) (hK _) (hM _)
  obtain ⟨Ω, _, Λ, _⟩ := Ultra.exists_sited (Ultrafilter.of (atTop : Filter ℕ)) N
  have small {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) : Tendsto (fun n => f (w n) / (S n).size) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 0) := by
    refine .mono_left (squeeze_zero_norm (fun n => ?_) (by simpa using (h.comp mono.tendsto_atTop).abs.div_const δ)) (Ultrafilter.of_le _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (S n).size_pos]; gcongr; exact (big n).le
  have turn {ι : Type} [Finite ι] {k} (X : F.Sub (Fin k)) : X.right ι = (X.left ι).reindex (.prodComm ..) := by ext; simp
  refine ⟨Ω, ‹_›, ⟨fun X => Λ.lim fun n => a n ((S n).induce ((X (w n)).reindex (.prodComm ..))), fun g X => ?_, fun {ι κ _ _ f X Y} h => ?_,
    fun {ι _ X Y} h => ?_, fun X Y => ?_, fun X Y => ?_, fun {ι _ X b} h => ?_⟩⟩
  · simp only [← Lax.map_reindex, act]; exact Λ.lim_perm g trivial
  · rw [← Λ.lim_comap f trivial]
    refine Λ.lim_mono (.of_forall fun n => (a n).le_comap ((S n).induce_le_comap fun x m => ?_))
    simpa using h (w n) (mem_reindex.1 m)
  · refine Λ.lim_le_iff.2 (squeeze_zero (by simp) (fun n => ?_) (small h))
    rw [Emb.excess_hom_eq, le_div_iff₀' (S n).size_pos, ← Subquot.excess_subquotient_lift, Subquot.lift_induce, Subquot.lift_induce', turn, turn]
    simp only [← reindex_inf, ← reindex_sup, excess_reindex]
    grw [excess_sup_le₂, excess_inf_le₂, (excess_eq_zero₂ (a := _ ⊓ _) (b := (S n).top.left ι)).2 inf_le_right,
      (excess_eq_zero₂ (a := (S n).bot.left ι)).2 (le_inf le_sup_right (left_mono (l _)))]
    simp [S]
  · rw [← Λ.lim_inf trivial trivial]; congr; funext n
    have z := bot_unique (((S n).induce_le_iff (X := (S n).bot.right _)).2 (by simp) : _ ≤ (⊥ : (S n).lin.Sub ‹Type›))
    rw [← Hom.map_inf, reindex_inf, reindex_sup, reindex_sup, ← turn, (S n).induce_inf le_sup_right, sup_comm, (S n).induce_sup (S n).bot_le_top,
      sup_comm _ (right _ _), (S n).induce_sup (S n).bot_le_top, z, bot_sup_eq, bot_sup_eq]
  · rw [← Λ.lim_sup trivial trivial]; congr; funext n
    rw [← Hom.map_sup, reindex_sup, reindex_inf, ← turn, (S n).induce_sup inf_le_right]
    congr 2; rw [← Subquot.lift_inj, Subquot.lift_induce, Subquot.lift_induce, inf_right_idem]
  · refine tendsto_nhds_unique (Λ.tendsto_rk _) ((by simpa using (small h).add_const b : Tendsto _ _ (𝓝 b)).congr fun n => ?_)
    have r := (S n).rk_induce ((X (w n)).reindex (.prodComm ..))
    simp only [turn, ← reindex_inf, rk_reindex] at r
    rw [Emb.rk_eq, div_add' _ _ _ (S n).size_pos.ne', div_eq_iff (S n).size_pos.ne', mul_comm (rk _), r]; exact sub_add_cancel ..

section
variable {s : Emb F F} (h : IsShift (fun t => (e t).1) s) {X : F.Sub ι}
include h

theorem shift_perm (g : Perm Site) (X : F.Sub ι) : s (perm g X) = perm (g.extendDomain e) (s X) :=
  (h.comp (isShift_perm g)).congr ((isShift_perm _).comp h) (on_univ X) (by simp)

theorem on_shift (o : On S X) : On ((fun t => (e t).1) '' S) (s X) := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, q⟩ := Site.exists_extend c h.injective.injOn
  rw [h.eq o q]; exact On.mono (On.image o g) (Set.image_congr q ▸ Set.image_mono l)

theorem off_shift (X : F.Sub ι) : On Rᶜ (s X) := On.mono (on_shift h (on_univ X)) (Set.image_subset_iff.2 fun t _ => (e t).2)

end

namespace Space
variable [Sited N] (V : Space N e K M)

theorem mono {X Y : ∀ k, F.Sub (Fin k × ι)} (l : ∀ k, X k ⊓ (M k).left ι ≤ Y k) : V.lim X ≤ V.lim Y :=
  V.le (.of_le (.of_forall fun k => le_sup_of_le_left (l k)))

variable (hK : ∀ k, On R (K k)) (hM : ∀ k, On R (M k))
include hK hM

theorem exists_fEmb {s : Emb F F} (h : IsShift (fun t => (e t).1) s) :
    ∃ i : SitedFieldEmbedding F N, ∀ {ι : Type} [Finite ι] (X : F.Sub ι), i X = V.lim fun _ => (s X).right _ := by
  have ind {ι κ : Type} [Finite ι] [Finite κ] {Y : F.Sub κ} (o : On R Y) (X : F.Sub ι) := On.indep_compl o (off_shift h X)
  obtain ⟨i, q⟩ := exists_emb_of_sup (fun X => V.lim fun _ => (s X).right _)
    (fun X => V.rk_eq (tendsto_const_nhds.congr fun k => by
      rw [inf_comm, ← tens, inf_comm, ← tens, rk_tens (ind (hK k) X), rk_tens (ind (hM k) X), s.rk_eq]; ring))
    (fun l => V.le_comap fun k => by rw [← right_comap]; exact right_mono (s.le_comap l))
    fun X Y => le_antisymm (by
      rw [V.sup]; refine V.mono fun k => ?_
      rw [inf_comm, ← tens, Hom.map_sup, tens_sup (ind (hM k) X) (ind (hM k) Y)]; exact sup_le_sup (inf_comm ..).le inf_le_right)
      (by apply sup_le <;> exact V.mono fun k => inf_le_left.trans (right_mono (s.mono (by simp))))
  exact ⟨⟨i, fun g X => (q _).trans (by simp only [shift_perm h, ← Lax.map_right (perm _).toLax, V.lim_perm, ← q])⟩, q⟩

theorem le_rk_tens {X : ∀ k, F.Sub (Fin k × ι)} {Y : F.Sub κ} {b : ℝ} (i : ∀ k, Indep (X k) Y) (o : On Rᶜ Y)
    (h : Tendsto (fun k => rk (X k ⊓ (M k).left ι) - rk (X k ⊓ (K k).left ι) - b * (rk (M k) - rk (K k))) atTop (𝓝 0)) :
    b * rk Y ≤ rk ((V.lim X).tens (V.lim fun _ => Y.right _)) := by
  have r k {Z : F.Sub (Fin k)} (z : On R Z) : rk (((X k).tens Y).reindex (.prodAssoc ..) ⊓ Z.left _) = rk (X k ⊓ Z.left ι) * rk Y := by
    rw [← rk_tens ((i k).inf_left (On.indep_compl (Class.left _ z) o)), ← rk_reindex (.prodAssoc (Fin k) ι κ)]
    congr 1; ext; simp [forall_and]
    exact ⟨fun h => ⟨⟨h.1.1, fun _ _ => h.2 ..⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, fun _ _ => h.1.2 ..⟩⟩
  rw [← V.rk_eq (X := fun k => ((X k).tens Y).reindex (.prodAssoc ..)) (b := b * rk Y)
    ((by simpa using h.mul_const (rk Y) : Tendsto _ _ (𝓝 (0 : ℝ))).congr fun k => by rw [r k (hK k), r k (hM k)]; ring)]
  refine rk_mono (le_inf (le_inter_iff.2 fun a => V.le_comap fun k x m => ?_) (le_inter_iff.2 fun a => V.le_comap fun k x m => ?_)) <;>
    simp only [mem_reindex, mem_tens] at m
  · simpa using m.1 a
  · simpa using fun n => m.2 (n, a)

end Space
end GaussianFoundations.Moduli.Once
