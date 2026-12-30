import Gln.GaussianModel.Foundations.Galois.Roots.Specialisation
import Gln.GaussianModel.Foundations.Galois.LinearAlgebra
import Gln.GaussianModel.Foundations.Lines.Closure.Chain
import Gln.GaussianModel.Foundations.Lines.Space.Main

noncomputable section
namespace GaussianFoundations.NewPoints
open Galois Lin.Sub Equiv
open Lines (shiftEmb isShift leftHalf rightHalf isCompl_halves)
variable {Ω N M : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

def either (A : N.Sub ι) (B : N.Sub κ) : N.Sub (ι × κ) := A.left κ ⊔ B.right ι

def inLeft (k : κ) : Mat ι (ι × κ) := open Classical in .of fun x p => if p.2 = k then x p.1 else 0
@[inherit_doc inLeft] def inRight (k : κ) : Mat ι (κ × ι) := open Classical in .of fun x p => if p.1 = k then x p.2 else 0

theorem left_le_iff {A : N.Sub ι} {Y} : A.left κ ≤ Y ↔ ∀ k, A ≤ comap (inLeft k) Y := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun h k x m => h (mem_left.2 fun l => by by_cases e : l = k <;> simp [inLeft, e, m]), fun h x m => ?_⟩
  simpa [inLeft] using fun_sum_mem (s := .univ) fun k _ => mem_comap.1 (h k (mem_left.1 m k))

theorem right_le_iff {A : N.Sub ι} {Y} : A.right κ ≤ Y ↔ ∀ k, A ≤ comap (inRight k) Y := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun h k x m => h (mem_right.2 fun l => by by_cases e : l = k <;> simp [inRight, e, m]), fun h x m => ?_⟩
  simpa [inRight] using fun_sum_mem (s := .univ) fun k _ => mem_comap.1 (h k (mem_right.1 m k))

theorem rk_either [Ranked N] (A : N.Sub ι) (B : N.Sub κ) : rk (either A B) = Nat.card κ * rk A + Nat.card ι * rk B - rk (A.tens B) := by
  rw [← rk_left, ← rk_right, ← rk_sup_add_inf]; exact (add_sub_cancel_right ..).symm

theorem rk_either_assoc [Ranked N] (A : N.Sub ι) (B : N.Sub κ) (C : N.Sub μ) : rk (either (either A B) C) = rk (either A (either B C)) := by
  rw [← rk_reindex (.prodAssoc ι κ μ)]
  simp only [either, left_sup, right_sup, reindex_sup, sup_assoc]
  congr 2; swap; congr 1
  all_goals ext; simp <;> exact forall_comm

variable [Sited N] [Sited M] {A : N.Sub ι} {B : N.Sub κ}

def fst : Emb N N := (exists_shift N leftHalf.injective).choose
@[inherit_doc fst] def snd : Emb N N := (exists_shift N rightHalf.injective).choose

theorem isShift_fst : IsShift leftHalf (fst : Emb N N) := (exists_shift N leftHalf.injective).choose_spec
theorem isShift_snd : IsShift rightHalf (snd : Emb N N) := (exists_shift N rightHalf.injective).choose_spec

theorem exists_eq_perm {σ} {s : Emb N N} (h : IsShift σ s) (A : N.Sub ι) : On (.range σ) (s A) ∧ ∃ g, s A = perm g A := by
  obtain ⟨S, c, o⟩ := exists_on A
  obtain ⟨g, e⟩ := Site.exists_extend c h.injective.injOn
  rw [h.eq o e]; exact ⟨On.mono (On.image o g) (by grind), g, rfl⟩

theorem on_fst (A : N.Sub ι) : On (.range leftHalf) (fst A) := (exists_eq_perm isShift_fst A).1
theorem on_snd (A : N.Sub ι) : On (.range rightHalf) (snd A) := (exists_eq_perm isShift_snd A).1
theorem indep_halves (A : N.Sub ι) (B : N.Sub κ) : Indep (fst A) (snd B) := On.indep (on_fst A) (on_snd B) isCompl_halves.disjoint

theorem map_shift {σ} {s : Emb N N} {t : Emb M M} (h : IsShift σ s) (h' : IsShift σ t) {φ : N.Sub ι → M.Sub ι}
    (e : ∀ g, φ (perm g A) = perm g (φ A)) : φ (s A) = t (φ A) := by
  obtain ⟨S, c, o, o'⟩ := Site.exists_large ((eventually_on A).and (eventually_on (φ A)))
  obtain ⟨g, q⟩ := Site.exists_extend c h.injective.injOn
  rw [h.eq o q, h'.eq o' q, e]

@[simp] theorem map_fst (j : SitedFieldEmbedding N M) (A : N.Sub ι) : j (fst A) = fst (j A) := map_shift isShift_fst isShift_fst (j.map_perm · A)
@[simp] theorem map_snd (j : SitedFieldEmbedding N M) (A : N.Sub ι) : j (snd A) = snd (j A) := map_shift isShift_snd isShift_snd (j.map_perm · A)

theorem rk_halves (i : Indep A B) (g h) : rk ((fst (perm g A)).tens (snd (perm h B))) = rk (A.tens B) := by
  classical
  obtain ⟨S, a, b⟩ := i
  obtain ⟨s, k⟩ := exists_shift N (j := S.piecewise (leftHalf ∘ g) (rightHalf ∘ h)) ((Set.injective_piecewise_iff S).2
    ⟨(leftHalf.injective.comp g.injective).injOn, (rightHalf.injective.comp h.injective).injOn, by simp [leftHalf, rightHalf]⟩)
  rw [← s.rk_eq (A.tens B), tens, tens, s.map_inf, s.map_left, s.map_right, k.congr (isShift_fst.comp (isShift_perm g)) a (by simp +contextual),
    k.congr (isShift_snd.comp (isShift_perm h)) b (by simp +contextual)]; rfl

theorem sparse_iff : Sparse ∅ A ↔ ∀ ⦃κ : Type⦄ [Finite κ] ⦃X : N.Sub κ⦄, Indep A X → rk (A.tens X) ≤ rk A * rk X := by simp [Sparse, Indep]

theorem rk_perm_tens (g) (A : N.Sub ι) (B : N.Sub κ) : rk ((perm g A).tens B) = rk (A.tens (perm g⁻¹ B)) := by
  rw [← (perm g⁻¹).rk_eq, perm_tens, perm_inv_perm]

theorem sparse_perm (h : Sparse ∅ A) (g) : Sparse ∅ (perm g A) := sparse_iff.2 fun _ _ X i => by
  simpa [rk_perm_tens] using sparse_iff.1 h (X := perm g⁻¹ X) (by simpa using i.perm g⁻¹)

theorem exists_larger {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop} (h : IsCommutative ∅ @𝒜) :
    ∃ ℬ : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop, IsCommutative ∅ @ℬ ∧ (∀ {ι : Type} [Finite ι] {A : N.Sub ι}, 𝒜 A → ℬ A) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] {A : N.Sub ι} {B : N.Sub κ}, 𝒜 A → 𝒜 B → Indep A B → ℬ (either A B) := by
  let T : Class N := h.tight
  have st {ι : Type} [Finite ι] (g) {X : N.Sub ι} (x : T X) : T (perm g X) := fun _ _ A a i => by
    simpa [rk_perm_tens] using x (h.perm_mem (g := g⁻¹) a (by simp)) (by simpa using i.perm g⁻¹)
  have m {ι : Type} [Finite ι] {A : N.Sub ι} (a : 𝒜 A) : T A := fun _ _ _ b ⟨_, x, y⟩ => h.rk_tens b a (On.inr x) (On.inr y)
  refine ⟨fun C => Sparse ∅ C ∧ T C ∧ ∀ ⦃κ : Type⦄ [Finite κ] ⦃X : N.Sub κ⦄, Indep C X → T X → rk (C.tens X) = rk C * rk X,
    ⟨fun {_ _ _ g} c _ => ⟨sparse_perm c.1 g, st g c.2.1, fun _ _ X i x => ?_⟩, And.left, fun {_ _ _ _ _ _ S} c d x y =>
      c.2.2 ⟨S, by simpa using x, by simpa using y⟩ d.2.1⟩, fun a => ⟨h.sparse a, m a, fun _ _ _ i x => x a i⟩, fun {ι κ _ _ A B} a b i => ?_⟩
  · simpa [rk_perm_tens] using c.2.2 (by simpa using i.perm g⁻¹) (st g⁻¹ x)
  suffices ∀ ⦃μ : Type⦄ [Finite μ] ⦃X : N.Sub μ⦄, Indep (either A B) X →
      rk ((either A B).tens X) ≤ rk (either A B) * rk X ∧ (T X → rk ((either A B).tens X) = rk (either A B) * rk X) from
    ⟨sparse_iff.2 fun _ _ _ i => (this i).1, T.sup (T.left (m a)) (T.right (m b)), fun _ _ _ i => (this i).2⟩
  intro μ _ X d
  obtain ⟨S, U, s, u, d, o, x⟩ := d.exists_countable
  obtain ⟨V, v, oa, ob⟩ := Site.exists_large ((eventually_on A).and (eventually_on B))
  obtain ⟨g, f, off⟩ := exists_copy s u v d
  have ia := On.indep oa (On.image x g) off; have ib := On.indep ob (On.image x g) off
  have t := st g (X := X)
  rw [← (perm g).rk_eq (tens _ X), perm_tens, On.fixed o f, ← (perm g).rk_eq X]
  generalize perm g X = Y at *
  have ic : Indep A (either B Y) := by unfold either; indep
  have e : rk (either A B) * rk Y - rk ((either A B).tens Y) =
      (Nat.card ι - rk A) * (rk B * rk Y - rk (B.tens Y)) + (rk A * rk (either B Y) - rk (A.tens (either B Y))) := by
    have := rk_either_assoc A B Y
    simp only [rk_either, m b a i, Nat.card_prod, Nat.cast_mul] at this ⊢; linarith
  refine ⟨by linarith [h.le a ic, mul_nonneg (sub_nonneg.2 (rk_le_card A)) (sub_nonneg.2 (h.le b ib))], fun x => ?_⟩
  rw [t x b ib, show rk (A.tens (either B Y)) = _ * rk (either B Y) from T.sup (T.left (m b)) (T.right (t x)) a ic] at e; linarith

structure Splits (K F T P : N.Sub ι) : Prop where
  inf : P ⊓ F = K
  sup : P ⊔ F = T

theorem Splits.rk_eq {K F T P : N.Sub ι} (h : Splits K F T P) : rk P = rk T + rk K - rk F := by rw [← h.inf, ← h.sup, rk_sup_add_inf]; ring

theorem Splits.map {K F T P : N.Sub ι} (h : Splits K F T P) (j : Emb N M) : Splits (j K) (j F) (j T) (j P) := ⟨by simp [← h.inf], by simp [← h.sup]⟩

variable [Tensor Ω] {i : SitedFieldEmbedding Ω N}

def Flat (i : SitedFieldEmbedding Ω N) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X : Ω.Sub ι), Free (i X)

theorem Flat.sparse (flat : Flat i) {K F T} (h : Splits (i K) (i F) (i T) A) : Sparse ∅ A := sparse_iff.2 fun _ _ X d => by
  obtain ⟨S, U, s, u, d, o, x⟩ := d.exists_countable
  obtain ⟨V, v, k⟩ := exists_on (i F)
  obtain ⟨g, f, off⟩ := exists_copy s u v d
  have ia : Indep A (perm g X) := On.fixed o f ▸ (On.indep o x d).perm g
  have ib := On.indep k (On.image x g) off
  rw [← (perm g).rk_eq (tens _ X), perm_tens, On.fixed o f, ← (perm g).rk_eq X, h.rk_eq]
  generalize perm g X = Y at *
  have m := rk_sup_add_inf (A.tens Y) ((i F).tens Y)
  have l : rk (A.tens Y ⊔ (i F).tens Y) ≤ rk ((i T).tens Y) := h.sup ▸ rk_mono (sup_le (tens_mono le_sup_left le_rfl) (tens_mono le_sup_right le_rfl))
  rw [tens_inf_tens, inf_idem, h.inf] at m
  linarith [flat F ib, flat K (h.inf ▸ ia.inf_left ib), flat T (h.sup ▸ ia.sup_left ib)]

theorem Flat.rk_left (flat : Flat i) (X : Ω.Sub ι) (B : N.Sub κ) : rk ((fst (i X)).tens (snd B)) = rk X * rk B := by
  rw [← map_fst, flat _ (map_fst i X ▸ indep_halves _ B)]; simp only [Emb.rk_eq]

theorem Flat.rk_right (flat : Flat i) (A : N.Sub ι) (X : Ω.Sub κ) : rk ((fst A).tens (snd (i X))) = rk A * rk X := by
  rw [← tens_comm, rk_reindex, mul_comm, ← map_snd, flat _ (map_snd i X ▸ (indep_halves A _).symm)]; simp only [Emb.rk_eq]

structure Obeys (i : SitedFieldEmbedding Ω N) (𝒞 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop) (j : SitedFieldEmbedding Ω M) (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → M.Sub ι) : Prop where
  le {ι : Type} [Finite ι] {P : N.Sub ι} {U} : 𝒞 P → i U ≤ P → j U ≤ φ P
  splits {ι : Type} [Finite ι] {P : N.Sub ι} {K F T} : 𝒞 P → Splits (i K) (i F) (i T) P → Splits (j K) (j F) (j T) (φ P)
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {P Q} : 𝒞 P → 𝒞 Q → P ≤ comap f Q → φ P ≤ (φ Q).comap f
  box {ι κ : Type} [Finite ι] [Finite κ] {P : N.Sub ι} {Q : N.Sub κ} {D} : 𝒞 P → 𝒞 Q →
    i D ≤ either (fst P) (snd Q) → j D ≤ either (fst (φ P)) (snd (φ Q))

theorem Flat.specialise (flat : Flat i) (𝒞 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop)
    (sparse : ∀ {ι : Type} [Finite ι] {P : N.Sub ι}, 𝒞 P → Sparse ∅ P)
    (comm : ∀ {ι κ : Type} [Finite ι] [Finite κ] {P : N.Sub ι} {Q : N.Sub κ}, 𝒞 P → 𝒞 Q → rk ((fst P).tens (snd Q)) = rk P * rk Q) :
    ∃ (E : Ext Ω) (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → E.N.Sub ι), Obeys i @𝒞 E.j @φ := by
  let 𝒜 {ι : Type} [Finite ι] (A : N.Sub ι) := (∃ g, 𝒞 (perm g A)) ∨ ∃ X, i X = A
  have h : IsCommutative ∅ @𝒜 := by
    refine ⟨?_, ?_, fun {ι κ _ _ A B S} a b x y => ?_⟩
    · rintro ι _ A g (⟨k, p⟩ | ⟨X, rfl⟩) -; exacts [.inl ⟨k * g⁻¹, by simpa [perm_mul]⟩, .inr ⟨_, i.map_perm ..⟩]
    · rintro ι _ A (⟨k, p⟩ | ⟨X, rfl⟩); exacts [by simpa using sparse_perm (sparse p) k⁻¹, sparse_iff.2 fun _ _ _ d => (flat X d).le]
    have d : Indep A B := ⟨S, by simpa using x, by simpa using y⟩
    obtain ⟨g, p⟩ | ⟨X, rfl⟩ := a; swap; exact flat X d
    obtain ⟨k, q⟩ | ⟨X, rfl⟩ := b
    · simpa [rk_halves d] using comm p q
    · rw [← tens_comm, rk_reindex, mul_comm, flat X d.symm]
  obtain ⟨ℬ, k, sub, two⟩ := exists_larger h
  obtain ⟨M, _, _, φ, r⟩ := k.exists_realises Set.countable_empty
  have old {ι : Type} [Finite ι] (X : Ω.Sub ι) : ℬ (i X) := sub (.inr ⟨X, rfl⟩)
  have new {ι : Type} [Finite ι] {P : N.Sub ι} (p : 𝒞 P) : 𝒜 P := .inl ⟨1, by simpa⟩
  obtain ⟨j, e⟩ := r.exists_fEmb (by simp) (i.toPartialRankEmbedding _) (fun _ => old _) (by simp)
  replace e {ι : Type} [Finite ι] (X : Ω.Sub ι) : j X = φ (i X) := e (by simp)
  have le {ι : Type} [Finite ι] {P : N.Sub ι} {U} (p : ℬ P) (l : i U ≤ P) : j U ≤ φ P := by simpa [e, l] using r.le_comap (f := 1) (old U) p
  refine ⟨⟨M, j⟩, φ, fun p => le (sub (new p)), fun {ι _ P K F T} p s => ?_, fun p q => r.le_comap (sub (new p)) (sub (new q)),
    fun {ι κ _ _ P Q D} p q l => ?_⟩
  · replace p := sub (new p)
    have q : φ P ⊔ j F = j T := by rw [e, e, ← s.sup, r.map_sup p (old F) (s.sup ▸ old T) (s.inf ▸ old K)]
    refine ⟨(eq_of_le_of_rk_le (le_inf (le p (s.inf ▸ inf_le_left)) (j.mono (i.le_iff.1 (s.inf ▸ inf_le_right)))) ?_).symm, q⟩
    have := rk_sup_add_inf (φ P) (j F)
    simp only [q, r.rk_eq p, s.rk_eq, Emb.rk_eq] at this ⊢; linarith
  have a : 𝒜 (fst P) := let ⟨_, e⟩ := (exists_eq_perm isShift_fst P).2; e ▸ h.perm_mem (new p) (by simp)
  have b : 𝒜 (snd Q) := let ⟨_, e⟩ := (exists_eq_perm isShift_snd Q).2; e ▸ h.perm_mem (new q) (by simp)
  have c := two a b (indep_halves P Q)
  refine (le c l).trans (eq_of_le_of_rk_le (sup_le ?_ ?_) ?_).ge
  · rw [← map_shift isShift_fst isShift_fst fun _ => r.map_perm (sub (new p)) (by simp)]
    exact left_le_iff.2 fun k => r.le_comap (sub a) c (left_le_iff.1 le_sup_left k)
  · rw [← map_shift isShift_snd isShift_snd fun _ => r.map_perm (sub (new q)) (by simp)]
    exact right_le_iff.2 fun k => r.le_comap (sub b) c (right_le_iff.1 le_sup_right k)
  · rw [← either]; simp [r.rk_eq, c, sub (new p), sub (new q), rk_either, comm p q, rk_tens (indep_halves (φ P) (φ Q))]

theorem Flat.commute (flat : Flat i) {K F T K' F' T'} (a : Splits (i K) (i F) (i T) A) (b : Splits (i K') (i F') (i T') B) {D}
    (l : D ≤ (fst (i T)).tens (snd (i T')))
    (h : ((fst A).tens (snd (i T')) ⊔ (fst (i T)).tens (snd B) ⊔ D) ⊓ i ((fst F).tens (snd F')) ≤ i (either (fst K) (snd K'))) :
    rk ((fst A).tens (snd B)) = rk A * rk B ∧ D ≤ either (fst A) (snd B) := by
  have la : fst A ≤ fst (i T) := fst.mono (a.sup ▸ le_sup_left)
  have lb : snd B ≤ snd (i T') := snd.mono (b.sup ▸ le_sup_left)
  have m := rk_sup_add_inf ((fst A).tens (snd (i T'))) ((fst (i T)).tens (snd B))
  rw [tens_inf_tens, inf_eq_left.2 la, inf_eq_right.2 lb, flat.rk_left, flat.rk_right] at m
  set W := (fst A).tens (snd (i T')) ⊔ (fst (i T)).tens (snd B)
  have w : W ≤ either (fst A) (snd B) := sup_le_sup inf_le_left inf_le_right
  have s := sparse_iff.1 (flat.sparse (K := fst K) (F := fst F) (T := fst T) (by simpa using a.map fst)) (indep_halves A B)
  have top : W ⊔ D ≤ (fst (i T)).tens (snd (i T')) := sup_le (sup_le (tens_mono la le_rfl) (tens_mono le_rfl lb)) l
  have e : (rk F - rk K) * (rk F' - rk K') ≤ rk T * rk T' - rk (W ⊔ D) := calc
    _ = exc ((fst F).tens (snd F')) (either (fst K) (snd K')) := by
      have o (X : Ω.Sub κ) := On.compl (on_snd X) isCompl_halves.disjoint
      rw [either, excess_tensor₂ (on_fst _) (on_fst _) (o _) (o _), Emb.excess_hom_eq, Emb.excess_hom_eq, excess_of_ge₂ (i.le_iff.1 (a.inf ▸ inf_le_right)),
        excess_of_ge₂ (i.le_iff.1 (b.inf ▸ inf_le_right))]
    _ ≤ exc (i ((fst F).tens (snd F'))) (W ⊔ D) := by
      rw [← i.excess_hom_eq, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
      exact sub_le_sub_left (rk_mono (le_inf inf_le_left ((inf_comm ..).trans_le h))) _
    _ ≤ exc ((fst (i T)).tens (snd (i T'))) (W ⊔ D) := excess_mono₃ (by
      simpa [tens] using tens_mono (fst.mono (a.sup ▸ le_sup_right : i F ≤ i T)) (snd.mono (b.sup ▸ le_sup_right : i F' ≤ i T'))) le_rfl
    _ = _ := by rw [excess_of_ge₂ top, flat.rk_left, Emb.rk_eq]
  simp only [Emb.rk_eq, a.rk_eq, b.rk_eq] at s m ⊢
  have := rk_mono (le_sup_left : W ≤ W ⊔ D)
  exact ⟨by linarith, le_sup_right.trans ((eq_of_le_of_rk_le le_sup_left (by linarith)).ge.trans w)⟩

end GaussianFoundations.NewPoints
