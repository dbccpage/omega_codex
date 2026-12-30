import Gln.GaussianModel.MaassForms.Variety.Cut.Subspaces
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv Finset
noncomputable section

variable {Ω : Lin} [Tensor Ω] {α : Type} {k F : SubField Ω} {V X Y C D Q : Sys Ω} {J : α → Ω.Sub Unit} {N A B K : Ω.Sub Unit} {η η' ε Λ : ℝ} {j j' : ℕ}

namespace Cut

scoped macro "on_large" : tactic => `(tactic| simp only [Filter.eventually_and, Filter.eventually_all, eventually_on, and_self, implies_true])

theorem exists_apart (X : Sys Ω) (p : Set Site → Prop) (h : ∀ᶠ S in Site.large, p S := by on_large) :
    ∃ S N A, p S ∧ On Sᶜ N ∧ On Sᶜ A ∧ sys N A = X := by
  obtain ⟨S, c, z⟩ := Site.exists_large h
  obtain ⟨N, A, T, -, d, n, a, e⟩ := X.exists_off c
  exact ⟨S, N, A, z, On.compl n d, On.compl a d, e⟩

theorem _root_.Maass.Knife.exists_apart [Finite α] (b : Knife k V J) (p : Set Site → Prop) (h : ∀ᶠ S in Site.large, p S := by on_large) :
    ∃ (S : _) (J : α → Ω.Sub Unit), p S ∧ Knife k V J ∧ ∀ l, On Sᶜ (J l) := by
  obtain ⟨S, c, z⟩ := Site.exists_large h
  obtain ⟨T, t, o⟩ := exists_on_family J
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨S, fun l => perm g (J l), z, ⟨fun l => by rw [← b.copy l, ← sys_perm g ⊤ (J l), Lax.map_top], by simpa using b.rk_eq,
    fun l m n => (b.indep l m n).perm g⟩, fun l => On.compl (On.image (o l) g) d⟩

theorem source_pow (x : k X.source) (r : ℕ) : k (X ^ r).source := by
  induction r with
  | zero => exact Sys.source_mem_sys.2 k.top
  | succ r h => rw [pow_succ]; exact Sys.source_mem_mul h x

theorem excess_mul_hull_eq_rawHull (n : k N) (l : 0 ≤ Λ) : exc N A * (sys N A).hull k Λ = rawHull k Λ N A := by
  rw [Sys.hull_sys, mul_div_cancel_of_imp' fun z => unnormalisedHull_eq_zero n l (excess_eq_zero₂.1 z)]

theorem indep_inf {s : Finset α} (h : ∀ l ∈ s, Indep N (J l)) : Indep N (s.inf J) := .symm ((Apart N).finsetInf fun l m => (h l m).symm)
theorem indep_sup {s : Finset α} (h : ∀ l ∈ s, Indep N (J l)) : Indep N (s.sup J) := .symm ((Apart N).finsetSup fun l m => (h l m).symm)

theorem IsQuot.mul_right (h : IsQuot Q X) (Y) : IsQuot (Q * Y) (X * Y) := by
  obtain ⟨N, A, B, l, rfl, rfl⟩ := h
  obtain ⟨S, M, P, ⟨n, a, b⟩, m, p, rfl⟩ := exists_apart Y fun S => On S N ∧ On S A ∧ On S B
  refine ⟨_, _, _, ?_, (Maass.sys_mul n b m p).symm, (Maass.sys_mul n a m p).symm⟩
  rw [kernel_inf_sup n a m p]
  exact sup_le_sup (inf_le_left.trans l) (inf_le_right.trans inf_le_right)

end Cut
open Cut

theorem Knife.excess_sup_eq_mul_rank (b : Knife k V J) (l) (n : Indep N (J l)) (a : Indep A (J l)) : exc N (A ⊔ J l) = exc N A * V.rank := by
  simp [Cut.excess_sup_of_indep₃ n a, b.rk_eq]

theorem IsCut.move [Fintype α] (h : IsCut k J η K N A) (b : Knife k V J) (n : k N) (i : ∀ l, Indep B (J l)) :
    IsCut k J (η + Fintype.card α * V.rank * exc (N ⊓ A) B) K N B := by
  have h := h.quot n le_rfl fun l => (h.source l).inf_left (h.kernel l)
  obtain ⟨R, c, le, o, s⟩ := h.rel
  refine ⟨h.const, h.le, h.source, i, R, c, le, o, ?_⟩
  grw [← s, mul_assoc, ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  grw [excess_triangle₄ _ (N ⊓ A ⊔ J l), excess_sup_le₂, b.excess_sup_eq_mul_rank l (h.kernel l) (i l), excess_eq_zero₂.2 le_sup_right]
  linarith

theorem IsCut.share_quot [Fintype α] (h : IsCut k J η K N A) (b : Knife k V J) (l : A ≤ B) (i : ∀ l, Indep B (J l)) :
    exc K A - (1 - V.rank) ^ Fintype.card α * (exc N A - exc N B) - η ≤ exc K B := by
  have e {A} (i : ∀ l, Indep A (J l)) : exc (N ⊓ (A ⊔ univ.inf J)) A = (1 - V.rank) ^ Fintype.card α * exc N A := by
    rw [excess_inf_left_of_le le_sup_left, Cut.excess_sup_of_indep₃ (indep_inf fun l _ => h.source l) (indep_inf fun l _ => i l), b.rk_inf, card_univ]; ring
  have f := Cut.excess_inf_of_indep (indep_inf (s := univ) fun l _ => h.source l) (indep_inf fun l _ => i l)
  rw [b.rk_inf, card_univ] at f
  have p := h.excess_le_of_isCut
  have e := e h.kernel
  generalize univ.inf J = E at *
  have le : K ⊓ (A ⊔ E) ≤ N ⊓ (A ⊔ E) := inf_le_inf_right _ h.le
  have q := excess_mono₃ (le_refl (N ⊓ (A ⊔ E))) (sup_le_sup_right l (K ⊓ (A ⊔ E)))
  rw [excess_sup_of_le₄ le, excess_sup_of_le₄ le, e, excess_inf_left_of_le (le_sup_left (a := A))] at q
  linarith [excess_mono₃ (inf_le_left (a := K) (b := A ⊔ E)) (le_refl B), excess_mono₃ (inf_le_inf_left N (le_sup_right (a := A) (b := E))) (le_refl B)]

namespace Sys.IsCut

theorem mono (h : IsCut k V j η C X) (l : η ≤ η') (m : j' ≤ j := by rfl) : IsCut k V j' η' C X := by
  obtain ⟨J, C, N, A, b, h, rfl, rfl⟩ := h
  exact (h.mono (mul_le_mul_of_nonneg_right l (by simp))).sys b (by simpa)

theorem isSub (h : IsCut k V j η C X) : C.IsSub k X := let ⟨_, C, N, A, _, h, e⟩ := h; ⟨C, N, A, h.const, h.le, e⟩

theorem share_le (h : IsCut k V j η C X) : C.rank ≤ ((1 - V.rank) ^ j + η) * X.rank := by
  obtain ⟨J, C, N, A, b, h, rfl, rfl⟩ := h
  simpa [add_mul] using h.share_le b

theorem sup (h : IsCut k V j η C X) (d : IsCut k V j η' D X) : ∃ E, IsCut k V j (η + η') E X ∧ C.IsSub k E ∧ D.IsSub k E := by
  obtain ⟨J, C, N, A, b, h, rfl, rfl⟩ := h
  obtain ⟨D, h', rfl⟩ := d.exists_on b h.source h.kernel
  exact ⟨_, ⟨J, _, N, A, b, add_mul η .. ▸ h.sup h', rfl, rfl⟩, ⟨_, _, _, h.const, le_sup_left, rfl, rfl⟩, _, _, _, h'.const, le_sup_right, rfl, rfl⟩

theorem mul_right (h : IsCut k V j η C X) (x : k X.source) (y : k Y.source) : IsCut k V j η (C * Y) (X * Y) := by
  obtain ⟨J, C, N, A, b, h, rfl, rfl⟩ := h
  obtain ⟨S, M, B, ⟨c, n, a, o⟩, m, p, rfl⟩ := Cut.exists_apart Y fun S => On S C ∧ On S N ∧ On S A ∧ ∀ l, On S (J l)
  rw [Sys.source_mem_sys] at x y
  refine ⟨J, _, _, _, b, ?_, (Maass.sys_mul c a m p).symm, (Maass.sys_mul n a m p).symm⟩
  rw [Maass.excess_inf_sup_of_on_compl₂ n a m p, ← mul_assoc]
  exact h.mul x y (by sites) (fun l => (On.indep_compl (o l) m).symm) fun l => (On.indep_compl (o l) p).symm

theorem quot (c : IsCut k V j η C X) (x : k X.source) (q : IsQuot Q X) (e : η * X.rank ≤ η' * Q.rank) :
    ∃ D, IsCut k V j η' D Q ∧ C.rank - (1 - V.rank) ^ j * (X.rank - Q.rank) - η * X.rank ≤ D.rank := by
  obtain ⟨N, A, B, l, rfl, rfl⟩ := q
  have ⟨_, _, _, _, b, _⟩ := c
  obtain ⟨S, J, ⟨n, a, p⟩, b, o⟩ := b.exists_apart fun S => On S N ∧ On S A ∧ On S B
  have i {Z : Ω.Sub Unit} (z : On S Z) (l) := On.indep_compl z (o l)
  obtain ⟨C, h, rfl⟩ := c.exists_on b (i n) (i a)
  rw [Sys.source_mem_sys] at x
  exact ⟨_, ⟨J, C, N, B, b, (h.quot x l (i p)).mono (by simpa using e), rfl, rfl⟩,
    by simpa [Hulls.excess_inf_right_of_le₂ h.le] using (h.quot x le_rfl (i (Class.inf _ n a))).share_quot b l (i p)⟩

theorem incl (h : IsCut k V j η C X) (x : X.Over k F) (y : 0 < Y.rank) (i : Incl k ε X Y) (e : 0 ≤ η) : ∃ D,
    IsCut k V j (η * (1 + ε) + j * V.rank * ε) D Y ∧ |D.rank / Y.rank - C.rank / X.rank| ≤ 3 * ε ∧ ∀ δ, ε * Y.rank ≤ δ * D.rank → Incl k δ C D := by
  obtain ⟨Q, N, A, M, B, q, z, f, rfl, le, d, g⟩ := i
  have s0 : 0 ≤ C.rank / X.rank := div_nonneg C.rank_nonneg x.pos.le
  have s1 : C.rank / X.rank ≤ 1 := (div_le_one x.pos).2 h.isSub.rank_le
  have kn : k N := Sys.source_mem_sys.1 (f ▸ Sys.source_mem_mul x.source (Sys.source_mem_sys.2 q))
  replace h := f ▸ h.mul_right x.source (Y := sys Q ⊥) (Sys.source_mem_sys.2 q)
  have ⟨_, _, _, _, b, _⟩ := h
  obtain ⟨S, J, ⟨n, a, m, p⟩, b, o⟩ := b.exists_apart fun S => On S N ∧ On S A ∧ On S M ∧ On S B
  have i {Z : Ω.Sub Unit} (z : On S Z) (l) := On.indep_compl z (o l)
  obtain ⟨K, h, c⟩ := h.exists_on b (i n) (i a)
  simp only [rank_sys] at d g y ⊢
  have near {K} (l : K ≤ N) : dist (K ⊓ A) (K ⊓ B) ≤ ε * exc M B := by
    simpa [← inf_assoc, inf_eq_left.2 l] using (dist_inf_inf K _ K _).trans (add_le_add le_rfl d)
  have r {K} (l : K ≤ N) : |exc K B - exc K A| ≤ ε * exc M B := by simpa [excess_eq_rank_sub_rank_inf₂ K] using (abs_rk_sub_le ..).trans (near l)
  have ⟨r₁, r₂⟩ := abs_le.1 (r le_rfl)
  have ⟨r₃, r₄⟩ := abs_le.1 (r h.le)
  refine ⟨sys K B, ⟨J, K, M, B, b, ((h.move b kn (i p)).of_le (h.le.trans le) (i m)).mono ?_, rfl, rfl⟩, ?_,
    fun δ l => ⟨Q, K, A, K, B, q, z, c, rfl, le_rfl, (near h.le).trans l, ?_⟩⟩
  · have : exc (N ⊓ A) B ≤ ε * exc M B := ((excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ ..)).trans d
    have := mul_le_mul_of_nonneg_left this (mul_nonneg j.cast_nonneg V.rank_nonneg)
    rw [Fintype.card_fin]
    linarith [mul_le_mul_of_nonneg_left (excess_mono₃ le (le_refl B)) e, mul_le_mul_of_nonneg_left r₁ e]
  · have s : exc K A = C.rank / X.rank * exc N A := by
      rw [← rank_sys, ← rank_sys, c, f, rank_mul, rank_mul]; field_simp [x.pos.ne']
    rw [sup_comm, excess_sup_of_le₄ le] at g
    have := excess_mono₃ le (le_refl B)
    rw [rank_sys, div_sub' y.ne', abs_div, abs_of_nonneg (exc_nonneg M B), div_le_iff₀ y, abs_le]
    generalize C.rank / X.rank = t at *
    have : 0 ≤ ε * exc M B := dist_nonneg.trans d
    have u : exc N A ≤ exc M B + ε * exc M B := by linarith
    have w : exc M B ≤ exc N A + 2 * (ε * exc M B) := by linarith
    constructor <;> linarith [mul_le_mul_of_nonneg_left u s0, mul_le_mul_of_nonneg_left w s0, mul_le_mul_of_nonneg_left s1 this]
  · rw [excess_eq_zero₂.2 le_sup_left]; exact (dist_nonneg.trans d).trans l

end Sys.IsCut

namespace Cut

def Spans (k : SubField Ω) (X Y : Sys Ω) : Prop :=
  ∃ N A Z B : Ω.Sub Unit, k N ∧ k Z ∧ Z ≤ B ∧ N ⊓ A = N ⊓ B ∧ sys N A = X ∧ sys (N ⊔ Z) B = Y

private theorem same {Z} (n : k K) (z : k Z) (l : Z ≤ B) (e : K ⊓ A = K ⊓ B) :
    exc (K ⊔ Z) B = exc K A ∧ ∀ Λ, 0 ≤ Λ → (sys (K ⊔ Z) B).hull k Λ = (sys K A).hull k Λ :=
  have r : exc (K ⊔ Z) B = exc K A := by rw [exc, sup_assoc, sup_eq_right.2 l, ← exc, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, e]
  ⟨r, fun Λ p => by rw [Sys.hull_sys, Sys.hull_sys, r, unnormalisedHull_sup_of_le z p l, unnormalisedHull_congr n p e]⟩

theorem Spans.hull_eq (h : Spans k X Y) (l : 0 ≤ Λ) : Y.hull k Λ = X.hull k Λ := by
  obtain ⟨N, A, Z, B, n, z, le, e, rfl, rfl⟩ := h
  exact (same n z le e).2 Λ l

theorem Spans.mul_right (h : Spans k X Y) (q : k Q.source) : Spans k (X * Q) (Y * Q) := by
  obtain ⟨N, A, Z, B, kn, kz, le, e, rfl, rfl⟩ := h
  obtain ⟨S, M, P, ⟨n, a, z, b⟩, m, p, rfl⟩ := exists_apart Q fun S => On S N ∧ On S A ∧ On S Z ∧ On S B
  rw [Sys.source_mem_sys] at q
  refine ⟨N ⊓ M, A ⊔ P, Z ⊓ M, B ⊔ P, k.inf kn q, k.inf kz q, inf_le_of_left_le (le_sup_of_le_left le), ?_, (Maass.sys_mul n a m p).symm, ?_⟩
  · rw [kernel_inf_sup n a m p, kernel_inf_sup n b m p, e]
  · rw [Maass.sys_mul (Class.sup _ n z) b m p, (On.indep_compl n m).sup_inf (On.indep_compl z m)]

theorem Spans.isCut (s : Spans k X Y) (cut : Sys.IsCut k V j η C Y) :
    ∃ D, Sys.IsCut k V j η D X ∧ D.rank = C.rank ∧ ∀ Λ, 0 ≤ Λ → D.hull k Λ = C.hull k Λ := by
  obtain ⟨N, A, Z, B, kn, kz, le, e, rfl, rfl⟩ := s
  have ⟨_, _, _, _, b, _⟩ := cut
  obtain ⟨S, J, ⟨n, a, z, p⟩, b, o⟩ := b.exists_apart fun S => On S N ∧ On S A ∧ On S Z ∧ On S B
  have i {Z : Ω.Sub Unit} (z : On S Z) (l) := On.indep_compl z (o l)
  obtain ⟨K, h, rfl⟩ := cut.exists_on b (i (Class.sup _ n z)) (i p)
  have zero : IsCut k J 0 Z (N ⊔ Z) B := ⟨kz, le_sup_right, h.source, h.kernel, fun _ => Z, fun _ => kz, by simp, fun _ m _ => i z m,
    by simp [excess_eq_zero₂.2 (le_sup_of_le_left le)]⟩
  have c : k ((K ⊔ Z) ⊓ N) := k.inf (Class.sup _ h.const kz) kn
  have := RankLattice.isModular (α := Ω.Sub Unit)
  have u := same (A := A) c kz le (by rw [inf_assoc, e, inf_assoc])
  rw [inf_sup_assoc_of_le _ le_sup_right, inf_eq_left.2 (sup_le h.le le_sup_right)] at u
  have v := same h.const kz le rfl
  refine ⟨_, ⟨J, _, N, A, b, ((((h.sup zero).sub c inf_le_left).of_le inf_le_right (i n)).quot kn (e ▸ inf_le_right) (i a)).mono ?_, rfl, rfl⟩,
    by simp [← u.1, v.1], fun Λ l => (u.2 Λ l).symm.trans (v.2 Λ l)⟩
  simp [(same kn kz le e).1]

variable [Complete Ω]

theorem spans_fill (r : k.Rich) (v : k V.source) : Spans k V (V.fill k) := by
  obtain ⟨N, A, Z, n, z, c, e, f⟩ := exists_fill r v
  exact ⟨N, A, Z, _, n, z, le_sup_right, (inf_fill c).symm, e, by rwa [c.sup_eq_top]⟩

end Cut
end
end Maass
