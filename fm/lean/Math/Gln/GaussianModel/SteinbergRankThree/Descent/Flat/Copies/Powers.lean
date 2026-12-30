import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.NaturalTests

noncomputable section

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Finset

variable {Λ ε : ℝ} {S P : Set Site} {α : Type}

namespace Copy

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {g A Y : Ω.Sub Unit} {M : Sys Ω}

theorem sup_eq_map_pi [Fintype α] (A : α → Ω.Sub Unit) : univ.sup A = (Lin.Sub.pi A).map (.of (fun x u => ∑ a, x (a, u)) (by simp)) := by
  classical
  refine le_antisymm (Finset.sup_le fun a _ x m => Lin.Sub.mem_map.2 ⟨fun p => if p.1 = a then x p.2 else 0, ?_, by simp⟩) fun _ m => ?_
  · exact Lin.Sub.mem_pi.2 fun b => by by_cases h : b = a <;> simp only [h, ↓reduceIte]; exacts [m, zero_mem _]
  · obtain ⟨x, h, rfl⟩ := Lin.Sub.mem_map.1 m
    convert sum_mem (t := univ) fun a m => le_sup (f := A) m (Lin.Sub.mem_pi.1 h a)
    ext; simp

theorem inf_sup_eq_top {N D : Ω.Sub Unit} (o : On S g) (a : On S A) (p : On Sᶜ N) (top : g ⊔ A = ⊤) (all : N ⊔ D = ⊤) : g ⊓ N ⊔ (A ⊔ D) = ⊤ := by
  have e : exc N (g ⊓ N ⊔ A) = 0 := by
    have h (X) (x : On S X) := congrArg Sys.rank (sys_mul x a p (Class.bot _))
    simp only [Sys.rank_mul, Sys.rank_sys, sup_bot_eq] at h
    rw [sup_comm, Hulls.exc_sup_eq_sub_of_le inf_le_right, ← h g o, ← top_inf_eq N, ← h ⊤ (Class.top _)]
    simp [exc, top]
  rw [eq_top_iff, ← all, ← sup_assoc]; exact sup_le_sup_right (excess_eq_zero₂.1 e) _

theorem sys_pow {γ : α → Equiv.Perm Site} (d : Pairwise fun a b => Disjoint (γ a '' S) (γ b '' S)) (n : On S g) (o : On S A) (top : g ⊔ A = ⊤)
    (s : Finset α) : letI N := s.inf fun a => perm (γ a) g; letI K := s.sup fun a => perm (γ a) A; sys g A ^ #s = sys N K ∧ N ⊔ K = ⊤ := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨rfl, by simp⟩
  | cons a s m ih =>
    have off {X : Ω.Sub Unit} (x : On S X) (b) (h : b ∈ s) : On (γ a '' S)ᶜ (perm (γ b) X) := On.compl (On.image x _) (d fun e => m (e ▸ h))
    rw [card_cons, pow_succ', ih.1, ← sys_perm (γ a) g A, inf_cons, sup_cons]
    exact ⟨sys_mul (On.image n _) (On.image o _) (Class.finsetInf _ (off n)) (Class.finsetSup _ (off o)),
      inf_sup_eq_top (On.image n _) (On.image o _) (Class.finsetInf _ (off n)) (by simpa using congr(perm (γ a) $top)) ih.2⟩

def lack (k : SubField Ω) (Λ : ℝ) (X : Sys Ω) : ℝ := Λ * X.rank - X.raw k Λ

theorem source_mem_pow_mul {X : Sys Ω} (x : k X.source) (m : k M.source) (n : ℕ) : k (X ^ n * M).source :=
  Nat.rec (by simpa) (fun _ h => by rw [pow_succ', mul_assoc]; exact Sys.source_mem_mul x h) n

theorem lack_congr (c : k g) (l : 0 ≤ Λ) (d : Disjoint (g ⊔ A) Y) (n : ℕ) (m : k M.source) :
    lack k Λ (sys g (A ⊔ Y) ^ n * M) = lack k Λ (sys g A ^ n * M) := by
  have e : g ⊓ (A ⊔ Y) = g ⊓ A := by
    nth_rw 1 [← inf_sup_self (a := g) (b := A), inf_assoc, inf_comm (g ⊔ A), sup_inf_assoc_of_le _ le_sup_right, d.symm.eq_bot, sup_bot_eq]
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_assoc, ih (Sys.source_mem_mul (by simpa) m), mul_left_comm, pow_succ', mul_assoc]
    simp only [lack, Sys.unnormalizedHull_mul_congr c (source_mem_pow_mul (X := sys g A) (by simpa) m n) l e, Sys.rank_mul, Sys.rank_sys, excess_eq_rank_sub_rank_inf₂, e]

theorem lack_congr₂ {C N D R : Ω.Sub Unit} (c : k g) (a : k N) (l : 0 ≤ Λ) (le : C ≤ g ⊔ A) (d : Disjoint (g ⊔ A) Y) (d' : Disjoint (N ⊔ D) R) (n : ℕ) :
    lack k Λ (sys g (C ⊔ (A ⊔ Y)) ^ n * sys N (D ⊔ R)) = lack k Λ (sys g (C ⊔ A) ^ n * sys N D) := by
  rw [← sup_assoc, lack_congr c l (by rwa [sup_left_comm, sup_of_le_right le]) n (by simpa)]
  simpa [mul_comm] using lack_congr a l d' 1 (source_mem_pow_mul (X := sys g (C ⊔ A)) (M := 1) (by simpa) (Sys.Over.one (F := k)).source n)

theorem lack_pow_mul {n : ℕ} {γ : Fin n → Equiv.Perm Site} (d : Pairwise fun a b => Disjoint (γ a '' S) (γ b '' S)) (o : On S g) (a : On S A)
    (y : On S Y) (top : g ⊔ Y = ⊤) {N D : Ω.Sub Unit} (p : On (⋃ a, γ a '' S)ᶜ N) (q : On (⋃ a, γ a '' S)ᶜ D) (all : N ⊔ D = ⊤) :
      letI K := (univ.sup fun a => perm (γ a) A) ⊔ ((univ.sup fun a => perm (γ a) Y) ⊔ D)
      lack k Λ (sys g (A ⊔ Y) ^ n * sys N D) = Λ - Λ * rk K - rawHull k Λ ((univ.inf fun a => perm (γ a) g) ⊓ N) K := by
  have h {X : Ω.Sub Unit} (x : On S X) (b) (_ : b ∈ univ) : On (⋃ a, γ a '' S) (perm (γ b) X) :=
    On.mono (On.image x _) (Set.subset_iUnion (γ · '' S) b)
  obtain ⟨e, t⟩ := sys_pow d o (Class.sup _ a y) (by rw [sup_left_comm, top, sup_top_eq]) univ
  have u := Class.finsetInf _ (h o)
  have v := Class.finsetSup _ (h (Class.sup _ a y))
  rw [card_fin] at e
  rw [e, sys_mul u v p q, lack, Sys.rank_sys, exc, inf_sup_eq_top u v p t all, ← sup_assoc, ← Finset.sup_sup]
  simp [Pi.sup_def, mul_sub]

variable [Complete Ω] (r : k.Rich) (c : k g) (o : On P g) (y : On Pᶜ Y) (d : dist (g ⊓ A) (g ⊓ Y) ≤ ε * rk g) (l : 0 ≤ Λ)
include r c o y d l

theorem abs_lack_sub (m : k M.source) : |lack k Λ (sys g A * M) - rk g * lack k Λ (sys ⊤ Y * M)| ≤ 2 * Λ * ε * rk g * M.rank := by
  have e : sys g Y * M = sys ⊤ Y * M * sys g ⊥ := by
    rw [mul_comm _ (sys g ⊥), ← mul_assoc, sys_mul o (Class.bot _) (Class.top _) y, inf_top_eq, bot_sup_eq]
  have eq : rk g * lack k Λ (sys ⊤ Y * M) = lack k Λ (sys g Y * M) := by
    rw [e, lack, lack, Sys.unnormalizedHull_mul_const (Y := sys g ⊥) r (Sys.source_mem_mul (by simp) m) (by simpa) (by simp) l, Sys.rank_mul _ (sys g ⊥),
      Sys.rank_sys g ⊥, excess_bot₂]
    ring
  have p : exc (g ⊓ A) Y ≤ ε * rk g := ((excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ _ _)).trans d
  have q : exc (g ⊓ Y) A ≤ ε * rk g := ((excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ _ _)).trans ((dist_comm _ _).trans_le d)
  have := M.rank_nonneg
  simp only [eq, abs_le]
  simp only [lack, Sys.rank_mul, Sys.rank_sys]
  constructor
  · linear_combination Sys.mul_le_add_inf c m l A Y + Λ * M.rank * (p + q + Hulls.excess_le_add_inf₂ g Y A)
  · linear_combination Sys.mul_le_add_inf c m l Y A + Λ * M.rank * (p + q + Hulls.excess_le_add_inf₂ g A Y)

theorem abs_lack_pow_sub (e : 0 ≤ ε) (n : ℕ) (m : k M.source) :
    |lack k Λ (sys g A ^ n * M) - rk g ^ n * lack k Λ (sys ⊤ Y ^ n * M)| ≤ rk g ^ n * (n * (2 * Λ * M.rank) * ε) := by
  induction n generalizing M with
  | zero => simp
  | succ n ih =>
    have p := ih (M := sys g A * M) (Sys.source_mem_mul (by simpa) m)
    have q := abs_lack_sub r c o y d l (source_mem_pow_mul (X := sys ⊤ Y) (by simp) m n)
    have := M.rank_nonneg
    have := rk_nonneg g
    have a : (sys g A).rank ≤ rk g := (Sys.rank_le_size _).trans (by simp)
    have b : (sys ⊤ Y).rank ^ n ≤ 1 := pow_le_one₀ (Sys.rank_nonneg _) ((Sys.rank_le_size _).trans (by simp))
    rw [← mul_assoc (sys g A ^ n), ← pow_succ, mul_left_comm (sys ⊤ Y ^ n), Sys.rank_mul] at p
    rw [← mul_assoc (sys ⊤ Y), ← pow_succ', Sys.rank_mul, Sys.rank_pow] at q
    grw [a] at p; grw [b] at q
    rw [abs_le] at p q ⊢; push_cast
    exact ⟨by linear_combination p.1 + rk g ^ n * q.1, by linear_combination p.2 + rk g ^ n * q.2⟩

end Copy

namespace Base.Over.Hom

open Copy

variable {G : HaarGroup} {A : Base G} {B E : A.Over} {C : B.k.Sub Unit} {g K Y : B.Ω.Sub Unit} {M : Sys B.Ω}

structure Rises (r : B.Hom E) (S P : Set Site) (C : B.k.Sub Unit) (C' : E.k.Sub Unit) : Prop where
  countable : (S ∪ P).Countable
  disjoint : Disjoint S P
  «on» : On (S ∪ P) C
  on_copy : On (S ∪ P) C'
  rk_eq : rk C' = rk C
  le {α ι : Type} [Finite α] [Finite ι] (γ : α → Equiv.Perm Site) {Z : B.k.Sub ((α × ι) × Unit)} :
    (Pairwise fun a b => Disjoint (γ a '' (S ∪ P)) (γ b '' (S ∪ P))) → On (⋃ a, γ a '' S)ᶜ Z →
      rk ((Lin.Sub.pi fun p : α × ι => perm (γ p.1) C) ⊓ Z) ≤ rk ((Lin.Sub.pi fun p : α × ι => perm (γ p.1) C') ⊓ r.emb Z)

def Near (r : B.Hom E) (ε : ℝ) (Y : B.Ω.Sub Unit) (Y' : E.Ω.Sub Unit) : Prop := ∃ S P C C' g K, r.Rises S P C C' ∧ On Pᶜ Y ∧ On Pᶜ Y' ∧
  B.v.const g ∧ g ≠ ⊥ ∧ On P g ∧ B.v.field K ∧ On P K ∧ B.const C ≤ g ⊔ K ∧ E.const C' ≤ r.fn.emb g ⊔ r.fn.emb K ∧
    dist (g ⊓ (B.const C ⊔ K)) (g ⊓ Y) ≤ ε * rk g ∧ dist (r.fn.emb g ⊓ (E.const C' ⊔ r.fn.emb K)) (r.fn.emb g ⊓ Y') ≤ ε * rk g

theorem Rises.falls {r : B.Hom E} {C'} (h : r.Rises S P C C') [Fintype α] {γ : α → Equiv.Perm Site}
    (d : Pairwise fun a b => Disjoint (γ a '' (S ∪ P)) (γ b '' (S ∪ P))) :
      r.Falls (⋃ a, γ a '' S) (univ.sup fun a => perm (γ a) C) (univ.sup fun a => perm (γ a) C') := by
  rw [sup_eq_map_pi, sup_eq_map_pi]
  refine .map (.of_inf (by simp [h.rk_eq]) fun β _ Z o => ?_) _
  let q : (α × β) × Unit ≃ β × α × Unit := ((Equiv.prodComm ..).prodCongr (.refl _)).trans (.prodAssoc ..)
  have e {L : Lin} [Ranked L] (X : α → L.Sub Unit) (Z) :
      rk ((Lin.Sub.pi X).right β ⊓ Z) = rk ((Lin.Sub.pi fun p : α × β => X p.1) ⊓ Z.reindex q.symm) := by
    rw [← rk_reindex q.symm]; congr 1; ext; simp [q, forall_comm (α := α)]
  rw [e, e, ← Lax.map_reindex]
  exact h.le γ d (Class.reindex _ o)

variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {j : SitedFieldEmbedding A.k k} {r : B.Hom (A.extend j)}

theorem Rises.lack_le_of_top {C'} (h : r.Rises S P C C') (c : B.v.const g) (o : On P g) (f : B.v.field K) (u : On P K) (top : g ⊔ K = ⊤)
    {N D} (a : B.v.const N) (b : B.v.field D) (all : N ⊔ D = ⊤) (l : 0 ≤ Λ) (n : ℕ) :
      lack B.v.const Λ (Maass.sys g (B.const C ⊔ K) ^ n * Maass.sys N D) ≤
        lack (A.extend j).v.const Λ (Maass.sys (r.fn.emb g) ((A.extend j).const C' ⊔ r.fn.emb K) ^ n * Maass.sys (r.fn.emb N) (r.fn.emb D)) := by
  obtain ⟨V, v, p, q⟩ := Sys.exists_sites N D
  obtain ⟨γ, ⟨-, -, d⟩, off⟩ := GaussianFoundations.exists_copies (Fin n) Set.countable_empty h.countable v (Set.empty_disjoint _)
  replace off := (Set.disjoint_iUnion_right.2 off).symm
  replace p := On.compl p off
  replace q := On.compl q off
  have c' := B.v.const_le c
  have a' := B.v.const_le a
  have pub {X : B.Ω.Sub Unit} (x : On P X) (b) (_ : b ∈ univ) : On (⋃ a, γ a '' S)ᶜ (perm (γ b) X) :=
    On.compl (On.image x _) <| Set.disjoint_iUnion_left.2 fun a => by
      obtain rfl | ne := eq_or_ne a b
      exacts [(Set.disjoint_image_iff (γ a).injective).2 h.disjoint, (d ne).mono (Set.image_mono le_sup_left) (Set.image_mono le_sup_right)]
  have sub : (⋃ a, γ a '' (S ∪ P))ᶜ ⊆ (⋃ a, γ a '' S)ᶜ := by gcongr; simp
  have k (b) (_ : b ∈ univ) := B.v.field.perm_mem (γ b) f
  have s (b) (_ : b ∈ univ) := B.v.const.perm_mem (γ b) c
  have s' (b m) := B.v.const_le (s b m)
  have le := (h.falls d).rawHull_le (Class.sup _ (Class.finsetSup _ k) b) (Class.sup _ (Class.finsetSup _ (pub u)) (On.mono q sub))
    (Class.inf _ (Class.finsetInf _ s) a) (Class.inf _ (Class.finsetInf _ (pub o)) (On.mono p sub)) l
  rw [r.fn.emb.map_sup (Class.finsetSup _ k) b, r.fn.emb.map_inf (Class.finsetInf _ s') a', r.fn.emb.map_finsetSup k, r.fn.emb.map_finsetInf s'] at le
  simp only [r.fn.emb.map_perm _ f, r.fn.emb.map_perm _ c', GaussianFoundations.Hom.map_finsetSup, SitedFieldEmbedding.map_perm] at le
  rw [lack_pow_mul d (On.inr o) (B.const.on h.on) (On.inr u) top p q all,
    lack_pow_mul d (On.inr (r.fn.emb.on c' o)) (SitedFieldEmbedding.on _ h.on_copy) (On.inr (r.fn.emb.on f u))
    (by rw [← r.fn.emb.map_sup c' f, top]; simp) (r.fn.emb.on a' p) (r.fn.emb.on b q) (by rw [← r.fn.emb.map_sup a' b, all]; simp)]
  linarith

theorem Rises.lack_le {C'} (h : r.Rises S P C C') (c : B.v.const g) (o : On P g) (f : B.v.field K) (u : On P K) (le : B.const C ≤ g ⊔ K)
    (le' : (A.extend j).const C' ≤ r.fn.emb g ⊔ r.fn.emb K) (m : M.Over B.v.const B.v.field) (l : 0 ≤ Λ) (n : ℕ) :
      lack B.v.const Λ (Maass.sys g (B.const C ⊔ K) ^ n * M) ≤
        lack (A.extend j).v.const Λ (Maass.sys (r.fn.emb g) ((A.extend j).const C' ⊔ r.fn.emb K) ^ n * r.sys M) := by
  obtain ⟨N, D, rfl⟩ := M.exists_rep
  obtain ⟨a, b, -⟩ := Sys.over_sys.1 m
  have c' := B.v.const_le c
  have a' := B.v.const_le a
  obtain ⟨Q, q, off, compl⟩ := B.v.rich.exists_isCompl_off (B.v.field_le_overfield_const (Class.sup _ c' f)) (h.countable.mono le_sup_left)
    (On.compl (Class.sup _ o u) h.disjoint)
  obtain ⟨R, s, compl'⟩ := B.v.rich.exists_isCompl (B.v.field_le_overfield_const (Class.sup _ a' b))
  replace q := B.v.const_le q
  replace s := B.v.const_le s
  obtain ⟨V, sub, v, w⟩ := On.exists_countable off
  have more : S ∪ P ⊆ S ∪ (P ∪ V) := by gcongr; simp
  have key := Rises.lack_le_of_top (r := r) (P := P ∪ V) ⟨Set.union_assoc .. ▸ h.countable.union v,
    h.disjoint.union_right (Set.subset_compl_iff_disjoint_left.1 sub), On.mono h.on more, On.mono h.on_copy more, h.rk_eq,
    fun γ _ d => h.le γ (d.mono fun _ _ => .mono (Set.image_mono more) (Set.image_mono more))⟩ c (On.inl o) (Class.sup _ f q)
    (Class.sup _ (On.inl u) (On.inr w)) (sup_assoc g K Q ▸ compl.sup_eq_top) a (Class.sup _ b s) (sup_assoc N D R ▸ compl'.sup_eq_top) l n
  have map {X Y Z : B.Ω.Sub Unit} (x : B.v.field X) (y : B.v.field Y) (z : B.v.field Z) (d : IsCompl (X ⊔ Y) Z) :
      Disjoint (r.fn.emb X ⊔ r.fn.emb Y) (r.fn.emb Z) := by
    rw [disjoint_iff, ← r.fn.emb.map_sup x y, ← r.fn.emb.map_inf (Class.sup _ x y) z, d.inf_eq_bot]; simp
  rw [sys, Sys.map_sys _ a' b]
  rwa [r.fn.emb.map_sup f q, r.fn.emb.map_sup b s, lack_congr₂ c a l le compl.1 compl'.1,
    lack_congr₂ (r.fn.const c) (r.fn.const a) l le' (map c' f q compl) (map a' b s compl')] at key

theorem hull_pow_le {Y'} (h : ∀ ε > 0, r.Near ε Y Y') (e : rk Y' = rk Y) (m : M.Over B.v.const B.v.field) (l : 0 ≤ Λ) (n : ℕ) :
    (Maass.sys ⊤ Y' ^ n * r.sys M).hull (A.extend j).v.const Λ ≤ (Maass.sys ⊤ Y ^ n * M).hull B.v.const Λ := by
  have rank : (r.sys M).rank = M.rank := Sys.rank_map _ B.v.const_le m
  have eq : (Maass.sys ⊤ Y' ^ n * r.sys M).rank = (Maass.sys ⊤ Y ^ n * M).rank := by simp [rank, exc, e]
  suffices k : lack B.v.const Λ (Maass.sys ⊤ Y ^ n * M) ≤ lack (A.extend j).v.const Λ (Maass.sys ⊤ Y' ^ n * r.sys M) by
    rw [lack, lack, eq] at k
    rw [Sys.hull_eq_div, Sys.hull_eq_div, eq]; exact div_le_div_of_nonneg_right (by linarith) (Sys.rank_nonneg _)
  refine le_of_forall_pos_le_add fun δ d => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (half_pos d) (n * (2 * Λ * M.rank))
  obtain ⟨S, P, C, C', g, K, rises, y, y', c, z, o, f, u, le, le', near, near'⟩ := h ε e
  have same := r.fn.emb.rk_eq (B.v.const_le c)
  have p := (abs_le.1 (abs_lack_pow_sub B.v.rich c o y near l e.le n m.source)).1
  have q := (abs_le.1 (abs_lack_pow_sub (A.extend j).v.rich (r.fn.const c) (r.fn.emb.on (B.v.const_le c) o) y' (same ▸ near') l e.le n
    (r.over_sys m).source)).2
  rw [same, rank] at q
  have pos : 0 < rk g ^ n := pow_pos ((rk_nonneg g).lt_of_ne' (by simpa)) n
  refine le_of_mul_le_mul_left ?_ pos
  linarith [rises.lack_le c o f u le le' m l n, mul_lt_mul_of_pos_left small pos]

end Base.Over.Hom

end SteinbergRankThree.Descent
