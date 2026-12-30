import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Cover.Lemmas

noncomputable section
namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls RankTwoForms

variable {K F : RankTwoForms.Ground} (e : K.Hom F) {Λ s ε : ℝ}

def Lies (X : Sys (Fun F.k)) (P : Sys (Fun K.k)) (s ε : ℝ) : Prop :=
  ∃ N R A, F.S.V.const N ∧ K.S.V.const R ∧ K.S.V.field A ∧ N ≤ Fun.map e.emb R ∧ sys N (Fun.map e.emb A) = X ∧ sys R A = P ∧
    Sparse (K.S.V.field.image (Fun.map e.emb)) N (Fun.map e.emb A) s ε

namespace Pieces

theorem const_map {Z : (Fun K.k).Sub Unit} (z : K.S.V.const Z) : F.S.V.const (Fun.map e.emb Z) := e.change.toChange_apply Z ▸ e.change.toChange.const z
theorem field_map {Z : (Fun K.k).Sub Unit} (z : K.S.V.field Z) : F.S.V.field (Fun.map e.emb Z) := e.change.toChange_apply Z ▸ e.change.toChange.field z

theorem sys_map (R A : (Fun K.k).Sub Unit) : e.change.toChange.sys (sys R A) = sys (Fun.map e.emb R) (Fun.map e.emb A) :=
  (e.change.toChange_sys _).trans ((Sys.map_sys _ trivial trivial).trans (by simp))

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k E : SubField Ω} {N A B C : Ω.Sub Unit} {M : Sys Ω}

def spill (X : Sys Ω) (k : SubField Ω) (Λ : ℝ) : ℝ := (X.raw k (2 * Λ) - X.raw k Λ) / Λ

theorem excess_le_spill_of_isMinimiser (h : IsMinimiser k (2 * Λ) N A C) (l : 0 < Λ) : exc C A ≤ spill (sys N A) k Λ := by
  rw [spill, le_div_iff₀ l, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull]; linarith [h.tangent l.le]

theorem excess_sub_le_excess_sub (c : C ≤ N) (l : A ≤ B) : exc C A - exc C B ≤ exc N A - exc N B := by
  have := excess_submodular₄ N A C B
  rw [sup_of_le_left c, inf_of_le_right c, sup_of_le_right l, inf_of_le_left l] at this; linarith

theorem exists_product (n : k N) (c : k C) (le : C ≤ N) (ab : A ≤ B) (m : M.Over k E) (l : 0 < Λ) :
    ∃ Z : Sys Ω, Z.IsSub k (sys N A * M) ∧ (sys C A * M).IsSub k Z ∧ (sys N A * M).size - Z.size ≤ (sys N B * M).raw k (2 * Λ) ∧
      Z.rank ≤ (exc N A - exc N B + exc C B) * M.rank + spill (sys N B * M) k Λ := by
  obtain ⟨P, Q, S, oN, oA, oC, oB, oP, oQ, rfl⟩ := M.exists_apart₄ N A C B
  have p := (Sys.over_sys.1 m).1
  obtain ⟨J, j⟩ : ∃ J, IsMinimiser k (2 * Λ) (N ⊓ P) (B ⊔ Q) J := ⟨_, isMinimiser (k.inf n p) (by positivity) _⟩
  have sub : C ⊓ P ⊔ J ≤ N ⊓ P := sup_le (by gcongr) j.le
  rw [sys_mul oN oA oP oQ, sys_mul oC oA oP oQ, sys_mul oN oB oP oQ]
  refine ⟨_, Sys.isSub_sys (k.sup (k.inf c p) j.mem) sub _, Sys.isSub_sys (k.inf c p) le_sup_left _, ?_, ?_⟩
  · have := j.corank_le_unnormalisedHull
    rw [exc, sup_of_le_left j.le] at this
    simp only [Sys.size_sys, Sys.raw_sys_eq_unnormalisedHull]
    linarith [rk_mono (le_sup_right (a := C ⊓ P) (b := J))]
  · have h := excess_sub_le_excess_sub sub (sup_le_sup_right ab Q)
    have g : exc (C ⊓ P) (B ⊔ Q ⊔ J) ≤ exc (C ⊓ P) (B ⊔ Q) := excess_mono₃ le_rfl le_sup_left
    rw [excess_inf_sup_of_on_compl₂ oN oA oP oQ, excess_inf_sup_of_on_compl₂ oN oB oP oQ, Hulls.excess_sup_eq_add₅ _ (B ⊔ Q)] at h
    rw [excess_inf_sup_of_on_compl₂ oC oB oP oQ] at g
    simp only [Sys.rank_sys]
    linarith [excess_le_spill_of_isMinimiser j l]

end

variable {N : (Fun F.k).Sub Unit} {A B : (Fun K.k).Sub Unit} {T : Sys (Fun K.k)} {M : Sys (Fun F.k)}

abbrev wild (N : (Fun F.k).Sub Unit) (A : (Fun K.k).Sub Unit) : Sys (Fun F.k) := sys N (Fun.map e.emb A)

variable (N A B T M Λ s ε) in
structure Cut where
  (X Z : Sys (Fun F.k))
  R : Sys (Fun K.k)
  lies : Lies e X R s (ε * T.rank)
  x : X.IsSub F.S.V.const (e.change.toChange.sys T * wild e N A)
  z : Z.IsSub F.S.V.const (e.change.toChange.sys T * (wild e N A * M))
  r : R.IsSub K.S.V.const (T * sys ⊤ A)
  sub : (X * M).IsSub F.S.V.const Z
  size_x : (e.change.toChange.sys T * wild e N A).size - X.size ≤ (e.change.toChange.sys T * wild e N B).raw F.S.V.const (2 * Λ)
  size_z : (e.change.toChange.sys T * (wild e N A * M)).size - Z.size ≤ (e.change.toChange.sys T * (wild e N B * M)).raw F.S.V.const (2 * Λ)
  rank_r : R.rank ≤ T.rank * (rk B - rk A) + spill (e.change.toChange.sys T * wild e ⊤ B) F.S.V.const Λ
  rank_z : Z.rank ≤ (T.rank * ((wild e N A).rank - (wild e N B).rank) + spill (e.change.toChange.sys T * wild e ⊤ B) F.S.V.const Λ) * M.rank +
    spill (e.change.toChange.sys T * (wild e N B * M)) F.S.V.const Λ

theorem nonempty_cut (n : F.S.V.const N) (a : K.S.V.field A) (b : K.S.V.field B) (ab : A ≤ B) (t : T.Over K.S.V.const K.S.V.field)
    (m : M.Over F.S.V.const F.S.V.field) (h : Sparse (K.S.V.field.image (Fun.map e.emb)) N (Fun.map e.emb A) s ε) (s0 : 0 ≤ s) (l : 0 < Λ) : Nonempty (Cut e Λ s ε N A B T M) := by
  obtain ⟨S, cs, oN, oA, oB⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on B)))
  obtain ⟨P, Q, U, -, d, oP, oQ, rfl⟩ := T.exists_off cs
  replace oP := On.compl oP d
  replace oQ := On.compl oQ d
  have ⟨p, q, _⟩ := Sys.over_sys.1 t
  let j := Fun.map e.emb
  have w {A} (o : On S A) : e.change.toChange.sys (sys P Q) * wild e N A = wild e (N ⊓ j P) (A ⊔ Q) := by
    rw [sys_map, mul_comm, sys_mul oN (j.on o) (j.on oP) (j.on oQ), ← Hom.map_sup]
  have r {A} (o : On S A) : sys P Q * sys ⊤ A = sys P (A ⊔ Q) := by rw [mul_comm, sys_mul (Class.top _) o oP oQ, top_inf_eq]
  have g := h.mul s0 ((K.S.rich.hasPackingsAndSwaps_of_le_of_le K.S.V.le (K.S.rich.swaps_iff_le_exchangeable.1 K.S.V.swaps)).image j)
    ⟨P, K.S.V.le p, rfl⟩ ⟨Q, q, rfl⟩ cs oN (j.on oA) (j.on oP) (j.on oQ)
  rw [← Hom.map_sup, j.excess_hom_eq] at g
  obtain ⟨R, i⟩ : ∃ R, IsMinimiser K.S.V.const (2 * Λ) P (B ⊔ Q) R := ⟨_, isMinimiser p (by positivity) _⟩
  have np := F.S.V.const.inf n (const_map e p)
  have c := F.S.V.const.inf np (const_map e i.mem)
  have le := sup_le_sup_right ab Q
  obtain ⟨Z, z, sub, size, rank⟩ := exists_product np c inf_le_left (j.mono le) m l
  have i' : IsMinimiser F.S.V.const (2 * Λ) (j P) (j (B ⊔ Q)) (j R) := ⟨i.nonneg, const_map e p, const_map e i.mem, j.mono i.le, by
    rw [j.excess_hom_eq, j.excess_hom_eq, ← i.eq, ← e.change.toChange.rawHull p (K.S.V.field.sup b q) i.nonneg, ← e.change.toChange_apply, ← e.change.toChange_apply]⟩
  have small : exc R (B ⊔ Q) ≤ spill (e.change.toChange.sys (sys P Q) * wild e ⊤ B) F.S.V.const Λ := by
    rw [sys_map, mul_comm, sys_mul (Class.top _) (j.on oB) (j.on oP) (j.on oQ), ← Hom.map_sup, top_inf_eq, ← j.excess_hom_eq]
    exact excess_le_spill_of_isMinimiser i' l
  refine ⟨sys (N ⊓ j P ⊓ j R) (j (A ⊔ Q)), Z, sys R (A ⊔ Q), ⟨_, R, _, c, i.mem, K.S.V.field.sup a q, inf_le_right, rfl, rfl, fun Y y u => ?_⟩,
    ?_, ?_, ?_, sub, ?_, ?_, ?_, ?_⟩ <;> try simp only [← mul_assoc (e.change.toChange.sys _), w oA, w oB, r oA, r oB]
  · exact (excess_sub_le_excess_sub inf_le_left u).trans ((g Y y u).trans_eq (by rw [Sys.rank_sys]))
  · exact Sys.isSub_sys c inf_le_left _
  · exact z
  · exact Sys.isSub_sys i.mem i.le _
  · simpa only [Sys.size_sys, Sys.raw_sys_eq_unnormalisedHull, excess_eq_rank_sub_rank_inf₂] using i'.excess_le_rawHull np inf_le_right
  · exact size
  · have h := excess_sub_le_excess_sub i.le le
    have u := congrArg Sys.rank (r oA)
    have v := congrArg Sys.rank (r oB)
    simp only [Sys.rank_sys, Sys.rank_mul] at u v ⊢
    rw [← u, ← v, show exc ⊤ A = _ from exc.eq_1 .., show exc ⊤ B = _ from exc.eq_1 .., top_sup_eq, top_sup_eq] at h
    linarith
  · refine rank.trans ?_
    have u := congrArg Sys.rank (w oA)
    have v := congrArg Sys.rank (w oB)
    simp only [sys_map, Sys.rank_sys, Sys.rank_mul, (Fun.map e.emb).excess_hom_eq] at u v small ⊢
    gcongr (?_ + ?_) * _ + _
    · exact M.rank_nonneg
    · linarith
    · exact (excess_mono₃ inf_le_right le_rfl).trans ((j.excess_hom_eq ..).trans_le small)

end Pieces
end SteinbergRankThree.Descent
