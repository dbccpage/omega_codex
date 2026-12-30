import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SectionGluing
import Gln.GaussianModel.Foundations.Sites.Words
import Gln.GaussianModel.Foundations.Galois.LinearAlgebra

namespace SteinbergRankThree.Separation.Polynomials
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {K : Lin} [Tensor K] {ι P : Type}

theorem exists_disjoint_sites [Fintype ι] {p : ι → Set Site → Prop} (h : ∀ i, ∀ T : Set Site, T.Countable → ∃ F : Set Site, F.Countable ∧ Disjoint F T ∧ p i F)
    {T : Set Site} (c : T.Countable) :
    ∃ F : ι → Set Site, (∀ i, (F i).Countable ∧ Disjoint (F i) T ∧ p i (F i)) ∧ Pairwise fun i j => Disjoint (F i) (F j) := by
  classical
  suffices ∀ s : Finset ι, ∃ F : ι → Set Site, (∀ i ∈ s, (F i).Countable ∧ Disjoint (F i) T ∧ p i (F i)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i) (F j) by
    simpa [Pairwise] using this univ
  intro s
  induction s using Finset.induction generalizing T with
  | empty => simp
  | insert i s n ih =>
    obtain ⟨G, a, b, d⟩ := h i T c
    obtain ⟨F, e, f⟩ := ih (c.union a)
    simp only [Set.disjoint_union_right] at e
    exact ⟨fun j => if j = i then G else F j, by grind, by grind [Disjoint.symm]⟩

variable {S : ι → Set Site} (d : Pairwise fun i j => Disjoint (S i) (S j))
include d

theorem excess_finsetInf_finsetSup_eq_prod {X Y : ι → K.Sub Unit} (x : ∀ i, On (S i) (X i)) (y : ∀ i, On (S i) (Y i)) (s : Finset ι) :
    exc (s.inf X) (s.sup Y) = ∏ i ∈ s, exc (X i) (Y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s n ih =>
    have a : On (S i)ᶜ (s.inf X) := (On _).finsetInf fun j m => On.compl (x j) (d (by grind))
    have b : On (S i)ᶜ (s.sup Y) := (On _).finsetSup fun j m => On.compl (y j) (d (by grind))
    rw [inf_insert, sup_insert, prod_insert n, ← ih]
    have e (Q : K.Sub Unit) : Q.right Unit = Q.left Unit := by ext; simp
    have := excess_tensor₂ (x i) (y i) a b
    rw [Lin.Sub.tens, e, e, ← Lin.Sub.left_inf, ← Lin.Sub.left_sup, excess_left₂] at this
    simpa

theorem finsetInf_sup_le [Fintype P] [Nonempty P] [Fintype ι] [DecidableEq ι] {X : ι → P → K.Sub Unit} (x : ∀ i p, On (S i) (X i p)) (s : Finset ι) :
    (s.inf fun i => univ.sup (X i)) ≤ univ.sup fun p : ι → P => s.inf fun i => X i (p i) := by
  induction s using Finset.induction with
  | empty => simp [sup_const univ_nonempty]
  | insert i s n ih =>
    have a (p : ι → P) : On (S i)ᶜ (s.inf fun i => X i (p i)) := (On _).finsetInf fun j m => On.compl (x j _) (d (by grind))
    have k {α : Type} [Fintype α] {X : α → K.Sub Unit} {Q : K.Sub Unit} (h : ∀ a, Indep (X a) Q) : univ.sup X ⊓ Q = univ.sup fun a => X a ⊓ Q := by
      simpa using finsetSup_inf_pow (s := univ) fun a _ => h a
    grw [inf_insert, ih, k fun q => On.indep_compl (x i q) ((On _).finsetSup fun p _ => a p)]
    refine Finset.sup_le fun q _ => ?_
    rw [inf_comm, k fun p => (On.indep_compl (x i q) (a p)).symm]
    refine Finset.sup_le fun p _ => le_sup_of_le (mem_univ (Function.update p i q)) ?_
    rw [inf_insert, Function.update_self, inf_comm]
    exact inf_le_inf_left _ (inf_congr rfl fun j m => by rw [Function.update_of_ne (by grind)]).le

omit d in
theorem exists_injective [Datum] [Complete K] [IsRich K] {𝒥 : Jets K} {U V : Set Addr} {s w η α : ℝ} {A : Addr → K.Sub Unit} {S T : Set Site}
    (h : 𝒥.IsFunction w s V η A) (cut : 𝒥.HasCutoffs) (hw : 0 < w) (hs : 0 < s) (hα : 0 ≤ α) (hη : 0 ≤ η) (r : ∀ u, α + η ≤ rk (A u))
    (cS : S.Countable) (a : ∀ u, On S (A u)) (d : Disjoint S 𝒥.sites) (cU : IsCompact (closure U)) (v : V ∈ 𝓝 0) (cT : T.Countable) :
    ∃ F : Set Site, F.Countable ∧ Disjoint F T ∧ ∃ (M : K.Map Unit Unit) (X : K.Sub Unit), (On (S ∪ F ∪ 𝒥.sites)).HasMap M ∧
      On (S ∪ F) X ∧ rk X = α ∧ 𝒥.IsSection (2 * w) s V A M ∧ ∀ t, ∀ x ∈ X, x ∈ 𝒥.sub U t → M x = 0 → x = 0 := by
  obtain ⟨n, c, u, rfl, dis, near⟩ := exists_pieces cU v
  have one : rk (A 0) ≤ 1 := by simpa using rk_mono (le_top (a := A 0))
  obtain ⟨F, M, X, cF, dF, m, o, e, sec, k⟩ :=
    h.exists_glue cut hw hs ⟨hα, by linarith [r 0]⟩ cS a d cT (u := u) dis fun p => (near p).2 _ (near p).1
  rw [Set.disjoint_union_right] at dF
  refine ⟨F, cF, dF.1, M, X, m, o, e, sec, fun t => ?_⟩
  suffices ∀ s : Finset (Fin n), ∀ x ∈ X, x ∈ 𝒥.sub (⋃ p ∈ s, c p) t → M x = 0 → x = 0 by simpa using this univ
  intro s
  induction s using Finset.induction with
  | empty => simp +contextual [𝒥.sub_empty]
  | insert p s n ih =>
    intro x hX j z
    have i c : Indep X (𝒥.sub c t) := On.indep o (𝒥.on_sub ..) (d.union_left dF.2)
    have := Lin.Sub.mem_inf.2 ⟨hX, j⟩
    rw [set_biUnion_insert, 𝒥.sub_union, (i _).inf_sup (i _), Lin.Sub.mem_sup] at this
    obtain ⟨x, ⟨hx, jx⟩, y, ⟨hy, jy⟩, rfl⟩ := this
    rw [map_add] at z
    have zx : M x ∈ 𝒥.sub (c p) t ⊓ 𝒥.sub (⋃ p ∈ s, c p) t :=
      Lin.Sub.mem_inf.2 ⟨sec.poly.sub jx, eq_neg_of_add_eq_zero_left z ▸ neg_mem (sec.poly.sub jy)⟩
    rw [𝒥.sub_inf, (Set.disjoint_iUnion₂_right.2 fun q m => dis (by grind)).inter_eq, 𝒥.sub_empty, Lin.Sub.mem_bot] at zx
    obtain ⟨X', l, Y, -, -, b, -, inj⟩ := k p
    obtain rfl : X' = X := eq_of_le_of_rk_le l (e ▸ (le_min le_rfl (by linarith [r (u p)])).trans b)
    rw [inj t x hx jx (zx ▸ zero_mem _), ih y hy jy (by simpa [zx] using z), add_zero]

end SteinbergRankThree.Separation.Polynomials
