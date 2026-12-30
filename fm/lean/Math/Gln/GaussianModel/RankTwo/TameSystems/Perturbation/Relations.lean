import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Span

namespace Maass.Varieties.Move
open GaussianFoundations GaussianFoundations.Galois Filter Finset Equiv

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {V C P : Sys Ω} {N A B Y : Ω.Sub Unit} {S : Set Site} {j : ℕ} {η q L : ℝ}

theorem exists_copy (c : S.Countable) {t : Set (Ω.Sub Unit)} (f : t.Finite) (g : Perm Site) (A : Ω.Sub Unit) :
    ∃ h : Perm Site, perm h A = perm g A ∧ ∀ O, Indep O (perm g A) → O ∈ t → On (h '' S)ᶜ O := by
  have := (f.sep fun O => Indep O (perm g A)).to_subtype
  choose T R ct _ d o a using fun O : {O ∈ t | Indep O (perm g A)} => O.2.2.exists_countable
  obtain ⟨U, sub, cu, fix⟩ := On.iInter a
  obtain ⟨h, e, far⟩ := exists_perm_disjoint cu (c.image g) (Set.countable_iUnion ct)
    (Set.disjoint_iUnion_left.2 fun O => (d O).mono_right (sub.trans (Set.iInter_subset _ O)))
  refine ⟨h * g, by rw [perm_mul, fix h e], fun O i m => On.compl (o ⟨O, m, i⟩) ?_⟩
  rw [Perm.coe_mul, Set.image_comp]
  exact (Set.disjoint_iUnion_left.1 far _).symm

theorem exists_filled (cut : Sys.IsCut k V j η C P) (p : k P.source) (fill : sys ⊤ A = V.fill k) (le : B ≤ A) (c : S.Countable) (o : On S B)
    (q0 : 0 ≤ q) (l0 : 0 ≤ L) (h : P.rank - C.rank + L * (η * P.rank) < j * ((1 - j * (1 - rk B)) * q)) :
    ∃ M E K : Ω.Sub Unit, On Sᶜ M ∧ On Sᶜ E ∧ sys M E = P ∧ k K ∧ K ≤ M ∧ exc M (E ⊔ B ⊔ K) + L * exc K (E ⊔ A) ≤ q := by
  by_contra! n
  obtain ⟨J, C, M, E, knife, ⟨-, cm, mj, ej, K, kk, ck, kj, sum⟩, rfl, rfl⟩ := cut
  have km : k M := by obtain ⟨g, e, -⟩ := Sys.exists_perm M E; simpa [e] using p
  have b1 := sub_nonneg.2 (rk_le_one B)
  have all (s : Finset (Fin j)) : ∃ D Z : Ω.Sub Unit, E ⊔ C ≤ Z ∧ D ≤ Z ∧ Indep D M ∧ Indep D E ∧ (∀ l ∉ s, Indep D (K l) ∧ Indep D (J l)) ∧
      1 - #s * (1 - rk B) ≤ rk D ∧ #s * ((1 - j * (1 - rk B)) * q) ≤ exc M Z + L * ∑ l ∈ s, exc (K l) (E ⊔ J l) := by
    induction s using Finset.induction with
    | empty => exact ⟨⊤, ⊤, by simp⟩
    | insert l s out ih =>
      obtain ⟨D, Z, cz, dz, dm, de, dl, big, many⟩ := ih
      obtain ⟨g, -, e⟩ := sys_eq_iff.1 (fill.trans (knife.copy l).symm)
      obtain ⟨g, f, off⟩ := exists_copy c (Set.toFinite ({D, M, E} ∪ (.range K ∪ .range J))) g A
      rw [e] at f off
      have ind (O : Ω.Sub Unit) (i) (m) : Indep (perm g B) O := On.indep_compl (On.image o g) (off O i m)
      have db := (ind D (dl l out).2 (by simp)).symm
      have dk := (dl l out).1
      have one : q < exc M (E ⊔ perm g B ⊔ K l ⊓ M) + L * exc (K l ⊓ M) (E ⊔ J l) := by
        have back (X Y : Ω.Sub Unit) : exc X Y = exc (perm g X) (perm g Y) := by simp
        have on {O : Ω.Sub Unit} (h : On (g '' S)ᶜ O) : On Sᶜ (perm g⁻¹ O) := by
          simpa [Set.image_compl_eq (Equiv.bijective _)] using On.image h g⁻¹
        have := n (perm g⁻¹ M) (perm g⁻¹ E) (perm g⁻¹ (K l) ⊓ perm g⁻¹ M) (on (off _ (mj l) (by simp))) (on (off _ (ej l) (by simp))) (sys_perm ..)
          (k.inf (k.perm_mem _ (kk l)) (k.perm_mem _ km)) inf_le_right
        rw [back, back (_ ⊓ _)] at this
        simpa only [Hom.map_sup, Hom.map_inf, ← perm_mul, mul_inv_cancel, perm_one, f] using this
      have j1 : (#s : ℝ) ≤ j := Nat.cast_le.2 (by simpa using s.card_le_univ)
      rw [card_insert_of_notMem out, sum_insert out, Nat.cast_succ]
      refine ⟨D ⊓ perm g B, Z ⊓ (E ⊔ perm g B ⊔ K l ⊓ M), le_inf cz (sup_le_sup le_sup_left (le_inf (ck l) cm)), inf_le_inf dz (le_sup_of_le_left le_sup_right),
        dm.inf_left (ind _ (mj l) (by simp)), de.inf_left (ind _ (ej l) (by simp)), fun m h => ?_, by rw [db.rk_inf, show rk (perm g B) = rk B by simp]; nlinarith [rk_le_one D], ?_⟩
      · rw [mem_insert, not_or] at h
        exact ⟨(dl m h.2).1.inf_left (ind _ (kj m l h.1) (by simp)), (dl m h.2).2.inf_left (ind _ (knife.indep m l h.1) (by simp))⟩
      have i : Indep D (E ⊔ perm g B ⊔ K l ⊓ M) := (de.sup_right db).sup_right (dk.inf_right dm)
      generalize E ⊔ perm g B ⊔ K l ⊓ M = W at *
      have a : exc M (Z ⊓ W) = exc M Z + exc (M ⊓ Z) W := by simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc]; ring
      have b : exc M W * rk D ≤ exc (M ⊓ Z) W := Cut.excess_inf_of_indep dm.symm i.symm ▸ excess_mono₃ (inf_le_inf_left _ dz) le_rfl
      have r0 := mul_nonneg l0 (exc_nonneg (K l) (E ⊔ J l))
      have r := mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_left : K l ⊓ M ≤ _) (le_refl (E ⊔ J l))) l0
      linarith [mul_le_mul_of_nonneg_right (one.le.trans (add_le_add le_rfl r)) (rk_nonneg D), mul_le_mul_of_nonneg_left (rk_le_one D) r0,
        mul_le_mul_of_nonneg_right big q0, mul_le_mul_of_nonneg_right j1 (mul_nonneg b1 q0)]
  obtain ⟨D, Z, cz, -, -, -, -, -, many⟩ := all univ
  simp only [Sys.rank_sys, card_univ, Fintype.card_fin] at h many
  linarith [Cut.excess_sup_of_le₄ (A := E) cm, excess_mono₃ (le_refl M) cz, mul_le_mul_of_nonneg_left sum l0]

variable [Complete Ω]

theorem exists_valued {w : ℝ} (r : k.Rich) (cut : Sys.IsCut k (sys N A) j η C P) (x : k N) (p : k P.source) (le : N ⊓ A ≤ Y) (w0 : 0 ≤ w) (l0 : 0 < L)
    (h : P.rank - C.rank + L * (η * P.rank) < j * ((1 - j * (exc N A + exc N B)) * (w * P.rank))) :
    ∃ K, Sys.Valued k (w / L) P K N B Y ∧ K.rank ∈ Set.Icc (P.rank * (exc N B - w)) (P.rank * exc N B) := by
  obtain ⟨Z, kz, co, fill⟩ : ∃ Z, k Z ∧ IsCompl N Z ∧ sys ⊤ (N ⊓ A ⊔ Z) = (sys N A).fill k := by
    obtain ⟨N', A', Z, -, kz, co, e, fill⟩ := Cut.exists_fill (V := sys N A) r (by obtain ⟨g, e, -⟩ := Sys.exists_perm N A; simpa [e])
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
    exact ⟨perm g Z, k.perm_mem g kz, .of_eq (by rw [← Hom.map_inf, co.inf_eq_bot]; simp) (by rw [← Hom.map_sup, co.sup_eq_top]; simp),
      (sys_eq_iff.2 ⟨g, by simp⟩).symm.trans fill⟩
  obtain ⟨S, c, n, a, b, y, z⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and ((eventually_on B).and ((eventually_on Y).and (eventually_on Z)))))
  have q0 := mul_nonneg w0 P.rank_nonneg
  have cor : 1 - rk (N ⊓ (A ⊓ B) ⊔ Z) = exc N (A ⊓ B) := by rw [← Cut.excess_top_inf_sup_of_isCompl co]; simp [exc]
  obtain ⟨M, E, K, m, e, rfl, kk, km, small⟩ := exists_filled (B := N ⊓ (A ⊓ B) ⊔ Z) cut p fill (by gcongr; exact inf_le_left) c (by in_class) q0 l0.le
    (h.trans_le (by rw [cor]; gcongr; exact excess_inf_le₂ ..))
  have mm : k M := by obtain ⟨g, e, -⟩ := Sys.exists_perm M E; simpa [e] using p
  rw [Sys.rank_sys] at *
  have prod (B : Ω.Sub Unit) (b : On S B) : exc (M ⊓ N) (E ⊔ B) = exc M E * exc N B := by rw [inf_comm, sup_comm, excess_inf_sup_of_on_compl₂ n b m e, mul_comm]
  obtain ⟨R, kr, rm, lo, hi⟩ : ∃ R, k R ∧ R ≤ M ⊓ N ∧ K ≤ R ⊔ Z ∧ R ≤ K ⊔ Z := by
    refine ⟨(K ⊔ M ⊓ Z) ⊓ (M ⊓ N), by in_class, inf_le_right, le_trans ?_ (sup_le_sup_left (inf_le_right (a := M)) _), inf_le_left.trans (sup_le_sup_left inf_le_right _)⟩
    rw [inf_sup_assoc_of_le _ le_sup_right, ← (On.indep_compl n m).symm.inf_sup (On.indep_compl z m).symm, co.sup_eq_top]
    simpa
  have rel : exc R (E ⊔ Y) ≤ exc K (E ⊔ (N ⊓ A ⊔ Z)) := calc
    _ ≤ exc R (E ⊔ (N ⊓ A ⊔ Z)) := by
      have := inf_sup_pow (On.indep_compl n e) (On.indep_compl (X := N ⊓ A ⊔ Z) (by in_class) e)
      rw [show E.pow Unit = E by ext; simp, Cut.inf_fill co] at this
      simp only [excess_eq_rank_sub_rank_inf₂, sup_comm E]
      exact sub_le_sub_left (rk_mono (le_inf inf_le_left (((inf_le_inf_right _ (le_sup_of_le_left (rm.trans inf_le_right))).trans this.ge).trans (sup_le_sup_right le _)))) _
    _ ≤ _ := (excess_mono₃ hi (by simp [le_sup_of_le_right])).trans (excess_sup_right_le K _ Z)
  have gen : exc (M ⊓ N) (E ⊔ B ⊔ R) ≤ exc M (E ⊔ (N ⊓ (A ⊓ B) ⊔ Z) ⊔ K) := calc
    _ ≤ exc (M ⊓ N) (E ⊔ A ⊓ B ⊔ R) := by gcongr; exact inf_le_right
    _ ≤ _ := by
      have o : On S (N ⊓ (A ⊓ B) ⊔ Z) := by in_class
      rw [Cut.excess_sup_of_le₄ rm, Cut.excess_sup_of_le₄ km, prod _ (by in_class), Cut.excess_sup_of_indep₃ (On.indep_compl o m).symm (On.indep_compl o e).symm, cor]
      refine sub_le_sub_left ?_ _
      have := inf_sup_pow (On.indep_compl n e) (On.indep_compl (X := A ⊓ B) (by in_class) e)
      rw [show E.pow Unit = E by ext; simp] at this
      refine ((excess_mono₃ lo (sup_assoc ..).le).trans (excess_sup_right_le R _ Z)).trans_eq ?_
      rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sup_comm E, this, ← inf_assoc, inf_of_le_left (le_sup_of_le_left (rm.trans inf_le_right)), sup_comm]
  have up : exc R (E ⊔ B) ≤ exc M E * exc N B := prod B b ▸ excess_mono₃ rm le_rfl
  rw [Cut.excess_sup_of_le₄ rm, prod B b] at gen
  refine ⟨sys R (E ⊔ B), ⟨M, E, R, S, ⟨n, b, y⟩, m, e, kr, rm, ?_, rfl, rfl⟩, ?_, by rwa [Sys.rank_sys]⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ l0]; nlinarith
  · rw [Sys.rank_sys]; linarith [mul_nonneg l0.le (exc_nonneg K (E ⊔ (N ⊓ A ⊔ Z)))]

end Maass.Varieties.Move
