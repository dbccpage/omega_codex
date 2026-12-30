import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.FailingTests
noncomputable section
namespace SteinbergRankThree.CoordinateGeneration.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {N : Lin} [Sited N] {m : ℕ} {U : Fin m → Type} [∀ i, Fintype (U i)] [∀ i, Inhabited (U i)] {S : Fin m → Set Site} {c : ℝ}
  {r : Fin m → ℝ} {Z : Fin m → N.Sub Unit} {K : ∀ i, U i → N.Sub Unit} {Y Y' : N.Sub Unit}

variable (Z K Y Y') in
def relations : N.Sub (∀ i, U i) :=
  (univ.sup fun i => ((univ.inf Z ⊓ Y).pow (∀ i, U i)).map (.pull fun u => Function.update u i default)) ⊔
    directSumSub₃ fun u => (univ.sup fun i => K i (u i)) ⊔ Y'

omit [Sited N] in
theorem relations_le {U : Fin (m + 1) → Type} [∀ i, Fintype (U i)] [∀ i, Inhabited (U i)] (Z) (K : ∀ i, U i → N.Sub Unit) :
    relations Z K Y Y' ≤ reindex (Fin.consEquiv U) (((Z 0).pow _ ⊓ ((univ.inf fun i : Fin m => Z i.succ) ⊓ Y).pow _).map (.pull Prod.snd) ⊔
      Lin.Sub.pi fun u => (K 0 u).pow _ ⊔ relations (fun i : Fin m => Z i.succ) (fun i => K i.succ) Y Y') := by
  rw [reindex_sup]
  rw [relations, sup_le_iff, Finset.sup_le_iff, Fin.forall_fin_succ]
  refine ⟨⟨fun _ => le_sup_of_le_left ?_, fun i _ => le_sup_of_le_right ?_⟩, le_sup_of_le_right fun x h => ?_⟩
  · refine map_le_iff.2 fun x h => mem_comap.2 (mem_reindex.2 (Lin.Sub.mem_map.2 ⟨fun u => x (Fin.cons default u), ?_, by simp [Fin.consEquiv]⟩))
    simp_all
  · refine map_le_iff.2 fun x h => mem_comap.2 (mem_reindex.2 (Lin.Sub.mem_pi.2 fun a => ?_))
    refine (le_sup_of_le_right (le_sup_of_le_left (le_sup (mem_univ i))) : _ ≤ _ ⊔ relations _ _ Y Y') (Lin.Sub.mem_map.2 ?_)
    exact ⟨fun u => x (Fin.cons a u), by simp_all, by simp [Fin.consEquiv]⟩
  · have l (u : ∀ i, U i) : (univ.sup fun i => K i (u i)) ⊔ Y' ≤ K 0 (u 0) ⊔ ((univ.sup fun i : Fin m => K i.succ (u i.succ)) ⊔ Y') := by
      rw [Fin.univ_succ, sup_cons, sup_map, sup_assoc]; rfl
    choose y a z b e using fun u => Lin.Sub.mem_sup.1 (l u (mem_directSumSub₃.1 h u))
    refine mem_reindex.2 (Lin.Sub.mem_pi.2 fun p => Lin.Sub.mem_sup.2 ⟨fun u => y (Fin.cons p u) (), Lin.Sub.mem_pow.2 fun u => a (Fin.cons p u),
      fun u => z (Fin.cons p u) (), ?_, funext fun u => congrFun (e (Fin.cons p u)) ()⟩)
    exact (le_sup_right : _ ≤ relations _ _ Y Y') (mem_directSumSub₃.2 fun u => b (Fin.cons p u))

variable (h : ∀ i, Fails (S i) (Z i) (K i) (r i) c) (d : Pairwise fun i j => Disjoint (S i) (S j))
include h d

omit [∀ i, Inhabited (U i)] in
theorem excess_jets_eq_prod_mul (y : ∀ i, On (S i)ᶜ Y) (y' : ∀ i, On (S i)ᶜ Y') (u : ∀ i, U i) (s : Finset (Fin m)) :
    exc (s.inf Z ⊓ Y) ((s.sup fun i => K i (u i)) ⊔ Y') = (∏ i ∈ s, r i) * exc Y Y' := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n e =>
    have k j (m : j ∈ s) := d (ne_of_mem_of_not_mem m n).symm
    rw [inf_cons, sup_cons, prod_cons, inf_assoc, sup_assoc, mul_assoc, ← e]
    exact (h i).exc_eq _ ((On _).inf ((On _).finsetInf fun j m => On.compl (h j).on_source (k j m)) (y i))
      ((On _).sup ((On _).finsetSup fun j m => On.compl ((h j).on_K _) (k j m)) (y' i))

theorem prod_mul_excess_le_excess_relations (p : 0 ≤ c) (y : ∀ i, On (S i)ᶜ Y) (y' : ∀ i, On (S i)ᶜ Y') :
    (∏ i, c * (Fintype.card (U i) * r i)) * exc Y Y' ≤ exc ((univ.inf Z ⊓ Y).pow _) (relations Z K Y Y') := by
  induction m with
  | zero => simp [relations, exc_pow_directSumSub]
  | succ m k =>
    have := (h 0).pos
    have a (i : Fin m) := On.compl (h i.succ).on_source (d i.succ_ne_zero.symm)
    have b (i : Fin m) u := On.compl ((h i.succ).on_K u) (d i.succ_ne_zero.symm)
    grw [Fin.prod_univ_succ, mul_assoc, k (fun i => h i.succ) (d.comp_of_injective (Fin.succ_injective m)) (fun i => y _) fun i => y' _]
    refine ((h 0).cardMulExcessLe (by in_class) (by unfold relations directSumSub₃; in_class)).trans ?_
    rw [← excess_reindex (e := Fin.consEquiv U)]
    refine excess_mono₃ (fun x m => Lin.Sub.mem_pow.2 ((Fin.consEquiv U).surjective.forall.2 ?_)) (relations_le Z K)
    simp_all [Fin.forall_fin_succ]

theorem excess_le_of_le_relations (p : 0 ≤ c) {X} (y : ∀ i, On (S i)ᶜ Y) (y' : ∀ i, On (S i)ᶜ Y') (x : ∀ i, On (S i)ᶜ X) (l : X ≤ Y)
    (k : (univ.inf Z ⊓ X).pow _ ≤ relations Z K Y Y') : exc X Y' ≤ (1 - c ^ m) * exc Y Y' := by
  have e := (prod_mul_excess_le_excess_relations h d p y y').trans (excess_mono₃ le_rfl (sup_le k le_sup_right))
  rw [excess_sup_eq_sub_of_le₂ (by gcongr)] at e
  simp only [exc_pow_directSumSub, excess_jets_eq_prod_mul h d y y', excess_jets_eq_prod_mul h d x y', sum_const, card_univ, nsmul_eq_mul, Fintype.card_pi, prod_mul_distrib, prod_const,
    Fintype.card_fin, Nat.cast_prod] at e
  refine le_of_mul_le_mul_left ?_ (mul_pos (a := ∏ i, (Fintype.card (U i) : ℝ)) (by positivity) (prod_pos (s := univ) fun i _ => (h i).pos))
  linarith

end SteinbergRankThree.CoordinateGeneration.Modules
