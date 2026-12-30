import Gln.GaussianModel.MaassForms.Variety.Cut.PoissonTaylor
import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions

namespace Maass.Cut
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv Finset
noncomputable section

variable {Ω : Lin} [Tensor Ω] {α : Type} {k F : SubField Ω} {V X Y Z M : Sys Ω} {J : α → Ω.Sub Unit} {N A B C : Ω.Sub Unit} {η δ σ φ t Λ Λ' : ℝ} {j : ℕ}

theorem chain [Fintype α] (h : IsCut k J η C N A) (b : Knife k V J) (le : k ≤ F) (fj : ∀ l, F (J l)) (m : M.Over k ⊤) (l0 : 0 ≤ Λ) (d0 : 0 ≤ δ) (p : φ ≤ Λ)
    (hyp : ∀ P Q : Sys Ω, P.Over k F → Q.Over k F → IsQuot Q (P * V.fill k) → Q.rank * (φ - (Q * M).hull k Λ) ≤ δ * Λ * (P * V).rank)
    (kn : k N) (fa : F A) (fb : F B) (ab : A ≤ B) (cb : C ≤ B) : ∃ g, 0 ≤ g ∧ (1 - V.rank) ^ Fintype.card α * (g - exc N A) + exc C A ≤ η ∧
      exc N B * (φ - (sys N B * M).hull k Λ) ≤ Λ * (δ * (Fintype.card α * V.rank) * exc N A + g) := by
  obtain ⟨-, cn, n, a, K, kk, ck, i, e⟩ := h
  replace n (l) (_ : l ∈ univ) := n l
  grw [← e, ← card_univ]
  clear e
  generalize (univ : Finset α) = s at n
  have v0 := V.rank_nonneg
  have v1 := sub_nonneg.2 (V.rank_le_size.trans V.size_le_one)
  induction s using Finset.cons_induction generalizing N with
  | empty =>
    refine ⟨exc N B, by simp, ?_, ?_⟩ <;> simp only [card_empty, pow_zero, sum_empty, Nat.cast_zero]
    · linarith [excess_sup_of_le₄ (A := A) cn, excess_mono₃ (le_refl N) (sup_le ab cb)]
    · have := exc_nonneg N B
      linear_combination exc N B * (p + Sys.hull_nonneg (X := sys N B * M) (k := k) l0)
  | cons l s new ih =>
    rw [forall_mem_cons] at n
    have kp := k.inf kn (kk l)
    obtain ⟨g, g0, x, y⟩ := ih kp (le_inf cn (ck l)) fun x q => (n.2 x q).inf_left (i _ _ (ne_of_mem_of_not_mem q new).symm)
    have pn : N ⊓ K l ≤ N := inf_le_left
    have pk : exc (N ⊓ K l) (A ⊔ J l) ≤ exc (K l) (A ⊔ J l) := excess_mono₃ inf_le_right le_rfl
    generalize N ⊓ K l = P at *
    clear ih
    obtain ⟨f, e⟩ : ∃ f, exc (N ⊓ (A ⊔ P ⊔ J l)) (A ⊔ P) = f := ⟨_, rfl⟩
    have f0 : 0 ≤ f := by simp [← e]
    have f1 : exc (N ⊓ (A ⊔ P ⊔ J l)) (B ⊔ P) ≤ f := by grw [← e, ← ab]
    have f2 : f ≤ (1 - V.rank) * exc N A - exc P A + exc (K l) (A ⊔ J l) := by
      rw [← e, excess_inf_left_of_le le_sup_left, sup_right_comm, excess_sup_of_le₄ pn, excess_sup_of_le₄ pn, b.excess_sup_eq_mul_rank l n.1 (a l)]; linarith
    have rk := excess_sup_of_le₄ (A := B ⊔ P) (inf_le_left (a := N) (b := A ⊔ P ⊔ J l))
    have mono := div_le_div_of_nonneg_right (Sys.unnormalizedHull_mul_mono (k := k) l0 (le_refl N) (le_sup_left (a := B ⊔ P) (b := N ⊓ (A ⊔ P ⊔ J l))) M) m.pos.le
    have fq : F (B ⊔ P ⊔ N ⊓ (A ⊔ P ⊔ J l)) := by have := le kn; have := le kp; have := fj l; in_class
    have lq : N ⊓ (A ⊔ J l) ≤ B ⊔ P ⊔ N ⊓ (A ⊔ P ⊔ J l) := le_sup_of_le_right (by gcongr; simp)
    have aq : A ≤ B ⊔ P ⊔ N ⊓ (A ⊔ P ⊔ J l) := le_sup_of_le_left (le_sup_of_le_left ab)
    generalize B ⊔ P ⊔ N ⊓ (A ⊔ P ⊔ J l) = Q at *
    simp only [← Sys.excess_mul_hull_mul kn m l0] at mono
    have q : exc N Q * (φ - (sys N Q * M).hull k Λ) ≤ δ * Λ * (exc N A * V.rank) := by
      obtain z | z := (exc_nonneg N Q).eq_or_lt
      · have := exc_nonneg N A; rw [← z, zero_mul]; positivity
      simpa using hyp (sys N A) (sys N Q) (Sys.over_sys.2 ⟨kn, fa, z.trans_le (excess_mono₃ le_rfl aq)⟩) (Sys.over_sys.2 ⟨kn, fq, z⟩)
        ⟨_, _, _, lq, rfl, by simpa using sys_sup (N := N) (A := A) b (u := {l}) (by simpa using n.1) (by simpa using a l)⟩
    rw [card_cons, sum_cons, pow_succ, Nat.cast_succ]
    refine ⟨g + f, by positivity, ?_, ?_⟩
    · linear_combination x + (1 - V.rank) ^ #s * (f2 + V.rank * (g0 + f0)) +
        mul_le_of_le_one_left (exc_nonneg (K l) (A ⊔ J l)) (pow_le_one₀ (n := #s) v1 (by linarith))
    · linear_combination y + q + mono + Sys.hull_mul_add_quot kp kn m l0 pn B - φ * (excess_sup_of_le₄ (A := B) pn + rk) + Λ * f1 +
        mul_le_mul_of_nonneg_right p (exc_nonneg (N ⊓ (A ⊔ P ⊔ J l)) (B ⊔ P)) + Λ * δ * #s * V.rank * excess_mono₃ pn (le_refl A)

def Misses (k : SubField Ω) (V : Sys Ω) (j : ℕ) (t : ℝ) (Y X : Sys Ω) : Prop := ∀ (C R : Sys Ω) η, k R.source → Sys.IsCut k V j η C R →
  ∃ N A K D : Ω.Sub Unit, (∃ J : Fin j → Ω.Sub Unit, Knife k V J ∧ IsCut k J (η * exc N A) D N A) ∧ k K ∧ K ≤ N ∧
    sys N A = R * X ∧ sys K A = R * Y ∧ sys D A = C * X ∧ (t - η) * exc N A ≤ exc N (A ⊔ (K ⊔ D))

theorem Misses.sub (h : Misses k V j t Y X) (m : k M.source) (s : Z.IsSub k (M * Y)) : Misses k V j t Z (M * X) := fun C R η r c => by
  obtain ⟨N, A, K, D, cut, -, l, n, y, d, e⟩ := h _ _ η (Sys.source_mem_mul r m) (c.mul_right r m)
  rw [mul_assoc] at n y d
  obtain ⟨P, p, le, z⟩ := Sys.isSub_sys_iff.1 (y ▸ s.mul_left r)
  exact ⟨N, A, P, D, cut, p, le.trans l, n, z, d, by grw [le, e]⟩

theorem le_excess_finsetInf {P : α → Ω.Sub Unit} (b : Knife k V J) (n : ∀ l, Indep N (J l)) (le : ∀ l, J l ≤ P l) (i : ∀ l m, l ≠ m → Indep (P l) (J m))
    (e : ∀ l, exc N (P l) = V.rank * t) (s : Finset α) : (1 - (1 - V.rank) ^ #s) * t ≤ exc N (s.inf P) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons l s m ih =>
    have := excess_mono₃ (inf_le_inf_left N (inf_mono_fun (s := s) fun l _ => le l)) (le_refl (P l))
    rw [Cut.excess_inf_of_indep (indep_inf fun l _ => n l) (indep_inf fun x q => i _ _ (ne_of_mem_of_not_mem q m).symm), b.rk_inf, e] at this
    rw [inf_cons, inf_comm, Hulls.excess_inf_eq_add₂, card_cons]
    linear_combination ih + this

variable [Complete Ω]

theorem over_fill (r : k.Rich) (l : k ≤ F) (v : V.Over k F) : (V.fill k).Over k F := by
  obtain ⟨N, A, Z, n, z, c, rfl, e⟩ := exists_fill r v.source
  rw [Sys.over_sys] at v
  exact e ▸ Sys.over_sys.2 ⟨k.top, Class.sup _ (F.inf (l n) v.2.1) (l z), (excess_top_inf_sup_of_isCompl c).symm ▸ v.2.2⟩

theorem incl_fill (r : k.Rich) (v : k V.source) : Sys.Incl k 0 V (V.fill k) := by
  obtain ⟨N, A, Z, n, z, c, rfl, e⟩ := exists_fill r v
  exact e ▸ Sys.incl_sys le_top (by simp [inf_fill c]) (by simp [excess_top_inf_sup_of_isCompl c, excess_eq_rank_sub_rank_inf₂ N, inf_fill c])

theorem exists_misses (r : k.Rich) (v : V.Over k F) (x : X.Over k F) (l : 0 ≤ Λ) (lt : Λ < Λ')
    (h : (X * V).hull k Λ' ≤ (X * V).hull k Λ + (1 - σ) * (Λ' - Λ)) : ∃ s ∈ Set.Icc σ 1, ∀ j : ℕ, ∃ Y : Sys Ω, Y.IsSub k X ∧
      X.size - Y.size ≤ j * V.rank * s * Λ' * X.rank ∧ Misses k V j ((1 - (1 - V.rank) ^ j) * s) Y X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have ⟨kn, _, pos⟩ := Sys.over_sys.1 x
  have l' := l.trans lt.le
  obtain ⟨J, b, i⟩ := exists_knife ℕ r v.source ![N, A]
  have n (m) : Indep N (J m) := i 0 m
  have a (m) : Indep A (J m) := i 1 m
  let K (m) := minimiser k Λ' N (A ⊔ J m)
  have min (m) : IsMinimiser k Λ' N (A ⊔ J m) (K m) := isMinimiser kn l' _
  have same (m o) : exc (K m) (A ⊔ J m) ≤ exc (K o) (A ⊔ J o) := by
    have e (m) : sys N (A ⊔ J m) = sys N A * V.fill k := by simpa using sys_sup b (u := {m}) (fun l _ => n l) fun l _ => a l
    obtain ⟨g, p, q⟩ := sys_eq_iff.1 ((e m).trans (e o).symm)
    have := ((min m).perm g).le_minimiser
    rw [p, q] at this
    rw [← (perm g).excess_hom_eq, q]
    exact excess_mono₃ this le_rfl
  have u := mul_pos v.pos pos
  obtain ⟨s, e⟩ : ∃ s, ∀ m, exc (K m) (A ⊔ J m) = (1 - s) * (V.rank * exc N A) :=
    ⟨1 - exc (K 0) (A ⊔ J 0) / (V.rank * exc N A), fun m => by rw [sub_sub_cancel, div_mul_cancel₀ _ u.ne']; exact (same ..).antisymm (same ..)⟩
  have lo : exc (K 0) _ ≤ _ := share_minimiser r v.source b kn (n 0) (a 0) l lt h
  refine ⟨s, ⟨le_of_mul_le_mul_left (by linarith [e 0]) u, le_of_mul_le_mul_left (by linarith [e 0, exc_nonneg (K 0) (A ⊔ J 0)]) u⟩, fun j => ?_⟩
  have rest (m) : exc N (A ⊔ J m) - exc (K m) (A ⊔ J m) = V.rank * (s * exc N A) := by rw [e, b.excess_sup_eq_mul_rank m (n m) (a m)]; ring
  have b' := b.comp (Fin.val_injective (n := j))
  let Y := N ⊓ univ.inf fun m : Fin j => K m
  have ky : k Y := k.inf kn (Class.finsetInf _ fun m _ => (min m).mem)
  refine ⟨_, Sys.isSub_sys ky inf_le_left A, ?_, fun C R η kr c => ?_⟩
  · rw [Sys.size_sys, Sys.size_sys, ← excess_eq_rank_sub_rank_inf₂]
    exact (excess_finsetInf_le₈ ..).trans ((sum_le_sum fun (m : Fin j) _ => (min m).corank_le).trans (by simp [rest]; linarith))
  have miss := (le_excess_finsetInf (P := fun m : Fin j => A ⊔ J m ⊔ K m) b' (n ·) (fun _ => le_sup_of_le_left le_sup_right)
    (fun l m ne => have i := (a m).sup_left (b'.indep l m ne); i.sup_left (indep_minimiser l' (n m) i))
    (fun m => (excess_sup_of_le₄ (min m).le).trans (rest m)) univ).trans <| excess_mono₃ (d := A ⊔ (univ.inf fun m : Fin j => J m) ⊔ Y) le_rfl <|
      Finset.le_inf fun m p => sup_le_sup (sup_le_sup_left (inf_le (f := fun m : Fin j => J m) p) _) (inf_le_of_right_le (inf_le p))
  obtain ⟨S, M, B, ⟨on, oa, oy, oj⟩, om, ob, rfl⟩ := exists_apart R fun S => On S N ∧ On S A ∧ On S Y ∧ ∀ m : Fin j, On S (J m)
  have f {Z : Ω.Sub Unit} (z : On Sᶜ Z) (m) := (On.indep_compl (oj m) z).symm
  have g {Z : Ω.Sub Unit} (z : On Sᶜ Z) : ∀ m, Indep Z (![N, A] m) := Fin.forall_fin_two.2 ⟨(On.indep_compl on z).symm, (On.indep_compl oa z).symm⟩
  obtain ⟨D, d, rfl, o⟩ := (c.mono le_rfl (Fintype.card_fin j).le).exists_off b' (f om) (f ob) _ (g om) (g ob) fun l z => (i z l).symm
  have dn : Indep D N := o 0
  have da : Indep D A := o 1
  have off : Indep (D.prod (M.prod B)) (N.prod A) ∧ Indep (D.prod B) (N.prod A) := by clear * - dn da on oa om ob; constructor <;> sites
  rw [Sys.source_mem_sys] at kr
  have cut := d.mul kr kn off.1 (n ·) (a ·)
  refine ⟨M ⊓ N, B ⊔ A, M ⊓ Y, D ⊓ N, ?_⟩
  rw [← compl_compl S] at on oa oy oj
  rw [Maass.excess_inf_sup_of_on_compl₂ om ob on oa]
  refine ⟨⟨_, b', mul_assoc η .. ▸ cut⟩, k.inf kr ky, inf_le_inf_left _ inf_le_left, (Maass.sys_mul om ob on oa).symm, (Maass.sys_mul om ob oy oa).symm,
    (Cut.sys_mul off.2).symm, ?_⟩
  have near := cut.excess_le_of_isCut
  rw [card_univ, Fintype.card_fin] at miss
  have oe := Class.finsetInf (s := univ) _ fun m _ => oj m
  generalize (univ.inf fun m : Fin j => J m) = E at near oe miss
  have p := excess_mono₃ (le_refl (M ⊓ N)) (show B ⊔ A ⊔ (M ⊓ Y ⊔ D ⊓ N) ≤ B ⊔ (A ⊔ E ⊔ Y) ⊔ D ⊓ N by simp only [← sup_assoc]; gcongr ?_ ⊔ ?_ ⊔ _ <;> simp)
  rw [excess_sup_of_le₄ cut.le, Maass.excess_inf_sup_of_on_compl₂ om ob on (Class.sup _ (Class.sup _ oa oe) oy)] at p
  linear_combination p + near + mul_le_mul_of_nonneg_left miss (exc_nonneg M B) +
    excess_mono₃ (le_refl (D ⊓ N)) (show B ⊔ A ⊔ E ≤ B ⊔ (A ⊔ E ⊔ Y) by simp only [← sup_assoc, le_sup_left])

end
end Maass.Cut
