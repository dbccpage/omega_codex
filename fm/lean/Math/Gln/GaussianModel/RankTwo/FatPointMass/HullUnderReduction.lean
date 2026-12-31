import Gln.GaussianModel.RankTwo.FatPointMass.Clusters
import Gln.GaussianModel.RankTwo.FatPointMass.ProductSites
import Gln.GaussianModel.RankTwo.FatPointMass.HullRank
import Gln.GaussianModel.RankTwo.FatPointMass.Weights
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Products.Defs

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset ValuedField Points

variable {α β τ ι κ : Type} [Finite ι] [Finite κ]

namespace IsTerm

theorem prod {X X'} (h : IsTerm (α := α) (ι := ι) X) (h' : IsTerm (ι := κ) X') : IsTerm fun L _ Y => (X L Y).prod (X' L Y) := (h.comap _).inf (h'.comap _)

theorem finsetSup (s : Finset β) {X : β → _} (h : ∀ b, IsTerm (α := α) (ι := ι) (X b)) : IsTerm fun L _ Y => s.sup fun b => X b L Y := by
  induction s using Finset.cons_induction with
  | empty => convert (top (ι := ι)).map (0 : Mat ι ι); ext; simp [eq_comm]
  | cons b s _ ih => simpa only [sup_cons, Lin.Sub.sup_eq_map] using ((h b).prod ih).map _

theorem finsetInf (s : Finset β) {X : β → _} (h : ∀ b, IsTerm (α := α) (ι := ι) (X b)) : IsTerm fun L _ Y => s.inf fun b => X b L Y := by
  induction s using Finset.cons_induction with
  | empty => exact top
  | cons b s _ ih => simpa only [inf_cons] using (h b).inf ih

end IsTerm

theorem Layout.ht_relations {L : Lin} [World L] {T} (P : Layout T α) [Fintype τ] {t : Finset α} {u : τ → Finset α} (d : Pairwise fun i j => Disjoint (u i) (u j))
    (l : ∀ i, u i ⊆ t) (𝒯 a) {n} {Z : α → L.Sub Unit} {Y : Fin n → α → L.Sub Unit} (z : ∀ x, Bdl (Z x) ∧ On T (Z x) ∧ rk (Z x) = 1 / 2)
    (y : ∀ j x, Bdl (Y j x) ∧ On T (Y j x) ∧ rk (Y j x) = 1 / 2) :
    letI I := (ideal 𝒯 fun i => P.ker (u i) Z).pow (Fin a)
    ht I - ht (I ⊓ relations a fun j => P.ker t (Y j)) ≤ n * (2 * (1 / 2) ^ #t) * ∑ x ∈ t, ht (Z x) := by
  classical
  simp only [forall_and] at y z
  refine (ht_ideal (c := fun i => n * (1 / 2) ^ #(t \ u i)) (fun i j n => P.disjoint_support (d n)) (fun _ => P.on_ker z.2.1 _) (fun _ => P.subbundle_ker₂ z.1 _)
    (Bdl.comap (Class.pi _ fun j => P.subbundle_ker₂ (y.1 j) _)) (fun i => ⟨relations a fun j => P.ker (t \ u i) (Y j), ?_, ?_, ?_⟩) 𝒯).trans ?_
  · exact fun x m => mem_relations.2 fun j => (sup_mono sdiff_subset : P.ker _ (Y j) ≤ P.ker t _) (mem_relations.1 m j)
  · exact Class.comap _ (Class.pi _ fun j => On.compl (P.on_ker (y.2.1 j) _) (P.disjoint_support disjoint_sdiff))
  · rw [← comap_top (evaluationMatrix a n)]
    refine (excess_comap_le₄ ..).trans_eq ?_
    simp [excess_of_ge₂ le_top, fun j => P.rk_ker (y.2.1 j) (y.2.2 j)]
  · grw [← sum_le_sum_of_subset_of_nonneg (s := univ.biUnion u) (t := t) (by simpa) fun x _ _ => ht_nonneg (z.1 x), sum_biUnion (d.set_pairwise _), mul_sum]
    refine sum_le_sum fun i _ => le_of_eq ?_
    rw [P.ht_ker z.1 z.2.1 z.2.2, ← card_sdiff_add_card_eq_card (l i)]; ring

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {C ρ : ℕ} {δ θ Λ : ℝ}

abbrev Cluster.ker (c : Cluster S C ρ δ) (P : Layout S.sites α) (m : α → Member) (t : Finset α) (z : c.Q.P) : c.K.Sub Unit := P.ker t fun a => c.Q.value z (m a)

theorem Cluster.on_ker (c : Cluster S C ρ δ) (P : Layout S.sites α) (m t z) : On (P.support t) (c.ker P m t z) := P.on_ker (fun _ => c.Q.on_value ..) t

theorem Cluster.rk_ker (c : Cluster S C ρ δ) (P : Layout S.sites α) (m t z) : 1 - rk (c.ker P m t z) = (1 / 2) ^ #t := by
  rw [P.rk_ker (fun _ => c.Q.on_value ..) fun _ => c.Q.rk_value .., sub_sub_cancel]

theorem hull_mem {K : Lin} [Ranked K] {P : Type} (w : Weight P) (l : 0 ≤ Λ) (N : K.Sub Unit) (A) : w.hull Λ N A ∈ Set.Icc 0 1 :=
  ⟨w.hull_nonneg N A l, (w.hull_le_rk ..).trans (rk_le_one _)⟩

theorem weight_map (m : α → Member) (t : Finset α) : Member.weight (t.val.map m) = ∑ a ∈ t, (m a).size * Lattices.size (m a).g := by simp [Member.weight]

theorem Clusters.hull_le (h : Clusters S C ρ δ) [Fintype α] [Fintype τ] (P : Layout S.sites α) (m) {t : Finset α} {u : τ → Finset α}
    (d : Pairwise fun i j => Disjoint (u i) (u j)) (sub : ∀ i, u i ⊆ t) (𝒯) (l : 1 ≤ Λ) (p : 0 < θ) :
    (h.ν fun c => c.w fun y => c.w.hull Λ (ideal 𝒯 fun i => c.ker P m (u i) y) (c.ker P m t)) ≤
      (h.ν fun c => c.w fun y => c.w.hull Λ (redMod θ (ideal 𝒯 fun i => c.ker P m (u i) y)) fun z => redMod θ (c.ker P m t z)) +
        Λ * (1 / 2) ^ #t * (4 * (C * Real.log ρ / (ρ * θ)) * Member.weight (t.val.map m)) := by
  classical
  have := h.isMean
  have l0 : 0 ≤ Λ := by positivity
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨a, n, a0, le, test⟩ := exists_meanRank l e
  have term (j : Fin (n + 1)) (t) : IsTerm fun _ _ Y => P.ker t fun x => Y (j, x) := .finsetSup t fun _ => .copy ..
  have loss := h.loss Prod.fst (fun x : Fin (n + 1) × α => m x.2) ((evaluationMatrix a n).comp .fst + .snd)
    (X := fun L _ Y => ((ideal 𝒯 fun i => P.ker (u i) fun x => Y (0, x)).pow (Fin a)).prod (.pi fun j : Fin n => P.ker t fun x => Y (j.succ, x)))
    (ω := fun x => if x.2 ∈ t then (if x.1 = 0 then (n : ℝ) else 1) * (2 * (1 / 2) ^ #t) else 0)
    (.prod (.finsetInf _ fun _ => .comap _ (.finsetSup _ fun _ => .finsetInf _ fun _ => term ..)) (.finsetInf _ fun _ => .comap _ (term ..)))
    (fun _ => by dsimp; positivity) p fun L _ Y y => ?_
  swap
  · have b (j) := P.subbundle_ker₂ fun x => (y (j, x)).1
    have bI : Bdl ((ideal 𝒯 fun i => P.ker (u i) fun x => Y (0, x)).pow (Fin a)) := Class.pow _ (Class.finsetSup _ fun _ _ => Class.finsetInf _ fun _ _ => b ..)
    have bB := Class.pi Bdl fun j : Fin n => b j.succ t
    have k := ht_map_le .fst (Bdl.inf (Class.prod _ bI bB) (Bdl.comap (f := (evaluationMatrix a n).comp .fst + .snd) (Class.bot _)))
    have w := P.ht_relations d sub 𝒯 a (fun x => y (0, x)) fun j x => y (j.succ, x)
    grw [← k, ← ht_nonneg (Bdl.map (Class.prod _ bI bB)), map_fst_fibre, ht_prod bI bB, ht_pi fun _ => b .., Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [fun j => P.ht_ker (fun x => (y (j, x)).1) (fun _ => (y _).2.1) fun _ => (y _).2.2, ite_true, Fin.succ_ne_zero, ite_false, one_mul, ite_mul,
      zero_mul, sum_ite_mem, univ_inter, ← mul_sum, relations] at w ⊢
    linarith
  have rank {K : Lin} [Ranked K] (I : K.Sub (Fin a)) (A : Fin n → K.Sub Unit) :
      rk ((I.prod (.pi A)).map ((evaluationMatrix a n).comp .fst + .snd)) = exc I (relations a A) + ∑ j, rk (A j) := by
    have : (I.prod (.pi A)).map ((evaluationMatrix a n).comp .fst + .snd) = I.map (evaluationMatrix a n) ⊔ .pi A := by
      ext; simp only [Lin.Sub.mem_map, Lin.Sub.mem_sup, mem_prod, Mat.add_app, Mat.comp_app, Mat.pull_app]
      exact ⟨fun ⟨x, m, e⟩ => ⟨_, ⟨_, m.1, rfl⟩, _, m.2, e⟩, by rintro ⟨_, ⟨x, m, rfl⟩, y, k, e⟩; exact ⟨Sum.elim x y, ⟨m, k⟩, e⟩⟩
    rw [this, relations, excess_comap₄, exc]; simp
  have mem {K : Lin} [Ranked K] {Q : Type} (w : Weight Q) [w.IsMean] (N : K.Sub Unit) (A) : meanRank w N A a n ∈ Set.Icc 0 (Nat.card (Fin a) : ℝ) :=
    Weight.mem_Icc _ fun _ => ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (rk_le_card _)⟩
  have lo := h.ν.mono (fun c => show a * ((c.w fun y => c.w.hull Λ (ideal 𝒯 fun i => c.ker P m (u i) y) (c.ker P m t)) - ε) ≤
      c.w fun y => meanRank c.w (ideal 𝒯 fun i => c.ker P m (u i) y) (c.ker P m t) a n by
    simpa using c.w.mono (fun y => test c.K _ c.w (ideal 𝒯 fun i => c.ker P m (u i) y) (c.ker P m t)) (by fun_prop) (.of_mem fun _ => mem ..))
    ((Bdd.const _).mul ((Bdd.of_mem fun c : Cluster S C ρ δ => c.w.mem_Icc fun _ => hull_mem _ l0 ..).sub (.const _))) (.of_mem fun c => c.w.mem_Icc fun _ => mem ..)
  have hi := h.ν.mono (fun c => (c.w.mono (fun y => meanRank_le c.w (redMod θ (ideal 𝒯 fun i => c.ker P m (u i) y)) (fun z => redMod θ (c.ker P m t z)) le a0)
    (.of_mem fun _ => mem ..)).trans_eq (c.w.const_mul ..)) (.of_mem fun c => c.w.mem_Icc fun _ => mem ..)
    ((Bdd.const _).mul (.of_mem fun c => c.w.mem_Icc fun _ => hull_mem _ l0 ..))
  simp only [Lax.map_prod, Lax.map_pow, Lax.map_pi, rank, Spec.rk_eq, add_sub_add_right_eq_sub, Weight.pow_succ_apply, Fin.cons_zero, Fin.cons_succ, Weight.map_sub,
    Fintype.sum_prod_type, Fin.sum_univ_succ, ite_true, Fin.succ_ne_zero, ite_false, one_mul, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum, ← weight_map,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at loss
  simp only [meanRank, Weight.const_mul, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq] at lo hi
  have w : 0 ≤ Member.weight (t.val.map m) := weight_map m t ▸ sum_nonneg fun a _ => mul_nonneg (m a).size_pos.le (Lattices.size_pos _).le
  have := mul_le_mul_of_nonneg_right le (show 0 ≤ (1 / 2) ^ #t * (4 * (C * Real.log ρ / (ρ * θ)) * Member.weight (t.val.map m)) by positivity)
  exact le_of_mul_le_mul_left (a := (a : ℝ)) (by linarith) (by positivity)

end RankTwoForms.Mass
