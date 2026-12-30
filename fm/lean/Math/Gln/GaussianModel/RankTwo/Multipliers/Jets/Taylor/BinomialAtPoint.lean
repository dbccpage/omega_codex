import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.Binomial
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.Words
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Matrix.SubmoduleLattice
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Proportions
import Gln.GaussianModel.MaassForms.Variety.Degree.Family

namespace RankTwoForms.Binomial
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset Filter

variable {Ω L : Lin} [Tensor Ω] [Tensor L] {T : ℕ → Set Site} {q r s : ℕ} {I : Finset ℕ} {Λ η : ℝ}

theorem Flat.sup_right {U : Set Site} {Q Z Y : Ω.Sub Unit} (h : Flat U Q Z) (y : On U Y) (i : Indep Q Y) : Flat U (Q ⊔ Y) Z := by
  have (Z) (z : On Uᶜ Z) : rk (Z ⊓ (Q ⊔ Y)) - rk Z * rk (Q ⊔ Y) = (rk (Z ⊓ Q) - rk Z * rk Q) * (1 - rk Y) := by
    have := excess_sup_pow₂ (On.indep_compl y z).symm i
    simp [Hulls.excess_sup_eq_add₅, excess_eq_zero₂.2 (le_sup_right (a := Q) (b := Y))] at this
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at this; rw [i.rk_sup]; linarith
  have l : rk Y ≤ 1 := by simpa using rk_mono (le_top (a := Y))
  exact ⟨fun Z z => by nlinarith [this Z z, h.hall Z z], h.off, by nlinarith [this Z h.off, h.le]⟩

section
variable {k F : SubField Ω} (ψ : Spot k F L) {X Y : ℕ → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (T i) (T j)) (o : ∀ i, Disjoint ψ.sites (T i))
include d o

theorem value_inf_sup (x : ∀ i, F (X i) ∧ On (T i) (X i)) (I : Finset ℕ) : ψ (I.inf X) = I.inf (ψ <| X ·) ∧ ψ (I.sup X) = I.sup (ψ <| X ·) := by
  have off (i) := On.compl (x i).2 (o i)
  induction I using Finset.cons_induction with
  | empty => simp [ψ.const (ι := Unit) k.top (Class.top _), ψ.const (ι := Unit) (Class.bot _) (Class.bot _)]
  | cons i I n ih =>
    have ind (j) (m : j ∈ I) := On.indep (x j).2 (x i).2 (d (ne_of_mem_of_not_mem m n))
    simp only [inf_cons, sup_cons, ← ih.1, ← ih.2]
    exact ⟨ψ.map_inf_of_indep (x i).1 (Class.finsetInf _ fun j _ => (x j).1) (off i) (Class.finsetInf _ fun j _ => off j) (Indep.finsetInf ind).symm,
      ψ.map_sup_of_indep (x i).1 (Class.finsetSup _ fun j _ => (x j).1) (off i) (Class.finsetSup _ fun j _ => off j) (Indep.finsetSup ind).symm⟩

theorem atLeast_value_le {V : Set Site} (x : ∀ i, F (X i) ∧ On (T i) (X i)) (y : ∀ i, F (Y i) ∧ On (T i) (Y i)) (x' : ∀ i, On Vᶜ (X i)) (y' : ∀ i, On V (Y i)) (I r) :
    atLeast I (fun i => ψ (X i ⊔ Y i)) r ≤ I.sup (ψ <| X ·) ⊔ atLeast I (ψ <| Y ·) r := atLeast_le_iff.2 fun t m e => by
  have a : (F.toClass ⊓ On ψ.sitesᶜ) (t.sup X) := Class.finsetSup _ fun i _ => ⟨(x i).1, On.compl (x i).2 (o i)⟩
  have b : (F.toClass ⊓ On ψ.sitesᶜ) (t.inf Y) := Class.finsetInf _ fun i _ => ⟨(y i).1, On.compl (y i).2 (o i)⟩
  have z (i) : F (X i ⊔ Y i) ∧ On (T i) (X i ⊔ Y i) := Class.sup (F.toClass ⊓ On (T i)) (x i) (y i)
  have l := atLeast_sup_le d (x · |>.2) (y · |>.2) (add_comm 1 #t).le t
  rw [atLeast_card, atLeast_card, atLeast_one] at l
  rw [← (value_inf_sup ψ d o z t).1]
  refine (ψ.spec.mono (Class.finsetInf _ fun i _ => ⟨(z i).1, On.compl (z i).2 (o i)⟩) (Class.sup _ a b) l).trans ?_
  rw [ψ.map_sup_of_indep a.1 b.1 a.2 b.2 (On.indep_compl (Class.finsetInf _ fun i _ => y' i) (Class.finsetSup _ fun i _ => x' i)).symm,
    (value_inf_sup ψ d o x t).2, (value_inf_sup ψ d o y t).1]
  exact sup_le_sup (sup_mono m) (inf_le_atLeast m e.ge)

end

variable {K : Ground} [Complete L] [IsRich L] (ψ : Spot K.S.V.const K.S.V.field L) {C C' D Y : ℕ → (Fun K.k).Sub Unit} {N A R : (Fun K.k).Sub Unit} {S V : Set Site}

structure Factors (T : ℕ → Set Site) (S V : Set Site) (I : Finset ℕ) (Y : ℕ → (Fun K.k).Sub Unit) (N A R : (Fun K.k).Sub Unit) (Λ : ℝ) : Prop where
  countable (i) : (T i).Countable
  countable' : V.Countable
  pairwise : Pairwise fun i j => Disjoint (T i) (T j)
  apart (i) : Disjoint S (T i)
  subset : S ⊆ V
  factor (i) : K.S.V.field (Y i) ∧ On (T i) (Y i)
  on_factor (i) : On V (Y i)
  on_source : On S N
  on_kernel : On S A
  kernel : K.S.V.field A
  isMinimiser : IsMinimiser K.S.V.const Λ N (I.sup Y ⊔ A) R

theorem Factors.exc_base_sup_le_mul_exc (h : Factors T S V I Y N A R Λ) (o : ∀ i, Disjoint ψ.sites (T i)) (v : Disjoint ψ.sites V) (c : ∀ i, K.S.V.field (C i) ∧ On (T i) (C i))
    (c' : ∀ i, K.S.V.field (C' i) ∧ On (T i) (C' i)) (d : ∀ i, K.S.V.field (D i) ∧ On (T i) (D i)) (d' : ∀ i, On Vᶜ (D i)) (e : ∀ i, rk (C' i) = rk (D i ⊔ Y i))
    (l : r + s ≤ q + 1) (small : exc (atLeast I (ψ <| C ·) s) (I.sup (ψ <| C' ·)) ≤ η ∨ (∀ i, rk (C i) = rk (C' i)) ∧ exc (atLeast I (ψ <| C' ·) s) (I.sup (ψ <| C ·)) ≤ η) :
    exc (atLeast I (ψ <| C ·) q ⊓ ψ.base N) (atLeast I (ψ <| C' ·) r ⊓ ψ.base N ⊔ (I.sup (ψ <| D ·) ⊔ ψ.base R)) ≤ Λ * (η * exc N A) := by
  let f := K.toMap (ψ.base.after (Fun.const K.k) fun _ _ => const_mem K)
  let σ := Fun.const L
  let w : SitedFieldEmbedding (Fun K.k) (Fun L) := Fun.map f.emb
  have base {X : (Fun K.k).Sub Unit} (x : K.S.V.const X) : w X = σ (ψ.base X) := by
    obtain ⟨X, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 (K.S.const_eq ▸ x)
    simp [w, σ]; rfl
  have min : IsMinimiser _ Λ (w N) (w (I.sup Y ⊔ A)) (w R) := isMinimiser_map f h.isMinimiser (Class.sup _ (Class.finsetSup _ fun i _ => (h.factor i).1) h.kernel)
  let M := K.map (ψ.base.after (Fun.const K.k) fun _ _ => const_mem K)
  have mem (X : L.Sub Unit) : M.S.V.const (σ X) := const_mem M X
  have on {X : (Fun K.k).Sub Unit} {i} (x : K.S.V.field X ∧ On (T i) X) : On (T i ∪ ψ.sites) (σ (ψ X)) := σ.on (ψ.on x.1 (On.compl x.2 (o i)) x.2)
  have off {X : (Fun K.k).Sub Unit} {i j} (x : K.S.V.field X ∧ On (T j) X) (n : j ≠ i) : On (T i)ᶜ (σ (ψ X)) :=
    On.compl (on x) (Set.disjoint_union_right.2 ⟨h.pairwise n.symm, (o i).symm⟩)
  have offS {X : (Fun K.k).Sub Unit} {i} (x : K.S.V.field X ∧ On (T i) X) : On Sᶜ (σ (ψ X)) :=
    On.compl (on x) (Set.disjoint_union_right.2 ⟨h.apart i, v.symm.mono_left h.subset⟩)
  have rank {X : (Fun K.k).Sub Unit} {i} (x : K.S.V.field X ∧ On (T i) X) : rk (σ (ψ X)) = rk X := by simpa using Spot.rk_value (ψ := ψ) x.1 (On.compl x.2 (o i))
  have flat {X Z : (Fun K.k).Sub Unit} {i j} (x : K.S.V.field X ∧ On (T i) X) (z : K.S.V.field Z ∧ On (T j) Z) (n : j ≠ i) : Flat (T i) (σ (ψ X)) (σ (ψ Z)) := by
    have r := Spot.rk_value (ψ := ψ) x.1 (On.compl x.2 (o i))
    refine ⟨Hall.hall_ultrapowerDiagonal fun Z z => r ▸ ψ.stable x.1 (o i) x.2 z, off z n, ?_⟩
    simpa [← Hom.map_inf, r] using ((Spot.keeps_value (ψ := ψ) z.1 (On.compl z.2 (o j)) z.2).rk_inf x.1 (On.compl x.2 (Set.disjoint_union_left.2 ⟨h.pairwise n, o i⟩))).ge
  have offV (i) : On Vᶜ (σ (ψ (D i))) := σ.on (On.mono (ψ.on (d i).1 (On.compl (d i).2 (o i)) (d' i)) (Set.union_subset subset_rfl v.subset_compl_right))
  have ind (i) : Indep (σ (ψ (D i))) (w (Y i)) := (On.indep_compl (w.on (h.on_factor i)) (offV i)).symm
  let W (i) := σ (ψ (D i)) ⊔ w (Y i)
  have offW (i) : On Sᶜ (W i) := Class.sup _ (offS (d i)) (w.on (On.compl (h.factor i).2 (h.apart i)))
  refine Degree.le_of_small (fun ε => ε * rk N + Λ * ((η + ε) * exc N A)) fun ε p => ?_
  obtain ⟨U, ku, ou, a, b⟩ : ∃ U, M.S.V.const U ∧ On Sᶜ U ∧ exc (atLeast I (σ <| ψ <| C ·) q) (atLeast I (σ <| ψ <| C' ·) r ⊔ U) < ε ∧ exc U (I.sup W) < η + ε := by
    refine exists_rest (Q := ![(σ <| ψ <| C ·), (σ <| ψ <| C' ·), W]) (a := 0) (b := 1) (c := 2) M.S.V.rich h.countable (h.countable'.mono h.subset) h.pairwise h.apart
      (fun x i => le_baseConstants_of_swaps M.S.V.swaps ?_) (fun x i j n => ?_) (fun x i j n => ?_) (fun i => ⟨mem _, offS (c i)⟩) (fun i => ⟨mem _, offS (c' i)⟩) (fun i => ?_) l p ?_
    · fin_cases x
      exacts [M.S.V.le (mem _), M.S.V.le (mem _), Class.sup _ (M.S.V.le (mem _)) (field_map f (h.factor i).1)]
    · fin_cases x
      exacts [off (c j) n, off (c' j) n, Class.sup _ (off (d j) n) (w.on (On.compl (h.factor j).2 (h.pairwise n.symm)))]
    · fin_cases x
      exacts [⟨flat (c i) (c j) n, flat (c i) (c' j) n⟩, ⟨flat (c' i) (c j) n, flat (c' i) (c' j) n⟩,
        ⟨(flat (d i) (c j) n).sup_right (w.on (h.factor i).2) (ind i), (flat (d i) (c' j) n).sup_right (w.on (h.factor i).2) (ind i)⟩]
    · change rk (_ ⊔ _) = rk (σ (ψ (C' i)))
      rw [(ind i).rk_sup, rank (d i), rank (c' i), e, (On.indep_compl (h.on_factor i) (d' i)).symm.rk_sup]; simp
    · have eq (X Z : ℕ → L.Sub Unit) : exc (atLeast I (σ <| X ·) s) (I.sup (σ <| Z ·)) = exc (atLeast I X s) (I.sup Z) := by
        rw [← σ.excess_hom_eq, Hom.map_atLeast, Hom.map_finsetSup]
      exact small.imp (eq ..).trans_le (.imp (fun h i => (rank (c i)).trans ((h i).trans (rank (c' i)).symm)) (eq ..).trans_le)
  have n := w.on h.on_source
  have i₁ : Indep (atLeast I (σ <| ψ <| C ·) q) (w N) := (On.indep_compl n (Class.atLeast _ fun i _ => offS (c i))).symm
  have i₂ : Indep (atLeast I (σ <| ψ <| C' ·) r) (w N) := (On.indep_compl n (Class.atLeast _ fun i _ => offS (c' i))).symm
  have i₃ := (On.indep_compl n ou).symm
  have first := excess_inf_pow₃ i₁ (i₂.sup_left i₃)
  simp only [pow_unit, i₂.sup_inf i₃] at first
  have second := price_excess_sup_minimiser_le (B := I.sup (σ <| ψ <| D ·)) (Z := U ⊓ w N) M.S.V.rich min h.countable' (On.mono n h.subset)
    (w.on (Class.sup _ (Class.finsetSup _ fun i _ => h.on_factor i) (On.mono h.on_kernel h.subset))) (Class.finsetSup _ fun _ _ => mem _)
    (Class.finsetSup _ fun i _ => offV i) (Class.inf _ ku min.source) inf_le_right
  rw [Hom.map_sup, Hom.map_finsetSup, ← sup_assoc, show I.sup (σ <| ψ <| D ·) ⊔ I.sup (w <| Y ·) = I.sup W from sup_sup.symm, sup_comm _ (w A)] at second
  nth_rw 2 [inf_comm U] at second
  rw [excess_inf_sup_of_on_compl₂ n (w.on h.on_kernel) ou (Class.finsetSup _ fun i _ => offW i), w.excess_hom_eq] at second
  rw [← σ.excess_hom_eq]
  simp only [Hom.map_inf, Hom.map_sup, Hom.map_atLeast, Hom.map_finsetSup, ← base h.isMinimiser.source, ← base h.isMinimiser.mem]
  refine (excess_triangle₄ _ _ _).trans (add_le_add (first.trans_le ?_) ((excess_sup_sup ..).trans ?_))
  · rw [w.rk_eq]; exact mul_le_mul_of_nonneg_right a.le (rk_nonneg _)
  · rw [excess_self₃, zero_add, mul_comm (η + ε)]
    exact second.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b.le (exc_nonneg ..)) min.nonneg)

end RankTwoForms.Binomial
