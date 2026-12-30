import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel
import Gln.GaussianModel.MaassForms.Variety.Degree.Family
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

namespace RankTwoForms.Binomial
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset

variable {L : Lin} [World L] {k : SubField L} {Y : L.Sub Unit} {ε η : ℝ}

theorem exists_near_step (y : Bdl Y) (a : ℝ) (e : 0 < ε) : ∃ η > 0, ∀ X, Bdl X → exc X Y < η → ht X ≤ ht (step ⊥ Y a) → rk X = rk (step ⊥ Y a) → dist X (step ⊥ Y a) < ε := by
  have q := isSubbundlePair_bot y
  obtain ⟨b, near, l⟩ := ((((tendsto_step q a).mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)).eventually
    (Metric.ball_mem_nhds _ (show 0 < ε / 8 by positivity))).and self_mem_nhdsWithin).exists
  have p : 0 < a - b := sub_pos.2 l
  obtain ⟨δ, d, low⟩ := Metric.isOpen_iff.1 (Degrees.closed (L := L) (ι := Unit) (ht Y - (a - b) * ε / 8)).isOpen_compl Y (fun h => by nlinarith [h.2])
  obtain ⟨η, η0, small⟩ := Degree.exists_small (fun η => |a| * η) (b := (a - b) * ε / 8) (by simp; positivity)
  refine ⟨min δ (min η (ε / 8)), by positivity, fun X x c h r => ?_⟩
  simp only [lt_min_iff] at c
  have up : ¬ht (X ⊔ Y) ≤ _ := fun h => low (show dist (X ⊔ Y) Y < δ by rw [dist_comm, dist_of_le le_sup_right]; linarith [excess_eq_rank_sub_rank_inf₂ X Y, rk_sup_add_inf X Y]) ⟨Bdl.sup x y, h⟩
  have z := Bdl.inf x y
  have s := bundle_step q b
  have h₁ := (le_h0 q (Bdl.inf z s) bot_le (by order) _).trans_eq (h0_step q a)
  have h₂ := (le_h0 q (Bdl.sup z s) bot_le (sup_le inf_le_right (step_le q b)) _).trans_eq (h0_step q b)
  have : exc (X ⊓ Y) (step ⊥ Y b) ≤ ε / 4 := le_of_mul_le_mul_left (by
    have t := mul_le_mul (neg_le_abs a) c.2.1.le (exc_nonneg ..) (abs_nonneg _)
    rw [excess_eq_rank_sub_rank_inf₂, r] at t
    rw [excess_eq_rank_sub_rank_inf₂]
    linarith [ht_sup_add_inf x y, ht_sup_add_inf z s, congrArg (b * ·) (rk_sup_add_inf (X ⊓ Y) (step ⊥ Y b))]) p
  rw [dist_eq_two_mul_excess]
  linarith [excess_triangle₄ X (X ⊓ Y) (step ⊥ Y a), Hulls.excess_self_inf₃ X Y, excess_triangle₄ (X ⊓ Y) (step ⊥ Y b) (step ⊥ Y a), (excess_le_dist₂ ..).trans_lt near]

theorem step_bot_mem_ground_class (r : k.Rich) (n : k.toClass ≤ Neutral) (y : Bdl Y) (o : old k Y) (a : ℝ) : old k (step ⊥ Y a) := r.constantElement_iff_exists_packing.2 fun g ε e => by
  obtain ⟨η, p, h⟩ := exists_near_step ((subbundle_perm_iff g).2 y) a e
  obtain ⟨Θ, m, t, d⟩ := r.constantElement_iff_exists_packing.1 o g η p
  have q := isSubbundlePair_bot y
  have b := bundle_step q a
  have c : Neutral (packAlong Unit Θ) := Class.inter _ fun _ => Class.comap _ (n m)
  have b' : Bdl (((step ⊥ Y a).left Unit).comap (.fst (κ := Unit))) := Class.comap _ (Class.left _ b)
  rw [show step ⊥ (perm g Y) a = perm g (step ⊥ Y a) by simpa using step_perm g q a] at h
  refine ⟨Θ, m, t, h _ (Class.map _ (Bdl.inf c.1 b')) (((excess_mono₃ ?_ le_rfl).trans (excess_le_dist₂ ..)).trans_lt d) ?_ (by simp [← turnEmb_apply t])⟩
  · simpa [← turnEmb_apply t] using step_le q a
  · exact (ht_map_le _ (Bdl.inf c.1 b')).trans ((ht_inf_le c.1 b').trans (by
      rw [c.2, zero_add]; exact (ht_comap_le _ (Class.left _ b)).trans (by simp [ht_left b, ht_perm g b])))

theorem exists_complements (r : k.Rich) (n : k.toClass ≤ Neutral) (y : Bdl Y) (o : old k Y) (p : 0 ≤ η) : ∃ G : ℕ → L.Sub Unit, (∀ j, k (G j)) ∧ G 0 = ⊤ ∧ Antitone G ∧
    (∀ j : ℕ, G j ⊓ Y ≤ step ⊥ Y (-((j + 1) * η)) ⊓ G j ⊔ G (j + 1) ⊓ Y) ∧ ∀ J, η * ∑ j ∈ range J, rk (G (j + 1) ⊓ Y) ≤ ht Y := by
  have q := isSubbundlePair_bot y
  choose! f m l z e _ using fun (j : ℕ) N => r.exists_compl_in (N := N) (step_bot_mem_ground_class r n y o (-((j + 1) * η)))
  let G (j) : L.Sub Unit := Nat.rec ⊤ f j
  have c (j) : k (G j) := Nat.rec k.top (fun j => m j _) j
  refine ⟨G, c, rfl, antitone_nat_of_succ_le fun j => l j _ (c j), fun j => ?_, fun J => ?_⟩
  · rw [← sup_inf_assoc_of_le _ (inf_le_left.trans (step_le q _))]; exact inf_le_inf_right _ (e j _ (c j)).ge
  · rw [mul_sum]
    refine le_trans (sum_le_sum fun j _ => ?_) ((sum_range_sub' (fun j : ℕ => h1 ⊥ Y (j * η)) J).trans_le ((sub_le_self _ (h1_nonneg q _)).trans (h1_le_ht q (by simp))))
    have s := step_le q (-((j + 1) * η))
    have a := h1_step q (-((j + 1) * η))
    have b := le_h1 q (bundle_step q _) bot_le s (j * η)
    have d := rk_sup_add_inf (step ⊥ Y (-((j + 1) * η))) (G (j + 1) ⊓ Y)
    rw [← inf_assoc, show _ ⊓ G (j + 1) = ⊥ from z j _ (c j)] at d
    simp at a d ⊢
    nlinarith [rk_mono (sup_le s (inf_le_right (a := G (j + 1))))]

theorem slopesGe_inf {T : ℕ → Set Site} {X : ℕ → L.Sub Unit} {a : ℕ → ℝ} (d : Pairwise fun i j => Disjoint (T i) (T j)) (o : ∀ i, On (T i) (X i)) (b : ∀ i, Bdl (X i))
    (h : ∀ i, SlopesGe 0 ⊥ (X i) (a i)) (I : Finset ℕ) : SlopesGe 0 ⊥ (I.inf X) (∑ i ∈ I, a i) := by
  induction I using Finset.cons_induction with
  | empty => exact slopesGe_top _
  | cons i I n ih =>
    rw [inf_cons, sum_cons]
    exact (adds_sub_sub (b i) (Class.finsetInf _ fun j _ => b j) (Indep.finsetInf fun j m => On.indep (o j) (o i) (d (ne_of_mem_of_not_mem m n))).symm).ge (h i) ih

theorem mul_excess_atLeast_le {Ω : Lin} [Ranked Ω] {β : Type} (s : Finset β) (X : β → Ω.Sub Unit) (A : Ω.Sub Unit) (c : ℕ) : c * exc (atLeast s X c) A ≤ ∑ b ∈ s, exc (X b) A := by
  classical
  have : ∃ Z : ℕ → Ω.Sub Unit, Antitone Z ∧ Z 0 = ⊤ ∧ (∀ r, atLeast s X r ≤ Z r) ∧ ∀ c, ∑ r ∈ range c, exc (Z (r + 1)) A ≤ ∑ b ∈ s, exc (X b) A := by
    induction s using Finset.induction with
    | empty => exact ⟨atLeast ∅ X, atLeast_antitone _ _, by simp [excess_eq_rank_sub_rank_inf₂]⟩
    | insert b s n ih =>
      obtain ⟨Z, anti, top, le, sum⟩ := ih
      refine ⟨fun r => Z r ⊔ Z (r - 1) ⊓ X b, fun _ _ l => sup_le_sup (anti l) (inf_le_inf_right _ (anti (by omega))), by simp [top], ?_, fun c => ?_⟩
      · rintro (_ | r); · simp [top]
        rw [atLeast_insert n]
        exact sup_le_sup (le _) (Finset.sup_le fun t m => inf_le_inf_right _ ((le_sup (f := fun t => t.inf X) m).trans (le r)))
      · have step (r : ℕ) : exc (Z (r + 1) ⊔ Z r ⊓ X b) A ≤ exc (Z (r + 1)) A + (exc (Z r ⊓ X b) A - exc (Z (r + 1) ⊓ X b) A) := by
          have := Hulls.excess_submodular₄ (Z (r + 1)) A (Z r ⊓ X b) A
          rw [← inf_assoc, inf_of_le_left (anti r.le_succ), sup_idem, inf_idem] at this; linarith
        refine (sum_le_sum fun r _ => step r).trans ?_
        rw [sum_add_distrib, sum_range_sub' (fun r => exc (Z r ⊓ X b) A), sum_insert n, top, top_inf_eq]
        linarith [sum c, exc_nonneg (Z c ⊓ X b) A]
  obtain ⟨Z, anti, -, le, sum⟩ := this
  exact le_trans (by simp) ((sum_le_sum (f := fun _ => exc (atLeast s X c) A) fun r m => excess_mono₃ ((le c).trans (anti (mem_range.1 m))) le_rfl).trans (sum c))

end RankTwoForms.Binomial
