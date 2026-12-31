import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Majority
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.MeanGap
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Maass Finset Lin.Sub Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {L : Lin} [Tensor L] {σ τ N : Type} {S : Set Site}

theorem exists_auto_power {θ : L.Map Unit Unit} (s : θ.range = ⊤) (o : On S θ.graph) {g : σ → Equiv.Perm Site}
    (d : Pairwise fun a b => Disjoint (g a '' S) (g b '' S)) [DecidableEq σ] (F : Finset σ) :
    ∃ Θ : L.Map Unit Unit, Θ.range = ⊤ ∧ ∀ a X, On S X → Θ.image (perm (g a) X) = perm (g a) (if a ∈ F then θ.image X else X) := by
  induction F using Finset.induction with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert b F n ih =>
    obtain ⟨Θ, r, h⟩ := ih
    have e X : ((perm (g b)).onMap θ).image (perm (g b) X) = perm (g b) (θ.image X) := by simp
    have t : ((perm (g b)).onMap θ).image ⊤ = ⊤ := by simpa [s] using e ⊤
    refine ⟨Θ.comp ((perm (g b)).onMap θ), by simp [t, r], fun a X x => ?_⟩
    rw [Lin.Map.image_comp]
    obtain rfl | k := eq_or_ne a b
    · rw [e, h _ _ (Class.HasMap.image o x)]; simp [n]
    · have := Convert.image_inf (f := (perm (g b)).onMap θ) (Y := ⊤) (R := perm (g a) X)
        (by simpa using On.indep (On.image o _) (On.image x _) (d k.symm)) .top_left
      rw [t, top_inf_eq] at this
      simp [this, h a X x, k]

variable [ValuedField L]

theorem red_finsetSup_indep {s : Finset σ} {X : σ → L.Sub Unit} (h : Pairwise fun a b => Indep (X a) (X b)) : red (s.sup X) = s.sup fun a => red (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih => rw [sup_cons, sup_cons, ← ih, red.map_sup_of_indep (Indep.finsetSup fun b m => h (ne_of_mem_of_not_mem m n)).symm]

theorem red_sup_atLeast {m r R : ℕ} {g : Fin m → Equiv.Perm Site} (d : Pairwise fun a b => Disjoint (g a '' S) (g b '' S)) {T : Finset τ}
    {X : τ → L.Sub Unit} {B : L.Res.Sub Unit} (x : ∀ f, On S (X f)) (b : On S B) (h : ∀ f ∈ T, red (X f) ≤ B) (l : #T * (r + 1) ≤ R) :
    red (T.sup fun f => atLeast univ (fun a => perm (g a) (X f)) (m - r)) ≤ atLeast univ (fun a => perm (g a) B) (m - R) := by
  obtain k | k := le_total m R
  · simp [k]
  refine (le_atLeast_iff (r := R + 1) (fun _ _ _ _ n => On.indep (On.image b _) (On.image b _) (d n)) (by simp; omega)).2 fun t _ c => ?_
  obtain ⟨e, i⟩ := Function.Embedding.exists_of_card_le_finset (α := T × Fin (r + 1)) (s := t) (by simp; omega)
  refine (red.mono (Y := univ.sup fun p => perm (g (e p)) (X p.1)) (Finset.sup_le fun f u => ?_)).trans ?_
  · have : r ≤ m := by nlinarith [card_pos.2 ⟨f, u⟩]
    refine ((le_atLeast_iff (r := r + 1) (fun _ _ _ _ n => On.indep (On.image (x f) _) (On.image (x f) _) (d n)) (by simp; omega)).1 le_rfl
      (univ.map ((Function.Embedding.sectR ⟨f, u⟩ _).trans e)) (subset_univ _) (by simp)).trans ?_
    rw [sup_map]; exact Finset.sup_le fun p _ => le_sup_of_le (mem_univ (⟨f, u⟩, p)) le_rfl
  · rw [red_finsetSup_indep fun _ _ n => On.indep (On.image (x _) _) (On.image (x _) _) (d (e.injective.ne n))]
    exact Finset.sup_le fun p _ => le_sup_of_le (i ⟨p, rfl⟩) (by simpa [red.map_perm] using h _ p.1.2)

theorem Parted.of_red [Finite N] {G : N → N → Prop} {O : N → L.Sub Unit} {e e' : ℝ} (Θ : L.Map Unit Unit) (s : Θ.range = ⊤) (l : e < e')
    (h : ∀ i, ∃ Y, ∀ j, G i j → rk (red (Θ.image (O i)) ⊓ Y) ≤ e ∧ exc (red (Θ.image (O j))) Y ≤ e) : Parted G 0 0 e' O := by
  have inj := (Θ.injective_iff_surjective rfl).2 (Θ.surjective_iff.2 s)
  choose Y' h using h
  choose Y lift using fun i => red_surjective (Y' i)
  simp only [← lift] at h
  have meet (M M') : Θ.submodulePreimage M ⊓ Θ.submodulePreimage M' = Θ.submodulePreimage (M ⊓ M') := by simp only [Lin.Map.submodulePreimage, Lin.Map.preimage_inf]
  obtain ⟨A, -, a, t, w⟩ := exists_within_near (Y := Θ.submodulePreimage (ball 0)) (M := ball 0) (by simp) (by simp [Θ.injective_iff.1 inj]) (sub_pos.2 l)
  obtain ⟨θ, u, p⟩ : ∃ θ, (∀ i j, G i j → boundedElementaryDivisorRank θ (Θ.image (O j)) (Y i) ≤ e') ∧ 0 < θ :=
    ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun g =>
      (tendsto_boundedElementaryDivisorRank_zero (Θ.image (O j)) (Y i)).eventually_le_const (by simpa using (h i j g).2.trans_lt l)).and self_mem_nhdsWithin).exists
  refine ⟨Θ.submodulePreimage (ball 0) ⊓ ball (-t), ⟨by simp, by within⟩, θ, p, fun i ⟨j, g⟩ => ?_⟩
  obtain ⟨Z, z, r⟩ := exists_low (Θ.image (O i)) (Y i) le_rfl
  refine ⟨Θ.submodulePreimage (sub (Y i) ⊔ ball 0), inf_le_left.trans (preact_mono Θ (le_sup_right (a := sub (Y i)))), Θ.preimage Z ⊓ A, ?_, ?_, fun j g => ?_⟩
  · refine le_trans (b := Θ.submodulePreimage (ball 0) ⊓ sub A) ?_ (le_inf inf_le_left (by simpa using twist_le_iff.1 w))
    rw [Hom.map_inf, twist_zero, ← preact_sub, inf_right_comm, meet]
    exact inf_le_inf_right _ (preact_mono Θ z)
  · rw [boundedElementaryDivisorRank_zero, excess_eq_rank_sub_rank_inf₂, red.rk_eq] at r
    have := excess_mono₃ (show O i ≤ span (Θ.submodulePreimage (ball 0)) by simp) (le_refl A)
    grw [excess_inf_le₂, Convert.excess_preimage₇, excess_eq_rank_sub_rank_inf₂]; linarith [(h i j g).1]
  · obtain ⟨Z, z, r⟩ := exists_up (Θ.image (O j)) (Y i) p.le
    refine ⟨Θ.preimage Z, ?_, by grw [Convert.excess_preimage₇, r, u i j g]⟩
    rw [← preact_twist, ← preact_sub, ← inf_assoc, meet]
    exact inf_le_of_left_le (preact_mono Θ (by simpa using z))

theorem exists_red_mix [Fintype σ] [Nonempty σ] {U : Set Site} (c : U.Countable) (u : S ⊆ U) {Q : Partition L σ} (q : Q.In (On Sᶜ)) (e : ∀ p, rk (Q p) = (Fintype.card σ : ℝ)⁻¹) :
    ∃ (θ : L.Map Unit Unit) (R : Partition L.Res σ), θ.range = ⊤ ∧ R.In (On Uᶜ) ∧ (∀ p, rk (R p) = (Fintype.card σ : ℝ)⁻¹) ∧
      ∀ A : σ → L.Sub Unit, (∀ p, On S (A p)) → red (θ.image (Q.mix A)) = R.mix fun p => red (A p) := by
  obtain ⟨R, r, k, o⟩ := (const_isRich (K := L)).1.exists_uniform σ c
  obtain ⟨p⟩ := ‹Nonempty σ›
  obtain ⟨f, -, h⟩ := exists_unmix (c.mono u) q (q p) (by simp [e])
  obtain ⟨f', i, h'⟩ := exists_unmix (c.mono u) (o.subset (compl_le_compl u)) (q p) (by simp [e, r])
  obtain ⟨b, -, l, -⟩ := rich_top.exists_extension (R := f'.graph.relSymm) trivial (by
    ext; rw [mem_comap_inr]; simp [map_eq_zero_iff f' i])
  have inv : b.comp f' = 1 := Lin.Map.ext fun x => Lin.Map.rel_graph (f := b).1 (l (show f'.graph.relSymm.Rel (f' x) x by simp))
  have m A (a : ∀ p, On S (A p)) : (b.comp f).image (Q.mix A) = R.mix A := by
    rw [Lin.Map.image_comp, h A a, ← h' A a, ← Lin.Map.image_comp, inv, Lin.Map.image_one]
  have s (s : Finset σ) : (s.sup fun p => red (R p)) = red (s.sup R) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ e => rw [sup_cons, sup_cons, e, red_sup_const (k a) (Class.finsetSup _ fun a _ => k a)]
  exact ⟨b.comp f, ⟨fun p => red (R p), by simp [s], by simp⟩, by simpa using m (fun _ => ⊤) (by simp), fun p => red.on (o p), by simpa using r,
    fun A a => m A a ▸ red.map_mix (fun _ => rfl) fun p => o.off_compl (On.mono (a p) u)⟩

theorem excess_finsetSup_le_sum_excess {L : Lin} [Ranked L] (T : Finset τ) (X : τ → L.Sub Unit) (B) : exc (T.sup X) B ≤ ∑ f ∈ T, exc (X f) B := by
  induction T using Finset.cons_induction with
  | empty => simp [exc]
  | cons a s _ e => grw [sup_cons, sum_cons, excess_sup_le₂, e]

theorem exists_collide (J : Type) [Fintype J] {δ : ℝ} (p : 0 < δ) : ∃ d > 0, ∃ ρ > 0, ∀ ε > 0, ∀ᶠ m : ℕ in atTop,
    ∀ {L : Lin} [Tensor L] [ValuedField L] {N τ : Type} [Finite N] {G : N → N → Prop} (X : N → J → τ → L.Sub Unit) (z : τ) (θ : L.Map Unit Unit)
      {T : J → Finset τ} {S : Set Site} {α : J → ℝ} {F : Finset J} {g : J × Fin m → Equiv.Perm Site} {r : J → ℕ},
      S.Countable → θ.range = ⊤ → On S θ.graph → (∀ i j f, On S (X i j f) ∧ α j ≤ rk (X i j f) ∧ rk (X i j f) ≤ α j + ρ) → (∀ j, j ∈ F ↔ d ≤ α j) →
      Pairwise (fun a b => Disjoint (g a '' S) (g b '' S)) → (∀ j, #(T j) * (r j + 1) ≤ ρ * m) →
      (∀ i, (∃ i', G i i' ∨ G i' i) → ∀ j, ∑ f ∈ T j, exc (red (θ.image (X i j f))) (red (θ.image (X i j z))) ≤ ρ) →
      (∀ i, ∃ Y : L.Res.Sub _, ∀ i', G i i' → exc (.pi fun j => red (θ.image (X i' j z))) Y + δ ≤ exc (.pi fun j => red (θ.image (X i j z))) Y) →
        Parted G 0 0 (ε * ∏ j ∈ F, α j ^ m) fun i => F.inf fun j => (T j).sup fun f => atLeast univ (fun a => perm (g (j, a)) (X i j f)) (m - r j) := by
  classical
  obtain ⟨d, d0, ρ, r0, h⟩ := exists_wordsWithFewExceptions_test J (half_pos p)
  obtain ⟨s, s0, sr, sd⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ ρ / 2 ∧ (Fintype.card J + 1) * s ≤ δ / 2 :=
    ⟨min (ρ / 2) (δ / 2 / (Fintype.card J + 1)), by positivity, by simp, (le_div_iff₀' (by positivity)).1 (by simp)⟩
  refine ⟨d, d0, s, s0, fun ε e => (h _ (half_pos e)).mono fun m h L _ _ N τ _ G X z θ T S α F g r c top o x f dj hr near gap => ?_⟩
  obtain ⟨Θ, top', t⟩ := exists_auto_power top o dj univ
  have inj := (θ.injective_iff_surjective rfl).2 (θ.surjective_iff.2 top)
  have ox i j f := Class.HasMap.image o (x i j f).1
  let A i j := red (θ.image (X i j z))
  let B i j := (T j).sup (fun f => red (θ.image (X i j f))) ⊔ A i j
  have ob i j : On S (B i j) := Class.sup _ (Class.finsetSup _ fun _ _ => red.on (ox ..)) (red.on (ox ..))
  have ra i j : rk (A i j) = rk (X i j z) := by simp [A, θ.rk_image_eq _ inj]
  have rb i k j : rk (B i j) - rk (A i j) ≤ s := (excess_finsetSup_le_sum_excess ..).trans (near i k j)
  have ab i : Lin.Sub.pi (A i) ≤ .pi (B i) := fun _ m => Lin.Sub.mem_pi.2 fun j => le_sup_right (b := A i j) (Lin.Sub.mem_pi.1 m j)
  have le i : red (Θ.image (F.inf fun j => (T j).sup fun f => atLeast univ (fun a => perm (g (j, a)) (X i j f)) (m - r j))) ≤ wordsWithFewExceptions F g ⌊s * m⌋₊ (B i) := by
    refine Finset.le_inf fun j k => le_trans (red.mono ((Θ.image_mono (inf_le k)).trans ?_)) (red_sup_atLeast (T := T j) (r := r j)
      (fun a b n => dj (by simpa)) (ox i j) (ob i j) (fun f k => le_sup_of_le_left (le_sup_of_le k le_rfl)) (Nat.le_floor (mod_cast hr j)))
    refine Lin.Map.image_le_iff.2 (Finset.sup_le fun f k => atLeast_le_iff.2 fun w l c => Lin.Map.image_le_iff.1 (le_sup_of_le k ?_))
    exact le_trans (Finset.le_inf fun a k => (Θ.image_mono (inf_le k)).trans (by simp [t _ _ (x i j f).1])) (inf_le_atLeast l c.ge)
  refine .of_red Θ top' (mul_lt_mul_of_pos_right (half_lt_self e) (prod_pos fun j k => pow_pos (d0.trans_le ((f j).1 k)) _)) fun i => ?_
  by_cases k : ∃ i', G i i' ∨ G i' i
  swap; exact ⟨⊥, fun j g => (k ⟨j, .inl g⟩).elim⟩
  obtain ⟨Y, y⟩ := gap i
  obtain ⟨Z, hz⟩ := h (B := fun i : {i // ∃ i', G i i' ∨ G i' i} => B i) (r := ⌊s * m⌋₊) c (fun i j => ⟨ob .., (x i j z).2.1.trans (ra i j ▸ rk_mono le_sup_right),
    by linarith [rb i i.2 j, ra i j, (x i j z).2.2]⟩) f dj ((Nat.floor_le (by positivity)).trans (by gcongr; linarith)) ⟨i, k⟩ Y
  refine ⟨Z, fun i' g => (hz ⟨i', i, .inr g⟩ ?_).imp (le_trans (by grw [le])) (le_trans (by grw [le]))⟩
  have b : exc (Lin.Sub.pi (B i')) (.pi (A i')) ≤ Fintype.card J * s := by
    simpa [excess_of_ge₂ (ab i')] using sum_le_sum (s := univ) fun j _ => rb i' ⟨i, .inr g⟩ j
  linarith [y i' g, excess_triangle₄ (.pi (B i')) (.pi (A i')) Y, excess_mono₃ (ab i) (le_refl Y)]

end SteinbergRankThree.Separation
