import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Saturation.Defs
import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {S : Set Site} {t ε : ℝ} {B W X P K : Sys Ω}

theorem Saturation.covers_sup {C J A : Ω.Sub Unit} (j : k J) (p : 0 < exc C A) (small : exc J A ≤ ε * exc (C ⊔ J) A) :
    Sys.Covers k ε (sys C A) (sys (C ⊔ J) A) := by
  intro M m Λ l
  obtain ⟨N, E, S, oC, oJ, oA, -, oN, oE, rfl⟩ := M.exists_apart₄ C J A A
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 m
  have o := Class.sup _ oC oJ
  have q := excess_mono₃ (le_sup_left : C ≤ C ⊔ J) (le_refl A)
  have p' := p.trans_le q
  rw [sys_mul o oA oN oE, sys_mul oC oA oN oE, Sys.hull_sys, Sys.hull_sys, excess_inf_sup_of_on_compl₂ o oA oN oE, excess_inf_sup_of_on_compl₂ oC oA oN oE]
  calc
    _ ≤ rawHull k Λ (C ⊓ N) (A ⊔ E) / (exc (C ⊔ J) A * exc N E) + ε * Λ := by
      rw [div_add' _ _ _ (by positivity), Indep.sup_inf (by sites) (by sites)]
      refine div_le_div_of_nonneg_right ((unnormalisedHull_sup_le l ..).trans ?_) (by positivity)
      grw [unnormalisedHull_le_mul (k.inf j n) l, excess_inf_sup_of_on_compl₂ oJ oA oN oE, small]
      linarith
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (unnormalisedHull_nonneg l) (by positivity) (by gcongr ?_ * _)) le_rfl

theorem Spans.covers (h : Spans k ε B W X) (b : 0 < B.rank) (w : 0 < W.rank) : Sys.Covers k ε (B * W) (B * X) := by
  obtain ⟨S, C, N, A, M, D, J, -, oC, oN, oA, oM, oD, rfl, rfl, rfl, -, j, e, small⟩ := h
  rw [← compl_compl S] at oC oN oA
  rw [sys_mul oM oD oC oA, sys_mul oM oD oN oA, ← e]
  refine Saturation.covers_sup j ?_ (by rwa [e, excess_inf_sup_of_on_compl₂ oM oD oN oA])
  simpa [excess_inf_sup_of_on_compl₂ oM oD oC oA] using mul_pos b w

variable [Complete Ω]

theorem Saturation.exists_pencil {N A M J : Ω.Sub Unit} {U : Set Site} (h : k.Rich) (s : S.Countable) (u : U.Countable) (d : Disjoint U S) (oN : On S N)
    (oA : On S A) (oM : On U M) (oJ : On (U ∪ S) J) (n : k N) (a : old k A) (j : k J) (r : 0 < exc N A) (big : 2 * exc N A ≤ rk N) (e : 0 < ε) :
    ∃ C, k C ∧ On Uᶜ C ∧ C ≤ N ∧ exc C A = exc N A ∧ rk C = 2 * exc N A ∧ hallRank S N (3 / 2 * exc N A) M J ≤ exc (M ⊓ C) J + ε := by
  obtain ⟨δ, δ0, δ₁, δ₂⟩ : ∃ δ > 0, δ ≤ ε / 2 ∧ δ ≤ exc N A / 4 := ⟨_, lt_min (by positivity) (by positivity), min_le_left .., min_le_right ..⟩
  obtain ⟨Q, G, P, g, rG, dQ, hall, near⟩ := exists_isHall (J := ![A, J]) (r := 3 / 2 * exc N A) h s u n oN (by positivity) (by linarith) δ0
    (Fin.forall_fin_two.2 ⟨a, le_baseConstantPart j⟩)
  have key (i) {X : Ω.Sub Unit} (x : On U X) : hallRank S N (rk G) X (![A, J] i) ≤ exc (X ⊓ G) (![A, J] i) + 2 * δ := by
    obtain ⟨-, J', p, close⟩ := near i
    have := hall.near (X := X) (On.compl x (Disjoint.union_left d.symm dQ.symm)) p (![A, J] i)
    rw [pow_unit] at this
    nlinarith [Sys.size_sys X ⊥ ▸ Sys.size_le_one (sys X ⊥)]
  have gen : exc N A ≤ exc G A + 2 * δ := by
    have b := key 0 (X := ⊤) (by simp)
    have o := hallSub_off (S := S) (N := N) (r := rk G) (X := ⊤) (J := A) (by simp)
    rw [Matrix.cons_val_zero, hallRank] at b; generalize hallSub S N (rk G) ⊤ A = X at b o
    rw [pow_unit, inf_comm X, excess_inf_eq_mul_rk₂ oN oA o, top_inf_eq, rG] at b
    simp at b
    nlinarith [Sys.size_sys X ⊥ ▸ Sys.size_le_one (sys X ⊥)]
  obtain ⟨E, kE, lE, -, sE, rE⟩ := h.exists_compl_in (X := A ⊔ G) (Class.sup _ a (le_baseConstantPart g)) n
  rw [exc_sup_eq_sub_of_le hall.le] at rE
  obtain ⟨C, c, lo, hi, rC⟩ := h.exists_between (Class.sup _ g kE) n (sup_le hall.le lE) (by linarith [rk_sup_le G E]) big
  have full : exc C A = exc N A := by
    have : exc N (A ⊔ C) = 0 := excess_eq_zero₂.2 (sE.ge.trans ((sup_le_sup_right inf_le_left _).trans (sup_assoc A G E ▸ sup_le_sup_left lo _)))
    linarith [exc_sup_eq_sub_of_le hi A]
  obtain ⟨π, T, fix, -, -, dT, oC⟩ := exists_perm_fresh (s.union hall.countable) u C
  have eN := On.fixed (On.inl oN) fix
  refine ⟨perm π C, k.perm_mem _ c, On.compl oC ((d.union_right dQ).union_right dT), eN ▸ (perm π).mono hi, ?_, by simpa using rC, ?_⟩
  · rw [← full, ← (perm π).excess_hom_eq C, On.fixed (On.inl oA) fix]
  · have l : G ≤ perm π C := On.fixed hall.on_sites fix ▸ (perm π).mono (le_sup_left.trans lo)
    exact rG ▸ (key 1 oM).trans (add_le_add (excess_mono₃ (inf_le_inf_left M l) le_rfl) (by linarith))

theorem exists_spans (h : k.Rich) (sw : k.Swaps F) (p : P.Over k F) (x : X.Over k F) (big : 2 * X.rank ≤ X.size) (sub : K.IsSub k (P * X)) (e : 0 < ε) :
    ∃ B W : Sys Ω, B.IsSub k P ∧ W.IsSub k X ∧ W.rank = X.rank ∧ W.size = 2 * W.rank ∧ 3 / 2 * X.rank * (P.size - B.size) ≤ (P * X).size - K.size ∧
      ∀ δ, K.rank + ε ≤ δ * (B.rank * X.rank) → Spans k δ B W X := by
  obtain ⟨P, D, rfl⟩ := P.exists_rep
  obtain ⟨U₀, u₀, oP, oD⟩ := Sys.exists_sites P D
  obtain ⟨N, A, S, s, d₀, oN, oA, rfl⟩ := X.exists_off u₀
  rw [sys_mul_of_disjoint d₀ oP oD oN oA] at sub ⊢
  obtain ⟨J, j, lJ, rfl⟩ := Sys.isSub_sys_iff.1 sub
  obtain ⟨U, u, d, oP, oD, oJ⟩ : ∃ U : Set Site, U.Countable ∧ Disjoint U S ∧ On U P ∧ On U D ∧ On (U ∪ S) J :=
    have ⟨T, c, o⟩ := exists_on J
    ⟨U₀ ∪ T \ S, u₀.union (c.mono Set.sdiff_subset), d₀.union_left Set.disjoint_sdiff_left, On.inl oP, On.inl oD, On.mono o (by grind)⟩
  obtain ⟨n, a, r⟩ := Sys.over_sys.1 x
  obtain ⟨B, best, oB, -⟩ := exists_isPetridis k (t := 3 / 2 * exc N A) (by positivity) s oN P J
  replace oB := oB U oP oJ
  obtain ⟨C, c, oC, le, full, rC, hall⟩ := Saturation.exists_pencil h s u d oN oA oB oJ n (le_baseConstants_of_swaps sw a) j r (by simpa using big) e
  refine ⟨_, _, Sys.isSub_sys best.mem best.le D, Sys.isSub_sys c le A, by simpa, by simpa [full], ?_, fun δ small => ?_⟩
  · have := best.min (Sys.over_sys.1 p).1 le_rfl (On.compl oP d.symm)
    simp only [Sys.size_sys, Sys.rank_sys]
    linarith [excess_of_ge₂ lJ, exc_nonneg (B ⊓ N) J]
  have := RankLattice.isModular (α := Ω.Sub Unit)
  have l := inf_le_inf_left B le
  obtain ⟨E, kE, -, -, sE, rE⟩ := h.exists_compl_in (X := B ⊓ C ⊔ J) (le_baseConstantPart (Class.sup _ (k.inf best.mem c) j)) (k.inf best.mem n)
  rw [sup_inf_assoc_of_le _ l, sup_assoc] at sE
  rw [sup_comm, exc_sup_eq_sub_of_le l] at rE
  obtain ⟨T, cT, oT⟩ := exists_on C
  have off : U ⊆ (T \ U ∪ S)ᶜ := (Set.disjoint_sdiff_right.union_right d).subset_compl_right
  refine ⟨T \ U ∪ S, C, N, A, B, D, _, (cT.mono Set.sdiff_subset).union s, On.inl (On.inter oT oC), On.inr oN, On.inr oA, On.mono oB off, On.mono oD off,
    rfl, rfl, rfl, le, Class.sup _ (k.inf j (k.inf best.mem n)) kE, sE, ?_⟩
  have m := best.min (hallSub_mem (S := S) (r := 3 / 2 * exc N A) n best.mem j) (hallSub_le.trans best.le) (hallSub_off best.off)
  simp only [hallRank, pow_unit, Sys.rank_sys] at hall small
  linarith [excess_sup_le₂ (J ⊓ (B ⊓ N)) E (D ⊔ A), excess_le_rk₂ E (D ⊔ A), excess_mono₃ (inf_le_left : J ⊓ (B ⊓ N) ≤ J) (le_refl (D ⊔ A))]

end SteinbergRankThree.Hodge
