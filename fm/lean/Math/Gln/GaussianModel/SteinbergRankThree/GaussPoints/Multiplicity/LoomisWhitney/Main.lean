import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LoomisWhitney.LatticeProductFibre
import Gln.GaussianModel.MaassForms.Variety.Hull.Minimiser

noncomputable section
namespace SteinbergRankThree.Gauss.LatticeSystem
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Finset

variable {F E : Lin} [Tensor F] [Complete F] [Tensor E] [ValuedField E] {k : SubField F} {N A : F.Sub Unit} {ε δ u c Λ : ℝ}

theorem latticeSystemMk_spaced {α : Type} {P : α → Set Site} {N A : α → F.Sub Unit} {M : α → E.Mod Unit} (d : Pairwise fun i j => Disjoint (P i) (P j))
    (n : ∀ i, On (P i) (N i)) (a : ∀ i, On (P i) (A i)) (m : ∀ i, Lies (P i) (M i)) (s : Finset α) :
    latticeSystemMk (s.inf N) (s.sup A) (∏ i ∈ s, M i) = ∏ i ∈ s, latticeSystemMk (N i) (A i) (M i) := by
  induction s using Finset.cons_induction with
  | empty => simp [one_def]
  | cons i s x h =>
    have l (j) (m : j ∈ s) : P j ⊆ (P i)ᶜ := (d (by grind)).subset_compl_right
    rw [prod_cons, prod_cons, ← h, inf_cons, sup_cons, latticeSystemMk_mul (n i) (a i) (m i) (Class.finsetInf _ fun j x => On.mono (n j) (l j x))
      (Class.finsetSup _ fun j x => On.mono (a j) (l j x)) (Lies.finsetProd fun j x => Lies.mono (m j) (l j x))]

theorem Good.sys_over {e : Maass.PPoint k E} {M} (h : Good e (latticeSystemMk N A M)) : (sys N A).Over k ⊤ := h.over

theorem Good.span_eq {e : Maass.PPoint k E} {M} (h : Good e (latticeSystemMk N A M)) : span M = e N :=
  have ⟨_, l, w⟩ := good_iff.1 h
  le_antisymm (by simpa using span.mono l) (by simpa using w.span_le)

theorem exists_relations_of_hull (x : (sys N A).Over k ⊤) (p : 0 < Λ) (h : (sys N A).hull k Λ ≤ c * Λ) :
    ∃ R ≤ N, k R ∧ (∀ S, On S N → On S A → On S R) ∧ exc N R ≤ c * Λ * exc N A ∧ exc R A ≤ c * exc N A := by
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 x
  have m := isMinimiser n p.le A
  rw [Sys.hull_sys, div_le_iff₀ r] at h
  exact ⟨_, m.le, m.mem, fun _ => on_minimiser p.le, m.corank_le_unnormalisedHull.trans h, le_of_mul_le_mul_left (by linarith [m.mul_share_le]) p⟩

theorem excess_point_eq_of_le (e : Maass.PPoint k E) {R} (n : k N) (r : k R) (l : R ≤ N) : exc (e N) (e R) = exc N R := by
  rw [exc, exc, sup_of_le_left l, sup_of_le_left (e.mono r n l), e.rk_eq n, e.rk_eq r]

theorem exists_relations_of_level (e : Maass.PPoint k E) (h : IsLevel k u δ (sys N A)) (x : (sys N A).Over k ⊤) (p : 0 < u) (d : δ ∈ Set.Ioc 0 1) :
    ∃ R ≤ N, k R ∧ (∀ S, On S N → On S A → On S R) ∧ exc R A ≤ 2 * δ * exc N A ∧ ∀ R' σ, δ ≤ σ → k R' → R ≤ R' → R' ≤ N →
      exc R' A ≤ (σ - δ) * exc N A → |exc (e N) (e R') - u * exc N A| ≤ σ * (u * exc N A) := by
  obtain ⟨d0, d1⟩ := d
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 x
  have q : (1 + δ) * δ * (u / δ) = (1 + δ) * u := by field_simp
  obtain ⟨R, l, m, o, a, b⟩ := exists_relations_of_hull x (by positivity) (h.ge.trans q.ge)
  refine ⟨R, l, m, o, b.trans (by gcongr; linarith), fun R' σ s m' lo hi t => ?_⟩
  have h₁ := h.le
  rw [Sys.hull_sys, le_div_iff₀ r] at h₁
  have h₂ : rawHull k u N A ≤ exc N R' + u * exc R' A := rawHull_le p.le m'
  rw [excess_point_eq_of_le e n m' hi, abs_le]; rw [q] at a
  exact ⟨by linear_combination h₁ + h₂ + u * t, by linear_combination a + excess_mono₃ (le_refl N) lo + u * exc N A * s⟩

variable {V : Hodge.Variety F} {e : Maass.PPoint V.const E} {Y : LatticeSystem F E}

theorem Good.exists_chart (y : Y.Good e) : ∃ N A M u S, Set.Countable S ∧ On S N ∧ On S A ∧ LoomisWhitneyProductFibre.Chart S M u ∧ latticeSystemMk N A M = Y := by
  obtain ⟨N, A, M, rfl, -, l, -⟩ := y
  obtain ⟨u, h⟩ := LoomisWhitneyProductFibre.exists_chart (M := M) (.of_le (l.trans inf_le_right))
  obtain ⟨S, c, n, a, o⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on u.graph)))
  exact ⟨N, A, M, u, S, c, n, a, ⟨o, h⟩, rfl⟩

theorem Good.exists_charts (y : Y.Good e) {S : Set Site} (c : S.Countable) (n) : ∃ (N A M u : Fin n → _) (P : Fin n → Set Site),
    (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      ∀ i, Disjoint S (P i) ∧ (P i).Countable ∧ On (P i) (N i) ∧ On (P i) (A i) ∧ LoomisWhitneyProductFibre.Chart (P i) (M i) (u i) ∧ latticeSystemMk (N i) (A i) (M i) = Y := by
  obtain ⟨N, A, M, u, T, t, o, a, h, rfl⟩ := y.exists_chart
  obtain ⟨g, k, d⟩ := exists_copies (Fin n) Set.countable_empty t c (by simp)
  exact ⟨_, _, _, _, (g · '' T), k.pairwise, fun i => ⟨d i, t.image _, On.image o _, On.image a _, h.copy _, latticeSystemMk_perm _⟩⟩

theorem exists_stable (y : Y.Good e) (slow : Slow V.const Y.toSys) (p : 0 < ε) : ∃ l : ℕ, ∃ δ > 0, ∀ X : LatticeSystem F E, X.Good e → ∀ u > 0,
    IsLevel V.const u δ (X.toSys * Y.toSys ^ l) → IsLevel V.const u δ (X.toSys * Y.toSys ^ (l + 1)) → Stable e ε u (X * Y ^ l) Y := by
  obtain ⟨σ, s, H⟩ := LoomisWhitneyProductFibre.exists_generates (E := E) p
  obtain ⟨τ, t, small⟩ := exists_pos_mul_lt (lt_min one_pos (lt_min s p)) 3
  simp only [lt_min_iff] at small; obtain ⟨t1, ts, te⟩ := small
  obtain ⟨_ | l, z, hull⟩ := slow (1 + σ) (by simpa) τ t
  · simp at z
  obtain ⟨δ, d, sum⟩ := exists_pos_mul_lt t (2 * (l + 2))
  have dt : 4 * δ ≤ τ := by nlinarith [l.cast_nonneg (α := ℝ)]
  refine ⟨l, δ, d, fun X x u u0 h₁ h₂ => ?_⟩
  obtain ⟨N₀, A₀, M₀, v, S, cS, n₀, a₀, c₀, e₀⟩ := x.exists_chart
  obtain ⟨N, A, M, w, P, dis, h⟩ := y.exists_charts cS (l + 1)
  choose dS cP n a c eY using h
  have eq (s) : latticeSystemMk (s.inf N) (s.sup A) (∏ i ∈ s, M i) = Y ^ #s := by simp [latticeSystemMk_spaced dis n a fun i => (c i).lies, eY]
  have sub {s : Finset _} {T} (l : ∀ i ∈ s, P i ⊆ T) : On T (s.inf N) ∧ On T (s.sup A) ∧ Lies T (∏ i ∈ s, M i) :=
    ⟨Class.finsetInf _ fun i m => On.mono (n i) (l i m), Class.finsetSup _ fun i m => On.mono (a i) (l i m), Lies.finsetProd fun i m => ((c i).mono (l i m)).lies⟩
  have offS (s) := sub (s := s) fun i _ => (dS i).subset_compl_left
  have eq' (s) : latticeSystemMk (N₀ ⊓ s.inf N) (A₀ ⊔ s.sup A) (M₀ * ∏ i ∈ s, M i) = X * Y ^ #s := by
    rw [← eq, ← e₀, latticeSystemMk_mul n₀ a₀ c₀.lies (offS s).1 (offS s).2.1 (offS s).2.2]
  have sub' {s : Finset _} {T} (m : S ⊆ T) (l : ∀ i ∈ s, P i ⊆ T) : On T (N₀ ⊓ s.inf N) ∧ On T (A₀ ⊔ s.sup A) ∧ Lies T (M₀ * ∏ i ∈ s, M i) :=
    ⟨(On T).inf (On.mono n₀ m) (sub l).1, (On T).sup (On.mono a₀ m) (sub l).2.1, Lies.mul (c₀.mono m).lies (sub l).2.2⟩
  have off (i) := sub' (s := univ.erase i) (dS i).subset_compl_right fun j m => (dis (ne_of_mem_erase m)).subset_compl_right
  have good (s) := eq' s ▸ x.mul (y.pow #s)
  have good₀ := eq univ ▸ y.pow #(univ : Finset (Fin (l + 1)))
  have sys' (s : Finset _) : sys (N₀ ⊓ s.inf N) (A₀ ⊔ s.sup A) = X.toSys * Y.toSys ^ #s := by simpa using congr(toSys $(eq' s))
  have sys₀ : sys (univ.inf N) (univ.sup A) = Y.toSys ^ (l + 1) := by simpa using congr(toSys $(eq univ))
  have ρ0 := x.over.pos
  have r0 := y.over.pos
  have r1 := Y.toSys.rank_le_size.trans (Sys.size_le_one _)
  set r := Y.toSys.rank
  set ρ := X.toSys.rank
  have rank (s : Finset _) : exc (N₀ ⊓ s.inf N) (A₀ ⊔ s.sup A) = ρ * r ^ #s := by simpa using congr(Sys.rank $(sys' s))
  have d1 : δ ∈ Set.Ioc 0 1 := ⟨d, by linarith⟩
  choose J lJ kJ oJ sJ hJ using fun i => exists_relations_of_level e (by simpa [sys'] using h₁) (good (univ.erase i)).sys_over u0 d1
  obtain ⟨Q, lQ, kQ, -, sQ, hQ⟩ := exists_relations_of_level e (by simpa [sys'] using h₂) (good univ).sys_over u0 d1
  obtain ⟨R₀, l₀, k₀, o₀, b₀, s₀⟩ := exists_relations_of_hull good₀.sys_over (by positivity) (sys₀ ▸ hull)
  replace oJ (i) := oJ i _ (off i).1 (off i).2.1
  have oR := o₀ _ (offS univ).1 (offS univ).2.1
  have kN₀ := (Sys.over_sys.1 (e₀ ▸ x).sys_over).1
  have kN (i) := (Sys.over_sys.1 (eY i ▸ y).sys_over).1
  have splitN (i) : N₀ ⊓ (univ.erase i).inf N ⊓ N i = N₀ ⊓ univ.inf N := by rw [inf_assoc, inf_comm _ (N i), ← inf_insert, insert_erase (mem_univ i)]
  have splitA (i) : A₀ ⊔ (univ.erase i).sup A ⊔ A i = A₀ ⊔ univ.sup A := by rw [sup_assoc, sup_comm _ (A i), ← sup_insert, insert_erase (mem_univ i)]
  simp only [rank, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel] at sJ hJ sQ hQ
  rw [← Sys.rank_sys (univ.inf N) (univ.sup A), sys₀, Sys.rank_pow] at b₀ s₀
  let R := Q ⊔ N₀ ⊓ R₀ ⊔ univ.sup fun i => N i ⊓ J i
  have kR : V.const R := V.const.sup (V.const.sup kQ (V.const.inf kN₀ k₀)) (V.const.finsetSup fun i _ => V.const.inf (kN i) (kJ i))
  have lR : R ≤ N₀ ⊓ univ.inf N := sup_le (sup_le lQ (inf_le_inf_left _ l₀)) (Finset.sup_le fun i _ => by grw [lJ, inf_comm, splitN])
  have sR : exc R (A₀ ⊔ univ.sup A) ≤ 2 * τ * (ρ * r ^ (l + 1)) := by
    have each (i) : exc (N i ⊓ J i) (A₀ ⊔ univ.sup A) ≤ 2 * δ * (ρ * r ^ l) * r := by
      rw [← splitA i, sup_comm _ (A i), excess_inf_sup_of_on_compl₂ (n i) (a i) (oJ i) (off i).2.1, mul_comm, show exc (N i) (A i) = r by simp [r, ← eY i]]
      grw [sJ]
    have add := apply_sup_le_sum (f := (exc · (A₀ ⊔ univ.sup A))) (by simp) (excess_sup_le₂ ..) (s := fun i => N i ⊓ J i) univ
    grw [excess_sup_le₂, excess_sup_le₂, sQ, add, sum_le_sum fun i _ => each i, excess_inf_sup_of_on_compl₂ n₀ a₀ oR (offS _).2.1,
      show exc N₀ A₀ = ρ by simp [ρ, ← e₀], s₀]
    simp; linear_combination ρ * r ^ (l + 1) * sum
  obtain ⟨i, C, oC, rC, gen⟩ := H (R := e R) (R₀ := e R₀) (J := fun i => e (J i)) (u := u * (ρ * r ^ l)) z cS cP dis dS c₀ c ⟨r0, r1⟩ (by positivity)
    (by simpa only [(good _).span_eq, pow_succ, mul_assoc] using
      hQ R σ (by linarith) kR (le_sup_left.trans le_sup_left) lR (sR.trans (by gcongr; linarith)))
    (fun i => ⟨e.on (kJ i) (oJ i), by
      rw [Good.span_eq (e := e) (N := N i) (A := A i) (M := M i) (eY i ▸ y), ← e.map_inf_of_indep (kN i) (kJ i) (On.indep_compl (n i) (oJ i))]
      exact e.mono (V.const.inf (kN i) (kJ i)) kR (le_sup_of_le_right (le_sup (f := fun i => N i ⊓ J i) (mem_univ i))), by
      rw [(good _).span_eq]; exact hJ i _ σ (by linarith) (kJ i) le_rfl (lJ i) ((sJ i).trans (by gcongr; linarith))⟩)
    (e.on k₀ (have h := sub (s := univ) fun i _ => Set.subset_iUnion P i; o₀ _ h.1 h.2.1))
    (by rw [Good.span_eq (e := e) (N := N₀) (A := A₀) (M := M₀) (e₀ ▸ x), ← e.map_inf_of_indep kN₀ k₀ (On.indep_compl n₀ oR)]; exact e.mono (V.const.inf kN₀ k₀) kR (le_sup_of_le_left le_sup_right))
    (by rw [good₀.span_eq, excess_point_eq_of_le e (Class.finsetInf _ fun i _ => kN i) k₀ l₀, mul_pow]; grw [b₀, show τ ≤ 1 by linarith, one_mul])
  have rest := sub' (s := univ.erase i) (T := (S ∪ ⋃ j ∈ univ.erase i, P j)ᶜᶜ) (by rw [compl_compl]; exact Set.subset_union_left) fun j m => by
    rw [compl_compl]; exact Set.subset_union_of_subset_right (subset_set_biUnion_of_mem m) _
  have inn : P i ⊆ (S ∪ ⋃ j ∈ univ.erase i, P j)ᶜ := Disjoint.subset_compl_right (by simpa [(dS i).symm] using fun j n => dis (Ne.symm n))
  refine ⟨_, N i, A i, M i, _, _, _, R, C, by simpa using eq' (univ.erase i), eY i, On.mono (n i) inn, On.mono (a i) inn, ((c i).mono inn).lies, oC,
    rest.1, rest.2.1, rest.2.2, kR, by rwa [splitN], ?_, by simpa [r, ← eY i] using rC, gen.trans ?_⟩
  · grw [splitA, sR, rank, pow_le_pow_of_le_one r0.le r1 l.le_succ, show 2 * τ ≤ ε by linarith]; simp
  · simpa [rank, mul_assoc] using mul_le_of_le_one_right (a := ε * u * ρ * r ^ l) (by positivity) r1

end SteinbergRankThree.Gauss.LatticeSystem
