import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.SubsystemWords

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Finset

variable {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {B B' : Fibre V.const} {N A : F.Sub Unit} {I J K : B.κ.Sub Unit}
  {L L' : Finset (B.κ.Sub Unit × ℝ)} {ε ε' θ d μ : ℝ} {T : Set Site} (x : V.Finite (sys N A))
include x

theorem exists_sections (L : Finset (B.κ.Sub Unit × ℝ)) : ∃ (T : _) (_ : Sections V N A T), ∀ p ∈ L, On T p.1 :=
  let ⟨T, c, n, a, h⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (L.eventually_all.2 fun p _ => eventually_on p.1)))
  ⟨T, .of x c n a, h⟩

theorem colengths_mem : B.colengths N A L ∈ Set.Icc 0 (V.cls (sys N A) ⬝ V.cls (sys N A)) := by
  obtain ⟨T, Γ, o⟩ := exists_sections x L
  have h {c} (l : _ < c) := isClosed_Icc.mem_of_tendsto (Γ.tendsto o) (Ultrafilter.of_le _ ((Γ.eventually_corank l).mono fun s h => h (Γ.sum s L)))
  exact ⟨(h (lt_add_one _)).1, le_of_forall_gt_imp_ge_of_dense fun _ l => (h l).2⟩

theorem colength_nonneg : 0 ≤ B.colength N A I ε := (colengths_mem x).1

theorem colength_le_volume : B.colength N A I ε ≤ V.cls (sys N A) ⬝ V.cls (sys N A) := (colengths_mem x).2

theorem colength_top (e : 0 ≤ ε) : B.colength N A (B.c N) ε = 0 := by
  obtain ⟨T, Γ, o⟩ := exists_sections x {(B.c N, ε)}
  refine tendsto_nhds_unique (Γ.tendsto o) (tendsto_nhds_of_eventually_eq (Ultrafilter.of_le _ (Γ.eventually.mono fun s h => ?_)))
  rw [Sections.corank, excess_eq_zero₂.2, zero_div, zero_div]
  refine le_sup_of_le_left (le_sup_of_le (mem_singleton_self _) (le_inf le_rfl ?_))
  rw [(Γ.layout s).c_source h.pad (Sys.source_mem_sys.1 x.over.source) Γ.on_N]
  exact inf_le_of_right_le (inf_le_atLeast subset_rfl (by simp [sub_mul]; positivity))

theorem colengths_anti (l : ∀ p ∈ L, ∃ q ∈ L', p ≤ q) : B.colengths N A L' ≤ B.colengths N A L := by
  classical
  obtain ⟨T, Γ, o⟩ := exists_sections x (L ∪ L')
  obtain ⟨o, o'⟩ := forall_mem_union.1 o
  refine le_of_tendsto_of_tendsto (Γ.tendsto o') (Γ.tendsto o) (Ultrafilter.of_le _ (Γ.eventually.mono fun s ⟨_, _, _, _⟩ => ?_))
  dsimp only [Sections.corank]
  grw [show Γ.sum s L ≤ Γ.sum s L' from Finset.sup_le fun p m => let ⟨q, m, l⟩ := l p m; le_sup_of_le m (Γ.words_mono l.1 l.2 s)]

theorem colength_anti (l : I ≤ J) (e : ε ≤ ε') : B.colength N A J ε' ≤ B.colength N A I ε := colengths_anti x (by simp [l, e])

theorem colengths_super {M M' : Finset (B.κ.Sub Unit × ℝ)} (l : M ⊆ L) (l' : M ⊆ L') (u : ∀ p ∈ M', p ∈ L ∨ p ∈ L') :
    B.colengths N A L + B.colengths N A L' ≤ B.colengths N A M + B.colengths N A M' := by
  classical
  obtain ⟨T, Γ, o⟩ := exists_sections x (L ∪ L')
  obtain ⟨o, o'⟩ := forall_mem_union.1 o
  refine le_of_tendsto_of_tendsto ((Γ.tendsto o).add (Γ.tendsto o')) ((Γ.tendsto fun p m => o p (l m)).add (Γ.tendsto fun p m => (u p m).elim (o p) (o' p)))
    (Ultrafilter.of_le _ (Γ.eventually.mono fun s ⟨_, _, _, m⟩ => ?_))
  simp only [Sections.corank, ← add_div]
  gcongr ?_ / _ / _
  have e (L) : exc (B.c (Γ.source s)) (Γ.sum s L ⊔ B.c (Γ.relations s)) = rk (B.c (Γ.source s)) - rk (Γ.sum s L ⊔ B.c (Γ.relations s)) := by
    rw [exc]; congr 2; exact sup_eq_left.2 (sup_le (Finset.sup_le fun _ _ => inf_le_left) (B.c.mono m.mem m.source m.le))
  have : Γ.sum s M ≤ Γ.sum s L := sup_mono l
  have : Γ.sum s M ≤ Γ.sum s L' := sup_mono l'
  have : Γ.sum s M' ≤ Γ.sum s L ⊔ Γ.sum s L' := (sup_mono (by grind)).trans sup_union.le
  simp only [e]; generalize B.c (Γ.relations s) = R
  linarith [rk_sup_add_inf (Γ.sum s L ⊔ R) (Γ.sum s L' ⊔ R), rk_mono (show Γ.sum s M ⊔ R ≤ (Γ.sum s L ⊔ R) ⊓ (Γ.sum s L' ⊔ R) by order),
    rk_mono (show Γ.sum s M' ⊔ R ≤ Γ.sum s L ⊔ R ⊔ (Γ.sum s L' ⊔ R) by order)]

theorem colengths_absorb [DecidableEq (B.κ.Sub Unit × ℝ)] (W : Whole V) (p : 0 < θ) (d0 : 0 ≤ d) (e : ε' < ε) (k : K ≤ B.c N) (i : I ≤ B.c N)
    (hi : ∀ w : B.Arc, w.potential θ N A I ≤ w.potential θ N A (I ⊔ K) + d) (m : (I, ε) ∈ L) :
    B.colengths N A L ≤ B.colengths N A (insert (K, ε') L) + d / (ε - ε') * (V.cls (sys N A) ⬝ V.cls (sys N A)) := by
  obtain ⟨T, Γ, o⟩ := exists_sections x (insert (K, ε') L)
  have oi := o _ (mem_insert_of_mem m)
  refine Γ.colengths_le_add o fun c l => ?_
  filter_upwards [Γ.excess_words_le W oi (Class.sup _ oi (o _ (mem_insert_self ..))) le_sup_left (sup_le i k) p d0 e hi l, Γ.eventually] with s h ⟨_, _, _, _⟩
  grw [← h, Γ.words_mono (le_sup_right (a := I) (b := K)) le_rfl, show Γ.words s I ε ≤ Γ.sum s L from le_sup_of_le m le_rfl]

theorem colength_le_of_potential (W : Whole V) (p : 0 < θ) (_ : 0 ≤ ε') (d0 : 0 ≤ d) (e : ε' < ε) (k : K ≤ B.c N) (i : I ≤ B.c N)
    (hi : ∀ w : B.Arc, w.potential θ N A I ≤ w.potential θ N A (I ⊔ K) + d) :
    B.colength N A I ε ≤ B.colength N A K ε' + d / (ε - ε') * (V.cls (sys N A) ⬝ V.cls (sys N A)) := by
  classical exact (colengths_absorb x W p d0 e k i hi (mem_singleton_self _)).trans (add_le_add (colengths_anti x (by simp)) le_rfl)

theorem le_colength {Λ : ℝ} (c : T.Countable) (n : On T N) (a : On T A) (i : On T I)
    (h : ∀ Z, V.Finite Z → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ᶠ p in V.pads (η * m), ∀ (l : Layout (p.1 * Z) T) R, V.const R → R ≤ l.source m N →
      p.2 * m ^ 2 * (μ * exc (l.source m N) (l.kernel m A) - Λ * exc R (l.kernel m A)) ≤
        exc (B.c (l.source m N)) (l.words m B N I ⌈(1 - ε) * m⌉₊ ⊔ B.c R)) : μ ≤ B.colength N A I ε := by
  have Γ := Sections.of x c n a
  refine le_of_tendsto_of_tendsto (by simpa using ((Γ.tendsto_share.mono_left (Ultrafilter.of_le _)).const_mul Λ).const_sub μ) (Γ.tendsto (by simpa))
    (Ultrafilter.of_le _ (Γ.eventually.mp (eventually_of_forall_finite fun Z z => (h Z z).mono fun η h => Nat.hyperfilter_le_atTop (h.mono fun m h => h.mono ?_))))
  rintro p h ⟨u, r, _, m⟩
  simp only [Sections.corank, Sections.sum, sup_singleton, le_div_iff₀ u, le_div_iff₀ r]
  refine le_of_eq_of_le ?_ (h _ _ m.mem m.le)
  simp only [Stage.unit]; field_simp

theorem colength_le_colength {I' : B'.κ.Sub Unit} (c : T.Countable) (n : On T N) (a : On T A) (i : On T I) (i' : On T I')
    (h : ∀ P (l : Layout P T) m j R, V.const l.N → V.const R → R ≤ l.source m N →
      exc (B'.c (l.source m N)) (l.words m B' N I' j ⊔ B'.c R) ≤ exc (B.c (l.source m N)) (l.words m B N I j ⊔ B.c R)) :
    B'.colength N A I' ε ≤ B.colength N A I ε := by
  have Γ := Sections.of x c n a
  refine le_of_tendsto_of_tendsto (Γ.tendsto (by simpa)) (Γ.tendsto (by simpa)) (Ultrafilter.of_le _ (Γ.eventually.mono fun s ⟨_, _, p, m⟩ => ?_))
  simp only [Sections.corank, Sections.sum, sup_singleton]
  gcongr ?_ / _ / _
  exact h _ _ _ _ _ p m.mem m.le

end SteinbergRankThree.Gauss.Fibre
