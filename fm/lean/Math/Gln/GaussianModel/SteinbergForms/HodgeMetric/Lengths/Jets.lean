import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FamilyValue

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub HodgeMetricFramesVote
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ι κ : Type} [Finite ι] [Finite κ] {U : Set Site} {ε : ℝ}
  {A B : Y.Pt → K.Sub ι} {X Z : K.Sub ι} {g : Matrix κ ι (Y.Pt → Bop K)} (E : Filling.Divisor n)
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false

theorem exists_support (m : ∀ k i, g k i ∈ all Y Y.sites) : ∃ U, U.Countable ∧ Disjoint Y.sites U ∧ ∀ y, (On U).HasMap (ev g y) :=
  have ⟨S, c, o⟩ := Y.exists_sites fun p : κ × ι => (m p.1 p.2).1
  ⟨S \ Y.sites, c.mono Set.sdiff_subset, Set.disjoint_sdiff_right, fun y => on_ev.2 fun k i => (o (k, i) y).inter ((m k i).2 y)⟩

theorem approx_formula (Φ : Formula Y U ι) {𝓕} : Approx Y 𝓕 Φ.sub := by
  obtain ⟨D, f, h⟩ := Φ.exists_weight; exact (Approx.range h).preimage f

theorem Reads.exists_range (r : Reads Y A X) (p : 0 < ε) :
    ∃ (κ : Type) (_ : Finite κ) (g : Matrix ι κ _), (∀ i k, g i k ∈ all Y Y.sites) ∧ dist (gaussValueMap Y g).range X ≤ ε := by
  obtain ⟨Φ, l⟩ := r _ (half_pos p)
  obtain ⟨U, u, d, f⟩ := exists_support Φ.f_mem
  obtain ⟨V, v, e, h⟩ := exists_support Φ.h_mem
  obtain ⟨κ, _, g, m, k⟩ := Lengths.exists_range (approx_formula Φ) (u.union v) (d.union_right e)
    (fun y => Class.HasMap.preimage (On.inl (f y)) (On.inr ((h y).image (Class.top _)))) (half_pos p)
  refine ⟨κ, ‹_›, g, m, ?_⟩
  grw [(Reads.top.image m).dist_eq r, Y.gauss.mean.mono fun y => dist_triangle (ev g y).range (Φ.sub y) (A y), Weight.map_add]
  linarith [dist_nonneg (x := solve Φ) (y := X)]

theorem exists_complement (a : Approx Y {Y.gauss.mean} A) {k : ℕ} (h : ∀ y, k ≤ exc ⊤ (A y)) (p : 0 < ε) :
    ∃ C, rk C ≤ k ∧ k - ε ≤ Y.gauss.mean fun y => exc C (A y) := by
  induction k generalizing ε with
  | zero => exact ⟨⊥, by simp [rk_bot], by simp [excess_eq_zero₂.2 bot_le, p.le]⟩
  | succ k ih =>
    push_cast at *
    obtain ⟨C, l, big⟩ := ih (fun y => by linarith [h y]) (half_pos p)
    obtain ⟨-, g, -, small⟩ := (a.sup (.const' C)).general (Set.mem_singleton _) (half_pos p)
    have room y : 1 ≤ exc ⊤ (A y ⊔ C) := by have := h y; rw [excess_of_ge₂ le_top] at this ⊢; linarith [rk_sup_le (A y) C]
    have e y : exc (C ⊔ g.range) (A y) = exc C (A y) + exc g.range (A y ⊔ C) := by rw [exc, exc, exc, sup_comm (A y) C, sup_comm C g.range, sup_assoc]; ring
    simp [room, Lin.Map.rk_preimage] at small
    exact ⟨C ⊔ g.range, by grw [rk_sup_le, l, g.rk_image_le]; simp, by simp only [e, Weight.map_add]; linarith⟩

theorem image_jets_le (m : ∀ k i, g k i ∈ all Y Y.sites) (X) : ((gaussValueMap Y g).left _).image (X.tens (Y.gauss.jets E)) ≤ ((gaussValueMap Y g).image X).tens (Y.gauss.jets E) :=
  Lin.Map.image_le_iff.2 fun x h => Lin.Map.mem_preimage.2 <| mem_tens.2 ⟨fun j => Lin.Map.mem_image.2 ⟨_, (mem_tens.1 h).1 j, by simp⟩, fun k => by
    convert sum_mem (t := .univ) fun i _ => (FilledFibreForms.Rep.jets Y.gauss E).stable ⟨g k i, m k i⟩ (Lin.Map.mem_image.2 ⟨_, (mem_tens.1 h).2 i, rfl⟩)
    simp [gaussValueMap_apply, Reduction.ValuationRanks.Valuations.diag_apply]⟩

theorem rk_image_tens {μ : Type} [Finite μ] (f : K.Map ι κ) (X) (J : K.Sub μ) : rk ((X ⊓ f.ker).tens J) + rk ((f.left μ).image (X.tens J)) = rk (X.tens J) := by
  convert (f.left μ).rk_exact (X.tens J)
  ext; simp [forall_and, funext_iff, and_right_comm, forall_comm (α := κ)]

theorem rk_range_tens (m : ∀ k i, g k i ∈ all Y Y.sites) : rk ((gaussValueMap Y g).range.tens (Y.gauss.jets E)) = rk (Y.frame E) * rk (gaussValueMap Y g).range := by
  have image : rk (((gaussValueMap Y g).left _).image (tens ⊤ (Y.gauss.jets E))) = rk (Y.frame E) * rk (gaussValueMap Y g).range := by
    have := (FilledFibreForms.Exact.matrix (v := Y.gauss) (E := E) fun k i => ⟨g k i, m k i⟩).2.eq (by simp only [FilledFibreForms.rk_columns_top]; fun_prop)
    simp only [FilledFibreForms.rk_columns_top] at this
    simp only [rk_range_gaussValueMap m, ← toMap_eq]
    refine .trans ?_ this
    rw [FilledFibreForms.columns, span_act, gaussValueMap, ← toMap_eq]; congr 2; ext; simp
  refine le_antisymm (le_of_forall_pos_le_add fun ε p => ?_) (image.ge.trans (rk_mono (image_jets_le E m _)))
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt p (rk (Y.frame E) + Y.dim E)
  obtain ⟨D, -, f⟩ := Y.exists_divisor fun p : κ × ι => (m p.1 p.2).1
  replace f k i := f (k, i)
  obtain ⟨C, l, big⟩ := exists_complement (A := fun y => (ev g y).range.prod (ev g y).ker) (k := Nat.card κ)
    (((Approx.range f).comap _).inf (((Approx.const' ⊥).preimage f).comap _)) (fun y => by
      rw [excess_of_ge₂ le_top, rk_prod, add_comm, Lin.Map.rk_ker_add_range, rk_top, Nat.card_sum]; simp) p
  obtain ⟨U, u, d, on⟩ := exists_support m
  obtain ⟨V, v, o⟩ := exists_on C
  obtain ⟨s, fix, d⟩ := exists_perm_disjoint u v Y.countable d
  replace o := On.compl (On.image o s) d
  simp only [← (perm s).excess_hom_eq C, On.fixed (Class.prod _ ((on _).image (Class.top _)) ((on _).preimage (Class.bot _))) fix] at big
  rw [← (perm s).rk_eq] at l
  generalize perm s C = C at o big l
  have r := (Reads.const o).excess_eq_gauss_mean ((Reads.top.image m).prod (Reads.top.pull .bot m))
  have k := rk_image_tens (gaussValueMap Y g) ⊤ (Y.gauss.jets E)
  simp only [top_inf_eq] at r k
  rw [← r, excess_eq_rank_sub_rank_inf₂] at big
  have i := On.indep_compl (FilledFibreForms.Rep.jets Y.gauss E).on_space o
  have size := Y.gauss.rk_jets E
  generalize gaussValueMap Y g = f at *
  dsimp only at i
  generalize Y.gauss.jets E = J at *
  have sum : rk ((f.range.prod f.ker).tens J) = rk (f.range.tens J) + rk (f.ker.tens J) := by
    rw [← rk_prod, ← rk_reindex (Equiv.sumProdDistrib ..)]; congr 1; ext; simp [forall_and]; tauto
  have a := RankLattice.rk_sup_add_inf (C.tens J) ((f.range.prod f.ker).tens J)
  have b := rk_mono (show C.tens J ⊔ (f.range.prod f.ker).tens J ≤ J.right _ from sup_le inf_le_right inf_le_right)
  have c := rk_mono (show (C ⊓ f.range.prod f.ker).tens J ≤ _ from inf_le_left)
  rw [tens_inf_tens, inf_idem, sum, rk_tens i.symm] at a
  rw [rk_tens .top_left, image] at k
  simp only [rk_right, rk_left, rk_top, size, Nat.card_sum, Nat.cast_add, Nat.card_fin] at a b c k
  have := rk_nonneg (Y.frame E)
  linear_combination b + c - a - k + small.le + (rk (Y.frame E) + Y.dim E) * big + (Y.dim E : ℝ) * l + rk (Y.frame E) * rk_nonneg (C ⊓ f.range.prod f.ker)

namespace Reads

variable (a : Reads Y A X) (b : Reads Y B Z)
include a

theorem rk_jets : rk (X.tens (Y.gauss.jets E)) = rk (Y.frame E) * rk X := by
  refine (isClosed_eq (f := fun X : K.Sub ι => rk (X.tens _)) (g := (_ * rk ·)) (by fun_prop) (by fun_prop)).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨κ, _, g, m, l⟩ := a.exists_range (half_pos p)
  exact ⟨_, rk_range_tens E m, by rw [dist_comm]; linarith⟩

theorem image_jets (m : ∀ k i, g k i ∈ all Y Y.sites) : ((gaussValueMap Y g).left _).image (X.tens (Y.gauss.jets E)) = ((gaussValueMap Y g).image X).tens (Y.gauss.jets E) :=
  eq_of_le_of_rk_le (image_jets_le E m X) (by
    have := rk_image_tens (gaussValueMap Y g) X (Y.gauss.jets E)
    rw [a.rk_jets, (a.pull .bot m).rk_jets, ← (gaussValueMap Y g).rk_exact X] at this
    rw [(a.image m).rk_jets]; linarith)

theorem map_jets (f : Mat ι κ) : ((Lin.Map.ofMat f).left _).image (X.tens (Y.gauss.jets E)) = (X.map f).tens (Y.gauss.jets E) := by
  obtain ⟨g, m, -, e⟩ := exists_mat (Y := Y) f; simpa only [e, Lin.Map.image_ofMat] using a.image_jets E m

include b

theorem excess_tensor_jets : exc (X.tens (Y.gauss.jets E)) (Z.tens (Y.gauss.jets E)) = rk (Y.frame E) * exc X Z := by
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, tens_inf_tens, inf_idem, a.rk_jets, (a.inf b).rk_jets, mul_sub]

theorem sup_jets : X.tens (Y.gauss.jets E) ⊔ Z.tens (Y.gauss.jets E) = (X ⊔ Z).tens (Y.gauss.jets E) :=
  eq_of_le_of_rk_le (sup_le (by gcongr; simp) (by gcongr; simp)) (by
    have := a.excess_tensor_jets E b
    rw [exc, exc, b.rk_jets] at this
    rw [(a.sup b).rk_jets]; linarith)

end SteinbergForms.Cover.Lengths.Reads
