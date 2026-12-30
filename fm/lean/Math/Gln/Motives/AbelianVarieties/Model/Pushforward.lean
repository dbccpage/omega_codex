import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingPartitions
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology

namespace Average
variable {α β : Type*} [Zero α] [Zero β] {f : AlgebraicPrime → α} {g : AlgebraicPrime → β}

theorem simple_pair (hf : AlgebraicPrime.Simple f) (hg : AlgebraicPrime.Simple g) : AlgebraicPrime.Simple fun u => (f u, g u) := by
  obtain ⟨S, hS⟩ := hf.supp
  obtain ⟨T, hT⟩ := hg.supp
  refine ⟨hf.loc.map₂ hg.loc _, S ∪ T, fun u h => ?_⟩
  rw [Finset.notMem_union] at h
  exact Prod.ext (hS u h.1) (hT u h.2)

theorem simple_zero {α : Type*} [Zero α] : AlgebraicPrime.Simple fun _ => (0 : α) :=
  ⟨AlgebraicPrime.locConst_const _, ∅, fun _ _ => rfl⟩

end Average

namespace Model

section Push
variable {L M N : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N] {f : GaussianFoundations.Flag.Map L M} {g : GaussianFoundations.Flag.Map M N}

theorem flagMap_apply (h : GaussianFoundations.Flag.Map.IsSpec f) (x : GaussianFoundations.Flag L) (t : ℝ) : (GaussianFoundations.Flag.map x f) t = f (x t) := GaussianFoundations.Flag.map_apply x _ t

theorem isometry_embed (h : GaussianFoundations.Flag.Map.IsEmb f) : Isometry f := .of_dist_eq fun X Y => by
  rw [GaussianFoundations.dist_eq_excess_add_excess, GaussianFoundations.dist_eq_excess_add_excess, h.excess_map₃, h.excess_map₃]

theorem exists_flagMap_eq (h : GaussianFoundations.Flag.Map.IsEmb f) {x : GaussianFoundations.Flag M} (k : ∀ t, x t ∈ Set.range f) : ∃ y, GaussianFoundations.Flag.map y f = x := by
  choose y hy using k
  exact ⟨⟨y, fun s t l => h.le_iff.1 (by rw [hy, hy]; exact x.antitone l), x.law, inferInstance, x.law_univ.trans h.rk_top,
    fun t => by rw [x.law_Ici, ← hy, h.rk_eq], x.memLp⟩, GaussianFoundations.Flag.ext hy⟩

def _root_.CompleteSublattice.ofClosed (S : Set L) (bot : ⊥ ∈ S) (top : ⊤ ∈ S) (sup : ∀ X Y, X ∈ S → Y ∈ S → X ⊔ Y ∈ S)
    (inf : ∀ X Y, X ∈ S → Y ∈ S → X ⊓ Y ∈ S) (c : IsClosed S) : CompleteSublattice L := .mk' S
  (fun s l => by
    have e : GaussianFoundations.Flag.lub (fun X : s => X.1) = sSup s :=
      (GaussianFoundations.Flag.lub_le fun X => le_sSup X.2).antisymm (sSup_le fun X m => GaussianFoundations.Flag.le_lub (fun X : s => X.1) ⟨X, m⟩)
    exact e ▸ GaussianFoundations.Flag.IsLat.lub (P := (· ∈ S)) ⟨bot, top, inf _ _, sup _ _⟩ c fun X => l X.2)
  fun s l => by
    have e : GaussianFoundations.Flag.glb (fun X : s => X.1) = sInf s :=
      (le_sInf fun X m => GaussianFoundations.Flag.glb_le (fun X : s => X.1) ⟨X, m⟩).antisymm (GaussianFoundations.Flag.le_glb fun X => sInf_le X.2)
    exact e ▸ GaussianFoundations.Flag.IsLat.glb (P := (· ∈ S)) ⟨bot, top, inf _ _, sup _ _⟩ c fun X => l X.2

variable (D : CompleteSublattice L)

theorem _root_.CompleteSublattice.isClosed : IsClosed (D : Set L) := by
  refine isClosed_of_closure_subset fun X m => ?_
  have up (ε : ℝ) (h : 0 < ε) : ∃ U ∈ D, X ≤ U ∧ GaussianFoundations.exc U X ≤ ε := by
    choose Y mem near using fun n : ℕ => Metric.mem_closure_iff.1 m (ε / 2 / 2 ^ n) (by positivity)
    have s := hasSum_geometric_two' ε
    refine ⟨⨆ n, Y n, D.sSupClosed (Set.range_subset_iff.2 mem), FiniteCoverTheory.Flags.le_of_exc_nonpos (ge_of_tendsto' s.summable.tendsto_atTop_zero fun n => ?_),
      gap_iSup_le Y X s fun n => ?_⟩
    · exact ((FiniteCoverTheory.Flags.excess_anti_right X (le_iSup Y n)).trans (GaussianFoundations.excess_le_dist₂ _ _)).trans (near n).le
    · exact (GaussianFoundations.excess_le_dist₂ _ _).trans ((_root_.dist_comm _ _).trans_le (near n).le)
  have e : sInf {U | U ∈ D ∧ X ≤ U} = X := by
    refine (FiniteCoverTheory.Flags.le_of_exc_nonpos (le_of_forall_pos_le_add fun ε h => ?_)).antisymm (le_sInf fun _ h => h.2)
    obtain ⟨U, a, b, c⟩ := up ε h
    exact ((FiniteCoverTheory.Flags.excess_mono_left (sInf_le (s := {U | U ∈ D ∧ X ≤ U}) (a := U) (And.intro a b)) X).trans c).trans_eq (zero_add _).symm
  exact e ▸ D.sInfClosed fun _ h => h.1

@[instance_reducible] def rankSub : GaussianFoundations.RankLattice D where
  rk X := GaussianFoundations.rk X.1
  rk_bot := GaussianFoundations.rk_bot
  rk_sup_add_inf X Y := GaussianFoundations.rk_sup_add_inf X.1 Y.1
  rk_strictMono _ _ h := GaussianFoundations.rk_strictMono h

theorem metric_sub : @GaussianFoundations.RankLattice.metric D _ _ (rankSub D) = Subtype.metricSpace := MetricSpace.ext rfl

instance instRankLatticeSubtypeMemCompleteSublattice : GaussianFoundations.RankLattice D := rankSub D
instance instCompleteSpaceSubtypeMemCompleteSublattice : @CompleteSpace D (@GaussianFoundations.RankLattice.metric D _ _ (rankSub D)).toUniformSpace := by rw [metric_sub]; exact D.isClosed.completeSpace_coe

def valMap : GaussianFoundations.Flag.Map D L := .ofRk Subtype.val (fun _ _ h => h) rfl fun _ => rfl

@[simp] theorem valMap_apply (X : D) : valMap D X = X.1 := rfl

theorem embed_val : (valMap D).IsEmb := ⟨⟨fun _ => rfl⟩, fun _ _ => rfl⟩

def down : GaussianFoundations.Flag L → GaussianFoundations.Flag D := Function.invFun (GaussianFoundations.Flag.map · (valMap D))

theorem up_down {x : GaussianFoundations.Flag L} (h : ∀ t, x t ∈ D) : GaussianFoundations.Flag.map (down D x) (valMap D) = x :=
  Function.invFun_eq (exists_flagMap_eq (embed_val D) fun t => ⟨⟨_, h t⟩, rfl⟩)

theorem ev_mem {ι : Type} [Fintype ι] {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ] {ev : Set (ι → ℝ) → L}
    (hl : ∀ A, MeasurableSet A → GaussianFoundations.rk (ev A) = μ.real A)
    (hh : ∀ A B, MeasurableSet A → MeasurableSet B → ev (A ∪ B) = ev A ⊔ ev B ∧ ev (A ∩ B) = ev A ⊓ ev B)
    (h : ∀ c t, ev {g | t ≤ c ⬝ᵥ g} ∈ D) {A} (m : MeasurableSet A) : ev A ∈ D := by
  classical
  let P (A) := MeasurableSet A ∧ ev A ∈ D
  have d {A B} (a : MeasurableSet A) (b : MeasurableSet B) (l : A ⊆ B) : dist (ev A) (ev B) = μ.real B - μ.real A := by
    rw [GaussianFoundations.dist_of_le (by rw [← inf_eq_left, ← (hh A B a b).2, Set.inter_eq_left.2 l]), hl A a, hl B b]
  have un {A : ℕ → Set (ι → ℝ)} (a : ∀ n, P (A n)) : P (⋃ n, A n) := by
    have m := MeasurableSet.iUnion fun n => (a n).1
    have b (n) : P (Set.accumulate A n) := by
      induction n with
      | zero => simpa using a 0
      | succ n ih => rw [Set.accumulate_succ]; exact ⟨ih.1.union (a _).1, (hh _ _ ih.1 (a _).1).1 ▸ D.sup_mem ih.2 (a _).2⟩
    refine ⟨m, D.isClosed.mem_of_tendsto (b := atTop) (tendsto_iff_dist_tendsto_zero.2 ?_) (.of_forall fun n => (b n).2)⟩
    simp only [d (b _).1 m (Set.accumulate_subset_iUnion _)]
    rw [← sub_self (μ.real (⋃ n, A n))]
    exact ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate).const_sub _
  have int {A : ℕ → Set (ι → ℝ)} (a : ∀ n, P (A n)) : P (⋂ n, A n) := by
    have m := MeasurableSet.iInter fun n => (a n).1
    have b (n) : P (Set.dissipate A n) := by
      induction n with
      | zero => simpa using a 0
      | succ n ih => rw [Set.dissipate_succ]; exact ⟨ih.1.inter (a _).1, (hh _ _ ih.1 (a _).1).2 ▸ D.inf_mem ih.2 (a _).2⟩
    refine ⟨m, D.isClosed.mem_of_tendsto (b := atTop) (tendsto_iff_dist_tendsto_zero.2 ?_) (.of_forall fun n => (b n).2)⟩
    simp only [dist_comm _ (ev (⋂ n, A n)), d m (b _).1 (Set.iInter_subset_dissipate _)]
    rw [← sub_self (μ.real (⋂ n, A n))]
    exact ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_le (fun n => (a n).1.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩)).sub_const _
  have half (c t) : P {g | t ≤ c ⬝ᵥ g} := ⟨measurableSet_le measurable_const (by unfold dotProduct; fun_prop), h c t⟩
  suffices MeasurableSpace.pi ≤ (⟨fun A => P A ∧ P Aᶜ, ⟨by simpa [not_le.2 zero_lt_one] using half 0 1, by simpa using half 0 0⟩,
      fun A h => ⟨h.2, by simpa using h.1⟩, fun A h => ⟨un fun n => (h n).1, Set.compl_iUnion A ▸ int fun n => (h n).2⟩⟩ :
      MeasurableSpace (ι → ℝ)) from (this A m).1.2
  refine iSup_le fun k => Measurable.comap_le (@measurable_of_Ici _ _ _ _ _ (_) _ _ _ _ fun t => ⟨?_, ?_⟩)
  · convert half (Pi.single k 1) t
    ext g; simp
  · convert un fun n => half (-Pi.single k 1) (1 / (n + 1) - t)
    ext g
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le, Set.mem_iUnion, Set.mem_ofPred_eq, neg_dotProduct,
      single_dotProduct, one_mul]
    exact ⟨fun h => (exists_nat_one_div_lt (sub_pos.2 h)).imp fun n h => by linarith,
      fun ⟨n, h⟩ => by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]⟩

end Push

section

variable {Ω Ω' ι ι' : Type}

theorem isChart_iff {q : ι → Setoid Ω} :
    IsChart q ↔ (∀ x y, (∀ k, q k x y) → x = y) ∧ ∀ f : ι → Ω, ∃ x, ∀ k, q k x (f k) := by
  refine and_congr (by simp [Function.Injective, funext_iff, Quotient.eq]) ⟨fun h f => ?_, fun h f => ?_⟩
  · simpa [funext_iff, Quotient.eq] using h fun k => Quotient.mk _ (f k)
  · exact (h fun k => (f k).out).imp fun x h => funext fun k => (Quotient.sound (h k)).trans (Quotient.out_eq _)

theorem isChart_unit : IsChart fun _ : Unit => (⊥ : Setoid Ω) :=
  isChart_iff.2 ⟨fun _ _ h => h (), fun f => ⟨f (), fun _ => rfl⟩⟩

theorem isChart_comap {q : ι → Setoid Ω} (h : IsChart q) (e : Ω ≃ Ω') : IsChart fun k => (q k).comap e.symm := by
  rw [isChart_iff] at h ⊢
  exact ⟨fun x y k => e.symm.injective (h.1 _ _ k), fun f => (h.2 (e.symm ∘ f)).elim fun x h =>
    ⟨e x, by simpa [Setoid.comap_rel] using h⟩⟩

theorem isChart_sum {q : ι → Setoid Ω} {q' : ι' → Setoid Ω'} (h : IsChart q) (h' : IsChart q') :
    IsChart (Sum.elim (fun k => (q k).comap Prod.fst) fun k => (q' k).comap Prod.snd) := by
  rw [isChart_iff] at h h' ⊢
  refine ⟨fun x y k => Prod.ext (h.1 _ _ fun i => k (.inl i)) (h'.1 _ _ fun i => k (.inr i)), fun f => ?_⟩
  obtain ⟨x, a⟩ := h.2 fun k => (f (.inl k)).1
  obtain ⟨y, b⟩ := h'.2 fun k => (f (.inr k)).2
  exact ⟨(x, y), Sum.rec a b⟩


end

section Push
variable {L M : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] {f : GaussianFoundations.Flag.Map L M} (h : GaussianFoundations.Flag.Map.IsEmb f)
include h

theorem grD1_flagMap (n : ℕ) (A : ℕ → L) (x y : GaussianFoundations.Flag L) : gradedFlagDist n (fun k => f (A k)) (GaussianFoundations.Flag.map x f) (GaussianFoundations.Flag.map y f) = gradedFlagDist n A x y := by
  have (X Y : L) : grDist n (fun k => f (A k)) (f X) (f Y) = grDist n A X Y := by
    simp only [grDist, ← h.inf, ← h.sup, GaussianFoundations.dist_eq_excess_add_excess, h.excess_map₃]
  simp only [gradedFlagDist, flagMap_apply h.toIsSpec]
  exact congrArg _ (funext fun t => this _ _)

theorem sup_embed (s : Finset ℕ) (P : ℕ → L) : f (s.sup P) = s.sup fun k => f (P k) :=
  Finset.apply_sup_eq_sup_comp f h.sup f.bot

end Push

section
variable {α β γ : Type*} [Zero α] [Zero β] [Zero γ] {f : AlgebraicPrime → α} {g : AlgebraicPrime → β}

theorem simple_map (h : AlgebraicPrime.Simple f) (φ : α → β) (z : φ 0 = 0) : AlgebraicPrime.Simple fun v => φ (f v) :=
  ⟨h.loc.map φ, h.supp.imp fun _ h v n => by rw [h v n, z]⟩

theorem simple_map₂ (h : AlgebraicPrime.Simple f) (k : AlgebraicPrime.Simple g) (φ : α → β → γ) (z : φ 0 0 = 0) : AlgebraicPrime.Simple fun v => φ (f v) (g v) :=
  simple_map (Average.simple_pair h k) (Function.uncurry φ) z

theorem simple_flagMap {L M : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] {f : GaussianFoundations.Flag.Map L M} (h : GaussianFoundations.Flag.Map.IsEmb f) {C : AlgebraicPrime → GaussianFoundations.Flag L} (k : AlgebraicPrime.Simple C) :
    AlgebraicPrime.Simple fun v => GaussianFoundations.Flag.map (C v) f := simple_map k (GaussianFoundations.Flag.map · f) (GaussianFoundations.Flag.map_zero f)

end

theorem chart_zero (S : System) {Ω ι : Type} [Finite Ω] [Nonempty Ω] [Fintype ι] {q : ι → Setoid Ω} (h : IsChart q) :
    S.chart q 0 = 0 := GaussianFoundations.Flag.ext fun t => by
  obtain ⟨ev, l, -, c⟩ := S.events h
  rw [c, GaussianFoundations.Flag.zero_apply]
  split_ifs with h
  · exact (len_eq_total (L := S.L Ω)).1 (by simp [h, l _ .univ, gauss, S.total_eq])
  · exact (GaussianFoundations.rk_eq_zero (α := S.L Ω)).1 (by simp [h, l _ .empty])

end Model
end ShtukaTheory
