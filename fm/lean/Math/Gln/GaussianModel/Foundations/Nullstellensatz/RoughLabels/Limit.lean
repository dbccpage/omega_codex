import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.Basic

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Set Filter Topology Metric MeasureTheory

variable {I : Type} {𝒰 : Ultrafilter I} {K K' : I → Lin} [∀ i, Sited (K i)] [∀ i, Sited (K' i)] {L Ω Ω' : Lin} [Sited Ω] [Sited Ω']
  {T U : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
  {Λ : SitedUltraproduct 𝒰 K Ω} {Λ' : SitedUltraproduct 𝒰 K' Ω'} {v v' : ∀ i, Set T → (K i).Sub Unit} {u u' : Label Ω T} {V : Set T} {ε δ : ℝ} {S : Set Site}

set_option linter.unusedSectionVars false

namespace SitedUltraproduct

theorem unions (s : ∀ V, Families.supported K (v · V)) (h : ∀ i, Unions (v i)) : Unions fun V => Λ.lim (v · V) :=
  fun V V' m m' => by simpa only [h _ m m'] using Λ.lim_sup (s V) (s V')

theorem lim_eq_top {X : ∀ i, (K i).Sub Unit} (s : Families.supported K X) (h : ∀ δ > 0, ∀ᶠ i in 𝒰, 1 - δ ≤ rk (X i)) : Λ.lim X = ⊤ :=
  eq_of_le_of_rk_le le_top (le_of_forall_sub_le fun δ p => by simpa using ge_of_tendsto (Λ.tendsto_rk s) (h δ p))

theorem eventually_within [CompactSpace T] (s : ∀ V, Families.supported K (v · V)) (s' : ∀ V, Families.supported K (v' · V))
    (a : ∀ i, Unions (v i)) (a' : ∀ i, Unions (v' i)) (k : Within δ (fun V => Λ.lim (v · V)) fun V => Λ.lim (v' · V)) (l : δ < ε) :
    ∀ᶠ i in 𝒰, Within ε (v i) (v' i) := by
  obtain ⟨η, p, rfl⟩ : ∃ η > 0, δ + (η + η) = ε := ⟨(ε - δ) / 2, by linarith, by ring⟩
  obtain ⟨F, -, f, net⟩ := finite_cover_balls_of_compact (isCompact_univ (X := T)) p
  have key {v v' : ∀ i, Set T → (K i).Sub Unit} (s : ∀ V, Families.supported K (v · V)) (s' : ∀ V, Families.supported K (v' · V))
      (a : ∀ i, Unions (v i)) (a' : ∀ i, Unions (v' i)) (k : Within δ (fun V => Λ.lim (v · V)) fun V => Λ.lim (v' · V)) :
      ∀ᶠ i in 𝒰, ∀ V, IsClosed V → exc (v i V) (v' i (cthickening (δ + (η + η)) V)) ≤ δ + (η + η) := by
    have e A := (Λ.tendsto_excess₂ (s _) (s' _)).eventually_le_const ((k (cthickening η A) isClosed_cthickening).1.trans_lt l)
    filter_upwards [f.powerset.eventually_all.2 fun A _ => e A] with i e V c
    refine (excess_mono₃ ((a i).mono c.measurableSet isClosed_cthickening.measurableSet fun t m => ?_)
      ((a' i).mono isClosed_cthickening.measurableSet isClosed_cthickening.measurableSet ?_)).trans (e (F ∩ cthickening η V) inter_subset_left)
    · obtain ⟨x, a, b⟩ := mem_iUnion₂.1 (net (mem_univ t))
      exact mem_cthickening_of_dist_le _ x _ _ ⟨a, mem_cthickening_of_dist_le _ t _ _ m (mem_ball'.1 b).le⟩ (mem_ball.1 b).le
    · refine (cthickening_subset_of_subset _ ?_).trans (cthickening_cthickening_subset k.nonneg (by positivity) _)
      exact (cthickening_subset_of_subset _ inter_subset_right).trans (cthickening_cthickening_subset p.le p.le _)
  filter_upwards [key s s' a a' k, key s' s a' a k.symm] with i a b V c using ⟨a V c, b V c⟩

namespace Tends
variable (h : Λ.Tends v u)
include h

theorem agrees : Agrees (fun V => Λ.lim (v · V)) u := ⟨SitedUltraproduct.unions h.supported h.unions, h.top, h.le⟩

theorem cell (m : V ∈ Label.cells u.law) : Λ.lim (v · V) = u V := h.agrees.cell m

theorem eq [DiscreteTopology T] (V) : Λ.lim (v · V) = u V := (h.le (isClosed_discrete V)).antisymm (h.agrees.ge (isOpen_discrete V))

theorem ge (o : IsOpen V) : u V ≤ Λ.lim (v · V) := h.agrees.ge o

theorem ge_cthickening (p : 0 < ε) : u V ≤ Λ.lim (v · (cthickening ε V)) :=
  (u.mono isOpen_thickening.measurableSet (self_subset_thickening p V)).trans ((h.ge isOpen_thickening).trans
    (h.agrees.unions.mono isOpen_thickening.measurableSet isClosed_cthickening.measurableSet (thickening_subset_cthickening ..)))

theorem within_lim (p : 0 < ε) : Within ε (fun V => Λ.lim (v · V)) u := fun V c =>
  ⟨(excess_eq_zero₂.2 ((h.le c).trans (u.mono isClosed_cthickening.measurableSet (self_subset_cthickening V)))).trans_le p.le,
    (excess_eq_zero₂.2 (h.ge_cthickening p)).trans_le p.le⟩

theorem unique (h' : Λ.Tends v u') : u = u' := h.agrees.unique h'.agrees

theorem comap {f : T → U} (c : Continuous f) : Λ.Tends (fun i V => v i (f ⁻¹' V)) (u.map f c.measurable) :=
  ⟨fun _ => h.supported _, fun i => (h.unions i).comap c.measurable, h.top, (h.agrees.map c).le⟩

theorem emb (φ : ∀ i, Emb (K i) (K' i)) (ψ : Emb Ω Ω') (k : ∀ X : ∀ i, (K i).Sub Unit, Families.supported K X →
    Families.supported K' (fun i => φ i (X i)) ∧ ψ (Λ.lim X) = Λ'.lim fun i => φ i (X i)) : Λ'.Tends (fun i V => φ i (v i V)) (u.image ψ) :=
  ⟨fun V => (k _ (h.supported V)).1, fun i => (h.unions i).emb _, by simp [← (k _ (h.supported _)).2, h.top],
    fun c => by simp [← (k _ (h.supported _)).2, h.le c]⟩

theorem fEmb [Λ.Termwise] [Λ'.Termwise] (σ : ∀ i, SitedFieldEmbedding (K i) (K' i)) : Λ'.Tends (fun i V => σ i (v i V)) (u.image (Λ.fEmb Λ' σ).toEmb) :=
  h.emb (fun i => (σ i).toEmb) _ fun _ s => ⟨supported_fEmb σ s, Λ.fEmb_lim Λ' σ s⟩

theorem copy [Λ.Termwise] (g) : Λ.Tends (fun i V => perm g (v i V)) (u.image (perm g)) :=
  h.emb (fun _ => perm g) _ fun _ s => ⟨Families.perm_mem _ g s, (Λ.lim_perm g s).symm⟩

theorem mem {P : Class Ω} (c : P.Closed) (k : ∀ V, P (Λ.lim (v · V))) : u.In P :=
  u.in_of_generators (Label.generate_cells u.law) c fun V m => ⟨h.cell m ▸ k V, h.cell ((Label.isSetAlgebra_cells _).compl_mem m) ▸ k _⟩

theorem «on» [Λ.Termwise] (k : ∀ᶠ i in 𝒰, ∀ V, On S (v i V)) : u.In (On S) :=
  h.mem (On.closed S) fun V => Λ.on_lim (h.supported V) (k.mono fun _ k => k V)

variable (h' : Λ.Tends v' u')
include h'

theorem within (k : ∀ᶠ i in 𝒰, Within δ (v i) (v' i)) (l : δ < ε) : Within ε u u' := fun V _ =>
  have key {v v' u u'} (h : Λ.Tends v u) (h' : Λ.Tends v' u') (k : ∀ᶠ i in 𝒰, Within δ (v i) (v' i)) : exc (u V) (u' (cthickening ε V)) ≤ ε := by
    refine (excess_mono₃ (h.ge_cthickening (sub_pos.2 l)) ((h'.le isClosed_cthickening).trans (u'.mono isClosed_cthickening.measurableSet ?_))).trans
      (le_of_tendsto (Λ.tendsto_excess₂ (h.supported _) (h'.supported _)) (k.mono fun i k => (k _ isClosed_cthickening).1.trans l.le))
    simpa using cthickening_cthickening_subset k.exists.choose_spec.nonneg (sub_pos.2 l).le V
  ⟨key h h' k, key h' h (k.mono fun _ => .symm)⟩

theorem eventually_within [CompactSpace T] (k : Within δ u u') (l : δ < ε) : ∀ᶠ i in 𝒰, Within ε (v i) (v' i) :=
  have p : 0 < (ε - δ) / 3 := by linarith
  SitedUltraproduct.eventually_within h.supported h'.supported h.unions h'.unions
    (((h.within_lim p).trans k h.agrees.unions (unions_label _)).trans (h'.within_lim p).symm h.agrees.unions h'.agrees.unions) (by linarith)

end Tends

theorem Tends.of_approx (s : ∀ V, Families.supported K (v · V)) (a : ∀ i, Unions (v i))
    (h : ∀ ε > 0, ∃ v' u', Λ.Tends v' u' ∧ Within ε u' u ∧ ∀ᶠ i in 𝒰, Within ε (v i) (v' i)) : Λ.Tends v u := by
  refine ⟨s, a, top_unique ?_, fun {V} c => ?_⟩ <;> refine excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_))
  · obtain ⟨v', u', t, -, k⟩ := h ε p
    rw [← t.top]
    exact le_of_tendsto (Λ.tendsto_excess₂ (t.supported _) (s _)) (k.mono fun i k => by
      simpa [univ_subset_iff.1 (self_subset_cthickening _)] using (k univ isClosed_univ).2)
  obtain ⟨η, q, l, d⟩ := exists_cthickening u c (ε := ε / 3) (by positivity)
  obtain ⟨v', u', t, w, k⟩ := h η q
  have x := (excess_mono₃ le_rfl (t.le isClosed_cthickening)).trans
    (le_of_tendsto (Λ.tendsto_excess₂ (s _) (t.supported _)) (k.mono fun i k => (k V c).1))
  have y := (excess_mono₃ le_rfl (u.mono isClosed_cthickening.measurableSet (cthickening_cthickening_subset q.le q.le V))).trans
    (w _ isClosed_cthickening).1
  linarith [(excess_triangle₄ ..).trans (add_le_add x ((excess_triangle₄ ..).trans (add_le_add y ((excess_le_dist₂ ..).trans d))))]

theorem Tends.map {v : ∀ i, Label (K i) T} (h : Λ.Tends (v ·) u) {f : T → U} (c : Continuous f) :
    Λ.Tends (fun i => (v i).map f c.measurable) (u.map f c.measurable) := by
  refine ⟨fun V => ?_, fun _ => unions_label _, by simpa using h.top, fun k => by simpa [k.measurableSet] using h.le (k.preimage c)⟩
  by_cases m : MeasurableSet V
  · simpa [m] using h.supported _
  · simpa only [Label.junk _ m] using Families.bot _

theorem tends_into [Sited L] (Λ : SitedUltraproduct 𝒰 K Ω) [Λ.Termwise] (σ : ∀ i, SitedFieldEmbedding L (K i)) (u : Label L T) :
    Λ.Tends (fun i => u.image (σ i).toEmb) (u.image (Λ.into σ).toEmb) :=
  ⟨fun _ => supported_fEmb σ (Families.supported_const _), fun _ => unions_label _, by simp, fun _ => le_rfl⟩

theorem tends_diagonal [Sited L] (Λ : SitedUltraproduct 𝒰 (fun _ => L) Ω) [Λ.Termwise] (u : Label L T) : Λ.Tends (fun _ => u) (u.image Λ.diagonal.toEmb) :=
  Λ.tends_into (fun _ => .id L) u

theorem Tends.within_diagonal [Sited L] {Λ : SitedUltraproduct 𝒰 (fun _ => L) Ω} [Λ.Termwise] {v} (h : Λ.Tends v u) {e : Set T → L.Sub Unit} (a : Unions e)
    (k : ∀ᶠ i in 𝒰, Within δ e (v i)) (l : δ < ε) : Within ε (fun V => Λ.diagonal (e V)) u := fun V c => by
  have m {r} {V : Set T} := (isClosed_cthickening (δ := r) (E := V)).measurableSet
  refine ⟨(excess_mono₃ le_rfl ((h.le isClosed_cthickening).trans (u.mono m (cthickening_mono l.le V)))).trans
    (le_of_tendsto (Λ.tendsto_excess₂ (Families.supported_const _) (h.supported _)) (k.mono fun i k => (k V c).1.trans l.le)),
    (excess_mono₃ (h.ge_cthickening (sub_pos.2 l)) (Λ.diagonal.mono (a.mono m m ?_))).trans
      (le_of_tendsto (Λ.tendsto_excess₂ (h.supported _) (Families.supported_const _)) (k.mono fun i k => (k _ isClosed_cthickening).2.trans l.le))⟩
  simpa using cthickening_cthickening_subset k.exists.choose_spec.nonneg (sub_pos.2 l).le V

variable [Complete Ω] [CompactSpace T] [CompactSpace U]

variable (Λ) in
theorem exists_tends (v : ∀ i, Label (K i) T) (c : S.Countable) (o : ∀ i, (v i).In (On S)) : ∃ u, Λ.Tends (v ·) u := by
  have s V : Families.supported K (v · V) := ⟨S, c, (o · V)⟩
  obtain ⟨u, h⟩ := Agrees.exists (unions (Λ := Λ) s fun _ => unions_label _) (by simp) fun V m => by
    simp [← Λ.lim_inf (s V) (s Vᶜ), (Label.isCompl _ m).inf_eq_bot]
  exact ⟨u, s, fun _ => unions_label _, h.top, h.le⟩

variable (Λ) in
theorem exists_tends_rough (v : ∀ i, Rough (K i) T) (s : ∀ V, Families.supported K (v · V)) (e : ∀ δ > 0, ∀ᶠ i in 𝒰, (v i).ErrorLe δ) :
    ∃ u, Λ.Tends (v ·) u := by
  obtain ⟨u, h⟩ := Agrees.exists (unions (Λ := Λ) s fun _ => Rough.unions _)
    (lim_eq_top (s _) fun δ p => (e δ p).mono fun i k => (v i).event_univ ▸ k.2) fun V _ => by
      rw [← Λ.lim_inf (s V) (s Vᶜ), ← rk_eq_zero]
      exact (rk_nonneg _).antisymm' (le_of_forall_gt_imp_ge_of_dense fun δ p => le_of_tendsto (Λ.tendsto_rk (Families.inf _ (s V) (s Vᶜ)))
        ((e _ (half_pos p)).mono fun i k => by linarith [k.rk_inf V]))
  exact ⟨u, s, fun _ => Rough.unions _, h.top, h.le⟩

theorem Tends.exists_joint {v' : ∀ i, Set U → (K i).Sub Unit} {u'} (h : Λ.Tends v u) (h' : Λ.Tends v' u') {x : ∀ i, Set (T × U) → (K i).Sub Unit}
    (s : ∀ V, Families.supported K (x · V)) (a : ∀ i, Unions (x i)) (top : Λ.lim (x · univ) = ⊤)
    (l : ∀ i V, IsClosed V → x i (Prod.fst ⁻¹' V) ≤ v i V) (l' : ∀ i V, IsClosed V → x i (Prod.snd ⁻¹' V) ≤ v' i V) :
    ∃ w : Label Ω (T × U), w.map Prod.fst = u ∧ w.map Prod.snd = u' ∧ Λ.Tends x w :=
  (Agrees.exists_joint (SitedUltraproduct.unions s a) top (fun V c => (Λ.lim_mono (s _) (h.supported V) (.of_forall (l · V c))).trans (h.le c))
    fun V c => (Λ.lim_mono (s _) (h'.supported V) (.of_forall (l' · V c))).trans (h'.le c)).imp fun _ k => ⟨k.1, k.2.1, s, a, top, k.2.2.le⟩

theorem Tends.commute [∀ i, Complete (K i)] {v : ∀ i, Label (K i) T} {v' : ∀ i, Label (K i) U} {u'} (h : Λ.Tends (v ·) u) (h' : Λ.Tends (v' ·) u')
    (c : S.Countable) (o : ∀ i, (v i).In (On S)) (o' : ∀ i, (v' i).In (On S)) (k : ∀ i, (v i).Commute (v' i)) : u.Commute u' := by
  choose x a b using fun i => (k i).exists_joint
  obtain ⟨w, t⟩ := Λ.exists_tends x c fun i => Label.in_of_coordinates (On.closed S) (a i ▸ o i) (b i ▸ o' i)
  have p := t.map continuous_fst; have q := t.map continuous_snd
  simp only [a, b] at p q
  rw [h.unique p, h'.unique q]; exact Label.commute_map

theorem Tends.isMul [Group T] [IsTopologicalGroup T] {a b c : ∀ i, Label (K i) T} {A B C} (ha : Λ.Tends (a ·) A) (hb : Λ.Tends (b ·) B)
    (hc : Λ.Tends (c ·) C) (n : S.Countable) (o : ∀ i, (a i).In (On S)) (o' : ∀ i, (b i).In (On S)) (k : ∀ i, (a i).IsMul (b i) (c i)) :
    A.IsMul B C := by
  choose x a b c using k
  obtain ⟨w, t⟩ := Λ.exists_tends x n fun i => Label.in_of_coordinates (On.closed S) (a i ▸ o i) (b i ▸ o' i)
  have p := t.map continuous_fst; have q := t.map continuous_snd; have r := t.map continuous_mul
  simp only [a, b, c] at p q r
  exact ⟨w, p.unique ha, q.unique hb, r.unique hc⟩

end SitedUltraproduct

variable [CompactSpace T]

theorem SitedUltraproduct.Tends.exists_diagonal [Sited L] [Complete L] {Λ : SitedUltraproduct 𝒰 (fun _ => L) Ω} [Λ.Termwise] {v} (h : Λ.Tends v u)
    (k : ∀ ε > 0, ∃ j, ∀ᶠ i in 𝒰, Within ε (v j) (v i)) : ∃ w : Label L T, w.image Λ.diagonal.toEmb = u :=
  Label.exists_image _ fun V => Λ.diagonal.range_apply.1 (in_of_within Λ.diagonal.range.closed (fun _ p =>
    let ⟨j, k⟩ := k _ (half_pos p); ⟨_, fun _ => Λ.diagonal.range_self _, h.within_diagonal (h.unions j) k (half_lt_self p)⟩) V)

theorem exists_label_of_cauchy [Tensor L] [Complete L] (v : ℕ → Label L T) (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ m in atTop, Within ε (v n) (v m)) :
    ∃ u : Label L T, ∀ ε > 0, ∀ᶠ n in atTop, Within ε (v n) u := by
  obtain ⟨Ω, _, _, Λ, _⟩ := exists_fUltra (.of atTop) fun _ : ℕ => L
  choose S c o using fun n => (v n).exists_on
  obtain ⟨u, t⟩ := Λ.exists_tends v (countable_iUnion c) fun n => (o n).subset (subset_iUnion S n)
  obtain ⟨u, rfl⟩ := t.exists_diagonal fun ε p => (h ε p).exists.imp fun _ k => Ultrafilter.of_le _ k
  exact ⟨u, fun ε p => (h _ (half_pos p)).mono fun n k => (within_emb _).1 (t.within_diagonal (unions_label _) (Ultrafilter.of_le _ k) (half_lt_self p))⟩

end GaussianFoundations.Nullstellensatz
