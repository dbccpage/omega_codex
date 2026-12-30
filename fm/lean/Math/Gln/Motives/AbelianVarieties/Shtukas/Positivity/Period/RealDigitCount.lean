import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Boxes
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Means.RealDigitMarks
import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Fixed
import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Vectors
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Setting
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Fibre

variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

variable [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] [Chebotarev]

namespace Adic
open ShtukaTheory.Count

theorem exists_flow {X : Colours W} {T : System} (r : W.Hom T) (w : ColourProbabilityWeights X) {O : Type*} {g : W.Place → O} (hg : w.Marks g) :
    ∃ (α : Type) (_ : Fintype α) (μ : α → ℝ) (Λ : ℝ → Rule W.toSystem T α) (u : α → W.Place),
      IsFlow μ Λ ∧ ∀ s Ω (C : O → W.Flag Ω), Λ s Ω (fun a => C (g (u a))) = r.flag (w.avg s fun v => C (g v)) := by
  classical
  let f v : WithZero O := if w.d v = 0 then 0 else g v
  have sf : X.Step f := Means.simple_marks hg (fun d (x : O) => if d = 0 then (0 : WithZero O) else x) (by simp)
  let _ := sf.finite_range.fintype
  let e := Fintype.equivFin (Set.range f)
  let a v := e (Set.rangeFactorization f v)
  obtain ⟨v₀, -⟩ := w.exists_ne_zero
  have la : w.Marks a := by
    convert ColourProbabilityWeights.Marks.comp (w := w) sf.visible fun y => if h : y ∈ Set.range f then e ⟨y, h⟩ else a v₀ with v
    exact (dif_pos (Set.mem_range_self v) (t := fun h => e ⟨f v, h⟩)).symm
  have mk {γ : Type} (C : _ → γ) : w.Marks fun v => C (a v) := la.comp C
  let μ b := ∫ v, (if a v = b then 1 else 0 : ℝ) ∂w.law
  have int (c : _ → ℝ) : ∫ v, c (a v) ∂w.law = ∑ b, μ b * c b := by
    simp only [μ, ← integral_mul_const]
    rw [← integral_finsetSum _ fun b _ => Means.integrable_marks (la.comp fun y => (if y = b then 1 else 0) * c b)]
    simp
  refine ⟨_, inferInstance, μ, fun s _ C => r.flag (w.avg s fun v => C (a v)), fun b => (e.symm b).2.choose,
    ⟨fun {s} hs => ⟨fun b => integral_nonneg fun v => by positivity, by simpa using (int 1).symm,
      fun k => r.flag_mono (Means.avg_mono (mk _) (mk _) fun _ _ => k _), fun e C => ?_, fun Ω _ _ => ?_, fun C => ?_,
      fun C c => ?_, fun C C' => ?_, fun {Ω ι _ _ _ q} C c hq => ?_⟩, fun C hs hw => ?_⟩, fun s Ω C => ?_⟩
  · rw [Means.avg_move e (mk _), r.flag_move]
  · rw [Means.avg_zero, r.flag_zero]
  · rw [r.len_flag, Means.len_avg hs (mk _), int fun b => GaussianFoundations.Flag.mean (C b)]
  · rw [Means.avg_shift hs (mk _) (la.comp c), r.flag_shift, int]
  · rw [Means.avg_oplus (mk _) (mk _), r.flag_oplus _ _ W.exact]
  · rw [← int fun b => GaussianFoundations.Flag.pair (C b) _, ← r.flag_chart hq]
    refine le_trans ?_ (r.le_pair_flag _ _)
    simpa using Means.le_pair_avg hs (mk C) le_rfl ((W.height_chart c hq).trans_le bot_le)
  · rw [Means.avg_dil _ hs hw, r.flag_dil]
  · refine congrArg _ (congrArg (fun C => ((s⁻¹ : ℝ) • X.hn C)) (funext fun v => ?_))
    by_cases hv : w.d v = 0
    · simp [hv]
    refine congrArg _ (congrArg C ?_)
    have : f (e.symm (a v)).2.choose = f v := (e.symm (a v)).2.choose_spec.trans (by simp [a])
    refine (fun u (this : f u = f v) => (?_ : g u = g v)) _ this
    simp only [f, hv, if_false] at this
    split_ifs at this <;> simpa using this

theorem same_iff {Ω : I → Type} {y z : ∀ i, W.Flag (Ω i)} :
    (W.generic I).Same y z ↔ ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i) := by
  have this (c i) (y : W.Flag (Ω i)) : ((W.generic I).red c i).flag y = y := FiniteCoverTheory.Flags.push_id y
  simp only [Fibre.Same, this]
  exact forall₂_congr fun ε _ => eventually_const (p := ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i))

end Adic

theorem exists_power (τ : ℝ) (r : ℕ) : ∃ Y : ∀ i, W.Flag (Fin r → Res ℤ_[2] ℤ_[2] (S.n i)),
    (∀ i, Lang.IsMark ℤ_[2] W.toSystem (S.n i) r (Y i)) ∧ ∀ φ : W.Fibre I, φ.State Y ∧
    ∀ y, y ∈ φ.N Y ↔ ∀ l, φ.hom (fun i => Pi.evalAddMonoidHom (fun _ => Res ℤ_[2] ℤ_[2] (S.n i)) l) y ∈ φ.N (S.β τ) := by
  induction r with
  | zero =>
    have h (i) := Lang.IsMark.zero (N := W.toSystem) (AddEquiv.refl (Fin 0 → Res ℤ_[2] ℤ_[2] (S.n i)))
    refine ⟨_, h, fun φ => ⟨(Lang.state_mark φ (fun _ => W.exact) S.modulus h).choose_spec.toState, fun y => ?_⟩⟩
    have : y = 0 := (hom_id y).symm.trans (hom_eq_zero (.of_forall fun _ => Subsingleton.elim _ _) y)
    simp [this]
  | succ r ih =>
    obtain ⟨Y, h, k⟩ := ih
    let e i := (Fin.consLinearEquiv ℤ fun _ : Fin (r + 1) => Res ℤ_[2] ℤ_[2] (S.n i)).toAddEquiv
    refine ⟨fun i => W.move (e i).toEquiv (W.oplus (S.β τ i) (Y i)), fun i => ?_, fun φ => ?_⟩
    · have := ((Lang.IsMark.β (S.t_le τ i)).oplus W.exact (h i)).move (e i)
      rwa [add_comm 1 r] at this
    have st := (S.state_β φ τ).oplus (k φ).1
    refine ⟨st.move e, fun y => ?_⟩
    have : y ∈ (φ.N fun i => W.move (e i).toEquiv (W.oplus (S.β τ i) (Y i))) ↔
        φ.hom (fun i => (e i).symm.toAddMonoidHom) y ∈ φ.N fun i => W.oplus (S.β τ i) (Y i) :=
      ⟨((st.move e).mor_iff st).1 (st.move_mor e) y, fun h => by
        have := (st.mor_iff (st.move e)).1 (st.mor_move e) _ h
        rwa [hom_hom, hom_ext (f' := fun _ => .id _) fun i => (e i).apply_symm_apply, hom_id] at this⟩
    rw [this, (S.state_β φ τ).mem_oplus (k φ).1, (k φ).2, Fin.forall_fin_succ]
    simp only [hom_hom]
    rfl

def coords (i : I) : Res ℤ_[2] S.A (S.n i) ≃+ (Fin (Module.finrank ℤ_[2] S.A) → Res ℤ_[2] ℤ_[2] (S.n i)) :=
  Res.basis (n := S.n i) (Module.finBasis ℤ_[2] S.A)

set_option maxHeartbeats 1000000 in
theorem exists_classical (τ : ℝ) {r : ℕ} (le : r ≤ S.k + 1) (z : Fin r → I → S.A) (f : Fin r → I → S.A →ₗ[ℤ_[2]] ℤ_[2])
    (dual : ∀ i l l', f l i (z l' i) = if l = l' then 1 else 0) : ∃ Y : ∀ i, W.Flag (Res ℤ_[2] S.A (S.n i)),
    (∀ i, Lang.IsMark ℤ_[2] W.toSystem (S.n i) (Module.finrank ℤ_[2] S.A) (Y i)) ∧ ∀ φ : W.Fibre I, φ.State Y ∧
    φ.N Y = ⨆ l, (φ.N (S.β τ)).map (φ.hom fun i => S.dir S.rid i (z l i)) := by
  obtain ⟨Y, h, k⟩ := S.exists_power τ r
  let j i := ∑ l, (S.dir S.rid i (z l i)).comp (Pi.evalAddMonoidHom (fun _ => Res ℤ_[2] ℤ_[2] (S.n i)) l)
  let b i := AddMonoidHom.pi fun l => S.back S.rid i (f l i)
  have sp (i x) : b i (j i x) = x := funext fun l => by simp [b, j, S.back_dir, dual]
  refine ⟨fun i => W.along (j i) (Y i), fun i => (h i).along W.exact _ _ (sp i) (S.coords _) ?_, fun φ => ?_⟩
  · have := (m.small I).rank_pos
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega
  have split : ∀ᶠ i in I.𝒰, ∃ b : Res ℤ_[2] S.A (S.n i) →+ _, ∀ x, b (j i x) = x := .of_forall fun i => ⟨_, sp i⟩
  refine ⟨(k φ).1.along S.sample split, ((k φ).1.N_along S.sample split).trans (le_antisymm ?_ (iSup_le fun l => ?_))⟩ <;>
    rintro _ ⟨y, hy, rfl⟩
  · simp only [j, hom_sum]
    exact sum_mem fun l _ => AddSubgroup.mem_iSup_of_mem l ⟨_, ((k φ).2 y).1 hy l, hom_hom _ _ _⟩
  · refine ⟨φ.hom (fun i => AddMonoidHom.single (fun _ => Res ℤ_[2] ℤ_[2] (S.n i)) l) y, ((k φ).2 _).2 fun l' => ?_, ?_⟩ <;>
      rw [hom_hom]
    · by_cases e : l' = l
      · rwa [hom_ext (f' := fun _ => .id _) (by simp [e]), hom_id]
      · rw [hom_ext (f' := fun _ => 0) (by simp [e]), hom_zero]; exact zero_mem _
    · exact hom_ext (fun i x => by simp [j, Pi.single_apply, apply_ite]) y

theorem exists_same_mark (τ : ℝ) {z : I → S.A} (hz : ∀ᶠ i in I.𝒰, IsUnit (z i).1) : ∃ Y : ∀ i, W.Flag (Res ℤ_[2] S.A (S.n i)),
    (∀ i, Lang.IsMark ℤ_[2] W.toSystem (S.n i) (Module.finrank ℤ_[2] S.A) (Y i)) ∧
    (W.generic I).Same (fun i => S.mark S.rid i (z i) (S.β τ i)) Y := by
  classical
  let z' i : S.A := if IsUnit (z i).1 then z i else (1, 0)
  have u (i) : IsUnit (z' i).1 := by simp only [z']; split_ifs <;> simp [*]
  choose f one zero using fun i => S.exists_dual (z' i)
  obtain ⟨Y, h, k⟩ := S.exists_classical τ le_rfl (Fin.cons z' fun l _ => S.unit l)
    (Fin.cons f fun l i => LinearMap.proj l ∘ₗ LinearMap.snd ℤ_[2] m.O (Fin S.k → ℤ_[2]) - (z' i).2 l • f i) fun i l l' => by
      cases l using Fin.cases <;> cases l' using Fin.cases <;> simp [one i (u i), zero, (Fin.succ_ne_zero _).symm]
      simp [unit, Pi.single_apply]
  have st := S.state_mark S.rid (S.state_β _ τ) (.of_forall u)
  obtain ⟨sY, e⟩ := k (W.generic I)
  have e : (W.generic I).N Y = (W.generic I).N fun i => S.mark S.rid i (z' i) (S.β τ i) := by
    rw [e, S.N_mark S.rid (S.state_β _ τ) (.of_forall u)]
    exact eq_of_forall_ge_iff fun _ => by simp only [iSup_le_iff, sup_le_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  exact ⟨Y, h, .trans (.of_eq (hz.mono fun i h => by simp only [z', if_pos h]))
    (((st.N_le_iff sY).1 e.ge).same ((sY.N_le_iff st).1 e.le) st sY)⟩

theorem red_β (ω : W.Place) (u τ : ℝ) (i : I) :
    (W.red ω 0).flag ((u : ℝ) • S.β τ i) = ((u : ℝ) • ((W.R ω 0).β ℤ_[2] (S.n i) (S.t τ i))) := by
  rw [System.Hom.flag_dil]
  exact congrArg _ ((W.red ω 0).flag_chart (Chart.isChart_digits ℤ_[2] _ _) _)

set_option maxHeartbeats 1600000 in
theorem count [S.HasAverages] (hC : Count.CountTheorem) (ω : I → W.Place) {Q : Type} [AddCommGroup Q] [Module ℤ_[2] Q]
    [Module.Free ℤ_[2] Q] [Module.Finite ℤ_[2] Q] {g : I → S.A →ₗ[ℤ_[2]] Q} (hg : ∀ᶠ i in I.𝒰, Function.Surjective (g i))
    {ε : ℝ} (hε : 0 < ε) (le : ε ≤ 1) {A}
    (const : ∀ s : I → ℝ, (∀ i, 1 ≤ s i) →
      (W.fibre I ω 0).N (S.P s 1) ⊓ ((W.fibre I ω 0).hom fun i => Res.map (S.n i) (g i)).ker = A) :
    ∃ (J : ℕ) (x : Fin J → I → S.A) (u : Fin J → ℝ), (∀ j, ∀ᶠ i in I.𝒰, g i (x j i) = 0) ∧
      (∀ᶠ i in I.𝒰, Lang.NoRel ℤ_[2] (S.n i) (S.t ε i) fun j => x j i) ∧ (∀ j, 0 < u j) ∧
      (∀ j, (W.fibre I ω 0).Mor (fun i => ((u j : ℝ) • S.β ε i)) (S.P 1 1) (Lang.ray ℤ_[2] S.n (x j))) ∧
      dim A - (7 * Module.finrank ℤ_[2] S.A + 6) * ε ≤ (∑ j, u j) * ε := by
  have := S.le_top
  have := S.a.cast_nonneg (α := ℝ)
  let M i (y : W.Flag (Res ℤ_[2] S.A (S.n i))) := Lang.IsMark ℤ_[2] W.toSystem (S.n i) (Module.finrank ℤ_[2] S.A) y
  have this (i y) : ∃ z, M i z ∧ ∀ z', M i z' → dist y z ≤ dist y z' + 1 := by
    obtain ⟨z, h, lt⟩ := (Metric.infDist_lt_iff (x := y) (s := {z | M i z})
      ⟨0, Lang.IsMark.zero (S.coords _)⟩).1 (lt_add_one _)
    exact ⟨z, h, fun z' k => by linarith [Metric.infDist_le_dist_of_mem (x := y) (s := {z | M i z}) k]⟩
  choose near cl close using this
  let w := Means.wt S (fun _ => m.V.frame) fun i => S.x i
  let C := Means.placed S (Means.real S S.rid (S.β 1)) (fun i => S.x i) 1 1
  have mk (i) : (w i).Marks (C i) := (Means.family S S.rid (S.state_β (W.generic I) 1).tame).visible _ _ _ i
  have sm (ε) (hε : 0 < ε) : ∀ᶠ i in I.𝒰, ∀ v, dist (C i v) (near i (C i v)) ≤ ε * √(I.U i) := by
    by_contra h
    have h := Ultrafilter.eventually_not.2 h
    simp only [not_forall] at h
    have : ∀ _ : I, Nonempty W.Place := fun i => ⟨ω i⟩
    obtain ⟨v, h⟩ := (@Filter.skolem I (fun _ => W.Place) this _ _).1 h
    obtain ⟨Y, hY, e⟩ : ∃ Y : ∀ i, W.Flag (Res ℤ_[2] S.A (S.n i)), (∀ i, M i (Y i)) ∧ (W.generic I).Same (fun i => C i (v i)) Y := by
      rcases I.𝒰.em fun i => ((1 : I → S.X.Γ) i * S.X.lab (v i) * (1 : I → S.X.Γ) i).2 ∈ m.V.frame with k | k
      · obtain ⟨Y, hY, e⟩ := S.exists_same_mark 1 (z := fun i => S.vec i (max 0 (min (W.char (v i) / S.x i) 2)) _)
          (k.mono fun i k => m.V.isUnit (m.V.stable_frame.sub _ k))
        exact ⟨Y, hY, .trans (.of_eq (k.mono fun i k => if_pos k)) e⟩
      · exact ⟨fun _ => 0, fun _ => Lang.IsMark.zero (S.coords _), .of_eq (k.mono fun i k => if_neg k)⟩
    obtain ⟨i, a, b, c⟩ := (h.and ((Adic.same_iff.1 e _ (half_pos hε)).and
      ((Real.tendsto_sqrt_atTop.comp I.tendsto).eventually_ge_atTop (2 / ε)))).exists
    have c : 2 ≤ √(I.U i) * ε := (div_le_iff₀ hε).1 c
    exact a (by linarith [close i (C i (v i)) _ (hY i)])
  choose α fin μ Λ pt flow eq using fun i => Adic.exists_flow (W.red (ω i) 0) (w i) (mk i)
  have same {s : I → ℝ} (hs : ∀ i, 0 < s i) : (W.atZero ω).Same (fun i => (W.red (ω i) 0).flag (S.P s 1 i))
      fun i => Λ i (s i) _ fun a => near i (C i (pt i a)) := by
    simp only [eq]
    refine HeightedPlaceSystem.same_zero.1 ((W.generic_finer _).same (Adic.same_iff.2 fun ε hε => ?_))
    filter_upwards [sm ε hε, Means.frameAverageFlag_one (S := S) (Means.real S S.rid (S.β 1))] with i a b
    rw [show S.P s 1 i = _ from b s (hs i)]
    exact Means.dist_avg_le (hs i) (mk i) ((mk i).comp (near i)) fun v _ => a v
  have st {s : I → ℝ} (hs : ∀ i, 0 < s i) : (W.generic I).State (S.P s 1) :=
    (HasAverages.averages S.rid (S.state_β _ 1)).state (Means.compatible_one₂ S hs)
  have rk {s : I → ℝ} (hs : ∀ i, 0 < s i) : (W.fibre I ω 0).rk (S.P s 1) (fun _ => .id _) = S.k + 1 := by
    rw [(W.generic_finer _).rk_id (st hs)]
    refine ((HasAverages.averages S.rid (S.state_β _ 1)).rk (Means.compatible_one₂ S hs)).trans ?_
    rw [S.rk_β _ zero_le_one (by linarith), mul_one]
  have st {s : I → ℝ} (hs : ∀ i, 0 < s i) := (W.generic_finer (W.fibre I ω 0)).state (st hs)
  have s1 := st (s := 1) fun _ => one_pos
  obtain ⟨u₀, pos, N, s, hs, key⟩ := Lang.fixed_vectors hC ℤ_[2] S.A Q (S.k + 1) S.size_n (S.t_le ε) (S.size_t hε.le (by linarith)) hε
  obtain ⟨J, x, u, ker, fr, lo, mor, sum⟩ := key (fun _ => W.exact) (fun i => W.exact_zero (ω i) le_rfl) (g := g)
    (C := fun i a => near i (C i (pt i a))) (fun _ => ∅) (ρ := S.k + 1 - dim A) flow (fun i a => cl i _) hg (by simp)
    (HeightedPlaceSystem.state_zero s1) fun j _ => by
      have p (i) := one_pos.trans_le (hs i (j i))
      have a := st p
      have a0 := HeightedPlaceSystem.state_zero a
      have e := same p
      have c := const _ fun i => hs i (j i)
      have un := (Lang.under_iff a s1).2 ((c.trans (const 1 fun _ => le_rfl).symm).le.trans inf_le_left)
      have dm := a.def_N.dim_map fun i => Res.map (S.n i) (g i)
      rw [c, a.dim_map_N, a.dim_N, rk p] at dm
      change Lang.Under (W.atZero ω) _ _ _ ∧ _ ≤ (W.atZero ω).rk _ _ ∧ (W.atZero ω).rk _ _ ≤ _
      unfold Lang.Under at un ⊢
      simp only [← a0.rk_congr e, ← (a0.oplus (HeightedPlaceSystem.state_zero s1)).rk_congr (e.oplus (.refl _)), ← HeightedPlaceSystem.rk_zero]
      refine ⟨le_trans (le_of_eq ?_) un, (rk p).ge, by linarith⟩
      simp only [HeightedPlaceSystem.rk_zero, System.Hom.flag_oplus _ _ _ W.exact]
  exact ⟨J, x, u, ker, fr, fun j => pos.trans_le (lo j), fun j => HeightedPlaceSystem.mor_zero.2 (by simp only [red_β]; exact mor j), by linarith⟩

set_option maxHeartbeats 800000 in
theorem count_real (ω : I → W.Place) {ε : ℝ} (hε : 0 < ε) (le : ε ≤ 1) {J : ℕ} {x : Fin J → I → S.A} {u : Fin J → ℝ}
    (fr : ∀ᶠ i in I.𝒰, Lang.NoRel ℤ_[2] (S.n i) (S.t ε i) fun j => x j i) (pos : ∀ j, 0 < u j)
    (h : ∀ j, ∀ y ∈ (W.fibre I ω 0).N fun i => ((u j : ℝ) • S.β ε i), (W.fibre I ω 0).hom (Lang.ray ℤ_[2] S.n (x j)) y ∈
      S.flags.real (W.fibre I ω 0) 1 ⊓ ((W.fibre I ω 0).hom S.flags.y₂).ker) : (∑ j, u j) * ε ≤ S.k := by
  have := S.le_top
  have := S.a.cast_nonneg (α := ℝ)
  have hb := S.size_t hε.le (by linarith)
  obtain ⟨Y, cl, k⟩ := S.exists_classical (1 : ℕ) (Nat.le_succ _) (fun l _ => S.unit l)
    (fun l _ => LinearMap.proj l ∘ₗ LinearMap.snd ℤ_[2] m.O (Fin S.k → ℤ_[2])) (by simp [unit, Pi.single_apply])
  obtain ⟨st, e⟩ := k (W.fibre I ω 0)
  have e := e.trans ((S.real_eq (W.fibre I ω 0) 1).trans (Finset.sup_univ_eq_iSup _)).symm
  have mor (j) : (W.fibre I ω 0).Mor (fun i => ((u j : ℝ) • S.β ε i)) Y (Lang.ray ℤ_[2] S.n (x j)) :=
    (((S.state_β _ ε).smul (pos j).le).mor_iff st).2 (e ▸ h j)
  have low (j) : u j ≤ 1 := le_of_not_gt fun gt => by
    have B := (isLattice_β (φ := W.atZero ω) ℤ_[2]).box _ _ S.modulus (S.t_le ε)
    have s1 := HeightedPlaceSystem.state_zero st
    have wh := HeightedPlaceSystem.mor_zero.1 (Lang.state_mark (W.fibre I ω 0) (fun _ => W.exact) S.modulus cl).choose_spec.mor_whole
    have mor := HeightedPlaceSystem.mor_zero.1 (mor j)
    simp only [System.Hom.flag_whole, red_β] at wh mor
    have z0 : (W.atZero ω).State _ := state_zero s1.sample
    have k : (W.atZero ω).Mor _ _ (Lang.ray ℤ_[2] S.n (x j)) := Lang.mor_of_raise B z0 (sub_pos.2 gt).le (by
      unfold Lang.raise
      simp only [sub_add_cancel, FiniteCoverTheory.Flags.flag_zero_add]
      exact wh.comp mor (B.smul (pos j).le) s1 (state_whole s1.sample zero_le_one))
    have := Lang.sum_le_rk (κ := Unit) (x := fun _ => x j) (u := 1) (f := fun _ => .id) z0 S.modulus (S.t_le ε) hb (by simp)
      (fun _ => by simpa [inv_dil_dil (sub_pos.2 gt)] using k.smul (u j - 1)⁻¹)
      (fr.mono fun _ h => h.comp (Function.injective_of_subsingleton fun _ : Unit => j))
    simp [Fibre.rk, hε.not_ge] at this
  have := Lang.sum_le_rk (f := fun _ => .id) st S.modulus (S.t_le ε) hb (fun j => ⟨(pos j).le, low j⟩) mor fr
  simp only [Res.map_id] at this
  rwa [← st.dim_N, e, S.dim_real _ (by have := S.flags.le_top; dsimp only at this; omega), Nat.cast_one, mul_one, ← Finset.sum_mul] at this

end ShtukaTheory.Positive.Setting
