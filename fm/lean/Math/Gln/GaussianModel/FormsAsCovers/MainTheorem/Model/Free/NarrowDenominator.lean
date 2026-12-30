import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.VolumeScaling

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Tests Tests.Sec
open Submodule (span)
open scoped Pointwise

namespace Free
variable {K F E ι : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [AddCommGroup E] [Module ℚ E] [Fintype ι] {d m : ℕ} {θ Λ : ℝ}

theorem exists_odd_denominator {N A B : Set F} (n : N.Finite) (a : A.Finite) (b : B.Finite) (l : 0 < Λ) (h : excess K Λ (tens N A) (od '' B) < θ) (p : 0 < m) :
    ∃ σ ∈ span Kᵐᵒᵖ (od '' A), excess K Λ A ∅ ≤ m * θ + ‖σ‖ ∧ ∃ (g : 𝔖) (y : F), ‖y‖ ≤ θ + (m : ℝ)⁻¹ ∧ ∀ s ∈ N, ∃ β ∈ span Kᵐᵒᵖ (od '' B), y ∣ ev s * od σ - g • β := by
  obtain ⟨σ, mem, big, g, w, small, -, k⟩ := exists_denominator (n.image ev) (a.image od) (b.image od)
    (by rintro _ ⟨s, -, rfl⟩ _ (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) <;> exact evenEmbedding_apart_oddEmbedding ..) l h p
  have := n.to_subtype
  obtain ⟨γ, e⟩ := exists_move_on TestsBoundedBy.even n.countable
  obtain ⟨δ, eσ : od σ = _⟩ := exists_move_eq TestsBoundedBy.odd σ
  obtain ⟨j, x, y⟩ := (pi_apart.2 fun s : N => (k _ ⟨s, s.2, rfl⟩).1).exists_glue (g := g⁻¹) (h := δ) (pi_apart.2 fun s => by simpa [← eσ] using evenEmbedding_apart_oddEmbedding s.1 σ)
  refine ⟨σ, mem, by rwa [← excess_image_oddEmbedding a Set.finite_empty, Set.image_empty], j, j • w, by simpa, fun s i => ?_⟩
  obtain ⟨β, mβ, _, ⟨z, rfl⟩, e⟩ := Submodule.mem_sup.1 (k _ ⟨s, i, rfl⟩).2
  have x : j • g • ev s = ev s := by simpa using congrFun x ⟨s, i⟩
  exact ⟨β, mβ, j • z, by rw [← smul_mul', eq_sub_of_add_eq' e, smul_sub, smul_mul', x, y, eσ]⟩

variable (A : Chart K F E d) {N V : Val E → ℝ} (n : IsPolytope N) (v : IsPolytope V) (big : 0 < A.variety.vol N)
include n v big

theorem eventually_excess_lt {a : ι → ℕ → F} (l : Rk (⨆ j, (A.variety.Γ N).map (A.variety.act (.mk late (a j)))) (A.variety.Γ V) < .ofReal (A.variety.vol N * θ)) :
    ∀ᶠ q : ℕ × ℕ in iteratedPairUltrafilter, excess K (A.κ q.2 * A.variety.vol N) (tens (.range (a · q.1)) (A.variety.pad N q.2)) (od '' A.variety.pad V q.2) < θ := by
  obtain ⟨ρ, z, l, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  replace lt := (ENNReal.ofReal_lt_ofReal_iff'.1 lt).1
  obtain ⟨ε, p, lt⟩ : ∃ ε > 0, ρ + ε < A.variety.vol N * θ := ⟨_, half_pos (sub_pos.2 lt), by linarith⟩
  have e (k S) : tens (.range (a · k)) S = ⋃ j, tens {a j k} S := by ext; simp [mem_tens]
  refine (Ambient.dimLe_of_Rk (U := iteratedPairUltrafilter) (c := Fintype.card ι * A.variety.vol N) (fun q => A.κ_pos q.2) (fun _ => finite_tens (Set.finite_range _) (A.variety.finite_pad ..))
    (fun _ => (A.variety.finite_pad ..).image _) (fun Λ p ε q => ?_) z (le_trans ?_ l.le) _ big ε p).mono fun _ h => lt_of_mul_lt_mul_left (h.trans_lt lt) big.le
  · obtain ⟨δ, z, small⟩ := exists_pos_mul_lt q (Fintype.card ι : ℝ)
    filter_upwards [tendsto_snd_pairFilter.eventually ((A.even N n).dimLe Λ p δ z)] with q h
    grw [e, excess_iUnion, Finset.mul_sum, Finset.sum_le_card_nsmul _ _ _ fun j _ => le_trans (mul_le_mul_of_nonneg_left ?_ p.le) h]
    · simp only [Finset.card_univ, nsmul_eq_mul]; linarith
    rw [← excess_image_oddEmbedding (A.variety.finite_pad N q.2) Set.finite_empty]
    simpa [tens] using excess_lmul (K := K) (ev (a j q.1)) (od '' A.variety.pad N q.2) ∅
  refine Rk.mono ?_ (A.Γ_eq v).le
  rintro _ ⟨z, m, rfl⟩
  simp only [e, Set.image_iUnion, Submodule.span_iUnion, Submodule.mem_iSup_iff_exists_finsupp, Finsupp.sum_fintype, implies_true] at m
  choose w m e using m
  rw [← funext e, ← Finset.sum_fn, map_sum]
  exact Submodule.sum_mem_iSup fun j => Submodule.map_mono (A.variety.space_le_Γ N) ((A.variety.map_space (a j) N).ge ⟨_, (m · j), rfl⟩)

theorem exists_stage_fresh (p : 0 < m) {s : ι → UltraPower F late} (l : Rk (⨆ j, (A.variety.Γ N).map (A.variety.act (s j))) (A.variety.Γ V) < .ofReal (A.variety.vol N * θ)) :
    ∃ σ ∈ A.variety.𝒜 N, ∃ y, (1 - m * θ ≤ ‖σ‖ ∧ ‖y‖ ≤ θ + (m : ℝ)⁻¹) ∧ ∀ j, ∃ b ∈ A.variety.𝒜 V, y ∣ ev (s j) * od σ - b := by
  obtain ⟨a, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  have pads {D U} (u : U ∈ A.variety.sections D) : ∀ᶠ i in late, ∀ (g : 𝔖), ∀ b ∈ span Kᵐᵒᵖ (od '' A.variety.pad D i), {g • b} ∈ U :=
    ((A.variety.tendsto_pad D).eventually (A.variety.eventually_span u)).mono fun i h g b m => by
      obtain ⟨γ, e⟩ := exists_move_on TestsBoundedBy.odd (A.variety.finite_pad D i).countable
      rw [Set.image_congr (f := od) e] at m
      exact h (γ⁻¹ * g⁻¹) _ (by simp) (by simpa only [Set.image_singleton, Set.singleton_subset_iff, mul_smul, inv_smul_smul, Set.image_image, Set.image_id'] using! copy_mem_span γ⁻¹ m)
  obtain ⟨b, mem, h⟩ := Pads.exists_limit (X := A.variety.toPads) (D := fun j : Option ι => j.elim N fun _ => V)
    (P := fun ε k b => 1 - m * θ - ε ≤ ‖b none‖ ∧ ∃ y : F, ‖y‖ ≤ θ + (m : ℝ)⁻¹ ∧ ∀ j, y ∣ ev (a j k) * od (b none) - b (some j)) (fun l h => ⟨by linarith [h.1], h.2⟩) fun U u ε z => by
    filter_upwards [eventually_pair_iff_eventually_eventually.1 (eventually_excess_lt A n v big l)] with k h
    obtain ⟨i, h, u, rich⟩ := (h.and ((eventually_all.2 fun j => pads (u j)).and ((A.even N n _ big).eventually_const_le (u := 1 - ε) (by simpa [big.ne'])))).exists
    obtain ⟨σ, mσ, large, g, y, small, h⟩ := exists_odd_denominator (Set.finite_range _) (A.variety.finite_pad ..) (A.variety.finite_pad ..) (mul_pos (mod_cast A.κ_pos i) big) h p
    choose β mβ h using Set.forall_mem_range.1 h
    exact ⟨fun j => j.elim σ (g • β ·), Option.forall.2 ⟨by simpa using u none 1 σ mσ, fun j => u (some j) g _ (mβ j)⟩, by dsimp at large ⊢; linarith, y, small, h⟩
  have this (k) : ∃ y : F, ((∃ y : F, ‖y‖ ≤ θ + (m : ℝ)⁻¹ ∧ ∀ j, y ∣ ev (a j k) * od (b none k) - b (some j) k) → ‖y‖ ≤ θ + (m : ℝ)⁻¹) ∧
      ∀ j, y ∣ ev (a j k) * od (b none k) - b (some j) k :=
    (em _).elim (fun ⟨y, a, b⟩ => ⟨y, fun _ => a, b⟩) fun n => ⟨1, (absurd · n), fun _ => one_dvd _⟩
  choose y small w e using this
  exact ⟨_, mem none, .mk late y, ⟨le_of_forall_sub_le fun ε z => ge_of_tendsto (UltraPower.tendsto_rank ..) ((h ε z).mono fun _ => And.left),
    le_of_tendsto (UltraPower.tendsto_rank ..) ((h 1 one_pos).mono fun k h => small k h.2)⟩, fun j => ⟨_, mem (some j), .mk late (w · j), by
      dsimp only [Function.comp_apply]
      rw [ev_mk, oddEmbedding_mk, ← map_mul, ← map_mul, ← map_sub]; exact congrArg _ (funext (e · j))⟩⟩

end Free

namespace Model.Over
open Free (Γ)
variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {D U V : P → ℝ} {ε δ : ℝ}

def IsCleared (ε : ℝ) (U V : P → ℝ) (N : Set Y.Fn) : Prop :=
  ∃ σ ∈ Y.secs U, ∃ y : Y.Fn, 1 - ε ≤ ‖σ‖ ∧ ‖y‖ ≤ ε ∧ ∀ a ∈ N, ev a * od σ ∈ Y.secs V ⊔ ideal Y.C y

variable {Y} {a b : Y.Fn} {N N' : Set Y.Fn}

theorem mul_mem_sections_add : a ∈ Y.secs U → b ∈ Y.secs V → a * b ∈ Y.secs (U + V) := by rintro ⟨s, m, rfl⟩ ⟨t, n, rfl⟩; exact ⟨_, Y.all.mul m n, map_mul Y.fn ..⟩

theorem emb_const_mem_sections (c) : emb Y.C Y.Fn c ∈ Y.secs 0 := let ⟨a, e⟩ := UltraPower.mk_surjective late c; ⟨_, Free.const_mem Y a, e ▸ Y.fn_const a⟩

theorem smul_mem_sections_of_mem (g : 𝔖) (m : a ∈ Y.secs D) : g • a ∈ Y.secs D := by
  obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := Y.C) g ∅ (fun _ => a) Set.countable_empty nofun
  have e : emb Y.C _ θ * a = g • a * emb Y.C _ θ := e 0
  simpa only [e, mul_assoc, ← map_mul, θ.mul_inv, map_one, mul_one, zero_add, add_zero] using mul_mem_sections_add (mul_mem_sections_add (emb_const_mem_sections θ.1) m) (emb_const_mem_sections θ⁻¹.1)

theorem move_mem_sections_of_mem (J) (m : a ∈ Y.secs D) : move J a ∈ Y.secs D := smul_mem_sections_of_mem _ m

theorem IsCleared.fresh (h : Y.IsCleared ε U V N) (f : N.Countable) {T : Set Site} (c : T.Countable) : ∃ σ ∈ Y.secs U, Lies Tᶜ σ ∧
    ∃ y : Y.Fn, 1 - ε ≤ ‖σ‖ ∧ ‖y‖ ≤ ε ∧ ∀ a ∈ N, σ * a ∈ Y.secs V ⊔ ideal Y.C y := by
  obtain ⟨⟨σ, m, y, large, small, h⟩, S, k, lies⟩ := And.intro h (exists_lies_all f)
  obtain ⟨g, e⟩ := Site.exists_extend (k.union c) TestsBoundedBy.even.injective.injOn
  refine ⟨g⁻¹ • od σ, smul_mem_sections_of_mem _ (move_mem_sections_of_mem _ m), ((lies_range_odd_oddEmbedding σ).image _).mono (Set.image_subset_iff.2 fun t o m =>
    disjoint_halves.notMem_of_mem_right o ⟨_, (e _ (.inr m)).symm.trans (by simp)⟩), g⁻¹ • y, by simpa only [rank_smul, norm_hom], by rwa [rank_smul], fun a i => ?_⟩
  obtain ⟨β, m, _, ⟨w, rfl⟩, eq⟩ := Submodule.mem_sup.1 (‹∀ a ∈ N, ev a * _ ∈ _› a i)
  refine Submodule.mem_sup.2 ⟨_, smul_mem_sections_of_mem g⁻¹ m, _, ⟨g⁻¹ • w, rfl⟩, ?_⟩
  rw [← smul_mul', ← smul_add, eq, (commute_evenEmbedding_oddEmbedding ..).eq, smul_mul', show ev a = _ from move_eq _ (lies a i) fun t m => e t (.inl m), inv_smul_smul]

theorem IsCleared.congr {z : Y.Fn} (l : ‖z‖ ≤ δ) (e : ∀ a ∈ N', ∃ b ∈ N, z ∣ a - b) : Y.IsCleared ε U V N → Y.IsCleared (ε + δ) U V N' := fun ⟨σ, m, y, large, small, h⟩ => by
  obtain ⟨w, u, v, sum⟩ := exists_ideal_sup Y.C y (ev z)
  refine ⟨σ, m, w, by linarith [norm_nonneg z], by grw [sum, small, norm_hom, l], fun a i => ?_⟩
  obtain ⟨b, i, k⟩ := e a i
  rw [← add_sub_cancel b a, map_add, add_mul]
  exact add_mem (sup_le_sup_left u _ (h b i)) (Submodule.mem_sup_right (v ((map_dvd ev k).mul_right _)))

theorem tendsto_system [Fintype ι] {N Q} (n : X.Near U N) (q : X.Near V Q) (s : ι → Y.Ring) :
    Tendsto (fun n => Rk (⨆ j, ((Y.variety n).Γ (N n)).map ((Y.variety n).act (s j n))) ((Y.variety n).Γ (Q n))) late (𝓝 (Rk (⨆ j, (Γ Y U).map (Free.op Y (s j))) (Γ Y V))) := by
  have e : ⨆ j, (Γ Y U).map (Free.op Y (s j)) = ModuleUltraproduct.lim fun n => ⨆ j, ((Y.tower.X n).Γ (N n)).map ((Y.tower.X n).act (s j n)) := by
    rw [Γ, Tower.Γ_eq (T := Y.tower) n]
    refine le_antisymm (iSup_le fun j => ?_) ?_
    · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨_, fun n => Submodule.mem_iSup_of_mem j ⟨_, m n, rfl⟩, rfl⟩
    rintro _ ⟨y, m, rfl⟩
    simp only [Submodule.mem_iSup_iff_exists_finsupp, Finsupp.sum_fintype, implies_true] at m
    choose w m e using m
    choose x m k using m
    rw [← funext e, ← Finset.sum_fn, map_sum]
    exact Submodule.sum_mem_iSup fun j => ⟨_, ⟨_, (m · j), rfl⟩, congrArg (ModuleUltraproduct.mk _) (funext (k · j))⟩
  obtain ⟨k, l⟩ := exists_nat_gt (X.vol U)
  rw [e, Γ, Tower.Γ_eq (T := Y.tower) q]
  exact (ModuleUltraproduct.tendsto_Rk (k := Fintype.card ι * k) (X := fun n => ⨆ j, ((Y.tower.X n).Γ (N n)).map ((Y.tower.X n).act (s j n))) (Y := fun n => (Y.tower.X n).Γ (Q n))
    (fun n => Submodule.fg_iSup _ fun _ => ((Y.tower.X n).fg_Γ _).map _) (((Y.tower.tendsto n).eventually_le_const l).mono fun n l =>
    (Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun _ _ =>
      (Rk.map_bot ..).trans_le ((Sheaf.Ring.Rk_le_vol _ le_rfl _).trans (ENNReal.ofReal_le_natCast.2 l))).trans (by simp)))).2

variable (Y) in
theorem exists_cleared (u : IsConvex U) (v : IsConvex V) (big : 0 < X.vol U) (p : 0 < ε) : ∃ η > 0, ∀ {ι : Type} [Fintype ι] (s : ι → Y.Ring),
    Rk (⨆ j, (Γ Y U).map (Free.op Y (s j))) (Γ Y V) ≤ .ofReal η → Y.IsCleared ε U V (.range (Y.fn <| s ·)) := by
  obtain ⟨m, pos, inv⟩ := Real.exists_nat_pos_inv_lt (half_pos p)
  obtain ⟨θ, z, small⟩ := exists_pos_mul_lt (half_pos p) (m + 1 : ℝ)
  obtain ⟨⟨N, n⟩, Q, q⟩ := And.intro (X.exists_near u) (X.exists_near v)
  refine ⟨X.vol U * θ / 2, by positivity, fun s l => ?_⟩
  obtain ⟨S, good, h⟩ := (((Y.tower.tendsto n).eventually_const_lt big).and ((tendsto_system n q s).eventually_lt (ENNReal.tendsto_ofReal ((Y.tower.tendsto n).mul_const θ))
    (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos big z)).2 (half_lt_self (mul_pos big z)))))).exists_mem
  have this (i) : ∃ σ ∈ (Y.variety i).𝒜 (N i), ∃ y : UltraPower Y.F late, (i ∈ S → 1 - m * θ ≤ ‖σ‖ ∧ ‖y‖ ≤ θ + (m : ℝ)⁻¹) ∧
      ∀ j, ∃ b ∈ (Y.variety i).𝒜 (Q i), y ∣ ev (s j i) * od σ - b := by
    by_cases k : i ∈ S
    · obtain ⟨σ, a, y, b, c⟩ := Free.exists_stage_fresh ((X.chart i).map Y.change) (n.2 i) (q.2 i) (h i k).1 pos (h i k).2
      exact ⟨σ, a, y, fun _ => b, c⟩
    · exact ⟨0, zero_mem _, 1, (absurd · k), fun _ => ⟨0, zero_mem _, one_dvd _⟩⟩
  choose σ mσ y k b mb w e using this
  have := mul_pos (Nat.cast_pos.2 pos) z
  refine ⟨Y.fn σ, ⟨σ, (Tower.mem_sec (T := Y.tower) n).2 (.of_mem mσ), rfl⟩, Y.fn y, ge_of_tendsto (UltraPower.tendsto_rank ..) (Eventually.mono good fun i m => le_trans (by linarith) (k i m).1),
    le_of_tendsto (UltraPower.tendsto_rank ..) (Eventually.mono good fun i m => (k i m).2.trans (by linarith)), Set.forall_mem_range.2 fun j =>
    Submodule.mem_sup.2 ⟨Y.fn (b · j), ⟨_, (Tower.mem_sec (T := Y.tower) q).2 (.of_mem (mb · j)), rfl⟩, _, ⟨Y.fn (w · j), rfl⟩, ?_⟩⟩
  rw [ev_mk, oddEmbedding_mk, ← map_mul, ← map_mul, ← map_add]; exact congrArg _ (funext fun i => (eq_add_of_sub_eq' (e i j)).symm)

theorem nearby_cleared (c : IsConvex D) (u : IsConvex U) (big : 0 < X.vol U) (p : 0 < ε) : ∀ᶠ a in Y.nearby D, Y.IsCleared ε U (D + U) {a} := by
  obtain ⟨η, z, h⟩ := exists_cleared Y u (Divisors.add_mem c u) big (half_pos p)
  filter_upwards [(tendsto_nearby c).1 tendsto_id U u _ (lt_min z (half_pos p))] with a ⟨s, e, l⟩
  exact add_halves ε ▸ (h (fun _ : Unit => s) (by rw [iSup_const]; exact l.trans (by grw [min_le_left]))).congr (e.trans (min_le_right ..)) (by simp)

variable (Y) in
theorem terms_cleared (c : IsConvex D) (u : IsConvex U) (big : 0 < X.vol U) (p : 0 < ε) : ∃ δ > 0, ∀ n Q, IsPolytope Q → (∀ p, Q (X.val n p) ≤ D p + δ * X.weak p) →
    ∀ᶠ N in (Y.variety n).sections Q, Y.IsCleared ε U (D + U) (Y.embed '' N) := by
  have du := Divisors.add_mem c u
  obtain ⟨η, z, h⟩ := exists_cleared Y u du big (half_pos p)
  obtain ⟨δ, gap, pos : 0 < δ⟩ := ((Free.eventually_gap Y du (half_pos z)).and eventually_mem_nhdsWithin).exists
  refine ⟨_, half_pos pos, fun n Q q le => ?_⟩
  obtain ⟨M, z', w⟩ := X.exists_le_weak (X.isConvex (X.chart n).polytope)
  obtain ⟨t, t0, t1⟩ := exists_pos_rat_lt (div_pos (half_pos pos) z')
  have k := Divisors.smul_mem (Rat.cast_nonneg.2 t0.le) (X.isConvex (X.chart n).polytope)
  have small p : t * ((X.chart n).H ∘ X.val n) p ≤ δ / 2 * X.weak p := by have := X.weak_pos p; grw [le_abs_self ((_ ∘ _) p), w, t1]; field_simp; rfl
  filter_upwards [eventually_cleared q t0 (half_pos p), (Y.variety n).eventually_finite Q] with N e f
  obtain ⟨_, ⟨τ, m, rfl⟩, unit : IsUnit (Y.fn τ), -, y, l, e⟩ := e ∅ Set.countable_empty
  obtain ⟨γ, null, σ, eσ⟩ := Free.exists_unit τ
  have same : Y.fn σ = Y.fn τ := by rw [isUnit_iff_rank.1 unit, sub_self, norm_le_zero_iff] at null; rw [eσ, map_add, fn_const, null, map_zero, add_zero]
  have this (a : N) : ∃ β ∈ Y.all.sec (Q ∘ X.val n + (t : ℝ) • (X.chart n).H ∘ X.val n), y ∣ Y.fn σ * Y.embed a - Y.fn β := by
    obtain ⟨_, ⟨β, m, rfl⟩, x, d, e⟩ := Submodule.mem_sup.1 (e _ (Submodule.subset_span ⟨a, a.2, rfl⟩))
    exact ⟨β, m, same ▸ d.trans (dvd_of_eq (eq_sub_of_add_eq' e))⟩
  choose β mβ e using this
  have := f.fintype
  rw [← add_halves ε]
  refine (h (↑σ⁻¹ * β ·) ?_).congr ((rank_mul_le_right (Y.fn ↑σ⁻¹) y).trans l) ?_
  · rw [← add_halves η, ENNReal.ofReal_add (half_pos z).le (half_pos z).le]
    refine (Rk.triangle _ ((Γ Y (D + U)).map (Free.op Y ↑σ⁻¹)) _).trans (add_le_add ?_ ((Free.defect_inv du σ).trans_le ?_))
    · simp only [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, ← Submodule.map_iSup]
      exact (Rk.map_le ..).trans ((Rk.mono_left (iSup_le fun a => Free.map_Γ_le (mβ a) U)).trans
        (gap _ (Divisors.add_mem (Divisors.add_mem (X.isConvex q) k) u) fun p => by have := small p; dsimp at this ⊢; linarith [le p]))
    grw [eσ, ← sub_neg_eq_add τ, Free.defect_sub, Free.defect_le m, Free.defect_le (neg_mem (Free.const_mem Y γ)), zero_add, Rk.self, add_zero]
    exact gap _ (Divisors.add_mem k du) fun p => by have := small p; dsimp at this ⊢; linarith [mul_pos pos (X.weak_pos p)]
  · rintro _ ⟨a, i, rfl⟩
    refine ⟨_, ⟨⟨a, i⟩, rfl⟩, ?_⟩
    simpa only [mul_sub, ← mul_assoc, ← map_mul, σ.inv_mul, map_one, one_mul] using mul_dvd_mul_left (Y.fn ↑σ⁻¹) (e ⟨a, i⟩)

end Model.Over
end FormsAsCovers.Summit
