import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.CommonDenominator
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Basic

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Tests
open Transport (IsComb)
open scoped Pointwise

section

variable {K F E : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [AddCommGroup E] [Module ℚ E] {d : ℕ} (A : Chart K F E d) {N Q : Val E → ℝ} {ε : ℝ}

structure IsLeft (N Q : Val E → ℝ) (i : ℕ) (ε : ℝ) (s τ β : F) : Prop where
  den : IsComb K (F := F) (A.variety.pad N i ∪ 1) τ
  num : IsComb K (F := F) (A.variety.pad Q i) β
  unit : IsUnit τ
  near : ‖τ * s - β‖ ≤ ε

theorem mk_comb_mem {S : ℕ → Set F} {a : ℕ → F} (t : Tendsto S late (A.variety.sections Q)) (h : ∀ k, IsComb K (S k) (a k)) : UltraPower.mk late a ∈ A.variety.𝒜 Q := by
  choose c b m e using h
  convert A.variety.mul_mem (A.variety.const_mem (.mk late c)) (Free.IsSlow.mem (Z := A.variety.toPads) ⟨b, S, rfl, t, by simpa using m⟩) using 1
  exacts [by simp, (congrArg _ (funext fun k => (e k).symm)).trans ((map_mul ..).trans (congrArg (· * _) (emb_mk c).symm))]

theorem exists_chart (z : 0 ≤ N) {s : ℕ → F} (h : ∀ᶠ k in late, ∀ᶠ i in late, ∃ τ β, IsLeft A N Q i ε (s k) τ β) :
    ∃ τ β : UltraPower F late, τ ∈ A.variety.𝒜 N ∧ β ∈ A.variety.𝒜 Q ∧ IsUnit τ ∧ ‖τ * .mk late s - β‖ ≤ ε := by
  have : ∀ k, ∃ j, (∀ᶠ i in late, ∃ τ β, IsLeft A N Q i ε (s j) τ β) ∧ ((∀ᶠ i in late, ∃ τ β, IsLeft A N Q i ε (s k) τ β) → j = k) := fun k =>
    (em _).elim (⟨k, ·, fun _ => rfl⟩) fun n => h.exists.imp fun _ => (⟨·, (n · |>.elim)⟩)
  choose j good same using this
  have pad D : Tendsto (A.variety.pad D) late (A.variety.sections D) :=
    Chart.Maps.tendsto_pad (f := .id E) ⟨fun _ => rfl, A.axioms.narrow.congr fun _ => (Set.image_id _).symm⟩ D
  have inst (Z : Pads K E) : (Z.sections N ×ˢ Z.sections Q).IsCountablyGenerated := inferInstance
  specialize inst A.variety.toPads
  have ne k := nonempty_subtype.2 (good k).exists
  obtain ⟨i, t⟩ := Free.exists_tendsto (l := late) (fun k (i : {i // ∃ τ β, IsLeft A N Q i ε (s (j k)) τ β}) => (A.variety.pad N i, A.variety.pad Q i))
    fun V (m : V ∈ A.variety.sections N ×ˢ A.variety.sections Q) => .of_forall fun k => let ⟨i, a, b⟩ := ((good k).and (((pad N).prodMk (pad Q)).eventually_mem m)).exists; ⟨⟨i, a⟩, b⟩
  choose τ β f using fun k => (i k).2
  have : ∀ k, ∃ a c, IsComb K (F := F) (A.variety.pad N (i k)) a ∧ τ k = a + emb K F c := fun k => by
    obtain ⟨c, b, m, e⟩ := (f k).den
    rw [Submodule.span_union] at m
    obtain ⟨b, o, _, n, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 n
    exact ⟨_, c * x.unop, ⟨c, b, o, rfl⟩, by rw [← e, mul_add, map_mul]; exact congrArg (_ + _ * ·) (one_mul _)⟩
  choose a c m e using this
  refine ⟨.mk late τ, _, ?_, mk_comb_mem A t.snd (f · |>.num), (Pi.isUnit_iff.2 (f · |>.unit)).map _, ?_⟩
  · rw [show τ = a + (emb K F <| c ·) from funext e, map_add, ← emb_mk]
    exact add_mem (mk_comb_mem A t.fst m) (A.variety.𝒜_mono z (A.variety.const_mem _))
  rw [← map_mul, ← map_sub]
  exact le_of_tendsto (UltraPower.tendsto_rank ..) (h.mono fun k g => by simpa [same k g] using (f k).near)

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {D : P → ℝ} {ε : ℝ}

theorem inv_mem_sec {τ : Y.Ringˣ} (m : τ.1 ∈ Y.all.sec 0) : τ⁻¹.1 ∈ Y.all.sec 0 := (Tower.mem_sec Y.tower.zero).2 fun R N (n : X.Near R N) => by
  have z := (Free.defect_inv n.1 τ).trans_le (Free.defect_le m R R)
  have := Free.tendsto_defect n n τ⁻¹.1 1
  simp only [zero_add, Rk.self, nonpos_iff_eq_zero, Free.defect] at z
  simpa only [Tower.Almost, Pi.one_apply, Pi.zero_apply, zero_add, show ∀ n, (Y.variety n).act 1 = .id from fun _ => LinearMap.ext (one_smul _), map_one,
    Module.End.one_eq_id, Submodule.map_id, z] using this

variable (X) in
structure AreNear (D : P → ℝ) (ε : ℝ) (n : ℕ) (N Q : Val (X.E n) → ℝ) : Prop where
  polytope : IsPolytope N ∧ IsPolytope Q
  nonneg : 0 ≤ N
  den (p : P) : |N (X.val n p)| ≤ ε * X.weak p
  num (p : P) : |Q (X.val n p) - D p| ≤ ε * X.weak p

theorem eventually_isLeft (c : IsConvex D) {s : ℕ → ℕ → Y.F} (m : (fun n => UltraPower.mk late (s n)) ∈ Y.all.sec D) (p : 0 < ε) :
    ∀ᶠ n in late, ∃ N Q, AreNear X D ε n N Q ∧ ∀ᶠ k in late, ∀ᶠ i in late, ∃ τ β, IsLeft ((X.chart n).map Y.change) N Q i ε (s n k) τ β := by
  have p' : 0 < ε / 4 := by positivity
  have small {U} (u : IsConvex U) : ∃ t : ℚ, 0 < (t : ℝ) ∧ ∀ p, |t * U p| ≤ ε / 4 * X.weak p := by
    obtain ⟨M, z, l⟩ := X.exists_le_weak u
    refine (exists_rat_btwn (div_pos p' z)).imp fun t h => ⟨h.1, fun x => ?_⟩
    have := X.weak_pos x; have := h.1
    grw [abs_mul, abs_of_pos h.1, l, ← mul_assoc, (lt_div_iff₀ z).1 h.2]
  obtain ⟨u, z, l⟩ := small X.isConvex_first
  have big := X.isBig_first.smul z
  obtain ⟨⟨Q, q⟩, N, n⟩ := And.intro (X.exists_near c) (X.exists_near big.convex)
  replace n := sup_of_le_left big.nonneg ▸ n.sup .zero
  have pos : 0 ≤ N ⊔ 0 := le_sup_right
  generalize N ⊔ 0 = N at n pos
  filter_upwards [Transport.eventually_left q n big.pos (s := fun _ : Unit => s) (fun _ => m) p, q.lim _ p', n.lim _ p'] with k h a b
  obtain ⟨t, y, e⟩ := small (X.isConvex (X.chart k).polytope)
  refine ⟨N k, Q k + N k + (t : ℝ) • (X.chart k).H, ⟨⟨n.2 k, ((q.2 k).add (n.2 k)).add ((X.chart k).polytope.ratCast_smul (mod_cast y.le))⟩, pos k, fun x => ?_, fun x => ?_⟩,
    (h t y).mono fun _ h => h.mono fun _ ⟨τ, a, b, c⟩ => let ⟨β, m, l⟩ := c (); ⟨τ, β, a, ⟨1, β, m, by simp⟩, b, l⟩⟩
  all_goals
    simp only [abs_le, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at a b e l ⊢
    constructor <;> linarith [a x, b x, e x, l x]

theorem fn_mem_sections_of_isLeft (c : IsConvex D) {s : ℕ → ℕ → Y.F}
    (h : ∀ ε > 0, ∀ᶠ n in late, ∃ N Q, AreNear X D ε n N Q ∧ ∀ᶠ k in late, ∀ᶠ i in late, ∃ τ β, IsLeft ((X.chart n).map Y.change) N Q i ε (s n k) τ β) :
    Y.fn (fun n => .mk late (s n)) ∈ Y.secs D := by
  obtain ⟨J, top, h⟩ := Tower.exists_slow (F := fun n j => ∃ (N Q : _) (τ β : UltraPower Y.F late), (IsPolytope N ∧ IsPolytope Q) ∧ τ ∈ (Y.variety n).𝒜 N ∧ β ∈ (Y.variety n).𝒜 Q ∧ IsUnit τ ∧
      (0 < j → AreNear X D (j : ℝ)⁻¹ n N Q ∧ ‖τ * .mk late (s n) - β‖ ≤ (j : ℝ)⁻¹))
    (fun n => ⟨0, 0, 1, 0, ⟨.zero, .zero⟩, by simpa using (Y.variety n).const_mem 1, zero_mem _, isUnit_one, nofun⟩) fun j =>
    (h (max j 1 : ℕ)⁻¹ (by positivity)).mono fun n ⟨N, Q, a, k⟩ => let ⟨τ, β, x, y, u, l⟩ := exists_chart _ a.nonneg k
      ⟨N, Q, τ, β, a.1, x, y, u, fun z => max_eq_left (show 1 ≤ j from z) ▸ ⟨a, l⟩⟩
  choose N Q τ β poly x y u l using h
  have lim {ε : ℝ} (p : 0 < ε) := (top.eventually_gt_atTop 0).and (top.eventually ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const p))
  have n : X.Near 0 N := ⟨(Summit.Model.Near.zero (X := X)).1, (poly · |>.1), fun ε p => (lim p).mono fun n k q => by
    simpa using ((l n k.1).1.den q).trans (mul_le_mul_of_nonneg_right k.2 (X.weak_pos q).le)⟩
  have q : X.Near D Q := ⟨c, (poly · |>.2), fun ε p => (lim p).mono fun n k q => ((l n k.1).1.num q).trans (mul_le_mul_of_nonneg_right k.2 (X.weak_pos q).le)⟩
  obtain ⟨σ, rfl⟩ : IsUnit (M := Y.Ring) τ := Pi.isUnit_iff.2 u
  have e : Y.fn (σ.1 * fun n => UltraPower.mk late (s n)) = Y.fn β := (UltraPower.mk_eq_mk late).2 <| Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p =>
    (lim p).mono fun n k => by simpa using (l n k.1).2.trans k.2
  exact ⟨σ⁻¹.1 * β, zero_add D ▸ Y.all.mul (inv_mem_sec ((Tower.mem_sec (T := Y.tower) n).2 (.of_mem x))) ((Tower.mem_sec (T := Y.tower) q).2 (.of_mem y)),
    show Y.fn _ = _ by rw [map_mul, ← e, ← map_mul, σ.inv_mul_cancel_left]⟩

end FormsAsCovers.Summit.Robustness.Link
