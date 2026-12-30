import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.ApproximateSections

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite
open Submodule (span)
open scoped Pointwise

namespace Free
variable {K K₀ E E' I β : Type} [OpField K] [OpField K₀] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E']

theorem exists_tendsto {α : I → Type} [∀ i, Nonempty (α i)] {l : Filter I} [u : Unbounded l] {ℓ : Filter β} [ℓ.IsCountablyGenerated] (f : ∀ i, α i → β)
    (h : ∀ V ∈ ℓ, ∀ᶠ i in l, ∃ x, f i x ∈ V) : ∃ x : ∀ i, α i, Tendsto (fun i => f i (x i)) l ℓ := by
  classical
  obtain ⟨⟨V, b⟩, N, top⟩ := And.intro ℓ.exists_antitone_basis u.out
  refine ⟨fun i => Classical.epsilon fun x => f i x ∈ V (Nat.findGreatest (∃ x, f i x ∈ V ·) (N i)), b.1.tendsto_right_iff.2 fun j _ => ?_⟩
  filter_upwards [top.eventually_ge_atTop j, h _ (b.mem j)] with i l e
  exact b.2 (Nat.le_findGreatest l e) (Classical.epsilon_spec (Nat.findGreatest_spec (P := (∃ x, f i x ∈ V ·)) l e))

instance : Unbounded (tripleUltrafilter : Filter (ℕ × ℕ × ℕ)) := ⟨_, tendsto_stage.mono_right Nat.hyperfilter_le_atTop⟩

variable {X : Pads K E} {Z : Pads K₀ E'} {i : Z.F →ₒ X.F} {f : E →+ E'}

variable (X Z i) in
def IsSlow (D : Val E' → ℝ) (p : X.Lim) : Prop :=
  ∃ (a : ℕ → X.F) (N : ℕ → Set Z.F), .mk late a = p ∧ Tendsto N late (Z.sections D) ∧ ∀ k, a k ∈ span Kᵐᵒᵖ (i '' N k)

theorem eventually_copy {D U} (u : U ∈ Z.sections D) : ∀ᶠ N in Z.sections D, ∀ g : 𝔖, (g • ·) '' N ∈ U := by
  filter_upwards [Z.eventually_span u, Z.eventually_finite D] with N h f g using h g⁻¹ _ (f.image _) (by simpa only [Set.image_image, inv_smul_smul, Set.image_id'] using Submodule.subset_span)

theorem exists_copies {N N₀} {a σ y : X.F} {g : 𝔖} (mσ : σ ∈ span Kᵐᵒᵖ (i '' N₀)) (unit : IsUnit σ) (m : ev a * od σ ∈ span Kᵐᵒᵖ ((g • ·) '' (i '' N)) ⊔ ideal K y) :
    ∃ γ δ : 𝔖, ∃ b ∈ span Kᵐᵒᵖ (i '' ((γ • ·) '' N)), ∃ σ ∈ span Kᵐᵒᵖ (i '' ((δ • ·) '' N₀)), IsUnit σ ∧ ‖a * σ - b‖ ≤ ‖y‖ := by
  obtain ⟨b, mb, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨γ, ea : ev a = _⟩ := exists_move_eq TestsBoundedBy.even a
  obtain ⟨δ, eσ : od σ = _⟩ := exists_move_eq TestsBoundedBy.odd σ
  refine ⟨γ⁻¹ * g, γ⁻¹ * δ, γ⁻¹ • b, by simpa only [Set.image_image, map_smul, mul_smul] using copy_mem_span γ⁻¹ mb, (γ⁻¹ * δ) • σ,
    by simpa only [Set.image_image, map_smul] using copy_mem_span (γ⁻¹ * δ) mσ, by simpa [isUnit_iff_rank] using unit, ?_⟩
  rw [mul_smul, ← rank_smul γ, smul_sub, smul_mul', smul_inv_smul, smul_inv_smul, ← ea, ← eσ, ← e, add_sub_cancel_left]
  exact rank_mul_le_left ..

section
variable (h : X.Axioms) (pad : ∀ D, ∃ A : ℕ → Set Z.F, Tendsto A late (Z.sections fun G => D (G.comp f)) ∧ ∀ j, X.pad D j = i '' A j) {D : Val E → ℝ}
include h pad

theorem eventually_pads {U U₀} (u : U ∈ Z.sections fun G => D (G.comp f)) (u₀ : U₀ ∈ Z.sections 0) {ε : ℝ} (p : 0 < ε) : ∀ᶠ S in X.sections D, ∀ a ∈ S,
    ∃ N ∈ U, ∃ N₀ ∈ U₀, ∃ b ∈ span Kᵐᵒᵖ (i '' N), ∃ σ ∈ span Kᵐᵒᵖ (i '' N₀), IsUnit σ ∧ ‖a * σ - b‖ ≤ ε := by
  have one : ∀ᶠ N in Z.sections 0, ∀ g : 𝔖, (g • ·) '' (N ∪ 1) ∈ U₀ :=
    ((Z.tendsto_union (D := 0)).eventually (eventually_copy u₀)).curry.mono fun N m => Z.one_mem_sections (U := {M | ∀ g : 𝔖, (g • ·) '' (N ∪ M) ∈ U₀}) m
  obtain ⟨r, u, u₀, z : 0 < r⟩ := ((Z.eventually_mem_sections (eventually_copy u)).and ((Z.eventually_mem_sections one).and eventually_mem_nhdsWithin)).exists
  obtain ⟨n, le⟩ := Z.exists_le (X.polytope.comp f)
  obtain ⟨t, pos, lt⟩ := exists_pos_mul_lt z (n : ℝ)
  replace le (G : Val E') : t * X.H (G.comp f) ≤ r * Z.H G := by nlinarith [Z.H_nonneg G, show X.H (G.comp f) ≤ n * Z.H G from le G]
  obtain ⟨⟨A, tA, eA⟩, B, tB, eB⟩ := And.intro (pad (D + t • X.H)) (pad (t • X.H))
  have a : (fun G => (D + t • X.H) (G.comp f)) ≤ (fun G => D (G.comp f)) + r • Z.H := fun G => by simpa using le G
  have b : (fun G => (t • X.H) (G.comp f)) ≤ 0 + r • Z.H := fun G => by simpa using le G
  replace tA : ∀ᶠ j in late, ∀ g : 𝔖, (g • ·) '' A j ∈ U := tA (Z.sections_mono a u)
  replace tB : ∀ᶠ j in late, ∀ g : 𝔖, (g • ·) '' (B j ∪ 1) ∈ U₀ := tB (Z.sections_mono b u₀)
  filter_upwards [h.eventually_denominator D pos p] with S e a m
  obtain ⟨j, ⟨σ, mσ, unit, g, y, small, e⟩, mA, mB⟩ := (e.and (tA.and tB)).exists
  obtain ⟨γ, δ, b, mb, σ, mσ, unit, l⟩ := exists_copies (i := i) (N₀ := B j ∪ 1) (by rwa [Set.image_union, Set.image_one, map_one, ← eB]) unit (eA j ▸ e a m)
  exact ⟨_, mA γ, _, mB δ, b, mb, σ, mσ, unit, l.trans small⟩

theorem exists_slow {s} (m : s ∈ X.𝒜 D) : ∃ p q, IsSlow X Z i (fun G => D (G.comp f)) p ∧ IsSlow X Z i 0 q ∧ IsUnit q ∧ s * q = p := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late s
  let S := {x : Set Z.F × X.F // x.2 ∈ span Kᵐᵒᵖ (i '' x.1)}
  have : Nonempty (S × {x : S // IsUnit x.1.2}) := let o : S := ⟨(1, 1), Submodule.subset_span (by simp)⟩; ⟨o, o, isUnit_one⟩
  obtain ⟨x, lim⟩ := exists_tendsto (l := late.1) (ℓ := Z.sections (fun G => D (G.comp f)) ×ˢ Z.sections 0 ×ˢ 𝓝 0)
    (fun k (x : S × {x : S // IsUnit x.1.2}) => (x.1.1.1, x.2.1.1.1, a k * x.2.1.1.2 - x.1.1.2)) fun V v => by
    obtain ⟨⟨U, U₀, ε⟩, ⟨u, u₀, p⟩, sub⟩ := ((basis_sets _).prod ((basis_sets _).prod Metric.nhds_basis_closedBall)).mem_iff.1 v
    filter_upwards [(h.mk_mem_iff.1 m).eventually (eventually_pads h pad u u₀ p)] with k e
    obtain ⟨N, u, N₀, u₀, b, mb, σ, mσ, unit, l⟩ := e _ rfl
    exact ⟨(⟨(N, b), mb⟩, ⟨⟨(N₀, σ), mσ⟩, unit⟩), sub ⟨u, u₀, mem_closedBall_zero_iff.2 l⟩⟩
  refine ⟨_, _, ⟨_, _, rfl, lim.fst, fun k => (x k).1.2⟩, ⟨_, _, rfl, lim.snd.fst, fun k => (x k).2.1.2⟩, (Pi.isUnit_iff.2 fun k => (x k).2.2).map _, ?_⟩
  rw [← sub_eq_zero, ← map_mul, ← map_sub]; exact (UltraPower.mk_eq_zero late).2 lim.snd.snd

end

theorem IsSlow.mem {Z : Pads K E'} {D p} : IsSlow Z Z (.id _) D p → p ∈ Z.𝒜 D := by
  rintro ⟨a, N, rfl, t, m⟩
  exact Z.mk_mem fun U u => (t.eventually (Z.eventually_span u)).mono fun k h => h 1 _ (by simp) (by simpa using Submodule.span_mono (Set.image_id _).le (m k))

theorem map_Γ_eq (h : X.Axioms) {f : X.Amb →ₗ[(Values K)ᵐᵒᵖ] X.Amb} (i : Function.Injective f) {D} (l : (X.Γ D).map f ≤ X.Γ D) : (X.Γ D).map f = X.Γ D := by
  have := X.saturated_bot.sup_of_field ((h.fg_Γ D).map f)
  rw [sup_bot_eq] at this
  exact this.eq_of_le l bot_le (by rw [Rk.map_bot, LinearMap.ker_eq_bot.2 i]) (Rk_ne_top ((h.fg_Γ D).map f) _)

end Free

section
variable {K F K' F' K'' F'' E E' : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [OpField K'] [OpField F'] [Consts K' F'] [HasPoints K' F']
  [OpField K''] [OpField F''] [Consts K'' F''] [HasPoints K'' F''] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {d d' : ℕ} {A : Chart K F E d} {f : E →+ E'}

theorem Chart.Maps.map {B : Chart K' F' E' d'} {c : Change K F K' F'} (h : A.Maps B c.hom f) (e : Change K' F' K'' F'') : (A.map (c.trans e)).Maps (B.map e) id f :=
  ⟨fun φ => congrArg e.hom (h.x φ), (((B.change e).tendsto_sections 0).comp h.base).congr fun n => (Set.image_image e.hom c.hom (A.base n)).trans (Set.image_id _).symm⟩

theorem Chart.Maps.tendsto_pad {B : Chart K F E' d'} (h : A.Maps B id f) (D) : Tendsto (A.variety.pad D) late (B.variety.sections fun G => D (G.comp f)) := by
  refine B.variety.tendsto_sections.2 ⟨.of_forall (A.variety.finite_pad D), fun t p ε q => ?_⟩
  filter_upwards [h.base.eventually (B.variety.eventually_excess 0 ((fun G => D (G.comp f)) + t • B.H) p q)] with n k
  filter_upwards [k, (A.finite_grid n D).eventually_all.2 fun φ _ => B.mem_grid (f φ)] with i k g
  refine (excess_mono le_rfl (tens_subset.2 ?_) (Set.image_mono (B.variety.pad_mono fun G => by dsimp; linarith))).trans k
  rintro _ ⟨_, ⟨φ, m, rfl⟩, b, j, rfl⟩ z k
  refine mem_tens.2 ⟨b, ⟨b, j, rfl⟩, _, B.variety.x_mul_mem (g φ m) k fun G => add_le_add (m.2 (G.comp f)) le_rfl, ?_⟩
  rw [show A.variety.x φ = B.variety.x (f φ) from h.x φ]
  simp only [map_mul, B.variety.ev_x, B.variety.oddEmbedding_variety_scalar, ← mul_assoc, (B.variety.commute_x (f φ) (ev b)).eq]

theorem Chart.Maps.mem {B : Chart K F E' d'} (h : A.Maps B id f) {D s} (m : s ∈ A.variety.𝒜 D) : s ∈ B.variety.𝒜 fun G => D (G.comp f) := fun R ξ k => by
  obtain ⟨_, q, a, b, u, rfl⟩ := Free.exists_slow (X := A.variety.toPads) (Z := B.variety.toPads) (i := .id F) A.axioms (fun D => ⟨_, h.tendsto_pad D, fun _ => (Set.image_id _).symm⟩) m
  obtain ⟨η, k', rfl⟩ := (Free.map_Γ_eq B.axioms (Sheaf.Ring.injective_act B.variety u) (D := R)
    (by simpa using Sheaf.Ring.map_act_le B.variety (Free.IsSlow.mem (Z := B.variety.toPads) b) R)).ge k
  exact Set.mem_of_eq_of_mem (mul_smul ..).symm (Free.IsSlow.mem (Z := B.variety.toPads) a R η k')

end

namespace Model.Over
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {D : P → ℝ}

theorem mem_of_chart {n Q} (q : IsPolytope Q) {s} (m : s ∈ (Y.variety n).𝒜 Q) : (fun _ => s) ∈ Y.all.sec (Q ∘ X.val n) := by
  have this (k) : ∃ R, IsPolytope R ∧ (n ≤ k → R ∘ X.val k = Q ∘ X.val n ∧ s ∈ (Y.variety k).𝒜 R) := by
    by_cases l : n ≤ k
    · obtain ⟨f, h, e⟩ := X.mono l
      exact ⟨_, q.comp f, fun _ => ⟨funext fun p => congrArg Q (e p), (Chart.Maps.map (c := .id ..) h Y.change).mem m⟩⟩
    · exact ⟨0, .zero, (absurd · l)⟩
  choose R r h using this
  have e := (eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop
  exact (Tests.Tower.mem_sec (T := Y.tower) (Near.of_eq r (e.mono fun k l => (h k l).1))).2 fun _ _ _ =>
    tendsto_const_nhds.congr' (e.mono fun k l => (Rk.eq_zero (Tests.Sec.map_le_Γ (h k l).2 _)).symm)

variable (Y) in
abbrev embed : Y.F →ₒ Y.Fn := (UltraPower.diag late).comp (UltraPower.diag late)

variable (Y) in
def secs (D : P → ℝ) : Submodule Y.Cᵐᵒᵖ Y.Fn := ⟨((Y.all.sec D).map Y.fn.toAddMonoidHom).toAddSubmonoid, by
  rintro c _ ⟨s, m, rfl⟩
  obtain ⟨a, e⟩ := UltraPower.mk_surjective late c.unop
  exact ⟨s * Y.const a, add_zero D ▸ Y.all.mul m (Free.const_mem Y a), (map_mul Y.fn ..).trans (by rw [fn_const, e]; rfl)⟩⟩

theorem eventually_cleared {n Q} (q : IsPolytope Q) {t : ℚ} (pos : 0 < t) {ε : ℝ} (p : 0 < ε) : ∀ᶠ N in (Y.variety n).sections Q, ∀ T : Set Site, T.Countable →
    ∃ σ ∈ Y.secs ((t : ℝ) • (X.chart n).H ∘ X.val n), IsUnit σ ∧ Lies Tᶜ σ ∧ ∃ y, ‖y‖ ≤ ε ∧
      ∀ a ∈ span Y.Cᵐᵒᵖ (Y.embed '' N), σ * a ∈ Y.secs (Q ∘ X.val n + (t : ℝ) • (X.chart n).H ∘ X.val n) ⊔ ideal Y.C y := by
  filter_upwards [(Y.variety n).axioms.eventually_move Q (Rat.cast_pos.2 pos) p, (Y.variety n).eventually_finite Q] with N ⟨σ, m, u, y, l, h⟩ f T c
  have poly := (X.chart n).polytope.ratCast_smul pos.le
  obtain ⟨g, fix, off⟩ : ∃ g : 𝔖, (∀ s ∈ N, g • ev s = s) ∧ Lies Tᶜ (g • od σ) := by
    obtain ⟨S, k, lies⟩ := exists_lies_all f.countable
    obtain ⟨g, e⟩ := Site.exists_extend (k.union c) TestsBoundedBy.even.injective.injOn
    exact ⟨g⁻¹, fun s m => inv_smul_eq_iff.2 (move_eq _ (lies s m) fun t m => e t (.inl m)), ((lies_range_odd_oddEmbedding σ).image _).mono (Set.image_subset_iff.2 fun t o m =>
      disjoint_halves.notMem_of_mem_right o ⟨_, (e _ (.inr m)).symm.trans (by simp)⟩)⟩
  refine ⟨UltraPower.diag late (g • od σ), ⟨_, mem_of_chart poly ((Y.variety n).copy_mem g ((Y.variety n).axioms.move_mem _ m)), rfl⟩,
    by simpa [isUnit_iff_rank] using u, OpHom.lies_iff _ |>.2 off, UltraPower.diag late (g • y), by simpa, fun a m => ?_⟩
  refine Submodule.mem_comap (f := lmul Y.C _).1 (Submodule.span_le.2 ?_ m)
  rintro _ ⟨s, i, rfl⟩
  obtain ⟨β, m, w, e⟩ := h s i
  refine Submodule.mem_sup.2 ⟨UltraPower.diag late (g • β), ⟨_, mem_of_chart (q.add poly) ((Y.variety n).copy_mem g m), rfl⟩, _, ⟨UltraPower.diag late (g • w), rfl⟩, ?_⟩
  rw [← map_mul, ← map_add, ← smul_mul', ← e, ← smul_add, add_sub_cancel, (commute_evenEmbedding_oddEmbedding ..).eq, smul_mul', map_mul, ← map_ev,
    ← map_smul (UltraPower.diag (F := Y.F) late) g, fix s i]; rfl

theorem eventually_nearby {n Q} (q : IsPolytope Q) {V} (v : V ∈ Y.nearby (Q ∘ X.val n)) :
    ∀ᶠ N in (Y.variety n).sections Q, ∀ a ∈ span Y.Cᵐᵒᵖ (Y.embed '' N), a ∈ V := by
  refine mem_bind'.1 (nearby_of_fractions (l := ((Y.variety n).sections Q).bind fun N => 𝓟 (span Y.Cᵐᵒᵖ (Y.embed '' N))) (a := id) (X.isConvex q) (fun U u V v ε p => ?_) v)
  have c := X.isConvex (X.chart n).polytope
  obtain ⟨k, u, v, z⟩ := (tendsto_inv_nat.eventually ((eventually_mem_nearby (Divisors.unit_mem (zero_mem _)) c u).and
    ((eventually_mem_nearby (X.isConvex q) c v).and self_mem_nhdsWithin))).exists
  refine eventually_bind.2 ((eventually_cleared q (t := (k : ℚ)⁻¹) (by simpa using z) p).mono fun N h a m => ?_)
  obtain ⟨_, ⟨σ, mσ, rfl⟩, ⟨w, e⟩, -, y, l, h⟩ := h ∅ Set.countable_empty
  obtain ⟨_, ⟨β, mβ, rfl⟩, _, ⟨x, rfl⟩, k⟩ := Submodule.mem_sup.1 (h a m)
  push_cast at mσ mβ
  refine ⟨w, e ▸ nearby_sec (l := pure σ) (s := id) (by rwa [zero_add]) u, Y.fn β, nearby_sec (l := pure β) (s := id) mβ v, ↑w⁻¹, by simp [p.le], .inr ?_⟩
  rw [← rank_unit_mul w.isUnit, mul_sub, w.mul_inv_cancel_left, e]
  exact (congrArg norm (sub_eq_of_eq_add' k.symm)).trans_le ((rank_mul_le_left ..).trans l)

variable (Y) in
def IsSlow (n : ℕ) (Q : Val (X.E n) → ℝ) (a : ℕ × ℕ → Y.Fn) : Prop :=
  ∃ N : ℕ → Set Y.F, Tendsto N late ((Y.variety n).sections Q) ∧ ∀ q, a q ∈ span Y.Cᵐᵒᵖ (Y.embed '' N q.1)

theorem exists_slow {n Q s} (m : s ∈ (Y.flat.variety n).𝒜 Q) : ∃ p q, Y.IsSlow n Q p ∧ Y.IsSlow n 0 q ∧ IsUnit (mk₂ q) ∧ s * mk₂ q = mk₂ p := by
  let i := (UltraPower.diag late).comp Y.embed
  have lift {N a} (m : a ∈ span Y.flat.Kᵐᵒᵖ (i '' N)) : ∃ b, .mk late b = a ∧ ∀ j, b j ∈ span Y.Cᵐᵒᵖ (Y.embed '' N) := by
    induction m using Submodule.span_induction with
    | mem _ h => obtain ⟨s, m, rfl⟩ := h; exact ⟨fun _ => Y.embed s, rfl, fun _ => Submodule.subset_span ⟨s, m, rfl⟩⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h k => obtain ⟨b, rfl, h⟩ := h; obtain ⟨c, rfl, k⟩ := k; exact ⟨b + c, map_add .., fun j => add_mem (h j) (k j)⟩
    | smul c _ _ h =>
      obtain ⟨b, rfl, h⟩ := h
      obtain ⟨a, e⟩ := UltraPower.mk_surjective late c.unop
      exact ⟨b * fun j => emb _ _ (a j), by rw [map_mul, ← emb_mk, e]; rfl, fun j => Submodule.smul_mem _ (op (a j)) (h j)⟩
  have slow {Q p} : Free.IsSlow (Y.flat.variety n).toPads (Y.variety n).toPads i Q p → ∃ a, mk₂ a = p ∧ Y.IsSlow n Q a := by
    rintro ⟨a, N, rfl, t, m⟩
    choose b e m using fun k => lift (m k)
    exact ⟨b.uncurry, congrArg (UltraPower.mk late) (funext e), N, t, fun _ => m _ _⟩
  obtain ⟨p, q, a, b, h⟩ := Free.exists_slow (Z := (Y.variety n).toPads) (i := i) (f := .id _) (Y.flat.variety n).axioms (fun D => ⟨_, (Y.variety n).tendsto_pad D, fun j =>
    ((X.chart n).pad_map (K := X.k) _ D j).trans (.trans (Set.image_image i Y.change.hom _).symm (congrArg _ ((X.chart n).pad_map (K := X.k) _ D j).symm))⟩) m
  obtain ⟨⟨p, rfl, a'⟩, q, rfl, b'⟩ := And.intro (slow a) (slow b)
  exact ⟨p, q, a', b', h⟩

theorem IsSlow.tendsto {n Q a} (q : IsPolytope Q) : Y.IsSlow n Q a → Tendsto a iteratedPairUltrafilter (Y.nearby (Q ∘ X.val n)) := fun ⟨_, t, m⟩ _ v =>
  ((t.comp tendsto_fst_pairFilter).eventually (eventually_nearby q v)).mono fun q h => h _ (m q)

theorem nearby_chart {n Q a} (q : IsPolytope Q) (m : mk₂ a ∈ (Y.flat.variety n).𝒜 Q) : Tendsto a iteratedPairUltrafilter (Y.nearby (Q ∘ X.val n)) := by
  obtain ⟨p, σ, h, k, u, e⟩ := exists_slow m
  obtain ⟨r, i⟩ := mk₂_surjective.exists.1 u.exists_right_inv
  have inv := nearby_inv (b := r) (k.tendsto (Q := 0) .zero) ((mk₂_eq_iff (a := σ * r) (b := 1)).1 (by rwa [RingHom.map_mul, RingHom.map_one]))
  have := nearby_mul (X.isConvex q) (Divisors.unit_mem (zero_mem _)) (h.tendsto q) inv
  rw [add_zero] at this
  exact nearby_congr this ((mk₂_eq_iff (a := p * r) (b := a)).1 (by rw [RingHom.map_mul, ← e, mul_assoc, i, mul_one]))

theorem nearby_terms {Q} (q : X.Near D Q) {s : Y.flat.Ring} (m : ∀ n, s n ∈ (Y.flat.variety n).𝒜 (Q n)) : ∃ a, mk₃ a = Y.flat.fn s ∧ Tendsto a tripleUltrafilter (Y.nearby D) := by
  obtain ⟨a, rfl⟩ := mk₂_surjective.comp_left s
  refine ⟨a.uncurry, rfl, fun V v => ?_⟩
  obtain ⟨δ, p, h⟩ := exists_mem_nearby q.1 v
  exact eventually_threefoldUltrafilter.2 ((q.3 δ p).mono fun n l => nearby_chart (q.2 n) (m n) (h _ (X.isConvex (q.2 n)) fun p => sub_le_iff_le_add'.1 (le_of_abs_le (l p))))

theorem exists_terms {U Q N} (q : X.Near D Q) (n : X.Near U N) (big : 0 < X.vol U) {s} (m : s ∈ Y.all.sec D) :
    ∃ τ : Y.Ring, (∀ i, τ i ∈ (Y.variety i).𝒜 (N i)) ∧ (∀ i, (s * τ) i ∈ (Y.variety i).𝒜 ((Q + N) i)) ∧ IsUnit (Y.fn τ) := by
  obtain ⟨τ, b, a, k, l, e⟩ := Free.exists_terms (s := s) (g := 1) (q.add n) n big le_rfl
    (by rw [map_one, Module.End.one_eq_id, Submodule.map_id, Rk.eq_zero (Free.map_Γ_le m U)]; exact zero_le)
  exact ⟨τ, a, by rwa [e, one_mul], isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (by simpa using l))⟩

theorem nearby_flat (c : IsConvex D) {s} (m : s ∈ Y.flat.all.sec D) {a : ℕ × ℕ × ℕ → Y.Fn} (e : mk₃ a = Y.flat.fn s) : Tendsto a tripleUltrafilter (Y.nearby D) :=
  nearby_of_fractions c fun U u V v ε p => by
    obtain ⟨t, u, v, z⟩ := ((eventually_mem_nearby (Divisors.unit_mem (zero_mem _)) X.isConvex_first u).and
      ((eventually_mem_nearby c X.isConvex_first v).and self_mem_nhdsWithin)).exists
    obtain ⟨⟨Q, q⟩, N, n⟩ := And.intro (X.exists_near c) (X.exists_near (Divisors.smul_mem z.le X.isConvex_first))
    obtain ⟨τ, mτ, mb, unit⟩ := exists_terms q n (by rw [Free.vol_smul X X.isConvex_first z.le]; exact mul_pos (pow_pos z d) X.vol_first) m
    obtain ⟨⟨σ, eσ, tσ⟩, ⟨β, eβ, tβ⟩, r, i⟩ := And.intro (nearby_terms n mτ) (And.intro (nearby_terms (q.add n) mb) (mk₃_surjective.exists.1 unit.exists_right_inv))
    filter_upwards [tσ (zero_add (t • X.first) ▸ u), tβ v, ((mk₃_eq_iff (a := σ * r) (b := 1)).1 (by rwa [map_mul, map_one, eσ])).eventually_le_const p,
      ((mk₃_eq_iff (a := a) (b := β * r)).1 (by rw [map_mul, eβ, map_mul, mul_assoc, i, mul_one, e])).eventually_le_const p] with j u v h k using ⟨_, u, _, v, _, h, .inl k⟩

end Model.Over
end FormsAsCovers.Summit
