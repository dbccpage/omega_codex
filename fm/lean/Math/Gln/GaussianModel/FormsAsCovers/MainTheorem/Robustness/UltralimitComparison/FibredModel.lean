import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.OddVectors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FreeModuleLimitLengths

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Model.Over Diagonal
open FormsAsCovers.Blur.True (Tower Polarised Close)
open Grand.Variety (emb Consts late ev od excess tens ideal)
open Submodule (span subset_span)
open QuaternionForms (Rk)
open scoped ENNReal Pointwise
variable {P I K : Type} [Divisors P] {d e : ℕ} {X : Summit.Model P d} (B : Fibration X) [OpField K] (Y : Polarised K Unit e) (Z : Widths X) {ε δ r : ℝ}
local notation "𝔽" => X.self.Fn

structure Inside where
  hom : Y.F →ₒ X.F
  legs : K →ₒ B.Ω
  small : X.k →ₒ K
  hom_emb (c) : hom (emb K Y.F c) = emb B.Ω X.F (legs c)
  legs_small (c) : legs (small c) = emb X.k B.Ω c
  hull : ∀ᶠ i in late, ∀ t, ∀ Λ > 0, excess K Λ (Y.tower.pad t i) ∅ ≤ excess B.L Λ (hom '' Y.tower.pad t i) ∅

def Widths.Absorbs : Prop := ∀ ⦃D⦄, IsPolytope D → ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (fun p => D ((X.val B.stage p).comp B.exp)) ≤ ε • Z.W j

variable {B Y Z}

theorem Widths.Absorbs.pad (h : Z.Absorbs B) {D} (q : IsPolytope D) (p : 0 < ε) : ∀ᶠ i in late, Z.Gen ε 0 (X.self.embed.comp (emb B.Ω X.F) '' B.chart.variety.pad D i) := by
  have maps : (B.chart.map (.same _ B.tower)).Maps (X.chart B.stage) id B.exp := ⟨B.maps.x, by simpa using! B.maps.base⟩
  refine ((((maps.tendsto_pad D).congr (B.chart.pad_map (K := X.k) (K' := X.k) (emb B.Ω X.F) D)).mono_right (X.sections_le_systems (q.comp B.exp))).eventually (X.eventually_isSystem _ (half_pos p))).mono fun i ⟨f, k⟩ => ?_
  replace f := f.image X.self.embed
  rw [Set.image_image] at k f
  refine ⟨f, (h q _ (half_pos p)).mono fun j l => ?_⟩
  have a := smul_le_smul_of_nonneg_left (Z.le j) (half_pos p).le
  exact k.weaken (half_le_self p.le) (a.trans (smul_le_smul_of_nonneg_right (half_le_self p.le) (Z.nonneg j))) ((add_le_add l a).trans (by simp [← add_smul]))

theorem close_embed {k K' F F' : Type} [OpField k] [OpField K'] [OpField F] [OpField F'] [Consts k F] [Consts K' F'] (ψ : k →+* K') (φ : F →+* F')
    (h : ∀ a, φ (emb k F a) = emb K' F' (ψ a)) {S S'} : Close k δ r S S' → Close K' δ r (φ '' S) (φ '' S') := .imp_right fun ⟨y, a, b⟩ => ⟨φ y, by simpa,
  (Variety.Rk_image_le ψ φ.toAddMonoidHom (by simp [h]) S fun _ m => let ⟨u, i, v, j, e⟩ := Submodule.mem_sup.1 m
    Submodule.mem_sup.2 ⟨_, Variety.map_mem_span ψ φ.toAddMonoidHom (by simp [h]) i, _, map_dvd φ j, by simp [← e]⟩).trans b⟩

theorem embed_emb (a) : X.self.embed (emb X.k X.F a) = emb X.self.C 𝔽 (.diag late (.diag late a)) :=
  ((UltraPower.map_diag ..).trans (congrArg _ (UltraPower.map_diag ..))).symm

theorem Among.mono {F : Type} [OpField F] {A A' : Set F} (l : ε ≤ δ) : Among ε A A' → Among δ A A' | ⟨y, a, h⟩ => ⟨y, a.trans l, h⟩

theorem Among.tens {F : Type} [OpField F] {A A' W W' : Set F} : Among ε A A' → Among δ W W' → Among (ε + δ) (tens A W) (tens A' W')
  | ⟨y, a, h⟩, ⟨z, b, k⟩ => by
    obtain ⟨w, x₁, x₂, l⟩ := Variety.exists_gcd (ev y) (od z)
    refine ⟨w, l.trans (by simpa using add_le_add a b), ?_⟩
    rintro _ ⟨_, ⟨s, i, rfl⟩, _, ⟨t, j, rfl⟩, rfl⟩
    obtain ⟨⟨s', i, h⟩, t', j, k⟩ := And.intro (h s i) (k t j)
    refine ⟨ev s' * od t', i.elim (by simp +contextual) fun i => j.imp (by simp +contextual) fun j => Set.mul_mem_mul ⟨_, i, rfl⟩ ⟨_, j, rfl⟩, ?_⟩
    convert dvd_add (((Dvd.intro _ x₁).trans (map_dvd ev h)).mul_right (od t)) (((Dvd.intro _ x₂).trans (map_dvd od k)).mul_right (ev s')) using 1
    rw [← (Variety.evenEmbedding_apart_oddEmbedding ..).commute.eq]; simp only [map_sub]; noncomm_ring

theorem Among.map {F : Type} [OpField F] {A A' : Set F} (φ : F →+* F) : Among ε A A' → Among ε (φ '' A) (φ '' A')
  | ⟨y, a, h⟩ => ⟨φ y, by simpa, Set.forall_mem_image.2 fun s m => let ⟨t, i, d⟩ := h s m; ⟨φ t, i.imp (by simp +contextual) (⟨t, ·, rfl⟩), map_sub φ .. ▸ map_dvd φ d⟩⟩

theorem Among.refl {F : Type} [OpField F] (A : Set F) : Among 0 A A := ⟨0, by simp, fun a m => ⟨a, .inr m, by simp⟩⟩

variable (B) in
theorem eventually_one_sub_le_excess {b} (pos : 0 < b) (p : 0 < ε) : ∀ᶠ i in late, 1 - ε ≤ excess X.k (B.count b i) (B.chart.variety.pad ((b : ℝ) • B.cube) i) ∅ := by
  have := B.vol_box
  exact Blur.True.stable_lower (B.chart.even _ (B.isPolytope_cube.natCast_smul b)) (by positivity) (B.vol_cube b).ge (sub_lt_self 1 p)

variable (B) in
theorem eventually_keeps (c : B.Ω) (p : 0 < ε) : ∀ᶠ b in atTop, ∀ᶠ i in late, Close X.k ε (B.count b i * (1 + ε)) (B.pad b i) ∅ ∧
    Close X.k ε (B.count b i * ε) (tens {emb B.Ω X.F c} (B.pad b i)) (od '' B.pad b i) := by
  have pv := B.vol_box
  have few : Seeds.HasFewFunctions B.Ω 0 1 {1, emb B.Ω X.F c} := ⟨zero_le_one, 0, by simp, (Rk.mono_left (Submodule.span_le.2 (Set.pair_subset (Submodule.mem_span_singleton_self 1)
    (Submodule.mem_span_singleton.2 ⟨.op c, one_mul _⟩)))).trans ((QuaternionForms.Rk_span_le ..).trans (by simp))⟩
  filter_upwards [few.eventually_long B.tower B.chart B.ratio (Set.toFinite _) (ε := ε / 8) (by positivity) B.isPolytope_cube (r' := (1 + ε / 8) * B.chart.variety.vol B.cube)
    (by gcongr; linarith), eventually_gt_atTop 0] with b h pos
  filter_upwards [h, eventually_one_sub_le_excess B pos (ε := ε / 8) (by positivity)] with i h rich
  have μ := B.count_pos pos i; have fin := B.finite_pad b i
  replace h : Seeds.HasFewFunctions X.k (ε / 8) (B.count b i * (1 + ε / 8)) (tens {1, emb B.Ω X.F c} (B.pad b i)) := h.weaken (by simp) (le_of_eq (by unfold Fibration.count; ring))
  have sub : od '' B.pad b i ⊆ tens {1, emb B.Ω X.F c} (B.pad b i) := Set.subset_mul_right _ ⟨1, by simp⟩
  replace rich := rich.trans (((Change.same (emb B.Ω X.F) B.tower).excess _
    (fin.of_finite_image (emb B.Ω X.F).injective.injOn) _ μ).ge.trans (Variety.excess_image_oddEmbedding fin Set.finite_empty).ge)
  obtain ⟨_, y', n', le'⟩ := h.of ((Seeds.Under.under_move_image TestsBoundedBy.odd fin).left (.of_subset sub))
  obtain ⟨_, y, n, le⟩ := h
  have low := Seeds.le_Rk_mul_image_of_excess μ (Set.image_empty (od (F := X.F)) ▸ rich) 1 y
  simp only [one_mul, Set.image_id', norm_one] at low
  refine ⟨⟨by positivity, y', by linarith, (Rk.anti_right le_sup_right).trans (le'.trans (by gcongr; linarith))⟩, by positivity, y, by linarith, ?_⟩
  replace le := (add_le_add low le_rfl).trans ((Rk.sup_left ..).ge.trans ((Rk.mono_left (sup_le (Submodule.span_mono sub)
    (Submodule.span_mono (Set.mul_subset_mul_right (Set.image_mono (Set.subset_insert ..)))))).trans le))
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 (le.trans (le_trans (ENNReal.ofReal_le_ofReal (by nlinarith)) ENNReal.ofReal_add_le))

def wide : Filter (ℕ × ℕ) := atTop.curry late

instance : wide.NeBot := ⟨fun e => (eventually_curry_iff.1 (e ▸ eventually_bot : ∀ᶠ _ in wide, False)).exists.choose_spec.exists.choose_spec⟩

theorem image_image_oddEmbedding {F G : Type} [OpField F] [OpField G] (φ : F →ₒ G) (A : Set F) : φ '' (od '' A) = od '' (φ '' A) := by simp [Set.image_image]

theorem image_tens {F G : Type} [OpField F] [OpField G] (φ : F →ₒ G) (A W : Set F) : φ '' tens A W = tens (φ '' A) (φ '' W) := by simp [tens, Set.image_mul, Set.image_image]

theorem Widths.Absorbs.exists_trim (h : Z.Absorbs B) {Q : ℕ → P → ℝ} (mono : Monotone Q) : ∃ W : ℕ × ℕ → Finset 𝔽, ∀ ε > 0, ∀ᶠ a in wide,
    Z.Exact Q ε 0 (W a) ∧ Among ε (W a) (X.self.embed '' B.pad (a.1 + 1) a.2) ∧ Among ε (X.self.embed '' B.pad (a.1 + 1) a.2) (W a) := by
  have ex (b : ℕ) := exists_diagonal (l := late) (W := fun _ => Finset 𝔽) (ι := Set.Ioi (0 : ℚ)) (tendsto_id'.2 Nat.hyperfilter_le_atTop)
    (Q := fun ε i W => Z.Exact Q ε.1 0 W ∧ Among ε.1 W (X.self.embed '' B.pad b i) ∧ Among ε.1 (X.self.embed '' B.pad b i) W) fun s => by
    obtain ⟨η, p, le⟩ := (s.eventually_all.2 fun i _ => eventually_le_nhds (Rat.cast_pos (K := ℝ) |>.2 i.2)).exists_gt
    refine (h.pad (B.isPolytope_cube.natCast_smul b) (half_pos p)).mono fun i k => ?_
    replace k : Z.Gen (η / 2) (((0 : ℚ) : ℝ) • Q) (X.self.embed '' B.pad b i) := by rw [Rat.cast_zero, zero_smul]; exact k.subset (Set.image_image ..).le
    obtain ⟨trim, y, n, exact, dvd⟩ := k.exists_exact le_rfl mono
    refine ⟨(k.1.image trim).toFinset, fun ε m => ?_⟩
    have := le ε m; rw [Set.Finite.coe_toFinset]
    exact ⟨exact.mono (by linarith), ⟨y, by linarith, Set.forall_mem_image.2 fun s m => ⟨s, .inr m, dvd_sub_comm.1 (dvd s m)⟩⟩, y, by linarith, fun s m => ⟨_, .inr ⟨s, m, rfl⟩, dvd s m⟩⟩
  choose W trims using ex
  refine ⟨fun a => W (a.1 + 1) a.2, fun ε p => ?_⟩
  obtain ⟨η, z, lt⟩ := exists_pos_rat_lt p
  exact eventually_curry_iff.2 (.of_forall fun b => (trims (b + 1) ⟨η, z⟩).mono fun _ k => ⟨k.1.mono lt.le, k.2.1.mono lt.le, k.2.2.mono lt.le⟩)

namespace Inside
variable (E : Inside B Y)

abbrev fn : Y.F →ₒ 𝔽 := X.self.embed.comp E.hom
abbrev consts : Consts K 𝔽 := ⟨E.fn.comp (emb K Y.F)⟩

theorem covers (h : Z.Absorbs B) : Z.Covers K E.fn := fun c η p => by
  have z : 0 < η / 7 := by positivity
  obtain ⟨D, q, k⟩ := B.ratio (Set.finite_singleton (E.legs c)) _ z
  obtain ⟨i, ⟨σ, m, unit, g, y, small, k⟩, a, b⟩ := (k.and ((h.pad q z).and (h.pad (q.add q) z))).exists
  have const (a) : Z.Gen 0 0 {X.self.embed.comp (emb B.Ω X.F) (emb X.k B.Ω a)} := Z.gen_of_eventually_mem_sections (Set.finite_singleton _) fun _ e => .of_forall fun _ =>
    Set.mem_of_eq_of_mem (e.trans ((congrArg X.self.embed (B.tower a)).trans (embed_emb a))) (emb_const_mem_sections (Y := X.self) _)
  simpa [E.hom_emb, mul_div_cancel₀] using Widths.Covers.fraction (fun a _ p => (const a).mono p.le) (Set.finite_singleton _)
    (by simpa [Set.image_union, -Set.union_singleton] using! a.union (const 1)) b m unit small k z

variable {Q : ℕ → P → ℝ} {c : LevelIndexing I} {𝒰 : Ultrafilter I} {m : ℝ} {S : I → Whole X.self.C X.self.Fn} {O : ∀ q, Set (S q).U}

theorem widens {W : ℕ × ℕ → Finset 𝔽} (trim : ∀ ε > 0, ∀ᶠ a in wide, Among ε (W a) (X.self.embed '' B.pad (a.1 + 1) a.2) ∧ Among ε (X.self.embed '' B.pad (a.1 + 1) a.2) (W a)) :
    letI := E.consts; Widens X.self.C K wide (fun a => B.count (a.1 + 1) a.2) fun a => (W a : Set 𝔽) := by
  let _ := E.consts
  have pos (a : ℕ × ℕ) : 0 < B.count (a.1 + 1) a.2 := B.count_pos a.1.succ_pos a.2
  have keeps (c) {ε : ℝ} (p : 0 < ε) : ∀ᶠ a in wide, Close X.k ε (B.count (a.1 + 1) a.2 * (1 + ε)) (B.pad (a.1 + 1) a.2) ∅ ∧
      Close X.k ε (B.count (a.1 + 1) a.2 * ε) (tens {emb B.Ω X.F c} (B.pad (a.1 + 1) a.2)) (od '' B.pad (a.1 + 1) a.2) :=
    eventually_curry_iff.2 ((tendsto_add_atTop_nat 1).eventually (eventually_keeps B c p))
  have up {δ r S S'} : Close X.k δ r S S' → Close X.self.C δ r (X.self.embed '' S) (X.self.embed '' S') :=
    close_embed (F := X.F) ((UltraPower.diag late).comp (UltraPower.diag late) : X.k →ₒ X.self.C).toRingHom X.self.embed.toRingHom embed_emb
  refine ⟨fun _ => Finset.finite_toSet _, pos, ⟨_, B.vol_box, fun a => (le_mul_of_one_le_left B.vol_box.le
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (B.chart.κ_pos a.2)) (one_le_pow₀ (Nat.one_le_cast.2 a.1.succ_pos)))).trans (mul_assoc ..).le⟩, fun c => ?_, fun ε p => ?_, fun c ε p => ?_⟩
  · obtain ⟨a, -, rank⟩ := exists_idempotent X.k (norm_nonneg c) (Laurent.rank_le_one c)
    exact ⟨E.small a, _, (congrArg X.self.embed (show E.hom (emb _ _ _) = emb X.k X.F a by rw [E.hom_emb, E.legs_small, B.tower])).trans (embed_emb a), (E.small.rank_map a).trans rank⟩
  · filter_upwards [trim _ (half_pos p), keeps 0 (half_pos p)] with a x k
    have := pos a
    exact ((x.1.close.trans (up k.1)).weaken (add_halves ε).le (by rw [zero_add]; gcongr; linarith)).subset le_rfl (Set.image_empty _).le
  have z : 0 < ε / 3 := by positivity
  filter_upwards [trim _ z, keeps (E.legs c) z] with a x k
  have := pos a
  replace k : Close X.self.C (ε / 3) (B.count (a.1 + 1) a.2 * (ε / 3)) (tens {emb K 𝔽 c} (X.self.embed '' B.pad (a.1 + 1) a.2)) (od '' (X.self.embed '' B.pad (a.1 + 1) a.2)) := by
    have := up k.2
    rwa [← E.hom_emb, image_tens (F := X.F), image_image_oddEmbedding (F := X.F), Set.image_singleton] at this
  exact ((((Among.refl _).tens x.1).close.trans k).trans (x.2.map od).close).weaken (by linarith) (by nlinarith)

theorem eventually_excess (t i) {Λ : ℝ} (pΛ : 0 < Λ) (p : 0 < ε) :
    ∀ᶠ a in wide, excess B.L Λ (E.hom '' Y.tower.pad t i) ∅ ≤ ε + excess X.k (Λ * B.count (a.1 + 1) a.2) (tens (od '' (E.hom '' Y.tower.pad t i)) (B.pad (a.1 + 1) a.2)) ∅ := by
  have f := (Y.tower.finite t i).image E.hom
  generalize E.hom '' Y.tower.pad t i = A at *
  obtain ⟨N, eq⟩ := ((f.image od).image ev).exists_finset_coe
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (mul_pos p pΛ) N.card
  refine eventually_curry_iff.2 (.of_forall fun b => (eventually_one_sub_le_excess B b.succ_pos pη).mono fun j rich => ?_)
  have fB := (B.finite_pad (b + 1) j).of_finite_image (emb B.Ω X.F).injective.injOn
  rw [← Variety.excess_image_oddEmbedding fB Set.finite_empty, Set.image_empty] at rich
  have key := le_excess_tens B.tower N pΛ (B.count_pos b.succ_pos j) pη.le rich
  have moved := (Variety.excess_ev (K := B.Ω) (Λ := Λ) (f.image od) (Set.finite_empty.image od)).trans (Variety.excess_image_oddEmbedding f Set.finite_empty)
  rw [Set.image_empty, Set.image_empty] at moved
  rw [eq, moved, image_image_oddEmbedding] at key
  have down : excess B.L Λ A ∅ ≤ excess B.Ω Λ A ∅ := Variety.le_excess fun y r z k => by
    simpa [pΛ.ne'] using (Seeds.HasFewFunctions.up B.le (r := Λ * r) ⟨by positivity, y, le_rfl, by simpa using k⟩).excess_le pΛ
  exact le_trans (by linarith [(div_lt_iff₀ pΛ).2 small]) (add_le_add le_rfl key)

theorem sharp [NeZero e] {Γ} (h : Z.Holds E.fn Y.tower Q) (gen : Generates Q E.fn) (base : Z.Absorbs B) (seeds : Z.Seeds Q c 𝒰 S O Γ e m)
    (size : ∀ t, ulim 𝒰 (fun q => Rk (c.row Q Γ t q) ⊥) = .ofReal (m * max (t : ℝ) 0 ^ e))
    (hull : ∀ q, ∀ N : Set X.F, N.Finite → ∀ Λ > 0, excess X.k Λ N ∅ ≤ excess (S q).Φ Λ ((S q).x '' (X.self.embed '' N)) ∅) :
    Sharp E.fn c 𝒰 (fun _ => Rk) (S · |>.act) (c.row Q Γ) (m / Y.tower.v) := by
  let _ := E.consts
  obtain ⟨W, trim⟩ := base.exists_trim h.mono
  refine Widths.IsAbsolute.sharp (B := fun q => ((S q).plain (O q) (Z.width c q)).bimodule) h ⟨seeds.grows gen h.le, fun _ => rfl, size, _, wide, inferInstance, _, _,
    E.widens fun ε p => (trim ε p).mono fun _ => And.right, fun ε p => (trim ε p).mono fun _ => And.left, E.hull.mono fun i same t A ε Λ _ pΛ p near => ?_⟩
  filter_upwards [trim _ (half_pos p), E.eventually_excess t i pΛ (half_pos p)] with a trim rich q
  have key := hull q (tens (od '' (E.hom '' Y.tower.pad t i)) (B.pad (a.1 + 1) a.2)) (((((Y.tower.finite t i).image _).image _).image _).mul ((B.finite_pad ..).image _)) _
    (mul_pos pΛ (B.count_pos (b := a.1 + 1) a.1.succ_pos a.2))
  rw [image_tens (F := X.F), image_image_oddEmbedding (F := X.F), Set.image_image X.self.embed] at key
  replace key := key.trans ((S q).le_excess ((near.map od).tens trim.2.2))
  change _ ≤ excess (S q).Φ _ ((S q).x '' _) ∅
  linarith [same t Λ pΛ]
end Inside
end FormsAsCovers.Summit.Robustness.Bridge
