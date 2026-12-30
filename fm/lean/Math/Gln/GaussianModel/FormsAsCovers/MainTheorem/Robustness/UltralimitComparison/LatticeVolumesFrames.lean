import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.LatticeLimitAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.BimoduleLimitFrames

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.ModuleRanks.Models Filter Topology Model.Over MulOpposite
open FormsAsCovers.Blur.True (Tower Polarised Close IsScalar)
open Grand.Variety (emb Consts late ev od ideal excess tens)
open Submodule (span subset_span)
open QuaternionForms (Rk)
open FormsAsCovers.Blur.Steady (fast)
open scoped ENNReal Pointwise
variable {P I K F : Type} [Divisors P] {d e J : ℕ} {X : Summit.Model P d} {distant : Bool} (Z : Widths X distant) (Q : ℕ → P → ℝ) [OpField K] [OpField F] [Consts K F] {ε δ r m : ℝ}
local notation "𝔽" => X.self.Fn

def Among (ε : ℝ) (A B : Set F) : Prop := ∃ y : F, ‖y‖ ≤ ε ∧ ∀ a ∈ A, ∃ b ∈ insert 0 B, y ∣ a - b

theorem Among.close {A B : Set F} (h : Among ε A B) : Close K ε 0 A B := ⟨le_rfl, h.imp fun _ => .imp_right fun h => (Rk.eq_zero (Submodule.span_le.2 fun a m =>
  let ⟨b, i, d⟩ := h a m; Submodule.mem_sup.2 ⟨b, Submodule.span_insert_zero.le (subset_span i), _, d, add_sub_cancel ..⟩)).trans_le bot_le⟩

theorem close_ev {A B : Set F} (h : Close K δ r A B) (c : (A ∪ B).Countable) : Close K δ r (ev '' A) (ev '' B) := by
  obtain ⟨g, e⟩ := Grand.Variety.exists_move_on TestsBoundedBy.even c
  convert h.copy g using 1
  exacts [Set.image_congr fun a m => e a (.inl m), Set.image_congr fun a m => e a (.inr m)]

structure Widths.Trims (f : F →ₒ 𝔽) (T : Tower K F late Unit e) (ε : ℝ) (i : ℕ) (A : ℚ → Set 𝔽) : Prop where
  le (t) : Among ε (A t) (f '' T.pad (fun _ => t) i)
  ge (t) : Among ε (f '' T.pad (fun _ => t) i) (A t)
  exact (t) : Z.Exact Q ε t (A t)
  smul {a t c} : 0 < a → c ∈ T.scalars (fun _ => a) → (c * ·) '' T.pad (fun _ => t) i ⊆ T.pad (fun _ => a + t) i → ∀ s ∈ A t, f c * s ∈ A (a + t)

variable {Z Q}

theorem Widths.Holds.exists_trims {f : F →ₒ 𝔽} {T : Tower K F late Unit e} (h : Z.Holds f T Q) :
    ∃ A : ℕ → {A : ℚ → Set 𝔽 // ∀ t, (A t).Finite ∧ (t ≤ 0 → A t = ∅)}, ∀ ε : Set.Ioi (0 : ℚ), ∀ᶠ i in late, Z.Trims Q f T ε.1 i (A i) := by
  have : Nonempty {A : ℚ → Set 𝔽 // ∀ t, (A t).Finite ∧ (t ≤ 0 → A t = ∅)} := ⟨fun _ => ∅, by simp⟩
  refine exists_diagonal (Q := fun (ε : Set.Ioi (0 : ℚ)) i (A : Subtype _) => Z.Trims Q f T ε.1 i A.1) (tendsto_id'.2 Nat.hyperfilter_le_atTop) fun s => ?_
  obtain ⟨η, p, le⟩ := (s.eventually_all.2 fun i _ => eventually_le_nhds (Rat.cast_pos (K := ℝ) |>.2 i.2)).exists_gt
  refine (h.pads _ (half_pos p)).mono fun i ⟨B, gen, sub⟩ => ?_
  obtain ⟨trim, y, small, exact, dvd⟩ := Widths.Gen.exists_exact (Z := Z) (a := 0) (ε := η / 2) (N := f '' B) (by simpa) le_rfl h.mono
  let C (t : ℚ) (b : F) := {c | IsScalar c ∧ b ≠ 0 ∧ c * b ∈ T.pad (fun _ => t) i ∧ ∀ᶠ j in atTop, f c ∈ X.self.secs ((t : ℝ) • Q j)}
  have fin (t b) : (C t b).Finite := .of_injOn (f := (· * b)) (fun _ m => m.2.2.1) (fun c x c' z e => by
    have := (Lies.apart (S := ∅) (x := c - c') ⟨∅, le_rfl, Set.countable_empty, fun g _ => by rw [smul_sub, x.1.2, z.1.2]⟩ (OpField.lies b) (by simp)).rank_mul
    simpa [sub_mul, show c * b = c' * b from e, x.2.1, sub_eq_zero] using this) (T.finite _ i)
  have near {c b} (k : IsScalar c) (m : b ∈ B) : y ∣ f (c * b) - f c * trim (f b) := by
    rw [map_mul, ← mul_sub, ((k.map f).commute _).eq]; exact (dvd _ ⟨b, m, rfl⟩).mul_right _
  refine ⟨⟨fun t => ⋃ b ∈ B, (f · * trim (f b)) '' C t b, fun t => ⟨(gen.1.of_finite_image f.injective.injOn).biUnion fun b _ => (fin t b).image _,
    fun l => by simp [C, T.empty (t := fun _ => t) fun k => (k ()).not_ge l]⟩⟩, fun ε m => ?_⟩
  replace le := le ε m
  refine ⟨fun t => ⟨y, by linarith, fun a m => ?_⟩, fun t => ⟨y, by linarith, Set.forall_mem_image.2 fun a m => ?_⟩, fun t => .mono (ε := η / 2) ?_ (by linarith), fun {a t c} p mc k s m => ?_⟩
  · obtain ⟨b, i, c, k, rfl⟩ := Set.mem_iUnion₂.1 m; exact ⟨_, .inr ⟨_, k.2.2.1, rfl⟩, dvd_sub_comm.1 (near k.1 i)⟩
  · obtain ⟨S, scalars, -, l⟩ := sub fun _ => t
    obtain ⟨c, mc, b, i, rfl⟩ := l m
    obtain rfl | ne := eq_or_ne b 0; · exact ⟨0, by simp⟩
    have pos : 0 < t := not_not.1 fun k => (T.empty (fun p => k (p ())) _).subset m
    exact ⟨_, .inr (Set.mem_biUnion i ⟨c, ⟨T.scalar (scalars mc), ne, m, h.scalars pos (scalars mc)⟩, rfl⟩), near (T.scalar (scalars mc)) i⟩
  · filter_upwards [exact, (gen.1.of_finite_image f.injective.injOn).eventually_all.2 fun b _ => (fin t b).eventually_all.2 fun _ m => m.2.2.2] with j ⟨τ, m, u, k⟩ all
    refine ⟨τ, m, u, fun s m => ?_⟩
    obtain ⟨b, i, c, mc, rfl⟩ := Set.mem_iUnion₂.1 m
    simpa [((mc.1.map f).commute τ).left_comm] using mul_mem_sections_add (all b i c mc) (k _ ⟨_, ⟨b, i, rfl⟩, rfl⟩)
  obtain ⟨b, i, c', x, rfl⟩ := Set.mem_iUnion₂.1 m
  exact Set.mem_biUnion i ⟨c * c', ⟨(T.scalar mc).mul x.1, x.2.1, k ⟨_, x.2.2.1, (mul_assoc ..).symm⟩,
    ((h.scalars p mc).and x.2.2.2).mono fun j k => by simpa [add_smul] using mul_mem_sections_add k.1 k.2⟩, by simp [mul_assoc]⟩

variable {k : Type} [OpField k] [Consts k X.self.Fn] {Y : Polarised K Unit e} (Z Q) (f : Y.F →ₒ X.self.Fn) (c : LevelIndexing I) (𝒰 : Ultrafilter I)

structure Widths.Grows (B : I → Bimodule k 𝔽) (Γ : (P → ℝ) → ∀ q, Submodule (B q).Φᵐᵒᵖ (B q).U) (m : ℝ) : Prop where
  pos : 0 < m
  lattices : Z.Lattices Q c 𝒰 (fun _ => Rk) (fun q => (B q).x.comp ev) Γ
  narrow : ∀ ε > (0 : ℝ), ∀ᶠ q in 𝒰, ∀ u ∈ (B q).L, u ∈ Γ (ε • Z.W (c.idx q)) q
  low {a : ℚ} {r : ℝ} : 0 < a → 0 < r → r < m * a ^ e → 
    ∃ C : ℕ → Set Y.F, (∀ i, C i ⊆ Y.tower.scalars fun _ => a) ∧ (∀ i, (C i).Finite) ∧ ∀ᶠ q in 𝒰, (B q).Low (f '' C (c.term q)) r

structure Widths.IsRelative [Consts K 𝔽] (B : I → Bimodule K 𝔽) (Γ : (P → ℝ) → ∀ q, Submodule (B q).Φᵐᵒᵖ (B q).U) (m : ℝ) : Prop extends Z.Grows Q f c 𝒰 B Γ m where
  const (a) : f (emb K Y.F a) = emb K 𝔽 a
  hull : ∀ᶠ i in late, ∀ q {t A ε Λ}, A.Finite → 0 < Λ → Among ε (f '' Y.tower.pad t i) A → excess K Λ (Y.tower.pad t i) ∅ - ε ≤ (B q).hull Λ (od '' (ev '' A))

variable {Z Q f c 𝒰} [NeZero e]

theorem eventually_eventually_comp {p : ℕ → Prop} (k : ∀ᶠ i in late, p i) : ∀ᶠ j in fast, ∀ᶠ n in late, p (j n) := Blur.Steady.eventually_fast (p := fun _ => p) (.of_forall fun _ => k)

theorem move_scalar {s : F} (h : IsScalar s) (J) : QuaternionForms.moveHom J s = s := (QuaternionForms.exists_move_eq J s).elim fun g e => e.trans (h.2 g)

set_option maxHeartbeats 800000 in
theorem Widths.Grows.tiles {B : I → Bimodule k 𝔽} {Γ} (R : Z.Grows Q f c 𝒰 B Γ m) : ∀ᶠ j in fast, ∀ (A : ℚ → ℕ → Set 𝔽) (κ : ℕ → ℝ), ∀ C > (0 : ℝ), (∀ t i, (A t i).Finite) →
    (∃ c > 0, ∀ i, Y.tower.κ (j i) * c ≤ κ i) → (∀ ε t : Set.Ioi (0 : ℚ), ∀ᶠ i in late, letI N := Y.tower.pad (fun _ => t) (j i); letI v := Y.tower.v * t.1 ^ e
      Z.Exact Q (C * ε.1) t (A t i) ∧ (∀ a s, 0 < a → s ∈ Y.tower.scalars (fun _ => a) → (s * ·) '' N ⊆ Y.tower.pad (fun _ => a + t) (j i) → ∀ b ∈ A t i, f s * b ∈ A (a + t) i) ∧
      (Close K ε.1 (Y.tower.κ (j i) * (v + ε.1)) N ∅ → 1 - ε.1 ≤ excess K (Y.tower.κ (j i) * v) N ∅ →
        Close k (C * ε.1) (κ i * (v + C * ε.1)) (A t i) ∅ ∧ ∀ q, 1 - C * ε.1 ≤ (B q).hull (κ i * v) (A t i))) →
    Tiles 𝒰 B (c.row Q Γ) (fun t q => A t (c.term q)) (κ <| c.term ·) e Y.tower.v m := by
  have pv := Y.tower.v_pos; have L := R.lattices
  choose! S sub finS low using fun a r : ℚ => R.low (a := a) (r := r)
  have stable (t : Set.Ioi (0 : ℚ)) : Grand.Variety.IsStable K late Y.tower.κ (Y.tower.pad fun _ => t) (Y.tower.v * t.1 ^ e) := by
    simpa [Blur.True.monomial] using Y.tower.stable (t := fun _ => t) fun _ => t.2
  have pos (t : Set.Ioi (0 : ℚ)) : (0 : ℝ) < t.1 := Rat.cast_pos.2 t.2
  filter_upwards [eventually_countable_forall.2 fun n => eventually_eventually_comp ((tendsto_natCast_atTop_iff.1 (Blur.Dense.tendsto_unit Y.tower)).eventually_ge_atTop n),
    eventually_countable_forall.2 fun t => eventually_countable_forall.2 fun ε => have := pos t
      eventually_eventually_comp ((Blur.True.stable_close (stable t) (by positivity) (pos ε)).and (Blur.True.stable_lower (stable t) (by positivity) le_rfl (sub_lt_self 1 (pos ε)))),
    eventually_countable_forall.2 fun p : {p : ℚ × ℚ // 0 < p.1 ∧ (0 : ℝ) < p.2 ∧ p.2 < m * p.1 ^ e} => eventually_countable_forall.2 fun t : Set.Ioi (0 : ℚ) =>
      Blur.Steady.eventually_fast (.of_forall fun i => (finS _ _ p.2.1 p.2.2.1 p.2.2.2 i).eventually_all.2 fun c m =>
        Y.tower.smul (t := fun _ => t) (fun _ => t.2) (sub _ _ p.2.1 p.2.2.1 p.2.2.2 i m))]
    with j top stable mul A κ C pC fin ⟨b, pb, le⟩ h
  have small {ε : ℝ} (z : 0 < ε) : ∃ η : Set.Ioi (0 : ℚ), C * η.1 < ε := let ⟨η, p, l⟩ := exists_pos_rat_lt (div_pos z pC); ⟨⟨η, p⟩, (lt_div_iff₀' pC).1 l⟩
  refine ⟨⟨pv, R.pos⟩, fun _ _ => fin .., (tendsto_atTop_mono le ((tendsto_natCast_atTop_iff.2 (tendsto_atTop.2 top)).atTop_mul_const pb)).comp L.runs.term, fun {t} p ε z => ?_, L.finite,
    fun t q => share_le X.self.C Rk _ (L.full _ q), fun {t} p => L.null fun ε z => ?_, fun {a r} pa pr lt => ?_⟩
  · obtain ⟨η, l⟩ := small z
    refine (L.runs.term.eventually ((stable ⟨t, p⟩ η).and (h η ⟨t, p⟩))).mono fun q ⟨k, _, _, h⟩ => ?_
    obtain ⟨a, b⟩ := h k.1 k.2
    exact ⟨a.weaken l.le (mul_le_mul_of_nonneg_left (by gcongr) (le_trans (by positivity) (le _))), le_trans (by linarith) (b q)⟩
  · obtain ⟨η, l⟩ := small z
    filter_upwards [L.runs.eventually ((h η ⟨t, p⟩).mono fun _ => And.left), R.narrow _ (sub_pos.2 l)] with q ⟨τ, m, unit, k⟩ narrow
    refine ⟨τ, IsCleared.sections_le_of_le (smul_le_smul_of_nonneg_right l.le (Z.nonneg _)) m, unit, show _ ≤ Submodule.comap _ _ from iSup₂_le fun u i => Submodule.span_le.2 ?_⟩
    rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
    have := L.maps (k s m) u (narrow u i)
    rwa [add_assoc, ← add_smul, add_sub_cancel, map_mul] at this
  obtain ⟨s, l, lt⟩ := exists_rat_btwn lt
  have ps := pr.trans l
  refine ⟨fun q => f '' S a s (c.term q), fun _ => Set.forall_mem_image.2 fun _ m => (Y.tower.scalar (sub _ _ pa ps lt _ m)).map f, fun t p =>
    (L.runs.term.eventually ((mul ⟨(a, s), pa, ps, lt⟩ ⟨t, p⟩).and (h ⟨t, p⟩ ⟨t, p⟩))).mono fun q k => ?_, (low _ _ pa ps lt).mono fun _ k => k.mono pr.le l.le⟩
  rintro _ ⟨_, ⟨b, m, rfl⟩, z, i, rfl⟩; exact k.2.2.1 _ _ pa (sub _ _ pa ps lt _ m) (k.1 b m) z i

variable [Consts K X.self.Fn] {B : I → Bimodule K X.self.Fn} {Γ : (P → ℝ) → ∀ q, Submodule (B q).Φᵐᵒᵖ (B q).U} (h : Z.Holds f Y.tower Q) (R : Z.IsRelative Q f c 𝒰 B Γ m)
include h R

set_option maxHeartbeats 800000 in
theorem Widths.IsRelative.exists_frames {ν τ 𝓡 π} (is : IsModel Y ν τ 𝓡 π) (eq : J * ν = m) : ∃ A ω P u, AreFrames (J := J) 𝒰 c.term B e m A τ ω P u ∧
    (∀ t, ∀ ε > 0, ∀ᶠ i in late, Z.Exact Q ε t (A t i)) ∧ ∀ ⦃a b z ζ⦄, Terms.lim f z ∈ 𝓡.sec (b - a) → a ≤ τ → b ≤ τ →
      UltraPower.mk late ζ = value Y (π a b (Terms.lim f z)) → Null (emb K 𝔽) ω fun i => ev (Terms.seq f z i) * od (P a i) - od (P b i) * emb K 𝔽 (ζ i) := by
  obtain ⟨A, trims⟩ := h.exists_trims
  obtain ⟨j, ⟨P, _, frames, carries⟩, fine, ⟨tiles, hull⟩, trims⟩ := (is.comes.frames.and <| (eventually_fine Y.tower is.comes.pos).and <|
    (R.tiles.and (eventually_eventually_comp R.hull)).and (eventually_countable_forall.2 fun ε => eventually_eventually_comp (trims ε))).exists
  let ω := level Y.tower ν j
  have fin (i t) := ((A i).2 t).1
  replace tiles := tiles (fun t i => od '' (ev '' (A (j i)).1 t)) (fun i => Y.tower.κ (j i)) 2 two_pos (fun _ _ => ((fin ..).image _).image _) ⟨1, one_pos, by simp⟩ fun ε t =>
    ((trims ε).and hull).mono fun i ⟨trim, hull⟩ => by
      have p : (0 : ℝ) < ε.1 := Rat.cast_pos.2 ε.2
      refine ⟨Eventually.mono ((trim.exact t).mono (by linarith)) fun _ ⟨τ, m, u, k⟩ => ⟨od (ev τ), move_mem_sections_of_mem _ (move_mem_sections_of_mem _ m), (u.map _).map _, ?_⟩, ?_, fun a b => ⟨?_, fun q => ?_⟩⟩
      · simpa only [Set.forall_mem_image, ← map_mul] using! fun s m => move_mem_sections_of_mem TestsBoundedBy.odd (move_mem_sections_of_mem TestsBoundedBy.even (k s m))
      · rintro a s p m k _ ⟨_, ⟨b, i, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, trim.smul p m k b i, rfl⟩, by simp only [map_mul, ev, od, move_scalar ((Y.tower.scalar m).map f)]⟩
      · exact ((close_image_oddEmbedding (close_ev ((trim.le t).close.trans (a.hom f R.const)) (by simpa using (fin ..).countable))).weaken (by linarith)
          (by rw [zero_add]; gcongr; linarith)).subset le_rfl (by simp)
      have := Y.tower.κ_pos (j i); have := Y.tower.v_pos; have : 0 < t.1 := t.2
      exact le_trans (by linarith) (hull q (fin ..) (by positivity) (trim.ge t))
  have cuts {S S' : ℕ → Set 𝔽} (k : ∀ ε : Set.Ioi (0 : ℚ), ∀ᶠ i in late, Among ε.1 (S i) (S' i)) : Near K ω 0 (fun i => cut K (ω i) (S i)) fun i => cut K (ω i) (S' i) := fun η p => by
    obtain ⟨ε, z, l⟩ := exists_pos_rat_lt p
    filter_upwards [k ⟨ε, z⟩, fine.rank (K := K)] with i k e
    exact (k.close.const _).weaken (by grw [l, e, mul_comm]) (by simpa using p.le)
  have image (i S) : f '' cut K (ω i) S = cut K (ω i) (f '' S) := by simp [cut, tens, Set.image_image, R.const, -Set.image_mul_right]
  obtain ⟨u, k⟩ := tiles.exists_frames (J := J) (A := fun t i => (A (j i)).1 t) (κ := (Y.tower.κ <| j ·)) (P := fun t i => f (P t i)) (τ := τ) R.lattices.runs.term
    (fun t i => ((A _).2 t).1) fine
    (fun i => by have := Y.tower.v_pos; have := Y.tower.κ_pos (j i); rw [← eq, level]; field_simp) fun t l => add_zero (0 : ℝ) ▸
    ⟨((frames t l).le.imp fun i _ _ k => by simpa [← image] using k.hom f R.const).trans (cuts fun ε => (trims ε).mono fun _ k => k.ge t),
      (cuts fun ε => (trims ε).mono fun _ k => k.le t).trans ((frames t l).ge.imp fun i _ _ k => by simpa [← image] using k.hom f R.const)⟩
  refine ⟨_, _, _, u, k, fun t ε p => let ⟨η, z, l⟩ := exists_pos_rat_lt p; (trims ⟨η, z⟩).mono fun _ k => (k.exact t).mono l.le, fun a b z ζ m la lb e => ?_⟩
  obtain ⟨s, eq⟩ := UltraPower.mk_surjective late (Terms.lim f z)
  have null := ((eq ▸ e ▸ carries m la lb : Carries _ _ _ _ _ (.mk late s) (.mk late ζ)).null (frames a la).share).map (x' := emb K 𝔽) (fun _ => f) (fun _ => .id K) fun _ => R.const
  exact Carries.null ⟨(e ▸ carries m la lb : Carries _ _ _ _ _ _ (.mk late ζ)).1, (f <| s ·), ζ, by rw [Terms.mk_seq, ← eq, UltraPower.map_mk], rfl, null.congr (by simp [R.const])⟩
    ((frames a la).share.mono fun _ => (f.rank_map _).trans_le)

end FormsAsCovers.Summit.Robustness.Bridge
