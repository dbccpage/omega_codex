import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ProductLimitModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.RanksToLengths

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.ModuleRanks.Models Filter Topology Model.Over MulOpposite
open FormsAsCovers.Blur.True (Tower Polarised Close IsScalar real)
open Grand.Variety (emb Consts late ev od excess tens evenEmbedding_apart_oddEmbedding)
open QuaternionForms (Rk Gauge)
open FormsAsCovers.Blur.Steady (fast)
open scoped ENNReal Pointwise
variable {P I K F : Type} [Divisors P] {d e : ℕ} {X : Summit.Model P d} {distant : Bool} {Z : Widths X distant} {Q : ℕ → P → ℝ} [OpField K] [OpField F] {ε δ m : ℝ}
local notation "𝔽" => X.self.Fn

theorem Widths.Exact.tens {a A W} (h : Z.Exact Q ε a A) (k : Z.Exact Q δ 0 W) : Z.Exact Q (ε + δ) a (tens (od '' A) W) := (Eventually.and h k).mono fun j ⟨⟨σ, m, u, h⟩, τ, n, v, k⟩ => by
  refine ⟨ev (od σ) * od τ, add_smul ε δ (Z.W j) ▸ mul_mem_sections_add (move_mem_sections_of_mem _ (move_mem_sections_of_mem _ m)) (move_mem_sections_of_mem _ n), ((u.map _).map _).mul (v.map _), ?_⟩
  rintro _ ⟨_, ⟨_, ⟨s, x, rfl⟩, rfl⟩, _, ⟨w, y, rfl⟩, rfl⟩
  rw [(evenEmbedding_apart_oddEmbedding _ τ).commute.symm.mul_mul_mul_comm, ← map_mul, ← map_mul, ← map_mul]
  simpa [add_smul, add_assoc, -map_mul] using! mul_mem_sections_add (move_mem_sections_of_mem TestsBoundedBy.even (move_mem_sections_of_mem TestsBoundedBy.odd (h s x))) (move_mem_sections_of_mem TestsBoundedBy.odd (k w y))

theorem Among.row {ι : Type} [Fintype ι] {A B : ι → Set F} (h : ∀ k, Among ε (A k) (B k)) (z : ι → F) :
    Among (Fintype.card ι * ε) (⋃ k, tens {z k} (A k)) (⋃ k, tens {z k} (B k)) := by
  choose y n h using h
  obtain ⟨w, dvd, l⟩ := Grand.Variety.exists_dvd_all .univ y
  refine ⟨od w, by simpa using l.trans (Finset.sum_le_sum fun k _ => n k), ?_⟩
  rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨_, rfl, rfl⟩, _, ⟨a, m, rfl⟩, rfl⟩
  obtain ⟨b, m, h⟩ := h k a m
  refine ⟨ev (z k) * od b, m.imp (by simp +contextual) fun m => Set.mem_iUnion.2 ⟨k, _, ⟨_, rfl, rfl⟩, _, ⟨b, m, rfl⟩, rfl⟩, ?_⟩
  rw [← mul_sub, ← map_sub, (evenEmbedding_apart_oddEmbedding ..).commute.eq]; exact (map_dvd od ((dvd k (Finset.mem_univ _)).trans h)).mul_right _

variable (Z Q) {Y : Polarised K Unit e} [NeZero e] [Consts K X.self.Fn] (f : Y.F →ₒ X.self.Fn) (c : LevelIndexing I) (𝒰 : Ultrafilter I) (B : I → Bimodule X.self.C X.self.Fn)
  (Γ : (P → ℝ) → ∀ q, Submodule (B q).Φᵐᵒᵖ (B q).U)

structure Widths.IsAbsolute (m : ℝ) : Prop extends Z.Grows Q f c 𝒰 B Γ m where
  const (a) : f (emb K Y.F a) = emb K 𝔽 a
  size (t) : ulim 𝒰 (fun q => Rk (c.row Q Γ t q) ⊥) = .ofReal (m * max (t : ℝ) 0 ^ e)
  wide : ∃ (α : Type) (l : Filter α) (_ : l.NeBot) (μ : α → ℝ) (W : α → Set 𝔽), Widens X.self.C K l μ W ∧ (∀ ε > 0, ∀ᶠ a in l, Z.Exact Q ε 0 (W a)) ∧
    ∀ᶠ i in late, ∀ {t A ε Λ}, A.Finite → 0 < Λ → 0 < ε → Among ε (f '' Y.tower.pad t i) A →
      ∀ᶠ a in l, ∀ q, excess K Λ (Y.tower.pad t i) ∅ - 2 * ε ≤ (B q).hull (Λ * μ a) (tens (od '' A) (W a))

def Sharp {S V : I → Type} [∀ q, Ring (S q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (S q) (V q)] (ℓ : ∀ q, Gauge (S q)) (act : ∀ q, 𝔽 →+* Module.End (S q) (V q))
    (Γ : ℚ → ∀ q, Submodule (S q) (V q)) (m : ℝ) : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] (z : Option ι → ℕ → Y.F) (a : Option ι → ℚ) ⦃r : ℝ⦄, 0 ≤ r →
  (letI im k := Y.tower.im (.mk late (z k)) (real fun _ => a k); Rk (im none) (⨆ k : ι, im k) ≤ .ofReal r) → ∀ ε > 0, ∀ᶠ q in 𝒰, ∃ y : 𝔽, ‖y‖ ≤ ε ∧
    letI im k := (Γ (a k) q).map (act q (ev (ev (f (z k (c.term q)))))); ℓ q (im none) ((⨆ k : ι, im k) ⊔ (act q y).range) ≤ .ofReal (m * r + ε)

variable {Z Q f c 𝒰 B Γ} (h : Z.Holds f Y.tower Q)
include h

set_option maxHeartbeats 1000000 in
theorem Widths.IsAbsolute.sharp (R : Z.IsAbsolute Q f c 𝒰 B Γ m) : Sharp f c 𝒰 (fun _ => Rk) (fun q => (B q).x.comp ev) (c.row Q Γ) (m / Y.tower.v) := by
  intro ι _ z a r pr le
  have pv := Y.tower.v_pos; have pm := R.pos; have term := R.lattices.runs.term
  have pos (t : Set.Ioi (0 : ℚ)) : (0 : ℝ) < t.1 := Rat.cast_pos.2 t.2
  have κ (i) : (1 : ℝ) ≤ Y.tower.κ i := mod_cast Y.tower.κ_pos i
  obtain ⟨A, trims⟩ := h.exists_trims
  have fin (i t) := ((A i).2 t).1
  obtain ⟨α, l, _, μ, W, wide, narrow, hull⟩ := R.wide
  obtain ⟨j, tiles, trims⟩ := (R.tiles.and (eventually_countable_forall.2 fun ε : Set.Ioi (0 : ℚ) =>
    (eventually_eventually_comp ((trims ε).and hull)).and (Blur.Steady.eventually_fast (close_of_Rk le pr (pos ε))))).exists
  let N (k i) := tens {f (z k i)} ((A (j i)).1 (a k))
  obtain ⟨x, spec⟩ := Diagonal.Seeds.exists_diagonal (l := fun _ => l) fun (p : Set.Ioi (0 : ℚ) × Set.Ioi (0 : ℚ)) i x => letI ε : ℝ := p.1.1; letI v := Y.tower.v * p.2.1 ^ e
    (Z.Exact Q ε 0 (W x) ∧ Close X.self.C ((2 * Fintype.card ι + 5) * ε) (Y.tower.κ (j i) * μ x * (r + 2 * ε)) (tens (N none i) (W x)) (tens (⋃ k : ι, N k i) (W x))) ∧
      (Close K ε (Y.tower.κ (j i) * (v + ε)) (Y.tower.pad (fun _ => p.2) (j i)) ∅ →
        Close X.self.C (5 * ε) (Y.tower.κ (j i) * μ x * (v + 2 * ε)) (tens (od '' (A (j i)).1 p.2) (W x)) ∅) ∧
      ∀ q, excess K (Y.tower.κ (j i) * v) (Y.tower.pad (fun _ => p.2) (j i)) ∅ - 2 * ε ≤ (B q).hull (Y.tower.κ (j i) * v * μ x) (tens (od '' (A (j i)).1 p.2) (W x))
  replace spec (ε t) := Eventually.mp (f := late.1) (((trims ε).1.and (trims ε).2).mono fun i ⟨⟨trim, hull⟩, close⟩ => by
    have p := pos ε; have := pos t; have := κ (j i)
    have more {s} (x) : μ x * (Y.tower.κ (j i) * (s + ε.1) + ε.1) ≤ Y.tower.κ (j i) * μ x * (s + 2 * ε.1) := by nlinarith [mul_nonneg (wide.pos x).le p.le]
    refine ((narrow _ p).and ?_).and ((eventually_imp_distrib_left.2 fun few => ?_).and (hull (fin ..) (by positivity) p (trim.ge t)))
    · have image (s S) : f '' tens {s} S = tens {f s} (f '' S) := by simp only [Diagonal.Seeds.single_tens, Set.image_image, map_mul, Grand.Variety.map_ev, Grand.Variety.map_oddEmbedding]
      replace close := close.hom f R.const
      simp only [Tower.row, Set.image_iUnion, image] at close
      have first := Among.row (fun _ : Unit => trim.le (a none)) fun _ => f (z none i)
      simp only [Set.iUnion_const] at first
      exact (wide.long (((Set.finite_singleton _).image _).mul ((fin ..).image _)) ((first.close.trans close).trans (Among.row (fun k : ι => trim.ge (a k)) _).close) _ p).mono
        fun x k => k.weaken (by simp; linarith) (by simpa using more x)
    exact (wide.long ((fin ..).image od) (close_image_oddEmbedding ((trim.le t).close.trans (few.hom f R.const))) _ p).mono fun x k =>
      (k.weaken (by linarith) (by simpa using more x)).subset le_rfl (by simp [tens])) (Nat.hyperfilter_le_atTop (spec (ε, t)))
  replace tiles := tiles (fun t i => tens (od '' (A (j i)).1 t) (W (x i))) (fun i => Y.tower.κ (j i) * μ (x i)) 5 (by simp)
    (fun _ _ => (((fin ..).image _).image _).mul ((wide.finite _).image _)) (wide.low.imp fun _ => .imp_right fun l i => by grw [l (x i)]) fun ε t =>
    ((trims ε).1.and (spec ε t)).mono fun i ⟨⟨trim, _⟩, ⟨ex, _⟩, few, many⟩ => by
      have p := pos ε; have := wide.pos (x i)
      refine ⟨((trim.exact t).tens ex).mono (by linarith), ?_, fun a b => ⟨(few a).weaken le_rfl (by gcongr; norm_num), fun q => ?_⟩⟩
      · rintro a s p m k _ ⟨_, ⟨_, ⟨b, i, rfl⟩, rfl⟩, w, mw, rfl⟩
        exact ⟨_, ⟨_, ⟨_, trim.smul p m k b i, rfl⟩, rfl⟩, w, mw, by simp only [map_mul, ev, od, move_scalar ((Y.tower.scalar m).map f), mul_assoc]⟩
      rw [mul_right_comm]; linarith [many q]
  obtain ⟨n, o, -, ξ, sizes, long⟩ := tiles.exists_vector
  let T (t q) := (B q).span (tens (od '' (A (j (c.term q))).1 t) (W (x (c.term q)))) (ξ q)
  have near (t) : ulim 𝒰 (fun q => Rk (T t q) (c.row Q Γ t q)) = 0 := by
    obtain p | p := le_or_gt t 0; · simp [T, fun i => ((A i).2 t).2 p, tens, Bimodule.span]
    exact bot_unique ((ultralimit_mono₂ fun q => Rk.mono_left (le_iSup₂_of_le (ξ q).1 (ξ q).2.1 le_rfl)).trans (tiles.near p).le)
  have full (t) : ulim 𝒰 (fun q => Rk (c.row Q Γ t q) (T t q)) = 0 := by
    have big : ulim 𝒰 (fun q => Rk (c.row Q Γ t q) ⊥) ≤ ulim 𝒰 fun q => Rk (T t q) ⊥ := (R.size t).trans_le <| by
      obtain p | p := le_or_gt t 0; · simp [p, NeZero.ne e]
      rw [max_eq_left (by positivity)]; exact long t p
    have := congrArg (ulim 𝒰) (funext fun q => Rk.swap (X := c.row Q Γ t q) (Y := T t q) bot_le bot_le)
    rw [ultralimit_add₂, ultralimit_add₂, near] at this
    exact bot_unique ((ENNReal.add_le_add_iff_right (R.lattices.finite t)).1 ((add_le_add le_rfl big).trans this.le))
  intro δ p
  obtain ⟨ε, pε, small, small'⟩ : ∃ ε > (0 : ℚ), (2 * Fintype.card ι + 5) * (ε : ℝ) < δ ∧ m / Y.tower.v * (r + 2 * ε) + ε < m / Y.tower.v * r + δ :=
    (((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa))).exists_gt
  have null : ulim 𝒰 (fun q => Rk (c.row Q Γ (a none) q) (T (a none) q) + ∑ k : ι, Rk (T (a k) q) (c.row Q Γ (a k) q)) = 0 := by simp only [ultralimit_add₂, ultralimit_sum, near, full]; simp
  filter_upwards [sizes, term.eventually (spec ⟨ε, pε⟩ ⟨ε, pε⟩), ultralimit_eq_zero_iff.1 null (.ofReal ε) (by simpa)] with q ⟨rank, lo, _⟩ ⟨⟨_, close⟩, _⟩ null
  obtain ⟨y, ny, key⟩ := (B q).of_close close (ξ q).2.1 (ξ q).2.2
  have eq (k) : (B q).span (tens (N k (c.term q)) (W (x (c.term q)))) (ξ q) = (T (a k) q).map ((B q).x (ev (ev (ev (f (z k (c.term q))))))) := by
    simp only [N, T, Diagonal.Seeds.single_tens, Diagonal.Seeds.tens_lmul]
    generalize tens (F := 𝔽) _ _ = S
    simp only [Bimodule.span, Submodule.map_span, Set.image_image, Bimodule.x_x, ← map_mul]
  have union : (B q).span (tens (⋃ k : ι, N k (c.term q)) (W (x (c.term q)))) (ξ q) = ⨆ k : ι, (B q).span (tens (N k (c.term q)) (W (x (c.term q)))) (ξ q) := by
    simp only [Bimodule.span, tens, Set.image_iUnion, Set.iUnion_mul, Submodule.span_iUnion]
  simp only [union, eq] at key
  have := wide.pos (x (c.term q))
  replace key := key.trans (ENNReal.ofReal_le_ofReal (q := m / Y.tower.v * (r + 2 * ε)) (by
    rw [← mul_assoc, rank]; gcongr; exact inv_mul_le_of_le_mul₀ (by simp) (by positivity) (by rwa [← mul_div_assoc, le_div_iff₀ pv])))
  refine ⟨y, ny.trans small.le, ((Rk.triangle ..).trans (add_le_add (Rk.map_le _ _ (T (a none) q)) ((Rk.triangle ..).trans (add_le_add key
    ((Rk.sup_sup ..).trans (add_le_add ((Rk.iSup_le_sum ..).trans (Finset.sum_le_sum fun k _ => (Rk.anti_right (le_iSup _ k)).trans (Rk.map_le ..))) (Rk.eq_zero le_rfl).le)))))).trans ?_⟩
  grw [add_zero, add_left_comm, null, ← ENNReal.ofReal_add (by positivity) (by positivity), small']

variable {S V : I → Type} [∀ q, Ring (S q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (S q) (V q)] {T : Limit S} {act : ∀ q, X.self.Fn →+* Module.End (S q) (V q)}
  {Γ : (P → ℝ) → ∀ q, Submodule (S q) (V q)} (L : Z.Lattices Q c T.𝒰 T.ℓ act Γ)
omit [Consts K X.self.Fn]

theorem Sharp.le (k : Sharp f c T.𝒰 T.ℓ act (c.row Q Γ) m) {ι : Type} [Fintype ι] (s : Option ι → Y.Lim) (a : Option ι → ℚ) {r : ℝ} (p : 0 ≤ r)
    (l : letI im k := Y.tower.im (s k) (real fun _ => a k); Rk (im none) (⨆ k : ι, im k) ≤ .ofReal r) :
    letI im k := ((L.ambient h).Γ (a k)).map ((L.ambient h).act (s k)); T.G (im none) (⨆ k : ι, im k) ≤ .ofReal (m * r) := by
  choose z eq using fun k => UltraPower.mk_surjective late (s k)
  let im (k q) := (c.row Q Γ (a k) q).map (act q (ev (ev (f (z k (c.term q))))))
  obtain ⟨y, spec⟩ := exists_diagonal (W := fun _ => 𝔽) (ι := Set.Ioi (0 : ℚ)) (L.runs.term.mono_right Nat.hyperfilter_le_atTop)
    (Q := fun ε q y => ‖y‖ ≤ ε.1 ∧ T.ℓ q (im none q) ((⨆ k : ι, im k q) ⊔ (act q y).range) ≤ .ofReal (m * r + ε.1)) fun t => by
    obtain ⟨η, pη, le⟩ := (t.eventually_all.2 fun i _ => eventually_le_nhds (Rat.cast_pos (K := ℝ) |>.2 i.2)).exists_gt
    exact (k z a p (by simpa only [eq]) η pη).mono fun q => .imp fun y k i m => ⟨k.1.trans (le i m), k.2.trans (by grw [le i m])⟩
  have null : L.action.sub (fun q => (act q (y q)).range) |> Same T.G ⊥ := .trans (.of_eq (LinearMap.le_ker_iff_map.1 (L.action.ker_far ▸ le_iSup_of_le ⟨y, tendsto_order.2
    ⟨fun _ l => .of_forall fun _ => l.trans_le (norm_nonneg _), fun _ p => let ⟨ε, p, l⟩ := exists_pos_rat_lt p; (spec ⟨ε, p⟩).mono fun _ k => k.1.trans_lt l⟩⟩ le_rfl)).symm)
      (L.action.same_sub _)
  obtain ⟨g, moved⟩ := Grand.Variety.exists_move_on TestsBoundedBy.even ((Set.countable_range s).union (Set.countable_range (ev <| s ·)))
  obtain ⟨x, all⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range s)
  obtain ⟨θ, unit, -, conj⟩ := Grand.Variety.Serves.out (K := UltraPower K late) (F := Y.Lim) (g * g) ∅ x Set.countable_empty nofun
  let ρ := (L.ambient h).act.comp (emb (UltraPower K late) Y.Lim).toRingHom
  have keep (u t) : ∀ ξ ∈ (L.ambient h).Γ t, ρ u ξ ∈ (L.ambient h).Γ t := (L.ambient h).maps (by simpa [sections] using Blur.const_mem (R := Y.Lim) (show emb _ Y.Lim u ∈ Set.range (UltraPower.map late (emb K Y.F)) from ⟨u, rfl⟩))
  have same (k) : Same T.G ((((L.ambient h).Γ (a k)).map ((L.ambient h).act (s k))).map (ρ θ)) (L.action.sub (im k)) := by
    obtain ⟨n, e⟩ := all ⟨k, rfl⟩
    have : ρ θ * (L.ambient h).act (s k) = L.action.hom (.mk late (ev <| ev <| f <| z k ·)) * ρ θ := by
      refine (map_mul ..).symm.trans (((congrArg (L.ambient h).act (e ▸ conj n : emb _ Y.Lim θ * s k = (g * g) • s k * emb _ Y.Lim θ)).trans (map_mul ..)).trans (congrArg (L.action.hom · * _) ?_))
      rw [mul_smul, ← moved _ (.inl ⟨k, rfl⟩), ← moved (QuaternionForms.move _ _) (.inr ⟨k, rfl⟩), ← eq, Blur.Steady.move_mk, Blur.Steady.move_mk]
      exact (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => (Grand.Variety.map_ev f _).trans (congrArg ev (Grand.Variety.map_ev f _))))
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, this, Module.End.mul_eq_comp, Submodule.map_comp,
      (Submodule.map_le_iff_le_comap.2 (keep θ (a k))).antisymm fun ξ m => ⟨_, keep ↑unit.unit⁻¹ _ ξ m, by simp [← Module.End.mul_apply, ← map_mul]⟩]
    exact L.action.same_map ..
  have sum : Same T.G (⨆ k : ι, L.action.sub (im k)) (L.action.sub fun q => ⨆ k : ι, im k q) := by
    have := T.lim_biSup Set.finite_univ fun k : ι => im k
    simp only [iSup_univ] at this
    exact (Same.iSup fun k => L.action.same_sub _).symm.trans (.trans (.of_eq (by rw [this, Submodule.map_iSup])) (L.action.same_sub _))
  rw [← T.G.map_eq ((Module.End.isUnit_iff _).1 (unit.map ρ)).1, Submodule.map_iSup, ← sup_bot_eq (iSup _),
    (same none).eq ((((Same.iSup fun k : ι => same k).trans sum).sup null).trans (L.action.same_sup ..))]
  exact (L.action.len_sub_le ..).trans (ge_of_tendsto (f := fun ε : ℚ => ENNReal.ofReal (m * r + ε)) (x := 𝓝[>] 0)
    (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))))
    (eventually_nhdsWithin_of_forall fun ε p => ultralimit_le ((spec ⟨ε, p⟩).mono fun _ => And.right)))

theorem Sharp.isFree (k : Sharp f c T.𝒰 T.ℓ act (c.row Q Γ) (m / Y.tower.v)) (pos : 0 ≤ m) (size : ∀ t, T.len (c.row Q Γ t) (fun _ => ⊥) = .ofReal (m * max (t : ℝ) 0 ^ e)) :
    (L.ambient h).IsFree T.G Y.geometry.toSpace (m / Y.tower.v).toNNReal := by
  have pv := Y.tower.v_pos
  have o : ((L.ambient h).submoduleFamilyModule (L.ambient h).Γ).Over (sections Y.Lim) := ⟨⟨fun _ _ => map_add .., fun _ _ => map_mul ..⟩, (L.ambient h).maps, by simp [SubquotientModule₂.Stable]⟩
  have total (t : ℚ) : T.G ((L.ambient h).Γ t) ⊥ = .ofReal (m / Y.tower.v) * Y.geometry.G (Y.geometry.Γ t) ⊥ := by
    rw [(Same.of_eq rfl).eq L.action.sub_bot, (L.isEven t).len_sub (by simp [Limit.len]) (by simp [Limit.len]), size, len_Γ, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  refine ⟨⟨o, fun Ω _ Gen Rel t mem => ?_⟩, fun t => (total t).ge⟩
  rw [Finset.sum_singleton, sub_zero]
  refine (T.G.anti_right le_sup_left).trans ((one_mul _).symm.trans (len_eq o (over_Γ le_rfl) (fun Ω _ _ _ Z f => (exists_units (UltraPower.map late (emb K Y.F)) Ω Z f).imp fun E =>
    .imp_right fun h i j => ⟨by simpa [sections] using Blur.const_mem (h i j).1, (h i j).2⟩) (fun ι _ q _ => ?_) (.trans (by simpa [SubquotientModule₂.part, Module.End.one_eq_id] using! total t)
    (congrArg (_ * Y.geometry.G · ⊥) (Y.geometry.times_one (Y.geometry.Γ t)).symm))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Y.geometry.ne_top (t := t) (Submodule.map_le_iff_le_comap.2 fun _ m => by simpa using m))) mem)).le
  obtain ⟨r, pr, len⟩ : ∃ r ≥ 0, Rk (Y.tower.im (q none).2 (real fun _ => t - (q none).1)) (⨆ i : ι, Y.tower.im (q i).2 (real fun _ => t - (q i).1)) = .ofReal r :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (QuaternionForms.Rk_ne_top ((Y.tower.fg_Γ _).map _) _)).symm⟩
  exact (one_mul _).trans_le ((k.le h L (q · |>.2) (fun i => t - (q i).1) pr len.le).trans ((ENNReal.ofReal_mul' pr).trans (congrArg _ len.symm)).le)

end FormsAsCovers.Summit.Robustness.Bridge
