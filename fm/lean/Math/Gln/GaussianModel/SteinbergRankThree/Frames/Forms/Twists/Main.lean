import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Twists.LeafToRoot
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Twists.InclusionCriterion
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Twists.ThickRootCell
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates

noncomputable section

namespace SteinbergRankThree.Lam.Twists
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology Finset Stars Lam.Wronskian Extension SteinbergRankThree.Wronskian SteinbergRankThree.Twists

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {t u w q ε : ℝ} {ψ : Profile 𝔾}

theorem exists_pairs (L : Label K Hs Γ G) {W} (o : W ⊆ L.window) {w w' : Two → ℝ} (p : ∀ a, 0 < w a) (q : ∀ a, 0 < w' a) :
    ∃ (L : Label K (Two → Hs) (Two → Γ) (Two → G)) (s s' T U : _), rect W W ⊆ L.window ∧ Wronskian.IsProduct (L := L) w s T ∧
      Wronskian.IsProduct (L := L) w' s' U := by
  obtain ⟨M, e, ⟨s⟩⟩ := exists_sources L fun a => canonical (Sum.elim w w' a)
  obtain ⟨g, k, -⟩ := exists_copies Two Set.countable_empty (Set.countable_iUnion fun a => (s a).countable) Set.countable_empty (by simp)
  have l (i a) := Set.image_mono (f := g i) (Set.subset_iUnion (fun a => (s a).sites) a)
  let T : DisjointFramings K Two := ⟨fun a => ⟨M.copy (g a), w a, p a, (s (.inl a)).copy (g a)⟩, fun a b n => (k.pairwise n).mono (l ..) (l ..)⟩
  let U : DisjointFramings K Two := ⟨fun a => ⟨M.copy (g a), w' a, q a, (s (.inr a)).copy (g a)⟩, fun a b n => (k.pairwise n).mono (l ..) (l ..)⟩
  exact ⟨T.label, T.source, U.source, _, _, fun _ m => T.apart.window_pi.ge (Option.rec (fun _ => e.ge (o m.1)) fun _ _ => e.ge (o m.2)), isProduct T, isProduct U⟩

theorem exists_steps (z : ψ ≠ 0) (p : 0 < ε) : ∃ δ > 0, ∃ α, IsSimple α ∧ α ≤ ψ.lower δ ∧ (1 - ε) * ψ.area ≤ ∫ u, α u ^ 2 := by
  obtain ⟨δ, d, h⟩ := (ψ.tendsto_area_lower.eventually_const_lt (mul_lt_of_lt_one_left (Divisor.area_pos.2 z) (sub_lt_self 1 p))).exists_gt
  obtain ⟨η, h, e⟩ := (((tendsto_below (ψ.lower δ)).eventually_const_le h).and self_mem_nhdsWithin).exists
  exact ⟨δ, d, _, isSimple_below e _, below_le e _, h⟩

variable [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction 𝔾 P] {S₀ : Surface K 𝔾 Point} {S : Surface Ω 𝔾 P} {e : S₀.Ext S} {v : S.Var}
  (un : e.Under v) (lam : frames K ⊆ S₀.frames) (L : Label K Hs Γ G)
include un lam

section
variable (X : Small) (o : X.W ⊆ L.window) (z : ψ ≠ 0) (small : tsupport ψ ⊆ X.V) (nhd : tsupport ψ ⊆ S₀.nhd) (p : 0 < ε)
include o z small nhd p

theorem exists_lower_frames (q0 : 0 < q) (hu : extensionWidthCost 1 * (2 * ψ.peak) ≤ u) (hw : extensionWidthCost 1 * (2 * ψ.peak) ≤ w) (wide : 12 * ψ.peak ≤ w)
    (fit : S₀.bound * ψ.peak ≤ rate * w) : ∃ T' ∈ v.frames, ∃ T₀ ∈ v.frames, ∃ T ∈ v.frames, T'.width = rate * (u + w) ∧ T₀.width = rate * u ∧
      T.width = rate * (w + 18 * q) ∧ ∀ᶠ β in thin 𝔾, Into v.const (12 * ε) (v.pad T' β) (v.pad T₀ β * v.pad T ψ) := by
  have t := Divisor.peak_pos.2 z
  have := cost_decayConstant_pos 1; have r := rate_pos
  have u0 : 0 < u := hu.trans_lt' (by positivity)
  have w0 : 0 < w := by linarith
  obtain ⟨L, s, s', T, U, o, a, b⟩ := exists_pairs L o (w := pair (u + w) w) (w' := pair u (w + 18 * q)) (Option.rec (add_pos u0 w0) fun _ => w0)
    (Option.rec u0 fun _ => add_pos w0 (by positivity))
  obtain ⟨θ, m, inv, ne, c, le⟩ := X.exists_unit q0 s.sec_mem ψ.peak
  choose! F term same using fun τ (i : τ ∈ Set.Icc 0 ψ.peak) => X.exists_lower t q0 hu hw (le τ i.2)
  obtain ⟨δ, -, α, simple, l, area⟩ := exists_steps z p
  replace l : α ≤ ψ := fun u => (l u).trans (ψ.lower_le_self δ u)
  refine ⟨_, un.frames (lam (a.mem none)), _, un.frames (lam (b.mem none)), _, un.frames (lam (b.mem leaf)), (e.width_eq (lam (a.mem _))).trans (a.width _),
    (e.width_eq (lam (b.mem _))).trans (b.width _), (e.width_eq (lam (b.mem _))).trans (b.width _), ?_⟩
  filter_upwards [X.exists_map a b o t (fills_mul (X.fills t (Option.rec (le_add_of_nonneg_of_le u0.le wide) fun _ => wide) o s) m inv ne) simple l small
    ψ.le_peak term (fun τ i => by
      rw [box_congr (same τ i) (Option.rec ⟨t.le, le_rfl⟩ fun _ => i), ← box_mul m, ← Module.End.mul_apply _ (L.along ..),
        box_mul_leaf, box_mul m]) X.W_mem,
    thin_ne_zero, S₀.thin_fits (lam (a.mem none)), S₀.thin_fits (lam (b.mem none)), thin_support (G := 𝔾) X.V_mem,
    tendsto_peak_thin.eventually (ge_mem_nhds t)] with β ⟨V, sub, mV, f, space, onto, kernel⟩ β0 f₁ f₂ tiny low
  have h : Spreads T U (pair β ψ) none (point X.y) ε f := ⟨space, fun x => kernel _ _ fun c k τ i => by
      erw [← pi_eq_rect (pair V (step X.W α τ))]
      exact X.lower_mem ((term τ i).smul c) m (τ := τ) (by rw [map_smul, map_smul, ← smul_sub, map_smul, same τ i, smul_zero]) k
        (Option.rec (fun u => (β.le_peak u).trans low) fun _ => ψ.le_peak) (Option.rec tiny fun _ => small)
        (Option.rec mV fun _ => measurable_step X.measurable simple τ) (Option.rec sub fun _ => Set.inter_subset_left) fun g m => m.2.symm.trans_le (l _), by
    have := (U none).unit_pos; have := (U leaf).unit_pos; have := β.area_nonneg
    grw [← onto, ← area]; exact le_of_eq (by simp [jets]; ring)⟩
  simpa using h.into un (Option.rec f₁ fun _ => ⟨lam (a.mem _), nhd, fit.trans (a.width leaf).ge⟩)
    (Option.rec f₂ fun _ => ⟨lam (b.mem _), nhd, fit.trans (by rw [b.width]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) r.le)⟩)
    (Option.rec β0 fun _ => z) a.disjoint b.disjoint (by simp only [jets, prod_mul_distrib, a.unit, b.unit]) p.le

theorem exists_upper_frames (hu : 24 * ψ.peak ≤ u) (hw : 24 * ψ.peak ≤ w) (hq : extensionWidthCost 2 * (2 * ψ.peak) ≤ q) (fit : S₀.bound * ψ.peak ≤ rate * w)
    (fit' : S₀.bound * ψ.peak ≤ rate * q) :
    ∃ T' ∈ v.frames, ∃ T₀ ∈ v.frames, ∃ T ∈ v.frames, T'.width = rate * (u + w + q + 18 * ψ.peak) ∧ T₀.width = rate * u ∧
      T.width = rate * w ∧ ∀ᶠ β in thin 𝔾, Into v.const (12 * ε) (v.pad T₀ β * v.pad T ψ) (v.pad T' β) := by
  have t := Divisor.peak_pos.2 z
  have c0 : 0 < q := hq.trans_lt' (by have := cost_decayConstant_pos 2; positivity)
  have u0 : 0 < u := by linarith
  have w0 : 0 < w := by linarith
  obtain ⟨L, s, s', T, U, o, a, b⟩ := exists_pairs L o (w := pair u w) (w' := pair (u + w + q + 18 * ψ.peak) q)
    (Option.rec u0 fun _ => w0) (Option.rec (by dsimp [pair]; positivity) fun _ => c0)
  obtain ⟨χ, θ, x, m, inv, ne, same, le⟩ := X.exists_cutoff L t hq
  obtain ⟨δ, d, α, simple, l, area⟩ := exists_steps z p
  obtain ⟨N, n, margin⟩ := exists_margin ψ d
  refine ⟨_, un.frames (lam (b.mem none)), _, un.frames (lam (a.mem none)), _, un.frames (lam (a.mem leaf)), (e.width_eq (lam (b.mem _))).trans (b.width _),
    (e.width_eq (lam (a.mem _))).trans (a.width _), (e.width_eq (lam (a.mem _))).trans (a.width _), ?_⟩
  filter_upwards [X.exists_map a b o t (E := L.mul θ * sheared L.toCuts X.y ψ.peak)
    (fills_mul (fills_sheared t.le (X.fills (mul_pos two_pos t) (by rintro (_ | _) <;> dsimp [pair] <;> linarith) o s)) m inv ne) simple
    (fun u => (l u).trans (ψ.lower_le_self δ u)) small ψ.le_peak (fun τ i => X.isTerm_upper t c0.le u0.le w0.le s.sec_mem i.2 x le) (fun τ i => by
      rw [box_congr (same _) (Option.rec ⟨t.le, le_rfl⟩ fun _ => i), ← box_mul m, ← mul_sheared _ i.2, ← Module.End.mul_apply _ (_ * _), ← mul_assoc,
        box_mul_leaf]
      exact box_mul m _) n, margin,
    thin_ne_zero, S₀.thin_fits (lam (a.mem none)), S₀.thin_fits (lam (b.mem none))] with β ⟨V, sub, mV, f, space, onto, kernel⟩ margin β0 f₁ f₂
  have unit : (T none).unit * (T leaf).unit = (U none).unit * (U leaf).unit := by simpa using a.unit.trans b.unit.symm
  replace kernel (y) := kernel (fun _ => y) (pair y (point X.y)) fun c k τ _ => by
    simp only [← map_smul]
    refine upper_mem x k mV (measurable_step X.measurable simple τ) fun p g a g' b u h => ?_
    replace b : τ ≤ _ := b.2.symm.trans_le (l _)
    exact (add_le_add_right b _).trans (margin g (sub a) g' u h (p.trans_le b))
  simp only [spaces, kernels, show (univ : Finset Two) = {none, leaf} from rfl, inf_insert, sup_insert, inf_singleton, sup_singleton, pair, Option.elim]
    at space onto kernel
  have D := b.disjoint (show none ≠ leaf from nofun)
  refine into_of_gathers un f₁ ⟨lam (a.mem _), nhd, fit.trans (a.width leaf).ge⟩ f₂ β0 z (a.disjoint nofun) (On.compl (U leaf).on_space D)
    (On.compl ((U leaf).on_K ..) D) ?_ p.le space kernel (le_trans ?_ onto)
  · rw [S₀.exc_K ⟨lam (b.mem _), nhd, fit'.trans (b.width leaf).ge⟩, ← mul_assoc, ← unit, mul_assoc]
  have := (U none).unit_pos; have := (U leaf).unit_pos; have := β.area_nonneg
  grw [← area]; exact le_of_eq (by linear_combination (1 - ε) * β.area * ψ.area * unit)

end

theorem _root_.SteinbergRankThree.Lam.twists (o : 1 ∈ L.window) (copies : v.HasCopies) (k : v.Corrects) : v.Twists := by
  obtain ⟨X, o⟩ := exists_small (L.isOpen_window.mem_nhds o)
  have r := rate_pos
  obtain ⟨c, c₀, c₁, c₂, c₃⟩ := ((eventually_ge_atTop (24 : ℝ)).and <| (eventually_ge_atTop (extensionWidthCost 1 * 2 : ℝ)).and <|
    (eventually_ge_atTop (extensionWidthCost 2 * 2 : ℝ)).and (eventually_ge_atTop (S₀.bound / rate))).exists
  rw [div_le_iff₀' r] at c₃
  have bound : S.bound ≤ rate * (2 * c) := by rw [e.bound_eq]; nlinarith
  have fits {T} {ψ : Profile 𝔾} (m : T ∈ v.frames) (s : tsupport ψ ⊆ X.V ∩ S.nhd) (w : rate * (2 * c) * ψ.peak ≤ T.width) : S.Fits T ψ :=
    ⟨v.subset m, fun _ m => (s m).2, (mul_le_mul_of_nonneg_right bound ψ.peak_nonneg).trans w⟩
  have natural {t W : ℝ} (l : rate * (2 * c) * t ≤ W) : ∃ w, 2 * c * t ≤ w ∧ W = rate * w := ⟨W / rate, by rwa [le_div_iff₀' r, ← mul_assoc], by field_simp⟩
  have lower {T₀ T T'} {ψ : Profile 𝔾} {ε : ℝ} (m₀ : T₀ ∈ v.frames) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (z : ψ ≠ 0) (s : tsupport ψ ⊆ X.V ∩ S.nhd)
      (w₀ : rate * (2 * c) * ψ.peak ≤ T₀.width) (w : rate * (2 * c) * ψ.peak ≤ T.width) (l : T'.width < T₀.width + T.width) (p : 0 < ε) :
      ∀ᶠ β in thin 𝔾, Into v.const ε (v.pad T' β) (v.pad T₀ β * v.pad T ψ) := by
    have t := Divisor.peak_pos.2 z
    obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := And.intro (natural w₀) (natural w)
    obtain ⟨q, q0, hq⟩ := exists_between (lt_min t (div_pos (sub_pos.2 l) (mul_pos r (by norm_num : (0 : ℝ) < 18))))
    rw [lt_min_iff, lt_div_iff₀ (by positivity)] at hq
    have wide : c * ψ.peak ≤ b - 18 * q := by nlinarith
    obtain ⟨U', n', U₀, n₀, U, n, e', e₀, e₁, h⟩ := exists_lower_frames un lam L X o z (fun _ m => (s m).1) (fun _ m => e.nhd_eq ▸ (s m).2) (ε := ε / 15) (by positivity)
      (u := a) (w := b - 18 * q) q0 (by nlinarith) (by nlinarith) (by nlinarith) (by grw [← wide, c₃, mul_assoc])
    rw [sub_add_cancel, ← eb] at e₁
    filter_upwards [h, thin_ne_zero, S.thin_fits (v.subset m'), S.thin_fits (v.subset n₀)] with β h β0 f g
    have p : 0 < ε / 15 := by positivity
    exact (((k.widen m' n' f β0 (by linarith [hq.2]) _ p).trans h).trans ((copies n₀ m₀ g β0 (e₀.trans ea.symm) _ p).mul
      (copies n m (fits n s (e₁ ▸ w)) z e₁ _ p))).mono (by linarith)
  have V := inter_mem X.V_mem S.nhd_mem
  refine ⟨⟨v.frames, rate * (2 * c), X.V ∩ S.nhd, le_rfl, v.exists_frame, v.move_mem, bound, V, Set.inter_subset_right, lower, ?_, ?_⟩⟩
  · intro T₀ T L ψ b m₀ m n d z s w₀ w b0 l
    obtain ⟨W, lo, hi⟩ := exists_between (show T.width ⊔ (b - T₀.width) < T.width + L.width from max_lt (lt_add_of_pos_right _ L.width_pos) (by linarith))
    rw [max_lt_iff] at lo
    obtain ⟨U, u, rfl⟩ := v.exists_frame (T.width_pos.trans lo.1)
    obtain ⟨B, mb, rfl⟩ := v.exists_frame b0
    filter_upwards [thin_ne_zero, thin_support (G := 𝔾) V, (tendsto_peak_thin.const_mul (rate * (2 * c))).eventually_le_const
      ((mul_zero _).trans_lt (lt_min T.width_pos L.width_pos))] with α a small wide ε p
    rw [le_min_iff] at wide
    have i := into_leaf v m u n d (fits m small wide.1) (fits n small wide.2) (fits m s w) (fits u s (w.trans lo.1.le)) a z (half_pos p) fun φ l z η =>
      have : rate * (2 * c) * φ.peak ≤ rate * (2 * c) * α.peak := mul_le_mul_of_nonneg_left (Divisor.peak_mono l) (by positivity)
      lower m n u z ((closure_mono fun u n => (((φ.nonneg u).lt_of_ne' n).trans_le (l u)).ne').trans small) (this.trans wide.1) (this.trans wide.2) hi
    filter_upwards [lower m₀ u mb z s w₀ (w.trans lo.1.le) (by linarith [lo.2]) (half_pos p), thin_ne_zero, S.thin_fits (v.subset mb),
      S.thin_fits (v.subset m₀)] with β h β0 f g
    simpa using (v.has_pad mb f β0).trans (h.trans (i.mul_left _))
      ((v.over_pad m₀ g β0).mul (over_leaf v m n d (fits m small wide.1) (fits n small wide.2) (fits m s w) a z))
  intro T₀ T T' ψ ε m₀ m m' z s w₀ w l p
  have t := Divisor.peak_pos.2 z
  obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := And.intro (natural w₀) (natural w)
  replace p : 0 < ε / 15 := by positivity
  obtain ⟨U', n', U₀, n₀, U, n, e', e₀, e₁, h⟩ := exists_upper_frames un lam L X o z (fun _ m => (s m).1) (fun _ m => e.nhd_eq ▸ (s m).2) p (u := a) (w := b)
    (q := c * ψ.peak) (by nlinarith) (by nlinarith) (by nlinarith) (by grw [← show c * ψ.peak ≤ b by nlinarith, c₃, mul_assoc]) (by grw [c₃, mul_assoc])
  filter_upwards [h, thin_ne_zero, S.thin_fits (v.subset n'), S.thin_fits (v.subset m₀)] with β h β0 f g
  exact ((((copies m₀ n₀ g β0 (ea.trans e₀.symm) _ p).mul (copies m n (fits m s w) z (eb.trans e₁.symm) _ p)).trans h).trans
    (k.widen n' m' f β0 (by nlinarith [mul_pos r t]) _ p)).mono (by linarith)

omit un in
theorem _root_.SteinbergRankThree.Surface.AtGeneric.twists (X : S₀.AtGeneric) (o : 1 ∈ L.window) (c : X.v.HasCopies) (k : X.v.Corrects) : X.v.Twists :=
  Lam.twists (e := X.e.comp (.ofFull S₀)) ⟨X.const_eq.ge, fun m => by rw [X.frames_eq, X.image_eq]; exact ⟨_, S₀.subset_full m, rfl⟩⟩ lam L o c k

end SteinbergRankThree.Lam.Twists
