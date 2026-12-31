import Gln.Reciprocity.FontaineMazur.Local.Infinity.SumInequality
import Gln.Reciprocity.FontaineMazur.Local.Infinity.DirectSum
import Gln.Reciprocity.FontaineMazur.Local.Infinity.RepresentationFamily
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.InfinitePlaces

noncomputable section

open MeasureTheory Real Filter Topology NumberField FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open FontaineMazurTheory.Local.Lattice (levels)
open scoped Matrix

namespace FontaineMazurTheory.Local.Infinity

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G}

variable (T) in
structure IsChart (v : T.Place) (h : ℂ → Pt K) : Prop extends IsPlane T h where
  disc : ∀ {σ : ℂ} {η : ℝ}, σ.re ≠ 0 → 0 < η → 0 < T.kernel v (h '' Metric.ball σ η)
  shell : ∃ m > 0, ∀ t > 0, .ofReal m ≤ T.kernel v {φ | φ.u ∈ Set.Icc t (t + 1) ∧ T.gal φ.sheet = 1}

def plane (h : ℂˣ →* Pt K) (s : ℂ) : Pt K := h (.mk0 (Complex.exp s) (Complex.exp_ne_zero s))

theorem isChart_plane [IsAlgClosed Ω] {v ψ h} (real : T.IsRealPlace v) (chart : T.IsComplexChart v ψ h) : IsChart T v (plane h) := by
  have u s : (plane h s).u = 2 * s.re := by simp [plane, chart.u_eq, Complex.norm_exp]
  have mem s := (chart.mem_range (plane h s)).1 ⟨_, rfl⟩
  refine ⟨⟨fun s => ?_, u, fun s => (mem s).2⟩, fun {σ η} ne pos => ?_, _, real.pos, fun t ht => ?_⟩
  · rw [plane, plane, ← map_inv]; exact congrArg h (Units.ext (by simp [Complex.exp_neg]))
  swap
  · exact le_trans (by simp) (real.isSpread.le_kernel (s := .Icc t (t + 1)) measurableSet_Icc fun _ m => ht.trans_le m.1)
  obtain ⟨j, -, -, -, two⟩ := real.exists_conj
  have cont : Continuous (plane h) := chart.continuous.comp (Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp)
  let C := (Set.Icc (σ.re - 1) (σ.re + 1) ×ℂ Set.Icc (-π) π) \ Complex.exp ⁻¹' (Complex.exp '' Metric.ball σ η)
  have compact : IsCompact C := (isCompact_Icc.reProdIm isCompact_Icc).diff ((Complex.isOpenMap_exp _ Metric.isOpen_ball).preimage Complex.continuous_exp)
  have near : ∀ᶠ φ in 𝓝 (plane h σ), φ ∈ (T.kernel v).support → φ ∈ plane h '' Metric.ball σ η := by
    filter_upwards [(compact.image cont).isClosed.compl_mem_nhds (x := plane h σ) (by
        rintro ⟨s, m, e⟩
        have re : s.re = σ.re := by linarith [u s, u σ, congrArg Pt.u e]
        exact m.2 ⟨σ, Metric.mem_ball_self pos, by simpa [plane, chart.character, Complex.norm_exp, re] using congrArg (ψ ·.sheet) e.symm⟩),
      (((Set.finite_singleton (T.gal j.sheet)).diff (t := {1})).isClosed.preimage
        (T.continuous_gal.comp TowerGroup.continuous_sheet)).compl_mem_nhds (x := plane h σ) fun m => m.2 (mem σ).2,
      (TowerGroup.continuous_u.tendsto' _ _ (u σ)).eventually (eventually_abs_sub_lt _ two_pos)] with φ out gal close supp
    obtain ⟨z, rfl⟩ := (chart.mem_range φ).2 ⟨.inr supp, by_contra fun n => gal ⟨(two φ (.inr supp)).resolve_left n, n⟩⟩
    have e : plane h (Complex.log z) = h z := congrArg h (Units.ext (Complex.exp_log z.ne_zero))
    rw [← e, u, abs_lt] at close
    by_contra n
    exact out ⟨_, ⟨⟨⟨by linarith [close.1], by linarith [close.2]⟩, (Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩,
      fun ⟨s, m, eq⟩ => n ⟨s, m, (congrArg h (Units.ext eq)).trans e⟩⟩, e⟩
  have supp : plane h σ ∈ (T.kernel v).support := (mem σ).1.resolve_left fun e => ne (by simpa [e] using u σ)
  exact ((Measure.mem_support_iff_forall _).1 supp _ near).trans_le <| measure_mono_ae <|
    Eventually.mono Measure.support_mem_ae fun _ m k => k m

variable [Registers G]

namespace Family

variable {M : ℕ → ℕ} [∀ k, NeZero (M k)] {H : Subgroup Gal(Ω/ℚ)} (F : Family T M H)

def Has (h : ℂ → Pt K) (a : ℂ × ℂ) (w : ℕ) : Prop := ∃ l ≠ 0, IsEigenform F.ρ h a w l

theorem eventually_witness {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] {a a₀ : N → ℂ × ℂ} {wt : N → ℕ} {σ : J → ℂ} {η : ℝ} {v h}
    (chart : IsChart T v h) (has : ∀ n, F.Has h (a n) (wt n)) (pos : 0 < η) (right : ∀ j, 2 ≤ (σ j).re) {B : N → J → ℂ}
    (inv : ∀ n n', ∑ j, B n j * character (a n') (σ j) = if n = n' then 1 else 0) (near : ∀ n, dist (a n) (a₀ n) < η) :
    ∀ᶠ m in 𝓝[>] 0, Nonempty (F.Witness a₀ wt σ η m v) := by
  classical
  choose l ne eigen using has
  choose i hi using fun n => Function.ne_iff.1 (ne n)
  let e n := ∑ j, B n j • F.ρ (h (σ j)) *ᵥ Pi.single (i n) (l n (i n))⁻¹
  have dual n n' : l n ⬝ᵥ e n' = if n = n' then 1 else 0 := by
    simp only [e, dotProduct_sum, dotProduct_smul, Matrix.dotProduct_mulVec, (eigen n).plane, smul_dotProduct, smul_eq_mul,
      ← mul_assoc, ← Finset.sum_mul, inv, eq_comm (a := n')]
    split_ifs with eq
    · subst eq; simpa using mul_inv_cancel₀ (hi n)
    · simp
  obtain ⟨m, m0, shell⟩ := chart.shell
  have bound (f : N → F.ι → ℂ) : ∀ᶠ m : ℝ in 𝓝[>] 0, ∀ n i, ‖f n i‖ ≤ m⁻¹ :=
    eventually_all.2 fun _ => eventually_all.2 fun _ => tendsto_inv_nhdsGT_zero.eventually_ge_atTop _
  have lim : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := (ENNReal.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [bound l, bound e, eventually_all.2 fun j => lim.eventually_le_const (chart.disc (two_pos.trans_le (right j)).ne' pos),
    lim.eventually_le_const (ENNReal.ofReal_pos.2 m0)] with m' hl he disc le
  exact ⟨h, chart.1, l, e, a, near, eigen, dual, hl, he, disc, fun t ht => le.trans (shell t ht)⟩

variable [levels.Moderate fun k => ZMod (M k)]

theorem has_sum (F' : Family T M H) {h a w} : F.Has h a w ∨ F'.Has h a w → (F.sum F').Has h a w := by
  rintro (⟨l, ne, e, c⟩ | ⟨l, ne, e, c⟩)
  · refine ⟨Sum.elim l 0, fun z => ne (congrArg (· ∘ Sum.inl) z), fun _ => ?_, fun _ => ?_⟩ <;> ext (_ | _) <;> simp [Matrix.vecMul_fromBlocks, e, c]
  · refine ⟨Sum.elim 0 l, fun z => ne (congrArg (· ∘ Sum.inr) z), fun _ => ?_, fun _ => ?_⟩ <;> ext (_ | _) <;> simp [Matrix.vecMul_fromBlocks, e, c]

theorem ae_monomial [BoundedPrimes fun k => ZMod (M k)] (conductor : T.LogConductor) {P : ℕ → ℕ} {w : ℕ} (pos : ∀ k, 0 < P k)
    (eq : ∀ k, M k = P k ^ (w + 1)) (large : ¬levels.Small fun k => log (P k)) (nested : F.IsNested fun k => 2 * log (P k)) :
    ∀ᵐ v, ∀ h, IsChart T v h → (∀ p ∈ triangle w, F.Has h (p.1, p.2) (p.1 + p.2)) → ∀ a, F.Has h a w → ∃ p ∈ triangle w, a = (↑p.1, ↑p.2) := by
  suffices ∀ a : ℂ × ℂ, (¬∃ p ∈ triangle w, a = (↑p.1, ↑p.2)) → ∃ U ∈ 𝓝 a, ∀ᵐ v, ∀ h, IsChart T v h →
      (∀ p ∈ triangle w, F.Has h (p.1, p.2) (p.1 + p.2)) → ∀ a' ∈ U, ¬F.Has h a' w by
    choose! U mem none using this
    obtain ⟨t, sub, countable, cover⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (s := {a : ℂ × ℂ | ¬∃ p ∈ triangle w, a = (↑p.1, ↑p.2)}) fun a new => mem_nhdsWithin_of_mem_nhds (mem a new)
    filter_upwards [(ae_ball_iff countable).2 fun a m => none a (sub m)] with v out h chart all a has
    by_contra new
    obtain ⟨a₀, m, near⟩ := Set.mem_iUnion₂.1 (cover new)
    exact out a₀ m h chart all a near has
  intro a new
  let b (n : Option (triangle w)) : ℂ × ℂ := n.elim a fun p => (p.1.1, p.1.2)
  let wt (n : Option (triangle w)) : ℕ := n.elim w fun p => p.1.1 + p.1.2
  have inj : Function.Injective b := by
    rintro (_ | p) (_ | p') e
    exacts [rfl, (new ⟨_, p'.2, e⟩).elim, (new ⟨_, p.2, e.symm⟩).elim, 
      congrArg some (Subtype.ext ((Nat.cast_injective (R := ℂ)).prodMap (Nat.cast_injective (R := ℂ)) e))]
  obtain ⟨J, _, σ, η, C, η0, η1, right, separate⟩ := exists_centres inj
  obtain ⟨m, -, m0, lim⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  have null n : volume {v | Nonempty (F.Witness b wt σ η (m n) v)} = 0 := by_contra fun ne => by
    obtain ⟨δ, le⟩ := F.count conductor pos eq nested (m0 n) η1 right separate ne
    refine large (small_of_elements (P := fun _ => G.points) (atDepth G δ) fun E => (le_rank_times E (M := M) (d := fun k => P k ^ w) eq).trans ?_)
    have := le E
    rw [Fintype.sum_option] at this
    simpa [wt] using (add_le_iff_nonpos_left.1 this :)
  refine ⟨_, Metric.ball_mem_nhds a η0, ?_⟩
  filter_upwards [ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (null n)] with v out h chart all a' close has
  let b' (n : Option (triangle w)) : ℂ × ℂ := n.elim a' fun p => (p.1.1, p.1.2)
  have near : ∀ n, dist (b' n) (b n) < η := Option.forall.2 ⟨close, fun _ => (dist_self _).trans_lt η0⟩
  obtain ⟨B, -, inv⟩ := separate b' near σ (by simp [η0])
  obtain ⟨n, wit⟩ := (lim.eventually (F.eventually_witness (a := b') (wt := wt) chart (Option.forall.2 ⟨has, fun p => all _ p.2⟩) η0 right inv near)).exists
  exact out n wit

end Family

variable (T) in
structure Boxed where
  {B : Boxes.Base}
  {ι : Type}
  [fintype : Fintype ι]
  [decidableEq : DecidableEq ι]
  [nonempty : Nonempty ι]
  {rep : Lattice.Rep T B ι}
  {σ : InfinitePlace B.E}
  far : Lattice.Far rep σ True
  w : ℕ
  β_eq : rep.β = w / 2

attribute [instance] Boxed.fintype Boxed.decidableEq Boxed.nonempty

def Boxed.Has (X : Boxed T) (h : ℂ → Pt K) (a : ℂ × ℂ) : Prop := ∃ l ≠ 0, ∀ s, l ᵥ* Family.realMatrix X.rep (h s) = character a s • l

theorem Boxed.exists_family (X : Boxed T) {M : ℕ → ℕ} [∀ k, NeZero (M k)] [levels.Moderate fun k => ZMod (M k)] [BoundedPrimes fun k => ZMod (M k)]
    {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k) (room : ∀ k : ℕ, 2 * log (M k) + Fintype.card (InfinitePlace X.B.E) * (X.w * q k) ≤ k * X.B.unit) :
    ∃ F : Family T M ⊥, F.IsNested q ∧ ∀ h a, X.Has h a → F.Has h a X.w := by
  refine ⟨.ofFar X.far (fun k => le_of_add_le_of_nonneg_left (room k) (by have := hq k; positivity)) (by rw [X.β_eq]; positivity) bot_le,
    Family.isNested_ofFar _ _ _ _ hq fun k => by rw [X.β_eq]; linarith [room k], fun h a ⟨l, ne, e⟩ => ?_⟩
  have key {A : Matrix X.ι X.ι ℂ} {c : ℂ} (e : l ᵥ* A = c • l) :
      (fun p : X.ι × X.ι => l p.1) ᵥ* Matrix.blockDiagonal (fun _ => A) = c • fun p : X.ι × X.ι => l p.1 := funext fun p => by
    simpa [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using congrFun e p.1
  exact ⟨fun p => l p.1, fun z => ne (funext fun i => congrFun z (i, i)), fun s => key (e s),
    fun t => key (by simp [Family.realMatrix, X.rep.real_one, X.β_eq, Matrix.vecMul_smul])⟩

theorem ae_monomial (conductor : T.LogConductor) {J : Type} [Finite J] (X : J → Boxed T) (Y : Boxed T) :
    ∀ᵐ v, ∀ h, IsChart T v h → (∀ p ∈ triangle Y.w, ∃ j, (X j).w = p.1 + p.2 ∧ (X j).Has h (p.1, p.2)) → ∀ a, Y.Has h a →
      ∃ p ∈ triangle Y.w, a = (↑p.1, ↑p.2) := by
  have le (n k : ℕ) : log (2 ^ (k / n) : ℕ) ≤ k * (log 2 / n) := by
    grw [Nat.cast_pow, log_pow, Nat.cast_div_le]; exact le_of_eq (by push_cast; ring)
  have room (X : Boxed T) : ∀ᶠ n in atTop, ∀ k : ℕ, 2 * log ((2 ^ (k / n)) ^ (Y.w + 1) : ℕ) +
      Fintype.card (InfinitePlace X.B.E) * (X.w * (2 * log (2 ^ (k / n) : ℕ))) ≤ k * X.B.unit := by
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (2 * (Y.w + 1 + Fintype.card (InfinitePlace X.B.E) * X.w) * log 2)).eventually_le_const
      X.B.unit_pos] with n h k
    grw [Nat.cast_pow _ (Y.w + 1), log_pow, le, ← h]; exact le_of_eq (by push_cast; ring)
  obtain ⟨n, n0, roomY, roomX⟩ := ((eventually_gt_atTop 0).and ((room Y).and (eventually_all.2 fun j => room (X j)))).exists
  have : levels.Moderate fun k => ZMod ((2 ^ (k / n)) ^ (Y.w + 1)) := ⟨fun _ => inferInstance,
    levels.bounded_of_le ((Y.w + 1 : ℕ) * (log 2 / n)) fun k => by
      change _ ≤ _ * (k : ℝ); grw [Nat.card_zmod, Nat.cast_pow _ (Y.w + 1), log_pow, le]; exact le_of_eq (by ring)⟩
  have : BoundedPrimes fun k => ZMod ((2 ^ (k / n)) ^ (Y.w + 1)) :=
    .of_dvd (A := fun _ => Bool) inferInstance fun k => ⟨k / n * (Y.w + 1), by simp [pow_mul]⟩
  have q0 (k : ℕ) : 0 ≤ 2 * log (2 ^ (k / n) : ℕ) := mul_nonneg zero_le_two (log_natCast_nonneg _)
  have sum (s : Finset J) : ∃ F : Family T (fun k => (2 ^ (k / n)) ^ (Y.w + 1)) ⊥, (F.IsNested fun k => 2 * log (2 ^ (k / n) : ℕ)) ∧
      (∀ h a, Y.Has h a → F.Has h a Y.w) ∧ ∀ j ∈ s, ∀ h a, (X j).Has h a → F.Has h a (X j).w := by
    induction s using Finset.cons_induction with
    | empty => exact (Y.exists_family q0 roomY).imp fun _ h => ⟨h.1, h.2, by simp⟩
    | cons j s _ ih =>
      obtain ⟨F, nested, first, rest⟩ := ih
      obtain ⟨F', nested', has⟩ := (X j).exists_family q0 (roomX j)
      exact ⟨_, nested.sum nested' q0, fun h a k => F.has_sum F' (.inl (first h a k)), (Finset.forall_mem_cons ..).2
        ⟨fun h a k => F.has_sum F' (.inr (has h a k)), fun j m h a k => F.has_sum F' (.inl (rest j m h a k))⟩⟩
  have := Fintype.ofFinite J
  obtain ⟨F, nested, first, rest⟩ := sum .univ
  refine (F.ae_monomial conductor (fun _ => Nat.two_pow_pos _) (fun _ => rfl) (fun small => ?_) nested).mono fun v key h chart all a has =>
    key h chart (fun p m => let ⟨j, e, k⟩ := all p m; e ▸ rest j (Finset.mem_univ j) _ _ k) a (first _ _ has)
  obtain ⟨k, h⟩ := eventually_atTop.1 (small (log 2 / (2 * n)) (by positivity))
  have := h (n * (k + 1)) (by nlinarith)
  simp only [Nat.mul_div_cancel_left _ n0, Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat] at this
  field_simp at this
  linarith

end FontaineMazurTheory.Local.Infinity
