import Gln.Motives.AbelianVarieties.Shtukas.Theta.Sections.ValuesDetermineAverage
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Sections.CongruentPoints
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Theta.Sections
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology MeasureTheory

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {W : HeightedPlaceSystem} [HeightAverageLaws] [Steps W] [Upper W] [Lower W] [HasCounts W] {I : Index} {Y : Coeff W I ℓ}
  {X : Family ℓ ι} (𝒞 : X.Curves) {x x' : I → X.Pt} {T : Y.Setup ι} {f : ℝ → ℝ}

structure IsSetupOfPoint (Q : I → 𝒞.Patch → Prop) (x : I → X.Pt) (T : Y.Setup ι) : Prop where
  size : I.HasSize T.s 0
  germs : ∀ᶠ i in I.𝒰, ∃ (π : _) (h : 𝒞.In π (x i)), T.G i = 𝒞.germs h (Y.n i) ∧ Q i π

def IntAt (x : I → X.Pt) (T : Y.Setup ι) (i : I) (v : AlgebraicPrime) : Prop :=
  ∃ (π : _) (h : 𝒞.In π (x i)), T.G i = 𝒞.germs h (Y.n i) ∧ 𝒞.Int π (x i) v

structure Computed (Q : I → 𝒞.Patch → Prop) (f : ℝ → ℝ) (x : I → X.Pt) (Z : ∀ i, W.Flag (Y.Big ι i)) : Prop where
  law : HasLaw W Z (Y.σ ι)
  computes (T : Y.Setup ι) : IsSetupOfPoint 𝒞 Q x T → Computes 𝒞.C T f Z

variable (Y) in
theorem exists_setup {P : I → 𝒞.Patch → Prop} {s : I → ℝ} (h : ∀ᶠ i in I.𝒰, ∃ π, 𝒞.In π (x i) ∧ P i π) (hs : I.HasSize s 0) :
    ∃ T : Y.Setup ι, IsSetupOfPoint 𝒞 P x T ∧ ∀ᶠ i in I.𝒰, T.s i = s i := by
  have (i : I) : Nonempty {π // 𝒞.In π (x i)} := nonempty_subtype.2 (𝒞.exists_in _)
  obtain ⟨π, k⟩ := I.skolem (α := fun i => {π // 𝒞.In π (x i)}) (P := fun i π => P i π.1)
    (h.mono fun i ⟨π, a, b⟩ => ⟨⟨π, a⟩, b⟩)
  have e : ∀ᶠ i in I.𝒰, s i = if 0 < s i then s i else 1 := hs.pos.mono fun i h => by simp [h]
  exact ⟨⟨fun i => (HasCounts.out _ _).some, fun i => 𝒞.germs (π i).2 _, fun _ => (nonempty_cosets X.two_le).some,
    fun i => if 0 < s i then s i else 1, fun i => by split_ifs <;> positivity, fun i => 𝒞.card_le _ _⟩,
    ⟨hs.congr e, k.mono fun i k => ⟨_, _, rfl, k⟩⟩, e.mono fun i => Eq.symm⟩

variable {𝒞} {Q : I → 𝒞.Patch → Prop}

theorem IsSetupOfPoint.isRegularSetup_of_isSetupOfPoint (h : IsSetupOfPoint 𝒞 Q x T) : IsRegularSetup T :=
  ⟨h.size, h.germs.mono fun _ ⟨_, k, e, _⟩ => (𝒞.int_eventually k).imp fun _ r v p => e ▸ 𝒞.regular k _ (r v p)⟩

theorem IntAt.regular {i v} : IntAt 𝒞 x T i v → (T.G i).Regular v | ⟨_, k, e, r⟩ => e ▸ 𝒞.regular k _ r

variable (𝒞 Y) in
theorem exists_below : ∃ c, I.HasSize c 0 ∧ (∀ i, I.U i ≤ c i) ∧ ∀ {Q x} {T : Y.Setup ι} {H : I → ℝ}, IsSetupOfPoint 𝒞 Q x T →
    (∀ᶠ i in I.𝒰, X.h (x i) * (T.s i * c i) ≤ H i) → Below T H := by
  obtain ⟨k, b⟩ := 𝒞.height
  have one (i) : 1 ≤ ((Y.n i : ℝ) + 2) ^ k + 1 := le_add_of_nonneg_left (by positivity)
  refine ⟨fun i => (((Y.n i : ℝ) + 2) ^ k + 1) * I.U i,
    ((((Y.modulus.poly.add (.const 2)).pow k).add (.const 1)).negligible.hasSize (.of_forall one)).mul₀ I.hasSize_U,
    fun i => le_mul_of_one_le_left (I.U_nonneg i) (one i), fun {_ x T H} o le => ?_⟩
  filter_upwards [o.germs, le] with i ⟨π, h, e, _⟩ le
  have := T.s_pos i; have := I.U_pos i
  have a : (∫ v, (T.G i).b v) + 1 ≤ X.h (x i) * (((Y.n i : ℝ) + 2) ^ k + 1) := by
    rw [e]; linarith [b h (Y.n i), X.one_le_h (x i)]
  grw [a, ← le]; exact le_of_eq (by ring)

section
variable {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {y z u : ∀ i, W.Flag (Ω i)}

theorem step_move (e : ∀ i, Ω i ≃ Ω i) (θ i) : step W (fun i => W.move (e i) (y i)) θ i = W.map (e i) (step W y θ i) :=
  W.cut_move ..

theorem law_move {σ} (h : HasLaw W y σ) (e : ∀ i, Ω i ≃ Ω i) : HasLaw W (fun i => W.move (e i) (y i)) σ :=
  ⟨h.pos, h.tame.move (S := fun _ => W.toSystem) e, fun θ => by simpa only [step_move, len_map] using h.tendsto θ⟩

theorem sameAt_congr {ω Δ} (h : (W.generic I).Same y z) (k : W.SameAt ω Δ y u) : W.SameAt ω Δ z u := fun ε hε => by
  filter_upwards [same_iff.1 h _ (half_pos hε), k _ (half_pos hε)] with i a b
  linarith [dist_triangle_left ((W.red (ω i) (Δ i)).flag (z i)) ((W.red (ω i) (Δ i)).flag (u i)) ((W.red (ω i) (Δ i)).flag (y i)),
    (W.red (ω i) (Δ i)).dist_flag_le (y i) (z i)]

end

theorem plus_move (B : I → GL ι ℤ_[ℓ]) (Z : ∀ i, W.Flag (ι → Y.V i)) :
    (Y.plus fun i => W.move (actEquiv _ (B i)).toEquiv (Z i)) = fun i => W.move (onBig Y i (B i)) (Y.plus Z i) := by
  ext1 i; rw [onBig, Coeff.plus, Coeff.plus, W.move_oplus, W.move_refl]

theorem Computed.carry {Z} (h : Computed 𝒞 ⊤ f x' (Y.plus Z)) (hs : I.HasSize T.s 0) {ω : I → W.Place} {Δ e : I → ℝ}
    (k : ∀ᶠ i in I.𝒰, IntAt 𝒞 x T i (W.pri (ω i)) ∧ 0 < e i ∧ X.Cong (W.pri (ω i)) (e i) (x' i) (x i) ∧ 0 < Δ i ∧
      Δ i * I.U i ≤ T.s i * (e i * Real.log (W.pri (ω i)).p))
    (p : Par ι Y 𝒞.C) {ρ} (hρ : 0 < ρ) (le : p.ε ≤ f (ρ / 2)) : ∀ᶠ i in I.𝒰, p.Enough ρ (p.sol T i (ω i) (Δ i)
      (step W (Y.plus fun i => W.move (actEquiv _ (X.carry (W.pri (ω i)) (x' i) (x i))).toEquiv (Z i)) p.θ i)) := by
  let B i := X.carry (W.pri (ω i)) (x' i) (x i)
  let α i := {G : Germs (Tors ℓ ι (Y.n i)) // (G.D = (T.G i).D)}
  have (i : I) : Nonempty (α i) := ⟨⟨_, rfl⟩⟩
  obtain ⟨G, g⟩ := I.skolem (α := α) (P := fun i G => (∃ (π : _) (h : 𝒞.In π (x' i)), G.1 = 𝒞.germs h (Y.n i) ∧ True) ∧
      G.1.Regular (W.pri (ω i)) ∧
      G.1.Transport (T.G i) (W.pri (ω i)) (padicMatrixToZModPow (Y.n i) (B i).val).mulVec 𝒞.C (e i * Real.log (W.pri (ω i)).p)) <|
    k.mono fun i ⟨⟨π, a, b, c⟩, he, co, _⟩ => by
      obtain ⟨π', a', c', d, t⟩ := 𝒞.transport a (Y.n i) he co c
      exact ⟨⟨_, b ▸ d⟩, ⟨_, _, rfl, trivial⟩, 𝒞.regular _ _ c', by dsimp only; rwa [b]⟩
  let T' : Y.Setup ι := ⟨T.K, fun i => (G i).1, fun i => pull (B i) (T.m i), T.s, T.s_pos, fun i => (G i).2.symm ▸ T.card_le i⟩
  have hC := one_pos.trans_le 𝒞.one_le
  have := hℓ.out.pos
  filter_upwards [h.computes T' ⟨hs, g.mono fun _ g => g.1⟩ p _ (half_pos hρ) le, k, g, n_ne Y,
    (I.tendsto_div (4 * 𝒞.C ^ 2 * ℓ ^ Fintype.card ι)).eventually (ge_mem_nhds (mul_pos (half_pos hρ) p.η_pos))]
    with i c ⟨int, he, co, hΔ, d⟩ g hn u
  have a := carry_le (T' := T') (T := T) (θ := p.θ) (η := p.η) (P := step W (Y.plus Z) p.θ i) hn p.q_pos hΔ hC
    (mul_pos he (Real.log_pos (Nat.one_lt_cast.2 int.regular.prime.one_lt))) rfl rfl rfl (G i).2
    (let ⟨_, _, b, _⟩ := int; b ▸ 𝒞.le_card _ _) g.2.1 int.regular g.2.2
  have hU := I.U_pos i
  have : Δ i / (T.s i * (e i * Real.log (W.pri (ω i)).p)) ≤ (I.U i)⁻¹ :=
    (div_le_div_of_nonneg_left hΔ.le (by positivity) d).trans_eq (by field_simp)
  grw [this, ← div_eq_mul_inv, u] at a
  rw [plus_move, step_move]
  exact le_of_add_le_add_right (le_trans (by linarith) (le_trans c a))

theorem computed_avg (hf : ∀ ρ > 0, 0 < f ρ) (hQ : ∀ i, ∃ π, 𝒞.In π (x i) ∧ Q i π)
    {w : I → Weight} {M : ∀ i, AlgebraicPrime → W.Flag (ι → Y.V i)} {h c κ : I → ℝ}
    (marks : ∀ i, (w i).Marks (M i))
    (law : ∀ v : I → AlgebraicPrime, (∀ i, (w i).d (v i) ≠ 0) → HasLaw W (Y.plus fun i => M i (v i)) (Y.σ ι))
    (one : ∀ i, 1 ≤ h i) (hc : I.HasSize c 0) (hκ : ∀ i v, (w i).d v ≤ κ i)
    (l₁ : ∀ T : Y.Setup ι, IsSetupOfPoint 𝒞 Q x T → (Below T fun i => h i * (T.s i * c i)) ∧
      Local 𝒞.C T f w (fun i v => W.oplus (Y.y i) (M i v)) fun i v => h i * (T.s i * c i) * (w i).d v)
    (l₂ : ∀ T : Y.Setup ι, IsSetupOfPoint 𝒞 Q x T → ∀ m, I.HasSize m 0 → (∀ᶠ i in I.𝒰, T.s i * c i ≤ m i) →
      Local 𝒞.C T f w (fun i v => W.oplus (Y.y i) (M i v)) fun i _ => h i * m i * κ i * I.U i) :
    let Z := Y.plus fun i => W.avg (w i) (h i) (M i)
    Computed 𝒞 Q (worse f) x Z ∧ W.Low Z h ∧ ∀ m, I.HasSize m 0 → (∀ i, 1 ≤ m i) → ∀ᶠ ω in I.nearly fun i => W.weighted (w i),
      W.SameAt ω (fun i => h i * m i * κ i * I.U i) Z (Y.plus fun i => M i (W.pri (ω i))) := by
  intro Z
  let M' i v := W.oplus (Y.y i) (M i v)
  let Z₁ i := W.avg (w i) (h i) (M' i)
  have pos (i) := one_pos.trans_le (one i)
  have marks' (i) : (w i).Marks (M' i) := (marks i).comp _
  have base (T : Y.Setup ι) (o : IsSetupOfPoint 𝒞 Q x T) {s m : I → ℝ} (hm : I.HasSize m 0)
      (le : ∀ᶠ i in I.𝒰, 4 * (h i * (T.s i * c i)) * I.U i ≤ s i ∧ s i ≤ h i * m i) :=
    computes_avg (s := s) 𝒞.one_le hf o.isRegularSetup_of_isSetupOfPoint (l₁ T o).1 marks' law (l₁ T o).2
      (l₂ T o m hm <| (le.and hc.pos).mono fun i ⟨k, c⟩ => le_of_mul_le_mul_left
        (by nlinarith [k.1, k.2, I.one_le i, mul_pos (pos i) (mul_pos (T.s_pos i) c)]) (pos i))
      ((le.and hm.pos).mono fun i ⟨k, _⟩ => ⟨k.1, fun v => by
        have := (w i).nonneg v; have := I.U_pos i; have := pos i; grw [k.2, hκ i v]⟩)
  have tiny {m : I → ℝ} (hm : I.HasSize m 0) (le : ∀ i, 1 ≤ m i) : HasLaw W Z₁ (Y.σ ι) ∧ W.Light Z₁ (fun i => h i / m i) ∧
      ∀ᶠ ω in I.nearly fun i => W.weighted (w i), W.SameAt ω (fun i => h i * m i * κ i * I.U i) Z₁ fun i => M' i (W.pri (ω i)) := by
    obtain ⟨T, o, e⟩ := exists_setup Y 𝒞 (.of_forall hQ)
      (((hc.const_mul four_pos).mul₀ I.hasSize_U).mul₀ hm).inv₀
    have e : ∀ᶠ i in I.𝒰, 4 * (h i * (T.s i * c i)) * I.U i = h i / m i := (e.and hc.pos).mono fun i ⟨e, _⟩ => by
      have := I.U_pos i; rw [e]; field_simp
    obtain ⟨a, b, c, -⟩ := base T o (s := h) hm <| e.mono fun i e =>
      ⟨e.trans_le (div_le_self (pos i).le (le i)), le_mul_of_one_le_right (pos i).le (le i)⟩
    exact ⟨a, b.mono one_pos (e.mono fun i e => by rw [e, one_mul]), c⟩
  have same : (W.generic I).Same Z₁ Z := same_iff.2 fun ε hε =>
    (same_iff.1 ((Y.low.light.mono (H' := h) one_pos (.of_forall fun i => by simpa using one i)).avg_const (w := w)
      (.of_forall pos)) ε hε).mono fun i k => by
      simp only [Z₁, M', Z, Coeff.plus, W.avg_oplus (.const _) (marks i)]
      exact (W.dist_oplus_le ..).trans (by simpa using k)
  have law₁ := (tiny .one fun _ => le_rfl).1
  refine ⟨⟨(Steps.same law₁ same).1, fun T o => ?_⟩, HeightedPlaceSystem.low_of_light fun m hm => ?_,
    fun m hm le => (tiny hm le).2.2.mono fun ω => sameAt_congr same⟩
  · obtain ⟨m, hm, le, le'⟩ : ∃ m, I.HasSize m 0 ∧ (∀ i, 1 ≤ m i) ∧ ∀ i, 4 * (T.s i * c i) * I.U i ≤ m i :=
      ⟨_, (((o.size.mul₀ hc).const_mul four_pos).mul₀ I.hasSize_U).max .one, fun _ => le_max_right .., fun _ => le_max_left ..⟩
    have pos' : ∀ i, 0 < h i * m i := fun i => mul_pos (pos i) (one_pos.trans_le (le i))
    obtain ⟨-, b, c⟩ := tiny hm le
    refine (base T o (s := fun i => h i * m i) hm (.of_forall fun i => ⟨by nlinarith [le' i, pos i], le_rfl⟩)).2.2.2 _ <|
      same_trans (same_symm ?_) <| same_trans ((b.mono one_pos <| .of_forall fun i => ?_).avg_const (w := w) (.of_forall pos')) same
    · refine HeightedPlaceSystem.Marking.same_avg_local ⟨.of_forall fun _ => .const _, fun _ _ => law₁.tame⟩
        ⟨.of_forall marks', fun v k => (law v k).tame⟩ (.of_forall fun i => ⟨pos' i, fun v => ?_⟩) (c.mono fun _ k => k.same)
      have := I.U_pos i; have := pos' i; grw [hκ i v]
    · rw [one_mul]; exact (div_le_self (pos i).le (le i)).trans (le_mul_of_one_le_right (pos i).le (le i))
  · exact ((tiny (hm.max .one) fun _ => le_max_right ..).2.1.congr same).mono one_pos <| hm.pos.mono fun i k => by
      rw [one_mul]; exact div_le_div_of_nonneg_left (pos i).le k (le_max_left ..)

theorem nearly_mild {c} (h : Mild X.h c) (hx : X.Small x) : ∃ b, I.HasSize b 0 ∧ (∀ i, 1 ≤ b i) ∧
    ∀ᶠ ω in I.nearly fun _ => W.weighted atInfinity, ∀ᶠ i in I.𝒰, (W.pri (ω i)).p = 0 → c (x i) (W.pri (ω i)) ≤ b i := by
  obtain ⟨k, h⟩ := h
  refine ⟨_, (I.hasSize_U.mul₀ (Index.Negligible.hasSize hx (.of_forall fun _ => X.one_le_h _))).pow₀ k,
    fun i => one_le_pow₀ (one_le_mul_of_one_le_of_one_le (I.one_le i) (X.one_le_h _)), ?_⟩
  refine (Index.nearly_eventually_iff_le (p := fun i ω => (W.pri ω).p = 0 → c (x i) (W.pri ω) ≤ (I.U i * X.h (x i)) ^ k)).2
    fun ε hε => ?_
  filter_upwards [I.eventually_ge 2, I.eventually_ge ε⁻¹] with i two le
  simp only [Classical.not_imp, not_le]
  refine ((W.measurePreserving_prime_weighted atInfinity).measure_preimage_le {v | v.p = 0 ∧ (I.U i * X.h (x i)) ^ k < c (x i) v}).trans <|
    le_trans ?_ ((h (x i) _ two).trans (ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ hε le)))
  refine ((withDensity_mono (g := 1) <| .of_forall fun v => ?_).trans_eq withDensity_one) _
  simp only [atInfinity]; split_ifs <;> simp

variable (𝒞 Y)

theorem small (hx : X.Small x) : let Z := Y.plus fun i => X.bettiFlagAverage W (x i) (Y.y i)
    Computed 𝒞 ⊤ (worse id) x Z ∧ W.Low Z (fun _ => 1) ∧ ∀ Δ, I.Negligible Δ → ∀ᶠ ω in I.nearly fun _ => W.weighted atInfinity,
      W.SameAt ω Δ Z (Y.plus fun i => bettiFlag W.toSpaces (X.betti (x i) (W.pri (ω i))) (Y.y i)) := by
  obtain ⟨c, hc, cU, below⟩ := exists_below Y 𝒞
  obtain ⟨c', mild, peaks⟩ := 𝒞.peaks
  obtain ⟨b, hb, b₁, most⟩ := nearly_mild (W := W) mild hx
  have big := (hc.mul₀ hb).mul₀ (Index.Negligible.hasSize hx (.of_forall fun _ => X.one_le_h _))
  have loc (T : Y.Setup ι) (o : IsSetupOfPoint 𝒞 ⊤ x T) {H : I → ℝ} {Δ : I → AlgebraicPrime → ℝ} (hH : I.Negligible H)
      (le : ∀ᶠ i in I.𝒰, T.s i * (c i * b i * X.h (x i)) ≤ H i) (e : ∀ i v, atInfinity.d v = 1 → Δ i v = H i) :
      Local 𝒞.C T id (fun _ => atInfinity) (fun i v => W.oplus (Y.y i) (bettiFlag W.toSpaces (X.betti (x i) v) (Y.y i))) Δ := by
    intro p ρ hρ hε
    have B : Below T H := below o <| le.mono fun i le => by
      have := T.s_pos i; have := (I.U_pos i).trans_le (cU i); have := X.one_le_h (x i)
      grw [← le, ← b₁ i]; exact le_of_eq (by ring)
    have L := B.liouville p.θ o.size p.q_pos p.η_pos.le (mul_pos p.ε_pos p.η_pos) fun _ => atInfinity
    filter_upwards [most, nearly_pos (W := W) fun _ : I => atInfinity, L (fun _ => ⊤) fun _ => W.ht_top _,
      L (fun _ => ⊥) fun _ => W.ht_bot _] with ω most d l₁ l₂
    have z : ∀ᶠ i in I.𝒰, (W.pri (ω i)).p = 0 := d.mono fun i d => by_contra fun k => d.ne' (ite_eq_right k)
    have low := p.lower T ω H (fun i => c' (x i) (W.pri (ω i))) (fun i => X.betti (x i) (W.pri (ω i))) o.size hH <| by
      filter_upwards [most, z, le, o.germs, Steps.large Y hb.sizeLE] with i most z le ⟨π, h, g, _⟩ large
      obtain ⟨u, v⟩ := peaks h (Y.n i) _ z ((most z).trans large)
      refine ⟨by rwa [W.underlyingPrime_p_eq_char] at z, u, ?_, g ▸ 𝒞.le_card _ _, g ▸ v⟩
      have := T.s_pos i; have := I.U_pos i; have := this.trans_le (cU i); have := b₁ i
      grw [← le, most z, ← X.one_le_h (x i), cU i]; exact le_of_eq (by ring)
    filter_upwards [low, l₁, l₂, z, o.isRegularSetup_of_isSetupOfPoint.upper p, B.pos] with i low l₁ l₂ z ⟨u₁, u₂⟩ pos
    have d : atInfinity.d (W.pri (ω i)) = 1 := ite_eq_left z
    rw [d, mul_one] at l₁ l₂
    rw [e _ _ d]
    unfold Par.gen at u₁ u₂
    exact ⟨⟨pos, l₁.trans (by linarith), l₂.trans (by linarith)⟩,
      le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hε p.η_pos.le) _) low⟩
  obtain ⟨r₁, r₂, r₃⟩ := computed_avg (𝒞 := 𝒞) (Q := ⊤) (x := x) (f := id) (h := fun _ => 1) (κ := fun _ => 1) (w := fun _ => atInfinity)
    (M := fun i v => bettiFlag W.toSpaces (X.betti (x i) v) (Y.y i)) (fun _ h => h)
    (fun i => (𝒞.exists_in _).imp fun _ h => ⟨h, trivial⟩)
    (fun i => (X.locConst_betti (x i) (Y.n i)).imp fun _ k g hg v _ => by
      simp only [bettiFlag, Steps.actEquiv_congr Y (k g hg v)])
    (fun v _ => Steps.law_betti Y _) (fun _ => le_rfl) big (fun i v => by simp only [atInfinity]; split_ifs <;> simp)
    (fun T o => ⟨below o <| .of_forall fun i => by
        have := T.s_pos i; have := (I.U_pos i).trans_le (cU i); have := X.one_le_h (x i)
        grw [← b₁ i]; exact le_of_eq (by ring),
      loc T o (o.size.mul₀ big).sizeLE (.of_forall fun _ => le_rfl) fun i v d => by simp [d]⟩)
    fun T o m hm le => loc T o (hm.mul₀ I.hasSize_U).sizeLE
      ((le.and hm.pos).mono fun i k => k.1.trans (le_mul_of_one_le_right k.2.le (I.one_le i))) fun i v _ => by simp
  refine ⟨r₁, r₂, fun Δ hΔ => ?_⟩
  filter_upwards [r₃ _ (Index.Negligible.hasSize (hΔ.max (.const 1)) (.of_forall fun _ => le_max_right ..)) fun _ => le_max_right ..]
    with ω k ε hε
  refine (k ε hε).mono fun i => le_trans (W.monotone_dist _ _ _ ?_)
  nlinarith [le_max_left (Δ i) 1, le_max_right (Δ i) 1, I.one_le i]

end ShtukaTheory.Theta.Sections
