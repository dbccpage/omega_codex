import Gln.Motives.AbelianVarieties.Shtukas.Theta.Sections.PointValues
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Theta.Sections
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology MeasureTheory

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {W : HeightedPlaceSystem} [HeightAverageLaws] [Steps W] [Upper W] [Lower W] [HasCounts W] {I : Index} {Y : Coeff W I ℓ}
  {X : Family ℓ ι} {𝒞 : X.Curves} {x x' : I → X.Pt} {T : Y.Setup ι} {f : ℝ → ℝ}
  {ω : I → W.Place} {Δ : I → ℝ} {Z Z' : ∀ i, W.Flag (Y.Big ι i)}

variable (𝒞 T ω Δ Z) in
structure Here : Prop where
  law : HasLaw W Z (Y.σ ι)
  enough : ∀ ρ > 0, ∃ ε > 0, ∀ p : Par ι Y 𝒞.C, p.ε ≤ ε → ∀ᶠ i in I.𝒰, p.Enough ρ (p.sol T i (ω i) (Δ i) (step W Z p.θ i))

theorem Computed.here {Q} (h : Computed 𝒞 Q f x Z) (hf : ∀ ρ > 0, 0 < f ρ) (o : IsSetupOfPoint 𝒞 Q x T) (pos : ∀ᶠ i in I.𝒰, 0 < Δ i) :
    Here 𝒞 T ω Δ Z :=
  ⟨h.law, fun ρ hρ => ⟨_, hf ρ hρ, fun p le => ((h.computes T o p ρ hρ le).and pos).mono fun _ k => le_trans k.1 (p.gen_le T _ _ k.2)⟩⟩

theorem Here.sameAt (h : Here 𝒞 T ω Δ Z) (h' : Here 𝒞 T ω Δ Z')
    (r : ∀ᶠ i in I.𝒰, 0 < Δ i ∧ (T.G i).Regular (W.pri (ω i))) (o : OppAt W ω Δ Y.y Y.Λ) : W.SameAt ω Δ Z Z' := by
  refine (Steps.sameAt h.law h'.law).2 fun θ ρ hρ => ?_
  obtain ⟨a, ha, k⟩ := h.enough (ρ / 8) (by positivity)
  obtain ⟨b, hb, k'⟩ := h'.enough (ρ / 8) (by positivity)
  obtain ⟨p, rfl, e⟩ := exists_par ι Y 𝒞.one_le θ (by positivity : 0 < min (ρ / 8) (min a b))
  have e := e.le
  simp only [le_min_iff] at e
  filter_upwards [k p e.2.1, k' p e.2.2, p.reg r o, n_ne Y] with i k k' r hn
  exact le_trans (by linarith [e.1]) (r.unique hn k k')

theorem half_rate {f : ℝ → ℝ} (hf : ∀ ρ > 0, 0 < f ρ) : ∀ ρ > 0, 0 < f (ρ / 2) := fun _ h => hf _ (half_pos h)

theorem small_rate : ∀ ρ > 0, 0 < worse id ρ := worse_pos fun _ h => h

def Spread (x : I → X.Pt) (w : I → Weight) : Prop := ∀ i v, (w i).d v * (Real.exp (I.U i) * X.h (x i)) ≤ 1

def Shallow (w : I → Weight) (Δ : I → AlgebraicPrime → ℝ) : Prop :=
  ∃ m, I.HasSize m 0 ∧ ∀ᶠ i in I.𝒰, ∀ v, 0 < (w i).d v → 0 < Δ i v ∧ Δ i v ≤ m i / Real.exp (I.U i)

variable {w : I → Weight}

theorem Spread.le (h : Spread x w) (i v) : (w i).d v ≤ 1 / (Real.exp (I.U i) * X.h (x i)) :=
  (le_div_iff₀ (by have := X.one_le_h (x i); positivity)).2 (h i v)

theorem Spread.shallow (h : Spread x w) {m} (hm : I.HasSize m 0) : Shallow w fun i v => X.h (x i) * m i * (w i).d v :=
  ⟨m, hm, hm.pos.mono fun i _ v _ => by
    have := X.one_le_h (x i)
    exact ⟨by positivity, by dsimp only; grw [h.le i v]; exact le_of_eq (by field_simp)⟩⟩

theorem shallow_const {m} (hm : I.HasSize m 0) :
    Shallow w fun i _ => X.h (x i) * m i * (1 / (Real.exp (I.U i) * X.h (x i))) * I.U i :=
  ⟨_, hm.mul₀ I.hasSize_U, hm.pos.mono fun i _ v _ => by
    have := X.one_le_h (x i); have := I.U_pos i
    exact ⟨by positivity, le_of_eq (by field_simp)⟩⟩

variable (Y) in
theorem Spread.oppAt (h : Spread x w) {m} (hm : I.HasSize m 0) (le : ∀ i, m i / Real.exp (I.U i) ≤ Δ i) :
    ∀ᶠ ω in I.nearly fun i => W.weighted (w i), OppAt W ω Δ Y.y Y.Λ :=
  Steps.nearly_oppAt Y (W.load_weighted <| hm.pos.mono fun i k => ⟨k, fun v => by
    grw [← le i, h.le i v, ← X.one_le_h (x i)]; exact le_of_eq (by ring)⟩) hm

theorem Spread.reg (h : Spread x w) {m} (hm : I.HasSize m 0) (r : ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 → (T.G i).Regular v)
    (p : Par ι Y 𝒞.C) : ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰,
      p.Reg T i (ω i) (X.h (x i) * m i * (1 / (Real.exp (I.U i) * X.h (x i))) * I.U i) := by
  filter_upwards [nearly_pos (W := W) w, h.oppAt Y (Δ := fun i => X.h (x i) * m i * (1 / (Real.exp (I.U i) * X.h (x i))) * I.U i)
    (hm.mul₀ I.hasSize_U) fun i => le_of_eq (by have := X.one_le_h (x i); field_simp)] with ω d o
  refine p.reg ?_ o
  filter_upwards [d, r, hm.pos] with i d r _
  have := X.one_le_h (x i); have := I.U_pos i
  exact ⟨by positivity, r _ d.ne'⟩

theorem Below.reg {H} (h : Below T H) (fair : IsRegularSetup T) (w : I → Weight) (p : Par ι Y 𝒞.C) :
    ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰, p.Reg T i (ω i) (H i * (w i).d (W.pri (ω i))) := by
  have L := h.liouville p.θ fair.size p.q_pos p.η_pos.le (mul_pos p.ε_pos p.η_pos) w
  filter_upwards [nearly_pos (W := W) w, L (fun _ => ⊤) fun _ => W.ht_top _, L (fun _ => ⊥) fun _ => W.ht_bot _] with ω d l₁ l₂
  filter_upwards [d, l₁, l₂, fair.upper p, h.pos] with i d l₁ l₂ ⟨u₁, u₂⟩ pos
  unfold Par.gen at u₁ u₂
  exact ⟨mul_pos pos d, l₁.trans (by linarith), l₂.trans (by linarith)⟩

variable (W 𝒞) in
theorem Shallow.nearly {Δ : I → AlgebraicPrime → ℝ} (k : Shallow w Δ) {s} (hs : I.HasSize s 0) :
    ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰, (w i).d (W.pri (ω i)) ≠ 0 ∧ 0 < Δ i (W.pri (ω i)) ∧
      ((W.pri (ω i)).p.Prime → Δ i (W.pri (ω i)) * I.U i ≤ s i * (𝒞.C⁻¹ * Real.log (W.pri (ω i)).p)) := by
  obtain ⟨m, hm, le⟩ := k
  have hC := one_pos.trans_le 𝒞.one_le
  filter_upwards [nearly_pos (W := W) w] with ω d
  filter_upwards [d, le, hs.pos, hm.pos, (((hm.const_mul (mul_pos two_pos hC)).mul₀ I.hasSize_U).div₀ hs).lt (.exp 1) one_pos]
    with i d le _ _ e
  refine ⟨d.ne', (le _ d).1, fun p => ?_⟩
  rw [one_mul] at e
  have l : 1 / 2 ≤ Real.log (W.pri (ω i)).p :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (mod_cast p.two_le))
  have := I.U_pos i
  grw [(le _ d).2, ← l, ← e.le]; exact le_of_eq (by field_simp)

theorem small_of_le (h : ∀ᶠ i in I.𝒰, X.h (x i) ≤ 𝒞.C) : X.Small x :=
  (Index.SizeLE.const 𝒞.C).of_le <| h.mono fun _ => (abs_of_nonneg (zero_le_one.trans (X.one_le_h _))).trans_le

variable (Y) in
theorem near (N : Nears 𝒞 x) : let Z := Y.plus fun i => (N i).nearbyTensorFlag W (Y.y i)
    Computed 𝒞 (fun i π => ∀ v, (N i).w.d v ≠ 0 → 𝒞.Int π (x i) v) (worse fun ρ => worse id (ρ / 2)) x Z ∧
      W.Low Z fun i => X.h (x i) := by
  obtain ⟨c, hc, -, below⟩ := exists_below Y 𝒞
  have sp : Spread x fun i => (N i).w := fun i => (N i).density
  have loc (T : Y.Setup ι) (o : IsSetupOfPoint 𝒞 (fun i π => ∀ v, (N i).w.d v ≠ 0 → 𝒞.Int π (x i) v) x T) {Δ} (sh : Shallow (fun i => (N i).w) Δ)
      (reg : ∀ p : Par ι Y 𝒞.C, ∀ᶠ ω in I.nearly fun i => W.weighted (N i).w, ∀ᶠ i in I.𝒰, p.Reg T i (ω i) (Δ i (W.pri (ω i)))) :
      Local 𝒞.C T (fun ρ => worse id (ρ / 2)) (fun i => (N i).w) (fun i v => W.oplus (Y.y i) ((N i).mark W (Y.y i) v)) Δ := by
    intro p ρ hρ le
    filter_upwards [sh.nearly W 𝒞 o.size, reg p] with ω k reg
    have int : ∀ᶠ i in I.𝒰, IntAt 𝒞 x T i (W.pri (ω i)) := (o.germs.and k).mono fun i ⟨⟨π, h, e, q⟩, k⟩ => ⟨π, h, e, q _ k.1⟩
    exact reg.and <|
      (small Y 𝒞 (small_of_le (k.mono fun i k => (N i).small k.1))).1.carry o.size (e := fun _ => 𝒞.C⁻¹)
        ((k.and int).mono fun i ⟨k, int⟩ =>
          ⟨int, inv_pos.2 (one_pos.trans_le 𝒞.one_le), (N i).cong k.1, k.2.1, k.2.2 int.regular.prime⟩) p hρ le
  refine (computed_avg (M := fun i => (N i).mark W (Y.y i)) (half_rate small_rate) (fun i => ?_) (fun i => ?_) (fun v k => ?_)
    (fun i => X.one_le_h (x i)) hc sp.le
    (fun T o => ⟨below o (.of_forall fun _ => le_rfl),
      loc T o (sp.shallow (o.size.mul₀ hc)) ((below o (.of_forall fun _ => le_rfl)).reg o.isRegularSetup_of_isSetupOfPoint _)⟩)
    fun T o m hm _ => loc T o (shallow_const hm) <| sp.reg hm <| o.germs.mono fun _ ⟨_, h, e, k⟩ v d =>
      e ▸ 𝒞.regular h _ (k v d)).imp_right And.left
  · obtain ⟨v, k⟩ := (N i).w.exists_ne_zero
    exact (N i).patch.imp fun π h => ⟨𝒞.int_in (h v k), h⟩
  · refine ((N i).marks.comp₂ ((N i).marks_carry (Y.n i)) Prod.mk).imp fun _ k g hg v d => ?_
    obtain ⟨a, b⟩ := Prod.mk.inj (k g hg v d)
    rw [Near.mark, Steps.actEquiv_congr Y b, a]; rfl
  · simp only [Near.mark]
    rw [plus_move]
    exact law_move (small Y 𝒞 (small_of_le (.of_forall fun i => (N i).small (k i)))).1.law _

theorem exists_weight (p₀ : ℕ) (B : ℝ) : ∃ w : Weight, (∀ v, w.d v * B ≤ 1) ∧ ∀ v, w.d v ≠ 0 → p₀ < v.p := by
  have inf : {p : ℕ | p.Prime ∧ p₀ < p}.Infinite := Set.infinite_of_forall_exists_gt fun a =>
    let ⟨p, le, hp⟩ := Nat.exists_infinite_primes (a + p₀ + 1); ⟨p, ⟨hp, by omega⟩, by omega⟩
  obtain ⟨S, hS, card⟩ := inf.exists_subset_card_eq (⌈B⌉₊ + 1)
  have pos : (0 : ℝ) < S.card := by rw [card]; positivity
  refine ⟨⟨fun v => if v.p ∈ S then (S.card : ℝ)⁻¹ else 0, fun _ => by positivity, (AlgebraicPrime.locConst_const _).simple_ite S,
    (AlgebraicPrime.integral_p (fun p hp => .inr (hS hp).1) fun _ => (S.card : ℝ)⁻¹).trans (by simp [pos.ne'])⟩, fun v => ?_,
    fun v h => (hS (ite_ne_right_iff.1 h).1).2⟩
  dsimp only
  split_ifs
  · rw [inv_mul_le_one₀ pos, card]; push_cast; linarith [Nat.le_ceil B]
  · simp

variable (Y) in
theorem near_all (N : Nears 𝒞 x) :
    Computed 𝒞 ⊤ (worse fun ρ => worse id (ρ / 2 / 2)) x (Y.plus fun i => (N i).nearbyTensorFlag W (Y.y i)) := by
  obtain ⟨co, low⟩ := near Y N
  generalize (Y.plus fun i => (N i).nearbyTensorFlag W (Y.y i)) = Z at *
  obtain ⟨c, hc, -, below⟩ := exists_below Y 𝒞
  refine ⟨co.law, fun T o => ?_⟩
  obtain ⟨T₀, o₀, e₀⟩ := exists_setup Y 𝒞 (P := fun i π => ∀ v, (N i).w.d v ≠ 0 → 𝒞.Int π (x i) v) (x := x) (.of_forall fun i =>
    let ⟨v, k⟩ := (N i).w.exists_ne_zero; (N i).patch.imp fun π h => ⟨𝒞.int_in (h v k), h⟩) o.size
  have : Nonempty X.Pt := .map x inferInstance
  obtain ⟨p₀, large⟩ := I.skolem (P := fun i p₀ => ∀ v : AlgebraicPrime, p₀ < v.p → IntAt 𝒞 x T i v ∧ IntAt 𝒞 x T₀ i v ∧
      ∃ x', X.h x' ≤ 𝒞.C ∧ X.Cong v 𝒞.C⁻¹ x' (x i)) <| by
    filter_upwards [o.germs, o₀.germs] with i ⟨π, h, e, _⟩ ⟨π', h', e', _⟩
    obtain ⟨a, ha⟩ := 𝒞.int_eventually h
    obtain ⟨b, hb⟩ := 𝒞.int_eventually h'
    obtain ⟨c, hc⟩ := 𝒞.near (x i)
    exact ⟨a + b + c, fun v k => ⟨⟨π, h, e, ha v (by omega)⟩, ⟨π', h', e', hb v (by omega)⟩, hc v (by omega)⟩⟩
  choose w sp big using fun i => exists_weight (p₀ i) (Real.exp (I.U i) * X.h (x i))
  have hC := inv_pos.2 (one_pos.trans_le 𝒞.one_le)
  have loc {Δ} (sh : Shallow w Δ)
      (reg : ∀ p : Par ι Y 𝒞.C, ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰, p.Reg T i (ω i) (Δ i (W.pri (ω i)))) :
      Local 𝒞.C T (fun ρ => worse id (ρ / 2 / 2)) w (fun i _ => Z i) Δ := by
    intro p ρ hρ le
    have ⟨m, hm, deep⟩ := sh
    have sh' : Shallow w fun i _ => m i / Real.exp (I.U i) := ⟨m, hm, hm.pos.mono fun i _ _ _ => ⟨by positivity, le_rfl⟩⟩
    filter_upwards [sh.nearly W 𝒞 o.size, sh'.nearly W 𝒞 o.size, reg p, Spread.oppAt Y sp hm fun _ => le_rfl] with ω k k' reg op
    have L := (large.and k).mono fun i k => k.1 _ (big i _ k.2.1)
    obtain ⟨x', hx'⟩ := I.skolem (L.mono fun _ k => k.2.2)
    have sm := (small Y 𝒞 (small_of_le (hx'.mono fun _ k => k.1))).1
    have car {Δ : I → ℝ} (k : ∀ᶠ i in I.𝒰, (w i).d (W.pri (ω i)) ≠ 0 ∧ 0 < Δ i ∧
          ((W.pri (ω i)).p.Prime → Δ i * I.U i ≤ T.s i * (𝒞.C⁻¹ * Real.log (W.pri (ω i)).p)))
        (T' : Y.Setup ι) (hs) (h : ∀ᶠ i in I.𝒰, T'.s i = T.s i ∧ IntAt 𝒞 x T' i (W.pri (ω i))) :=
      sm.carry (T := T') (x := x) (ω := ω) (Δ := Δ) hs (e := fun _ => 𝒞.C⁻¹) <| by
        filter_upwards [k, h, hx'] with i k h c
        exact ⟨h.2, hC, c.2, k.2.1, h.1 ▸ k.2.2 h.2.regular.prime⟩
    have law := law_move sm.law fun i => onBig Y i (X.carry (W.pri (ω i)) (x' i) (x i))
    rw [← plus_move] at law
    have same := Here.sameAt (𝒞 := 𝒞) (T := T₀) ⟨law, fun ρ hρ => ⟨_, half_rate small_rate ρ hρ, fun p =>
      car k' T₀ o₀.size (e₀.and (L.mono fun _ k => k.2.1)) p hρ⟩⟩ (co.here (worse_pos (half_rate small_rate)) o₀ (k'.mono fun _ k => k.2.1))
      ((k'.and L).mono fun _ k => ⟨k.1.2.1, k.2.2.1.regular⟩) op
    have hη := p.η_pos
    have pos : 0 < ρ * p.η / 4 / (p.η + 1 / p.q) := by positivity
    filter_upwards [k, deep, reg, n_ne Y,
      car k T o.size (L.mono fun _ k => ⟨rfl, k.1⟩) p (half_pos hρ) le, (Steps.sameAt law co.law).1 same p.θ _ pos,
      (law.tendsto p.θ).eventually (ge_mem_nhds (lt_add_of_pos_right _ pos))] with i k deep r hn a b c
    have b := b.trans (W.antitone_meet _ _ _ (deep _ (((w i).nonneg _).lt_of_ne' k.1)).2)
    have := le_trans a (localSolutionRank_le_add T (S' := Y.steps p.q i) hn p.q_pos hη.le r.1 (add_pos pos pos).le le_rfl
      ((sub_le_sub c b).trans (by linarith)) fun j _ => by simp [meet_self])
    rw [mul_add, mul_div_cancel₀ _ (by positivity)] at this
    exact ⟨r, le_of_add_le_add_right (le_trans (by linarith) this)⟩
  have hm := ((o.size.mul₀ hc).const_mul four_pos).mul₀ I.hasSize_U
  have pos := hm.pos.mono fun i => mul_pos (one_pos.trans_le (X.one_le_h (x i)))
  refine (computes_avg 𝒞.one_le (half_rate (half_rate small_rate)) o.isRegularSetup_of_isSetupOfPoint (below o (.of_forall fun _ => le_rfl))
    (fun _ => .const _) (fun _ _ => co.law)
    (loc (Spread.shallow sp (o.size.mul₀ hc)) ((below o (.of_forall fun _ => le_rfl)).reg o.isRegularSetup_of_isSetupOfPoint _))
    (loc (shallow_const (x := x) hm) (Spread.reg sp hm (large.mono fun i k v d => (k v (big i v d)).1.regular)))
    (pos.mono fun i k => ⟨le_of_eq (by ring), fun v => ?_⟩)).2.2.2 Z <|
    (low.mono pos (hm.inv₀.sizeLE.congr (.of_forall fun i => ?_))).light.avg_const pos
  · have := I.U_pos i; grw [Spread.le sp i v]
  · exact (div_mul_cancel_left₀ (one_pos.trans_le (X.one_le_h _)).ne' _).symm

theorem made {Z} (h : Made W 𝒞 Y x Z) : ∃ f : ℝ → ℝ, (∀ ρ > 0, 0 < f ρ) ∧ Computed 𝒞 ⊤ f x (Y.plus Z) := by
  obtain ⟨h, rfl⟩ | ⟨N, rfl⟩ := h
  exacts [⟨_, small_rate, (small Y 𝒞 h).1⟩, ⟨_, worse_pos (half_rate (half_rate small_rate)), near_all Y N⟩]

variable (Y 𝒞) in
theorem exists_int (h : ∀ᶠ i in I.𝒰, X.Good (x i) (W.pri (ω i))) {s} (hs : I.HasSize s 0) :
    ∃ T : Y.Setup ι, IsSetupOfPoint 𝒞 ⊤ x T ∧ ∀ᶠ i in I.𝒰, T.s i = s i ∧ IntAt 𝒞 x T i (W.pri (ω i)) := by
  obtain ⟨T, o, e⟩ := exists_setup Y 𝒞 (P := fun i π => 𝒞.Int π (x i) (W.pri (ω i)))
    (h.mono fun i h => (𝒞.exists_int h).imp fun _ k => ⟨𝒞.int_in k, k⟩) hs
  exact ⟨T, ⟨o.size, o.germs.mono fun _ ⟨π, h, e, _⟩ => ⟨π, h, e, trivial⟩⟩, e.and o.germs⟩

theorem cong {Z Z'} (h : Made W 𝒞 Y x Z) (h' : Made W 𝒞 Y x' Z') (pos : ∀ i, 0 < Δ i) (op : OppAt W ω Δ Y.y Y.Λ)
    (c : X.CongAt W ω Δ x x') : W.SameAt ω Δ
      (Y.plus fun i => W.move (actEquiv _ (X.carry (W.pri (ω i)) (x i) (x' i))).toEquiv (Z i)) (Y.plus Z') := by
  obtain ⟨e, m, hm, k⟩ := c
  obtain ⟨f, hf, a⟩ := made h
  obtain ⟨f', hf', b⟩ := made h'
  obtain ⟨T, o, int⟩ := exists_int Y 𝒞 (k.mono fun _ k => (X.good k.1 k.2.1).2)
    ((Index.Negligible.hasSize (hm.max (.const 1)) (.of_forall fun _ => le_max_right ..)).mul₀ I.hasSize_U)
  refine Here.sameAt ⟨by rw [plus_move]; exact law_move a.law _, fun ρ hρ => ⟨_, half_rate hf ρ hρ, fun p =>
    a.carry o.size (e := e) ?_ p hρ⟩⟩ (b.here hf' o (.of_forall pos)) (int.mono fun i k => ⟨pos i, k.2.regular⟩) op
  filter_upwards [k, int] with i ⟨he, c, le⟩ ⟨s, int⟩
  refine ⟨int, he, c, pos i, ?_⟩
  have := I.U_pos i
  rw [s, W.underlyingPrime_p_eq_char]; grw [le, ← le_max_left (m i) 1]; exact le_of_eq (by ring)

theorem coreProps : CoreProps W 𝒞 Y where
  small h := (small Y 𝒞 h).2
  near {x} N := by
    refine ⟨(near Y N).2, ?_⟩
    have hC := one_pos.trans_le 𝒞.one_le
    filter_upwards [nearly_pos (W := W) fun i => (N i).w,
      Steps.nearly_oppAt Y (W.load_weighted (w := fun i => (N i).w) (Δ := fun _ => 1) <| .of_forall fun i => ⟨one_pos, fun v => by
        have := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (I.U_nonneg i)) (X.one_le_h (x i))
        nlinarith [(N i).density v, (N i).w.nonneg v]⟩) .one] with ω d op ε hε
    refine (cong (.inl ⟨small_of_le (d.mono fun i k => (N i).small k.ne'), rfl⟩) (.inr ⟨N, rfl⟩) (fun _ => one_pos) op
      ⟨fun _ => 𝒞.C⁻¹, _, .const (2 * 𝒞.C), d.mono fun i k => ?_⟩ ε hε).mono fun i => (dist_comm ..).trans_le
    have c := (N i).cong k.ne'
    have p := X.prime (X.good (inv_pos.2 hC) c).1
    rw [W.underlyingPrime_p_eq_char] at p
    refine ⟨inv_pos.2 hC, c, ?_⟩
    rw [mul_assoc, mul_inv_cancel_left₀ hC.ne']
    linarith [Real.log_two_gt_d9, Real.log_le_log (y := W.char (ω i)) two_pos (mod_cast p.two_le)]
  cong := cong
  map {x Z ω Δ} g h pos op good same := by
    obtain ⟨f, hf, a⟩ := made h
    obtain ⟨T, o, int⟩ := exists_int Y 𝒞 good .one
    refine Here.sameAt ⟨law_move a.law _, fun ρ hρ => ⟨_, half_rate hf ρ hρ, fun p le => ?_⟩⟩ (a.here hf o (.of_forall pos))
      (int.mono fun i k => ⟨pos i, k.2.regular⟩) op
    have hη := p.η_pos
    have := width_pos (ι := ι) p.q_pos
    have := hℓ.out.pos
    have β : 0 < ρ * p.η / 4 / (width ι p.q * ℓ ^ Fintype.card ι) := by positivity
    have law := law_move (Steps.law Y) fun i => (g i).toEquiv
    filter_upwards [a.computes T o p _ (half_pos hρ) le, n_ne Y, (Finset.range (2 * p.q ^ 2)).eventually_all.2 fun j _ =>
      ((law.tendsto (p.q - j / p.q)).eventually (ge_mem_nhds (lt_add_of_pos_right _ β))).and
        ((Steps.sameAt law (Steps.law Y)).1 same (p.q - j / p.q) _ β)] with i c hn k
    simp only [step_move, Finset.mem_range] at k ⊢
    have := le_trans c <| (normalisedSectionRank_le_map_diag T p.q_pos (g i)).trans <| (normalisedSectionRank_le_localSolutionRank T p.q_pos (pos i)).trans <|
      localSolutionRank_le_add T (ω := ω i) (S' := Y.steps p.q i) hn p.q_pos hη.le (pos i) le_rfl (add_pos β β).le
        (sub_nonpos.2 (meet_self ..).ge) fun j hj => (sub_le_sub (k j hj).1 (k j hj).2).trans (by linarith)
    rw [mul_add, mul_div_cancel₀ _ (by positivity)] at this
    exact le_of_add_le_add_right (le_trans (by linarith) this)
  box {x Z ω Δ} h pos op good := by
    obtain ⟨f, hf, a⟩ := made h
    obtain ⟨T, o, int⟩ := exists_int Y 𝒞 good .one
    refine Steps.oppAt a.law (Steps.law_bigΛ ι Y) fun θ ρ hρ => ?_
    have four : 0 < ρ / 5 := by positivity
    obtain ⟨ε, hε, k⟩ := (a.here (ω := ω) hf o (.of_forall pos)).enough _ four
    obtain ⟨p, rfl, e⟩ := exists_par ι Y 𝒞.one_le θ (lt_min four hε)
    obtain ⟨e₁, e₂⟩ := le_min_iff.1 e.le
    filter_upwards [k p e₂, p.upper T ω Δ (int.mono fun i k => ⟨pos i, k.2.regular⟩) op, n_ne Y,
      (a.law.tendsto p.θ).eventually (ge_mem_nhds (lt_add_of_pos_right _ four))] with i k u hn l
    have b := (le_trans k (localSolutionRank_le_add T (S' := Y.steps p.q i) hn p.q_pos p.η_pos.le (pos i) (sub_nonneg.2 (meet_le ..)) le_rfl le_rfl
      fun j _ => by simp [meet_self])).trans (add_le_add u.2 le_rfl)
    have := p.le_of_mul_le (a := tail (Y.σ ι) p.θ - 2 * p.ε - ρ / 5)
      ((sub_le_self _ (meet_nonneg (ω i) (Δ i) (step W (Y.plus Z) p.θ i) (step W (Y.bigΛ ι) (-p.θ) i))).trans
        (len_le_one (step W (Y.plus Z) p.θ i))) (by linarith [p.slope])
    linarith

end Sections

theorem core (W : HeightedPlaceSystem) [HeightAverageLaws] [Steps W] [Upper W] [Lower W] [HasCounts W] : Core W :=
  ⟨fun _ _ => Sections.coreProps⟩

end ShtukaTheory.Theta
