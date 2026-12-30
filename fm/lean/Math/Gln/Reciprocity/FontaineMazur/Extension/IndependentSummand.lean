import Gln.Reciprocity.FontaineMazur.Extension.Splitting

noncomputable section

open Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E F P Q : Bundle Λ}

theorem le_of_le_slope_spread (f : E.Sub → ℝ) [IsDegree f] (Φ : E.Sub → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ {S' S}, FinLE S' S → ∀ a, Φ S - Φ S' ≤ c * (slopeExcess f S' S a + slopeDeficit f S' S a))
    {S' S : E.Sub} (le : FinLE S' S) : Φ S ≤ Φ S' := by
  have low {T' T a} (k : SlopesLE f T' T a) : Φ T - Φ T' ≤ c * (a * (val T - val T') - (f T - f T')) := by
    simpa only [slopeDeficit_eq f k.finLE, k.slopeExcess_eq, zero_add] using h k.finLE a
  have top (t) : Φ (harderNarasimhanStep f S' S t) - Φ S' ≤ c * slopeExcess f S' S t := by
    have k := slopesGE_harderNarasimhanStep f le t
    refine (h k.finLE t).trans (mul_le_mul_of_nonneg_left ?_ hc)
    linarith [slopeDeficit_eq f k.finLE t, k.slopeDeficit_eq, slopeExcess_eq_harderNarasimhanStep f le t]
  have steps {η : ℝ} (pos : 0 < η) (n : ℕ) (s : ℝ) :
      Φ (harderNarasimhanStep f S' S s) - Φ S' ≤ c * η * val (harderNarasimhanStep f S' S s) + c * slopeExcess f S' S (s + n * η) := by
    induction n generalizing s with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      linarith [top s, mul_nonneg (mul_nonneg hc pos.le) (CompleteMetricLattice.val_nonneg (harderNarasimhanStep f S' S s))]
    | succ n ih =>
      have lt : s ≤ s + η := by linarith
      rw [show s + (n + 1 : ℕ) * η = s + η + n * η by push_cast; ring]
      linarith [ih (s + η), low (slopesLE_harderNarasimhanStep_harderNarasimhanStep f le lt),
        mul_le_mul_of_nonneg_left (slopesGE_harderNarasimhanStep_harderNarasimhanStep f le lt).le_deg hc]
  have step (s : ℝ) : Φ (harderNarasimhanStep f S' S s) - Φ S' ≤ 0 := by
    refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun η => c * η * val (harderNarasimhanStep f S' S s) + c * 0)
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
      (eventually_nhdsWithin_of_forall fun η (pos : 0 < η) => ?_)
    exact ge_of_tendsto' ((((tendsto_slopeExcess f le).comp (Filter.tendsto_atTop_add_const_left _ s
      (tendsto_natCast_atTop_atTop.atTop_mul_const pos))).const_mul c).const_add _) (steps pos · s)
  have : Φ S - Φ S' ≤ c * 0 := ge_of_tendsto' ((tendsto_slopeDeficit f le).const_mul c) fun s => by
    rw [slopeDeficit_eq_harderNarasimhanStep f le]; linarith [step s, low (slopesLE_harderNarasimhanStep f le s)]
  linarith

structure Splitting.Independent (s : Splitting P) (t : Tensor E F P) (p : ℝ) : Prop where
  left : ∀ S, s.Splits (t.left S)
  right : ∀ T, s.Splits (t.right T)
  lat : ∀ Y Z, s.SplitsLat (t.lat Y Z)
  val_eq : ∀ S T, val (t.left S ⊓ t.right T ⊓ s.fst) = p * (val S * val T)

namespace Splitting.Independent

variable {s : Splitting P} {t : Tensor E F P} {p : ℝ} (h : s.Independent t p) (Y : E.Lat) (Z : F.Lat)
  {S' S : E.Sub} {T' T : F.Sub}
include h

theorem splits (S T) : s.Splits (t.left S ⊓ t.right T) := (h.left S).inf (h.right T)

theorem symm : s.symm.Independent t (1 - p) :=
  ⟨fun _ => (h.left _).symm, fun _ => (h.right _).symm, fun _ _ => (h.lat ..).symm, fun S T => by
    rw [symm_fst]; linarith [(h.splits S T).val_add, h.val_eq S T, t.val_inf S T]⟩

theorem deg_rectangle_le (hS : FinLE S' S) (hT : FinLE T' T) (a b : ℝ) :
    (t.lat Y Z).deg (t.left S ⊓ t.right T ⊓ s.fst) - (t.lat Y Z).deg (t.left S' ⊓ t.right T ⊓ s.fst) -
      (t.lat Y Z).deg (t.left S ⊓ t.right T' ⊓ s.fst) + (t.lat Y Z).deg (t.left S' ⊓ t.right T' ⊓ s.fst) ≤
    (a + b) * p * (val S - val S') * (val T - val T') + (val T - val T') * slopeExcess Y.deg S' S a +
      (val S - val S') * slopeExcess Z.deg T' T b := by
  have meet : t.left S' ⊓ t.right T ⊓ (t.left S ⊓ t.right T') = t.left S' ⊓ t.right T' := by
    rw [t.inf_inf_inf, inf_eq_left.2 hS.le, inf_eq_right.2 hT.le]
  have v := (h.splits S' T).val_modular (h.splits S T')
  have d := (h.lat Y Z).deg_modular (h.splits S' T) (h.splits S T') (by fin_deg) (by fin_deg) (by
    rw [meet]
    linarith [t.degree_sub Y.deg Z.deg hS hT, t.lat_deg_inf Y Z hS.2 hT.2, t.lat_deg_inf Y Z hS.2 hT.3,
      t.lat_deg_inf Y Z hS.3 hT.2, t.lat_deg_inf Y Z hS.3 hT.3])
  rw [meet] at v d
  have le := t.finLE hS hT
  have fin := le.3.inf s.finDeg_fst
  have bound := ((le_slopeExcess (t.lat Y Z).deg (a + b) fin (inf_le_inf_right _ le.1) le_rfl).trans
    (slopeExcess_le_of_inf_eq _ fin le inf_le_left (by rw [inf_right_comm, inf_eq_right.2 le.1]) _)).trans
    (t.slopeExcess_le Y.deg Z.deg hS hT a b)
  simp only [h.val_eq] at v bound
  linarith [congrArg ((a + b) * ·) v]

theorem deg_le (hS : S.FinDeg) (hT : T.FinDeg) :
    (t.lat Y Z).deg (t.left S ⊓ t.right T ⊓ s.fst) ≤ p * (val T * Y.deg S + val S * Z.deg T) := by
  let Δ (S T) := (t.lat Y Z).deg (t.left S ⊓ t.right T ⊓ s.fst) - p * (val T * Y.deg S + val S * Z.deg T)
  have spread {E : Bundle Λ} (Y : E.Lat) {S' S} (k : FinLE S' S) (a) :
      slopeExcess Y.deg S' S a + p * (a * (val S - val S') - (Y.deg S - Y.deg S')) ≤
        (1 + |p|) * (slopeExcess Y.deg S' S a + slopeDeficit Y.deg S' S a) := by
    have e : 0 ≤ slopeExcess Y.deg S' S a := slopeExcess_nonneg
    have d : 0 ≤ slopeDeficit Y.deg S' S a := slopeDeficit_nonneg
    linarith [congrArg (p * ·) (slopeDeficit_eq Y.deg k a), mul_le_mul_of_nonneg_right (le_abs_self p) d,
      mul_le_mul_of_nonneg_right (neg_le_abs p) e]
  have nonneg : 0 ≤ 1 + |p| := by positivity
  suffices Δ S T ≤ Δ S ⊥ by simpa [Δ] using this
  refine le_of_le_slope_spread Z.deg (Δ S) (mul_nonneg nonneg (CompleteMetricLattice.val_nonneg S))
    (fun {T' T} hT b => ?_) (.bot hT)
  have n := sub_nonneg.2 (val_mono hT.le)
  have zero (T) : Δ ⊥ T = 0 := by simp [Δ]
  have := le_of_le_slope_spread Y.deg
    (fun S => Δ S T - Δ S T' - (1 + |p|) * val S * (slopeExcess Z.deg T' T b + slopeDeficit Z.deg T' T b))
    (mul_nonneg nonneg n) (fun {S' S} hS a => by
      simp only [Δ]
      linarith [h.deg_rectangle_le Y Z hS hT a b, mul_le_mul_of_nonneg_left (spread Y hS a) n,
        mul_le_mul_of_nonneg_left (spread Z hT b) (sub_nonneg.2 (val_mono hS.le))]) (.bot hS)
  simp only [zero, E.val_bot] at this
  linarith

theorem deg_eq (hS : S.FinDeg) (hT : T.FinDeg) :
    (t.lat Y Z).deg (t.left S ⊓ t.right T ⊓ s.fst) = p * (val T * Y.deg S + val S * Z.deg T) := by
  have := h.symm.deg_le Y Z hS hT
  rw [symm_fst] at this
  linarith [h.deg_le Y Z hS hT, (h.lat Y Z).deg_add (h.splits S T) (by fin_deg), t.lat_deg_inf Y Z hS hT]

theorem vol_eq : (t.lat Y Z).vol s.fst = p * (F.dim * val Y + E.dim * val Z) := by
  have a := h.deg_eq Y Z .top .top
  have b := h.deg_eq E.o F.o .top .top
  simp only [map_top, top_inf_eq, t.lat_o, Lat.deg, Lat.o_vol, Lat.vol_top, Bundle.val_top, Bundle.val_o] at a b
  linarith

end Splitting.Independent

theorem Splitting.Independent.exists_tensor {s : Splitting P} {t : Tensor E F P} {e : Subquotient Q P}
    (h : s.Independent t e.ratio) (bot : e.sub ⊥ = ⊥) (top : e.sub ⊤ = s.fst) (shift : e.shift = 0) :
    ∃ u : Tensor E F Q, (∀ S, u.left S = e.res (t.left S)) ∧ (∀ T, u.right T = e.res (t.right T)) ∧
      ∀ Y Z, u.lat Y Z = e.lat (t.lat Y Z) := by
  have cancel {a b : ℝ} : e.ratio * a = e.ratio * b → a = b := mul_left_cancel₀ e.ratio_pos.ne'
  have sub (S) : e.sub (e.res S) = S ⊓ s.fst := by rw [e.sub_res, bot, top, sup_bot_eq]
  have inf (S T) : e.res S ⊓ e.res T = e.res (S ⊓ T) := (e.res_inf (bot ▸ bot_le) T).symm
  have sup {S T} (a : s.Splits S) (b : s.Splits T) : e.res S ⊔ e.res T = e.res (S ⊔ T) :=
    e.sub_injective (by simp only [map_sup, sub, a.sup_inf_fst b])
  have dim (S) : e.ratio * val (e.res S) = val (S ⊓ s.fst) := by rw [← sub, e.val_sub, bot, P.val_bot, zero_add]
  have length (Y) : e.ratio * val (e.lat Y) = Y.vol s.fst := by simp [e.val_lat, bot, top]
  have deg (Y) {S : P.Sub} (fin : S.FinDeg) : e.ratio * (e.lat Y).deg (e.res S) = Y.deg (S ⊓ s.fst) := by
    rw [← sub, e.lat_deg_sub Y (e.finDeg_res fin)]; simp [bot, shift]
  have meet (Y Z) : e.lat (Y ⊓ Z) = e.lat Y ⊓ e.lat Z := by
    refine eq_of_le_of_val_le (e.lat_mono.map_inf_le ..) (cancel ?_).le
    have := e.relVal_lat Y Z
    rw [bot, top, Sub.bot_cut, relVal_of_ge (Sub.le_cut ..), Sub.val_cut, relVal] at this
    linarith [length Y, length (Y ⊓ Z)]
  have cut {S Y Z} (a : s.Splits S) (y : s.SplitsLat Y) (z : s.SplitsLat Z) :
      (e.res S).cut (e.lat Y) (e.lat Z) = e.lat (S.cut Y Z) := by
    rw [← e.lat_cut, sub]
    refine eq_of_le_of_val_le (e.lat_mono (Sub.cut_mono_left inf_le_left ..)) (cancel ?_).le
    rw [length, length, (y.cut_aux z a).2]
  have hom {A : Bundle Λ} (f : BoundedLatticeHom A.Sub P.Sub) (k : ∀ S, s.Splits (f S)) :
      ∃ g : BoundedLatticeHom A.Sub Q.Sub, ∀ S, g S = e.res (f S) :=
    ⟨⟨⟨⟨fun S => e.res (f S), fun _ _ => by rw [sup (k _) (k _), map_sup]⟩, by simp [inf]⟩, by simp, by simp⟩,
      fun _ => rfl⟩
  obtain ⟨l, hl⟩ := hom _ h.left
  obtain ⟨r, hr⟩ := hom _ h.right
  exact ⟨{
    left := l, right := r, lat := fun Y Z => e.lat (t.lat Y Z)
    val_inf := fun _ _ => cancel (by rw [hl, hr, inf, dim, h.val_eq])
    lat_o := by simp
    inf_lat := fun _ _ _ => by rw [t.inf_lat, meet]
    lat_inf := fun _ _ _ => by rw [t.lat_inf, meet]
    vadd_lat := by simp
    lat_vadd := by simp
    val_lat := fun _ _ => cancel (by rw [length, h.vol_eq])
    cut_left := fun _ _ _ _ => by rw [hl, cut (h.left _) (h.lat ..) (h.lat ..), t.cut_left]
    cut_right := fun _ _ _ _ => by rw [hr, cut (h.right _) (h.lat ..) (h.lat ..), t.cut_right]
    finDeg_left := fun k => hl _ ▸ e.finDeg_res (t.finDeg_left k)
    finDeg_right := fun k => hr _ ▸ e.finDeg_res (t.finDeg_right k)
    lat_deg_inf := fun Y Z _ _ a b => cancel (by rw [hl, hr, inf, deg _ (by fin_deg), h.deg_eq Y Z a b])
    lat_deg_sup := fun Y Z S T a b => cancel (by
      have x := t.finDeg_left a
      have y := t.finDeg_right b
      rw [hl, hr, inf, sup (h.left _) (h.right _), mul_add, mul_add, deg _ x, deg _ y, deg _ (x.sup y), deg _ (x.inf y)]
      exact (h.lat Y Z).deg_modular (h.left S) (h.right T) x y (t.lat_deg_sup Y Z a b))
    lat_slopesLE := fun a b => by
      simp only [hl, hr, inf]
      rw [sup (h.splits _ _) (h.splits _ _), e.lat_slopesLE_iff, sub, sub, shift, add_zero]
      simpa only [inf_comm s.fst] using (t.lat_slopesLE a b).inf_left s.finDeg_fst }, hl, hr, fun _ _ => rfl⟩

end FontaineMazurTheory
