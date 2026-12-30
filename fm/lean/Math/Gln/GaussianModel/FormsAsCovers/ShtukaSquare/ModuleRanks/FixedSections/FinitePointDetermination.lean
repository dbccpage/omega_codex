import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ExactRows
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Interpolation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Towers
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ExteriorProduct
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.SingleDegree

set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Fixed
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True Letters
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F : Type} [OpField K] [OpField F] [Consts K F] {δ ε : ℝ}

omit [Consts K F] in
theorem exists_dvd (a b : F) : ∃ y, y ∣ a ∧ y ∣ b ∧ ‖y‖ ≤ ‖a‖ + ‖b‖ :=
  letI : Consts F F := ⟨.id _⟩
  (exists_ideal_sup F a b).imp fun _ h => ⟨h.1 dvd_rfl, h.2.1 dvd_rfl, h.2.2⟩

theorem exists_knot_of_pads [HasPoints K F] {v C : ℝ} (δ0 : 0 < δ) (v0 : 0 < v) (C0 : 0 < C) : ∃ θ > 0, ∀ (s : F) (A B : Set F) (κ : ℕ), 0 < κ → A.Finite → B.Finite →
    excess K κ (tens {s} A) (od '' B) < θ → Close K θ (κ * C) (od '' B) ∅ → 1 - δ / 2 ≤ excess K (κ * v) (od '' A) ∅ →
      ∃ d : Knot (emb K F).toRingHom δ (ev s), (∀ i, d.α i ∈ od '' insert 0 A ∧ d.β i ∈ od '' insert 0 B) ∧ (∀ k, d.s₀ k ∈ range ev) ∧
        ∀ k i, d.a k i ∈ range od ∧ d.b k i ∈ range od := by
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, m * δ = 2 * (C + 1) := ⟨2 * (C + 1) / δ, by positivity, by field_simp⟩
  obtain ⟨θ, θ0, lt⟩ := exists_between (show 0 < min (min 1 (δ / 4)) (δ / 2 * v / (2 * m + 3)) by positivity)
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀ (c := 2 * m + 3) (by positivity)] at lt
  refine ⟨θ, θ0, fun s A B κ κ0 fA fB near ⟨_, y₂, l₂, few⟩ rich => ?_⟩
  obtain ⟨Ω, U, p, hp⟩ := HasPoints.points (K := K) (F := F)
  obtain ⟨φ, hφ, hc⟩ := hp.exists_hom (.id K)
  have rep (J) (f : F) : Variety.Rep (fun ω => move J (p ω f)) (φ (move J f)) := by
    obtain ⟨S, -, c, o⟩ := (lies_prod.2 ⟨(hφ f).fst, Nominal.lies f⟩).exists_countable
    have := c.to_subtype
    obtain ⟨g, e⟩ : ∃ g : Sym, ∀ x : S, g x = J x := GaussianFoundations.Site.exists_perm (by simp)
    rw [Subtype.forall] at e; rw [lies_prod] at o
    rw [move_eq J o.2 e, map_smul]
    convert (hφ f).smul g using 1
    exact funext fun ω => move_eq J (o.1.apply ω) e
  have this (f : F) : ∃ x, Variety.Rep x (φ f) ∧ (f ∈ range od → ∀ ω, x ω ∈ range od) := by
    by_cases o : f ∈ range od
    · obtain ⟨f, rfl⟩ := o; exact ⟨_, rep odd f, fun _ _ => ⟨_, rfl⟩⟩
    exact ⟨_, hφ f, o.elim⟩
  choose r hr or using this
  have Λ1 : (1 : ℝ) ≤ κ := Nat.one_le_cast.2 κ0
  have Λ0 : (0 : ℝ) < κ := by linarith
  obtain ⟨y₁, r₁, p₁, near, l₁⟩ := exists_of_excess_lt near
  obtain ⟨y, i₁, i₂, l⟩ := exists_ideal_sup K y₁ y₂
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, m * κ < n ∧ n ≤ m * κ + κ :=
    ⟨⌊m * κ⌋₊ + 1, mod_cast Nat.lt_floor_add_one _, by push_cast; exact add_le_add (Nat.floor_le (by positivity)) Λ1⟩
  have := norm_nonneg y₁
  rw [tens_single] at near
  obtain ⟨d, ω, mem, es, ea⟩ := exists_knot (δ := δ) (θ := 2 * θ) (y := y) (z := κ * θ) (c := κ * C) (Λ := κ * v) (n := n) (s := ev s) hc hr (rep even s) (fA.image od) (fB.image od)
    (by positivity) (by positivity) (by positivity) (by linarith) ((Rk.anti_right (sup_le_sup_left i₁ _)).trans (near.trans (by gcongr; linarith)))
    ((Rk.anti_right (by simpa using i₂)).trans few) (by nlinarith [mul_lt_mul_of_pos_right lo δ0, mul_le_mul_of_nonneg_left lt.1.2.le n.cast_nonneg, lt.1.1]) (by
      have : (κ * θ + n * (2 * θ)) / (κ * v) ≤ δ / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith [mul_lt_mul_of_pos_left lt.2 Λ0]
      linarith)
  replace mem (i) : d.α i ∈ od '' insert 0 A ∧ d.β i ∈ od '' insert 0 B := by simpa only [image_insert_eq, map_zero] using mem i
  exact ⟨d, mem, fun k => ⟨_, (es k).symm⟩, fun k i => ⟨(ea k i).1 ▸ or _ (image_subset_range _ _ (mem i).1) _, (ea k i).2 ▸ or _ (image_subset_range _ _ (mem i).2) _⟩⟩

def zone : Set Site := odd '' range even

theorem lies_zone (s : F) : Lies zone (od (ev s)) := lies_move _ (lies_ev s)

theorem ev_off (s : F) : Lies zoneᶜ (ev s) := (lies_ev s).mono fun _ m k => disjoint_halves.notMem_of_mem_left m (image_subset_range _ _ k)

theorem lies_compl_zone_od_od (s : F) : Lies zoneᶜ (od (od s)) := (lies_move odd (lies_range_odd_oddEmbedding s)).mono ((disjoint_image_iff odd.injective).2 disjoint_halves).subset_compl_left

variable {R : Type} [Sections R]

structure PointValueData (s : R) (D w : ℚ) (δ : ℝ) where
  {ι κ : Type}
  [fintype : Fintype ι]
  [points : Fintype κ]
  (α β err x : ι → R)
  (s₀ u : κ → R)
  (a b : κ → ι → R)
  mem (i : ι) : α i ∈ sec R w ∧ β i ∈ sec R (D + w : ℚ) ∧ err i ∈ sec R (D + w : ℚ) ∧ x i ∈ consts R
  mem' (k : κ) : s₀ k ∈ consts R ∧ u k ∈ sec R (D + w : ℚ) ∧ ∀ i, a k i ∈ consts R ∧ b k i ∈ consts R
  inside (k : κ) : Lies zone (s₀ k)
  outside (i : ι) : Lies zoneᶜ (α i) ∧ Lies zoneᶜ (β i) ∧ ∀ k, Lies zoneᶜ (a k i) ∧ Lies zoneᶜ (b k i)
  eq (i : ι) : s * α i - β i = err i + ∑ k, u k * (s₀ k * a k i - b k i)
  small : ∃ y : R, ‖y‖ ≤ δ ∧ ∀ i, y ∣ err i
  zero (k : κ) : ∑ i, (s₀ k * a k i - b k i) * x i = 0
  large : 1 - δ ≤ ‖∑ i, α i * x i‖

attribute [instance] PointValueData.fintype PointValueData.points

theorem nonempty_tie_od_of_knot (j : F →ₒ R) (const : ∀ c, j (emb K F c) ∈ consts R) {s : F} (d : Knot (emb K F).toRingHom δ (ev s)) {q σ σ₁ σ₂ y₁ y₂ : R} {D e w : ℚ}
    (mq : q ∈ sec R D) (m : σ ∈ sec R e) (m₁ : σ₁ ∈ sec R w) (m₂ : σ₂ ∈ sec R w) (u₁ : IsUnit σ₁) (u₂ : IsUnit σ₂) (near : ‖ev (j s) * od σ - q‖ ≤ δ) (n₁ : ‖y₁‖ ≤ δ) (n₂ : ‖y₂‖ ≤ δ)
    (hα : ∀ i, ∃ z, od z = d.α i ∧ ∃ Q ∈ sec R (w + w : ℚ), y₁ ∣ ev (j z) * od σ₁ - Q) (hβ : ∀ i, ∃ z, od z = d.β i ∧ ∃ Q ∈ sec R (D - e + w + w : ℚ), y₂ ∣ ev (j z) * od σ₂ - Q)
    (hs : ∀ k, d.s₀ k ∈ range ev) (ha : ∀ k i, d.a k i ∈ range od ∧ d.b k i ∈ range od) : Nonempty (PointValueData (od q) D (3 * w) (4 * δ)) := by
  classical
  let _ := d.fintype; let _ := d.points
  obtain ⟨g, g₁, -, g₂⟩ := True.exists_swap (odd.trans odd) (even.trans even) fun _ _ => (even_ne_odd _ _).symm
  obtain ⟨φ, φe, φo, φc⟩ : ∃ φ : F →+* R, (∀ z, φ (ev z) = od (ev (j z))) ∧ (∀ z, φ (od z) = ev (ev (j z))) ∧ ∀ c, φ (emb K F c) ∈ consts R := by
    refine ⟨(MulSemiringAction.toRingHom _ _ g).comp (od.comp j.toRingHom), fun z => ?_, fun z => ?_, fun c => ?_⟩
    · change g • move odd (j (ev z)) = move odd (move even (j z))
      rw [map_ev, ev, moveHom_apply, move_move' even odd (j z)]
      exact smul_move (J := even.trans odd) (J' := even.trans odd) (fun t => g₂ _ (fun _ e => even_ne_odd _ _ (odd.injective e).symm) fun _ => even_ne_odd _ _) _
    · change g • move odd (j (od z)) = move even (move even _)
      rw [map_oddEmbedding, od, moveHom_apply, move_move', move_move']; exact smul_move g₁ _
    obtain ⟨h, e⟩ := exists_move_eq odd (j (emb K F c))
    exact CField.smul_const g ((congrArg (· ∈ consts R) e).mpr (CField.smul_const h (const c)))
  choose α eα A mA dA using hα
  choose β eβ B mB dB using hβ
  let E : Matrix d.κ d.ι K := .of fun k i => d.s₀ k * d.a k i - d.b k i
  obtain ⟨G, proj⟩ := exists_projection OpField.regular E
  obtain ⟨y, ny, small⟩ := d.small
  obtain ⟨x, zero, large⟩ := d.large
  let c := φ.comp (emb K F).toRingHom
  let α' i := ev (od σ₂ * A i)
  let β' i := od (od σ) * ev (B i * od σ₁)
  let V i := od q * α' i - β' i
  have mα (i) : α' i ∈ sec R (3 * w : ℚ) := Image.move_mem _ (by convert! mul_mem_sec (Image.move_mem odd m₂) (mA i) using 2; push_cast; ring)
  have mβ (i) : β' i ∈ sec R (D + 3 * w : ℚ) := by
    convert! mul_mem_sec (Image.move_mem odd (Image.move_mem odd m)) (Image.move_mem even (mul_mem_sec (mB i) (Image.move_mem odd m₁))) using 2; push_cast; ring
  have mV (z : d.ι → K) : ∑ i, V i * c (z i) ∈ sec R (D + 3 * w : ℚ) :=
    sum_mem fun i _ => mul_const_mem (sub_mem (by rw [Rat.cast_add]; exact mul_mem_sec (Image.move_mem odd mq) (mα i)) (mβ i)) (φc _)
  have off {z : K} : z ∈ range od → Lies zoneᶜ (c z) := by
    rintro ⟨z, rfl⟩; change Lies _ (φ (emb K F _)); rw [map_oddEmbedding, φo]; exact ev_off _
  have err (i) : ev (od σ₂ * y₁) ∣ ev (od (σ₂ * σ₁)) * φ (d.α i) - α' i := by
    rw [← eα, φo, ← map_mul, ← map_sub]; refine map_dvd _ ?_
    rw [map_mul, mul_assoc, ← mul_sub, ← (commute_evenEmbedding_oddEmbedding ..).eq]; exact mul_dvd_mul_left _ (dA i)
  have rank (z y : R) : ‖ev (z * y)‖ ≤ ‖y‖ := (norm_hom _ _).trans_le (rank_mul_le_right ..)
  refine ⟨α', β', fun l => ∑ i, V i * c ((1 - G * E : Matrix _ _ K) i l), (c <| x ·), (c <| d.s₀ ·), fun k => ∑ i, V i * c (G i k), fun k i => c (d.a k i), fun k i => c (d.b k i),
    fun i => ⟨mα i, mβ i, mV _, φc _⟩, fun k => ⟨φc _, mV _, fun _ => ⟨φc _, φc _⟩⟩, fun k => ?_, fun i => ⟨ev_off _, (lies_prod.2 ⟨lies_compl_zone_od_od σ, ev_off (B i * od σ₁)⟩).of fun g e => by
      rw [Prod.smul_mk, Prod.mk.injEq] at e; rw [smul_mul', e.1, e.2], fun k => (ha k i).imp off off⟩,
    fun l => ?_, ?_, fun k => by simpa using congrArg c (zero k), ?_⟩
  · obtain ⟨z, e⟩ := hs k; change Lies _ (φ (emb K F _)); rw [← e, map_ev, φe]; exact lies_zone _
  · change V l = _
    simp only [← map_mul, ← map_sub]
    simp only [Finset.sum_mul, mul_assoc, ← map_mul]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    simp only [← Finset.mul_sum, ← mul_add, ← map_sum, ← map_add]
    simp [Matrix.mul_apply, E, Matrix.one_apply, -map_sub, -map_sum, -map_add]
  · obtain ⟨z₁, a₁, b₁, l₁⟩ := exists_dvd (od (ev (j s) * od σ - q)) (od (ev (j s) * od σ) * ev (od σ₂ * y₁))
    obtain ⟨z₂, a₂, b₂, l₂⟩ := exists_dvd (od (od σ) * ev y₂) (od (od σ) * ev (od (σ₂ * σ₁)) * φ y)
    obtain ⟨z, a, b, l⟩ := exists_dvd z₁ z₂
    have key (i) : z ∣ V i - od (od σ) * ev (od (σ₂ * σ₁)) * φ (ev s * d.α i - d.β i) := by
      have i₁ := (a.trans a₁).mul_right (α' i)
      have i₂ := (a.trans b₁).trans (mul_dvd_mul_left _ (err i))
      have i₃ := ((b.trans a₂).trans (mul_dvd_mul_left _ (map_dvd ev (dB i)))).mul_right (ev (od σ₁))
      convert (i₃.sub i₁).sub i₂ using 1
      have c₁ := ((commute_evenEmbedding_oddEmbedding (j s) σ).map od).eq
      have c₂ := (commute_evenEmbedding_oddEmbedding (od (σ₂ * σ₁)) (ev (j s))).eq
      have c₃ := ((commute_evenEmbedding_oddEmbedding (j (β i)) (σ₂ * σ₁)).map ev).eq
      simp only [V, β', ← eβ, map_sub, map_mul, φe, φo] at c₂ c₃ ⊢
      linear_combination (norm := noncomm_ring) c₁ * (ev (od σ₂) * ev (od σ₁) * φ (d.α i)) - od (od σ) * c₂ * φ (d.α i) - od (od σ) * c₃
    refine ⟨z, ?_, fun l => ?_⟩
    · grw [l, l₁, l₂, rank_mul_le_right (od (ev _ * _)), rank, rank_mul_le_right (od (od σ)), rank_mul_le_right _ (φ y)]
      simp only [norm_hom]; linarith
    have := (b.trans b₂).trans (mul_dvd_mul_left _ (map_dvd φ (small ((1 - G * E : Matrix _ _ K) · l) fun k => congrFun₂ proj k l)))
    convert (Finset.dvd_sum (s := .univ) fun i _ => (key i).mul_right (c ((1 - G * E : Matrix _ _ K) i l))).add this using 1
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul φ, ← mul_assoc, sub_mul (V i)]; exact (sub_add_cancel ..).symm
  obtain ⟨v, e⟩ := Finset.dvd_sum (s := .univ) fun i _ => (err i).mul_right (c (x i))
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc (ev (od _)), ← Finset.mul_sum] at e
  have := norm_sub_norm_le (ev (od (σ₂ * σ₁)) * ∑ i, φ (d.α i) * c (x i)) (∑ i, α' i * c (x i))
  obtain ⟨v', inv⟩ := (((u₂.mul u₁).map od).map ev).exists_left_inv
  have big := rank_mul_le_right v' (ev (od (σ₂ * σ₁)) * ∑ i, φ (d.α i) * c (x i))
  rw [← mul_assoc, inv, one_mul] at big
  rw [← norm_hom φ] at large; simp only [map_sum, map_mul] at large
  rw [e] at this
  linarith [large.trans big, (rank_mul_le_left _ v).trans (rank (od σ₂) y₁), norm_nonneg y]

variable {d : ℕ} [NeZero d] (X : Polarised K Unit d)

theorem exists_tie_of_nearly_fixed [HasPoints K X.F] (B : ℚ) {w : ℚ} (w0 : 0 < w) (δ0 : 0 < δ) : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ (D e : ℚ) (s : X.F), ∀ q ∈ sec X.Lim D, ∀ σ ∈ sec X.Lim e,
    IsUnit σ → 0 ≤ D → D ≤ B → 0 ≤ e → e ≤ η → ‖ev (UltraPower.diag late s) * od σ - q‖ ≤ η → Nonempty (PointValueData (od q) D (3 * w) (4 * δ)) := by
  have pw : Pos fun _ : Unit => w := fun _ => w0
  have v0 := X.tower.v_pos
  obtain ⟨θ, θ0, knot⟩ := exists_knot_of_pads (K := K) (F := X.F) (C := X.tower.v * |(B + w : ℝ)| ^ d + 1) δ0 (mul_pos v0 (pw.monomial d)) (by positivity)
  obtain ⟨r, r0, thin⟩ := Metric.eventually_nhds_iff.1 (((show Continuous fun e : ℝ => X.tower.len (real fun _ => w) - X.tower.len (real (fun _ => w) - fun _ => e) by
    fun_prop).tendsto 0).eventually_le_const (u := θ / 6) (by simpa [← Pi.zero_def]))
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (show 0 < min (min r w) (min δ (θ / 6)) by positivity))] with η lt D e s q mq σ m u D0 le e0 eη near
  simp only [lt_min_iff] at lt
  have pb : Pos ((fun _ : Unit => D - e) + fun _ => w) := fun _ => show 0 < D - e + w by linarith [Rat.cast_lt.1 (eη.trans_lt lt.1.2)]
  have quot : X.tower.IsQuot (real fun _ => D - e) (fun _ => e) (θ / 6) (ev (UltraPower.diag late s)) :=
    ⟨od σ, Image.move_mem odd m, q, by convert! mq using 1; exact congrArg _ (funext fun _ => by simp [real]), u.map od, by linarith [lt.2.2]⟩
  have exact {t} (p : Pos t) := (((X.tower.above_self.terms p).mono (N' := fun i => insert 0 (X.tower.pad t i)) fun _ => insert_subset (zero_mem _) subset_span).exact
    (fun _ => (X.tower.finite ..).insert 0) pw (p.add pw) δ0)
  obtain ⟨i, close, few, rich, ⟨σ₁, m₁, u₁, y₁, n₁, h₁⟩, σ₂, m₂, u₂, y₂, n₂, h₂⟩ := ((quot.eventually (t := fun _ => w) (by positivity)
    (thin (by rw [dist_zero_right, Real.norm_of_nonneg (mod_cast e0)]; linarith [lt.1.1]))).and <|
    (stable_close (isStable_odd_image (X.tower.stable pb) (X.tower.finite _)) (mul_pos v0 (pb.monomial d)).le (lt_min θ0 one_pos)).and <|
    (stable_lower (isStable_odd_image (X.tower.stable pw) (X.tower.finite _)) (mul_pos v0 (pw.monomial d)) le_rfl (sub_lt_self 1 (half_pos δ0))).and <| (exact pw).and (exact pb)).exists
  obtain ⟨k, mem, hs, ha⟩ := knot s _ _ _ (X.tower.κ_pos i) (X.tower.finite ..) (X.tower.finite ..) (close.trans_lt (by linarith)) (few.weaken (min_le_left ..) (by
    have : (0 : ℝ) < D - e + w := mod_cast pb ()
    simp only [monomial, Finset.univ_unique, Finset.prod_singleton, Pi.add_apply]; push_cast; gcongr
    · exact le_trans (mod_cast by linarith) (le_abs_self _)
    exact min_le_right ..)) rich
  exact nonempty_tie_od_of_knot (R := X.Lim) (UltraPower.diag late) (fun c => ⟨UltraPower.diag late c, emb_mk _⟩) k mq m m₁ m₂ u₁ u₂ (by linarith [lt.2.1]) n₁ n₂
    (fun i => (mem i).1.imp fun z h => ⟨h.2, h₁ z h.1⟩) (fun i => (mem i).2.imp fun z h => ⟨h.2, h₂ z h.1⟩) hs ha

end FormsAsCovers.Blur.ModuleRanks.Fixed
