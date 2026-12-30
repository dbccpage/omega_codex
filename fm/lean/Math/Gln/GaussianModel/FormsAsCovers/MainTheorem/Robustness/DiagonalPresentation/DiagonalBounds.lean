import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.ThinDiagonal
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.Atlas

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late norm_hom)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar Tower termwise_const)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
set_option quotPrecheck false in
local notation "𝕂" => Op (ground 𝓖).k.lin
local notation "𝔽" => Op (Sht (matrices L) n)
set_option maxHeartbeats 800000
open Gens (all)

variable {U A : Set (Label n)} {θ η ρ α b Z : ℝ} {ω τ : ℚ} {Δ : ℝ≥0∞}
local notation "Sec" => Graded.sec (sections M.X.Lim)
local notation "𝕐" => M.X.geometry.toSpace

theorem sec_both {s : M.X.Lim} {D : ℚ} (m : s ∈ Sec D) : s ∈ (𝕊).sec₁ D := Q.mem_sec₁ mem m

structure IsFine (S : Square L n) (U A : Set (Label n)) (θ η ρ α b Z : ℝ) : Prop where
  excessDiagonalLe : S.space₂.excess {(0, 1)} (deep S A θ) (b, b) ≤ .ofReal (3 * ρ * (b + b) ^ S.d)
  upper {x y : ℝ} : b ≤ x → b ≤ y → x + y ≤ Z → S.space₂.excess {(0, 1)} (deep S A θ) (x, y) ≤ .ofReal (ρ * ((x + y) ^ S.d + α))
  lower {x y : ℝ} {E σ} : b ≤ x → b ≤ y → S.IsDenom E σ → .ofReal (ρ * (x + y) ^ S.d) ≤ S.space₂.excess {(E, σ)} (deep S A θ) (E + (x, y))
  near {x y : ℝ} {E f} : b ≤ x → b ≤ y → x + y ≤ Z → f ∈ S.sec E → S.Nearly U θ η f → S.space₂.excess {(E, f)} (deep S A θ) (x, y) ≤ .ofReal (ρ * α)

theorem exists_fine (c : Setup L n) (thick : c.IsThick) (pα : 0 < α) (pZ : 0 < Z) {v : ℝ} (pv : 0 < v) : ∃ η > 0, ∀ U ∈ 𝓝 1, ∀ b > (0 : ℝ), ∃ A, ∃ θ ∈ Set.Ioc 0 b, ∃ N > (0 : ℕ),
    ∃ e > (0 : ℚ), e ≤ b ∧ (e : ℝ) ^ (2 * frank n - 2) * e ≤ 2 * b * (v / N) ∧ IsFine (c.Q.square c.mem) U A θ η (v / N) α e Z := by
  obtain ⟨ε, pε, small⟩ := exists_between (show 0 < min (1 / 4) (α / (6 * Z ^ c.square.d)) by positivity)
  rw [lt_min_iff, lt_div_iff₀ (b := α) (by positivity)] at small
  refine (thin c thick ⟨pε, by linarith⟩).imp fun η ⟨pη, h⟩ => ⟨pη, fun U m b pb => ?_⟩
  obtain ⟨A, θ, mθ, ρ, ⟨pρ, low⟩, e, pe, le, tiny, h⟩ := h U m (min b (ε * v)) (by positivity)
  have p : 0 < (1 - ε) * ρ := mul_pos (by linarith) pρ
  have pN := Nat.ceil_pos.2 (div_pos pv p); have one := Nat.le_ceil (v / ((1 - ε) * ρ)); have two := Nat.ceil_lt_add_one (div_pos pv p).le
  generalize ⌈v / ((1 - ε) * ρ)⌉₊ = N at *
  rw [div_le_comm₀ p (by positivity)] at one; rw [← sub_lt_iff_lt_add, lt_div_iff₀ p] at two
  replace two : (1 - 2 * ε) * ρ ≤ v / N := (le_div_iff₀ (by positivity)).2 <| by
    have : (1 - ε) * ρ * N ≤ (1 + ε) * v := by nlinarith [low.trans (min_le_right ..), mul_pos pε pρ]
    exact le_of_mul_le_mul_left (a := 1 + ε) (by linarith [show 0 ≤ ε * ε * ρ * N by positivity]) (by positivity)
  have half : ρ ≤ 2 * (v / N) := by nlinarith
  have pos {x y : ℝ} (a : e ≤ x) (b : e ≤ y) : 0 ≤ x + y := by linarith [Rat.cast_pos (K := ℝ) |>.2 pe]
  have err {x y : ℝ} (a : e ≤ x) (b : e ≤ y) (l : x + y ≤ Z) : 3 * ε * ρ * (x + y) ^ c.square.d ≤ v / N * α := by have := pos a b; grw [← small.2, l, half]; exact le_of_eq (by ring)
  refine ⟨A, θ, ⟨mθ.1, mθ.2.trans (min_le_left ..)⟩, N, pN, e, pe, le.trans (min_le_left ..), by grw [tiny, min_le_left, half]; exact le_of_eq (by ring),
    (h.upper le_rfl).trans (by gcongr ENNReal.ofReal (?_ * _); nlinarith), fun a b l => (h.upper (D := (_, _)) ⟨a, b⟩).trans (ENNReal.ofReal_le_ofReal ?_),
    fun a b d => le_trans (by have := pos a b; gcongr) (h.lower ⟨a, b⟩ d), fun a b l m k => (h.near (D := (_, _)) ⟨a, b⟩ m k).trans (ENNReal.ofReal_le_ofReal (err a b l))⟩
  dsimp only; linarith [err a b l, mul_le_mul_of_nonneg_right two (pow_nonneg (pos a b) c.square.d)]

theorem IsFine.exists_finset_diagonal_bound {b : ℚ} (h : IsFine 𝕊 U A θ η ρ α b Z) (pb : 0 < b) (pρ : 0 < ρ) (pα : 0 < α) (pη : 0 < η) (pτ : 0 ≤ τ) (le : 2 * b ≤ ω) (top : τ + ω ≤ Z)
    (tiny : (𝕊).vol * ((2 * b) ^ (𝕊).d * (b * (𝕊).d * τ ^ ((𝕊).d - 1))) < ρ * α) : ∃ e > (0 : ℚ), ∃ F : Finset M.X.Lim, (∀ s ∈ F, s ∈ Sec (ω - e)) ∧
    (𝕐).G (⨆ s : F, (𝕐).im (shared s.1) e) ⊥ ≤ .ofReal (ρ * (3 * 2 ^ (𝕊).d * 2 ^ (𝕊).d * M.X.tower.v / (η * (𝕊).vol))) ∧ ∀ t ∈ Set.Icc b τ,
      (𝕊).space₂.excess {(0, 1)} ((.range fun s : F => (((0 : ℚ), (ω - e : ℚ)), coeff Q mem s)) ∪ deep 𝕊 A θ) (t, ω) ≤ .ofReal (ρ * ((t + ω) ^ (𝕊).d - t ^ (𝕊).d + 4 * α)) := by
  classical
  have pv := M.X.tower.v_pos; have pV := (𝕊).vol_pos
  have : Continuous fun e : ℚ => (𝕊).vol * ((2 * b) ^ (𝕊).d * (b * (𝕊).d * τ ^ ((𝕊).d - 1)) + τ ^ (𝕊).d * ((b + e) ^ (𝕊).d - b ^ (𝕊).d)) := by
    have := Rat.continuous_coe_real; fun_prop
  obtain ⟨e, pe, tiny, lt⟩ := (((this.tendsto 0).eventually_le_const (u := ρ * α) (by simpa)).and (eventually_lt_nhds pb)).exists_gt
  obtain ⟨F, sec, cost, u, mu, c, mc, unit, small, near⟩ := Slow.exists_finset_generators_le_add_excess Q mem A θ pe lt pτ pη (ENNReal.ofReal_pos.2 (mul_pos pρ pα))
  obtain ⟨s, ms, scalar⟩ : ∃ s ∈ Sec (ω - (b + e)), IsScalar s := ⟨_, (powers M mem).mem (by linarith), (powers M mem).scalar _⟩
  refine ⟨2 * e, by positivity, F.image (· * s), Finset.forall_mem_image.2 fun x m => by convert Graded.mul_mem _ (sec x m) ms using 2; ring, ?_, fun t ⟨l, k⟩ => ?_⟩
  · refine le_trans ((𝕐).G.mono (iSup_le fun ⟨_, m⟩ => ?_) (by simp)) (((𝕐).G.map_le ((Ambient.self 𝕐).act s) _ ⊥).trans
      ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 (cost.trans (h.excessDiagonalLe.trans_eq ?_))))
    · obtain ⟨x, k, rfl⟩ := Finset.mem_image.1 m
      refine le_trans (le_of_eq (.trans ?_ ((Ambient.self 𝕐).im_mul s (shared x) ((𝕐).Γ (2 * e : ℚ))))) (Submodule.map_mono (le_iSup₂_of_le x k le_rfl))
      simp only [shared, map_mul ev, map_mul od, scalar.ev_eq, scalar.odd_eq_self, (scalar.commute _).eq]; rfl
    rw [← ENNReal.ofReal_mul (by positivity), ← two_mul, mul_pow, div_pow]; congr 1; field_simp
  replace near := near t k
  simp only [← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ)] at l k le lt pb pe; rw [sub_add_cancel] at near; push_cast at le pb pe near
  have len (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) : (𝕊).G ((𝕊).Γ (x, y)) ⊥ = .ofReal ((𝕊).vol * (x ^ (𝕊).d * y ^ (𝕊).d)) :=
    (Q.tower.Rk_Γ _).trans (by simp [Tower.len, HodgeSquare.deg, a, b]; rfl)
  have coker := (𝕊).G.add_of_le (im_le mu (t - b, b)) bot_le
  have pt : (0 : ℝ) < t := pb.trans_le l; have p₁ := sub_nonneg.2 l
  rw [Prod.mk_add_mk, add_sub_cancel, add_comm (e : ℝ), len _ _ pt.le (by positivity), show (𝕊).G ((𝕊).im u _) ⊥ = _ from (Q.tower.Rk_map unit _).trans (len _ _ p₁ pb.le)] at coker
  replace coker := (ENNReal.eq_sub_of_add_eq (by simp) coker).trans_le (c := .ofReal (ρ * α)) <| by
    rw [← ENNReal.ofReal_sub _ (by positivity), ← mul_sub]; grw [← tiny]; gcongr
    have a := (le_abs_self _).trans (abs_pow_sub_pow_le (t : ℝ) (t - b) (𝕊).d)
    grw [sub_sub_cancel, abs_of_pos pb, abs_of_pos pt, abs_of_nonneg p₁, show max (t : ℝ) (t - b) ≤ τ from max_le k (by linarith)] at a
    have : 0 ≤ (b + e : ℝ) ^ (𝕊).d - b ^ (𝕊).d := sub_nonneg.2 (by gcongr; linarith)
    grw [← a, ← show (t - b : ℝ) ^ (𝕊).d ≤ τ ^ (𝕊).d by gcongr; linarith]
    linarith [mul_le_mul_of_nonneg_right (show (b + e : ℝ) ^ (𝕊).d ≤ (2 * b) ^ (𝕊).d by gcongr; linarith) (show 0 ≤ (t : ℝ) ^ (𝕊).d - (t - b) ^ (𝕊).d from sub_nonneg.2 (by gcongr; linarith))]
  have low := near_trans coker (near.trans (add_le_add le_rfl (h.near l (by linarith) (by linarith) mc (.of_norm small))))
  have d : (𝕊).IsDenom (((t : ℝ), (ω : ℝ)) - ((t : ℝ), (b + e : ℝ))) ((𝕊).snd s) := by simpa using! IsDenom.snd (sec_both (Q := Q) (mem := mem) ms) scalar.1
  have rest := (add_le_add_left (h.lower l (le_add_of_nonneg_right pe.le) d) _).trans ((excess_add _ (Set.singleton_subset_iff.2 d.1) ..).le)
  rw [sub_add_cancel] at rest
  replace rest := ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top (rest.trans (h.upper l (by linarith) (by linarith)))
  replace low := (excess_low (𝔞 := {(0, 1)}) d.1 (scalar.map (𝕊).snd).commute).trans (((𝕊).G.mono_left (ideal_one (𝕊).space₂ ..).le).trans low)
  rw [Gens.one_mul, Space₂.excess] at low
  refine (near_trans rest (le_trans ?_ low)).trans ?_
  · rw [Space₂.ideal_union, sup_comm, Gauge.sup_left, Gauge.eq_zero _ (Space₂.ideal_mono _ Set.subset_union_right), zero_add]
    refine (𝕊).G.anti_right (le_sup_of_le_right (Space₂.ideal_mono _ (Set.union_subset_union_left _ ?_)))
    rintro _ ⟨_, ⟨_, ⟨x, m, rfl⟩, rfl⟩, _, rfl, rfl⟩
    exact ⟨⟨_, Finset.mem_image_of_mem _ m⟩, Prod.ext (by simp; ring) ((map_mul ..).trans (congrArg _ (congrArg (𝕊).snd (show od (ev (ev s)) = s by simp only [scalar.ev_eq, scalar.odd_eq_self]))))⟩
  have : 0 ≤ (t + ω : ℝ) ^ (𝕊).d - t ^ (𝕊).d := sub_nonneg.2 (by gcongr; linarith)
  grw [← le_add_of_nonneg_right (a := (t : ℝ)) (add_pos pb pe).le, ← ENNReal.ofReal_sub _ (by positivity), ← mul_sub, add_sub_right_comm]
  iterate 3 rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg _ (by ring))

variable (Q mem A θ) in
theorem exists_span (B T : ℚ) (p : 0 < Δ) : ∃ 𝔣 : Set ((ℚ × ℚ) × (𝕊).R), 𝔣.Finite ∧ (∀ p ∈ 𝔣, p.2 ∈ (𝕊).graded.sec p.1 ∧ Lies (odd '' .range odd) p.2) ∧ Layer.gens 𝔣 ⊆ deep 𝕊 A θ ∧
    (𝕊).space₂.excess (deep 𝕊 A θ) (Layer.gens 𝔣) (B, T) ≤ Δ := by
  have tight := isTight Q mem A θ B
  obtain ⟨S, lt⟩ := (tight.eventually_finset ![B, T] p).exists
  have eq (p : S) : move (odd.trans odd) p.1.1.2 ∈ (𝕊).eqns A θ (p.1.1.1 0, p.1.1.1 1) := ⟨move_mem' _ p.1.2.1.1, p.1.2.1.2.move _⟩
  exact ⟨.range fun p : S => ((p.1.1.1 0, p.1.1.1 1), move (odd.trans odd) p.1.1.2), Set.finite_range _, Set.forall_mem_range.2 fun p => ⟨(eq p).1,
    (lies_move _ (Nominal.lies p.1.1.2)).mono (by rintro _ ⟨s, -, rfl⟩; exact ⟨_, ⟨s, rfl⟩, rfl⟩)⟩, by rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩; exact eq p,
      le_of_eq_of_le (congrArg ((𝕊).space₂.excess _ · _) (Set.range_comp ..).symm)
        ((excess_le_gap (mem := mem) (fun p : S => (p.1.1.1, move (odd.trans odd) p.1.1.2)) T).trans ((tight.gap_move (f := fun p : S => p.1.1) _).trans lt.le))⟩

variable (M) in
theorem exists_fill (𝓠 : Finset (ℚ × ℚ)) (pos : ∀ p ∈ 𝓠, 0 ≤ p.1 ∧ 0 < p.2) (p : 0 < Δ) : ∃ (l : ℕ) (u : Fin l → V), (∀ i, (u i).1 ∈ thetas n) ∧ ∀ᶠ ε : ℝ in 𝓝 0, ∀ p ∈ 𝓠, ∀ w : ℚ, w ≤ ε + ε →
    ∀ τ : Fin l → M.X.Lim, (∀ i, τ i ∈ Sec w ∧ 1 - ε ≤ ‖τ i‖) → (𝕐).G ((𝕐).Γ (p.1 + p.2 : ℚ)) (⨆ i, (𝕐).im (shared (Diagonal.mono M (p.1 • u i) * τ i)) (p.2 - w : ℚ)) ≤ Δ := by
  choose ι _ u mu h using fun x : 𝓠 => Layer.exists_scalars (M := M) (add_pos_of_nonneg_of_pos (pos x x.2).1 (half_pos (pos x x.2).2)) (half_pos (pos x x.2).2) p
  obtain ⟨l, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ x, ι x)
  refine ⟨l, Sigma.uncurry u ∘ e.symm, fun _ => mu .., (eventually_all.2 h).mono fun ε h x m w le τ sec => ?_⟩
  have := h ⟨x, m⟩ x.1 ⟨(pos x m).1, le_add_of_nonneg_right (half_pos (pos x m).2).le⟩ w le (fun i => shared (τ (e ⟨_, i⟩))) fun i =>
    ⟨Image.move_mem _ (Image.move_mem _ (Image.move_mem _ (Image.move_mem _ (sec _).1))), by simpa only [norm_hom] using (sec _).2⟩
  rw [add_assoc, add_halves, Layer.idealInDegree, iSup_range] at this
  refine ((𝕐).G.anti_right (iSup_le fun i => le_iSup_of_le (e ⟨_, i⟩) (le_of_eq ?_))).trans this
  rw [Function.comp, e.symm_apply_apply]; simp [shared, Sigma.uncurry, (isScalar_mono _).ev_eq, (isScalar_mono _).odd_eq_self]

theorem lies_lift {R : Type} [OpField R] {j : Site ↪ Site} {c : R} (off : Lies (.range j)ᶜ c) : Lies (.range (Layer.lift j))ᶜ (ev c) := (lies_move even off).mono <| by
  rintro _ ⟨s, m, rfl⟩ ⟨t, e⟩; obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp_all

theorem HasNearlyEqualRatios.move {ι : Type} {D w σ τ s} {q p : ι → M.X.Lim} (h : HasNearlyEqualRatios Q mem U θ η D w (od σ) τ q p) (m : s ∈ Sec w) (j) :
    HasNearlyEqualRatios Q mem U θ η D (2 * w) (s * od σ) (moveHom j τ) (fun i => s * moveHom (Layer.lift (Layer.lift j)) (q i)) (moveHom j <| p ·) := fun i => by
  refine ⟨by rw [show D + 2 * w = w + (D + w) by ring]; exact Graded.mul_mem _ m (Image.move_mem _ (h i).1),
    (congrArg _ ?_).mp (((h i).2.move (Layer.lift (Layer.lift j))).mul_left (Pair.fst_mem (P := (𝕊).toPair) s))⟩
  have key {R R₂ : Type} [OpField R] [OpField R₂] (y x : R →ₒ R₂) {t} (c : IsScalar t) (s q σ τ p) : y s * moveHom (Layer.lift (Layer.lift j)) (y q * x (t * ev (ev τ)) - y (t * od σ) * x (ev (ev p))) =
      y (s * moveHom (Layer.lift (Layer.lift j)) q) * x (t * ev (ev (moveHom j τ))) - y (t * (s * od σ)) * x (ev (ev (moveHom j p))) := by
    have e (y : R →ₒ R₂) (J a) : moveHom J (y a) = y (moveHom J a) := (map_move J y (map_smul y) a).symm
    simp only [map_sub, map_mul (moveHom _), e, move_scalar c, lift_ev, moveHom_lift_od, (c.commute s).left_comm, map_mul y s, mul_sub, mul_assoc]
  exact key (R := M.X.Lim) (𝕊).fst (𝕊).snd (isScalar_mono _) ..

theorem IsFine.swap {S : Square L n} (h : IsFine S U A θ η ρ α b Z) (pρ : 0 ≤ ρ) (pb : 0 ≤ b) {a w t T : ℝ} {f g u v} (mf : f ∈ S.sec (a, a)) (mg : g ∈ S.sec (a, a)) (x : S.IsDenom (w, w) u)
    (y : S.IsDenom (w, w) v) (near : S.Nearly U θ η (f * u - g * v)) (pa : 0 ≤ a) (pw : 0 ≤ w) (p : b + w ≤ t) (q : b + w ≤ T) (top : t + a + (T + a) ≤ Z) :
    S.space₂.excess {((a, a), f)} ({((a, a), g)} ∪ deep S A θ) (t + a, T + a) ≤ .ofReal (ρ * ((t + T) ^ S.d + α - (t - w + (T - w)) ^ S.d)) + .ofReal (ρ * α) := by
  have rest := (add_le_add_left (h.lower (x := t - w) (y := T - w) (by linarith) (by linarith) x) _).trans (excess_add _ (Set.singleton_subset_iff.2 x.1) ..).le
  rw [Prod.mk_add_mk, add_sub_cancel, add_sub_cancel] at rest
  replace rest := ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top (rest.trans (h.upper (by linarith) (by linarith) (by linarith)))
  rw [← ENNReal.ofReal_sub _ (mul_nonneg pρ (pow_nonneg (by linarith) _)), ← mul_sub] at rest
  have one := (excess_left S.space₂ (g := f) (E' := (a, a)) (𝔟 := {((a, a) + (w, w), f * u)} ∪ deep S A θ) (by
    rintro p (rfl | m); exacts [.inl rfl, .inr ⟨S.mul_mem mf m.1, m.2.mul_left (S.poly_mem mf)⟩]) _).trans rest
  rw [add_zero, mul_one, add_comm _ (t, T), Prod.mk_add_mk t] at one
  refine near_trans one (le_trans ?_ (h.near (by linarith) (by linarith) top (sub_mem (S.mul_mem mf x.1) (S.mul_mem mg y.1)) near))
  rw [Space₂.ideal_union, sup_comm (S.space₂.ideal ..), Gauge.sup_left, Gauge.eq_zero _ (S.space₂.ideal_mono Set.subset_union_right), zero_add]
  refine (S.G.anti_right le_sup_right).trans (le_of_eq_of_le (by simp; rfl) ((excess_sum S.space₂ (E := (a, a) + (w, w)) (𝔟 := {((a, a), g)} ∪ deep S A θ) ![f * u - g * v, g * v] (t + a, T + a)).trans ?_))
  rw [Fin.sum_univ_two]
  exact (add_le_add (S.space₂.excess_mono subset_rfl Set.subset_union_right) (S.G.eq_zero (le_trans (by simp [Gens.mul]) ((S.space₂.isSub_Γ.ideal_mul_le (𝔞 := {((a, a), g)})
    (𝔟 := {((w, w), v)}) (Set.singleton_subset_iff.2 y.1)).trans (S.space₂.ideal_mono Set.subset_union_left)))).le).trans_eq (add_zero _)

variable (Q mem) in
theorem exists_swap (le : 𝔾 ≤ Label n) (settles : NearlyContainsFixedTheta γ) {a w : ℚ} (pa : 0 ≤ a) (pw : 0 < w) (pη : 0 < η) : ∃ u : Bool → (𝕊).R, (∀ i, (𝕊).IsDenom ((w + w : ℚ), (w + w : ℚ)) (u i)) ∧
    letI f (i : Bool) := (𝕊).fst (cond i (HodgeSquare.theta M γ a) (powers M mem a)) * (𝕊).snd (cond i (powers M mem a) (HodgeSquare.theta M γ a)) * u i
    ∀ᶠ x in (𝓝 (1 : Label n)).smallSets ×ˢ 𝓝 (0 : ℝ), ∀ i, (𝕊).Nearly x.1 x.2 (5 * η) (f i - f !i) := by
  obtain ⟨O⟩ : Nonempty (Origin M γ a w) := pa.eq_or_lt.elim (fun e => let ⟨s, m⟩ := exists_scalar (M := M) pw; ⟨0, by simp [← e], s, s, m, m, by simp [← e]⟩) (nonempty_origin le settles · pw)
  obtain ⟨f, unit, tame⟩ := exists_tame M (ψ := fun _ : Unit => O.o - a • γ 0) (by simp [O.level, level_theta, mem])
  obtain ⟨i, σ, mσ, uσ, tame⟩ := (tame w pw η pη).exists
  obtain ⟨_, m, near⟩ := tame ()
  obtain ⟨τ, mτ, uτ, near⟩ := exists_unit_near pw m ((((isScalar_mono _).1.mul ((((unit ()).1 i).map _).map _)).map ev).mul (uσ.map od)) near
  have bare : ev (UltraPower.diag late (Variety.emb 𝔽 M.X.F (f () i))) ∈ bare M := move_bare _ ⟨_, rfl⟩
  have denom {s t : M.X.Lim} (a : s ∈ Sec (w + w) ∧ IsUnit s) (b : t ∈ Sec (w + w) ∧ IsUnit t) : (𝕊).IsDenom ((w + w : ℚ), (w + w : ℚ)) ((𝕊).fst s * (𝕊).snd t) := by
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using! (IsDenom.fst (sec_both (Q := Q) (mem := mem) a.1) a.2).mul (IsDenom.snd (sec_both b.1) b.2)
  have one := And.intro ((sections _).mul_mem mτ O.mem'.1) (uτ.mul O.mem'.2.1); have two := And.intro ((sections _).mul_mem (Image.move_mem odd mσ) O.mem.1) ((uσ.map od).mul O.mem.2.1)
  refine ⟨Bool.rec _ _, Bool.rec (denom two one) (denom one two), (eventually_congruent (Q := Q) (mem := mem) bare pη).mono fun x h => ?_⟩
  have key {R : Type} [OpField R] {S : Square L n} (y z : R →ₒ S.R) (poly : ∀ s, y s ∈ S.poly ∧ z s ∈ S.poly) {f σ τ ϑ Θ o e t t' : R} (h : S.Nearly x.1 x.2 η (y (ev f) - z (ev f)))
      (a : IsScalar ϑ) (b : IsScalar Θ) (c : IsScalar t) (d : IsScalar t') (k : IsScalar e) (eq : o * t = Θ * t') (eq' : o * e = ϑ) (near : ‖ev (e * f) * od σ - τ‖ ≤ η + η) :
      S.Nearly x.1 x.2 (5 * η) (y Θ * z ϑ * (y (τ * t') * z (od σ * t)) - y ϑ * z Θ * (y (od σ * t) * z (τ * t'))) := by
    replace near := (rank_mul_le_mid o _ t).trans near
    rw [map_mul, k.ev_eq, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, eq', mul_assoc, ← (c.commute τ).right_comm, eq, mul_assoc Θ, d.commute] at near
    have := (nearly_right y z poly (nearly_left y z poly h ((Variety.commute_evenEmbedding_oddEmbedding ..).symm.mul_left (c.commute _)) near) (a.commute _) near).mono le_rfl (show _ ≤ 5 * η by linarith)
    rwa [((a.map z).commute _).mul_mul_mul_comm, ((b.map z).commute _).mul_mul_mul_comm, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  have := key (R := M.X.Lim) (S := 𝕊) (𝕊).fst (𝕊).snd (fun s => ⟨Pair.fst_mem (P := (𝕊).toPair) s, Pair.snd_mem (P := (𝕊).toPair) s⟩) h ((powers M mem).scalar a) (Layer.scalar_theta _)
    O.mem.2 O.mem'.2 (isScalar_mono _) O.eq (((Diagonal.mono M).map_add_eq_mul ..).symm.trans (by rw [neg_sub, add_sub_cancel]; rfl)) near
  exact Bool.rec ((congrArg _ (neg_sub ..)).mp this.neg) this

theorem coker_le_of_len {S : Square L n} {𝔞 𝔟 : Gens S.R} {D} (a : 𝔞 ⊆ all S.sec) (h : S.G (S.space₂.ideal S.Γ 𝔟 D) ⊥ ≤ S.G (S.space₂.ideal S.Γ 𝔞 D) ⊥ + Δ) :
    S.space₂.excess {(0, 1)} 𝔞 D ≤ S.space₂.excess {(0, 1)} 𝔟 D + Δ := by
  have sub := S.space₂.isSub_Γ.ideal_le a (D := D)
  simp only [Space₂.excess, ideal_one]
  rw [← ENNReal.add_le_add_iff_right (S.space₂.len_ne_top (A' := ⊥) sub), S.G.add_of_le sub bot_le, add_assoc, add_comm Δ]; exact near_trans le_rfl h

end FormsAsCovers.Summit.Robustness.Slow
