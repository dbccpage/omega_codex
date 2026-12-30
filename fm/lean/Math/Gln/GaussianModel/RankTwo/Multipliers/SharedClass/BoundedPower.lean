import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Containment
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Overspill
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Powers
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.VolumeWitness
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Subspace

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Roofs

section
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {L L' P U R : ∀ n, Sys (Ω n)} {ε μ p : ℝ} {q : ℕ}

variable (𝓕) in
def Enters (ε : ℝ) (L U L' : ∀ n, Sys (Ω n)) : Prop := ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, ∀ᶠ n in 𝓕.𝒰, ∃ Q Q', (𝓕.const n Q ∧ Q ≠ ⊥) ∧
  (𝓕.const n Q' ∧ Q' ≠ ⊥) ∧ Sys.Inside (𝓕.const n) ε (T.sys n * L n) (U n * sys Q ⊥) (T.sys n * L n * L' n * sys Q' ⊥)

theorem enters (l : 𝓕.Over L) (l' : 𝓕.Over L') (u : 𝓕.Over U) (r : 𝓕.Over R) (e0 : 0 < ε) (e1 : ε ≤ 1 / 4) (m0 : 0 < μ) (p1 : 1 ≤ p)
    (h : ∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) ε (U n) (R n) ∧ Sys.Incl (𝓕.const n) ε (L' n) (R n) ∧ (U n).size ≤ 3 * (U n).rank)
    (full : 𝓕.hull L μ = μ) (full' : 𝓕.hull (L * L') (p * μ) = p * μ) (few : 𝓕.hull (L * R) (2 * (p * μ)) < (1 + ε) * (p * μ)) :
    𝓕.Enters (20 * p * ε) L U L' := by
  have lim {X Λ} (x : 𝓕.Over X) (z : 0 ≤ Λ) := hullOver_univ x z ▸ tendsto_hullOver .univ x z
  simp only [Pad.unit_univ] at lim
  have z : 0 < p * μ := by positivity
  obtain ⟨c, few, lt⟩ := exists_between few
  filter_upwards [(lim l m0.le).eventually_const_lt (u := (1 - ε) * μ) (by nlinarith), (lim (l.mul r) (by positivity)).eventually_lt_const few,
    (lim (l.mul l') z.le).eventually_const_lt (u := c - ε * (p * μ)) (by linarith)] with T a b c
  filter_upwards [h, l, l', u, r, T.over, Stable.eventually_le_hull (T.over.mul l) T.κ_pos m0.le a,
    Stable.eventually_hull_le (T.over.mul (l.mul r)) T.κ_pos (by positivity) b, Stable.eventually_le_hull (T.over.mul (l.mul l')) T.κ_pos z.le c]
    with n h l l' u r t a b c
  simp only [Pi.mul_apply, mul_assoc] at a b c
  exact h.1.inside h.2.1 (𝓕.term n).rich (t.mul l) u l' r h.2.2 e0.le e1 (mul_pos m0 (T.κ_pos n)) p1 a (by simp only [mul_assoc]; linarith)

theorem Precedes.frequently_hull_bundle_mul_lt (h : 𝓕.Precedes P (L ^ q)) (l : 𝓕.Rational L) (e : 0 < ε) (m0 : 0 < μ) (eq : (q + 1) ^ 2 * 𝓕.vol (𝓕.cls L) = μ) :
    ∃ᶠ k in 𝓕.slow, ∃ R, 𝓕.Over R ∧ 𝓕.Incl (bundle k P) R ∧ 𝓕.Incl (bundle k L ^ q) R ∧ (𝓕.scale k).hull (bundle k L * R) (2 * μ) < (1 + ε) * μ := by
  have x := l.pow (q + 1)
  replace eq : 𝓕.vol (𝓕.cls (L ^ (q + 1))) = μ := by simpa [cls_pow l, vol_smul] using eq
  obtain ⟨θ, t0, small⟩ := Degree.exists_small (fun θ => 𝓕.vol (𝓕.cls (L ^ (q + 1)) + θ • 𝓕.rulings)) (b := μ + ε * μ / 2) (by simp [*])
    (by simp only [vol_eq_dot, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]; fun_prop)
  refine (h.frequently t0).mp ?_
  filter_upwards [lifts l, lifts x, hull_slow x, lift_rulings 𝓕, vol_up (𝓕.cls (L ^ (q + 1)) + θ • 𝓕.rulings)] with k l x full o v ⟨R, r, i, j, le⟩
  rw [bundle_def, map_pow] at j le
  refine ⟨R, r.over, i, j, ?_⟩
  have y := l.rational.mul r
  have low := ((j.mul_left l.rational.over).covers (l.rational.mul (l.rational.pow q)).over y.over).hull_le y.over (l.rational.mul (l.rational.pow q)).over m0.le
  rw [← pow_succ', ← map_pow, ← bundle_def, full μ m0.le, volume_eq_vol (.cls _), eq, min_self] at low
  have h := hull_sub_le y m0 (by linarith : μ ≤ 2 * μ) ((price_hull_le_parameter₂ y.over m0.le).antisymm low)
  rw [volume_eq_vol (.cls _), mul_div_cancel_right₀ _ m0.ne'] at h
  rw [map_add, map_smul, o, ← x.cls] at v
  have := Nef.vol_mono (.cls (𝓕 := 𝓕.scale k) (bundle k L * R)) ((Nef.cls (bundle k (L ^ (q + 1)))).add ((nef_rulings _).smul t0.le)) (by
    rw [map_pow, pow_succ', cls_mul l.rational r, cls_mul l.rational (l.rational.pow q), add_assoc]; exact add_le_add le_rfl le)
  linarith

variable (𝓕) in
def Seed (L Ξ P : ∀ n, Sys (Ω n)) (q : ℕ) (C v δ ε : ℝ) : Prop := ∃ U : ∀ n, Sys (Ω n),
  (∀ᶠ n in 𝓕.𝒰, (U n).IsSub (𝓕.const n) (P n) ∧ (U n).rank = (P n).rank ∧ (U n).size ≤ 2 * (U n).rank) ∧ 𝓕.Enters ε L U (L ^ q) ∧
    ∀ Z, 𝓕.Rational Z → (∀ i, 𝓕.deg (Z * Ξ) i < C) → (∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) δ (Z n) (U n)) → v < 𝓕.vol (𝓕.cls (Z * Ξ))

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X Ξ : Sys Ω} {P : ℕ → Sys Ω} {q : ℕ} {v c : ℝ}

theorem exists_seed (x : V.family.Rational fun _ => X) (ξ : V.family.Rational fun _ => Ξ) (big : 0 < V.family.vol (V.family.cls fun _ => X))
    (C : ℝ) (c0 : 0 < c) (c1 : c ≤ 1) (h : ∀ t : ℕ → ℕ, (∀ n, 0 < t n) → Tendsto t (hyperfilter ℕ) atTop → letI 𝓖 := V.family.scale t
      𝓖.Rational (P ∘ t) ∧ 𝓖.Precedes (P ∘ t) (bundle t (fun _ => X) ^ q) ∧ v < 𝓖.vol (𝓖.cls (P ∘ t * bundle t fun _ => Ξ))) :
    ∃ M : ℕ, ∀ u : ℕ → ℕ, (∀ n, 0 < u n) → ∀ s > 0, ∃ᶠ k in V.family.slow, ∃ m ≤ M, ∃ J ≤ M, ∃ t : ℕ → ℕ, (∀ n, t n * m = (u * k) n * s) ∧
      (V.family.scale (u * k)).Seed (bundle (u * k) (fun _ => X) ^ s) (bundle (u * k) (fun _ => Ξ) ^ s) ((P ∘ t) ^ m) q (C * s) (v * s ^ 2) (1 / (J + 1)) (c / (J + 1)) := by
  obtain ⟨W, witness⟩ := exists_witness (Fin 2) C v
  have vol {u} (pos : ∀ n, 0 < u n) (top : Tendsto u (hyperfilter ℕ) atTop) :
      (V.family.scale u).vol ((V.family.scale u).cls (bundle u fun _ => X)) = V.family.vol (V.family.cls fun _ => X) := by
    rw [vol_eq_dot, vol_eq_dot, x.dot_bundle pos top x]
  generalize V.family.vol (V.family.cls fun _ => X) = μ at vol big
  obtain ⟨ε, e0, eq⟩ : ∃ ε : ℕ → ℝ, (∀ J, 0 < ε J) ∧ ∀ J : ℕ, 20 * (q + 1) ^ 2 * (2 * ε J) = c / (J + 1) :=
    ⟨fun J => c / (J + 1) / (40 * (q + 1) ^ 2), fun _ => by positivity, fun _ => by field_simp; norm_num⟩
  let Wit (j m t : ℕ) : Prop := ∃ U : Sys Ω, (U.IsSub V.const (P t ^ m) ∧ U.rank = (P t ^ m).rank ∧ U.size ≤ 2 * U.rank) ∧
    U.Over V.const V.field ∧ W j Ω V (t * m : ℕ) (U * Ξ ^ (t * m))
  let Few (J b m t : ℕ) : Prop := ∃ R : Sys Ω, R.Over V.const V.field ∧ Sys.Incl V.const (ε J) (P t ^ m) R ∧ Sys.Incl V.const (ε J) ((X ^ (t * m)) ^ q) R ∧
    V.hull (X ^ (t * m) * R) (fun _ => 1 / (b + 1) * (t * m : ℕ)) (2 * ((q + 1) ^ 2 * μ) * (t * m : ℕ) ^ 2) / (t * m : ℕ) ^ 2 ≤ (1 + ε J) * ((q + 1) ^ 2 * μ)
  obtain ⟨A, good⟩ := exists_bounded_exponent (p := fun (a : ℕ × ℕ × ℕ) m t => a.2.1 ≤ a.1 ∧ Wit a.2.1 m t ∧ Few a.1 a.2.2 m t) fun t pos top => by
    obtain ⟨p, prec, lt⟩ := h t pos top
    have y := (ξ.line_bundle pos top).rational
    have unit {k} (z : ∀ n, 0 < k n) (n) : ((V.family.scale t).scale k).unit n = (t n * k n : ℕ) := by rw [unit_scale _ z, unit_scale _ pos]; simp
    obtain ⟨J, wit⟩ := slow_exists_le (𝒰 := hyperfilter ℕ) (p := fun j m n => Wit j m (t n)) <| by
      filter_upwards [lifts p, lifts y, lifts (p.mul y), vol_up ((V.family.scale t).cls (P ∘ t * bundle t fun _ => Ξ)), slow_pos] with k p y both same z
      have r := p.rational
      rw [← funext fun n => (bundle k (P ∘ t) n).sys_source] at r
      obtain ⟨U, sub, size, near⟩ := r.exists_subspace
      have is := (sub.const.and (sub.le.and size)).mono fun n h => And.intro (Sys.isSub_sys h.1 h.2.1 (bundle k (P ∘ t) n).kernel) h.2.2
      simp only [Sys.sys_source] at near is
      have u := (p.rational.of_share one_pos (is.mono fun n h => ⟨h.1, by rw [Sys.rank_sys, h.2.2, one_mul]; rfl⟩)).1
      obtain ⟨j, w⟩ := (witness _ _ _ _ (u.mul y.rational)).1 <| by
        rw [← same, ← both.cls, map_mul, cls_mul p.rational y.rational] at lt
        have e := dot_eq_of_length (show ‖_ + _ - (_ + ((V.family.scale t).scale k).cls (bundle k (bundle t fun _ => Ξ)))‖ = 0 by rwa [add_sub_add_right_eq_sub])
        rwa [cls_mul u y.rational, vol_eq_dot, e, dot_comm, e, ← vol_eq_dot]
      refine ⟨j, (is.and (w.and u.over)).mono fun n ⟨h, w, o⟩ => ⟨_, ⟨h.1, (Sys.rank_sys ..).trans h.2.2, ?_⟩, o, by rwa [← unit z, pow_mul]⟩⟩
      rw [Sys.size_sys, Sys.rank_sys, h.2.2]; exact h.2.1
    have l := (x.line_bundle pos top).rational
    refine (prec.frequently_hull_bundle_mul_lt l (e0 J) (μ := (q + 1) ^ 2 * μ) (by positivity) (by rw [vol pos top])).mp ?_
    filter_upwards [wit, slow_pos] with k ⟨j, le, wit⟩ z ⟨R, r, i, i', few⟩
    have o : ((V.family.scale t).scale k).Over (bundle k (bundle t fun _ => X) * R) := (l.over.pows k).mul r
    have l0 : 0 ≤ 2 * ((q + 1) ^ 2 * μ) := by positivity
    obtain ⟨b, few⟩ := (((tendsto_hullAt o l0).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun _ => tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun _ _ => Nat.one_div_pos_of_nat⟩)).eventually_lt_const few).exists
    refine ⟨(J, j, b), ?_⟩
    filter_upwards [wit, r, i _ (e0 J), i' _ (e0 J), (Volume.tendsto_term_hull o (fun _ => Nat.one_div_pos_of_nat) l0).eventually_le_const few] with n w r i i' few
    exact ⟨le, w, R n, r, i, by rwa [pow_mul], by rwa [← unit z, pow_mul]⟩
  refine ⟨A.sup fun a => max a.2 a.1.1, fun u u0 s s0 => (good (fun n => u n * s) fun n => mul_pos (u0 n) s0).mp ?_⟩
  filter_upwards [slow_pos, slow_tendsto] with k k0 top ⟨⟨⟨J, j, b⟩, m⟩, mem, t, e, good⟩
  have ⟨m1, J1⟩ := max_le_iff.1 (Finset.le_sup (f := fun a : (ℕ × ℕ × ℕ) × ℕ => max a.2 a.1.1) mem)
  replace e (n) : t n * m = (u * k) n * s := (e n).trans (mul_right_comm ..)
  have pos (n) : 0 < (u * k) n := mul_pos (u0 n) (k0 n)
  replace top : Tendsto (u * k) (hyperfilter ℕ) atTop := tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (u0 n)) top
  generalize u * k = u at e pos top
  obtain ⟨U, wit⟩ := Filter.skolem.1 (good.mono fun _ h => h.2.1)
  obtain ⟨R, few⟩ := Filter.skolem.1 (good.mono fun _ h => h.2.2)
  have unit (n) : (V.family.scale u).unit n = u n := by rw [unit_scale _ pos]; simp
  simp only [e, pow_mul, Nat.cast_mul, ← unit] at wit few
  have l := (x.line_bundle pos top).pow s
  have vol : (V.family.scale u).vol ((V.family.scale u).cls (bundle u (fun _ => X) ^ s)) = μ * s ^ 2 := by
    rw [cls_pow (x.line_bundle pos top).rational, vol_smul, vol pos top, mul_comm]; rfl
  have y := (ξ.line_bundle pos top).rational.pow s
  have r : (V.family.scale u).Over R := few.mono fun _ h => h.1
  have q1 : (1 : ℝ) ≤ (q + 1) ^ 2 := one_le_pow₀ (by simp)
  refine ⟨m, m1, J, J1, t, e, U, wit.mono fun _ h => h.1, eq J ▸ enters (μ := μ * s ^ 2) l.over (l.over.pow q) (wit.mono fun _ h => h.2.1) r
    (mul_pos two_pos (e0 J)) (by nlinarith [eq J, e0 J, div_le_self c0.le (show (1 : ℝ) ≤ J + 1 by simp)]) (by positivity) q1 ?_ ?_ ?_ ?_, fun Z z d covers => ?_⟩
  · filter_upwards [wit, few] with n ⟨⟨⟨D, N, B, _, le, e, e'⟩, rank, size⟩, _⟩ ⟨_, i, i', _⟩
    have : Sys.Incl V.const 0 (U n) (P (t n) ^ m) := by
      rw [← e, ← e'] at rank ⊢; exact Sys.incl_sys le (by simp) (by simpa using rank.ge)
    exact ⟨(this.trans i le_rfl).mono (by simp), i'.mono (by linarith [e0 J]), by linarith [(U n).rank_nonneg]⟩
  · rw [l.hull_eq (by positivity), vol, min_self]
  · rw [← pow_succ', (l.pow _).hull_eq (by positivity), cls_pow l.rational, vol_smul, vol]; simp
  · have l0 : 0 < (q + 1) ^ 2 * (μ * s ^ 2) := by positivity
    have w (_ : Fin 2) : 0 < 1 / (b + 1 : ℝ) * s := by positivity
    refine ((hull_le_hullAt (l.over.mul r) w (by positivity)).trans (le_of_tendsto (Volume.tendsto_term_hull (l.over.mul r) w (by positivity))
      (few.mono fun n h => ?_))).trans_lt (show (1 + ε J) * ((q + 1) ^ 2 * (μ * s ^ 2)) < _ by gcongr; linarith [e0 J])
    have := (V.family.scale u).unit_pos n
    have h := (div_le_iff₀ (by positivity)).1 h.2.2.2
    rw [Fintype.card_fin, div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (congrArg₂ (V.hull _) (funext fun _ => by ring) (by ring))) (h.trans_eq (by ring))
  · refine (witness _ _ _ _ (z.mul y)).2 j s (by positivity) d ?_
    filter_upwards [wit, covers, y.over, good] with n w covers y g
    exact ⟨_, w.2.2, (covers.mono (Nat.one_div_le_one_div g.1)).mul_right y⟩

end Maass.Varieties
