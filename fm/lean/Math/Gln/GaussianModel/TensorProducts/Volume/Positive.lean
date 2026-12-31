import Gln.GaussianModel.TensorProducts.Volume.FibreClasses
import Gln.GaussianModel.TensorProducts.Volume.ProjectionFormulaFactor
import Gln.GaussianModel.TensorProducts.Hodge.Datum
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Unit

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.𝔸 Grand.Limit Real Filter Theory
open FormsAsCovers.Blur.Hodge (widen widen_apply)
open Hodge (scale)

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R B N w a : ι → ℝ} {G G' S : ι → Set P} {A V V' X Y : ι → P → ℝ} {d : ℕ} {j : I}

def above (N : ι → ℝ) (i : ι) : Set P := placesOver {q | N i < q}

theorem above_anti (l : ∀ i, a i ≤ N i) (i) : above N i ⊆ above (P := P) a i := over_mono fun _ => (l i).trans_lt

theorem above_nat {M : ℕ} (l : ∀ i, M ≤ N i) (i) : above N i ⊆ placesOver (P := P) {q | M < q} := over_mono fun _ m => Nat.cast_lt.1 ((l i).trans_lt m)

theorem hasPrime_above (b : Bounded R N) : HasPrime R (above (P := P) N) := by
  choose q pr lo hi using fun i => Nat.exists_prime_lt_and_le_two_mul (⌈N i⌉₊ + 1) (by simp)
  exact ⟨q, ((Bounded.const 2).mul (b.ceil.add (.const 1))).of_nonneg (by simp) fun i => mod_cast hi i,
    fun i => ⟨pr i, fun _ h => ⟨q i, Nat.lt_of_ceil_lt (Nat.lt_of_succ_lt (lo i)), pr i, h⟩⟩⟩

variable (R) in
structure Gentle (ψ : ι → Test (Fin d) ℝ) : Prop where
  level (i) : (ψ i).level ∣ 1
  seminorm (k) : Bounded R fun i => (ψ i).seminorm k
  tail : ∃ W δ : ι → ℝ, Bounded R W ∧ Negligible R δ ∧ ∀ i v, W i ≤ ‖real v‖ → |ψ i v| ≤ δ i

theorem gentle_widen {φ : Test (Fin d) ℝ} (l : φ.level ∣ 1) (h : Hodge.Width R w) (b : Bounded R a) : Gentle R fun i => a i • widen (w i) φ := by
  have ⟨pos, bw, bi⟩ := h
  refine ⟨fun _ => (Test.level_smul_dvd ..).trans ((FormsAsCovers.Blur.Hodge.level_widen_dvd ..).trans l), fun k =>
    .of_nonneg (b := fun i => ‖a i‖ * ((max 1 (w i) * max 1 (w i)⁻¹) ^ k * φ.seminorm k)) (by bounded) (fun _ => Test.seminorm_nonneg ..) fun i => ?_, ?_⟩
  · grw [Test.seminorm_smul, FormsAsCovers.Blur.Hodge.seminorm_widen_le (pos i)]
  obtain ⟨δ, small, -, le⟩ := exists_negligible (R := R) (Q := fun i δ => ∀ v, big (R i) ≤ ‖real v‖ → |φ v| ≤ δ) (fun _ _ _ l h v k => (h v k).trans l) fun k =>
    ⟨φ.seminorm k, fun i v l => (le_div_iff₀' (pow_pos (big_pos _) _)).2 ((φ.le_seminorm k v).trans' (by rw [norm_eq_abs]; gcongr <;> linarith [big_pos (R i)]))⟩
  refine ⟨fun i => w i * big (R i), _, by bounded, b.abs.mul_negligible small, fun i v l => ?_⟩
  rw [Test.smul_apply, smul_eq_mul, abs_mul, widen_apply (pos i).ne']
  exact mul_le_mul_of_nonneg_left (le i _ (by rwa [real_vec, norm_smul_of_nonneg (inv_pos.2 (pos i)).le, le_inv_mul_iff₀ (pos i)])) (abs_nonneg _)

abbrev slope (c : Chain d) (σ : ℝ) (φ : Test (Fin d) ℝ) : ℝ := c.mass 1 (onset c σ) φ

theorem exists_slope {c : P → Chain d} (h : IsChains c) (b : Bounded R B) : ∃ x, (∀ i, IsConvex fun p => -x i p) ∧ Normed R x ∧ ∀ᶠ N : ι → ℝ in wide R,
    ∀ {S} {σ U : ι → P → ℝ} (K : ℝ), (whole R S).Slim U →
      (∀ i, ∀ p ∈ S i, (∃ q : ℕ, N i < q ∧ q.Prime ∧ 0 < (c p).zp q) ∧ Reaches (B i) (c p) (σ i p) ∧ U i p ≤ K * densityTime (c p) (σ i p)) →
      (∀ i, ∀ p ∈ S i, x i p = finish (c p) (σ i p)) ∧ ∀ {ψ}, Gentle R ψ → (whole R S).Label U (fun i p => slope (c p) (σ i p) (ψ i)) ∧
        (whole R S).Null fun i => cut (U i) * (dv (fun p => (c p).before 1 (x i p) (ψ i)) - lab (fun p => slope (c p) (σ i p) (ψ i)) * dv (x i)) := by
  have : NeZero d := ⟨FormsAsCovers.Boundary.Half.dim_ne_zero c⟩
  have bs := Hodge.bounded_scale (n := d) b
  obtain ⟨D, k⟩ := Hodge.exists_datum h bs fun _ => Hodge.one_le_scale
  obtain ⟨K, bK, one, clean⟩ := k.stop.clean
  refine ⟨D.x, k.stop.convex, (Normed.of_convex k.stop.convex k.stop.size.neg).neg.congr (by simp), ?_⟩
  filter_upwards [wide_ge (.const 6), wide_ge (K := fun i => (scale d (B i) * K i + 1) ^ d) (by bounded)] with N six large S σ U C slim all
  have leg (i p) (m : p ∈ S i) : N i < (c p).leg := let ⟨_, l, pr, z⟩ := (all i p m).1; (leg_eq_of_zp_pos pr z).symm ▸ l
  have eq (i p) (m : p ∈ S i) : D.x i p = finish (c p) (σ i p) := have r := (all i p m).2.1; .symm <|
    finish_eq r (inv_pos.2 (one_pos.trans_le (one i))) (clean i p r.start_mem.1) (k.stop.dirty i p r.start_mem.1) (by simpa using (large i).trans_lt (leg i p m))
  have sharp : (whole R S).Sharp fun _ => c := ⟨fun i p m => (all i p m).1.imp fun _ => (·.2.2),
    fun i p m => Chain.fibreWeight_eq_zero _ (Nat.not_dvd_of_pos_of_lt (by simp) (mod_cast (six i).trans_lt (leg i p m)))⟩
  have good : (whole R S).Good (D.value c) := let ⟨_, a, b, e⟩ := k.cvx sharp; good_of_near (.of_convex a b) e
  refine ⟨eq, fun {ψ} ⟨l, s, W, δ, bW, small, tail⟩ => ?_⟩
  have level (i) := Nat.dvd_one.1 (l i)
  refine ((k.isCut sharp good (.const 0) fun _ => by simpa using Hodge.one_le_scale).widen .refl (bW.add (.const 1))).null_before
    ⟨by simpa only [level] using Ages.isLevel_one, s, δ, small, by simpa [level]⟩ (.const C) .zero slim fun i p m _ => ?_
  obtain ⟨-, r, le⟩ := all i p m
  rw [eq i p m, level]
  refine ⟨onset (c p) (σ i p), sub_lt_self _ r.dwell_pos, by simpa, by simp, fun t lt v m ne => ?_⟩
  have mem : real v ∈ points (c p) (max t (onset (c p) (σ i p))) :=
    FormsAsCovers.Tube.points_mono _ (le_max_left ..) ⟨v, m, rfl, by simpa using (FormsAsCovers.Tube.fits (l i)).support (abs_pos.1 ne)⟩
  rwa [one_smul, FormsAsCovers.Graph.GraphBandOrders.points_eq r.start_mem ((timesAt_eq ..).ge ⟨le_max_right t _, max_lt lt (sub_lt_self _ r.dwell_pos)⟩)]

variable (R G j B S X Y) in
structure Times : Prop where
  left : Normed R X
  right : Normed R Y
  reaches (i) : ∀ p ∈ G i ∩ S i, Reaches (B i) (chain j p) (spot 0 p)
  finish : (whole R fun i => G i ∩ S i).Near (fun _ p => finish (chain j p) (spot 0 p)) X
  onset : (whole R fun i => G i ∩ S i).Near (fun _ p => onset (chain j p) (spot 0 p)) Y

abbrev lasts (j : I) (p : P) : ℝ := densityTime (chain j p) (spot 0 p)

variable (R G j S V) in
abbrev Carried : Prop := (whole R G).Below V fun i => (S i).indicator (lasts j)

theorem Times.mono {S'} (h : Times R B G S X Y j) (l : ∀ i, G' i ∩ S' i ⊆ G i ∩ S i) : Times R B G' S' X Y j :=
  ⟨h.1, h.2, fun i p m => h.3 i p (l i m), NegligibleOn.mono h.4 l, NegligibleOn.mono h.5 l⟩

theorem Times.near (h : Times R B G S X Y j) : (whole R fun i => G i ∩ S i).Near (fun _ => lasts j) fun i p => X i p - Y i p := by
  simpa only [sub_sub_cancel] using h.finish.sub h.onset

theorem Carried.le (h : Carried R G S V j) : (whole R fun i => G i ∩ S i).Below V fun _ => lasts j :=
  (h.shrink (𝒮 := whole R fun i => G i ∩ S i) fun _ => Set.inter_subset_left).trans (Below.refl.congr fun _ _ m => (Set.indicator_of_mem m.2 _).symm)

theorem Carried.out (h : Carried R G S V j) : NegligibleOn R (fun i => G i \ (G i ∩ S i)) V :=
  (h.shrink (𝒮 := whole R fun i => G i \ (G i ∩ S i)) fun _ => Set.sdiff_subset).idle (.of_zero fun _ _ m => Set.indicator_of_notMem (m.2 ⟨m.1, ·⟩) _)

theorem dwell_le_tau {p : P} {σ b : ℝ} {q} (pos : 0 < zp q p) : Reaches b (chain j p) σ → densityTime (chain j p) σ ≤ tau p σ
  | ⟨_, _, s, e⟩ => e ▸ (dwell_frame s).trans_le (Hodge.duration_le (Factors.obeys j pos) s)

variable (P j) in
theorem eventually_halves (b : Bounded R B) : ∀ᶠ N in wide R, ∀ {S} {V X Y A : ι → P → ℝ} {φ : Test (Fin (n j)) ℝ}, Times R B (above N) S X Y j → Carried R (above N) S V j →
    φ.level ∣ 1 → Normed R A → letI T i := above N i ∩ S i; letI θ i := (T i).indicator fun p => slope (chain j p) (spot 0 p) φ
    ((whole R T).Near (fun _ p => (chain j p).before 1 (finish (chain j p) (spot 0 p)) φ) A → Moves R (above N) V (cl <| A ·) θ (cl <| X ·)) ∧
    ((whole R T).Near (fun _ p => (chain j p).before 1 (onset (chain j p) (spot 0 p)) φ) A → Moves R (above N) V (cl <| A ·) θ (cl <| Y ·)) := by
  obtain ⟨x, -, -, k⟩ := exists_slope (chains P j) b
  filter_upwards [k, wide_bounded] with N k bN S V X Y A φ t c l bA
  have slim := slim_of_normed_of_near (t.1.sub t.2) t.near fun i p m => (t.reaches i p m).dwell_pos.le
  obtain ⟨eq, k⟩ := k 1 slim fun i p m => ⟨by simp only [chain_fibreAt]; exact m.1, t.reaches i p m, (one_mul _).ge⟩
  obtain ⟨label, null⟩ := @k (fun _ => φ) (by simpa using gentle_widen (R := R) l (.of_one_le (.const 1) fun _ => le_rfl) (.const 1))
  have pos (i p) (m : p ∈ above N i ∩ S i) := (t.reaches i p m).dwell_pos
  have same : (whole R fun i => above N i ∩ S i).Near x _ := .of_eq eq
  refine ⟨fun e => (hasPrime_above bN).moves label pos null bA (.trans (.of_eq fun i p m => by rw [eq i p m]) e) t.1 (same.trans t.finish) c.le c.out, fun e =>
    (hasPrime_above bN).moves (u := fun i p => (chain j p).before 1 (x i p) φ - slope (chain j p) (spot 0 p) φ * lasts j p) label pos ?_ bA (.trans (.of_eq fun i p m => ?_) e)
      t.2 ((same.sub .refl).trans t.onset) c.le c.out⟩
  · refine (null.add (label.exchange slim.good (.const 1) fun i p m => by simp [abs_of_pos (pos i p m)])).congr fun i => ?_
    simp only [divisor_sub₂, ← Complex.ofReal_mul, complexDivisor_ofReal]; ring
  rw [eq i p m, before_eq (t.reaches i p m) l ⟨sub_le_self _ (pos i p m).le, le_rfl⟩]; ring

variable (P j) in
theorem eventually_nef (b : Bounded R B) : ∀ᶠ N in wide R, ∀ {S} {V X Y : ι → P → ℝ}, Times R B (above N) S X Y j → Carried R (above N) S V j →
    ∃ θ y, (∀ i p, 0 ≤ θ i p) ∧ (∀ i, Mono {H | IsConvex H} 2 (y i)) ∧ Moves R (above N) V (fun i => -cl (X i) * cl (Y i)) θ y := by
  obtain ⟨x, cx, bx, k⟩ := exists_slope (chains P j) b
  obtain ⟨y, cy, bY, k'⟩ := exists_slope (chains P j).mirror b
  filter_upwards [k, k', wide_bounded] with N k k' bN S V X Y t c
  have pos (i p) (m : p ∈ above N i ∩ S i) := (t.reaches i p m).dwell_pos
  have slim := slim_of_normed_of_near (t.1.sub t.2) t.near fun i p m => (pos i p m).le
  obtain ⟨eq, -⟩ := k 1 slim fun i p m => ⟨by simp only [chain_fibreAt]; exact m.1, t.reaches i p m, (one_mul _).ge⟩
  obtain ⟨eq', k⟩ := k' (σ := fun _ p => -spot 0 p) (exp 1) slim fun i p m => by
    have ⟨q, l, pr, z⟩ := m.1
    obtain ⟨r, e⟩ := reaches_mirror (t.reaches i p m)
    refine ⟨⟨q, l, pr, ?_⟩, r, e.trans_le (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith [abs_lt.1 (abs_spot_sub 0 p)])) r.dwell_pos.le)⟩
    rwa [chain_zp', zp'_pos_iff pr ((pos i p m).trans_le (dwell_le_tau z (t.reaches i p m))).ne']
  obtain ⟨φ, h⟩ := exists_spike (0 : Euc (Fin (n j))) one_pos
  have w : Hodge.Width R fun i => scale (n j) (B i) := .of_one_le (Hodge.bounded_scale b) fun _ => Hodge.one_le_scale
  have spike (i) : IsLevelOneBump 0 (scale (n j) (B i))⁻¹ (widen (scale (n j) (B i))⁻¹ φ) := by
    have e := widen_apply (inv_pos.2 (w.pos i)).ne' φ
    refine ⟨(FormsAsCovers.Blur.Hodge.level_widen_dvd ..).trans h.level, fun v => e v ▸ h.nonneg _, fun ne => ?_, by simpa [e] using h.one⟩
    rw [e] at ne
    simpa [norm_smul_of_nonneg (w.pos i).le, ← lt_inv_mul_iff₀ (w.pos i)] using h.support ne
  obtain ⟨label, null⟩ := @k (fun i => Test.mirror (widen (scale (n j) (B i))⁻¹ φ)) <| by
    simpa only [FormsAsCovers.Blur.Hodge.mirror_widen (inv_pos.2 (w.pos _)), inv_inv] using gentle_widen h.level_mirror w (w.inv.pow (n j))
  have unit (i) := (chains P j).unit (widen (scale (n j) (B i))⁻¹ φ)
  have size : Normed R fun i p => (chain j p).G (widen (scale (n j) (B i))⁻¹ φ) := .of_convex (fun i => .of_unit (unit i)) <| ((chains P j).family R).size fun k => by
    simpa [Test.gauge, Nat.dvd_one.1 (spike _).level] using (gentle_widen h.level w.symm (.const 1)).seminorm k
  have one := (hasPrime_above bN).moves (θ := fun _ _ => 1) (u := x) (.const slim (.const _)) pos (by simpa using .zero) t.1 ((Near.of_eq eq).trans t.finish) bx .refl c.le c.out
  have two := (hasPrime_above bN).moves label pos null (size.sub t.2) (.trans (.of_eq fun i p m => by
    rw [eq' i p m]; exact eq_sub_of_add_eq' (onset_add (t.reaches i p m) (spike i))) (Near.refl.sub t.onset)) bY .refl c.le c.out
  have both := one.neg.mul two.neg
  simp only [cl_sub, cl_unit (unit _), zero_sub, neg_neg] at both
  exact ⟨_, _, fun i p => mul_nonneg (Set.indicator_nonneg (by simp) p)
    (Set.indicator_nonneg (fun p m => ((spike i).mass_nonneg (reaches_mirror (t.reaches i p m)).1.start_mem).2) p),
    fun i => by simpa only [cl_neg] using (Mono.of (S := {H | IsConvex H}) (cx i)).mul (.of (cy i)), both⟩

variable {B : I → ι → ℝ} {S : I → ι → Set P} {X Y : I → ι → P → ℝ} {J : Finset I} {T : Cls P} {k : ℕ}

variable (J X Y) in
def corners (i : ι) : Cls P := ∏ j ∈ J, (-cl (X j i) * cl (Y j i)) ^ (n j - 1)

theorem bdd_corners (a : ∀ j, Normed R (X j)) (b : ∀ j, Normed R (Y j)) : Bdd R (corners X Y J) := .prod fun j _ => ((Bdd.cl (a j)).neg.mul (.cl (b j))).pow _

theorem Mono.bdd : Mono {H | IsConvex H} k T → Bdd R fun _ => T | ⟨_, c, e⟩ => e ▸ .prod fun a _ => .cl (.const (c a).out.isDivisor)

variable (bN : Bounded R N) (b : ∀ j, Bounded R (B j)) (t : ∀ j, Times R (B j) (above N) (S j) (X j) (Y j) j) (nef : Mono {H | IsConvex H} k T)
include bN b t nef

theorem volume_nonneg {W} (bV : Normed R V) (c : ∀ j ∈ J, Carried R (above N) (S j) V j) (e : (whole R (above N)).Near W V) (pos : ∀ i, ∀ p ∈ above N i, 0 ≤ W i p) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ Negligible R fun i => deg (cl z * (cl (V i) * corners X Y J i) * T) - v i := by
  obtain ⟨M, bM, le, h⟩ := (wide_bounded.and ((wide_ge bN).and (eventually_all.2 fun j => eventually_nef P j (b j)))).exists
  have sub := above_anti (P := P) le
  choose! θ y nonneg mono moves using fun j m => h j ((t j).mono (S' := S j) fun i => Set.inter_subset_inter_left _ (sub i)) ((c j m).shrink sub)
  have all := Moves.prod fun j m => (moves j m).pow (n j - 1)
  obtain ⟨U, bU, -, near, negl⟩ := all.out bV .refl
  have near := (all.near (NegligibleOn.mono e sub)).trans near
  have clip := (hasPrime_above bM).near bU (bU.max (.const .zero)) (near.symm.trans (.trans (.of_eq fun i p m => (max_eq_left (mul_nonneg
    (Finset.prod_nonneg fun j m => pow_nonneg (nonneg j m i p) _) (pos i p (sub i m)))).symm) (near.max .refl)))
  have key (i) : ∃ v ≥ (0 : ℝ), deg (cl (fun p => max (U i p) 0) * (cl z * (∏ j ∈ J, y j i ^ (n j - 1)) * T)) = v := by
    obtain ⟨H, c, e⟩ := ((Mono.of convex_z).mul (.prod fun j m => (mono j m i).pow (n j - 1))).mul nef
    exact e ▸ ⟨_, Setting.nonneg ((bU.divisor i).max .zero) (fun _ => le_max_right ..) c, (Complex.conj_eq_iff_re.1 ((deg_star _).symm.trans (by simp))).symm⟩
  choose v z eq using key
  refine ⟨v, z, ((negl.add (clip.mul all.right)).mul nef.bdd).deg.congr fun i => ?_⟩
  rw [← eq, ← map_sub deg, corners]; congr 1; ring

theorem negligible_of_below {W} (bV : Normed R V) (c : ∀ j ∈ J, Carried R (above N) (S j) V j) (e : (whole R (above N)).Near W V) (pos : ∀ i, ∀ p ∈ above N i, 0 ≤ W i p)
    (bV' : Normed R V') (le : (whole R (above N)).Below V' W) (h : Negligible R fun i => deg (cl z * (cl (V i) * corners X Y J i) * T)) :
    Negligible R fun i => deg (cl z * (cl (V' i) * corners X Y J i) * T) := by
  have ⟨Q, δ, bQ, small, bound⟩ := le
  have idle : (whole R (above (P := P) N)).Near (fun i p => δ i * majorant p) fun _ _ => 0 :=
    Below.idle ⟨Q, _, bQ, small.abs, fun i p _ => by simp [abs_of_pos (majorant_pos p)]⟩ .zero
  have key (s : ℝ) (one : |s| = 1) := volume_nonneg bN b t nef ((bV.const_mul bQ).add (bV'.const_mul (.const s)))
    (fun j m => ((c j m).const_mul bQ).add ((le.trans ((c j m).near e)).const_mul (.const s)))
    (W := fun i p => Q i * W i p + δ i * majorant p + s * V' i p) (by simpa only [add_zero] using ((e.const_mul bQ).add idle).add .refl) fun i p m =>
      neg_le_iff_add_nonneg.1 ((neg_le_abs _).trans (by simpa [one, abs_of_nonneg (pos i p m)] using bound i p m))
  obtain ⟨u, zu, hu⟩ := key 1 abs_one
  obtain ⟨v, zv, hv⟩ := key (-1) (by simp)
  simp only [cl_add, cl_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul] at hu hv
  have main := bQ.ofReal.mul_negligible h
  have sum : Negligible R fun i => ((u i + v i : ℝ) : ℂ) := ((main.sub hu).add (main.sub hv)).congr fun _ => by push_cast; ring
  have : Negligible R fun i => (u i : ℂ) := sum.mono fun i => by simp only [Complex.norm_real]; exact abs_le_abs_of_nonneg (zu i) (by linarith [zv i])
  exact ((hu.add this).sub main).congr fun _ => by push_cast; ring

end GaussianTensorProducts.Volume
