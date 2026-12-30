import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.PencilConcavity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.GeneralCoordinates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.RegularModuleRows
import Mathlib.Topology.Instances.Rat

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage
open Summit.Model (dim reach)
open Summit.Model.Over (IsRegular Kernels)
open Roofs (Cv)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b f h v : Deg H} {F : Frame ι X H} {g e : Point} {ε : ℝ}

@[scoped simp] theorem cast_nonneg (q : ℚ≥0) : (0 : ℝ) ≤ q := q.cast_nonneg

def IsAmpleDegree (h : Deg H) : Prop := ∃ c > (0 : ℝ), Cv (h - c • Tests.Space.polar H)

theorem IsAmpleDegree.cv : IsAmpleDegree h → Cv h := fun ⟨c, _, k⟩ => (k.add (Cv.smul (a := Tests.Space.polar H) H.2 c)).is

theorem IsAmpleDegree.mono (k : IsAmpleDegree h) {x : ℝ} (p : 0 < x) (c : Cv a) (e : x • h + a = b := by module) : IsAmpleDegree b :=
  let ⟨y, q, k⟩ := k; ⟨x * y, mul_pos p q, e ▸ ((k.smul x).add c).is⟩

section
variable [∀ a, IsLat Y.C (M.obj a)] (reg : IsRegular M)
include reg

theorem diff_nonneg (k : IsAmpleDegree h) (c : Cv a) (j) : 0 ≤ (fwdDiff h)^[j] (dim M) a :=
  let ⟨_, _, e⟩ := First.exists_normal (Y := Y) (g := fun _ : Unit => a) k reg ‹_› (𝟙 M) (𝟙 M) (fun _ _ _ => rfl) (fun _ => c) j
  ENNReal.toReal_nonneg.trans_eq (e () _ rfl)

theorem dim_le (c : Cv a) (k : IsAmpleDegree (b - a)) : dim M a ≤ dim M b := by simpa [fwdDiff] using diff_nonneg reg k c 1

theorem mul_growth (k : IsAmpleDegree h) (N : ℕ) (c : Cv a) : N * (dim M (a + h) - dim M a) ≤ dim M (a + N • h) - dim M a := by
  induction N generalizing a with
  | zero => simp
  | succ N ih =>
    have two := diff_nonneg reg k c 2
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, fwdDiff] at two
    rw [succ_nsmul', ← add_assoc]; push_cast; nlinarith [ih (c.add k.cv), N.cast_nonneg (α := ℝ)]

theorem abs_growth (k : IsAmpleDegree h) {N : ℕ} (z : 0 < N) (p : Cv b) (p' : Cv (h - b)) (q : Cv v) (q' : Cv ((N : ℝ)⁻¹ • h - v)) :
    |dim M (b + v) - dim M b| ≤ dim M ((5 : ℝ) • h) / N := by
  have one : (N : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one N
  have pos : (0 : ℝ) < (N : ℝ)⁻¹ := by positivity
  have key {b} (p : Cv b) (p' : Cv (2 • h - b)) : dim M (b + (2 * (N : ℝ)⁻¹) • h) - dim M b ≤ dim M ((5 : ℝ) • h) / N := by
    have := mul_growth reg (k.mono (mul_pos two_pos pos) .zero (add_zero _)) N p
    rw [show N • (2 * (N : ℝ)⁻¹) • h = 2 • h by match_scalars; field_simp] at this
    rw [le_div_iff₀' (by positivity)]; linarith [dim_le reg (b := (5 : ℝ) • h) (p.add (k.cv.nsmul 2)) (k.mono one_pos p'), Model.dim_nonneg (M := M) (a := b)]
  exact abs_sub_le_iff.2 ⟨(sub_le_sub_right (dim_le reg (p.add q) (k.mono pos q')) _).trans (key p (p'.add k.cv).is),
    (sub_le_sub_right (dim_le reg p (k.mono (mul_pos two_pos pos) q)) _).trans (key (p.add q) ((p'.add q').add (k.cv.smul (1 - (N : ℝ)⁻¹))).is)⟩

theorem coker_le (k : Cv f) (c : Cv (a + v - d • f)) (s) (m : ℕ) :
    dim M (a + m • f + v) - reach M (a + m • f) (a + m • f + v) s ≤ (d + 1) ^ m * (dim M (a + v) - reach M a (a + v) s) := by
  obtain ⟨z, h⟩ := exists_divides Y k
  have e a : dim M (a + v) - reach M a (a + v) s = xs ⊤ (M.act a (a + v) (Y.all.of v s)).hom.range := by
    rw [← Model.coker_eq (Rk_finite ⊤ ⊥), add_sub_cancel_left]; rfl
  induction m with
  | zero => simp
  | succ m ih =>
    rw [e] at ih ⊢
    rw [← h.spans (δ := d • f) reg (a := a + m • f + v) (c.add (k.nsmul m)).is k (by module), pow_succ', mul_assoc]
    refine (relLength_iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]))
    rw [← Submodule.map_top, relLength_map_left]
    refine le_trans (relLength_mono₂ le_rfl ?_) ih
    rintro _ ⟨w, rfl⟩; exact ⟨_, ((times (M := M) f (z j)).comm (by module) (by module) _ w).symm⟩

end

theorem cv_frame_deg (F : Frame ι X H) (g n) : Cv (F.deg g n) := F.convex_deg g n

theorem convex_smul_deg_sub_deg (F : Frame ι X H) {K : ℝ} (l : ∀ i, g i ≤ K * e i) (n) : Cv (K • F.deg e n - F.deg g n) :=
  Cv.is (F.convex_sub (s := 1) (t := K) (g := g) (e := e) (by simpa) n)

theorem isAmpleDegree_deg (F : Frame ι X H) (p : g.Pos) (n) : IsAmpleDegree (F.deg g n) :=
  IsAmpleDegree.mono (h := F.rest n) (F.ample n) (x := g .rest) (mod_cast p _) (F.convex_sub (g := Dir.rest.by (g .rest)) (e := g) (s := 1) (t := 1) (fun i => by cases i <;> simp) n)
    (by simp [F.deg_by, Frame.dir])

theorem deg_smul (F : Frame ι X H) (q : ℚ≥0) (g n) : F.deg (q • g) n = (q : ℝ) • F.deg g n := by simp [Frame.deg, Finset.smul_sum, mul_smul]

theorem divides_pencil (F : Frame ι X H) (Y : X.Over) {i} {Q : Poly ι X H F.n₀ 1} (e : F.dir i = Q.deg) (t n) :
    ∃ z : Fin 2 → _, Divides Y z (F.deg (i.by t) n) ↑((d + 1 : ℝ) ^ 2 • F.deg (i.by t) n) := ⟨_, divides_units Y (Frame.Axis.greatest ⟨i, 1, Q, e⟩ t n)⟩

theorem convex_sum_smul_dir (F : Frame ι X H) (y : Dir → ℝ) (z : ∀ i, 0 ≤ y i) (n) : Cv (∑ i, y i • F.dir i n) :=
  Finset.sum_induction _ Cv (fun _ _ => .add) .zero fun i _ => Cv.smul (F.convex_dir i n) _ (z i)

theorem near_of_tendsto {x : ι → Point} (c : ∀ i, Tendsto (fun n => (x n i : ℝ)) F.𝒰 (𝓝 (g i))) : F.Near g fun n => F.deg (x n) n := fun θ p =>
  (eventually_all.2 fun i => (c i).eventually (eventually_abs_sub_lt _ p)).mono fun n c =>
    ⟨(convex_sum_smul_dir F (fun i => θ + (x n i - g i)) (fun i => by linarith [abs_lt.1 (c i)]) n).is (by simp [Frame.deg, Finset.smul_sum, add_smul, sub_smul, Finset.sum_add_distrib]),
      (convex_sum_smul_dir F (fun i => θ - (x n i - g i)) (fun i => by linarith [abs_lt.1 (c i)]) n).is
        (by simp [Frame.deg, Finset.smul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by module)⟩

@[fun_prop] theorem continuous_cast : Continuous ((↑) : ℚ≥0 → ℝ) := by
  simpa [Function.comp_def] using Rat.continuous_coe_real.comp (show Continuous ((↑) : ℚ≥0 → ℚ) from continuous_subtype_val)

theorem eventually_mul_lt (c : ℝ) (p : 0 < ε) : ∀ᶠ q : ℚ≥0 in 𝓝 0, c * q < ε := (continuous_cast.const_mul c).tendsto' 0 0 (by simp) (eventually_lt_nhds p)

theorem continuousAt_size {W : Stage F} {N : W.Sub} (h : N.IsTame g) : ContinuousAt N.size g := by
  refine (closed_nhds_basis _).tendsto_right_iff.2 fun U u => by_contra fun k => ?_
  obtain ⟨x, t, k⟩ := exists_seq_forall_of_frequently (not_eventually.1 k)
  obtain ⟨f, l, k⟩ := F.exists_diagonal fun m => (Sub.tendsto_size (x m) N).eventually (u.2.compl_mem_nhds (k m))
  exact (k.and ((h (near_of_tendsto (x := x ∘ f) fun i => (continuous_cast.tendsto _).comp (tendsto_pi_nhds.1 (t.comp l) i))).eventually u.1)).exists.elim fun _ k => k.1 k.2

variable (E : Stage F)

theorem tendsto_dim {a} (p : g.Pos) (h : F.Near g a) : Tendsto (fun n => dim (E.M n) (a n) / E.unit n) F.𝒰 (𝓝 (Sub.size (⊤ : E.Sub) g)) := Sub.IsTame.top (W := E) p h

theorem exists_dim_le (K : ℝ) : ∃ C > 0, ∀ᶠ n in F.𝒰, ∀ ⦃b⦄, Cv b → Cv (K • F.deg 1 n - b) → dim (E.M n) b ≤ C * E.unit n := by
  obtain ⟨A, z, h⟩ := E.exists_term_le 1 K
  obtain ⟨C, k⟩ := E.bounded (F.below_deg 1)
  exact ⟨max (A * C) 1, by positivity, k.mono fun n k b p q => (div_le_iff₀ (E.pos n)).1 ((h (fun _ => b) p q).trans (le_max_of_le_left (by grw [k])))⟩

theorem eventually_kernels_top (K : ℕ) (pos : 0 < ε) : ∃ θ > (0 : ℝ), ∀ᶠ n in F.𝒰, Kernels (E.M n) ((K + 1 : ℝ) • F.deg 1 n) (θ • F.deg 1 n) (ε * E.unit n) := by
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt pos (2 * (d + 1) ^ (K * (d + 1)) + 1)
  obtain ⟨C, p, size⟩ := exists_dim_le E (5 * (K + 1))
  obtain ⟨N, big⟩ := exists_nat_gt (C / δ)
  have N0 : (0 : ℝ) < N := (div_pos p z).trans big
  obtain ⟨m, κ, q, tame⟩ := E.isTame.tame
  have t : Tendsto (fun θ : ℝ => m * θ ^ κ) (𝓝 0) (𝓝 0) := ((Real.continuous_rpow_const q.le).const_mul m).tendsto' _ _ (by simp [q.ne'])
  obtain ⟨θ, θ0, small, le⟩ := ((t.eventually (eventually_le_nhds z)).and (eventually_le_nhds (inv_pos.2 N0))).exists_gt
  refine ⟨θ, θ0, (size.and tame).mono fun n ⟨size, tame⟩ s mem u => ?_⟩
  have c := cv_frame_deg F 1 n
  have unit := E.pos n
  have grow {b} (p : Cv b) (p' : Cv ((K + 1 : ℝ) • F.deg 1 n - b)) := abs_le.1 <| (abs_growth (E.isTame.regular n)
    ((isAmpleDegree_deg F (g := 1) (fun _ => one_pos) n).mono K.cast_add_one_pos .zero (add_zero _)) (N := N) (mod_cast N0) p p' (c.smul θ)
    ((c.smul ((N : ℝ)⁻¹ - θ)).add (c.smul ((N : ℝ)⁻¹ * K))).is).trans (c := δ * E.unit n) (by
      grw [size (c.smul (5 * (K + 1))).is Cv.zero.is, (div_lt_iff₀ z).1 big]; exact le_of_eq (by field_simp))
  have one := tame θ ⟨θ0, le.trans N.cast_inv_le_one⟩ s mem u
  have two := coker_le (E.isTame.regular n) (a := F.deg 1 n) (v := θ • F.deg 1 n) (c.smul (d + 1)⁻¹)
    ((c.smul ((d + 1 : ℝ)⁻¹ + θ)).is (by match_scalars; field_simp; ring)) s (K * (d + 1))
  rw [show F.deg 1 n + (K * (d + 1)) • (d + 1 : ℝ)⁻¹ • F.deg 1 n = (K + 1 : ℝ) • F.deg 1 n by match_scalars; field_simp; ring] at two
  replace two := two.trans (mul_le_mul_of_nonneg_left (show _ ≤ 2 * δ * E.unit n by nlinarith [grow c (c.smul K).is]) (by positivity))
  nlinarith [(grow (c.smul (K + 1)) Cv.zero.is).1]

theorem exists_kernels (K : ℝ) (pos : 0 < ε) : ∃ θ > (0 : ℝ), ∀ᶠ n in F.𝒰, ∀ ⦃b v⦄, Cv b → Cv (K • F.deg 1 n - b) → Cv (θ • F.deg 1 n - v) →
    Kernels (E.M n) b v (ε * E.unit n) := by
  obtain ⟨N, l⟩ := exists_nat_ge K
  obtain ⟨θ, z, h⟩ := eventually_kernels_top E N (div_pos pos d.cast_add_one_pos)
  exact ⟨θ, z, h.mono fun n h b v p q k => ((h.lower (E.isTame.regular n) (Rk_finite ⊤ ⊥) (Rk_finite ⊤ ⊥) p (q.add ((cv_frame_deg F 1 n).smul (N + 1 - K))).is).anti
    (Rk_finite ⊤ ⊥) k).mono (le_of_eq (by field_simp))⟩

theorem exists_eventually_isSlim {K : ℝ} (z : 0 < K) : ∃ C > 0, ∀ ε > 0, ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ (g : Point) (k : ℕ), g.Pos → (∀ i, (g + Dir.slow.by (k * g .slow)) i ≤ K) →
    ∀ᶠ n in F.𝒰, IsSlim (E.M n) (F.deg g n) θ (C * E.unit n / (k + 1)) (ε * (C * E.unit n / (k + 1))) := by
  obtain ⟨C, C0, size⟩ := exists_dim_le E (10 * K)
  refine ⟨2 * C, by positivity, fun ε pos => ?_⟩
  have δ0 : 0 < ε * C / (4 * (d + 1)) := by positivity
  obtain ⟨θ₀, θ0, ker⟩ := exists_kernels E (2 * K) δ0
  obtain ⟨N, big⟩ := exists_nat_gt (2 / ε)
  have N0 : (0 : ℝ) < N := (div_pos two_pos pos).trans big
  filter_upwards [eventually_le_nhds (div_pos θ0 z), eventually_le_nhds (inv_pos.2 N0)] with θ one two g k p l
  have pp {q : ℚ≥0} (z : 0 < q) : Point.Pos (q • g) := fun i => mul_pos z (p i)
  have lin {q : ℚ≥0} {δ : ℝ} (z : 0 < q) (y : 0 < δ) : ∀ᶠ n in F.𝒰,
      (k + 1) * dim (E.M n) (F.deg (q • g) n) ≤ dim (E.M n) (F.deg (q • g + Dir.slow.by (k * (q • g) .slow)) n) + δ * E.unit n :=
    (((tendsto_dim E (pp z) (F.near_deg _)).const_mul (k + 1 : ℝ)).eventually_lt ((tendsto_dim E ((pp z).add _) (F.near_deg _)).add_const δ)
      ((size_top_le _ k rfl).trans_lt (lt_add_of_pos_right _ y))).mono fun n h => by have := E.pos n; field_simp at h; linarith
  have up (q : ℚ≥0) n : Cv ((q * K) • F.deg 1 n - F.deg (q • g + Dir.slow.by (k * (q • g) .slow)) n) := convex_smul_deg_sub_deg F (fun i => by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (l i) (q.cast_nonneg (α := ℝ))).trans_eq (by simp))
    cases i <;> simp; ring) n
  filter_upwards [size, ker, lin two_pos δ0, lin (q := 10) (by simp) C0] with n size ker lin lin'
  have reg := E.isTame.regular n
  have amp := isAmpleDegree_deg F p n
  have unit := E.pos n
  have top : dim (E.M n) ((5 : ℝ) • 2 • F.deg g n) ≤ 2 * C * E.unit n / (k + 1) := by
    rw [le_div_iff₀' (by positivity), show (5 : ℝ) • 2 • F.deg g n = F.deg ((10 : ℚ≥0) • g) n by rw [deg_smul]; push_cast; module]
    linarith [size (cv_frame_deg ..) (show Cv ((10 * K) • _ - _) from NNRat.cast_ofNat (α := ℝ) 10 ▸ up 10 n)]
  have key : Kernels (E.M n) (F.deg ((2 : ℚ≥0) • g) n) (θ₀ • F.deg 1 n) (2 * (ε * C / (4 * (d + 1))) * E.unit n / (k + 1)) := fun s mem u => by
    obtain ⟨x, dv⟩ := divides_pencil F (E.Y n) (i := .slow) rfl (((2 : ℚ≥0) • g) .slow) n
    have e a : reach (E.M n) a (a + θ₀ • F.deg 1 n) s = xs ⊤ ((E.M n).act a (a + θ₀ • F.deg 1 n) ((E.Y n).all.of (θ₀ • F.deg 1 n) s)).hom.ker := by
      rw [Model.reach, add_sub_cancel_left, ← Submodule.map_top]; exact relLength_map_left ..
    have sub := (flows_top dv reg (cv_frame_deg ..)).excess_le_mul_along_pencil (A := fun a => ((E.M n).act a (a + θ₀ • F.deg 1 n) ((E.Y n).all.of (θ₀ • F.deg 1 n) s)).hom.ker)
      (b := F.deg ((2 : ℚ≥0) • g) n) (s := F.deg ((2 : ℚ≥0) • g + Dir.slow.by (k * ((2 : ℚ≥0) • g) .slow)) n)
      (fun a b x v m => ((Shifted.central (E.M n) (b - a) x).comm (b := a + θ₀ • F.deg 1 n) (by abel) (by abel) _ v).symm.trans ((congrArg _ m).trans (map_zero _)))
      (convex_smul_deg_sub_deg F (K := 1) (g := Dir.slow.by (((2 : ℚ≥0) • g) .slow)) (e := (2 : ℚ≥0) • g) (fun i => by cases i <;> simp) n).is k
      (by rw [F.deg_add, F.deg_by, F.deg_by]; push_cast; module) (cv_frame_deg ..)
    simp only [GradedSubmodules.top_apply, ← e] at sub
    rw [← sub_le_iff_le_add', le_div_iff₀' (by positivity)]
    linarith [ker (v := θ₀ • F.deg 1 n) (cv_frame_deg ..) (show Cv ((2 * K) • _ - _) from NNRat.cast_ofNat (α := ℝ) 2 ▸ up 2 n) Cv.zero.is s mem u]
  refine ⟨fun c q => (dim_le reg c (amp.mono (x := 8) (by simp) q)).trans top, fun {b v} c q c' q' => ?_⟩
  have grow := (abs_le.1 (abs_growth reg (amp.mono two_pos .zero) (N := N) (mod_cast N0) c q c' (Cv.add q' (amp.cv.smul (2 * (N : ℝ)⁻¹ - θ) (by linarith [inv_pos.2 N0]))).is)).2
  have le := convex_smul_deg_sub_deg F (g := g) (e := 1) (K := K) (fun i => le_trans (by simp) ((l i).trans_eq (by simp))) n
  refine ((Model.Over.kernels_iff (Rk_finite ⊤ ⊥) (Rk_finite ⊤ ⊥) c').1 ((key.lower reg (Rk_finite ⊤ ⊥) (Rk_finite ⊤ ⊥) c (Cv.is q (by rw [deg_smul]; push_cast; module))).anti
    (Rk_finite ⊤ ⊥) (((Cv.add q' (amp.cv.smul (θ₀ / K - θ))).add (le.smul (θ₀ / K))).is (by match_scalars <;> field_simp; ring)))).trans ?_
  grw [grow, top, ← big]; exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Summit.Products.Bridges
