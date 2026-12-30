import Gln.GaussianModel.RankTwo.SignComparison.Cuts.PoissonLemma
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.LineBundles

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Hulls Finset Filter Topology Real

section
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (V : Variety Ω (Fin 2)) (V' : Variety Ω' (Fin 2))

structure Low (u Λ d : ℝ) (X : Sys Ω) : Prop where
  «over» : X.Over V.const V.field
  tilt (i) : (V.height i).tilt X (Λ * u) ≤ d * u

def SolutionsNearlyGenerate (u ε σ η Λ : ℝ) (K : Ω.Sub Unit) (L T : Sys Ω) : Prop := ∀ ⦃d Y C G⦄, Low V u Λ d Y → IsSol V.const K η C Y → IsSol V.const K η G Y → σ * Y.rank ≤ G.rank →
  ∃ R, C.IsSub V.const R ∧ G.IsSub V.const R ∧ R.rank ≤ (1 + ε) * (σ * Y.rank) ∧ Low V u ε⁻¹ (3 * d + 2) R ∧ Sys.Covers V.const ε (Y * T) (R * L)

structure Keeps (φ : SitedFieldEmbedding Ω Ω') : Prop where
  const {ι : Type} [Finite ι] {K : Ω.Sub ι} : V.const K → V'.const (φ K)
  field {K : Ω.Sub Unit} : V.field K → V'.field (φ K)
  tilt {X : Sys Ω} {Λ} : X.Over V.const V.field → 0 ≤ Λ → ∀ i, (V'.height i).tilt (φ.sysMap X) Λ = (V.height i).tilt X Λ

@[simp] theorem sysMap_id (X : Sys Ω) : (SitedFieldEmbedding.id Ω).sysMap X = X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; exact SitedFieldEmbedding.sysMap_sys ..

theorem Keeps.refl : Keeps V V (.id Ω) := ⟨id, id, by simp⟩

variable {V V'} {X Y : Sys Ω} {u Λ d d' : ℝ}

theorem Keeps.over {φ} (h : Keeps V V' φ) (x : X.Over V.const V.field) : (φ.sysMap X).Over V'.const V'.field := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have ⟨n, a, p⟩ := Sys.over_sys.1 x
  rw [SitedFieldEmbedding.sysMap_sys]; exact Sys.over_sys.2 ⟨h.const n, h.field a, by simpa⟩

theorem Low.map {φ} (x : Low V u Λ d X) (h : Keeps V V' φ) (l : 0 ≤ Λ * u) : Low V' u Λ d (φ.sysMap X) := ⟨h.over x.1, fun i => (h.tilt x.1 l i).trans_le (x.2 i)⟩

theorem Low.mul [Complete Ω] (x : Low V u Λ d X) (y : Low V u Λ d' Y) (l : 0 ≤ Λ * u) : Low V u Λ (d + 2 * d') (X * Y) :=
  ⟨x.1.mul y.1, fun i => by linarith [(V.height i).tilt_mul_le_two x.1 y.1 l, x.2 i, y.2 i]⟩

theorem Low.mono {Λ'} (x : Low V u Λ d X) (p : 0 ≤ u) (l : 0 ≤ Λ') (a : Λ' ≤ Λ) (b : d ≤ d') : Low V u Λ' d' X :=
  ⟨x.1, fun i => ((V.height i).tilt_mono X (by positivity) (by gcongr)).trans ((x.2 i).trans (by gcongr))⟩

variable [Complete Ω] {k F : SubField Ω}

theorem exists_spans {T Q : Sys Ω} {μ c ε : ℝ} (r : k.Rich) (t : T.Over k F) (q : Q.Over k F) (m0 : 0 < μ) (c0 : 0 < c) (e : 0 < ε) (flat : 3 / 4 * μ ≤ T.hull k μ)
    (few : (T * Q).hull k (c / ε * μ) ≤ c * μ) : ∃ P : Sys Ω, (P.IsSub k T ∧ 1 / 2 * T.rank ≤ P.rank) ∧
      ∃ W : Sys Ω, W.IsSub k Q ∧ (1 - 4 * ε) * Q.rank ≤ W.rank ∧ W.size ≤ 4 * c * Q.rank ∧ Spans k (4 * ε) (P * W) (P * Q) := by
  obtain ⟨M, A, rfl⟩ := T.exists_rep
  obtain ⟨R, cr, m, a⟩ := Sys.exists_sites M A
  obtain ⟨N, B, T, ct, d, n, b, rfl⟩ := Q.exists_off cr
  obtain ⟨km, fa, t⟩ := Sys.over_sys.1 t
  obtain ⟨kn, fb, q⟩ := Sys.over_sys.1 q
  have l : 0 ≤ c / ε * μ := by positivity
  obtain ⟨K, min, o⟩ : ∃ K, IsMinimiser k (c / ε * μ) (M ⊓ N) (A ⊔ B) K ∧ On (R ∪ T) K :=
    ⟨_, isMinimiser (k.inf km kn) l (A ⊔ B), on_minimiser l (by sites) (by sites)⟩
  rw [sys_mul_of_disjoint d m a n b, Sys.hull_sys, excess_inf_sup_of_on_compl₂ m a (by sites) (by sites), div_le_iff₀ (by positivity), min.eq] at few
  rw [Sys.hull_sys, le_div_iff₀ t] at flat
  obtain ⟨P, U, kp, ku, lp, lu, ru, u, p, cost, span⟩ := exists_spanning (u := 4 * c * exc N B) (δ := ε * (exc M A * exc N B)) r ct cr d km kn min.mem m n
    o (by positivity) (by positivity)
  replace p := p R m o
  have kk := min.mem
  have share : exc K (A ⊔ B) ≤ ε * (exc M A * exc N B) := le_of_mul_le_mul_left (a := c / ε * μ)
    (((le_add_of_nonneg_left (exc_nonneg ..)).trans few).trans_eq (by field)) (by positivity)
  have half : 1 / 2 * exc M A ≤ exc P A := le_of_mul_le_mul_left (a := 4 * c * exc N B * μ)
    (by linear_combination 4 * c * exc N B * flat.trans (rawHull_le m0.le kp) + cost + few + exc_nonneg (P ⊓ N) K + mul_nonneg l (exc_nonneg K (A ⊔ B))) (by positivity)
  obtain ⟨Z, kz, -, -, all, rz⟩ := r.exists_compl_in (X := P ⊓ U ⊔ K) (le_baseConstantPart (by in_class)) (k.inf kp kn)
  replace all : P ⊓ N ≤ P ⊓ U ⊔ (K ⊔ Z) := by grw [← all, inf_le_left (b := P ⊓ N), sup_assoc]
  have e₁ := excess_inf_sup_of_on_compl₂ (N' := N) (A' := B) p a (by sites) (by sites)
  have small : exc (K ⊔ Z) (A ⊔ B) ≤ 4 * ε * (exc P A * exc N B) := by
    linear_combination excess_sup_le₂ K Z (A ⊔ B) + share + excess_le_rk₂ Z (A ⊔ B) + rz + span + 4 * ε * exc N B * half
  have rank : (1 - 4 * ε) * exc N B ≤ exc U B := le_of_mul_le_mul_left (a := exc P A) (by
    linear_combination (excess_mono₃ all (le_refl (A ⊔ B))).trans (excess_sup_le₂ ..) + small - e₁ + excess_inf_sup_of_on_compl₂ (A' := B) p a u (by sites)) (by linarith)
  exact ⟨sys P A, ⟨Sys.isSub_sys kp lp A, by simpa only [Sys.rank_sys]⟩, sys U B, Sys.isSub_sys ku lu B, by simpa, by simp [ru], _, _, _, _, k.inf kp ku, Class.sup _ kk kz,
    inf_le_inf_left _ lu, all, e₁ ▸ small, (sys_mul p a u (by sites)).symm, (sys_mul_of_disjoint d p a n b).symm⟩

theorem tilt_fill_le (r : k.Rich) (h : Height k F) (x : X.Over k F) (l : 0 ≤ Λ) : h.tilt (X.fill k) Λ ≤ h.tilt X Λ := by
  obtain ⟨N, A, Z, n, z, c, rfl, e⟩ := Cut.exists_fill r x.source
  have ⟨_, a, p⟩ := Sys.over_sys.1 x
  have f := F.inf (h.le n) a
  refine le_of_mul_le_mul_left ?_ p
  rw [h.excess_mul_tilt_eq_tiltHt n a l, ← e, ← Cut.excess_top_inf_sup_of_isCompl c, h.excess_mul_tilt_eq_tiltHt k.top (F.sup f (h.le z)) l, h.emb.map_top, top_inf_eq, h.emb.map_sup f (h.le z), h.emb.map_inf (h.le n) a]
  exact tiltHt_sup_neutral l (h.neutral z) _

omit [Complete Ω] in
theorem solutionsNearlyGenerate_of_covers {K} {L T : Sys Ω} {ε σ η : ℝ} {m : ℕ} (f : V.field K) (u0 : 0 < u) (e0 : 0 < ε) (e1 : ε ≤ 1) (σ0 : 0 < σ) (η0 : 0 ≤ η) (rank : rk K + 2 * η ≤ (1 + ε) * σ)
    (big : 6 ≤ m * σ) (small : 4 * (2 ^ m * ε⁻¹) * η ≤ σ) (tilt : ∀ i, 6 * tiltHt (2 ^ m * ε⁻¹ * u) ((V.height i).emb K) ≤ m * σ * u)
    (h : ∀ R Y, Y.Over V.const V.field → IsSol V.const K (η + η) R Y → R.Over V.const V.field → σ * Y.rank ≤ R.rank → Sys.Covers V.const ε (Y * T) (R * L)) :
    SolutionsNearlyGenerate V u ε σ η (2 ^ m * ε⁻¹) K L T := fun d Y C G y c g share => by
  obtain ⟨R, r, c, g⟩ := c.sup g
  replace share := share.trans g.rank_le
  have y0 := y.over.pos
  have o := r.isSub.over y.over ((mul_pos σ0 y0).trans_le share)
  have l : 0 ≤ 2 ^ m * ε⁻¹ * u := by positivity
  have key (i) := r.tilt_le (V.height i) y.over f l m
  refine ⟨R, c, g, by linear_combination (key 0).1 + Y.rank * rank, ⟨o, fun i => ?_⟩, h R Y y.over r o share⟩
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_left (by linarith) σ0.le
  replace key := (key i).2
  rw [show 2 ^ m * ε⁻¹ * u / 2 ^ m = ε⁻¹ * u by field] at key
  have t₀ := (V.height i).tilt_nonneg Y l; have t₁ := (V.height i).tilt_nonneg R (show 0 ≤ ε⁻¹ * u by positivity)
  have le := y.tilt i
  generalize (V.height i).tilt Y _ = a at *; generalize (V.height i).tilt R _ = b at *
  have two : rk K ≤ 2 * σ := by linear_combination rank + 2 * η0 + σ * e1
  exact le_of_mul_le_mul_left (a := m * σ * Y.rank)
    (by linear_combination key + m * b * share + Y.rank * (m * a * two + m * u * small + a * big + tilt i + 3 * m * σ * le)) (by positivity)

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {L V X : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {d ε θ Λ : ℝ}

theorem eventually_low (x : 𝓕.Rational X) (l : 0 ≤ Λ) (h : ∀ i, 𝓕.deg X i < d) : ∀ᶠ n in 𝓕.𝒰, Low (𝓕.term n) (𝓕.unit n) Λ d (X n) := by
  filter_upwards [x.over, eventually_all.2 fun i => x.over.eventually_tilt_le l ((x.over.tilt_le_of_nat (x.tilt_le i) l).trans_lt (h i))] with n using .mk

theorem rational_of_low {ε c : I → ℝ} (p : ∀ n, 0 < ε n) (t : Tendsto ε 𝓕.𝒰 (𝓝 0)) (s : Tendsto c 𝓕.𝒰 (𝓝 d))
    (h : ∀ᶠ n in 𝓕.𝒰, Low (𝓕.term n) (𝓕.unit n) (ε n)⁻¹ (c n) (X n)) : 𝓕.Rational X ∧ ∀ i, 𝓕.deg X i ≤ d := by
  have o : 𝓕.Over X := h.mono fun _ h => h.over
  refine o.rational (a := fun _ => d) fun i Λ => le_of_tendsto_of_tendsto (o.tendsto_tilt i Λ.cast_nonneg) s ?_
  filter_upwards [h, (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall p⟩)).eventually_ge_atTop (Λ : ℝ)] with n h l
  exact (div_le_iff₀ (𝓕.unit_pos n)).2 ((h.mono (𝓕.unit_pos n).le Λ.cast_nonneg l le_rfl).tilt i)

variable [∀ n, Complete (Ω n)]

theorem exists_cut (roots : Growth.HasRoots 𝓕 L a) (θ0 : 0 < θ) : ∃ (T U V Z b j τ : _) (r : ℕ), (𝓕.Box T fun _ => θ) ∧ 𝓕.Rational U ∧ (∀ i, 𝓕.deg U i ≤ θ) ∧
    𝓕.Even V b ∧ 𝓕.Over Z ∧ V ^ r * U = L * Z ∧ 𝓕.Timed V j τ ∧ r < τ ∧ τ / (τ - r) ^ 2 ≤ θ ∧ 𝓕.HasCut V j ((1 - θ) * exp (-τ)) (T * L) := by
  obtain ⟨α, α0, le⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (a i))).exists
  have small (c : ℝ) := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const θ0
  obtain ⟨s, s0, h₁, h₂, h₃⟩ := ((eventually_gt_atTop 0).and <| (small α).and <| (small (cutConst (Fintype.card (Fin 2)) * (α / θ) ^ 2)).and (small 1)).exists
  obtain ⟨r, sum⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_right s0 (show 2 ≤ 3 by simp))
  obtain ⟨V, E, v, e, rfl⟩ := roots (s ^ 3) (by positivity)
  obtain ⟨Z, z, thin⟩ := exists_thin 𝓕
  have w := v.mul z
  obtain ⟨j, time⟩ := exists_timed w.over (thin V) (s ^ 3).cast_nonneg
  obtain ⟨T, κ, t, o⟩ := exists_isPad (a := fun _ => θ) w.over.pow fun _ => θ0
  have cube := Nat.le_self_pow three_ne_zero s
  have c := (t.hasCut (α := α / (s ^ 3 : ℕ)) time w (fun r => (o r).1)
    (fun i => by simp only [Pi.smul_apply, add_zero, smul_eq_mul, inv_mul_eq_div]; gcongr; exact le i) (le_trans (by gcongr) h₁)).mul_right e.over
  have t := t.box.mul ((z.pow (s ^ 3)).box (i := 0) (by simp))
  rw [smul_zero, add_zero] at t
  have u := (v.pow (s ^ 2)).mul e
  refine ⟨_, _, _, _, _, j, _, r, t, u.rational, fun i => ?_, w, z.over.pow r,
    by rw [sum, pow_add, mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc], time, by rw [Nat.cast_lt, sum]; simp [s0], ?_, ?_⟩
  · grw [← h₁, ← le i]
    exact le_of_eq (by simp [u.deg_eq]; field_simp)
  · rw [show ((s ^ 3 : ℕ) - r : ℝ) = s ^ 2 by simp [sum]]
    exact le_trans (le_of_eq (by push_cast; field_simp)) h₃
  rw [Nat.floor_natCast, mul_pow, mul_comm (V ^ _), ← mul_assoc, mul_assoc _ (V ^ _)] at c
  refine c.mono ?_
  gcongr
  exact le_trans (le_of_eq (by field_simp)) ((div_le_div_of_nonneg_left (mul_nonneg (cutConst_nonneg _) (sq_nonneg _)) (by positivity) (Nat.cast_le.2 cube)).trans h₂)

theorem exists_bounded_rational_spanning (v : 𝓕.Even V a) (θ0 : 0 < θ) (e : 0 < ε) : ∃ O c, 𝓕.Rational O ∧ (∀ i, 𝓕.deg O i ≤ 2 * θ) ∧ ∀ᶠ n in 𝓕.𝒰, letI B := (V n).fill (𝓕.const n)
    ∃ W : Sys (Ω n), W.IsSub (𝓕.const n) B ∧ (1 - 4 * ε) * B.rank ≤ W.rank ∧ W.size ≤ 4 * c * B.rank ∧ Spans (𝓕.const n) (4 * ε) (O n * W) (O n * B) := by
  obtain ⟨T, κ, t, o⟩ := exists_isPad (a := fun _ => θ) (fun _ : Unit => v.over) fun _ => θ0
  have x := t.box.even.mul v
  have p := Finset.prod_nonneg (s := .univ) fun i _ => x.nonneg i
  have few {Λ} (l : 0 ≤ Λ) := ((hullIn_mono x.over t.unit_pos l (le_max_left ..)).trans_eq ((o ()).1.even t.unit_pos x (le_max_right ..))).trans (hullIn_le x.over t.unit_pos p)
  have v0 := Finset.prod_pos (s := .univ) fun i _ => t.pos i
  have full := t.full
  have r := t.box.even.rational
  generalize ∏ _ : Fin 2, θ = μ at v0 full
  obtain ⟨c, c0, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const v0).eventually_gt_atTop (∏ i, ((fun _ => θ : Fin 2 → ℝ) + a) i))).exists
  have flat := Stable.eventually_le_hull (c := 3 / 4 * μ) r.over t.unit_pos v0.le (by linarith)
  obtain ⟨O, h⟩ := skolem.1 <| (r.over.and <| v.over.and <| flat.and <|
    Stable.eventually_hull_le (Λ := c / ε * μ) x.over t.unit_pos (by positivity) ((few (by positivity)).trans_lt lt)).mono fun n h =>
      exists_spans (𝓕.term n).rich h.1 (Cut.over_fill (𝓕.term n).rich (𝓕.term n).le h.2.1) (mul_pos v0 (t.unit_pos n)) c0 e (by simpa only [mul_assoc] using h.2.2.1) (by
        have := t.unit_pos n
        rw [← pow_one (Sys.fill ..), Cut.hull_fill (𝓕.term n).rich h.2.1.source h.1.source _ (by positivity)]; simpa [mul_assoc] using h.2.2.2)
  obtain ⟨o, deg⟩ := r.of_share one_half_pos (h.mono fun _ h => h.1)
  exact ⟨O, c, o, fun i => (deg i).trans (by simp [t.box.even.deg_eq, mul_comm]), h.mono fun _ h => h.2⟩

theorem exists_terms {τ : ℝ} {r : ℕ} (l : r < τ) (h : τ / (τ - r) ^ 2 < θ) : ∃ s : Finset ℕ, (∀ i ∈ s, r ≤ i) ∧ (1 - θ) * exp τ < ∑ i ∈ s, τ ^ i / i.factorial := by
  have := r.cast_nonneg.trans l.le; have d := sub_pos.2 l
  obtain ⟨N, lt⟩ := ((Cut.hasSum_poly τ 1 0 (-1 / (τ - r) ^ 2) 0).tendsto_sum_nat.eventually_const_lt (u := (1 - θ) * exp τ) (by linear_combination exp τ * h)).exists
  refine ⟨{i ∈ range N | r ≤ i}, by simp, lt.trans_le ?_⟩
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  split_ifs with o
  · exact mul_le_of_le_one_right (by positivity) (by linear_combination div_nonneg (sq_nonneg (i - τ)) (sq_nonneg (τ - r)))
  have : 1 ≤ (τ - i) ^ 2 / (τ - r) ^ 2 := (one_le_div (by positivity)).2 (by gcongr; omega)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linear_combination this)

theorem near {f g : ℝ → ℝ} (h : f 0 < g 0) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : ∀ᶠ t in 𝓝[>] 0, f t < g t :=
  (a.continuousAt.eventually_lt b.continuousAt h).filter_mono nhdsWithin_le_nhds

set_option maxHeartbeats 800000 in
theorem exists_solutionsNearlyGenerate (roots : Growth.HasRoots 𝓕 L a) (e0 : 0 < ε) (e1 : ε ≤ 1) : ∃ σ > 0, ∃ η > 0, ∃ Λ ≥ ε⁻¹, ∃ T T', (𝓕.Box T fun _ => ε / 16) ∧ 𝓕.Rational T' ∧
    (∀ i, 𝓕.deg T' i < ε) ∧ ∀ e > 0, ∀ᶠ n in 𝓕.𝒰, ∃ K, 𝓕.field n K ∧ rk K < 1 ∧ HasSol (𝓕.const n) K (σ + η) e (T n * L n) ∧
      ∀ {Ω' : Lin} [Tensor Ω'] [Complete Ω'] {V : Variety Ω' _} {φ}, Keeps (𝓕.term n) V φ → SolutionsNearlyGenerate V (𝓕.unit n) ε σ η Λ (φ K) (φ.sysMap (L n)) (φ.sysMap (T' n)) := by
  obtain ⟨θ, θ0, hθ⟩ : ∃ θ > 0, ε / 16 = θ := ⟨_, by positivity, rfl⟩
  obtain ⟨T, U, V, Z, b, j, τ, r, t, u, du, v, z, eq, time, lt, var, s₁, G, le, cut⟩ := exists_cut roots θ0
  obtain ⟨s, ge, sum⟩ := exists_terms (θ := 2 * θ) lt (by linarith)
  have x0 := exp_pos (-τ)
  have pos : 0 < 1 - 2 * θ := by linarith
  obtain ⟨σ, σ0, hσ⟩ : ∃ σ > 0, σ = (1 - 2 * θ) * exp (-τ) := ⟨_, mul_pos pos x0, rfl⟩
  replace sum : 1 - 4 * θ < σ * ∑ i ∈ s, τ ^ i / i.factorial := lt_of_le_of_lt (by rw [hσ, exp_neg]; field_simp; linarith only [sq_nonneg θ]) (mul_lt_mul_of_pos_left sum σ0)
  obtain ⟨δ, δ0 : 0 < δ, δ1, δ2, sum⟩ := (eventually_mem_nhdsWithin.and <| (near (f := fun _ => 0) (g := (1 - 4 * ·)) (by simp)).and <|
    (near (f := fun δ => r * (4 * δ + 0)) (g := fun _ => θ) (by simpa)).and <|
    near (f := fun _ => 1 - 4 * θ) (g := fun δ => σ * ∑ i ∈ s, τ ^ i / i.factorial * (1 - 4 * δ) ^ i) (by simpa)).exists
  obtain ⟨O, c, o, dO, host⟩ := exists_bounded_rational_spanning (θ := θ / (r + 1)) v (by positivity) δ0
  obtain ⟨D, dV⟩ := (eventually_all.2 fun i => eventually_gt_atTop (𝓕.deg V i)).exists
  have large := tendsto_natCast_atTop_atTop.atTop_mul_const σ0
  obtain ⟨m, m₁, m₂⟩ := ((large.eventually_ge_atTop 6).and (large.eventually_gt_atTop (6 * (τ * D)))).exists
  obtain ⟨η, η0 : 0 < η, η₁, η₂, η₃, η₄⟩ := (eventually_mem_nhdsWithin.and <| (near (f := (σ + ·)) (g := fun _ => s₁) (by linarith [mul_pos θ0 x0])).and <|
    (near (f := (exp (-τ) + 2 * ·)) (g := fun _ => (1 + ε) * σ) (by rw [hσ, mul_zero, add_zero, ← mul_assoc]; exact lt_mul_of_one_lt_left x0 (by nlinarith only [hθ, e1, θ0]))).and <|
    (near (f := (4 * (2 ^ m * ε⁻¹) * ·)) (g := fun _ => σ) (by simpa)).and <| near (f := fun η => exp (8 * c * τ) * (η + η)) (g := fun _ => θ) (by simpa)).exists
  refine ⟨σ, σ0, η, η0, 2 ^ m * ε⁻¹, le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two), T, O ^ r * U, hθ ▸ t, (o.pow r).mul u, fun i => ?_, fun e p => ?_⟩
  · have : r * (θ / (r + 1)) ≤ θ := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    rw [deg_mul (o.pow r) u, deg_pow o]
    linarith [mul_le_mul_of_nonneg_left (dO i) r.cast_nonneg, du i]
  have grow := Cut.tendsto_pow (ε := fun n => 8 * c * (V n).rank) (j := j) (τ := 8 * c * τ) (by simpa using time.thin.const_mul (8 * c))
    ((time.time.const_mul (8 * c)).congr fun n => by ring)
  filter_upwards [cut.cut e p, cut.share.eventually_const_le η₁, cut.over, time.tendsto_pow.eventually_lt_const (u := 1) (by simpa using r.cast_nonneg.trans_lt lt),
    (time.tendsto_pow.add_const _).eventually_le_const η₂, (grow.mul_const _).eventually_le_const η₄, ((time.time.mul_const D).const_mul 6).eventually_le_const m₂,
    ((tendsto_finsetSum s fun i _ => (Cut.tendsto_choose time.thin time.time i).mul_const _).const_mul σ).eventually_const_le sum, host,
    eventually_low (Λ := 2 ^ m * ε⁻¹) v.rational (by positivity) dV, o.over, u.over, z, roots.even.over] with n cut share tl one rank grow deg sum host v o u z l
  have rich := (𝓕.term n).rich
  have u0 := 𝓕.unit_pos n
  obtain ⟨J, C, N, A, blades, cut, e₁, e₂⟩ := cut
  obtain ⟨W, sub, w₁, w₂, span⟩ := host
  have power := isPower_of_knife blades univ
  rw [card_fin] at power
  have b := Cut.over_fill rich (𝓕.term n).le v.over
  have incl := Cut.incl_fill rich v.over.source
  replace v : Low (𝓕.term n) (𝓕.unit n) (2 ^ m * ε⁻¹) D ((V n).fill (𝓕.const n)) ∧ _ := ⟨⟨b, fun i => (tilt_fill_le rich _ v.over (by positivity)).trans (v.tilt i)⟩, v.over⟩
  rw [← Cut.rank_fill rich v.2.source] at one rank grow deg sum
  have f := (power.tilt_le ((𝓕.term n).height 0) b.kernel le_rfl).1
  refine ⟨_, f, power.rk_eq ▸ one, ⟨_, ⟨C, N, A, Cut.indep_inf fun l _ => cut.source l, Cut.indep_inf fun l _ => cut.kernel l, cut.const, cut.le, cut.excess_le_of_isCut, e₁, e₂⟩,
    (le_div_iff₀ tl.pos).1 share⟩, fun {Ω' _ _ V' φ} h => ?_⟩
  generalize (V n).fill _ = B at *
  have b0 := b.pos
  refine solutionsNearlyGenerate_of_covers (h.field f) u0 e0 e1 σ0 η0.le (by rwa [φ.rk_eq, power.rk_eq]) m₁ η₃.le (fun i => ?_) fun R Y y sol x share => ?_
  · have l : 0 ≤ 2 ^ m * ε⁻¹ * 𝓕.unit n := by positivity
    grw [((power.map φ).tilt_le (V'.height i) (h.over b).kernel l).2, SitedFieldEmbedding.rank_sysMap, (v.1.map h l).tilt i, ← deg]
    apply le_of_eq; ring
  have w0 := (mul_pos δ1 b0).trans_le w₁
  have w := h.over (sub.over b w0)
  have first := (power.map φ).covers (θ := 4 * θ) sol V'.rich (isSub_map h.const sub) w.pos y (by positivity) σ0 (by positivity) share ge (sum.trans (by
    gcongr σ * ∑ i ∈ s, ?_; grw [SitedFieldEmbedding.rank_sysMap, ← w₁, mul_pow]; apply le_of_eq; ring))
  replace o := h.over o; replace u := h.over u; replace b := h.over b; replace v := h.over v.2
  replace span := span.map h.const
  rw [map_mul, map_mul, mul_comm _ (φ.sysMap B)] at span
  have root := ((span.covers (o.mul w).pos).trans (((Sys.covers_mul V'.rich b o).trans ((incl_map h.const incl).covers V'.rich v b)).mono (δ := 0) (by simp))).pow (o.mul w) v r
  replace root := root.mul_right u
  rw [← map_pow, ← map_mul _ (V n ^ r), show V n ^ r * U n = L n * Z n from congrFun eq n, map_mul] at root
  replace root := (root.trans (Sys.covers_mul V'.rich (h.over l) (h.over z))).mul_left x
  replace first := first.mul_right ((o.pow r).mul u)
  rw [show R * φ.sysMap W ^ r * (φ.sysMap (O n) ^ r * φ.sysMap (U n)) = R * ((φ.sysMap (O n) * φ.sysMap W) ^ r * φ.sysMap (U n)) by rw [mul_pow]; ac_rfl] at first
  simp only [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow]
  refine (first.trans root).mono ?_
  have := W.rank_nonneg.trans W.rank_le_size
  grw [SitedFieldEmbedding.size_sysMap, show 2 * W.size ≤ 8 * c * B.rank by linarith only [w₂]]
  linarith only [grow, δ2, hθ, θ0]

end RankTwoForms.Same.Cuts
