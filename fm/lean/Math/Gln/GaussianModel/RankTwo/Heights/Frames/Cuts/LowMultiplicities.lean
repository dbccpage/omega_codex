import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.FlatProducts

noncomputable section
namespace RankTwoForms.Heights.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set Varieties

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E) {H A ε η σ y z Λ : ℝ}

def Absorbs (ε κ : ℝ) (X : Sys (Fun E)) : Prop := ∃ (V : _) (t : Fin 2 → ℝ), (∀ i, 0 < t i) ∧ Height.IsBox (surface S j).height V t ε ε ∧
  (X * ∏ i, V i).hull (surface S j).const (2 * (κ * ∏ i, t i)) ≤ (X * ∏ i, V i).hull (surface S j).const (κ * ∏ i, t i) + ε * (κ * ∏ i, t i)

def IsCutOf (δ H A : ℝ) (c : Fin 2 → ℝ) (C X : Sys (Fun E)) : Prop := ∃ (a i V : _) (n : ℕ), Under S j δ a X ∧ Plain δ δ (Pi.single i A) V ∧
  n * (prod S j V).rank ≤ 1 ∧ Sys.IsCut (surface S j).const (prod S j V) n δ C X ∧
  ∀ k, a k ≤ H ∧ c k ∈ Icc 0 H ∧ a k - n * (prod S j V).rank * (Pi.single i A : _ → ℝ) k ≤ c k

variable {S j} in
theorem rational_of_cuts {δ : ℕ → ℝ} {c : ℕ → _} {C X : ℕ → _} (A0 : 0 < A) (s0 : 0 < σ) (t : Tendsto δ far (𝓝 0))
    (h : ∀ n, IsCutOf S j (δ n) H A (c n) (C n) (X n)) (share : ∀ n, σ * (X n).rank ≤ (C n).rank) :
    (surface S j).family.Rational C ∧ ∃ d : Fin 2 → ℝ, ∀ k, Tendsto (c · k) far (𝓝 (d k)) ∧ (surface S j).family.deg C k ≤ d k := by
  choose a i V m u v time cut le using h
  choose b _ ta using fun k => exists_limit (.of_forall fun n => ⟨(u n).nonneg k, (le n k).1⟩)
  choose d _ tc using fun k => exists_limit (.of_forall fun n => (le n k).2.1)
  choose B _ tv using fun k => exists_limit (f := fun n => (Pi.single (i n) A : _ → ℝ) k) (a := 0) (b := A) (.of_forall fun n => by
    by_cases e : k = i n <;> simp [e, A0.le])
  obtain ⟨τ, -, tt⟩ := exists_limit (.of_forall fun n => ⟨mul_nonneg (m n).cast_nonneg (Sys.rank_nonneg _), time n⟩)
  obtain ⟨s, ⟨l, -⟩, ts⟩ := exists_limit (.of_forall fun n => ⟨(le_div_iff₀ (u n).over.pos).2 (share n), div_le_one_of_le₀ (cut n).isSub.rank_le (u n).over.pos.le⟩)
  have v := even_exact (S := S) (j := j) t t tv v
  have tm : (surface S j).family.Timed _ m τ := ⟨v.over, v.thin fun e => A0.ne' <| by
    simpa [e] using tendsto_nhds_unique (tendsto_const_nhds (x := A)) ((tendsto_finsetSum .univ fun k _ => tv k).congr fun _ => by simp), tt⟩
  have k : (surface S j).family.IsCut _ m s C X := ⟨.of_forall fun n => (u n).over, fun _ e => (t.eventually_le_const e).mono fun n l => (cut n).mono l, ts⟩
  obtain ⟨Y, e, y, i, eb⟩ := even_under t ta u
  obtain ⟨D, k', i⟩ := k.incl tm i y.over
  have p := s0.trans_le l
  have r := k'.rational p y.rational
  refine ⟨(i p).rational (k.over_left p) r, d, fun l => ⟨tc l, ?_⟩⟩
  linarith [(i p).deg_le (k.over_left p) r l, k'.deg_le tm p y v l, eb l, le_of_tendsto_of_tendsto' ((ta l).sub (tt.mul (tv l))) (tc l) fun n => (le n l).2.2]

theorem eventually_rank_le (H) (A0 : 0 < A) (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ c C X κ, IsCutOf S j δ H A c C X → Absorbs S j δ κ X → 0 < κ →
    C.raw (surface S j).const ((c 0 * c 1 + ε) * κ) = (c 0 * c 1 + ε) * κ * C.rank → C.rank ≤ ε * X.rank := by
  refine of_seq fun δ _ t h => ?_
  push Not at h
  choose c C X κ h ab p full share using h
  obtain ⟨r, d, k⟩ := rational_of_cuts A0 e t h fun n => (share n).le
  have ab : (surface S j).family.Absorbed X κ := fun ε e => (t.eventually_le_const e).mono fun n l => by
    obtain ⟨V, t, q, v, h⟩ := ab n
    exact ⟨V, t, q, by simpa [Variety.family] using v.mono l l, h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right l (mul_pos (p n) (Finset.prod_pos fun i _ => q i)).le))⟩
  choose a i V m u v time cut le using h
  have tl := (((k 0).1.mul (k 1).1).add_const ε).congr fun n => (mul_div_cancel_right₀ _ (p n).ne').symm
  have := (ab.sub p (.of_forall fun n => (u n).over) e (.of_forall fun n => ⟨(cut n).isSub, (share n).le⟩)).castelnuovo p r <|
    tendsto_nhds_unique (tendsto_hullIn_of_tendsto r.over p (.of_forall fun n => mul_nonneg (add_nonneg (mul_nonneg (le n 0).2.1.1 (le n 1).2.1.1) e.le) (p n).le) tl)
      (tl.congr' (r.over.mono fun n o => congrArg (· / κ n) ((eq_div_iff o.pos.ne').2 (full n).symm)))
  rw [Fin.prod_univ_two] at this
  linarith [mul_le_mul (k 0).2 (k 1).2 (deg_nonneg ..) ((deg_nonneg ..).trans (k 0).2)]

variable {S j} in
theorem le_hull {X : ℕ → Sys (Fun E)} {y L f : ℕ → ℝ} {c} (x : (surface S j).family.Over X) (p : ∀ n, 0 < y n) (l : ∀ n, 0 ≤ L n) (ty : Tendsto y far (𝓝 0))
    (tl : Tendsto L far (𝓝 Λ)) (tf : Tendsto f far (𝓝 c)) (h : ∀ n, f n ≤ (surface S j).hull (X n) (fun _ => y n) (L n)) : c ≤ (surface S j).family.hull X Λ := by
  have : Nonempty {a : Fin 2 → ℝ // ∀ i, 0 < a i} := ⟨1, by simp⟩
  refine le_ciInf fun ⟨a, q⟩ => Degree.le_of_small (fun ε => (surface S j).family.hullAt X a Λ + ε * Λ) fun ε e => ?_
  obtain ⟨v, v0, mono⟩ := Bases.hull_le_hull (surface S j) e
  refine le_of_tendsto_of_tendsto tf ((tendsto_hull x q l tl).add (tl.const_mul ε)) ?_
  filter_upwards [x, eventually_all.2 fun i => ty.eventually_le_const (mul_pos v0 (q i))] with n x k
  exact (h n).trans (mono x (fun i => ⟨p n, k i⟩) (l n))

theorem eventually_hull_le {p q : ℝ} (H M) (A0 : 0 < A) (e : 0 < ε) (p0 : 0 ≤ p) (q0 : 0 ≤ q) : ∀ᶠ δ in 𝓝[>] 0, ∀ (c : Fin 2 → _) (C X : Fin 2 → _) (b Z), ∀ y ∈ Ioc 0 δ, ∀ μ ∈ Icc ε M,
    (∀ i, IsCutOf S j δ H A (c i) (C i) (X i) ∧ 2⁻¹ * (X i).rank ≤ (C i).rank) → Degrees S j b Z → (∀ k, b k ≤ H) →
    (b 0 + (c 0 0 + c 1 0)) * (b 1 + (c 0 1 + c 1 1)) ≤ μ → μ - p ^ 2 ≤ (surface S j).hull (Z * (C 0 * C 1)) (fun _ => y) μ →
    (surface S j).hull (Z * (C 0 * C 1)) (fun _ => y) (q ^ 2) ≤ μ + p * q + ε := by
  refine of_seq fun δ _ t h => ?_
  push Not at h
  choose c C X b Z y hy μ hm h z hb le full bad using h
  choose r d k using fun i => rational_of_cuts A0 (by simp) t (fun n => (h n i).1) fun n => (h n i).2
  choose a _ tb using fun k => exists_limit (.of_forall fun n => ⟨(z n).nonneg k, hb n k⟩)
  obtain ⟨m, ⟨m0, -⟩, tm⟩ := exists_limit (.of_forall hm)
  have ⟨z, dz⟩ := rational_of_degrees z tb
  have x := z.mul ((r 0).mul (r 1))
  have ty := squeeze_zero (fun n => (hy n).1.le) (fun n => (hy n).2) t
  have u (i) : (surface S j).family.deg (Z * ((C · 0) * (C · 1))) i ≤ a i + (d 0 i + d 1 i) := by
    rw [deg_mul z ((r 0).mul (r 1)), deg_mul (r 0) (r 1)]; linarith [dz i, (k 0 i).2, (k 1 i).2]
  have v (i) := (tb i).add ((k 0 i).1.add (k 1 i).1)
  replace bad := le_hull x.over (hy · |>.1) (fun _ => sq_nonneg q) ty tendsto_const_nhds ((tm.add_const _).add_const _) (bad · |>.le)
  replace full := le_hull x.over (hy · |>.1) (fun n => e.le.trans (hm n).1) ty tm (tm.sub_const _) full
  obtain ⟨r, r0, rfl⟩ : ∃ r > 0, r ^ 2 = m := ⟨_, Real.sqrt_pos.2 (e.trans_le m0), Real.sq_sqrt (e.le.trans m0)⟩
  obtain l | l := le_total q r
  · linarith [price_hull_le_parameter₂ x.over (sq_nonneg q), pow_le_pow_left₀ q0 l 2, mul_nonneg p0 q0]
  have b := x.hull_add_hull_le r0 l ((mul_le_mul (u 0) (u 1) (deg_nonneg ..) ((deg_nonneg ..).trans (u 0))).trans (le_of_tendsto_of_tendsto' ((v 0).mul (v 1)) tm le))
  have : r ^ 2 - p * r ≤ _ := le_trans (le_max_iff.2 ((le_total p r).imp (fun h => by nlinarith only [h, p0]) fun h => by nlinarith only [h, r0]))
    (max_le full (hull_nonneg x.over (sq_nonneg r)))
  linarith [mul_le_mul_of_nonneg_left this q0, mul_le_mul_of_nonneg_left bad r0.le, mul_pos r0 e]

theorem eventually_even_plain (a : Fin 2 → ℝ) (i) (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ s, Plain δ δ a s → ((surface S j).height i).Even (prod S j s) (a i) ε ε := by
  refine of_seq fun δ _ t h => ?_
  push Not at h
  choose s h bad using h
  obtain ⟨n, k⟩ := ((even_exact (S := S) (j := j) t t (fun i => tendsto_const_nhds (x := a i)) h).even i ε e).exists
  exact bad n (by simpa [Variety.family] using k)

theorem exists_exact {δ} {a : Fin 2 → ℝ} (d : 0 < δ) (p : 0 ≤ a) : ∃ s, Plain δ δ a s := by
  have : 0 ≤ a 0 := p 0; have : 0 ≤ a 1 := p 1
  have h : 0 < a 0 + a 1 + 1 := by positivity
  obtain ⟨L, o, k⟩ := exists_plain (div_pos d h)
  obtain ⟨s, k, -⟩ := k _ h δ d a (Fin.forall_fin_two.2 ⟨⟨p 0, by linarith⟩, p 1, by linarith⟩)
  exact ⟨s, k.mono (by simpa [h.ne'] using div_le_self d.le o)⟩

variable {S j} in
theorem _root_.RankTwoForms.Heights.Degrees.absorbs {X} (x : Degrees S j (fun _ => H) X) (y0 : 0 < y) (z0 : 0 < z) (z1 : z ≤ 1) (e : 19 * z ≤ ε) :
    ∃ t, ∀ O κ, (surface S j).IsBaseAt t y z z O κ → Absorbs S j ε κ (O * X) := by
  have h0 : 0 ≤ H := x.nonneg 0
  obtain ⟨t, t0, big⟩ : ∃ t > 0, z * t = H + 2 := ⟨(H + 2) / z, by positivity, by field_simp⟩
  obtain ⟨d, flat, d0, d1⟩ := (((plainFlat S j).exact t (z * t ^ 2) (by positivity) y y0).and (small one_pos)).exists
  obtain ⟨δ, even, p, q⟩ := ((eventually_all.2 fun i => eventually_all.2 fun k => eventually_even_plain S j (ε := ε) (Pi.single i t) k (by linarith)).and
    (small (half_pos d0))).exists
  choose V v using fun i => exists_exact (a := Pi.single i t) p (Pi.single_nonneg.2 t0.le)
  have w : Plain d d (fun _ => t) (V 0 + V 1) := (((v 0).add (v 1)).mono le_rfl (by linarith)).near fun k => by fin_cases k <;> simp <;> linarith
  refine ⟨{X * prod S j (V 0 + V 1)}, fun O κ h => ⟨fun i => prod S j (V i), fun _ => t, fun _ => t0,
    ⟨fun _ => over_prod .., fun i => by simpa using even i i _ (v i), fun {i k} n => by simpa [n] using even i k _ (v i)⟩, ?_⟩⟩
  simp only [Fin.prod_univ_two, ← prod_add, mul_assoc O]
  have k0 := h.pos
  have low : (1 - 2 * z) * (t * t) * κ ≤ (O * (X * prod S j (V 0 + V 1))).hull (surface S j).const (t * t * κ) := by
    grw [mul_comm X, ← mul_assoc O, ← Sys.hull_le_mul (surface S j).rich (h.over.mul (over_prod ..)).source x.over (by positivity), ← le_div_iff₀ k0]
    linarith [(flat _ _ (by simp [t0.le]) w).trans (h.lower (over_prod ..) (fun _ => ⟨y0, le_rfl⟩) (by positivity))]
  have := h.isUpperBaseAt_of_isBaseAt.hull (μ := (1 + 3 * z) * (t * t)) (η := 5 * z) (Λ := 2 * (t * t)) (Finset.mem_singleton_self _) (x.mul w.degrees)
    (by grw [show H + (t + d) + z ≤ t + z * t by linarith]; nlinarith [show 0 ≤ z * t ^ 2 by positivity])
    (le_trans (by linarith [show 0 ≤ z ^ 2 * t ^ 2 * κ by positivity]) (low.trans (Sys.hull_mono (by positivity) (by linarith [show 0 ≤ z * t ^ 2 * κ by positivity])))) (by positivity)
  rw [mul_comm κ, ← mul_assoc 2]
  linear_combination this + low + t * t * κ * e

end RankTwoForms.Heights.Cuts
