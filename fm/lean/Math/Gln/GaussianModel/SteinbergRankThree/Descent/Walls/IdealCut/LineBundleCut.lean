import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.Trace

namespace SteinbergRankThree.Descent.Walls.Cut
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Roofs RankTwoForms RankTwoForms.Descent Filter Topology Real

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)] {𝓕 : Varieties Ω (Fin 2)}
  {𝓔 : Varieties Ω' (Fin 2)} {X Y Z W V R D L T E : ∀ n, Sys (Ω n)} {j : I → ℕ} {κ : I → ℝ} {v ω s σ τ c d u η θ Λ : ℝ} {a : Fin 2 → ℝ}

theorem eventually_traces (cut : 𝓕.IsCut V j σ D R) (t : 𝓕.Timed V j τ) (s : 0 < σ) (i : 𝓕.Incl Y R) (i' : 𝓕.Incl L D) (y : 𝓕.Over Y) (x : 𝓕.Over L)
    (p : ∀ n, 0 < κ n) (c0 : 0 ≤ c) (u0 : 0 ≤ u) (few : ∀ᶠ Λ in atTop, 𝓕.hullIn R κ Λ ≤ v) (lt : v - 𝓕.hullIn Y κ c < u * σ / 4) (e : 0 < η) :
    ∀ᶠ n in 𝓕.𝒰, Traces (𝓕.const n) (V n) (j n) η (u * κ n) (σ / 2 / 16) (Y n) (L n) := by
  have : ∀ᶠ ε in 𝓝 0, 24 * ε < σ / 2 ∧ 24 * ε < η * (σ / 2) ∧ 2 * ε * (1 + 2 * τ) < η ∧ v - 𝓕.hullIn Y κ c < u * σ / 4 - 4 * c * ε := by
    simp only [eventually_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [lt, e, s])
  obtain ⟨ε, e, e1, e2, e3, lt⟩ := this.exists_gt
  obtain ⟨Λ, few, l, big⟩ := (few.and ((eventually_gt_atTop 0).and (eventually_gt_atTop (v / ε)))).exists
  have h := tendsto_hullIn cut.over p l.le
  filter_upwards [cut.cut ε e, i ε e, i' ε e, y, x, cut.over, t.over, cut.half s, h.eventually_le_const (few.trans_lt ((div_lt_iff₀' e).1 big)),
    (((t.time.const_mul _).const_add _).const_mul _).eventually_le_const e3,
    (h.sub (tendsto_hullIn y p c0)).eventually_le_const ((sub_le_sub_right few _).trans_lt lt)] with n cut i i' y x r v half few e3 le
  rw [← sub_div] at le
  rw [div_le_iff₀ (p n)] at few le
  exact traces_of_incl (𝓕.term n).rich cut i i' y.source x.source r v.source (mul_nonneg c0 (p n).le) (mul_pos l (p n)) e (mul_nonneg u0 (p n).le)
    (by linarith) half.2 e1.le e2.le e3 (by linarith)

theorem smul_cls_le (x : 𝓕.Rational X) (h : ∀ᶠ n in 𝓕.𝒰, (E n).IsSub (𝓕.const n) (X n)) (t : Tendsto (fun n => (E n).rank / (X n).rank) 𝓕.𝒰 (𝓝 σ)) :
    σ • 𝓕.cls E ≤ 𝓕.cls X := by
  have one := le_of_tendsto t (h.mono fun n h => div_le_one_of_le₀ h.rank_le (X n).rank_nonneg)
  obtain ⟨N, A, rfl⟩ : ∃ N A : ∀ n, (Ω n).Sub Unit, X = fun n => sys (N n) (A n) := ⟨_, _, funext fun n => (X n).sys_source.symm⟩
  obtain ⟨C, h⟩ := skolem.1 (h.mono fun _ => Sys.isSub_sys_iff.1)
  rw [← cls_congr (h.mono fun _ h => h.2.2)]
  exact (le_add_of_nonneg_right ((Nef.cls _).smul (sub_nonneg.2 one)).nonneg).trans
    (cls_pieces x (h.mono fun _ h => ⟨h.1, h.2.1⟩) (t.congr' (h.mono fun _ h => by simp [← h.2.2])))

theorem exists_cut_of_traces (h : ∀ η > 0, ∀ᶠ n in 𝓕.𝒰, Traces (𝓕.const n) (V n) (j n) η (u * κ n) s (Y n) (T n * L n)) (t : 𝓕.IsPad T κ a)
    (y : 𝓕.Rational Y) (x : 𝓕.Rational L) (s0 : 0 < s) (l : 0 < Λ) (full : Λ ≤ 𝓕.hull L Λ) (small : 2 * u < Λ) :
    ∃ (Q : ∀ n, (Ω n).Sub Unit) (σ C ξ : _), (∀ᶠ n in 𝓕.𝒰, 𝓕.const n (Q n) ∧ Q n ≠ ⊥) ∧ 𝓕.IsCut V j σ C (Y * fun n => sys (Q n) ⊥) ∧ s ≤ σ ∧
      Nef ξ ∧ ξ ≤ 𝓕.cls C ∧ ξ ≤ 𝓕.cls T + 𝓕.cls L ∧ Λ - 2 * u ≤ 𝓕.vol ξ := by
  obtain ⟨η, -, e, h⟩ := exists_slow_pos h
  obtain ⟨Q, h⟩ := skolem.1 h
  obtain ⟨P, h⟩ := skolem.1 h
  obtain ⟨E, h⟩ := skolem.1 h
  simp only [exists_and_left] at h
  obtain ⟨const, h⟩ := eventually_and.1 h
  have q := (even_of_const (const.mono fun _ h => Sys.over_const h.1 h.2)).rational
  have p := even_of_const (h.mono fun _ h => Sys.over_const h.1.1 h.1.2)
  have r := (t.box.even.rational.mul x).mul p.rational
  have sub : ∀ᶠ n in 𝓕.𝒰, (E n).IsSub (𝓕.const n) (T n * L n * sys (P n) ⊥) := h.mono fun _ h => h.2.1.1
  obtain ⟨ρ, share⟩ : ∃ ρ, Tendsto (fun n => (E n).rank / (T n * L n * sys (P n) ⊥).rank) 𝓕.𝒰 (𝓝 ρ) := ⟨_, 𝓕.tendsto_lim (a := 0) (b := 1)
    (sub.mono fun n h => ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ h.rank_le (Sys.rank_nonneg _)⟩)⟩
  have o := x.over.mul p.over
  replace full := full.trans ((covers_mul x.over p.over).hull_le o x.over l.le)
  have many := full.trans (t.hull_le_sub (K := E) (c := u) (σ := ρ) o l.le (h.mono fun _ h => by simpa only [Pi.mul_apply, mul_assoc] using h.2.1)
    (by simpa only [Pi.mul_apply, mul_assoc] using share))
  have half : 1 / 2 < ρ := by
    suffices Λ ≤ u + Λ * ρ by nlinarith only [this, l, small]
    refine (full.trans (t.hull_le o l.le)).trans (mul_assoc T L _ ▸ le_of_tendsto_of_tendsto (tendsto_hullIn r.over t.unit_pos l.le) ((share.const_mul Λ).const_add u) ?_)
    filter_upwards [h, r.over] with n ⟨_, ⟨sub, few⟩, _⟩ ⟨_, _, pos⟩
    have z := t.unit_pos n
    simp only [Pi.mul_apply] at pos ⊢
    grw [Sys.hull_eq_div, sub.cost_raw_le_size_sub_add_mul_rank (by positivity), few]
    field_simp; rfl
  have ρ0 : 0 < ρ := by linarith
  have big := (sub.and (r.over.and (share.eventually_const_le half))).mono fun n h => And.intro h.1 ((le_div_iff₀ h.2.1.pos).1 h.2.2)
  have z : 𝓕.Rational E := (r.of_share one_half_pos big).1
  obtain ⟨σ, C, cut, good⟩ := (y.mul q).over.exists_isCut (h.mono fun _ h => h.2.2) e
  replace good := (good.and big).mono fun n h => h.1 (by linarith! [h.2.2])
  have le : s ≤ σ := ge_of_tendsto cut.share ((good.and cut.over).mono fun n h => (le_div_iff₀ h.2.pos).2 h.1.1)
  have covers : 𝓕.Covers C E := fun _ p => (good.and (e.eventually_le_const p)).mono fun _ h => h.1.2.mono h.2
  refine ⟨Q, σ, C, ρ • 𝓕.cls E, const, cut, le, (Nef.cls _).smul ρ0.le, le_trans ?_ (covers.cls_le (cut.rational (s0.trans_le le) (y.mul q)) z), ?_, ?_⟩
  · have one := le_of_tendsto share (sub.mono fun n h => div_le_one_of_le₀ h.rank_le (Sys.rank_nonneg _))
    simpa [sub_smul] using ((Nef.cls (𝓕 := 𝓕) E).smul (sub_nonneg.2 one)).nonneg
  · have := smul_cls_le r sub share
    rwa [cls_mul (t.box.even.rational.mul x) p.rational, cls_mul t.box.even.rational x, cls_eq_zero (congrFun p.deg_eq), add_zero] at this
  · have b := hull_pow_le z l.le
    simp only [volume_eq_vol (.cls E), Fintype.card_fin, Nat.add_one_sub_one, pow_one] at b
    rw [vol_smul, Fintype.card_fin]
    refine le_of_mul_le_mul_right ?_ l
    linarith [mul_le_mul_of_nonneg_left b (sq_nonneg ρ), pow_le_pow_left₀ (show 0 ≤ Λ - u by linarith) (sub_le_iff_le_add.2 many) 2, sq_nonneg u]

variable (𝓕 V j) in
def HasCutAbove (s v ε : ℝ) (β : 𝓕.Cl) (Y : ∀ n, Sys (Ω n)) : Prop := ∃ (Q : ∀ n, (Ω n).Sub Unit) (σ C : _), (∀ᶠ n in 𝓕.𝒰, 𝓕.const n (Q n) ∧ Q n ≠ ⊥) ∧
  𝓕.IsCut V j σ C (Y * fun n => sys (Q n) ⊥) ∧ s ≤ σ ∧ v ≤ 𝓕.vol (𝓕.cls C) ∧ NumLe β (𝓕.cls C + ε • 𝓕.rulings)

theorem eventually_hasCutAbove (e : Changes 𝓔 𝓕) (cut : 𝓕.IsCut V j s D R) (t : 𝓕.Timed V j τ) (s0 : 0 < s) (r : 𝓕.Even R a) (i : 𝓕.Incl Y R) (i' : 𝓕.Incl L D)
    (y : 𝓕.Rational Y) (x : 𝓕.Rational L) (few : ∀ Λ ≥ 0, 𝓕.hull R Λ < c + θ ^ 2 * v * s / 32) (c0 : 0 ≤ c) (many : c ≤ 𝓕.hull Y c)
    (vol : 𝓕.vol (𝓕.cls L) = v) (v0 : 0 < v) (full : v ≤ 𝓕.hull L v) (deg : 𝓕.dot 𝓕.rulings (𝓕.cls L) < d) (t0 : 0 < θ) (t1 : θ ≤ 1) :
    ∀ᶠ T : 𝓔.Pad in 𝓔.late .univ, ∀ X, 𝓕.Incl X (e.sys T.sys * Y) → 𝓕.Incl (e.sys T.sys * Y) X → 𝓕.Over X →
      HasCutAbove 𝓕 V j (s / 2 / 16) ((1 - θ ^ 2 / 2) * v) (2 * θ * d) (𝓕.cls L) X := by
  have l : 0 ≤ ∏ i, (1 + a i) := Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (r.nonneg i)
  have pos : 0 < θ ^ 2 * v := by positivity
  obtain ⟨δ, d0, near, deg⟩ := ((ContinuousAt.eventually_lt (x₀ := 0) (f := fun δ : ℝ => (1 - θ ^ 2) * 𝓕.vol (δ • 𝓕.rulings + 𝓕.cls L))
    (g := fun _ => (1 - θ ^ 2 / 2) * v) (by fun_prop) (by fun_prop) (by simp only [zero_smul, zero_add, vol]; linarith)).and
      (eventually_lt_nhds (half_pos (sub_pos.2 deg)))).exists_gt
  filter_upwards [e.eventually_isPad₂ _, Jets.eventually_absorbed_map e r.over, (Jets.tendsto_hullIn_map e r.over l).eventually_le_const (few _ l), eventually_width_le_of_mem _ one_pos,
    eventually_width_le_of_mem _ d0] with T pad ab few w thin X into back ox
  have o := pad.box.even
  have le : ∏ i, (T.width + a) i ≤ ∏ i, (1 + a i) := Finset.prod_le_prod₀ (fun i _ => (o.mul r).nonneg i) fun i m => by simpa using w i m
  grw [pad.hull_le y.over c0, (back.covers (o.over.mul y.over) ox).hullIn_le ox (o.over.mul y.over) T.κ_pos c0] at many
  obtain ⟨Q, σ, C, ξ, q, cut, big, nef, lo, hi, large⟩ := exists_cut_of_traces (u := θ ^ 2 * v / 4) (fun _ => eventually_traces (V := V) (j := j)
    (R := e.sys T.sys * R) (D := e.sys T.sys * D) (by simpa only [mul_comm] using cut.mul_right o.over) t s0 (into.comp (i.mul_left o.over))
    (i'.mul_left o.over) ox (o.over.mul x.over) T.κ_pos c0 (by positivity)
    ((eventually_ge_atTop _).mono fun Λ l => (ab.even T.κ_pos (o.mul r) l).trans_le ((ab.even T.κ_pos (o.mul r) le).ge.trans few))
    (by linarith [mul_pos pos s0])) pad (into.rational ox (o.rational.mul y)) x (by positivity) v0 full (by grw [t1]; linarith)
  refine ⟨Q, σ, C, q, cut, big, by linarith [nef.vol_mono (.cls C) lo], ?_⟩
  have extra := (nef_rulings 𝓕).smul d0.le
  have up := le_add_of_nonneg_left (a := 𝓕.cls L) extra.nonneg
  have b := extra.add (.cls L)
  have box : 𝓕.cls (e.sys T.sys) ≤ δ • 𝓕.rulings := by
    rw [pad.box.cls_eq, rulings, Finset.smul_sum]
    exact Finset.sum_le_sum fun i m => by simpa [sub_smul] using ((nef_ruling 𝓕 i).smul (sub_nonneg.2 (thin i m))).nonneg
  have h := nef.length_sq_le_of_vol (δ := θ ^ 2) b (.of_le (hi.trans (add_le_add_left box _))) (by linarith [(Nef.cls L).vol_mono b up]) (by linarith)
  have deg : 𝓕.dot 𝓕.rulings (δ • 𝓕.rulings + 𝓕.cls L) ≤ d := by simp; linarith
  have z := b.total_nonneg
  grw [deg] at h
  have := z.trans deg
  exact (NumLe.of_le up).trans (((numLe_add_length _ ξ).weaken (le_of_sq_le_sq (by linarith) (by positivity : 0 ≤ 2 * θ * d))).trans ((NumLe.of_le lo).add (.refl _)))

theorem settled_padded_cut (h : 𝓕.Precedes (W * X * Z) Y) (w : 𝓕.Box W fun _ => ω) (p : 0 < ω) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) :
    ∀ᶠ τ : ℕ in atTop, ∀ ε > 0, ∀ᶠ k in iteratedSlowFilter (𝓕.𝒰 : Filter I), letI 𝓖 := 𝓕.scale k
      ∀ᶠ b in 𝓝 0, ∀ T j, 𝓖.Even T b → 𝓖.Timed (T * bundle k X) j τ → ∃ R a s D, 𝓖.Even R a ∧ 𝓖.Incl (T ^ τ * bundle k (Y ^ τ)) R ∧
        (∀ Λ ≥ 0, 𝓖.hull R Λ < 𝓕.vol (𝓕.cls (Y ^ τ)) + ε) ∧ 𝓖.IsCut (T * bundle k X) j s D R ∧ 1 / 2 * exp (-τ) ≤ s ∧ 𝓖.Incl (bundle k (Z ^ τ)) D := by
  obtain ⟨α, deg⟩ := Finite.exists_le (1 + 𝓕.deg X)
  have top := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0, top.eventually_ge_atTop (α / ω), top.eventually_ge_atTop (2 * cutConst 2 * (α / ω) ^ 2)] with τ pos wide long ε e
  have r := (w.even.rational.mul x).mul z
  filter_upwards [eventually_cuts_of_precedes (h.pow r y τ) (r.pow τ).over (y.pow τ) (half_pos e), iteratedSlowFilter_of_slow ((lifts x).and w.slow)] with k ⟨R, a, r, i, i', _, few⟩ ⟨x, w⟩
  obtain ⟨Λ, dim, l⟩ := ((r.bounded.hullOver_eq .univ).and (eventually_ge_atTop 0)).exists
  rw [hullOver_univ r.over l] at dim
  have lim := tendsto_dimOver_mul (s := .univ) (f := comap (fun p : {p : _ × _ // (𝓕.scale k).Even p.1 p.2} => p.1.2) (𝓝 0)) r.bounded
    (.of_forall fun p => p.2.pow τ) fun i _ => (Continuous.tendsto' (f := fun b : Fin 2 → ℝ => (τ • b) i) (by fun_prop) 0 0 (by simp)).comp tendsto_comap
  filter_upwards [eventually_comap.1 (lim.eventually_lt_const (u := 𝓕.vol (𝓕.cls (Y ^ τ)) + ε) (by linarith [few Λ l])),
    pi_Iic_mem_nhds (a := (1 : Fin 2 → ℝ)) (x := 0) fun _ => one_pos] with b few small T j v t
  simp only [map_pow, map_mul, mul_pow] at i
  obtain ⟨O, o, cut⟩ := exists_base_cuts (W := bundle k W) w p (v.mul x.even) fun i => (add_le_add_left (small i) _).trans (deg i)
  obtain ⟨s, P, big, cut⟩ := (cut t pos ((div_le_iff₀ p).1 wide)).mono (σ' := 1 / 2 * exp (-τ)) (by
    gcongr; rw [Fintype.card_fin]; field_simp at long ⊢; linarith)
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) big
  have b : (𝓕.scale k).Over (bundle k (Z ^ τ)) := (z.over.pow τ).pows k
  have rt := r.mul (v.pow τ)
  obtain ⟨D, d, sub⟩ := (cut.mul_right b).incl t (by
    convert (i.mul_right (v.pow τ).over).mul_right o.even.over using 1; rw [Nat.floor_natCast, mul_pow, map_pow]; grind) (rt.mul o.even).over
  refine ⟨_, _, s, D, rt.mul o.even, (mul_comm (T ^ τ) _ ▸ i'.mul_right (v.pow τ).over).comp (incl_mul rt.over o.even.over), fun Λ l => ?_, d, big,
    (incl_mul b (cut.over_left s0)).comp (mul_comm P _ ▸ sub s0)⟩
  rw [hull_mul_zero rt.over o.even l, ← hullOver_univ rt.over l]
  exact (rt.bounded.hullOver_le l).trans_lt (few ⟨(T, _), v⟩ rfl)

end SteinbergRankThree.Descent.Walls.Cut
