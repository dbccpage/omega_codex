import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.Ideal.VanishingOnCells
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.Ideal.Rescaling

noncomputable section
namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety
variable {G : HaarGroup} {B : Base G} (R : B.Packings) {T : Frame B.Ω G B.P} {ν : B.SurfaceClass} {γ ε η v : ℝ} {i : Fin 2}

theorem Packings.exists_slopes_le (m : T ∈ B.v.frames) (w : T.width = 1 + γ) (g : 0 < γ) (eq : R.N i + γ • B.H = ν) (sq : (1 + γ) ^ 2 - 1 = v) (e : 0 < ε) :
    ∃ C ≤ T.space, B.v.const C ∧ On T.sites C ∧ exc T.space C ≤ T.unit * (1 + ε) ∧ ∀ᶠ α in thin G,
      (∀ A, T.K B.v.pt α ≤ A → B.V.Finite (sys T.space A) → R.N i ⬝ B.V.chern (sys C A) + exc C A * (1 - ε) ≤ R.N i ⬝ B.V.chern (sys T.space A)) ∧
        ∀ Z Y : Sys B.Ω, B.V.Finite Z → ν ⬝ B.V.cls Z ≤ ε → Y.IsSub B.V.const (Z * sys C (T.K B.v.pt α)) →
          ν ⬝ B.V.chern Y ≤ v * Y.rank + 4 * ε * (Z * B.v.pad T α).rank := by
  have N := R.isNull i
  have nef : Nef ν := eq ▸ N.nef.add (B.v.tower.nef_H.smul g.le)
  have deg : ν ⬝ B.H = 1 + γ := by simp [← eq, dot_comm _ B.H, N.degree]
  have scales : R.flow.Scales ν := fun s => by rw [← eq, map_add, map_smul, N.scales, R.flow.cl_H]; module
  obtain ⟨C, le, c, o, rank, E, prim, near, h⟩ := R.exists_chern_le i m e
  refine ⟨C, le, c, o, rank, ?_⟩
  filter_upwards [h, Level.thin_bot.ge (B.v.tower.thin_fits m),
    Level.thin_bot.ge (B.v.tower.eventually_pads.1 (scales.eventually_quotientsGe g (by simpa [← eq] using N.nef) T.width_pos e) T m rfl),
    Level.thin_bot.ge (((((continuous_const (y := ν)).hodgeDot continuous_id).tendsto _).comp (B.v.tower.tendsto_pad m)).eventually_le_const
      (lt_add_of_pos_right _ e))] with α h (fits : B.v.tower.Fits T α) (quot : QuotientsGe ..) (pad : ν ⬝ B.V.cls (B.v.pad T α) ≤ ν ⬝ (T.width • B.H) + ε)
  refine ⟨fun A ge x => ?_, fun Z Y z small y => ?_⟩
  · have := N.nef.dot_le (h (Class.top _) (Class.top _) (by rwa [inf_top_eq]) ge c (by simp))
    rw [inf_top_eq, dot_add, dot_add, dot_smul, chern.eq_1 _ (sys _ (A ⊔ C)), dot_smul] at this
    linear_combination this + mul_le_mul_of_nonneg_left near (exc_nonneg C A) +
      mul_nonneg (sys T.space (A ⊔ C)).rank_nonneg (N.nef.dot_nonneg (nef_cls (sys T.space (A ⊔ C))))
  obtain ⟨M, A, S, -, d, oM, oA, rfl⟩ := Z.exists_off T.countable
  have mul {N} (n : On T.sites N) := (mul_comm ..).trans (sys_mul_of_disjoint d n (T.on_K B.v.pt α) oM oA)
  obtain ⟨Y, k, l, rfl⟩ := Sys.isSub_sys_iff.1 (mul o ▸ y)
  have all : _ * B.v.pad T α = _ := mul T.on_space
  have l' := l.trans (inf_le_inf_right _ le)
  have a := nef.dot_le (h (On.compl oM d) (Sys.over_sys.1 z.over).1 (all ▸ z.mul fits.finite) le_sup_left k l)
  have b := quot z all.symm k l'
  have base : 1 - ε ≤ ν ⬝ E := by simpa [← eq, prim] using near
  rw [dot_add, dot_add, dot_smul, chern.eq_1 _ (sys (T.space ⊓ M) (_ ⊔ A)), Sys.rank_sys, dot_smul, ← all, cls_mul z fits.finite, dot_add] at a
  rw [Hulls.exc_sup_eq_sub_of_le l', deg, w] at b
  rw [dot_smul, deg, w] at pad
  rw [all, Sys.rank_sys, Sys.rank_sys, ← sq]
  have := exc_nonneg Y (T.K B.v.pt α ⊔ A)
  have := exc_nonneg (T.space ⊓ M) (T.K B.v.pt α ⊔ A)
  linear_combination a + b + exc Y (T.K B.v.pt α ⊔ A) * base + exc (T.space ⊓ M) (T.K B.v.pt α ⊔ A) * (pad + small) + ε * excess_mono₃ l' (le_refl (T.K B.v.pt α ⊔ A))

theorem rawHull_le_of_slopes {X : Sys B.Ω} {κ θ r Λ : ℝ} (x : B.V.const X.source) (k : 0 < κ) (v0 : 0 < v) (t : 0 < θ) (l : 0 ≤ Λ) (le : X.rank ≤ r)
    (h : ∀ Y : Sys B.Ω, Y.IsSub B.V.const X → Y.raw B.V.const (κ * ((1 + θ) * ((1 + θ) * v))) ≤ κ * ((1 + θ) * (v * Y.rank + 4 * θ ^ 2 * r) + θ ^ 2 * r)) :
    X.raw B.V.const (κ * Λ) ≤ X.raw B.V.const (κ * v) + κ * θ * ((2 + θ) * v + 5 * Λ / v) * r := by
  obtain ⟨Y, y, -, full, tangent⟩ := Sys.exists_minimiser x (Λ := κ * ((1 + θ) * ((1 + θ) * v))) (by positivity)
  have a := h Y y
  rw [full _ (by positivity) le_rfl] at a
  have r0 := X.rank_nonneg.trans le
  have y0 := Y.rank_nonneg
  have b : v * Y.rank ≤ 5 * θ * r := le_of_mul_le_mul_left (by linear_combination a + κ * θ ^ 3 * r0) (show 0 < κ * θ * (1 + θ) by positivity)
  have c : X.raw B.V.const (κ * ((1 + θ) * ((1 + θ) * v))) ≤ X.raw B.V.const (κ * v) + _ * X.rank :=
    price_rawHull_le_add_sub_mul_excess x (by positivity) (by linear_combination κ * v * (2 + θ) * t.le)
  linear_combination (norm := (apply le_of_eq; field))
    tangent (κ * Λ) (by positivity) + c + κ * Λ / v * b + κ * θ * (2 + θ) * v * le + κ * (1 + θ) ^ 2 * v * y0

theorem eventually_pads_near {P : B.SurfaceClass → Prop} (h : ∀ᶠ a in 𝓝 0, P a) : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ p in B.V.pads η, P (B.V.cls p.1) := by
  filter_upwards [nhdsWithin_le_nhds (((continuous_id.smul (continuous_const (y := B.H))).tendsto' (0 : ℝ) 0 (by simp)).eventually h.eventually_nhds),
    self_mem_nhdsWithin] with η h n using (B.v.tower.tendsto_pads n).eventually h

theorem Packings.exists_full (m : T ∈ B.v.frames) (w : T.width = 1 + γ) (g : 0 < γ) (eq : R.N i + γ • B.H = ν) (sq : (1 + γ) ^ 2 - 1 = v) (vol : ν ⬝ ν = v)
    (e : 0 < ε) : ∃ C ≤ T.space, B.v.const C ∧ ∀ᶠ η in 𝓝[>] 0, ∀ᶠ α in thin G,
      (∀ A, T.K B.v.pt α ≤ A → B.V.Finite (sys T.space A) → R.N i ⬝ B.V.chern (sys C A) + exc C A * (1 - ε) ≤ R.N i ⬝ B.V.chern (sys T.space A)) ∧
        ∀ᶠ q in B.V.pads η, ν ⬝ B.V.chern (q.1 * sys C (T.K B.v.pt α)) ≤ (v + ε) * (q.1 * B.v.pad T α).rank ∧
          q.2 * (v - ε) * (q.1 * B.v.pad T α).rank ≤ (q.1 * sys C (T.K B.v.pt α)).raw B.V.const (q.2 * v) := by
  have v0 : 0 < v := by nlinarith
  have nef : Nef ν := eq ▸ (R.isNull i).nef.add (B.v.tower.nef_H.smul g.le)
  have small {f : ℝ → ℝ} {b} (p : 0 < b) (c : Continuous f) (z : f 0 = 0) := (c.tendsto' 0 0 z).eventually_le_const p
  obtain ⟨θ, t0, t1, t2, t3⟩ := ((small (f := (· ^ 2)) one_pos (by fun_prop) (by simp)).and ((small (f := (4 * · ^ 2)) e (by fun_prop) (by simp)).and
    (small (f := fun θ => θ ^ 2 * (1 + 4 * T.width ^ 2) + θ * ((2 + θ) * v + 5 * T.width ^ 2 / v)) e (by fun_prop) (by simp)))).exists_gt
  have d := pow_pos t0 2
  obtain ⟨C, le, c, o, rank, h⟩ := R.exists_slopes_le m w g eq sq d
  refine ⟨C, le, c, ?_⟩
  filter_upwards [eventually_rawHull_pad_le m d t1, self_mem_nhdsWithin,
    eventually_pads_near ((((continuous_const (y := ν)).hodgeDot continuous_id).tendsto' 0 0 (by simp)).eventually_le_const d)] with η count (n : 0 < η) narrow
  filter_upwards [count, h, Level.thin_bot.ge (B.v.tower.thin_fits m), Level.thin_bot.ge (B.v.tower.eventually_pads.1 (B.eventually_le_hull T.width_pos n d) T m rfl)]
    with α count ⟨quot, sub⟩ (fits : B.v.tower.Fits T α) full
  refine ⟨fun A ge x => (quot A ge x).trans' (by gcongr; exacts [exc_nonneg .., by linarith]), ?_⟩
  filter_upwards [count, full, narrow, B.V.eventually_finite_pad n,
    B.v.tower.isSharp.eventually_rawHull_le_dot_chern fits.finite (nef.smul (t := 1 + θ) (by positivity)) n d] with q count full narrow ⟨z, k⟩ bog
  have s : (q.1 * sys C (T.K B.v.pt α)).IsSub B.V.const (q.1 * B.v.pad T α) := (Sys.isSub_sys c le _).mul_left z.over.source
  have x := (z.mul fits.finite).over
  have r := x.pos
  refine ⟨by linear_combination sub _ _ z narrow (.refl s.source) + v * s.rank_le + (q.1 * B.v.pad T α).rank * t2, ?_⟩
  have a := rawHull_le_of_slopes s.source k v0 t0 (sq_nonneg T.width) s.rank_le fun Y y => by
    have := bog Y (y.trans s)
    rw [smul_dot, smul_dot, dot_smul, vol] at this
    exact this.trans (by gcongr; exact sub _ _ z narrow y)
  have b := count C (q.2 * T.width ^ 2) o (by positivity)
  rw [x.raw_eq_rank_mul_hull] at b
  linear_combination a + b + (q.1 * B.v.pad T α).rank * (full + q.2 * (t3 + (div_le_iff₀' T.unit_pos).2 rank - sq - (T.width + 1 + γ) * w))

theorem Packings.exists_ideal_in (i) (m : T ∈ B.v.frames) (w : T.width = 1 + γ) (g : 0 < γ) (e : 0 < ε) : ∃ C ≤ T.space, B.v.const C ∧
    ∀ η > 0, ∀ᶠ α in thin G, letI K := T.K B.v.pt α; letI v := (1 + γ) ^ 2 - 1
      (1 - ε) * exc T.space K ≤ exc C K ∧ ‖B.V.cls (sys C K) - (R.N i + γ • B.H)‖ ≤ ε ∧
      (∀ A, K ≤ A → B.V.Finite (sys T.space A) →
        R.N i ⬝ B.V.chern (sys C A) + exc T.space A ≤ R.N i ⬝ B.V.chern (sys T.space A) + ε * exc T.space K) ∧
      ∀ᶠ p in B.V.pads η, p.2 * (v - ε) ≤ (p.1 * sys C K).hull B.V.const (p.2 * v) := by
  generalize sq : (1 + γ) ^ 2 - 1 = v, eq : R.N i + γ • B.H = ν
  have N := R.isNull i
  have v0 : 0 < v := by nlinarith
  have nef : Nef ν := eq ▸ N.nef.add (B.v.tower.nef_H.smul g.le)
  have vol : ν ⬝ ν = v := by simp [← eq, ← sq, dot_comm _ B.H, N.degree, N.null]; ring
  obtain ⟨ρ, ρ0, near⟩ := eventually_near (nef.timelike (vol ▸ v0)) nef (Metric.closedBall_mem_nhds ν (half_pos e))
  obtain ⟨δ, d, d1, d2, d3, d4⟩ := ((eventually_le_nhds (half_pos v0)).and ((eventually_le_nhds (div_pos ρ0 four_pos)).and
    ((eventually_le_nhds (half_pos e)).and (eventually_le_nhds (mul_pos v0 (half_pos e)))))).exists_gt
  obtain ⟨C, le, c, h⟩ := R.exists_full m w g eq sq vol d
  refine ⟨C, le, c, fun η n => ?_⟩
  obtain ⟨θ, t0 : 0 < θ, h, absorb, narrow⟩ := (eventually_mem_nhdsWithin.and (h.and ((R.flow.eventually_absorbs n (div_pos d v0)).and
    (eventually_pads_near (B := B) (Metric.closedBall_mem_nhds 0 (half_pos e)))))).exists
  filter_upwards [h, Level.thin_bot.ge (B.v.tower.thin_fits m)] with α ⟨quot, h⟩ (fits : B.v.tower.Fits T α)
  have := B.V.pads_neBot t0
  replace h := h.and (B.V.eventually_finite_pad t0)
  obtain ⟨q, ⟨⟨deg, full⟩, z, k⟩, narrow, bog⟩ := (h.and (narrow.and (B.v.tower.isSharp.eventually_rawHull_le_sqrt fits.finite v0.le t0 d))).exists
  have x : B.V.Finite _ := fits.finite
  unfold Surface.Var.pad at *
  generalize T.K B.v.pt α = K at *
  have s := (Sys.isSub_sys c le K).mul_left z.over.source
  have r := (Sys.over_sys.1 x.over).2.2
  have r' := (z.mul x).over.pos
  have lo : (v - δ) * (q.1 * sys T.space K).rank ≤ v * (q.1 * sys C K).rank :=
    le_of_mul_le_mul_left (by linear_combination full.trans (Sys.raw_le_mul_rank s.source (by positivity))) k
  have share : (v - δ) * exc T.space K ≤ v * exc C K := le_of_mul_le_mul_left (by simp only [Sys.rank_mul, Sys.rank_sys] at lo; linarith) z.over.pos
  have y := x.sub c le (pos_of_mul_pos_right (share.trans_lt' (mul_pos (by linarith) r)) v0.le)
  replace share : (1 - ε / 2) * exc T.space K ≤ exc C K := le_of_mul_le_mul_left (by linear_combination share + exc T.space K * d4) v0
  refine ⟨by linear_combination share + ε / 2 * r.le, ?_, fun A ge f => ?_, ?_⟩
  · have a0 := nef.dot_nonneg (nef_cls (q.1 * sys C K))
    have a : (v - δ) * ν ⬝ B.V.cls (q.1 * sys C K) ≤ v * (v + δ) :=
      le_of_mul_le_mul_left (by rw [chern, dot_smul] at deg; linear_combination ν ⬝ B.V.cls (q.1 * sys C K) * lo + v * deg) r'
    have b : v - 2 * δ ≤ √(v * B.V.cls (q.1 * sys C K) ⬝ B.V.cls (q.1 * sys C K)) := le_of_mul_le_mul_left
      (by linear_combination full.trans (bog _ s) + q.2 * √(v * B.V.cls (q.1 * sys C K) ⬝ B.V.cls (q.1 * sys C K)) * s.rank_le) (mul_pos k r')
    rw [Real.le_sqrt (by linarith) (mul_nonneg v0.le (cls_dot_nonneg ..))] at b
    have := mem_closedBall_iff_norm.1 (near _ (nef_cls (q.1 * sys C K)) (by rw [vol]; nlinarith only [b, v0, d2, sq_nonneg δ])
      (le_of_mul_le_mul_left (a := v - δ) (by rw [vol]; nlinarith only [a, d, d1, d2]) (by linarith)))
    rw [cls_mul z y, add_sub_assoc] at this
    linarith [norm_le_add_norm_add' (B.V.cls q.1) (B.V.cls (sys C K) - ν), mem_closedBall_zero_iff.1 narrow]
  · have := excess_mono₃ (le_refl T.space) (sup_le_sup_right ge C)
    rw [Hulls.exc_sup_eq_sub_of_le le, Hulls.exc_sup_eq_sub_of_le le] at this
    linear_combination quot A ge f + this + share + δ * excess_mono₃ le ge + exc T.space K * d3
  filter_upwards [absorb, B.V.pad_over n] with p absorb ⟨_, p0⟩
  obtain ⟨q, ⟨⟨-, full⟩, z, k⟩, absorb⟩ := (h.and absorb).exists
  have : 0 ≤ v - δ := by linarith
  rw [(z.mul y).over.raw_eq_rank_mul_hull] at full
  have : q.2 * (v - δ) ≤ (q.1 * sys C K).hull B.V.const (q.2 * v) :=
    le_of_mul_le_mul_left (by linear_combination full + q.2 * (v - δ) * ((Sys.isSub_sys c le K).mul_left z.over.source).rank_le) (z.mul y).over.pos
  linear_combination (norm := (apply le_of_eq; field)) p.2 * (absorb _ y.over v v0.le + this / q.2 + 2 * d3)

theorem Packings.exists_ideal (i) (g : 0 < γ) (e : 0 < ε) (n : 0 < η) : ∃ T ∈ B.v.frames, T.width = 1 + γ ∧ ∃ C ≤ T.space, B.v.const C ∧
    ∀ᶠ α in thin G, letI K := T.K B.v.pt α; letI v := (1 + γ) ^ 2 - 1
      (1 - ε) * exc T.space K ≤ exc C K ∧ ‖B.V.cls (sys C K) - (R.N i + γ • B.H)‖ ≤ ε ∧
      (∀ A, K ≤ A → B.V.Finite (sys T.space A) → exc T.space K ≤ 2 * exc T.space A →
        R.N i ⬝ B.V.chern (sys C A) + exc T.space A ≤ R.N i ⬝ B.V.chern (sys T.space A) + ε * exc T.space K) ∧
      ∀ᶠ p in B.V.pads η, p.2 * (v - ε) ≤ (p.1 * sys C K).hull B.V.const (p.2 * v) :=
  let ⟨T, m, w⟩ := B.v.exists_frame (add_pos one_pos g)
  let ⟨C, l, c, h⟩ := R.exists_ideal_in i m w g e
  ⟨T, m, w, C, l, c, (h η n).mono fun _ ⟨a, b, c, d⟩ => ⟨a, b, fun A l x _ => c A l x, d⟩⟩

end SteinbergRankThree.Descent.Base
