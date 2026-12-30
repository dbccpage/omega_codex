import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.RadiusExcess
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.ThickDiagonal
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Relations

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {𝓢 : v.JetSlopeBounds} {T : Frame Ω G P} {ψ α : Profile G} {X : Sys Ω} {N A C K : Ω.Sub Unit} {R : Set Site} {d δ u l κ : ℝ}

theorem rawHull_eq_meanSq (x : X.Over v.const v.field) (z : α ≠ 0) (Λ : ℝ) : X.raw v.const (Λ / α.area) = X.rank / α.area * v.meanSq α Λ X := by
  have := Divisor.area_pos.2 z
  rw [x.raw_eq_rank_mul_hull, meanSq]; field_simp

theorem JetSlopeBounds.Carries.move (c : 𝓢.Carries T ψ) (g) : 𝓢.Carries (T.move g) ψ := ⟨𝓢.move_mem c.mem g, c.ne_zero, c.small, c.wide⟩

theorem exists_moved_off (T : Frame Ω G P) (c : R.Countable) : ∃ g, Disjoint (T.move g).sites R :=
  have ⟨g, h, _⟩ := Frame.exists_moves c fun _ : Unit => T
  ⟨g (), h ()⟩

variable [v.Pointed]

theorem JetSlopeBounds.Carries.degLe_jets (c : 𝓢.Carries T ψ.star) (f : S.Fits T ψ) (n : (sys N K).Over v.const v.field)
    (s : (sys C K).Over v.const v.field) (le : C ≤ N) (lt : exc C K < exc N K) (r : R.Countable) (o : On R N ∧ On R C ∧ On R K)
    (off : Disjoint T.sites R)
    (up : ∃ W, ∀ L, 𝓢.Carries L ψ.star → W ≤ L.width → ∀ Λ ≥ 0, ∀ᶠ α in thin G,
      v.meanSq α Λ (v.pad T α * (v.pad L ψ.star * sys N K)) ≤ L.width ^ 2 + 2 * L.width * u)
    (low : ∀ W, ∃ L, 𝓢.Carries L ψ.star ∧ W ≤ L.width ∧ ∃ Λ ≥ 0, ∀ᶠ α in thin G,
      L.width ^ 2 + 2 * L.width * l ≤ v.meanSq α Λ (v.pad T α * (v.pad L ψ.star * sys C K)))
    (h : exc N K * u - exc C K * l ≤ (exc N K - exc C K) * d) : v.DegLe (sys (T.space ⊓ N) (v.jets T ψ (K ⊔ C))) d := by
  have m := 𝓢.subset c.mem
  obtain ⟨cN, k, -⟩ := Sys.over_sys.1 n
  have cC := (Sys.over_sys.1 s).1
  have a {X : Ω.Sub Unit} (o : On R X) : On T.sitesᶜ X := On.mono o off.subset_compl_left
  have dK : v.dom T K := ⟨k, a o.2.2⟩
  have dC : v.dom T C := ⟨v.const_le cC, a o.2.1⟩
  have ψ0 : 0 < ψ.area := ψ.area_star ▸ Divisor.area_pos.2 c.ne_zero
  have := T.unit_pos
  have pos := sub_pos.2 lt
  have := exc_nonneg N K
  have := exc_nonneg C K
  have rank : exc (T.space ⊓ N) (v.jets T ψ (K ⊔ C)) = T.unit * ψ.area * (exc N K - exc C K) := by
    have e := v.excess_inf_space_jets₂ m f (Class.sup _ dK dC) cN (a o.1)
    rw [pow_unit, inf_comm] at e
    rw [e, exc, exc, exc, show N ⊔ (K ⊔ C) = N ⊔ K by order, sup_comm K]; ring
  have src := v.const.inf (v.const_space m) cN
  have x : (sys (T.space ⊓ N) (v.jets T ψ (K ⊔ C))).Over v.const v.field :=
    Sys.over_sys.2 ⟨src, v.field_jets m f (Class.sup _ dK dC), rank ▸ by positivity⟩
  refine degLe_of_wide x fun δ p D _ W => ?_
  obtain ⟨W', up⟩ := up
  obtain ⟨L, e, w, Λ₁, p₁, low⟩ := low (max W W')
  have m' := 𝓢.subset e.mem
  have := L.unit_pos
  have := L.width_pos
  obtain ⟨g, apart⟩ := exists_moved_off L (T.countable.union r)
  rw [Set.disjoint_union_right] at apart
  have sub := (off.union_left apart.2).subset_compl_left
  have b : v.Beside T (L.move g) N C K := ⟨m, v.move_mem m' g, apart.1.symm, cN, cC, le, k, On.mono o.1 sub, On.mono o.2.1 sub, On.mono o.2.2 sub⟩
  have raw {Y : Ω.Sub Unit} (y : (sys Y K).Over v.const v.field) (Λ) : ∀ᶠ α : Profile G in thin G,
      (v.pad T α * (v.pad (L.move g) ψ.star * sys Y K)).raw v.const (Λ / α.area) =
        T.unit * ψ.area * L.unit * exc Y K * v.meanSq α Λ (v.pad T α * (v.pad L ψ.star * sys Y K)) := (𝓢.thin_carries c.mem).mono fun α t => by
    have := Divisor.area_pos.2 t.ne_zero
    rw [pad_move, rawHull_eq_meanSq (t.over.mul (e.over.mul y)) t.ne_zero, Sys.rank_mul, Sys.rank_mul, v.rank_pad t.fits, v.rank_pad e.fits,
      ψ.area_star, Sys.rank_sys]
    field_simp
  refine ⟨L, m', le_of_max_le_left w, Eventually.frequently ?_⟩
  filter_upwards [𝓢.thin_carries e.mem, b.eventually_rawHull_le₂ f c.fits (e.move g).fits (sq_nonneg (L.width + D)) p₁
    (ε := T.unit * ψ.area * L.unit * (exc N K - exc C K) * (2 * L.width * δ)) (by positivity)
    (fun Λ p => (raw n Λ).mp ((up L e (le_of_max_le_right w) Λ p).mono fun α h e => e.trans_le (mul_le_mul_of_nonneg_left h (by positivity))))
    ((raw s Λ₁).mp (low.mono fun α h e => (mul_le_mul_of_nonneg_left h (by positivity)).trans e.ge))] with β t b
  have := Divisor.area_pos.2 t.ne_zero
  have same : T.space ⊓ N ⊓ v.jets T ψ (K ⊔ C) = T.space ⊓ N ⊓ (v.jets T ψ K ⊔ C) := by
    rw [v.jets_sup m f dK dC, v.jets_const m f cC dC.2, Frame.mark, ← sup_assoc, sup_eq_left.2 (v.K_le_jets T ψ K),
      ← sup_inf_assoc_of_le _ (v.jets_le ..), pow_unit]
    order
  rw [pad_move, ← Sys.unnormalizedHull_mul_congr src t.over.source (by positivity) same, mul_comm, rawHull_eq_meanSq (t.over.mul x) t.ne_zero, Sys.rank_mul,
    v.rank_pad t.fits, Sys.rank_sys, rank, mul_right_comm _ β.area, mul_div_cancel_right₀ _ this.ne', meanSq] at b
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < T.unit * ψ.area * L.unit * (exc N K - exc C K))
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ T.unit * ψ.area * L.unit * L.width)]

theorem DegLe.exists_jets (x : v.DegLe (sys N A) d) (k : v.HasPadDegrees κ) (le : A ≤ N) (a0 : A ≠ ⊥) (z : ψ ≠ 0) (s : tsupport ψ ⊆ 𝓢.V)
    (s' : tsupport ψ.star ⊆ 𝓢.V) (r : R.Countable) (oN : On R N) (oA : On R A) (p : 0 < δ) :
    ∃ T B, 𝓢.Carries T ψ ∧ B ∈ 𝓢.frames ∧ Disjoint T.sites R ∧ Disjoint B.sites R ∧ Disjoint T.sites B.sites ∧ ∀ᶠ γ : Profile G in thin G,
      ∃ C, v.const C ∧ On T.sitesᶜ C ∧ C ≤ B.space ⊓ N ∧ dist (C ⊔ B.K v.pt γ) (B.mark v.pt γ A) ≤ δ * (B.unit * γ.area) ∧
        v.DegLe (sys (T.space ⊓ (B.space ⊓ N)) (v.jets T ψ (B.K v.pt γ ⊔ C))) (T.width + B.width + (d + κ * ψ.peak) + δ) := by
  obtain ⟨cN, a, e0⟩ := Sys.over_sys.1 x.over
  obtain ⟨ε, ⟨εδ, εe, εa, small⟩, ε0 : 0 < ε⟩ := ((((eventually_le_nhds p).and ((eventually_lt_nhds e0).and
    ((eventually_le_nhds (half_pos (Copying.rk_pos.2 a0))).and (eventually_le_nhds (show 0 < δ * exc N A / (|d + δ| + 14) by positivity))))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).and eventually_mem_nhdsWithin).exists
  rw [le_div_iff₀ (by positivity)] at small
  obtain ⟨c, yes, no⟩ := 𝓢.exists_exceeds (Divisor.area_pos.1 (ψ.area_star.symm ▸ Divisor.area_pos.2 z)) s' k ε0
  have bound := ψ.peak_star ▸ yes.le k
  obtain ⟨T', t, low⟩ := yes.exists_sub ε0
  obtain ⟨g, off⟩ := exists_moved_off T' r
  replace t := t.move g
  simp only [← v.pad_move T' g, show T'.width = (T'.move g).width from rfl] at low
  generalize T'.move g = T at t off low
  obtain ⟨W, rel⟩ := x.exists_relations le a0 ε0
  obtain ⟨B, m, w, apart⟩ : ∃ B ∈ 𝓢.frames, W ≤ B.width ∧ Disjoint B.sites (T.sites ∪ R) :=
    have ⟨B, b, w⟩ := 𝓢.exists_carries z s W
    have ⟨g, h⟩ := exists_moved_off B (T.countable.union r)
    ⟨_, 𝓢.move_mem b.mem g, w, h⟩
  rw [Set.disjoint_union_right] at apart
  have t' : 𝓢.Carries T ψ := ⟨t.mem, z, s, ψ.peak_star ▸ t.wide⟩
  have nB := On.mono oN apart.2.subset_compl_left
  have aB := On.mono oA apart.2.subset_compl_left
  have off' := apart.1.symm.union_right off
  refine ⟨T, B, t', m, off, apart.2, apart.1.symm, ?_⟩
  have n : (sys N ⊥).Over v.const v.const := Sys.over_const cN (ne_bot_of_le_ne_bot a0 le)
  have n1 : rk N ≤ 1 := by simpa using (sys N ⊥).size_le_one
  filter_upwards [rel B (𝓢.subset m) w nB aB, t.leaf_le no m ε0, 𝓢.thin_carries m, low B (𝓢.subset m) (n.mono le_rfl v.const_le)]
    with γ ⟨C, cC, oC, sub, pos, near, rad⟩ ⟨W, up⟩ b low
  replace oC := oC R oN oA
  have μ : 0 < B.unit * γ.area := mul_pos B.unit_pos (Divisor.area_pos.2 b.ne_zero)
  have eq : sys (B.space ⊓ N) (B.K v.pt γ) = v.pad B γ * sys N ⊥ := by rw [pad, sys_mul B.on_space (B.on_K ..) nB (by simp), sup_bot_eq]
  have y : (sys C (B.K v.pt γ)).Over v.const v.field := Sys.over_sys.2 ⟨cC, v.field_K (𝓢.subset m) γ, pos⟩
  have rank {Y : Ω.Sub Unit} (o : On B.sitesᶜ Y) : exc (B.space ⊓ Y) (B.K v.pt γ) = B.unit * γ.area * rk Y := by
    simpa [S.exc_K b.fits] using excess_inf_sup_of_on_compl₂ B.on_space (B.on_K v.pt γ) o (A' := ⊥) (by simp)
  obtain ⟨σ, hσ⟩ : ∃ σ, exc C (B.K v.pt γ) = B.unit * γ.area * σ := ⟨_, (mul_div_cancel₀ _ μ.ne').symm⟩
  have σ1 : σ ≤ rk N := le_of_mul_le_mul_left (by rw [← hσ, ← rank nB]; exact excess_mono₃ sub le_rfl) μ
  have σA : |σ - rk A| ≤ ε := by
    have h := (abs_rk_sub_le ..).trans near
    rw [show rk (C ⊔ B.K v.pt γ) - rk (B.mark v.pt γ A) = B.unit * γ.area * (σ - rk A) by
      rw [mul_sub, ← hσ, ← rank aB]; simp [exc, Frame.mark, sup_comm, inf_comm], abs_mul, abs_of_pos μ, mul_comm] at h
    exact le_of_mul_le_mul_right h μ
  rw [excess_of_ge₂ le] at εe small rad
  refine ⟨C, cC, On.mono oC off'.subset_compl_left, sub, near.trans (by gcongr), t.degLe_jets (u := T.width + B.width + (c + ε) + 2 * ε) t'.fits
    (eq ▸ b.over.mul (n.mono le_rfl v.const_le)) y sub ?_ (B.countable.union r)
    ⟨Class.inf _ (On.mono B.on_space Set.subset_union_left) (On.mono oN Set.subset_union_right), oC, On.mono (B.on_K ..) Set.subset_union_left⟩ off'
    ⟨W, fun L l w Λ p => ?_⟩ (low _ y (eq ▸ Sys.isSub_sys cC sub _) ?_) ?_⟩
  · rw [hσ, rank nB]; exact mul_lt_mul_of_pos_left (by linarith [(abs_le.1 σA).2]) μ
  · filter_upwards [up L l w Λ p, thin_over_pad (𝓢.subset t.mem)] with α h o
    rwa [eq, ← mul_assoc (v.pad L _), ← mul_assoc, meanSq, Sys.hull_mul_const v.rich (o.mul (l.over.mul b.over)).source n (div_nonneg p α.area_nonneg)]
  · rw [← eq, Sys.rank_sys, Sys.rank_sys, hσ, rank nB, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 σA).1, mul_le_mul_of_nonneg_left n1 ε0.le]) μ.le
  · rw [hσ, rank nB, mul_assoc (B.unit * _), mul_assoc (B.unit * _), ← mul_sub, ← mul_sub, mul_assoc (B.unit * _)]
    refine mul_le_mul_of_nonneg_left ?_ μ.le
    have e : σ * (B.width - v.rad γ B.width (sys C (B.K v.pt γ))) ≤ d * (rk N - rk A) + ε := le_of_mul_le_mul_left (by rw [hσ] at rad; linarith) μ
    have h : (d + δ) * (σ - rk A) ≤ |d + δ| * ε := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    linarith [mul_le_mul_of_nonneg_left bound (sub_nonneg.2 σ1), mul_le_mul_of_nonneg_left n1 ε0.le, mul_le_mul_of_nonneg_left σ1 ε0.le]

end SteinbergRankThree.Surface.Var
