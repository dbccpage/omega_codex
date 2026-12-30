import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.CellTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.TermRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit
open Grand.Limit Filter Topology Products Products.Lat Strong
open Fibres.Finer.FibreRefinement (DensityRay Finally long)
open Prime.Term (Job)

section
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y Y' : X.Over} {H : (Summit.convex P).Convex} {𝒯 : Deg H → Set (Transport.Test H)} {h z z' o : Deg H}
  {𝒱 : Ultrafilter ℕ} {θ : ℕ → ℕ → Transport.Test H} {a : ℝ} (ω : DensityRay X 𝒱 h z z' θ a)

omit [NeZero d] in
theorem Strong.scale_mean {τ : Transport.Test H} {χ} {m m' c w u x y δ : ℝ} (m0 : 0 < m) (m1 : 0 ≤ m') (c0 : 0 ≤ c) (weight : m * (w * u / a) = m') (e : h + z = o)
    (l : |x * τ (Rough.shift o χ) - y| ≤ m * δ) : |w * ((c * (u / a) * x) • (τ ∘ₗ Rough.shift z)) (Rough.shift h χ) - c * m' * (y / m)| ≤ c * m' * δ := by
  rw [LinearMap.smul_apply, LinearMap.comp_apply, show Rough.shift z (Rough.shift h χ) = Rough.shift o χ from funext fun _ => congrArg χ (by rw [← e]; module), smul_eq_mul,
    show w * (c * (u / a) * x * τ (Rough.shift o χ)) - c * m' * (y / m) = c * m' / m * (x * τ (Rough.shift o χ) - y) by rw [← weight]; field_simp]
  grw [abs_mul, l, abs_of_nonneg (by positivity)]; exact le_of_eq (by field_simp)

structure Fibres.Finer.FibreRefinement.DensityRay.IsIn (α β : ℕ) (𝒯 : Deg H → Set (Transport.Test H)) : Prop where
  whole (i) : ∃ a b : ℕ, ω.u i + ω.p i = (β + 1) * 2 ^ a ∧ ω.u i = (α + 1) * 2 ^ b
  mem (i) : (ω.p i * ω.u i) • θ (ω.depth i) (ω.storey i) ∈ 𝒯 (long h 0 z z' ω.u ω.p i)

theorem Fibres.Finer.FibreRefinement.DensityRay.IsIn.sum {α β} (k : ω.IsIn α β 𝒯) (cv : IsConvex h.1) {V : Prime.Ends.Wide Y H} {Z} {J : Fin (d + 1) → _} {Q : Y'.Cx H} {w η δ δ' y ε : ℝ}
    {x : Fin (d + 1) → ℝ} {A U : ∀ r, Summit.Generic.Part ((Fibres.Finer.FibreRefinement.leftMap Y H (J r)).res V)} (top : ∀ r a, (A r).row a = ⊤) (rows : ∀ r, (U r).row = Z)
    (has : ∀ r : Fin (d + 1), HasRoundings (V := V) Z (J r) h z z' (o + (d + 2 + r.1) • h) α β 𝒯 (w • Q.obj.chi) η δ)
    (worth : ∀ (r : Fin (d + 1)) ⦃ν⦄, Tendsto ν (𝓝[>] 0) (𝓝 0) → ∀ᶠ i in ω.𝒰, ∀ T : Rounded Y (long h 0 z z' ω.u ω.p i) η ν,
      Fibres.Finer.Mirrors T (ω.ray.weight i) (A r) (U r) (o + (d + 2 + r.1) • h) → |x r - ω.p i * ω.u i * θ (ω.depth i) (ω.storey i) T.chi| ≤ δ')
    (near : Finally 𝒱 fun m j _ _ => |w * θ m j (Rough.shift o Q.obj.chi) - y| ≤ ε) :
    |∑ r, Summit.Generic.twistWeights d (d + 2) r * x r - y| ≤ (∑ r, |Summit.Generic.twistWeights d (d + 2) r|) * (δ' + δ) + ε := by
  have each (r : Fin (d + 1)) : ∀ᶠ i in ω.𝒰, |x r - (w • θ (ω.depth i) (ω.storey i)) (Rough.shift (o + (d + 2 + r.1) • h) Q.obj.chi)| ≤ δ' + δ := by
    obtain ⟨ν, lim, all⟩ := has r
    filter_upwards [all ω.ray k.whole (top r) (rows r), worth r lim]; rintro i ⟨T, mirrors, close⟩ worth
    replace close := close _ (k.mem i); rw [map_smul, map_smul] at close
    exact (abs_sub_le ..).trans (add_le_add (worth T mirrors) close)
  obtain ⟨i, each, near⟩ := ((eventually_all.2 each).and (ω.follows near)).exists
  refine (abs_sub_le ..).trans (add_le_add ?_ near)
  rw [← smul_eq_mul w, ← LinearMap.smul_apply, ← sum_twists _ Q cv o (d + 2), ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun r _ => by grw [← mul_sub, abs_mul, each r])

end

namespace Main.Choices
open Fibres (polars)
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent GaussianFoundations.Integers Powers Closed
variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs)

variable {C} in
set_option maxHeartbeats 1600000 in
theorem Frame.exists_densityRay {Q H} (F : C.Frame Q H) {W : Stage F.frame} (S : Products.Generic.Site W) {k : Option (Fin 2)} {n} {b h z z' o : Deg H} {α β : ℕ} {y K c t A : ℝ} {U}
    {𝒱 : Ultrafilter ℕ} {w : Prime.Weight C.Λ} {μ : ℕ → _} [∀ m, MeasureTheory.IsProbabilityMeasure (μ m)] {θ} {ρ : C(w.zone.Space, ℝ)} (cutoff : ∀ v, |ρ v| ≤ 1)
    (top : ↑𝒱 ≤ (atTop : Filter ℕ)) (t0 : 0 < t) (A0 : 0 < A)
    (norm : HasNorm C.top (C.scaledDominatedCellTests a k y K (c * (4 / t ^ (C.factorParameters a k).lines.length)) H) U ∅ b A) (poles : b.1 = C.poles)
    (am : Transport.IsAmple (C.top.self.all.rich H) h) (has : IsConvex (h.1 - U)) (lines : ∀ i, k.getD i = i → IsConvex (h.1 - (t * F.N n) • C.farPoints i))
    (fast : (β + 1) • z = F.frame.deg (S.L.up 1) n) (slow : (α + 1) • z' = F.frame.deg (Dir.slow.by 1) n) (slab : ∀ z ∈ tsupport w.ψ, |GaussianFoundations.Flow.pos _ z| ≤ y) (K0 : 0 ≤ K)
    (dom : Transport.Dom (C.top.self.all.rich H) (K • h) o)
    (eq : ∀ m j, θ m j = (c * (W.unit n / ((α + 1) * (β + 1))) * (F.area S n * F.N n ^ (C.factorParameters a k).lines.length)) • (C.meanTest a k H w ρ (μ m) j ∘ₗ Rough.shift o)) :
    ∃ ω : DensityRay C.top 𝒱 h z z' θ A, ω.IsIn α β (C.scaledDominatedCellTests a k y K (c * (4 / t ^ (C.factorParameters a k).lines.length)) H) := by
  obtain ⟨𝒰, u, p, ray, whole, follows⟩ := Fibres.Finer.FibreRefinement.exists_dyadic 𝒱 top α β
  have nef (g) := F.frame.convex_deg g n
  have split (i) : long h 0 z z' u p i = h + (((u i + p i) / (β + 1)) • F.frame.deg (S.L.up 1) n + (u i / (α + 1)) • F.frame.deg (Dir.slow.by 1) n) := by
    rw [long, ← fast, ← slow]; simp [Fibres.Finer.FibreRefinement.twists]; match_scalars <;> field_simp
  have pos (i) : 0 < (u i + p i) / (β + 1) ∧ 0 < u i / (α + 1) := have ⟨_, _⟩ := ray.pos i; ⟨by positivity, by positivity⟩
  have more (i) {V} (k : IsConvex (h.1 - V)) : IsConvex ((long h 0 z z' u p i).1 - V) := by
    rw [split, Submodule.coe_add, add_sub_right_comm]; exact k.add (((nef _).const_mul (pos i).1.le).add ((nef _).const_mul (pos i).2.le))
  have mem (i m j) : (p i * u i) • θ m j ∈ C.scaledDominatedCellTests a k y K (c * (4 / t ^ (C.factorParameters a k).lines.length)) H (long h 0 z z' u p i) := by
    obtain ⟨⟨u0, p0⟩, w0⟩ := And.intro (ray.pos i) (W.pos n)
    have step : IsConvex (K • (long h 0 z z' u p i - h)).1 := (more i (V := h.1) (by rw [sub_self]; exact .zero)).const_mul K0
    refine Set.mem_of_eq_of_mem ?_ (F.mem_scaledDominatedCellTests a S (μ := μ m) (j := j) (o := o) (r := p i / (β + 1) * (u i / (α + 1)) * t ^ (C.factorParameters a k).lines.length / 4 * W.unit n) cutoff (pos i).1 (pos i).2
      t0 (by rw [split, add_sub_cancel_right]; exact am.nef) (more i <| lines · ·) (by rw [abs_of_pos (by positivity)]; gcongr; linarith only [u0]) slab
      ⟨by rw [show K • long h 0 z z' u p i + o = K • h + o + K • (long h 0 z z' u p i - h) by module]; exact add_mem dom.1 (by exact step),
        by rw [show K • long h 0 z z' u p i - o = K • h - o + K • (long h 0 z z' u p i - h) by module]; exact add_mem dom.2 (by exact step)⟩)
    rw [eq, smul_smul, smul_smul]; exact congrArg (· • _) (by field_simp)
  obtain ⟨⟨r, r0, round⟩, s, long⟩ := And.intro am (F.exists_long S poles n)
  obtain ⟨e, e0, le⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop s)).exists
  refine ⟨⟨ray, _, _, follows, A0, _, U, b, r, fun i => u i / ((α + β + 1) * e * r), norm, poles ▸ (C.lifting_place 0).pulls C.convex_poles, r0,
    (tendsto_atTop.2 fun x => ray.eventually (q := fun m _ => x ≤ m) ((eventually_ge_atTop x).mono fun _ l => .of_forall fun _ => l)).atTop_div_const (by positivity),
    .of_forall fun i => ⟨more i has, ?_, mem ..⟩⟩, whole, fun _ => mem ..⟩
  obtain ⟨u0, p0⟩ := ray.pos i
  have small {x y : ℝ} (p : u i ≤ x) (q : 0 < y) (l : y ≤ α + β + 1) : 0 ≤ x / y - u i / ((α + β + 1) * e) * s := by
    grw [← p, le, l]; exact le_of_eq (by field)
  refine (congrArg (fun a : Deg H => IsConvex a.1) (show h - r • Tests.Space.polar H + (u i / ((α + β + 1) * e)) • (s • (F.frame.deg (S.L.up 1) n + F.frame.deg (Dir.slow.by 1) n) - b) +
    (((u i + p i) / (β + 1) - u i / ((α + β + 1) * e) * s) • F.frame.deg (S.L.up 1) n + (u i / (α + 1) - u i / ((α + β + 1) * e) * s) • F.frame.deg (Dir.slow.by 1) n) = _ by
      rw [split]; match_scalars <;> field)).mp ?_
  exact (IsConvex.add (u := (h - r • Tests.Space.polar H).1) round (long.const_mul (by positivity))).add (((nef _).const_mul (small (by linarith only [p0]) (by positivity) (by simp))).add
    ((nef _).const_mul (small le_rfl (by positivity) (by simp))))

set_option maxHeartbeats 1600000 in
theorem exists_firstMeans (A : C.FilterPositions) {q : ℕ} (large : C.dim < q) : ∃ D ≥ (0 : ℝ), ∀ Q : Fin 2 → C.T.P → ℝ,
    (∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q 1)) → ∀ {𝓛} (_ : A.FarTestFamily a 𝓛), ∀ᶠ H in polars C.Top,
    ∀ (F : C.Frame Q H) {E : Stage F.frame} {h : Prime.Ends.Ready E} {ν ν'} (J : Job h ν ν') {g : F.ι → Deg H}, J.M.q = q → F.frame.Tiny g → (∀ n, IsConvex (g n).1) →
    ∀ k ≤ J.ω.q, ∀ κ > 0, ∀ μ, ∀ ε > (0 : ℝ), ∀ᶠ n in F.frame.𝒰,
      ∀ ⦃V⦄ ⦃s : ℝ⦄ ⦃c v : Deg H⦄ ⦃α m : ℕ⦄ ⦃φ⦄, Transport.IsThick V → Rough.IsTame (F.frame.deg 1 n) κ (μ * ((h.stage.pow ν').pow ν).unit n) V →
      (∀ j ∈ Set.Icc 1 J.M.q, ∀ᶠ i in atTop, FormsAsCovers.Tests.Mods.row V (F.frame.deg ((J.site.row J.M j).far i) n) ≤ s * J.m * J.site.unit n i) →
      (C.top.val m · φ) = (c + α • v - F.frame.deg J.g n).1 → (α + 1) • v = F.frame.deg (Dir.slow.by 1) n →
      ∀ {L Ω : Lin} [World L] [GaussianFoundations.Sheaves L] [Places L] [Tensor Ω] [Complete Ω] [Products Ω] {R} {𝕜 : SubField Ω} [Grand.Volume.Exact 𝕜] [Prime.Wild 𝕜] {σ}
        (hosts : Prime.ContainsCurveConstants (L := C.L) (L' := L) R 𝕜 σ) (w : Prime.Weight C.Λ) {rows shared count apart} {I : Type} [Countable I] {𝒰 : Ultrafilter I}
        (cell : ((hosts.banded w.zone).ground (rows := rows) (shared := shared) count apart).Cell 𝒰) {j} {ρ : C(w.zone.Space, ℝ)} {τ : ℝ}, (C.tower.towerLevels.C j).Carries w.ψ →
        (∀ z ∈ tsupport w.ψ, |GaussianFoundations.Flow.pos _ z| ≤ |A.y₁| + 1) → (∀ v, |ρ v| ≤ 1 ∧ |ρ v - 1| ≤ τ) → Finally (hyperfilter ℕ) fun depth i _ _ =>
        |F.area J.site n * F.N n ^ (C.factorParameters a (some 1)).lines.length * C.meanTest a (some 1) H w ρ ((hosts.banded w.zone).length (cell.slow depth)) i
            (Rough.shift (c + k • J.𝔥 n + g n) V.obj.chi) -
          w.mean hosts (F.solution a (J.site.add (Steps.tick .one J.ω.q k)) (some 1) j n V ∘ (C.tower.towerLevels.C j).q) cell.slow| ≤
            J.m * (w.gapAt hosts C.tower.towerLevels.C (D * s + 1) j cell.slow + 3 * ε + τ * (D * s + 1)) := by
  have q0 : 0 < q := by omega
  obtain ⟨D, D0, all⟩ := C.exists_means a (some 1) A (t := (q : ℚ≥0)⁻¹) (by positivity) (Nat.cast_inv_le_one q) q.cast_nonneg
  refine ⟨D, D0, fun Q exceeds 𝓛 Φ => (all Q (fun _ (e : 1 = _) => e ▸ exceeds) Φ.first).mono ?_⟩
  intro H all F E h ν ν' J g mesh small cv k le κ κ0 μ ε ε0
  have under {x : ℚ≥0} (l : x ≤ 1) (i) : (Dir.one.by x i : ℝ) ≤ q * Steps.tick .one q 1 i := by cases i <;> simp [Dir.by, q0.ne']; exact mod_cast l
  obtain ⟨θ, θ0, all⟩ := all F J.site (e := Steps.tick .one J.ω.q k) (o := Steps.tick .one q 1) (p := Steps.tick .one q 1) (under (div_le_one_of_le₀ (mod_cast le) zero_le))
    (under (div_le_one_of_le₀ (mod_cast q0) zero_le)) (fun _ (e : 1 = _) => by simp [← e, Dir.by]) κ κ0 μ J.m J.pos.1 ε ε0
  refine all.mp ((tiny_add (J.tiny.1.nsmul k) small θ θ0).mono ?_)
  intro n tiny all V s c v α m φ thick tame sizes unit slow L Ω _ _ _ _ _ _ R 𝕜 _ _ σ hosts w rows shared count apart I _ 𝒰 cell j ρ τ on slab cutoff
  refine (all (c := c + k • J.𝔥 n + g n) (g := k • J.e n + g n + (c + α • v - F.frame.deg J.g n)) (x := α / (α + 1)) thick tame (fun j l => ?_)
    (IsConvex.add (IsConvex.add ((Summit.convex C.Top).Convex.nsmul_mem (J.tiny.2 n).1 k) (cv n)) (unit ▸ Divisors.unit_mem (C.top.unit m φ))) ?_ ?_ hosts w cell on slab cutoff).mono
      fun _ k => k.mono fun _ k _ _ => .of_forall fun _ => k
  · rw [show Steps.tick .one q 1 + j • Steps.tick .one q 1 = Steps.tick .one J.M.q (j + 1) by
      rw [mesh]; ext1 i; cases i <;> simp [Dir.by]; ring]
    exact sizes (j + 1) ⟨by omega, by omega⟩
  · rw [sub_add_eq_sub_sub, sub_eq_add_neg]; exact tiny.2.add ((congrArg (IsConvex <| -·) unit).mp (Divisors.unit_mem (neg_mem (C.top.unit m φ))))
  rw [show F.frame.deg (Dir.slow.by (α / (α + 1))) n = (α / (α + 1) : ℝ) • F.frame.deg (Dir.slow.by 1) n by simp only [Lat.Frame.deg_by]; push_cast; module, ← slow]
  simp only [J.step, Lat.Frame.deg_add, Lat.Frame.deg_by]; push_cast; match_scalars <;> field

end Main.Choices
end FormsAsCovers.Summit
