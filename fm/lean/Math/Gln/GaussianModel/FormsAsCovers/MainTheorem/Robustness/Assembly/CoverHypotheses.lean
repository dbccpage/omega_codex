import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.Degrees
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.LinkedInteriors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.BoundaryBoundsPolytope

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Far.Halves Set Covers Polytopes
open Grand.Variety (late)
open scoped Grand.Volume
variable {P : Type} [Divisors P] {d n N k K : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex} [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far : Bool} {E : Middle.Scene c.toSetup X N far}
  {b : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε θ : ℝ} (p : PolarisationData D H) (A : Covers.Setting E H b T k 𝓣 ε) (S : E.I × ℕ → ℝ)

structure IsRun : Prop where
  scene : E.Q = D.π ∘ c.Θ.Q D.χ ∧ E.f = D.hosts.fn
  j : A.j₀ = p.j
  Z (q : E.I × ℕ) : (A.r q).Z = S q • p.Z
  polar (q : E.I × ℕ) : (A.g q).p = p.Q + p.h + S q • p.Z
  top (i : E.I) : Tendsto (S ⟨i, ·⟩) late atTop
  x : A.x = b.T
  y : A.y = 2 * b.T
  levels (i : E.window) : A.level i - A.y ∈ Icc (1 : ℝ) N

namespace IsRun
variable {p A S} (h : IsRun p A S)
include h

theorem Q (q) : (A.r q).Q = p.Q := Subtype.ext (by rw [← A.eqQ, h.scene.1, h.j]; rfl)

theorem large (M : E.I → ℝ) : ∀ᶠ q in E.T.𝒰, M q.1 ≤ S q := E.nested _ (.of_forall fun i => (h.top i).eventually_ge_atTop (M i))

omit h in
def window (h : IsRun p A S) (q) : Covers.Window (A.g q) b.T := A.window q (v := p.ϑ (E.clock.term q.1)) (D.flat_unit _) h.x.ge ((le_mul_of_one_le_left b.mem.1.le one_le_two).trans h.y.ge)

theorem isPolar (j) : InteriorAlongRays.IsPolar D.χ c.Θ D.π E.T.𝒰 (A.cover h.window j) p.j ((p.r : ℝ) • majorant) p.Z (E.clock.term ·.1) (E.clock.idx ·.1) where
  e q := (congrArg (·.1 - _) (h.Q q)).trans (D.sub_unit ..)
  runs := (Covers.Setting.runs E).term.mono_right Nat.hyperfilter_le_atTop
  later := (Covers.Setting.runs E).later fun _ => p.j
  grows := by
    obtain ⟨x, x0, big⟩ := ((eventually_gt_atTop 0).and (((Data.polarises p.base).tendsto p.cQ one_pos 0).eventually_const_lt (u := 0) (by simpa using p.vol_pos))).exists
    refine ⟨↑(p.Q + x • p.Z), Data.nonneg p.base, Data.negligible p.base X D.comes_legs, ⟨p.cQ.add (p.cZ.smul x0.le),
      add_nonneg (D.hosts.holds.nonneg _) (smul_nonneg x0.le (Data.nonneg p.base)), by simpa using (div_pos_iff_of_pos_right (by positivity)).1 big⟩,
      fun M => (h.large fun i => x + M (E.clock.term i) (E.clock.idx i)).mono fun q l => ?_⟩
    change _ ≤ ((A.r q).Q + (A.r q).Z).1
    rw [h.Q, h.Z, Submodule.coe_add, add_assoc]
    exact add_le_add le_rfl ((add_smul ..).ge.trans (smul_le_smul_of_nonneg_right l (Data.nonneg p.base)))

theorem vol : ∃ κ, ∀ᶠ q in E.T.𝒰, X.vol (A.g q).p ≤ κ * X.vol (A.g q).u := by
  obtain ⟨C, z, l⟩ := p.isLate.below (A := p.h.1) p.ample.nef
  obtain ⟨U, m, one⟩ := l 1 one_pos
  obtain ⟨x, -, two⟩ := Data.deep p.base U m
  refine ⟨(1 + C) ^ d, (h.large fun _ => x / C).mono fun q l => ?_⟩
  rw [← X.vol_smul (A.g q).cu (by positivity)]
  refine Summit.Model.Effective.vol_le (((one.add two).add (.of_convex ((p.cZ.smul (sub_nonneg.2 ((div_le_iff₀ z).1 l))).add
    ((cvx (A.r q).ample).smul (x := 1 + C) (by positivity))))).mono (le_of_eq ?_)) (A.g q).cp ((A.g q).cu.smul (by positivity))
  rw [h.polar, (A.r q).eq, h.Q, h.Z]; push_cast; module

theorem keeps {t t' : ℚ} {f : ℕ → X.F} (pos : 0 < θ) (src : t ∈ 𝓣) (tgt : t' ∈ 𝓣) (key : ∀ᶠ i in late, IsKey X p.Q p.Z θ (t' - t) (f i))
    (respects : ∀ᶠ q in E.T.𝒰, ∀ x ∈ Icc 0 b.K, Respects (A.g q).p (A.R q) (2 * θ) ε ((t - b.T) • p.Q + x • S q • p.Z) ((t' - b.T) • p.Q + x • S q • p.Z)
      (Variety.ev^[7] (f (E.clock.term q.1)))) : A.Keeps θ t t' f := by
  refine ⟨src, tgt, E.nested _ ((E.free.relative.lattices.runs.term.eventually key).mono fun i k => ((h.top i).eventually (k.eventually p.cQ p.cZ pos)).mono fun m k => ?_),
    respects.mono fun q k x m => ?_⟩
  · rw [h.Q]; exact k _ ((cvx (A.r (i, m)).ample).congr (by rw [(A.r _).eq, h.Q, h.Z]; module))
  rw [h.y] at m; rw [h.x, h.Q, h.Z]; exact k x ⟨by linarith only [m.1], by linarith only [m.2, b.mem.1]⟩
end IsRun

variable (D K) in
theorem exists_close {x η : ℝ} (mem : x ∈ Ioc (0 : ℝ) K) (pos : 0 < η) : ∃ ξ > 0, ∀ᶠ j in atTop, ∀ {H N far k b T 𝓣 ε} {E : Middle.Scene c.toSetup X N far} {p : PolarisationData D H}
    {A : Covers.Setting E H b T k 𝓣 ε} {S} (h : IsRun p A S), p.j = j → b.T ≤ ξ → b.η ≤ ξ → b.s ≤ 1 → K + d + 4 ≤ b.K → N + 1 ≤ K →
    (∀ w ∈ Icc (2 * b.T) 1, A.IsClose h.window D.unit K w x ξ) ∧ ∀ j, Inner.IsCover E.T.𝒰 (A.cover h.window j) K η := by
  obtain ⟨ξ, ξ0, offsets⟩ := InteriorAlongRays.exists_offsets c.Θ D.shtukas D.toModel (mem.1.trans_le mem.2) mem.1
  obtain ⟨y, fits, y0, le⟩ := ((Covers.eventually_fits X K pos).and (Ioc_mem_nhdsGT ξ0)).exists
  obtain ⟨_, complex⟩ := (Covers.eventually_complex X).exists
  refine ⟨y, y0, (offsets.and (InteriorAlongRays.eventually_edge c.Θ D.shtukas D.toModel)).mono ?_⟩
  rintro _ ⟨offsets, edge⟩ H N far k b T 𝓣 ε E p A S h rfl low small short wide few
  obtain ⟨_, vol⟩ := h.vol
  replace few : (N + 1 : ℝ) ≤ K := mod_cast few
  refine ⟨fun w m => ⟨⟨h.scene.2 ▸ D.unit_mem, ?_⟩, fun _ => rfl, fun _ => sub_sub_cancel .., D.flat_unit, mem, (offsets (h.isPolar true)).le fun q v => ?_, h.x ▸ ⟨b.mem.1.le, low⟩,
    by linarith only [wide, d.cast_nonneg (α := ℝ)], m.1, fun i => ⟨m.2.trans (h.levels i).1, by linarith only [(h.levels i).2, few]⟩⟩, fun j =>
      Covers.isCover (fun q => (A.S q).toLevel) _ j h.window vol pos (.of_forall fun q => (complex (A.S q).toLevel _ j).elim fun _ e => fits _ e small short wide) (edge (h.isPolar j))⟩
  · rw [h.scene.1]; exact (Covers.Setting.runs E).eventually (p := fun i j => D.unit i ≤ D.π (c.Θ.Q D.χ j)) (.of_forall D.eventually_unit)
  refine sub_le_sub_right (add_le_add (le_of_eq ?_) ?_) _
  · rw [h.j, h.scene.1]; rfl
  rw [h.j, h.scene.1]; exact mul_le_mul_of_nonneg_right le (c.Θ.Q_nonneg D.χ _ _)

end FormsAsCovers.Summit.Robustness.Whole
