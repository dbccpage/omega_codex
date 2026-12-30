import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.ClosureProperties

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Algebra ℚ R] [Module ℝ G] {A : Rich 𝔸}

structure Setup (A : Rich 𝔸) (R : Type) [Ring R] [BigLength R] where
  h : G
  (a b N : ℕ)
  C : ℝ
  σ : Stability (𝔸.Mod R)
  κ : Kind 𝒜
  t : 𝔸.Mod R → ℝ
  w : IsWindow A h a b N C σ
  big : 10 ^ 12 ≤ C

namespace Setup
variable (s : Setup A R) {M M' : GrMod 𝒜 (Spaces R)} {X Y Z : 𝔸.Mod R} {η η' : ℝ → ℝ} {e ε : ℝ}

class Good : Prop where
  small : s.κ.Small A ((2 * s.C)⁻¹ • s.h)
  add : s.κ.IsAdditive s.h s.t

abbrev Bounds (η : ℝ → ℝ) (ε : ℝ) : Prop := s.κ.Bounds s.h s.t ((4 * s.C) • ((4 * s.C) • (η + η) + η)) ε

def ν (X : 𝔸.Mod R) : ℝ := 5050 * s.C * s.σ.proj 0 X + s.t X

abbrev Onto (M : GrMod 𝒜 (Spaces R)) : Prop := ∀ y ∈ s.κ.unit, Epi (M.act (s.a • s.h - y.g) (s.a • s.h) y.x)

structure Probe (η : ℝ → ℝ) (M : GrMod 𝒜 (Spaces R)) where
  {Q : 𝔸.Mod R}
  {Z : GrMod 𝒜 (Spaces R)}
  u : Z ⟶ M
  v : Z ⟶ coh 0 Q
  band : Band s.σ Q
  has : s.κ.Has s.h Q
  deep : s.κ.Under s.h η Q
  spans : Spans s.σ (At 𝔸 R (s.a • s.h)) (A := Q) (v.app (s.a • s.h))
  onto : s.Onto Z

variable {s} in
def Probe.value (p : s.Probe η M) : ℝ := s.ν p.Q - s.C ^ 3 * len (p.Z.obj (s.b • s.h)) + s.C ^ 3 * (s.C + 1) * rank (p.u.app (s.a • s.h))

def lengths (M : GrMod 𝒜 (Spaces R)) : ℝ := s.C ^ 3 * (s.C + 1) * len (M.obj (s.a • s.h)) - s.C ^ 3 * len (M.obj (s.b • s.h))

theorem C_pos : 0 < s.C := one_pos.trans_le s.w.one_le

variable [good : s.Good]

theorem small : s.κ.Small A ((2 * s.C)⁻¹ • s.h) := good.1

theorem ν_add (t : IsExt X Y Z) (x : s.κ.Has s.h X) (y : s.κ.Has s.h Y) (z : s.κ.Has s.h Z) : s.ν Y = s.ν X + s.ν Z := by
  simp only [ν, good.2 t x y z, s.σ.proj_additive 0 t]; ring

theorem ν_zero : s.ν 0 = 0 := by
  have z : s.κ.Has s.h (0 : 𝔸.Mod R) := .zero (isZero_zero _)
  linarith [s.ν_add (.id_zero 0 (isZero_zero _)) z z z]

theorem exists_partialMap_to_deepComplex (v : M ⟶ coh 0 Y) (band : Band s.σ Y) (has : s.κ.Has s.h Y) (deep : s.κ.Under s.h η Y) (onto : s.Onto M) :
    ∃ (p : s.Probe ((4 * s.C) • η) M) (W : _) (i : p.Q ⟶ Y) (q : Y ⟶ W), IsTri i q ∧ Band s.σ W ∧ s.κ.Has s.h W ∧ s.κ.Under s.h ((4 * s.C) • η) W ∧
      p.u ≫ v = p.v ≫ cohMap i ∧ IsIso (p.u.app (s.a • s.h)) ∧ Mono (p.u.app (s.b • s.h)) := by
  obtain ⟨T, spans⟩ := (s.w.isRow (nef_sub s.w.ample.nef s.w.order.2.1)).exists_span s.w.complete band (v.app (s.a • s.h))
  obtain ⟨Z, j, u, comm, e, mono, iso⟩ := s.w.restrict T
  have kill : v.app (s.a • s.h) ≫ (cohMap T.q).app _ = 0 := T.kill
  have i := iso _ (by simp) kill
  have loose := s.w.loose_span s.small.2 T (fun y m => s.w.zero_earlier (v ≫ cohMap T.q) T.above.mono (nef_sub s.w.ample.nef s.w.order.2.1) kill (s.small.2 y m))
    has.loose spans onto
  replace spans : Spans s.σ (At 𝔸 R (s.a • s.h)) (A := T.A) (u.app _) := spans.mono fun p z => zero_of_epi_comp (j.app _) (by rwa [e, Category.assoc] at z)
  obtain ⟨x, z⟩ := s.w.has_of_gap s.small T.tri.isExt has loose T.below T.above
  have γ := s.w.under_cut T.tri.isExt T.below.mono T.above deep
  refine ⟨⟨j, u, (T.inPhaseInterval_sub_and_quotient band).1, x, γ.1, spans, fun y m => ?_⟩, _, _, _, T.tri, (T.inPhaseInterval_sub_and_quotient band).2, z, γ.2, comm, i, mono⟩
  have := z.inverts (s.a • s.h) y m; have := onto y m
  have := iso (s.a • s.h - y.g) (by simpa using s.small.2 y m) (zero_of_comp_mono ((coh 0 T.Z).act _ (s.a • s.h) y.x)
    (((v ≫ cohMap T.q).comm ..).symm.trans ((_ ≫= kill).trans comp_zero)))
  rw [← epi_comp_iff_of_isIso _ (j.app _), j.comm]; infer_instance

theorem value_le (narrow : s.σ.Between (-(1 / 5)) (1 / 5) Y) (has : s.κ.Has s.h Y) (deep : s.κ.Under s.h η Y) (reg : ∀ n ∈ Icc 1 s.N, irreg Y (n • s.h) ≤ e)
    (bound : s.Bounds η ε) (p : s.Probe η (coh 0 Y)) : p.value ≤ s.ν Y + s.lengths (coh 0 Y) + s.C ^ 3 * (s.C + 1) * e + 4 * ε := by
  have c0 := s.C_pos; have big := s.big
  have e0 := (Frame.irreg_nonneg ..).trans (reg 1 (mem_Icc.2 (by have := s.w.order; omega)))
  obtain ⟨q, W, i, _, t, w, -, -, comm, _, _⟩ := s.exists_partialMap_to_deepComplex (p.u ≫ cohMap biprod.inl + p.v ≫ cohMap biprod.inr) (narrow.mono.biprod p.band) (has.sum p.has)
    (deep.of_le p.deep fun _ m => m.le_add (.biprod Y p.Q)) p.onto
  have fst : q.v ≫ cohMap (i ≫ biprod.fst) = q.u ≫ p.u := by rw [cohMap_comp, ← reassoc_of% comm]; simp [-cohMap_comp, ← cohMap_comp]
  have snd : q.v ≫ cohMap (i ≫ biprod.snd) = q.u ≫ p.v := by rw [cohMap_comp, ← reassoc_of% comm]; simp [-cohMap_comp, ← cohMap_comp]
  obtain ⟨d, hd⟩ : ∃ d, d = len ((coh 0 Y).obj (s.a • s.h)) - rank (p.u.app (s.a • s.h)) + e := ⟨_, rfl⟩
  have ed : e ≤ d := by linarith [rank_le_tgt (p.u.app (s.a • s.h))]
  have key {x} (l : d ≤ x) := s.w.key (η := x) q.v (i ≫ biprod.fst) (fun n m => by linarith only [reg n m, ed, l]) (by
    rw [← GrMod.comp_app, fst, GrMod.comp_app, rank_epi_comp]; linarith only [l, hd, e0])
  have later := (key le_rfl).1; have sub := len_le_of_mono (q.u.app (s.b • s.h))
  obtain ⟨x, hx⟩ : ∃ x, x = len (p.Z.obj (s.b • s.h)) - len ((coh 0 Y).obj (s.b • s.h)) + (s.C + 1) * d := ⟨_, rfl⟩
  have dx : d ≤ x := by linarith only [hx, later, sub]
  obtain ⟨O, j, z, low, near⟩ := (key dx).2 q.band.1.mono narrow.1.mono (by linarith only [hx, sub, ed, e0, mul_nonneg c0.le (e0.trans ed)])
  have m := mass_cones_le s.σ narrow p.band t.isExt w.1 j (i ≫ biprod.fst) (i ≫ biprod.snd) (q.spans.below (tri_cone j) low.mono z) <|
    p.spans.below (tri_cone _) low.mono <| by
      obtain ⟨k, e⟩ := (tri_cone j).desc ((i ≫ biprod.snd) ≫ toCone (j ≫ i ≫ biprod.snd)) ((Category.assoc ..).symm.trans (tri_cone _).zero)
      refine zero_of_epi_comp (q.u.app _) (?_ : (q.u ≫ p.v ≫ cohMap _).app (s.a • s.h) = 0)
      rw [← reassoc_of% snd, ← cohMap_comp, ← e]; simp [reassoc_of% z]
  have h₁ := (neg_le_abs _).trans (s.w.test_cone s.small good.2 bound (i ≫ biprod.fst) q.has has q.band narrow.mono q.deep deep)
  have h₂ := (le_abs_self _).trans (s.w.test_cone s.small good.2 bound (i ≫ biprod.snd) q.has p.has q.band p.band q.deep p.deep)
  grw [near] at m
  have k₂ := mul_le_mul_of_nonneg_right big (mul_nonneg (sq_nonneg s.C) (e0.trans (ed.trans dx)))
  subst hx hd; unfold Probe.value ν lengths
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left m c0.le, k₂]

theorem le_value (narrow : s.σ.Between (-(1 / 5)) (1 / 5) Y) (has : s.κ.Has s.h Y) (deep : s.κ.Under s.h η Y) (reg : ∀ n ∈ Icc 1 s.N, irreg Y (n • s.h) ≤ e)
    (bound : s.κ.Bounds s.h s.t ((4 * s.C) • η) ε) : ∃ p : s.Probe ((4 * s.C) • η) (coh 0 Y), s.ν Y + s.lengths (coh 0 Y) ≤ p.value + 5051 * 145 * s.C ^ 2 * e + ε := by
  have c0 := s.C_pos
  obtain ⟨p, W, i, q, t, w, k, γ, comm, _, _⟩ := s.exists_partialMap_to_deepComplex (𝟙 _) narrow.mono has deep fun y m => have := has.inverts (s.a • s.h) y m; inferInstance
  have z : (cohMap q).app (s.a • s.h) = 0 := zero_of_epi_comp (p.u.app _) (by rw [Category.comp_id] at comm; simp [comm, app_comp_app t])
  have m := s.w.quot_le t p.band.2 narrow.1.mono w.1 reg (by
    rw [z, RamanujanBound.rank_zero]; exact (Frame.irreg_nonneg ..).trans (reg 1 (mem_Icc.2 (by have := s.w.order; omega))))
  refine ⟨p, ?_⟩
  rw [s.ν_add t.isExt p.has has k, Probe.value, lengths, rank_of_epi, ν.eq_1 s W]
  grw [len_le_of_mono (p.u.app (s.b • s.h)), s.σ.proj_le, s.σ.norm_Z_le, le_abs_self (s.t W), bound k γ, s.w.le_mass, m]
  linarith only

variable {s} in
abbrev Probe.map (p : s.Probe η M) (f : M ⟶ M') : s.Probe η M' := { p with u := p.u ≫ f }

theorem value_map (p : s.Probe η M) (f : M ⟶ M') : p.value ≤ (p.map f).value + s.C ^ 3 * (s.C + 1) * (len (M.obj (s.a • s.h)) - rank (f.app (s.a • s.h))) := by
  have := s.C_pos
  simp only [Probe.value, GrMod.comp_app]
  linarith only [mul_le_mul_of_nonneg_left (rank_sylvester (p.u.app (s.a • s.h)) (f.app _)) (show 0 ≤ s.C ^ 3 * (s.C + 1) by positivity)]

theorem value_le_len (bound : s.Bounds η ε) (p : s.Probe η M) : p.value ≤ s.C ^ 3 * (s.C + 1) * len (M.obj (s.a • s.h)) + 4 * ε := by
  have z a : len ((coh 0 (0 : 𝔸.Mod R)).obj a) = 0 := ((len_le_row ..).trans (isSize_row a).zero.le).antisymm (len_nonneg _)
  grw [s.value_map p (0 : M ⟶ coh 0 (0 : 𝔸.Mod R)), s.value_le (.zero (isZero_zero _)) (.zero (isZero_zero _))
    (fun θ m => (Kind.gauge_zero (isZero_zero _)).trans_le ((Kind.gauge_nonneg m.1).trans (p.deep θ m))) (fun n _ => (irreg_le_row ..).trans (isSize_row _).zero.le) bound]
  simp [ν_zero, lengths, z, add_comm]

end Setup

end FormsAsCovers.Summit.Robustness.Ranks
