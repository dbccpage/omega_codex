import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RankExtension

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Values

open Ranks hiding Setup
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Algebra ℚ R] [Module ℝ G] {A : Rich 𝔸}

structure IsClass (σ : Stability (𝔸.Mod R)) (mem : 𝔸.Mod R → Prop) : Prop where
  zero : mem 0
  sum {X Y : 𝔸.Mod R} : mem X → mem Y → mem (X ⊞ Y)
  part {X Y Z : 𝔸.Mod R} : IsExt X Y Z → mem Y → Band σ X → Band σ Z → mem X ∧ mem Z
  cut {X : 𝔸.Mod R} {θ : ℝ} : |θ| ≤ 1 / 5 → mem X → mem (σ.lo θ X) ∧ mem (σ.hi θ X)

structure Setup (A : Rich 𝔸) (R : Type) [Ring R] [BigLength R] where
  h : G
  (a b N : ℕ)
  C : ℝ
  σ : Stability (𝔸.Mod R)
  κ : Kind 𝒜
  t : 𝔸.Mod R → ℝ
  w : IsWindow A h a b N C σ
  big : 10 ^ 12 ≤ C
  mem : 𝔸.Mod R → Prop
  closed : IsClass σ mem

namespace Setup
variable (s : Setup A R) {M M' : GrMod 𝒜 (Spaces R)} {X Y Z : 𝔸.Mod R} {η η' : ℝ → ℝ} {e ε : ℝ}

class Good : Prop where
  small : s.κ.Small A ((2 * s.C)⁻¹ • s.h)
  add : s.κ.IsAdditive s.h s.t

def Under (η : ℝ → ℝ) (X : 𝔸.Mod R) : Prop := s.κ.Under s.h η X ∧ s.mem X

variable {s} in
theorem Under.sum (x : s.Under η X) (y : s.Under η' Y) : s.Under (η + η') (X ⊞ Y) := ⟨x.1.of_le y.1 fun _ m => m.le_add (.biprod ..), s.closed.sum x.2 y.2⟩

theorem under_zero (pos : ∀ θ ∈ Set.Icc 0 1, 0 ≤ η θ) : s.Under η 0 := ⟨fun θ m => (Kind.gauge_zero (isZero_zero _)).trans_le (pos θ m), s.closed.zero⟩

variable {s} in
theorem Under.zero (x : s.Under η X) : s.Under η 0 := s.under_zero fun θ m => (Kind.gauge_nonneg m.1).trans (x.1 θ m)

def Near (η η' : ℝ → ℝ) (ε : ℝ) : Prop := ∀ ⦃X Y Z⦄, IsExt X Y Z → s.κ.Has s.h X → s.κ.Has s.h Y → s.Under η X → s.Under η' Y →
  |s.t Y - s.t X| ≤ size s.h Z + ε

abbrev Bounds (η : ℝ → ℝ) (ε : ℝ) : Prop := s.Near ((4 * s.C) • (η + η)) η (2 * ε)

def ν (X : 𝔸.Mod R) : ℝ := 5050 * s.C * s.σ.proj 0 X + s.t X

abbrev Onto (M : GrMod 𝒜 (Spaces R)) : Prop := ∀ y ∈ s.κ.unit, Epi (M.act (s.a • s.h - y.g) (s.a • s.h) y.x)

structure Probe (η : ℝ → ℝ) (M : GrMod 𝒜 (Spaces R)) where
  {Q : 𝔸.Mod R}
  {Z : GrMod 𝒜 (Spaces R)}
  u : Z ⟶ M
  v : Z ⟶ coh 0 Q
  band : Band s.σ Q
  has : s.κ.Has s.h Q
  deep : s.Under η Q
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

theorem exists_testObject_isIso_and_mono (v : M ⟶ coh 0 Y) (band : Band s.σ Y) (has : s.κ.Has s.h Y) (deep : s.Under η Y) (onto : s.Onto M) :
    ∃ (p : s.Probe ((4 * s.C) • η) M) (W : _) (i : p.Q ⟶ Y) (q : Y ⟶ W), IsTri i q ∧ Band s.σ W ∧ s.κ.Has s.h W ∧ s.Under ((4 * s.C) • η) W ∧
      p.u ≫ v = p.v ≫ cohMap i ∧ IsIso (p.u.app (s.a • s.h)) ∧ Mono (p.u.app (s.b • s.h)) := by
  obtain ⟨T, spans⟩ := (s.w.isRow (nef_sub s.w.ample.nef s.w.order.2.1)).exists_span s.w.complete band (v.app (s.a • s.h))
  obtain ⟨Z, j, u, comm, e, mono, iso⟩ := s.w.restrict T
  have kill : v.app (s.a • s.h) ≫ (cohMap T.q).app _ = 0 := T.kill
  have i := iso _ (by simp) kill
  have loose := s.w.loose_span s.small.2 T (fun y m => s.w.zero_earlier (v ≫ cohMap T.q) T.above.mono (nef_sub s.w.ample.nef s.w.order.2.1) kill (s.small.2 y m))
    has.loose spans onto
  replace spans : Spans s.σ (At 𝔸 R (s.a • s.h)) (A := T.A) (u.app _) := spans.mono fun p z => zero_of_epi_comp (j.app _) (by rwa [e, Category.assoc] at z)
  obtain ⟨x, z⟩ := s.w.has_of_gap s.small T.tri.isExt has loose T.below T.above
  have γ := s.w.under_cut T.tri.isExt T.below.mono T.above deep.1
  have both := s.closed.part T.tri.isExt deep.2 (T.inPhaseInterval_sub_and_quotient band).1 (T.inPhaseInterval_sub_and_quotient band).2
  refine ⟨⟨j, u, (T.inPhaseInterval_sub_and_quotient band).1, x, ⟨γ.1, both.1⟩, spans, fun y m => ?_⟩, _, _, _, T.tri, (T.inPhaseInterval_sub_and_quotient band).2, z, ⟨γ.2, both.2⟩, comm, i, mono⟩
  have := z.inverts (s.a • s.h) y m; have := onto y m
  have := iso (s.a • s.h - y.g) (by simpa using s.small.2 y m) (zero_of_comp_mono ((coh 0 T.Z).act _ (s.a • s.h) y.x)
    (((v ≫ cohMap T.q).comm ..).symm.trans ((_ ≫= kill).trans comp_zero)))
  rw [← epi_comp_iff_of_isIso _ (j.app _), j.comm]; infer_instance

theorem value_le (narrow : s.σ.Between (-(1 / 5)) (1 / 5) Y) (has : s.κ.Has s.h Y) (deep : s.Under η Y) (reg : ∀ n ∈ Icc 1 s.N, irreg Y (n • s.h) ≤ e)
    (bound : s.Bounds η ε) (p : s.Probe η (coh 0 Y)) : p.value ≤ s.ν Y + s.lengths (coh 0 Y) + s.C ^ 3 * (s.C + 1) * e + 4 * ε := by
  have c0 := s.C_pos; have big := s.big
  have e0 := (Frame.irreg_nonneg ..).trans (reg 1 (mem_Icc.2 (by have := s.w.order; omega)))
  obtain ⟨q, W, i, _, t, w, -, -, comm, _, _⟩ := s.exists_testObject_isIso_and_mono (p.u ≫ cohMap biprod.inl + p.v ≫ cohMap biprod.inr) (narrow.mono.biprod p.band) (has.sum p.has)
    (deep.sum p.deep) p.onto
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
  have h₁ := (neg_le_abs _).trans ((bound (ext_cone (i ≫ biprod.fst)) q.has has q.deep deep).trans (add_le_add (s.w.le_mass _) le_rfl))
  have h₂ := (le_abs_self _).trans ((bound (ext_cone (i ≫ biprod.snd)) q.has p.has q.deep p.deep).trans (add_le_add (s.w.le_mass _) le_rfl))
  grw [near] at m
  have k₂ := mul_le_mul_of_nonneg_right big (mul_nonneg (sq_nonneg s.C) (e0.trans (ed.trans dx)))
  subst hx hd; unfold Probe.value ν lengths
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left m c0.le, k₂]

theorem le_value (narrow : s.σ.Between (-(1 / 5)) (1 / 5) Y) (has : s.κ.Has s.h Y) (deep : s.Under η Y) (reg : ∀ n ∈ Icc 1 s.N, irreg Y (n • s.h) ≤ e)
    (bound : s.Near ((4 * s.C) • η) η ε) : ∃ p : s.Probe ((4 * s.C) • η) (coh 0 Y), s.ν Y + s.lengths (coh 0 Y) ≤ p.value + 5051 * 145 * s.C ^ 2 * e + ε := by
  have c0 := s.C_pos
  obtain ⟨p, W, i, q, t, w, k, γ, comm, _, _⟩ := s.exists_testObject_isIso_and_mono (𝟙 _) narrow.mono has deep fun y m => have := has.inverts (s.a • s.h) y m; inferInstance
  have z : (cohMap q).app (s.a • s.h) = 0 := zero_of_epi_comp (p.u.app _) (by rw [Category.comp_id] at comm; simp [comm, app_comp_app t])
  have m := s.w.quot_le t p.band.2 narrow.1.mono w.1 reg (by
    rw [z, RamanujanBound.rank_zero]; exact (Frame.irreg_nonneg ..).trans (reg 1 (mem_Icc.2 (by have := s.w.order; omega))))
  refine ⟨p, ?_⟩
  replace bound := bound t.isExt p.has has p.deep deep
  rw [good.2 t.isExt p.has has k, add_sub_cancel_left] at bound
  rw [s.ν_add t.isExt p.has has k, Probe.value, lengths, rank_of_epi, ν.eq_1 s W]
  grw [len_le_of_mono (p.u.app (s.b • s.h)), s.σ.proj_le, s.σ.norm_Z_le, le_abs_self (s.t W), bound, s.w.le_mass, m]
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
    p.deep.zero (fun n _ => (irreg_le_row ..).trans (isSize_row _).zero.le) bound]
  simp [ν_zero, lengths, z, add_comm]

variable {N : GrMod 𝒜 (Spaces R)} {T : ShortComplex (GrMod 𝒜 (Spaces R))}

theorem exists_zero (pos : ∀ θ ∈ Set.Icc 0 1, 0 ≤ η θ) (M) : ∃ p : s.Probe η M, p.value = 0 := by
  have z a : IsZero ((0 : GrMod 𝒜 (Spaces R)).obj a) := (GrMod.eval 𝒜 _ a).map_isZero (isZero_zero _)
  exact ⟨⟨(0 : 0 ⟶ M), 0, .zero (isZero_zero _), .zero (isZero_zero _), s.under_zero pos,
    fun _ _ _ _ => (isZero_zero _).eq_of_src .., fun _ _ => (z _).epi _⟩, by simp [Probe.value, ν_zero, len_of_isZero (z _)]⟩

theorem exists_sum (p : s.Probe η M) (q : s.Probe η' N) : ∃ u : s.Probe (η + η') (M ⊞ N), u.value = p.value + q.value := by
  refine ⟨⟨biprod.map p.u q.u, biprod.desc (p.v ≫ cohMap biprod.inl) (q.v ≫ cohMap biprod.inr), p.band.biprod q.band, p.has.sum q.has,
    p.deep.sum q.deep, fun X x f z => biprod.hom_ext' _ _ ?_ ?_, fun y m => epi_act_sum (p.onto y m) (q.onto y m)⟩, ?_⟩
  · have := (biprod.inl : p.Z ⟶ p.Z ⊞ q.Z).app _ ≫= z
    rw [← Category.assoc, ← GrMod.comp_app, biprod.inl_desc] at this
    exact (p.spans x _ (by simpa using this)).trans comp_zero.symm
  · have := (biprod.inr : q.Z ⟶ p.Z ⊞ q.Z).app _ ≫= z
    rw [← Category.assoc, ← GrMod.comp_app, biprod.inr_desc] at this
    exact (q.spans x _ (by simpa using this)).trans comp_zero.symm
  · simp only [Probe.value, s.ν_add (.biprod ..) p.has (p.has.sum q.has) q.has, len_sum, rank_sum]; ring

theorem exists_split (t : T.ShortExact) (inv : ∀ y ∈ s.κ.unit, Mono (T.X₃.act (s.a • s.h - y.g) (s.a • s.h) y.x)) (p : s.Probe η T.X₂) :
    ∃ (p₁ : s.Probe ((4 * s.C) • η) T.X₁) (p₃ : s.Probe ((4 * s.C) • η) T.X₃), p.value = p₁.value + p₃.value := by
  have := t.mono_f
  let f := p.u ≫ T.g
  have k := shortExact_kernel (factorThruImage f)
  obtain ⟨u, e⟩ := t.exact.lift' (kernel.ι (factorThruImage f) ≫ p.u) (by
    rw [Category.assoc]; exact (_ ≫= (image.fac f).symm).trans ((kernel.condition_assoc ..).trans zero_comp))
  obtain ⟨q, W, i, π, tri, band, has, deep, comm, _, _⟩ := s.exists_testObject_isIso_and_mono (kernel.ι (factorThruImage f) ≫ p.v) p.band p.has p.deep
    fun y m => epi_act_left k (p.onto y m) (mono_act (image.ι f) (inv y m))
  let j := q.u ≫ kernel.ι (factorThruImage f)
  obtain ⟨u₃, e₃⟩ := cokernel.desc' j f (by simp only [j, f, Category.assoc]; rw [← reassoc_of% e]; simp)
  obtain ⟨v₃, k₃⟩ := cokernel.desc' j (p.v ≫ cohMap π) (by simp only [j, Category.assoc]; rw [reassoc_of% comm, ← cohMap_comp, tri.zero]; simp)
  refine ⟨q.map u, ⟨u₃, v₃, band, has, deep, (p.spans.quot tri q.band.2).mono fun w z => ?_, fun y m => epi_act (cokernel.π j) (p.onto y m)⟩, ?_⟩
  · simpa [z] using congr($(k₃).app (s.a • s.h) ≫ w).symm
  have h₁ : len ((cokernel j).obj (s.b • s.h)) = len (p.Z.obj (s.b • s.h)) - len (q.Z.obj (s.b • s.h)) := by
    rw [← rank_of_epi ((cokernel.π j).app _), rank_cokernel, GrMod.comp_app, rank_of_mono]
  have h₂ : rank (u₃.app (s.a • s.h)) = rank (f.app (s.a • s.h)) := by rw [← rank_epi_comp ((cokernel.π j).app _), ← GrMod.comp_app, e₃]
  have h₃ : rank ((q.u ≫ u).app (s.a • s.h)) = rank ((kernel.ι (factorThruImage f)).app (s.a • s.h) ≫ p.u.app _) := by
    rw [GrMod.comp_app, rank_epi_comp, ← rank_comp_mono _ (T.f.app _), ← GrMod.comp_app, e]; rfl
  have h₄ : rank ((kernel.ι (factorThruImage f)).app (s.a • s.h) ≫ p.u.app _) = rank (kernel.ι (f.app (s.a • s.h)) ≫ p.u.app _) := by
    have z : kernel.ι (factorThruImage f) ≫ f = 0 := (_ ≫= (image.fac f).symm).trans ((kernel.condition_assoc ..).trans zero_comp)
    have : Epi (kernel.lift (f.app (s.a • s.h)) ((kernel.ι (factorThruImage f)).app _) (GrMod.congr_app z _)) :=
      ((exact_iff_len (.mk _ (f.app (s.a • s.h)) (GrMod.congr_app z _))).2 ((len_of_exact (shortExact_app k _).exact).trans
        (congrArg _ ((rank_comp_mono _ ((image.ι f).app _)).symm.trans (congrArg rank (GrMod.congr_app (image.fac f) _)))))).epi_kernelLift
    rw [← rank_epi_comp (kernel.lift (f.app (s.a • s.h)) ((kernel.ι (factorThruImage f)).app _) (GrMod.congr_app z _)), kernel.lift_ι_assoc]
  have h₅ : rank (f.app (s.a • s.h)) = _ - rank (kernel.ι (f.app (s.a • s.h)) ≫ _) := rank_comp_eq (p.u.app _) (T.g.app _)
  simp only [Probe.value, h₁, h₂, h₃, h₄, h₅, s.ν_add tri.isExt q.has p.has has]; ring

theorem exists_lift (f : M ⟶ N) [Epi f] (m : s.Onto M) (n : ∀ y ∈ s.κ.unit, Mono (N.act (s.a • s.h - y.g) (s.a • s.h) y.x)) (p : s.Probe η N) :
    ∃ q : s.Probe η M, p.value ≤ q.value + s.C ^ 3 * (len (M.obj (s.b • s.h)) - len (N.obj (s.b • s.h))) := by
  have := s.C_pos
  let d := biprod.desc f (-p.u)
  have k := shortExact_kernel d
  have e : (kernel.ι d ≫ biprod.fst) ≫ f = (kernel.ι d ≫ biprod.snd) ≫ p.u := by
    simpa [add_neg_eq_zero] using (kernel.ι d ≫= biprod.desc_eq (f := f) (g := -p.u)).symm.trans (kernel.condition d)
  have : Epi (kernel.ι d ≫ biprod.snd) :=
    epi_of_epi_fac (f := kernel.lift d (biprod.lift (pullback.fst f p.u) (pullback.snd f p.u)) (by simp [d, pullback.condition])) (h := pullback.snd f p.u) (by simp)
  refine ⟨⟨kernel.ι d ≫ biprod.fst, (kernel.ι d ≫ biprod.snd) ≫ p.v, p.band, p.has, p.deep,
    p.spans.mono fun w z => zero_of_epi_comp ((kernel.ι d ≫ biprod.snd).app _) ((Category.assoc ..).symm.trans z),
    fun y l => epi_act_left k (epi_act_sum (m y l) (p.onto y l)) (n y l)⟩, ?_⟩
  have l : rank (p.u.app (s.a • s.h)) ≤ rank ((kernel.ι d ≫ biprod.fst).app (s.a • s.h)) := by
    rw [← rank_epi_comp ((kernel.ι d ≫ biprod.snd).app _), ← GrMod.comp_app, ← e]; exact rank_comp_le_left ..
  simp only [Probe.value]
  grw [l, eq_sub_of_add_eq ((len_short k _).symm.trans (len_sum ..))]; linarith only

theorem exists_pull (f : M ⟶ N) (m : s.κ.Inverts M (s.a • s.h)) (n : s.κ.Inverts N (s.a • s.h)) (bound : s.Bounds ((4 * s.C) • η) ε) (p : s.Probe η N) :
    ∃ q : s.Probe ((4 * s.C) • η) M, p.value ≤ q.value + s.C ^ 3 * (s.C + 1) * isoError (f.app (s.a • s.h)) + s.C ^ 3 * isoError (f.app (s.b • s.h)) + 4 * ε := by
  have := s.C_pos
  have t := shortExact_cokernel (image.ι f)
  have onto : s.Onto M := fun y l => have := m y l; inferInstance
  have inj y l : Mono (N.act (s.a • s.h - Form.g y) (s.a • s.h) y.x) := have := n y l; inferInstance
  obtain ⟨p₁, p₃, e⟩ := s.exists_split t (fun y l => mono_act_right t (epi_act (factorThruImage f) (onto y l)) (inj y l)) p
  obtain ⟨q, l⟩ := s.exists_lift (factorThruImage f) onto (fun y l => mono_act (image.ι f) (inj y l)) p₁
  have k a : rank (f.app a) = len ((image f).obj a) := rank_eq_len ((factorThruImage f).app a) ((image.ι f).app a) (GrMod.congr_app (image.fac f) a)
  refine ⟨q, ?_⟩
  grw [e, l, s.value_le_len bound p₃,
    show len (M.obj (s.b • s.h)) - len ((image f).obj (s.b • s.h)) ≤ isoError (f.app (s.b • s.h)) by rw [isoError_eq, ← k]; linarith [rank_le_tgt (f.app (s.b • s.h))],
    show len ((cokernel (image.ι f)).obj (s.a • s.h)) ≤ isoError (f.app (s.a • s.h)) by
      rw [isoError_eq]; linarith [rank_le_src (f.app (s.a • s.h)), len_short t (s.a • s.h), k (s.a • s.h)]]
  linarith only

end Setup

end FormsAsCovers.Summit.Robustness.Values
