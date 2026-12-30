import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.LeafCoordinates
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Defs

noncomputable section

namespace SteinbergForms.Theta.Pattern
open GaussianFoundations GaussianFoundations.Galois Set
variable {K K' : Lin} [Tensor K] [Tensor K'] {A : Type} (p : Pattern K A) (s : ℝ)

@[simps] def rescale : Pattern K A :=
  { p with degree := s.exp * p.degree, degree_pos := mul_pos s.exp_pos p.degree_pos, order a := s.exp * p.order a, slack := s.exp * p.slack,
           slack_pos := mul_pos s.exp_pos p.slack_pos }

theorem map_rescale (j : SitedFieldEmbedding K K') : (p.rescale s).map j = (p.map j).rescale s := rfl

theorem config_rescale (x : Family K A) (t ν) : (p.rescale s).config x (s.exp * t) (s.exp * ν) = p.config (x.scale s) t ν := by
  simp only [config, Family.scale, rescale, Config.comap_comap, mul_add]
  congr 1; ext1 a; cases a <;> simp [mul_sub]

variable [Complete K]

theorem step_rescale (x : Family K A) (t) : (p.rescale s).step x (s.exp * t) = p.step (x.scale s) t := by
  have e := mul_left_surjective₀ s.exp_ne_zero
  have q := s.exp_pos
  rw [step, step, ← e.iSup_comp]
  refine iSup_congr fun u => iSup_congr_Prop (by simp [q]) fun _ => ?_
  rw [← e.iSup_comp]
  refine iSup_congr fun η => iSup_congr_Prop (by simp [q]) fun _ => ?_
  rw [← e.iInf_comp]
  exact iInf_congr fun ν => iInf_congr_Prop (by simp [q]) fun _ => congrArg (Config.span · p.mark) (p.config_rescale s x u ν)

theorem value_rescale (x : Family K A) : (p.rescale s).value x = p.value (x.scale s) := by simp only [value, rescale_slack, mul_assoc, step_rescale, rescale_label]

variable {p} in
theorem Regular.rescale {x : Family K A} {d c} (h : p.Regular (x.scale s) d c) : (p.rescale s).Regular x d c := by
  have e := mul_left_surjective₀ s.exp_ne_zero
  have q := s.exp_pos
  refine ⟨h.pos, fun {t ν} => ?_, fun {u t ν ν'} => ?_⟩
  · obtain ⟨⟨t, rfl⟩, ν, rfl⟩ := And.intro (e t) (e ν)
    simpa [config_rescale, ← mul_add, mul_left_comm c, mul_div_mul_left, q] using! h.mass (t := t) (ν := ν)
  obtain ⟨⟨t, rfl⟩, ⟨ν, rfl⟩, ⟨u, rfl⟩, ν', rfl⟩ := And.intro (e t) (And.intro (e ν) (And.intro (e u) (e ν')))
  simpa [config_rescale, ← mul_sub, mul_left_comm c, q] using! h.fills (s := u) (t := t) (ν := ν) (ν' := ν')

end SteinbergForms.Theta.Pattern

theorem SteinbergForms.Theta.Family.Continuous.at_label {k K : GaussianFoundations.Lin} [GaussianFoundations.Tensor k] [GaussianFoundations.Tensor K] {A Λ : Type} [TopologicalSpace Λ] {j : GaussianFoundations.Galois.SitedFieldEmbedding k K} {x : Λ → Family K A}
    (h : Family.Continuous j x) (l) : Family.Continuous j fun _ : Unit => x l := fun T =>
  have k : _root_.Continuous fun q : T.Param => (fun b => (l, (q.1 b).2), q.2) := by fun_prop
  ((h (T.relabel fun _ => l)).comp k).congr fun q => (T.vary q).count_relabel j (fun _ => l) x

namespace SteinbergForms.Scope.Marks
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Set
open SteinbergForms.Theta (Family Pattern HaveSameType)
open SteinbergForms.Local (Address Choice)
open RankTwoForms (ValuedField ValuedPow)

variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E K : Lin} [Tensor E] [Complete E] {𝔰 : Scope C E}
  (m : 𝔰.Marks) (c : Choice) [Tensor K] (j : SitedFieldEmbedding (constants O.L).lin K) (h : (Full D)ˣ)

def far : SitedFieldEmbedding m.k.lin C.FarSpace := C.farLegs.emb.comp ((Legs.const C.N).comp m.k.incl)

@[simps -fullyApplied] def generic : Filling.Chow.Generic (m := SteinbergForms.m) (H := c.𝔭.Addrˣ) (A := Address) m.k.lin C.FarSpace K :=
  ⟨c.away h, c.mat h, (c.ratio h).log, j.comp m.k.incl, m.far, C.tameFamily (h, 0)⟩

theorem exists_regular : ∃ d κ, ∀ (p : Pattern m.k.lin Address) l, (p.map m.far).Regular (C.tameFamily l) d κ :=
  (Local.sameType_farValue (C := C) (i := (Legs.const C.N).comp m.k.incl) (fun _ => rfl) (u := .id _) (v := m.k.incl) rfl).1

section
variable {σ : Scale} [ValuedField K] [SteinbergRankThree.AdicField σ K] {I : Type} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) (x : I → c.𝔭.G × Leaf.Pt n)

theorem family_eq (s) : c.family V (x · |>.1.1) (x · |>.2) (h, s) = ((m.generic c j h).value (c.tame σ) (Subgroup.subtype _) V x).scale s := by
  simp only [Choice.family, Local.Sections.family, Choice.label, Filling.Chow.Generic.value, generic, Subgroup.coe_subtype]

theorem values_eq (q : 𝔰.Coord) : 𝔰.values ((V.diag one_pos).comp j) (c.family V (x · |>.1.1) (x · |>.2)) q =
    (((m.pat q.1).rescale q.2.2).map ((V.diag one_pos).comp (j.comp m.k.incl))).value ((m.generic c j q.2.1).value (c.tame σ) (Subgroup.subtype _) V x) := by
  rw [values, m.family_eq c j, Pattern.map_rescale, Pattern.value_rescale, ← m.eq]; rfl

variable {m c j V x} in
theorem good (same : HaveSameType m.far ((V.diag one_pos).comp (j.comp m.k.incl)) C.tameFamily (c.family V (x · |>.1.1) (x · |>.2))) (h) :
    (m.generic c j h).Good (c.tame σ) (Subgroup.subtype _) V x := fun T => by
  have e (y : Family V.K Address) : y.scale 0 = y := by unfold Family.scale; simp
  simpa only [SteinbergForms.Theta.Test.count_relabel, m.family_eq c j, e, generic_far, generic_family, generic_const] using same (T.relabel fun _ => (h, 0))

end

theorem eventually_isDense (S : O.Stretch) (𝒱) :
    ∀ᶠ 𝔊 in generalGround S 𝒱, ∀ {c : Choice}, c.Under 𝔊 → ∀ h, (m.generic c 𝔊.const.toSitedFieldEmbedding h).IsDense (c.tame _) c.𝔭.G.subtype := by
  have mem (X : m.k.lin.Sub Unit) := (constants O.L).incl_mem (m.k.incl X)
  filter_upwards [Local.exists_good C S 𝒱 m.small ((Legs.const C.N).comp m.k.incl) fun X => ⟨C.N.act.constants_le (mem X), rfl⟩] with 𝔊 good c under h
  refine ⟨?_, fun g z off N near => ?_⟩
  · rw [generic_far, generic_family]; exact (Local.continuous_tameFamily C _).at_label (h, 0)
  obtain ⟨V, -⟩ := RankTwoForms.exists_valuedPow (𝒰 := hyperfilter ℕ) (K := 𝔊.K) one_pos
  obtain ⟨y, le, -, same⟩ := good under (j := 𝔊.const.toSitedFieldEmbedding.comp m.k.incl) (fun X => (𝔊.leg_neutral _ (mem X)).symm) Nat.hyperfilter_le_atTop V z off N near
  exact ⟨_, V, y, Nat.hyperfilter_le_atTop, le, Marks.good (x := fun i => (g, y i)) (same g) h⟩

end SteinbergForms.Scope.Marks
