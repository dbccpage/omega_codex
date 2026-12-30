import Gln.GaussianModel.Ramanujan.HodgeSign.ConstantFamilies
import Gln.GaussianModel.Ramanujan.HodgeSign.ClosedImmersion
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Defs
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.Gysin
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Points

namespace RamanujanBound.Sign

open Function Variety Covering Test

variable {k : Type} [Field k] {X Y W : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ Γ M}

theorem hom_ext {C : X.Covering Γ} {D : Y.Covering Γ} {f g : D.Hom C} (e : f.toMap = g.toMap) : f = g := by cases f; cases g; congr

theorem exists_factor {C : X.Covering Γ} {D : Y.Covering Γ} {E : W.Covering Γ} (f : D.Hom C) [hf : f.Onto] (g : E.Hom C) [hg : g.Linear]
    (h : RingHom.ker f.ring ≤ RingHom.ker g.ring) : ∃ p : E.Hom D, p.Linear ∧ f.comp p = g ∧ (g.Onto → p.Onto) := by
  obtain ⟨r, hr⟩ : ∃ r : Y.A →+* W.A, ∀ a, r (f.ring a) = g.ring a := ⟨_, f.ring.liftOfSurjective_comp_apply hf.surjective ⟨_, h⟩⟩
  obtain ⟨d, hd⟩ : ∃ d : Y.G →+ W.G, ∀ a, d (f.deg a) = g.deg a := ⟨g.deg.comp (AddEquiv.ofBijective _ hf.deg_bijective).symm,
    fun a => congrArg g.deg ((AddEquiv.ofBijective _ hf.deg_bijective).symm_apply_apply a)⟩
  have e : X.irr.map g.ring = (X.irr.map f.ring).map r := by rw [Ideal.map_map]; congr 1; ext; simp [hr]
  let p : Map W Y := ⟨r, d, fun {l b} m => by
    obtain ⟨l, rfl⟩ := hf.deg_bijective.2 l
    obtain ⟨a, ha, rfl⟩ := Map.Onto.exists_mem f.toMap m
    rw [hr, hd]; exact g.map_mem ha,
    g.irr_le.trans (Ideal.radical_le_radical_iff.2 (e ▸ (Ideal.map_mono hf.le_irr).trans (Ideal.map_radical_le _)))⟩
  have comp : f.toMap.comp p = g.toMap := Map.ext (RingHom.ext hr) (AddMonoidHom.ext hd)
  have mem {w} : w ∈ E.Z ↔ p.pt w ∈ D.Z := by rw [f.mem_Z, ← Map.pt_comp, comp, g.mem_Z]
  have lin : p.Linear := ⟨fun c => (congrArg r (f.alg.commutes c).symm).trans ((hr _).trans (hg.commutes c))⟩
  refine ⟨⟨p, mem, fun z l => ?_⟩, lin, hom_ext comp, fun o => ⟨?_, .of_comp (g := f.ring) ?_, ?_⟩⟩
  · simp only [f.move_eq (mem.1 z) (p.pt_mono l), ← Map.pt_comp, comp, g.move_eq z l]
  · exact (Bijective.of_comp_iff d hf.deg_bijective).1 (by convert o.deg_bijective; exact funext hd)
  · convert o.surjective; exact funext hr
  · exact (Ideal.map_mono f.irr_le).trans ((Ideal.map_radical_le r).trans (Ideal.radical_le_radical_iff.2 (e ▸ o.le_irr)))

def AmpleAt (A : W.G) (x : W.Point) : Prop := ∀ g, ∃ n : ℕ, g + n • A ∈ x.cone

theorem eventually_generate [IsNoetherianRing W.A] {A : W.G} (free : W.Generated A) {z : W.Point} (h : ∀ y, z ≤ y → AmpleAt A y) :
    ∀ᶠ n : ℕ in .atTop, ∀ y, z ≤ y → ∀ a ∈ z.ideal, ∃ b ∉ y.ideal, b * a ∈ Ideal.span (W.deg (n • A) ∩ z.ideal : Set W.A) := by
  have (g : W.G) : ∀ᶠ n : ℕ in .atTop, ∀ y, z ≤ y → g + n • A ∈ y.cone := by
    obtain ⟨r, s, hs, cover⟩ := exists_forms_of_closed (isClosed_Ici (a := z)) (P := fun s => ∃ n : ℕ, s.deg = g + n • A) fun y l =>
      have ⟨n, a, m, ne⟩ := h y l g; ⟨⟨_, a, m⟩, ne, n, rfl⟩
    choose d hd using hs
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_ge_atTop (d i)] with n le y l
    obtain ⟨i, ne⟩ := cover y l
    obtain ⟨c, rfl⟩ := exists_add_of_le (le i)
    rw [add_smul, ← add_assoc, ← hd]
    exact add_mem ⟨_, (s i).mem, ne⟩ (nsmul_mem (free y) c)
  obtain ⟨r, s, e⟩ := exists_forms (IsNoetherian.noetherian z.ideal)
  filter_upwards [Filter.eventually_all.2 fun i => this (-(s i).deg)] with n h y l
  refine Gysin.map_le_map.1 (Ideal.map_le_iff_le_comap.2 (e.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_))))
  obtain ⟨b, m, ne⟩ := h i y l
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff y.ideal.primeCompl y.Ring _ _).2
    ⟨b, ne, Ideal.subset_span ⟨W.mul_mem m (s i).mem, Ideal.mul_mem_left _ _ (e.le (Ideal.subset_span ⟨i, rfl⟩))⟩⟩

variable [W.Projective] {C : W.Covering Γ} (B : W.Params) (A : W.G) (ξ : C.Test ρ)

def Carries (y : W.Form) (θ : C.Test ρ) : Prop :=
  ∃ (Y : Variety k) (_ : Y.Projective) (D : Y.Covering Γ) (_ : D.Smooth) (f : D.Hom C) (δ : D.Test ρ), f.IsDivisor y ∧
    RingHom.ker f.ring = .span {y.val} ∧ f.gysin y.deg δ = θ ∧ (B.comap f.toMap).theta (chern (f.deg A) δ) = (B.comap f.toMap).theta (f.pull ξ)

def Probe (g : M) : Prop :=
  ∃ (Y : Variety k) (_ : Y.Projective) (_ : IsDomain Y.A) (_ : Y.Integral) (E : Y.Covering Γ) (_ : E.Smooth) (ι : E.Hom C) (_ : ι.Linear),
    ι.Immersion ∧ (∀ y, y ∈ E.Z) ∧ (∀ v, ι.ring (B.eqn v) = 0) ∧ 2 * Y.dim + Fintype.card B.τ ≤ W.dim ∧ (∀ y, AmpleAt A (ι.pt y)) ∧
      ι.pull ξ = E.point ρ Y.generic g

structure Datum (C₀ : X.Covering Γ) (ρ : Representation ℂ Γ M) (l : ℂ) (g : M) where
  W : Variety k
  [projective : W.Projective]
  C : W.Covering Γ
  [smooth : C.Smooth]
  f : C.Hom C₀
  [linear : f.Linear]
  B : W.Params
  free : B.Free f.alg
  J : Type
  [fintype : Fintype J]
  y : J → W.Form
  notMem (j) : (y j).val ∉ B.ideal
  A : W.G
  sum_deg : ∑ j, (y j).deg = A
  generated : W.Generated A
  ξ : C.Test ρ
  primitive : B.theta (chern A ξ) = 0
  θ : J → C.Test ρ
  carries (j) : Carries B A ξ (y j) (θ j)
  sum : B.theta (∑ j, θ j) = l • B.theta ξ
  probe : Probe B A ξ g

attribute [instance] Datum.projective Datum.smooth Datum.linear Datum.fintype

end RamanujanBound.Sign
