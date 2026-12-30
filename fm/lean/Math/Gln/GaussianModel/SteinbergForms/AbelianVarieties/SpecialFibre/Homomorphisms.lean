import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.LinearSystems
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Module
open scoped Pointwise

variable {V W U ι κ μ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U] [Fintype ι] [Fintype κ] [Fintype μ]
  {R R' : Type} [CommRing R] [CommRing R'] {p : ℕ} {A : Torus V ι} {B : Torus W κ} {C : Torus U μ} {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W}
  {Λ'' : Submodule ℤ U}

section
variable {T T' σ : Type} (j : R →+* R') {S S' : Submodule R (T → MvPowerSeries σ R)}

def mapJets : (T → MvPowerSeries σ R) →+* T → MvPowerSeries σ R' := (MvPowerSeries.map j).compLeft T

@[simp] theorem mapJets_apply (f : T → MvPowerSeries σ R) (a) : mapJets j f a = (f a).map j := rfl
theorem mapJets_smul (r : R) (f : T → MvPowerSeries σ R) : mapJets j (r • f) = j r • mapJets j f := by ext; simp
theorem mapJets_pull (φ : T → T') (ψ : Germ σ κ R) (f) : mapJets j (pullJets φ ψ f) = pullJets φ (ψ.map j) (mapJets j f) := by
  ext1; simp [Germ.map_pull]

def mapSys (S : Submodule R (T → MvPowerSeries σ R)) : Submodule R' (T → MvPowerSeries σ R') := .span R' (mapJets j '' S)

theorem mem_mapSys {f} (h : f ∈ S) : mapJets j f ∈ mapSys j S := Submodule.subset_span ⟨f, h, rfl⟩
theorem mapSys_le {S'} : mapSys j S ≤ S' ↔ ∀ f ∈ S, mapJets j f ∈ S' := Submodule.span_le.trans Set.image_subset_iff
theorem mapSys_mono (h : S ≤ S') : mapSys j S ≤ mapSys j S' := Submodule.span_mono (Set.image_mono h)

theorem mapSys_span (s : Set (T → MvPowerSeries σ R)) : mapSys j (.span R s) = .span R' (mapJets j '' s) := by
  refine ((mapSys_le j).2 fun f h => ?_).antisymm (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  induction h using Submodule.span_induction with
  | mem f h => exact Submodule.subset_span ⟨f, h, rfl⟩
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul r _ _ a => rw [mapJets_smul]; exact Submodule.smul_mem _ _ a

theorem mapSys_mul : mapSys j (S * S') = mapSys j S * mapSys j S' := by
  rw [Submodule.mul_eq_span_mul_set, mapSys_span, Set.image_mul, ← Submodule.span_mul_span]; rfl

theorem mapSys_smul (u : T → MvPowerSeries σ R) : mapSys j (u • S) = mapJets j u • mapSys j S := by
  rw [← Submodule.span_singleton_mul, mapSys_mul, mapSys_span, Set.image_singleton, Submodule.span_singleton_mul]

theorem mapSys_pull (φ : T → T') (ψ : Germ σ κ R) (S) : mapSys j (pullSys φ ψ S) = pullSys φ (ψ.map j) (mapSys j S) := by
  simp [mapSys, pullSys, Submodule.map_span, Set.image_image, mapJets_pull]

theorem Below.map (h : Below S S') : Below (mapSys j S) (mapSys j S') := fun s =>
  let ⟨u, i, h⟩ := h s
  ⟨mapJets j u, fun a m => (i a m).map (MvPowerSeries.map j), (mapSys_le j (S' := (mapSys j S').comap (.mulLeft R' (mapJets j u)))).2 fun f m => by
    simpa using mem_mapSys j (h f m)⟩

end

namespace Scheme

@[simps] def map (X : Scheme A Λ p R) (j : R →+* R') : Scheme A Λ p R' where
  Θ H := mapSys j (X.Θ H)
  law := X.law.map j
  mul_le a b := mapSys_mul j ▸ mapSys_mono j (X.mul_le a b)
  le_mul H h := (X.le_mul H h).imp fun _ l k i z => mapSys_mul j ▸ mapSys_mono j (l k i z)
  exists_basis {H} h := by
    obtain ⟨r, b, a, v, d⟩ := X.exists_basis h
    have d' (i k) : constantCoeff (mapJets j (b i).1 (a k)) = if i = k then 1 else 0 := by simp [d]
    have i : LinearIndependent R' fun i => mapJets j (b i).1 := Fintype.linearIndependent_iff.2 fun c e k => by
      simpa [d] using congr(constantCoeff ($e (a k)))
    have s : Submodule.span R' (Set.range fun i => mapJets j (b i).1) = mapSys j (X.Θ H) := by
      conv_rhs => rw [← (X.Θ H).map_subtype_top, ← b.span_eq, Submodule.map_span, mapSys_span, ← Set.range_comp, ← Set.range_comp]
      rfl
    exact ⟨r, (Basis.span i).map (.ofEq _ _ s), a, v, fun i k => by simpa using d' i k⟩
  exists_unit h s := let ⟨f, m, u⟩ := X.exists_unit h s; ⟨_, mem_mapSys j m, fun a m => (u a m).map (MvPowerSeries.map j)⟩
  separates h a b z := let ⟨f, m, e, u⟩ := X.separates h a b z; ⟨_, mem_mapSys j m, by simp [e], u.map (MvPowerSeries.map j)⟩
  exists_coords h a i := let ⟨f, m, e, u⟩ := X.exists_coords h a i; ⟨_, mem_mapSys j m, by simp [e], by simp [u]⟩
  exists_retraction {H} h := (X.exists_retraction h).imp fun c l k z a => by
    classical
    obtain ⟨ρ, e⟩ := l k z a
    have : Fintype {d : ι →₀ ℕ // d.degree < c * k} := ((Finsupp.finite_of_degree_le (c * k)).subset fun _ => Nat.le_of_lt).fintype
    let g (d) : mapSys j (X.Θ (k • H)) := ⟨_, mem_mapSys j (ρ (Pi.single d 1)).2⟩
    refine ⟨Fintype.linearCombination R' g, fun ⟨f, m⟩ => Subtype.ext ?_⟩
    simp only [Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul]
    induction m using Submodule.span_induction with
    | mem f m =>
      obtain ⟨f, m, rfl⟩ := m
      have := e ⟨f, m⟩
      rw [pi_eq_sum_univ' (fun d : {d : ι →₀ ℕ // d.degree < c * k} => coeff d.1 (f a)), map_sum] at this
      simpa [mapJets_smul] using congr(mapJets j $this.1)
    | zero => simp
    | add _ _ _ _ a b => simp [add_smul, Finset.sum_add_distrib, a, b]
    | smul r _ _ a => simp [mul_smul, ← Finset.smul_sum, a]
  square h := let ⟨u, i, l⟩ := X.square h
    ⟨_, i.map (mapJets j), by simpa only [mapSys_smul, mapSys_mul, mapSys_pull, Germ.map_proj, Law.map_sub, Law.map_add] using mapSys_mono j l⟩
  pull_mul h k z := let ⟨u, i, l, H, a, l'⟩ := X.pull_mul h k z
    ⟨_, i.map (mapJets j), by simpa only [mapSys_smul, mapSys_pull, Law.map_mul] using mapSys_mono j l, H, a,
      by simpa only [mapSys_smul, mapSys_mul, mapSys_pull, Law.map_mul] using mapSys_mono j l'⟩

variable (X : Scheme A Λ p R) (Y : Scheme B Λ' p R) {Z : Scheme C Λ'' p R}

theorem eq_zero_of_values {H} (h : A.Ample Λ H) {f} (m : f ∈ X.Θ H) (z : ∀ a, constantCoeff (f a) = 0) : f = 0 := by
  obtain ⟨r, b, a, -, d⟩ := X.exists_basis h
  obtain ⟨c, rfl⟩ := b.mem_submodule_iff'.1 m
  simp [show ∀ i, c i = 0 from fun i => by simpa [d] using z (a i)]

theorem exists_order {H} (h : A.Ample Λ H) : ∃ c : ℕ, ∀ k > 0, ∀ f ∈ X.Θ (k • H), ∀ a, (∀ d : ι →₀ ℕ, d.degree < c * k → coeff d (f a) = 0) → f = 0 :=
  (X.exists_retraction h).imp fun c l k z f m a e => by
    obtain ⟨ρ, r⟩ := l k z a
    exact congr($((r ⟨f, m⟩).symm.trans ((congrArg ρ (funext fun d => e d.1 d.2)).trans ρ.map_zero)).1)

theorem eq_zero_of_jet {H} (h : A.Ample Λ H) {f} (m : f ∈ X.Θ H) {a} (z : f a = 0) : f = 0 :=
  let ⟨_, l⟩ := X.exists_order h; l 1 one_pos f (by simpa) a (by simp [z])

private theorem regular_sub {f g : (tame Λ p →+ tame Λ' p) × Y.law.Pt ι} (a : ∀ H, B.Ample Λ' H → X.Regular (pullSys f.1 f.2.germ (Y.Θ H)))
    (b : ∀ H, B.Ample Λ' H → X.Regular (pullSys g.1 g.2.germ (Y.Θ H))) (H) (h : B.Ample Λ' H) : X.Regular (pullSys (f - g).1 (f - g).2.germ (Y.Θ H)) :=
  ((a _ (h.nsmul two_pos)).mul (b _ (h.nsmul two_pos))).of_below ((Y.one_below h).one_pull _ _)
    ((((Y.one_below h).one_pull _ _).mul_left _).trans (Y.below_square h f.1 g.1 f.2 g.2))

variable {X Y}

namespace Hom

theorem regular_sys (φ : X.Hom Y) {H} (h : B.Ample Λ' H) : X.Regular (φ.sys H) := ⟨(Y.one_below h).one_pull _ _, φ.regular h⟩

theorem regular_pull (φ : X.Hom Y) {S} (h : Y.Regular S) : X.Regular (pullSys φ.addr φ.germ S) :=
  let ⟨_, a, b⟩ := h.2; (φ.regular_sys a).of_below (h.1.one_pull _ _) (b.pull _ _)

variable (X) in
@[simps] protected def id : X.Hom X where
  addr := .id _
  germ := .id
  isHom := Law.isHom_of (by simp)
  regular h := ⟨_, h, .of_le (pullSys_id _).le⟩

@[simps] def comp (ψ : Y.Hom Z) (φ : X.Hom Y) : X.Hom Z where
  addr := ψ.addr.comp φ.addr
  germ := ψ.germ.comp φ.germ
  isHom := Law.isHom_of (by simp [Germ.comp_assoc, φ.isHom.sum, ψ.isHom.sum])
  regular h := by have := (φ.regular_pull (ψ.regular_sys h)).2; rwa [pullSys_pullSys] at this

theorem comp_sys (ψ : Y.Hom Z) (φ : X.Hom Y) (H) : (ψ.comp φ).sys H = pullSys φ.addr φ.germ (ψ.sys H) := by rw [pullSys_pullSys]; rfl
theorem id_sys (H) : (Hom.id X).sys H = X.Θ H := pullSys_id _

@[simps] def map (φ : X.Hom Y) (j : R →+* R') : (X.map j).Hom (Y.map j) where
  addr := φ.addr
  germ := φ.germ.map j
  isHom := φ.isHom.map j
  regular h := (φ.regular h).imp fun _ l => ⟨l.1, by have := l.2.map j; rwa [mapSys_pull] at this⟩

theorem map_sys (φ : X.Hom Y) (j : R →+* R') (H) : (φ.map j).sys H = mapSys j (φ.sys H) := by rw [mapSys_pull]; rfl

theorem Pulls.map {φ : X.Hom Y} {H' H} (h : φ.Pulls H' H) (j : R →+* R') : (φ.map j).Pulls H' H :=
  let ⟨u, i, l, G, a, b, e⟩ := h
  ⟨_, i.map (mapJets j), fun h => by rw [map_sys, ← mapSys_smul]; exact mapSys_mono j (l h), G, a, b, by
    rw [map_sys, ← mapSys_smul, map_Θ, map_Θ, ← mapSys_mul, e]⟩

variable [A.HasCM] [Λ.IsLattice ℚ]

variable (X Y) in
def subgroup : AddSubgroup ((tame Λ p →+ tame Λ' p) × Y.law.Pt ι) :=
  .ofSub {f | X.law.IsHom Y.law f.2.germ ∧ ∀ H, B.Ample Λ' H → X.Regular (pullSys f.1 f.2.germ (Y.Θ H))}
    ⟨0, by simp only [Law.IsHom, Prod.snd_zero, Law.Pt.germ_zero, Germ.zero_comp]; exact congr($(add_zero (0 : Y.law.Pt (ι ⊕ ι))).germ).symm,
      fun _ h => X.regular_one.of_below ((Y.one_below h).one_pull _ _) (.pull_zero _ _)⟩ fun f a g b => by
    rw [← sub_eq_add_neg]
    refine ⟨?_, regular_sub X Y a.2 b.2⟩
    have e (x : Y.law.Pt ι) : X.law.IsHom Y.law x.germ ↔ Y.law.change X.law.add x = Y.law.change (.proj .inl) x + Y.law.change (.proj .inr) x :=
      by rw [Law.Pt.ext_iff, Law.Pt.germ_add]; simp only [Law.change_apply_germ, Law.IsHom]
    simp only [e, Prod.snd_sub, map_sub, (e _).1 a.1, (e _).1 b.1]; abel

variable (X Y) in
def equiv : X.Hom Y ≃ subgroup X Y where
  toFun φ := ⟨(φ.addr, ⟨φ.germ⟩), φ.isHom, fun _ => φ.regular_sys⟩
  invFun f := ⟨f.1.1, f.1.2.germ, f.2.1, fun h => (f.2.2 _ h).2⟩

instance instAddCommGroup : AddCommGroup (X.Hom Y) := (equiv X Y).addCommGroup

@[simps] def addrHom : X.Hom Y →+ tame Λ p →+ tame Λ' p := ⟨⟨addr, rfl⟩, fun _ _ => rfl⟩
@[simps] def pt : X.Hom Y →+ Y.law.Pt ι := ⟨⟨fun φ => ⟨φ.germ⟩, rfl⟩, fun _ _ => rfl⟩

variable (φ φ' : X.Hom Y)

@[simp] theorem zero_addr : (0 : X.Hom Y).addr = 0 := rfl
@[simp] theorem zero_germ : (0 : X.Hom Y).germ = 0 := rfl
@[simp] theorem add_addr : (φ + φ').addr = φ.addr + φ'.addr := rfl
theorem add_germ : (φ + φ').germ = Y.law.sum φ.germ φ'.germ := rfl
@[simp] theorem neg_addr : (-φ).addr = -φ.addr := rfl
@[simp] theorem sub_addr : (φ - φ').addr = φ.addr - φ'.addr := rfl
@[simp] theorem nsmul_addr (k : ℕ) : (k • φ).addr = k • φ.addr := addrHom.map_nsmul ..
@[simp] theorem zsmul_addr (k : ℤ) : (k • φ).addr = k • φ.addr := addrHom.map_zsmul ..
@[simp] theorem sum_addr {α : Type*} (s : Finset α) (φ : α → X.Hom Y) : (∑ i ∈ s, φ i).addr = ∑ i ∈ s, (φ i).addr := map_sum addrHom ..
theorem zsmul_germ (k : ℤ) : (k • φ).germ = (Y.law.mul k).comp φ.germ := by rw [Law.mul_comp]; exact congr($(map_zsmul pt k φ).germ)

variable [B.HasCM] [Λ'.IsLattice ℚ] {φ φ'}

theorem ext_addr (h : ∀ a, φ.addr a = φ'.addr a) : φ = φ' := by
  classical
  have z : (φ - φ').addr = 0 := by ext1; simp [h]
  rw [← sub_eq_zero]; generalize φ - φ' = ψ at z
  obtain ⟨H, a⟩ := B.exists_ample Λ'
  obtain ⟨G, g, b⟩ := ψ.regular a
  obtain ⟨u, i, l⟩ := b {0}
  choose f m c j using Y.exists_coords a 0
  have : jacobian (Germ.mk (f · 0) c) = 1 := Matrix.ext j
  refine Hom.ext z (Germ.comp_cancel (this ▸ isUnit_one) (Germ.ext fun k => ?_))
  simpa [c, (i 0 (by simp)).mul_right_eq_zero] using congrFun (X.eq_zero_of_values g (l _ (Submodule.mem_map_of_mem (m k))) (by simp [z, c])) 0

end Hom
end Scheme

abbrev Model.fibre {P : QPlace} (X : Model A Λ P) : Scheme A Λ P.p P.Res := X.map P.res

end SteinbergForms.Abelian
