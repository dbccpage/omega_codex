import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.IsotypicRepresentations.PureVectors
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (IsIsotypicVector pullLev)
open LocallySymmetricDeRham.LevelFixedVectors (fin_vec eqv_alg inv_alg inherit iso_congr mem_of_phi tensor line sub_alg split_of alg_eqv alg_eqv')
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HarmonicModuleSemisimple
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
theorem inv_part (u : GeneralLinearDatum l) {Z} (hZ : u.d.g.π.IrrSub Z) : IsInvariantSubmodule u.M (part u.d.g u.i Z) := fun x y hy p _ => by
  rw [u.harm.eqv]; exact hZ.1.2 _ _ (hy p trivial)
theorem harmonic_module_semisimple (u : GeneralLinearDatum l) : IsSemisimpleRepresentation₂ u.M := ss u.finiteAdelicGLGroupData u.harm.hm
def IrreduciblePartSubmodules (u : GeneralLinearDatum l) : Set (Submodule ℂ u.M.Y) := {N | IsIrreducibleSubrepresentation u.M N ∧ ∃ Z, u.d.g.π.IrrSub Z ∧ N ≤ part u.d.g u.i Z}
theorem top_A (u : GeneralLinearDatum l) : sSup (IrreduciblePartSubmodules u) = ⊤ := top_unique (by
  rw [← u.harm.span]
  refine iSup₂_le fun Z hZ => ?_
  refine ((harmonic_module_semisimple u).span (inv_part u hZ)).trans (iSup_le fun N => le_sSup ⟨N.2.1, Z, hZ, N.2.2⟩))
theorem emb_of (u : GeneralLinearDatum l) {N₁ N₂ : Submodule ℂ u.M.Y} {Z} {f : Module.End ℂ u.M.Y} (a : Eqv u.M f)
    (inj : ∀ y ∈ N₁, f y = 0 → y = 0) (sj : N₂ ≤ N₁.map f) (i1 : IsInvariantSubmodule u.M N₁) (h : UnitaryTraceFormula.EmbedsInCochains u.d.g u.M u.i N₁ Z) :
    UnitaryTraceFormula.EmbedsInCochains u.d.g u.M u.i N₂ Z := by
  obtain ⟨e, he⟩ := h
  let f' : N₁ →ₗ[ℂ] u.M.Y := f ∘ₗ N₁.subtype
  have hk : LinearMap.ker f' = ⊥ := (Submodule.eq_bot_iff _).2 fun y hy => Subtype.ext (inj y.1 y.2 hy)
  obtain ⟨s, hs⟩ := f'.exists_leftInverse_of_injective hk
  have sf : ∀ m (hm : m ∈ N₁), (s (f m)).1 = m := fun m hm =>
    congrArg Subtype.val (LinearMap.congr_fun hs ⟨m, hm⟩)
  refine ⟨e ∘ₗ N₁.subtype ∘ₗ s, fun y hy => ?_⟩
  obtain ⟨m, h1, rfl⟩ := sj hy
  obtain ⟨p1, p2, p3⟩ := he m h1
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  rw [sf m h1]
  refine ⟨p1, fun z => by rw [p2 z, map_zero], fun x => ?_⟩
  rw [← a x m, sf _ (i1 x m h1)]
  exact p3 x
theorem iso_part (u : GeneralLinearDatum l) {N : Submodule ℂ u.M.Y} {Z} (hN : IsIrreducibleSubrepresentation u.M N) (hZ : u.d.g.π.IrrSub Z)
    (hE : UnitaryTraceFormula.EmbedsInCochains u.d.g u.M u.i N Z) : N ≤ part u.d.g u.i Z := by
  obtain ⟨p, a, b, c⟩ := (harmonic_module_semisimple u).1 _ (inv_part u hZ)
  by_contra hc
  have nz : N.map (1 - p) ≠ ⊥ := fun e => hc fun y hy => by
    have h1 : (1 - p) y ∈ N.map (1 - p) := ⟨y, hy, rfl⟩
    rw [e, Submodule.mem_bot] at h1
    have h2 : y = p y := by simpa [sub_eq_zero] using h1
    rw [h2]; exact b y
  have inj := irr_inj hN a.equivariant_one_sub nz
  have irr2 := irr_map hN a.equivariant_one_sub nz
  obtain ⟨q, qa, qb, qc⟩ := (harmonic_module_semisimple u).1 _ irr2.2.1
  have fa : Eqv u.M (q * (1 - p)) := qa.mul a.equivariant_one_sub
  have fN : ∀ m ∈ N.map (1 - p), (q * (1 - p)) m = m := by
    rintro _ ⟨y, hy, rfl⟩
    have : (1 - p) ((1 - p) y) = (1 - p) y := by
      simp [c (p y) (b y)]
    rw [Module.End.mul_apply, this]
    exact qc _ ⟨y, hy, rfl⟩
  have fB : ∀ m ∈ part u.d.g u.i Z, (q * (1 - p)) m = 0 := fun m hm => by
    simp [c m hm]
  have ex : ∃ N₁ ∈ IrreduciblePartSubmodules u, N₁.map (q * (1 - p)) ≠ ⊥ := by
    by_contra hh
    push Not at hh
    have hk : (⊤ : Submodule ℂ u.M.Y) ≤ LinearMap.ker (q * (1 - p)) := by
      rw [← top_A u]
      refine sSup_le fun N₁ h y hy => ?_
      have : (q * (1 - p)) y ∈ N₁.map (q * (1 - p)) := ⟨y, hy, rfl⟩
      rw [hh N₁ h, Submodule.mem_bot] at this
      exact this
    obtain ⟨m, hm, m0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    exact m0 ((fN m hm).symm.trans (hk trivial))
  obtain ⟨N₁, ⟨h1, Z₁, hZ₁, le₁⟩, nz₁⟩ := ex
  have inj₁ := irr_inj h1 fa nz₁
  have lem : N₁.map (q * (1 - p)) ≤ N.map (1 - p) := by
    rintro _ ⟨y, _, rfl⟩
    exact qb _
  have eq₁ : N₁.map (q * (1 - p)) = N.map (1 - p) := by
    rcases irr2.2.2 _ lem (IsInvariantSubmodule.map h1.2.1 fa) with e | e
    · exact (nz₁ e).elim
    · exact e
  have e1 : UnitaryTraceFormula.EmbedsInCochains u.d.g u.M u.i (N.map (1 - p)) Z₁ :=
    emb_of u fa inj₁ eq₁.ge h1.2.1 ⟨1, fun y hy => ⟨le₁ hy, fun h => h, fun x => rfl⟩⟩
  have e2 : UnitaryTraceFormula.EmbedsInCochains u.d.g u.M u.i (N.map (1 - p)) Z :=
    emb_of u a.equivariant_one_sub inj le_rfl hN.2.1 hE
  have hz : Z₁ = Z := u.comparisonCondition.smo Z₁ Z hZ₁ hZ _ irr2 e1 e2
  subst hz
  apply nz₁
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  exact fB y (le₁ hy)
def orb (M : Rp (GfN E n)) (y : M.Y) : Submodule ℂ M.Y := Submodule.span ℂ (Set.range fun x => M.π x y)
theorem inv_orb (M : Rp (GfN E n)) (y : M.Y) : IsInvariantSubmodule M (orb M y) := fun g v hv => by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, rfl⟩ := hv
    exact Submodule.subset_span ⟨g * x, by simp⟩
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul c p _ hp => rw [map_smul]; exact (orb M y).smul_mem c hp
theorem mem_orb (M : Rp (GfN E n)) (y : M.Y) : y ∈ orb M y := Submodule.subset_span ⟨1, by simp⟩
theorem apply_eq_zero_of_mem_span_orbit {G : Type} [Group G] {M : Rp G} {P Y : Type} [AddCommGroup Y] [Module ℂ Y] (i : M.Y →ₗ[ℂ] (P → Y)) (T : G → Y → Y)
    (T0 : ∀ g, T g 0 = 0) (h : ∀ x y p, i (M.π x y) p = T x (i y p)) {y m : M.Y}
    (hm : m ∈ Submodule.span ℂ (Set.range fun x => M.π x y)) (p : P) (hp : i y p = 0) : i m p = 0 := by
  induction hm using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, rfl⟩ := hv
    rw [h, hp, T0]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]
theorem orb_zero (u : GeneralLinearDatum l) {y m : u.M.Y} (hm : m ∈ orb u.M y) (p) (h : u.i y p = 0) : u.i m p = 0 :=
  apply_eq_zero_of_mem_span_orbit u.i (fun x => u.d.g.π.ρ (u.d.g.j2 x)) (fun g => map_zero _) u.harm.eqv hm p h
theorem ex_N (u : GeneralLinearDatum l) {y : u.M.Y} (y0 : y ≠ 0) : ∃ Z, u.d.g.π.IrrSub Z ∧ ∃ N, IsIrreducibleSubrepresentation u.M N ∧ N ≤ part u.d.g u.i Z ∧ N ≤ orb u.M y ∧
    ∃ e : Module.End ℂ u.M.Y, Eqv u.M e ∧ ∃ y' ∈ N, y' ≠ 0 ∧ e y' = e y ∧ ∀ v ∈ N, e v = 0 → v = 0 := by
  obtain ⟨P, a, b, c⟩ := (harmonic_module_semisimple u).1 _ (inv_orb u.M y)
  let A : Set (Submodule ℂ u.M.Y) := {N | IsIrreducibleSubrepresentation u.M N ∧ N ≤ orb u.M y ∧ ∃ Z, u.d.g.π.IrrSub Z ∧ N ≤ part u.d.g u.i Z}
  have hle : (⊤ : Submodule ℂ u.M.Y) ≤ (sSup A).comap P := by
    rw [← top_A u]
    refine sSup_le fun N h m hm => ?_
    obtain ⟨hN, Z, hZ, hNZ⟩ := h
    show P m ∈ sSup A
    by_cases nz : N.map P = ⊥
    · have : P m ∈ N.map P := ⟨m, hm, rfl⟩
      rw [nz, Submodule.mem_bot] at this
      rw [this]; exact zero_mem _
    · have i2 := irr_map hN a nz
      have inj := irr_inj hN a nz
      have e2 : UnitaryTraceFormula.EmbedsInCochains u.d.g u.M u.i (N.map P) Z :=
        emb_of u a inj le_rfl hN.2.1 ⟨1, fun y hy => ⟨hNZ hy, fun h => h, fun x => rfl⟩⟩
      have hA : N.map P ∈ A := ⟨i2, by
        rintro _ ⟨v, _, rfl⟩
        exact b v, Z, hZ, iso_part u i2 hZ e2⟩
      exact (le_sSup hA) ⟨m, hm, rfl⟩
  have hy : y ∈ sSup A := by
    have : P y ∈ sSup A := hle trivial
    rwa [c y (mem_orb _ _)] at this
  obtain ⟨F, hF, hyF⟩ := Submodule.mem_sSup_iff_exists_finset.1 hy
  obtain ⟨N, hN, r⟩ := fin_vec (harmonic_module_semisimple u) F (fun N h => (hF h).1) y hyF y0
  obtain ⟨h1, h2, Z, hZ, h3⟩ := hF hN
  exact ⟨Z, hZ, N, h1, h3, h2, r⟩
end HarmonicModuleSemisimple
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (IsIsotypicVector pullLev)
open LocallySymmetricDeRham.LevelFixedVectors (fin_vec eqv_alg inv_alg inherit iso_congr mem_of_phi tensor line sub_alg split_of alg_eqv alg_eqv')
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HarmonicConstituentLocalVector
open HarmonicModuleSemisimple
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
section grp
variable {G : Type} [Group G]
def isoF (L : Level ℂ G) (M : Rp G) (y : M.Y) : Subgroup G where
  carrier := {x | ∃ h : x ∈ L.K, M.π x y = (L.χ ⟨x, h⟩ : ℂ) • y}
  mul_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨L.K.mul_mem ha hb, ?_⟩
    have e : L.χ ⟨a * b, L.K.mul_mem ha hb⟩ = L.χ ⟨a, ha⟩ * L.χ ⟨b, hb⟩ := by rw [← map_mul]; rfl
    rw [e, map_mul, Module.End.mul_apply, eb, map_smul, ea, Units.val_mul, mul_comm, mul_smul]
  one_mem' := by
    refine ⟨one_mem _, ?_⟩
    have e : L.χ ⟨1, one_mem _⟩ = 1 := map_one _
    rw [e]; simp
  inv_mem' := by
    rintro a ⟨ha, ea⟩
    refine ⟨inv_mem ha, ?_⟩
    have e : L.χ ⟨a⁻¹, inv_mem ha⟩ = (L.χ ⟨a, ha⟩)⁻¹ := by rw [← map_inv]; rfl
    rw [e]
    have h1 : M.π a⁻¹ (M.π a y) = y := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [ea, map_smul] at h1
    generalize L.χ ⟨a, ha⟩ = c at h1
    calc M.π a⁻¹ y = ((c⁻¹ * c : ℂˣ) : ℂ) • M.π a⁻¹ y := by simp
      _ = ((c⁻¹ : ℂˣ) : ℂ) • (c : ℂ) • M.π a⁻¹ y := by rw [Units.val_mul, mul_smul]
      _ = _ := by rw [h1]
end grp
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
abbrev inc (w : Pl E) : GLv (Fin (n + 1)) w →* GfN E n := UnitaryTraceFormula.MatrixAlgebraLatticeDatum.placeInclusion (n := n) w
abbrev cpt (v : Pl E) (x : GfN E n) : GLv (Fin (n + 1)) v := SimpleTraceFormula.cp v (e0 E (n + 1) x)
theorem cpt_mul (v : Pl E) (x y : GfN E n) : cpt v (x * y) = cpt v x * cpt v y := by
  simp only [cpt, map_mul]
theorem cpt_inv (v : Pl E) (x : GfN E n) : cpt v x⁻¹ = (cpt v x)⁻¹ := by
  simp only [cpt, map_inv]
theorem cpt_inc (w : Pl E) (a) : cpt w (inc (n := n) w a) = a := UnitaryTraceFormula.MatrixAlgebraLatticeDatum.prw_placeInclusion w a
theorem cpt_inc_ne {u w : Pl E} (h : u ≠ w) (a) : cpt u (inc (n := n) w a) = 1 := UnitaryTraceFormula.MatrixAlgebraLatticeDatum.cp_placeInclusion h a
theorem eN_inc_eq_locGL (w : Pl E) (a) : eN E n (inc w a) = localToAdelicGL w a := UnitaryTraceFormula.MatrixAlgebraLatticeDatum.e0_placeInclusion w a
theorem phi_inc (w : Pl E) (z : MonoidAlgebra ℂ (GLv (Fin (n + 1)) w)) :
    LocallySymmetricDeRham.LevelFixedVectors.phi (eN E n) (MonoidAlgebra.mapDomain (inc w) z) = MonoidAlgebra.mapDomain (localToAdelicGL w) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, map_add, hx, hy, MonoidAlgebra.mapDomain_add]
  | single h c =>
    rw [MonoidAlgebra.mapDomain_single, LocallySymmetricDeRham.LevelFixedVectors.phi_single, MonoidAlgebra.mapDomain_single, eN_inc_eq_locGL]
theorem inc_mem {L : Level ℂ (GLa E (n + 1))} {w : Pl E} {a} (h : localToAdelicGL w a ∈ L.K) : inc (n := n) w a ∈ (pulledBackGeneralLinearLevel L).K := by
  show eN E n (inc w a) ∈ L.K
  rw [eN_inc_eq_locGL]; exact h
theorem chi_inc {L : Level ℂ (GLa E (n + 1))} {w : Pl E} {a} (h : localToAdelicGL w a ∈ L.K) :
    (pulledBackGeneralLinearLevel L).χ ⟨inc w a, inc_mem h⟩ = L.χ ⟨localToAdelicGL w a, h⟩ := by
  show L.χ (MonoidHom.subgroupComap (eN E n) L.K ⟨_, _⟩) = _
  exact congrArg L.χ (Subtype.ext (eN_inc_eq_locGL w a))
theorem loc_mem {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {w : Pl E} {a} (ha : a ∈ J w) : localToAdelicGL w a ∈ prodGL J := by
  refine Subgroup.mem_iInf.2 fun u => ?_
  show ArithmeticGroupCohomology.localComponentGL u (localToAdelicGL w a) ∈ J u
  have e2 : ArithmeticGroupCohomology.localComponentGL u (localToAdelicGL w a) = cpt u (inc (n := n) w a) := by rw [← eN_inc_eq_locGL]; rfl
  rw [e2]
  by_cases h : u = w
  · subst h; rwa [cpt_inc]
  · rw [cpt_inc_ne h]; exact one_mem _
theorem fix_all (F : Subgroup (GfN E n)) (S₀ : Finset (Pl E))
    (T : ∀ x, (∀ v ∈ S₀, cpt v x = 1) → (∀ v, cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) → x ∈ F) (S₁ : Finset (Pl E)) :
    ∀ x, (∀ v ∈ S₁, inc v (cpt v x) ∈ F) → (∀ v ∉ S₁, (v ∈ S₀ → cpt v x = 1) ∧ cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) → x ∈ F := by
  induction S₁ using Finset.induction_on with
  | empty =>
    intro x _ h
    exact T x (fun v hv => (h v (by simp)).1 hv) fun v => (h v (by simp)).2
  | insert w S hw ih =>
    intro x h1 h2
    have hc : ∀ v, v ≠ w → cpt v ((inc w (cpt w x))⁻¹ * x) = cpt v x := fun v hv => by
      rw [cpt_mul, cpt_inv, cpt_inc_ne hv, inv_one, one_mul]
    have hw1 : cpt w ((inc w (cpt w x))⁻¹ * x) = 1 := by
      rw [cpt_mul, cpt_inv, cpt_inc, inv_mul_cancel]
    have := ih ((inc w (cpt w x))⁻¹ * x) (fun v hv => by
        rw [hc v (fun e => hw (e ▸ hv))]
        exact h1 v (Finset.mem_insert_of_mem hv)) fun v hv => by
      by_cases e : v = w
      · subst e; rw [hw1]; exact ⟨fun _ => rfl, one_mem _⟩
      · rw [hc v e]; exact h2 v (by simp [e, hv])
    have h3 := F.mul_mem (h1 w (Finset.mem_insert_self _ _)) this
    rwa [mul_inv_cancel_left] at h3
def HasLocalComponentMaps (u : GeneralLinearDatum l) (Pi : Cusp E (Fin (n + 1))) (N : Submodule ℂ u.M.Y) : Prop := ∀ w, ∃ j : (Pi.loc w).Y →ₗ[ℂ] u.M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧
  ∀ a y, j ((Pi.loc w).π a y) = u.M.π (inc w a) (j y)
theorem hasLocalComponentMaps_of_irreducible (u : GeneralLinearDatum l) {Zs Pi} (hc : u.d.cor Zs Pi) {N} (hN : IsIrreducibleSubrepresentation u.M N) (hZ : N ≤ part u.d.g u.i Zs) : HasLocalComponentMaps u Pi N := fun w => by
  obtain ⟨j, a, b, c⟩ := u.comparisonCondition.loc Zs Pi hc N hN ⟨1, fun y hy => ⟨hZ hy, fun h => h, fun x => rfl⟩⟩ w
  refine ⟨j, a, b, fun g y => ?_⟩
  have := c (inc w g) (fun v hv => cpt_inc_ne hv g) y
  rwa [show SimpleTraceFormula.cp w (e0 E (n + 1) (inc w g)) = g from cpt_inc w g] at this
theorem split_of_hasLocalComponentMaps (u : GeneralLinearDatum l) {Pi : Cusp E (Fin (n + 1))} {N} (hN : IsIrreducibleSubrepresentation u.M N) (hL : HasLocalComponentMaps u Pi N) (w : Pl E) :
    LocallySymmetricDeRham.LevelFixedVectors.Split (LocA.invariantSubrepresentation₂ u.M N hN.2.1) (inc w) (Pi.loc w).π := by
  obtain ⟨j, a, b, c⟩ := hL w
  exact split_of (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.spl u.d w) u.M N hN u.harm.hm _ (LocalHarmonicAnalysis.locAll.1 E (n + 1) Pi w).1.1.2 j a b c
theorem loc_vec (u : GeneralLinearDatum l) {L : Level ℂ (GLa E (n + 1))} {Pi : Cusp E (Fin (n + 1))} {N} (hN : IsIrreducibleSubrepresentation u.M N) (hL : HasLocalComponentMaps u Pi N)
    {Y} (hY : Y ∈ N) (Y0 : Y ≠ 0) (hI : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M Y) (w : Pl E) : ∃ y : (Pi.loc w).Y, y ≠ 0 ∧
      (∀ g (h : localToAdelicGL w g ∈ L.K), (Pi.loc w).π g y = (L.χ ⟨localToAdelicGL w g, h⟩ : ℂ) • y) ∧
      ∀ z (s : ℂ), u.M.π.asAlgebraHom (MonoidAlgebra.mapDomain (inc w) z) Y = s • Y → (Pi.loc w).π.asAlgebraHom z y = s • y := by
  obtain ⟨m, ι, q, h1, h2, h3⟩ := split_of_hasLocalComponentMaps u hN hL w ⟨Y, hY⟩
  obtain ⟨a, ha⟩ : ∃ a, q a ⟨Y, hY⟩ ≠ 0 := by
    by_contra hh
    have hh' : ∀ a, q a ⟨Y, hY⟩ = 0 := fun a => by
      by_contra h'
      exact hh ⟨a, h'⟩
    have : (⟨Y, hY⟩ : N) = 0 := by rw [← h3]; simp [hh']
    exact Y0 (congrArg Subtype.val this)
  refine ⟨_, ha, fun g h => ?_, fun z s e => ?_⟩
  · rw [← h2, ← chi_inc h, ← map_smul]
    congr 1
    exact Subtype.ext (hI ⟨inc w g, inc_mem h⟩)
  · rw [← alg_eqv' (h2 a), ← map_smul]
    congr 1
    exact Subtype.ext ((sub_alg _ _ _ _ _).trans e)
end HarmonicConstituentLocalVector
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (IsIsotypicVector pullLev)
open LocallySymmetricDeRham.LevelFixedVectors (fin_vec eqv_alg inv_alg inherit iso_congr mem_of_phi tensor line sub_alg split_of alg_eqv alg_eqv')
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HarmonicPureVector
open HarmonicModuleSemisimple HarmonicConstituentLocalVector
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
set_option maxHeartbeats 1000000 in
theorem pure_vec (u : GeneralLinearDatum l) {L : Level ℂ (GLa E (n + 1))} {S} (hL : IsProductLevelGL L S) {Pi : Cusp E (Fin (n + 1))}
    (z : ∀ w, (Pi.loc w).Y) (hz : ∀ w, z w ≠ 0 ∧ ∀ g (h : localToAdelicGL w g ∈ L.K), (Pi.loc w).π g (z w) = (L.χ ⟨localToAdelicGL w g, h⟩ : ℂ) • z w)
    {N} (hN : IsIrreducibleSubrepresentation u.M N) (hLJ : HasLocalComponentMaps u Pi N) :
    ∃ Y ∈ N, Y ≠ 0 ∧ IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M Y ∧ ∀ w r (s : ℂ), (Pi.loc w).π.asAlgebraHom r (z w) = s • z w →
      u.M.π.asAlgebraHom (MonoidAlgebra.mapDomain (inc w) r) Y = s • Y := by
  obtain ⟨J, -, hK, hJS⟩ := hL.prod
  obtain ⟨J', -, hJS', hχ⟩ := hL.ker
  have sp := split_of_hasLocalComponentMaps u hN hLJ
  have hs : ∀ w, LocallySymmetricDeRham.LevelFixedVectors.Irr (Pi.loc w).π := fun w => (LocalHarmonicAnalysis.locAll.1 E (n + 1) Pi w).1.1.2.2
  obtain ⟨Y₀, hY₀, Y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN.1
  have hU : (e0 E (n + 1)).symm ⁻¹' {h | u.M.π h Y₀ = Y₀} ∈ 𝓝 (1 : SimpleTraceFormula.GF E (n + 1)) :=
    ((u.harm.hm.1 Y₀).preimage (e0 E (n + 1)).symm.continuous).mem_nhds (by simp)
  obtain ⟨S₁, V, hV, hSV⟩ := u.d.hS.nhd _ hU
  let S₀ : Finset (Pl E) := S₁ ∪ S
  have hS₀ : ∀ w, w ∉ S₀ → w ∉ S := fun w h h' => h (Finset.mem_union_right _ h')
  have comm : ∀ a w, a ≠ w → ∀ (g : GLv (Fin (n + 1)) a) (g' : GLv (Fin (n + 1)) w), inc a g * inc w g' = inc w g' * inc a g := fun a w h g g' =>
    ((UnitaryTraceFormula.MatrixAlgebraLatticeDatum.spl u.d w).comm g' (inc a g) (cpt_inc_ne h.symm g)).symm
  obtain ⟨Y, YN, h1, h2⟩ := LocallySymmetricDeRham.LevelFixedVectors.tensor (τ := LocA.invariantSubrepresentation₂ u.M N hN.2.1) (j := fun w => inc w) (σ := fun w => (Pi.loc w).π) (u₀ := z)
    comm hs sp (fun w => (hz w).1) S₀ (Y₀ := ⟨Y₀, hY₀⟩) (fun e => Y0 (congrArg Subtype.val e))
  have tail : ∀ x, (∀ v ∈ S₀, cpt v x = 1) → (∀ v, cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) → u.M.π x Y.1 = Y.1 := fun x a b => by
    refine congrArg Subtype.val (h2 x (fun w hw g => ((UnitaryTraceFormula.MatrixAlgebraLatticeDatum.spl u.d w).comm g x (a w hw)).symm) (Subtype.ext ?_))
    have := hSV (e0 E (n + 1) x) (fun v hv => ?_) fun v _ => b v
    · have h' : u.M.π x Y₀ = Y₀ := by simpa using this
      exact h'
    · show cpt v x ∈ V v
      rw [a v (Finset.mem_union_left _ hv)]
      exact mem_of_mem_nhds (hV v)
  have zfix : ∀ w, w ∉ S₀ → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)), (Pi.loc w).π k (z w) = z w := fun w hw k hk => by
    have a1 : localToAdelicGL w k ∈ L.K := by
      rw [hK]; exact loc_mem (J := J) (by rw [hJS w (hS₀ w hw)]; exact hk)
    have a2 : L.χ ⟨localToAdelicGL w k, a1⟩ = 1 := hχ ⟨_, a1⟩ (loc_mem (J := J') (by rw [hJS' w (hS₀ w hw)]; exact hk))
    rw [(hz w).2 k a1, a2]; simp
  have pr : ∀ w, LocallySymmetricDeRham.LevelFixedVectors.IsPureVectorAt (LocA.invariantSubrepresentation₂ u.M N hN.2.1) (fun w => inc w) (fun w => (Pi.loc w).π) z w Y := fun w => by
    by_cases hw : w ∈ S₀
    · exact h1 w hw
    · refine line (sp w) (K := SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (fun k hk => Subtype.ext (tail _ (fun v hv => ?_) fun v => ?_)) fun u' hu' => ?_
      · exact cpt_inc_ne (show v ≠ w from fun e => hw (e ▸ hv)) k
      · by_cases e : v = w
        · subst e; rwa [cpt_inc]
        · rw [cpt_inc_ne e]; exact one_mem _
      · exact UnitaryBaseChange.UQ.sph_line (Pi.loc w) (LocalHarmonicAnalysis.locAll.1 E (n + 1) Pi w).1.1 (z w) u' (hz w).1 (zfix w hw) hu'
  have memF : ∀ x, (∀ v ∈ S₀, cpt v x = 1) → (∀ v, cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) → x ∈ isoF (pulledBackGeneralLinearLevel L) u.M Y.1 := fun x a b => by
    have memJ : ∀ J'' : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), (∀ w ∉ S, J'' w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) → eN E n x ∈ prodGL J'' := fun J'' h =>
      Subgroup.mem_iInf.2 fun v => by
        show cpt v x ∈ J'' v
        by_cases hv : v ∈ S₀
        · rw [a v hv]; exact one_mem _
        · rw [h v (hS₀ v hv)]; exact b v
    have hxK : x ∈ (pulledBackGeneralLinearLevel L).K := by
      show eN E n x ∈ L.K
      rw [hK]; exact memJ J hJS
    refine ⟨hxK, ?_⟩
    have e : (pulledBackGeneralLinearLevel L).χ ⟨x, hxK⟩ = 1 := hχ ⟨eN E n x, hxK⟩ (memJ J' hJS')
    rw [e, tail x a b]; simp
  have lfm : ∀ x, x ∈ (pulledBackGeneralLinearLevel L).K → ∀ v, inc v (cpt v x) ∈ isoF (pulledBackGeneralLinearLevel L) u.M Y.1 := fun x hx v => by
    have hx' : eN E n x ∈ prodGL J := by
      have h : eN E n x ∈ L.K := hx
      rw [hK] at h; exact h
    have hJv : cpt v x ∈ J v := Subgroup.mem_iInf.1 hx' v
    have hloc : localToAdelicGL v (cpt v x) ∈ L.K := by rw [hK]; exact loc_mem hJv
    refine ⟨inc_mem hloc, ?_⟩
    rw [chi_inc hloc]
    obtain ⟨ψ, a1, b1⟩ := pr v
    have := a1 (cpt v x) (z v)
    rw [(hz v).2 _ hloc, map_smul, b1] at this
    exact (congrArg Subtype.val this).symm
  refine ⟨Y.1, Y.2, fun e => YN (Subtype.ext e), fun x => ?_, fun w r s e => ?_⟩
  · have fin := Filter.eventually_cofinite.1 (u.d.hS.ae (e0 E (n + 1) x.1))
    obtain ⟨h, e⟩ : x.1 ∈ isoF (pulledBackGeneralLinearLevel L) u.M Y.1 := fix_all _ S₀ memF (S₀ ∪ fin.toFinset) x.1 (fun v _ => lfm x.1 x.2 v) fun v hv => by
      simp only [Finset.mem_union, not_or] at hv
      exact ⟨fun h => (hv.1 h).elim, by simpa using hv.2⟩
    exact e
  · obtain ⟨ψ, a1, b1⟩ := pr w
    have := alg_eqv (τ := u.M.π) (j := inc w) (σ := (Pi.loc w).π) (f := N.subtype ∘ₗ ψ) (fun g x => congrArg Subtype.val (a1 g x)) r (z w)
    rw [e, map_smul] at this
    simp only [LinearMap.comp_apply, b1, Submodule.subtype_apply] at this
    exact this.symm
end HarmonicPureVector
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (IsIsotypicVector pullLev)
open LocallySymmetricDeRham.LevelFixedVectors (fin_vec eqv_alg inv_alg inherit iso_congr mem_of_phi tensor line sub_alg split_of alg_eqv alg_eqv')
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open HarmonicModuleSemisimple HarmonicConstituentLocalVector HarmonicPureVector
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
set_option maxHeartbeats 1000000 in
theorem vecN_holds : HarmonicModuleLocalVectors := by
  intro E _ _ n _ _ l u L S hL
  have hp : Function.Surjective (eN E n) := (e0 E (n + 1)).surjective
  refine ⟨fun X t θ y y0 yI yE => ?_, fun Zs Pi y₀ z hc y00 hZ hz => ?_⟩
  · obtain ⟨Z, hZ, N, hN, hNZ, hNo, e, ea, y', hy', y'0, ee, inj⟩ := ex_N u y0
    obtain ⟨Pi, hc⟩ := u.comparisonCondition.ex Z hZ
    have yI' : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y' := fun k => by
      have := inherit hN.2.1 ea hy' ee inj (MonoidAlgebra.single k.1 1) ((pulledBackGeneralLinearLevel L).χ k : ℂ) (by
        rw [Representation.asAlgebraHom_single, one_smul]; exact yI k)
      rwa [Representation.asAlgebraHom_single, one_smul] at this
    refine ⟨Z, Pi, y', hc, y'0, fun p => hNZ hy' p trivial, fun p h0 h1 => h0 (orb_zero u (hNo hy') p h1), fun w => ?_⟩
    obtain ⟨zw, a1, a2, a3⟩ := loc_vec u hN (hasLocalComponentMaps_of_irreducible u hc hN hNZ) hy' y'0 yI' w
    refine ⟨zw, a1, a2, fun x r hr => a3 r (θ x) ?_⟩
    rw [← iso_congr yI' (x := t x) (x' := MonoidAlgebra.mapDomain (inc w) r) (mem_of_phi _ hp (by
      rw [map_sub, phi_inc, LocallySymmetricDeRham.LevelFixedVectors.phi_eq]; exact hr))]
    exact inherit hN.2.1 ea hy' ee inj _ _ (yE x)
  · have hZi := (u.comparisonCondition.irr Zs Pi hc).1
    have hle : orb u.M y₀ ≤ part u.d.g u.i Zs := Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact inv_part u hZi x y₀ fun p _ => hZ p)
    obtain ⟨N, hNY, hN⟩ := (harmonic_module_semisimple u).2 (orb u.M y₀) (inv_orb _ _) fun e => y00 (by
      have := mem_orb u.M y₀
      rw [e, Submodule.mem_bot] at this; exact this)
    have hNZ := hNY.trans hle
    obtain ⟨Y, YN, Y0, YI, YE⟩ := pure_vec u hL z hz hN (hasLocalComponentMaps_of_irreducible u hc hN hNZ)
    refine ⟨Y, Y0, fun p => hNZ YN p trivial, YI, fun k hk p h' => orb_zero u (hNY YN) p (hk p h'), fun t w r s hr e => ?_⟩
    rw [iso_congr YI (x := t) (x' := MonoidAlgebra.mapDomain (inc w) r) (mem_of_phi _ hp (by
      rw [map_sub, phi_inc, LocallySymmetricDeRham.LevelFixedVectors.phi_eq]; exact hr))]
    exact YE w r s e
end AutomorphicCohomology
end
end
