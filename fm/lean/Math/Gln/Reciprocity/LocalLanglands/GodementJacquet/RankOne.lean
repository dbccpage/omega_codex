import Gln.Reciprocity.LocalLanglands.GodementJacquet.TestFunctions
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

namespace RankOneCase

section
variable {F : Type} [NormedField F] {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin 1) F) V}

theorem ext {g h : GL (Fin 1) F} (e : g.val 0 0 = h.val 0 0) : g = h :=
  Units.ext (Matrix.ext fun i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0, e])

theorem comm (g h : GL (Fin 1) F) : g * h = h * g := ext (by simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, mul_comm])

theorem trivial_near (s : SymplecticTransfer.Smooth π) (i : SymplecticTransfer.Irred π) : ∀ᶠ h in nhds 1, π h = 1 := by
  have := i.1
  obtain ⟨y, ne⟩ := exists_ne (0 : V)
  filter_upwards [(s y).mem_nhds (show π 1 y = y by rw [map_one, Module.End.one_apply])] with h fix
  have top := (i.2 (LinearMap.eqLocus (π h) 1) fun g z (k : π h z = z) => show π h (π g z) = π g z by
    rw [← Module.End.mul_apply, ← map_mul, comm, map_mul, Module.End.mul_apply, k]).resolve_left fun b =>
      ne ((Submodule.eq_bot_iff _).1 b y fix)
  exact LinearMap.eqLocus_eq_top.1 top

theorem smooth_dual (t : ∀ᶠ h in nhds 1, π h = 1) (l : Module.Dual ℂ V) : WeightedShifting.Smooth π.dual l := by
  refine isOpen_iff_mem_nhds.2 fun g (fix : π.dual g l = l) => ?_
  have c : Tendsto (fun h : GL (Fin 1) F => h⁻¹ * g) (nhds g) (nhds 1) := (continuous_inv.mul continuous_const).tendsto' _ _ (inv_mul_cancel g)
  filter_upwards [c.eventually t] with h e
  have : π h⁻¹ = π g⁻¹ := by rw [← mul_inv_cancel_right h⁻¹ g, map_mul, e, one_mul]
  show π.dual h l = l
  rw [Representation.dual_apply, this, ← Representation.dual_apply, fix]

theorem continuous_coef (t : ∀ᶠ h in nhds 1, π h = 1) (l : Module.Dual ℂ V) (y : V) : Continuous (WeightedShifting.coef π l y) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_)
  have c : Tendsto (fun h : GL (Fin 1) F => g⁻¹ * h) (nhds g) (nhds 1) := (continuous_const.mul continuous_id).tendsto' _ _ (inv_mul_cancel g)
  filter_upwards [c.eventually t] with h e
  rw [WeightedShifting.coef, WeightedShifting.coef, ← mul_inv_cancel_left g h, map_mul, e, mul_one]

theorem moderate_inverted {n : ℕ} {c : GL (Fin n) F → ℂ} (h : WeightedShifting.Moderate c) : WeightedShifting.Moderate (WeightedShifting.inverted c) :=
  let ⟨C, N, h⟩ := h
  ⟨C, N, fun g => by have := h g⁻¹; rwa [inv_inv, max_comm] at this⟩

theorem integrable_mul [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {n : ℕ} {μ : Measure F} {Φ W : WeightedShifting.Mx n F → ℂ} (t : WeightedShifting.IsTest Φ)
    (h : LocallyIntegrable W (WeightedShifting.mat μ n)) : Integrable (Φ * W) (WeightedShifting.mat μ n) :=
  h.integrable_smul_left_of_hasCompactSupport t.1.continuous t.2

theorem test_iff {Φ : WeightedShifting.Mx 1 F → ℂ} : WeightedShifting.IsTest Φ ↔ IsLocallyConstant (fun y => Φ ![y]) ∧ HasCompactSupport fun y => Φ ![y] := by
  let e := Homeomorph.funUnique (Fin 1) (Fin 1 → F)
  have a : (fun y => Φ ![y]) = Φ ∘ e.symm := funext fun y => congrArg Φ (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  rw [a]
  refine ⟨fun h => ⟨h.1.comp_continuous e.symm.continuous, h.2.comp_homeomorph _⟩, fun h => ?_⟩
  have b : Φ = (Φ ∘ e.symm) ∘ e := funext fun y => congrArg Φ (e.symm_apply_apply y).symm
  rw [b]
  exact ⟨h.1.comp_continuous e.continuous, h.2.comp_homeomorph _⟩
end

variable {x : Pt} {ψ : AddChar x.K Circle} {ρ : Rp (GLv (Fin 1) x.v)}

theorem mem_whittaker_iff_mem_coeffs (good : ρ.Good) {W} : W ∈ Wh ρ ψ ↔ W ∈ WeightedShifting.coeffs ρ.π := by
  refine ⟨fun ⟨Λ, _, y, e⟩ => ⟨y, Λ, smooth_dual (trivial_near good.1 good.2) Λ, e⟩, fun ⟨y, l, _, e⟩ => ⟨l, fun u h z => ?_, y, e⟩⟩
  have z₀ : SymplecticTransfer.supA u.val = 0 := by
    rw [SymplecticTransfer.supA, Fin.sum_univ_one, Fin.sum_univ_one, if_neg fun k => k.1.ne rfl]
  have u₁ : u = 1 := RankOneCase.ext (h 0 0 le_rfl)
  have p : (ψ (SymplecticTransfer.supA u.val) : ℂ) = 1 := (congrArg (fun a => (ψ a : ℂ)) z₀).trans (congrArg (fun a : Circle => (a : ℂ)) ψ.map_zero_eq_one)
  rw [p, u₁, map_one, Module.End.one_apply, one_mul]

theorem tilde_eq (W : GLv (Fin 1) x.v → ℂ) : tilde W = WeightedShifting.inverted W := funext fun g => congrArg W (by
  have t : (g⁻¹).valᵀ = (g⁻¹).val := Matrix.ext fun i j => by rw [Subsingleton.elim i j, transpose_apply]
  have j : SymplecticTransfer.Jn 1 x.K = 1 := ext ((SymplecticTransfer.Jn_val _ _).trans ((if_pos (Subsingleton.elim _ _)).trans (Matrix.one_apply_eq _).symm))
  have k : AutomorphicRepresentationsGL.toGL (g⁻¹).val = g⁻¹ := Units.ext (Classical.epsilon_spec (p := fun h : GLv (Fin 1) x.v => h.val = (g⁻¹).val) ⟨_, rfl⟩)
  rw [t, k]
  exact (congrArg (· * g⁻¹) j).trans (one_mul _))

end RankOneCase

theorem j_one (given : J_given) (measure : J_measure) (words : GodementJacquetIntegrals) (model : J_model) : J_one := by
  intro x ρ ψ good psi _ P Pd ε
  obtain ⟨⟨δ, sd⟩, κ, κ0, -, hE, -⟩ := words x ψ psi
  obtain ⟨wh, const, sgn⟩ := model x 1 ρ ψ one_pos good psi
  have : BorelSpace x.K := ⟨rfl⟩
  have : ProperSpace x.K := SymplecticTransfer.fvProper x.v
  obtain ⟨T, L⟩ := given.1 x.K (selfDual x ψ) (complexChar x ψ) δ 1 sd one_pos
  have hat_eq (Φ : WeightedShifting.Mx 1 x.K → ℂ) : hat ψ (fun z => Φ ![z]) = fun z => WeightedShifting.transform (selfDual x ψ) (complexChar x ψ) Φ ![z] :=
    funext ((measure x ψ psi).2.2 Φ)
  have nice {c} (hc : c ∈ WeightedShifting.coeffs ρ.π) : (Continuous c ∧ WeightedShifting.Moderate c) ∧ Continuous (WeightedShifting.inverted c) ∧ WeightedShifting.Moderate (WeightedShifting.inverted c) := by
    have m : WeightedShifting.Moderate c := by
      rcases (wh c).1 ((RankOneCase.mem_whittaker_iff_mem_coeffs good).2 hc) with rfl | ⟨Λ, y, m, rfl⟩
      · exact ⟨0, 0, fun g => by simp⟩
      · exact m.moderate y
    obtain ⟨y, l, -, rfl⟩ := hc
    have k := RankOneCase.continuous_coef (RankOneCase.trivial_near good.1 good.2) l y
    exact ⟨⟨k, m⟩, k.comp continuous_inv, RankOneCase.moderate_inverted m⟩
  have int {Φ : WeightedShifting.Mx 1 x.K → ℂ} (t : WeightedShifting.IsTest Φ) {c : GLv (Fin 1) x.v → ℂ} (h : Continuous c ∧ WeightedShifting.Moderate c) :
      ∀ᶠ s in Germ.far, Integrable (Φ * WeightedShifting.weighted c s) (WeightedShifting.mat (selfDual x ψ) 1) := (L c h.1 h.2).mono fun s k => RankOneCase.integrable_mul t k
  have germ {Φ : WeightedShifting.Mx 1 x.K → ℂ} (t : WeightedShifting.IsTest Φ) {c : GLv (Fin 1) x.v → ℂ} (h : Continuous c ∧ WeightedShifting.Moderate c) (b : ℂ) :
      ∀ᶠ s in Germ.far, PsiE c (fun _ => b) (fun y => Φ ![y]) s = κ * b * godementJacquetZeta x ψ Φ c s := (int t h).mono fun s k => hE c Φ b s k
  have germ' {Φ : WeightedShifting.Mx 1 x.K → ℂ} (t : WeightedShifting.IsTest Φ) {c : GLv (Fin 1) x.v → ℂ} (h : Continuous c ∧ WeightedShifting.Moderate c) :
      ∀ᶠ s in Germ.far, godementJacquetZeta x ψ Φ c s = PsiE c (fun _ => κ⁻¹) (fun y => Φ ![y]) s :=
    (germ t h κ⁻¹).mono fun s k => by rw [k, mul_inv_cancel₀ κ0, one_mul]
  have inv : (fun _ => κ⁻¹) ∈ Wh (triv (GLv (Fin 1) x.v)) ψ⁻¹ := (const _).2 ⟨_, rfl⟩
  have down {Φ : WeightedShifting.Mx 1 x.K → ℂ} (t : WeightedShifting.IsTest Φ) : (fun y => Φ ![y]) ∈ SymplecticTransfer.SchwartzBruhatSpace 1 x.v := RankOneCase.test_iff.1 t
  have up {φ} (t : φ ∈ SymplecticTransfer.SchwartzBruhatSpace 1 x.v) : ∃ Φ : WeightedShifting.Mx 1 x.K → ℂ, WeightedShifting.IsTest Φ ∧ φ = fun y => Φ ![y] := ⟨fun m => φ (m 0), RankOneCase.test_iff.2 t, rfl⟩
  have first : GeneratesLFactorIdeal x.v {Z | ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ WeightedShifting.coeffs ρ.π, Z = godementJacquetZeta x ψ Φ c} P ↔
      GeneratesLFactorIdeal x.v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh (triv (GLv (Fin 1) x.v)) ψ⁻¹, ∃ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace 1 x.v, Ψ = PsiE W W' Φ} P := by
    refine Germ.genL_iff_of_covers ?_ ?_
    · rintro _ ⟨Φ, t, c, hc, rfl⟩
      exact ⟨1, _, ⟨c, (RankOneCase.mem_whittaker_iff_mem_coeffs good).2 hc, _, inv, _, down t, rfl⟩, (germ' t (nice hc).1).mono fun s k => k.trans (one_mul _).symm⟩
    · rintro _ ⟨W, w, W', w', φ, t₀, rfl⟩
      obtain ⟨b, rfl⟩ := (const W').1 w'
      obtain ⟨Φ, t, rfl⟩ := up t₀
      have hc := (RankOneCase.mem_whittaker_iff_mem_coeffs good).1 w
      exact ⟨κ * b, _, ⟨Φ, t, W, hc, rfl⟩, germ t (nice hc).1 b⟩
  have second : GeneratesLFactorIdeal x.v {Z | ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ WeightedShifting.coeffs ρ.π, Z = godementJacquetZeta x ψ Φ (WeightedShifting.inverted c)} Pd ↔
      GeneratesLFactorIdeal x.v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh (triv (GLv (Fin 1) x.v)) ψ⁻¹, ∃ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace 1 x.v, Ψ = PsiE (tilde W) (tilde W') Φ} Pd := by
    refine Germ.genL_iff_of_covers ?_ ?_
    · rintro _ ⟨Φ, t, c, hc, rfl⟩
      refine ⟨1, _, ⟨c, (RankOneCase.mem_whittaker_iff_mem_coeffs good).2 hc, _, inv, _, down t, rfl⟩, ?_⟩
      rw [RankOneCase.tilde_eq c]
      exact (germ' t (nice hc).2).mono fun s k => k.trans (one_mul _).symm
    · rintro _ ⟨W, w, W', w', φ, t₀, rfl⟩
      obtain ⟨b, rfl⟩ := (const W').1 w'
      obtain ⟨Φ, t, rfl⟩ := up t₀
      have hc := (RankOneCase.mem_whittaker_iff_mem_coeffs good).1 w
      rw [RankOneCase.tilde_eq W]
      exact ⟨κ * b, _, ⟨Φ, t, W, hc, rfl⟩, germ t (nice hc).2 b⟩
  constructor
  · intro h
    refine ⟨first.1 h.factor, second.1 h.dual, fun W w W' w' φ t₀ e e' q q' s => ?_⟩
    obtain ⟨b, rfl⟩ := (const W').1 w'
    obtain ⟨Φ, t, rfl⟩ := up t₀
    have hc := (RankOneCase.mem_whittaker_iff_mem_coeffs good).1 w
    rw [RankOneCase.tilde_eq W, hat_eq] at q'
    rw [sgn, one_pow, one_mul]
    exact Germ.Equation.scale (h.equation Φ t W hc) (h.equation_zero hc) (germ t (nice hc).1 b) (germ (T Φ t).1 (nice hc).2 b) e e' q q' s
  · rintro ⟨a₁, a₂, a₃⟩
    refine ⟨fun Φ t c hc => (int t (nice hc).1).and (int t (nice hc).2), first.2 a₁, second.2 a₂, fun Φ t c hc => ?_⟩
    have E := a₃ c ((RankOneCase.mem_whittaker_iff_mem_coeffs good).2 hc) _ inv _ (down t)
    rw [RankOneCase.tilde_eq c, hat_eq, sgn, one_pow] at E
    simp only [one_mul] at E
    exact Germ.Equation.congr E (germ' t (nice hc).1) (germ' (T Φ t).1 (nice hc).2)

end LocalLanglandsTheory
