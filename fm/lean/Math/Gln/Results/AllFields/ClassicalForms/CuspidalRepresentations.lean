import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.BorelJacquetCuspForms
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormParameter
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.StrongMultiplicityOne

set_option autoImplicit false

open NumberField Matrix Filter
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Spec
open RamanujanSelberg (G Ad lie elementaryLieDerivative capelli blockScalarDiagonal Sat)
open AutomorphicRepresentation (Rep InfiniteAdeleSpace jArch finiteAdelicInclusion rt UnitaryMatrices AtInf Stable)
open GeneralLinearForms.MainStatements₂ (generated IsEigen)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary Reps IsModule IsAutomorphicCusp free)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem at_imp {P Q T : ∀ (𝕜 : Type) [RCLike 𝕜], (GL (Fin n) 𝕜 →* G F n) → Prop} (p : AtInf P) (q : AtInf Q)
    (h : ∀ (𝕜 : Type) [RCLike 𝕜] j, P 𝕜 j → Q 𝕜 j → T 𝕜 j) : AtInf T :=
  fun w => ⟨fun e => h _ _ ((p w).1 e) ((q w).1 e), fun e c => h _ _ ((p w).2 e c) ((q w).2 e c)⟩
theorem at_lie {V : Submodule ℂ (G F n → ℂ)} (h : Stable V) : AtInf fun _ _ j => ∀ X, ∀ φ ∈ V, lie j X φ ∈ V :=
  fun w => ⟨fun e X φ m => ((h φ m).1 w).1 e X, fun e c X φ m => ((h φ m).1 w).2 e c X⟩

section
variable {𝕜 H : Type} [RCLike 𝕜] [Group H] {j : GL (Fin n) 𝕜 →* H} {V : Submodule ℂ (H → ℂ)} (h : ∀ X, ∀ φ ∈ V, lie j X φ ∈ V)
include h
theorem laplacian_mem : ∀ φ ∈ V, laplacian j φ ∈ V := fun φ m => by
  have : laplacian j φ = (-(1 / 2) : ℂ) • ∑ a, ∑ b, (lie j (single a b 1) (lie j (single b a 1) φ) - lie j (single a b RCLike.I) (lie j (single b a RCLike.I) φ)) :=
    funext fun g => by simp only [laplacian, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul]
  rw [this]
  exact V.smul_mem _ (V.sum_mem fun a _ => V.sum_mem fun b _ => V.sub_mem (h _ _ (h _ _ m)) (h _ _ (h _ _ m)))
theorem capelli_mem (u : ℂ) : ∀ φ ∈ V, capelli j u φ ∈ V := fun φ m => by
  have d (a b) : ∀ ψ ∈ V, elementaryLieDerivative j a b ψ ∈ V := fun ψ q => by
    have : elementaryLieDerivative j a b ψ = (Module.finrank ℝ 𝕜 : ℂ)⁻¹ • (lie j (single a b 1) ψ - Complex.I • lie j (single a b RCLike.I) ψ) :=
      funext fun g => by simp only [elementaryLieDerivative, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
    rw [this]
    exact V.smul_mem _ (V.sub_mem (h _ _ q) (V.smul_mem _ (h _ _ q)))
  have f (σ : Equiv.Perm (Fin n)) (c : Fin n → ℂ) (L : List (Fin n)) : L.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then c b * f x else 0) φ ∈ V := by
    induction L with
    | nil => exact m
    | cons b L ih =>
      rw [List.foldr_cons]
      split_ifs
      · exact V.add_mem (d _ _ _ ih) (V.smul_mem (c b) ih)
      · exact V.add_mem (d _ _ _ ih) V.zero_mem
  have := V.sum_mem (t := Finset.univ) fun σ _ => V.smul_mem ((σ.sign : ℤ) : ℂ) (f σ (fun b => u + ((n : ℂ) - 1) / 2 - b.val) (List.finRange n))
  refine Set.mem_of_eq_of_mem (funext fun g => ?_) this
  rw [Finset.sum_apply]
  rfl
end

variable (b : Basic F n) {η : (Ad F)ˣ →* ℂ} {S : Reps n η → Submodule ℂ (G F n → ℂ)} {π : Rep F n}
include b

theorem total_mem {V : Submodule ℂ (G F n → ℂ)} (h : Stable V) : ∀ φ ∈ V, total φ ∈ V := fun φ m =>
  have := b.named _ (at_lie h)
  V.add_mem (V.sum_mem fun w _ => laplacian_mem (this.1 w) φ m) (V.sum_mem fun w _ => laplacian_mem (this.2 w) φ m)

theorem stable {N : Submodule ℂ (G F n → ℂ)} (h : IsModule η N) : Stable N := fun φ m => by
  refine ⟨at_imp lie_all lie_all fun _ _ j l _ X => ?_, fun κ hκ => (h φ m).2.2 (jArch κ) ?_, fun y => (h φ m).2.2 (finiteAdelicInclusion y) ?_⟩
  · obtain ⟨Y, e⟩ := l X
    rw [e]
    exact (h φ m).2.1 Y
  · have := (b.parts.2.1 κ 1).1
    rw [map_one, mul_one] at this
    rw [this]
    exact hκ
  · have := (b.parts.2.1 1 y).1
    rw [map_one, one_mul] at this
    rw [this]
    exact one_mem _

theorem module (hn : 0 < n) {V : Submodule ℂ (G F n → ℂ)} (h : Stable V) (a : ∀ φ ∈ V, IsAutomorphicCusp η φ) : IsModule η V := fun φ m => by
  have := GeneralLinearForms.Main.Top.s_Ra_adelesLocallyCompact F
  have h3 : GeneralLinearForms.BorelJacquet.St_lie F n := GeneralLinearForms.BorelJacquet.borelJacquet_lie_algebra_action hn (GeneralLinearForms.BorelJacquet.exponentials_generate hn)
  obtain ⟨r, e, fr⟩ := frame h3
  refine ⟨a φ m, fun X => ?_, fun y hy => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (fr.cas.1.ge (Submodule.mem_top (x := X)))
    refine Set.mem_of_eq_of_mem (GeneralLinearForms.BorelJacquet.BorelJacquetFiniteDimension.D_sum h3 ⟨(a φ m).smooth, (a φ m).level⟩ c) (V.sum_mem fun i _ => V.smul_of_tower_mem _ ?_)
    obtain ⟨w, X, q⟩ | ⟨w, X, q⟩ := fr.place i
    · rw [q, ← lie_real]
      exact (b.named _ (h φ m).1).1 w X
    · rw [q, ← lie_complex]
      exact (b.named _ (h φ m).1).2 w X
  · obtain ⟨x, q⟩ := b.parts.1 y
    have := (h _ ((h φ m).2.2 x)).2.1 _ hy
    rwa [← FlathDecomposition.Groups.rightTranslate_mul, ← q] at this

theorem link (M : GeneralLinearForms.MainStatements₂.Spectrum.Matches η S) (u : AuxiliaryRepCondition π) (A : Reps n η) {f} (m : f ∈ π.V) (ne : f ≠ 0) (a : f ∈ A.1) : π.V = S A := by
  have s := (M.simple.2 _).2 ⟨A, rfl⟩
  have st := stable b s.1
  have sv := π.irr.2.1
  have f' : f ∈ S A := (M.vectors A f).2 (.inr ⟨a, (cc b (π.aut f m).toSmFin).2, kFinite_iff_borelJacquet.1 (π.aut f m).compactFinite⟩)
  have i : Stable (π.V ⊓ S A) := fun φ q => ⟨at_imp (sv φ q.1).1 (st φ q.2).1 fun _ _ _ x y X => ⟨x X, y X⟩,
    fun κ hκ => ⟨(sv φ q.1).2.1 κ hκ, (st φ q.2).2.1 κ hκ⟩, fun y => ⟨(sv φ q.1).2.2 y, (st φ q.2).2.2 y⟩⟩
  have le : π.V ≤ S A := inf_eq_left.1 ((π.irr.2.2.2 _ i (u.1.2.1.le.trans bot_le) inf_le_left).resolve_left fun q =>
    ne ((q.trans u.1.2.1).le ⟨m, f'⟩))
  exact (s.2.2 _ le (module b u.1.1 sv fun φ q => (s.1 φ (le q)).1)).resolve_left fun q => ne (q.le m)

omit b in
theorem eigen (c : π.Cuspidal) : ∀ ψ ∈ π.V, IsEigen ψ := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  obtain ⟨σ, -, q⟩ := AutomorphicRepComparison.dnR F n e he π c
  rw [q]
  rintro _ ⟨ψ, m, rfl⟩
  exact (AutomorphicRepComparison.Lt.sat_ae AutomorphicRepComparison.u1 c.1 he ((AutomorphicRepComparison.u1 F n c.1 σ).1.le m)).mono fun _ h => ⟨_, h⟩

theorem forth (u : AuxiliaryRepCondition π) : ∃ η, IsUnitary η ∧ ∃ (S : _) (A : Reps n η), GeneralLinearForms.MainStatements₂.Spectrum.Matches η S ∧ π.V = S A := by
  obtain ⟨c, -, f, m, ne, -⟩ := (ArchimedeanWeilGroup.formLink F).1 n π u.1 u.2
  have s := GeneralLinearForms.MainStatements₂.Form.strong n u.1.1 f (c f m ne)
  have g := (GeneralLinearForms.MainStatements₂.Spectrum.rep_iff u.1.1 _).2 ⟨f, (s.2.2.2 ⟨c f m ne, eigen u.1 f m⟩).1, rfl⟩
  obtain ⟨η, ⟨un, ce⟩, -⟩ := free.character F ⟨n, u.1.1, _, g.1, g.2⟩
  obtain ⟨-, S, M⟩ := free.borelJacquet F n η u.1.1 un
  exact ⟨η, un, S, ⟨_, g, ce⟩, M, link b M u _ m ne s.1⟩

theorem back (hn : 0 < n) (M : GeneralLinearForms.MainStatements₂.Spectrum.Matches η S) (A : Reps n η) : ∃ π : Rep F n, AuxiliaryRepCondition π ∧ π.V = S A := by
  obtain ⟨⟨φ, a⟩, g⟩ := A.2.1
  obtain ⟨e, m, c, E⟩ := (GeneralLinearForms.MainStatements₂.Form.strong n hn φ ((g φ a).ge a).1).2.1
  rw [← GeneralLinearForms.MainStatements₂.Form.gen, g φ a] at m
  obtain ⟨π, cu, un, s⟩ := (ArchimedeanWeilGroup.formLink F).2 ⟨n, hn, e, c⟩
  obtain ⟨c', -, f, q, ne, s'⟩ := (ArchimedeanWeilGroup.formLink F).1 n π cu un
  have := (free.strong F n e f hn c (c' f q ne) E (eigen cu f q)).1 (E.mono fun v ⟨x, h⟩ => ⟨x, h, s' v x (s v x h)⟩)
  refine ⟨π, ⟨cu, un⟩, link b M ⟨cu, un⟩ A q ne ?_⟩
  rw [← g e m, this, GeneralLinearForms.MainStatements₂.Form.gen]
  exact (GeneralLinearForms.MainStatements₂.Form.strong n hn f (c' f q ne)).1

omit b in
theorem vectors (hn : 0 < n) (M : GeneralLinearForms.MainStatements₂.Spectrum.Matches η S) (u : AuxiliaryRepCondition π) {A : Reps n η} (h : π.V = S A) (ψ) :
    ψ ∈ π.V ↔ ψ = 0 ∨ ψ ∈ (GeneralLinearForms.MainStatements₂.CuspidalRep.mk n hn A.1 A.2.1.1 A.2.1.2).forms ∧ KFinite ψ :=
  ⟨fun m => ((M.vectors A ψ).1 (h.le m)).imp_right fun q => ⟨⟨q.1, eigen u.1 ψ m, level_iff.2 q.2.1⟩, kFinite_iff_borelJacquet.2 q.2.2⟩,
    fun q => h.ge ((M.vectors A ψ).2 (q.imp_right fun q => ⟨q.1.1, level_iff.1 q.1.2.2, kFinite_iff_borelJacquet.1 q.2⟩))⟩

end MainClauses.ArithmeticGeometry.Congruence.Spec
