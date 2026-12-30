import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Statement
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisMain
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix MeasureTheory

namespace MainClauses.ArithmeticGeometry.Eigen
open RamanujanSelberg (G GK RationalTimesCentre Pl IsAdelicModelComparison IsCuspForm Sat finitePlaceEmbedding)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI cf)
open GeneralLinearForms.MainStatements₂ (IsEigen IsInvariant Foundations)
open Dict (s_vector mem_generated)

variable {k : Fld} [NumberField k] {n : ℕ} {φ : G k n → ℂ} {σ σ' : AutomorphicRepresentationsGL.Cusp k (Fin n)} {e e' : G k n ≃ₜ* GK k n}

theorem model_unique (h : IsAdelicModelComparison e) (h' : IsAdelicModelComparison e') : e = e' := ContinuousMulEquiv.ext fun g =>
  Prod.ext (Prod.ext (funext fun w => ((h g).1 w).trans ((h' g).1 w).symm) (funext fun w => ((h g).2.1 w).trans ((h' g).2.1 w).symm)) ((h g).2.2.trans (h' g).2.2.symm)

theorem isVector_of (he : IsAdelicModelComparison e) (u : σ.Unitary) {ψ} (m : ψ ∈ σ.1) : IsVector (fun g => ψ (e g)) σ := ⟨u, fun e' h => by
  obtain rfl := model_unique he h
  simpa only [ContinuousMulEquiv.apply_symm_apply] using m⟩

theorem comp_symm (e : G k n ≃ₜ* GK k n) (φ : G k n → ℂ) : (fun g => φ (e.symm (e g))) = φ := funext fun g => congrArg φ (e.symm_apply_apply g)

theorem satI_singleton_cf (pos : 0 < n) (v) : satI {cf σ pos} v = AutomorphicTensorProduct.sat (σ.loc v) := Multiset.singleton_bind ..

variable (pos : 0 < n)
include pos

theorem exists_link (c : IsCuspForm φ) : ∃ σ : AutomorphicRepresentationsGL.Cusp k (Fin n), σ.Unitary ∧ RamanujanSelberg.Link φ σ ∧ Agrees φ σ :=
  let ⟨σ, u, l⟩ := RamanujanSelberg.down k ⟨n, pos, φ, c⟩
  have h v := RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n φ σ v l
  ⟨σ, u, l, fun v => (h v).1, fun v => (h v).2.2, l.2⟩

theorem eq_of_sat (u : σ.Unitary) (u' : σ'.Unitary) (h : ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (σ.loc v) = AutomorphicTensorProduct.sat (σ'.loc v)) : σ = σ' :=
  eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (Multiset.singleton_inj.1 (LocalLanglandsTheory.compatibilityPrerequisites_holds.inn.smo k {cf σ pos} {cf σ' pos} (Pairs.unit u) (Pairs.unit u')
    (h.mono fun v x => (satI_singleton_cf pos v).trans (x.trans (satI_singleton_cf pos v).symm)))))).2

theorem sat_unique (c : IsCuspForm φ) {v a b} (h : Sat v φ a) (h' : Sat v φ b) : a = b :=
  let ⟨_, _, _, x⟩ := exists_link pos c
  (x.satake v a h).2.symm.trans (x.satake v b h').2

theorem back (u : σ.Unitary) : ∃ φ, IsCuspForm φ ∧ IsEigen φ ∧ IsVector φ σ ∧ (∀ v, (σ.loc v).Sph → Sat v φ (AutomorphicTensorProduct.sat (σ.loc v))) ∧ (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ (σ.inf τ)) ∧
    GeneralLinearForms.MainStatements₂.FiniteLevel φ ∧ ∃ e ψ, IsAdelicModelComparison e ∧ ψ ∈ σ.fin ∧ (fun g => ψ (e g)) = φ := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k n
  obtain ⟨ψ, m, ne, fix⟩ := RamanujanSelberg.upV k n σ
  obtain ⟨c, lev, s⟩ := s_vector k n σ e pos u he ψ m ne
  have hF := (RamanujanSelberg.isoB k n e he).2.1
  refine ⟨_, c, s.mono fun _ h => ⟨_, h⟩, isVector_of he u m.1, fun v sph => ?_, fun τ => (RamanujanSelberg.infE RamanujanSelberg.isoB k n e ψ τ _ he).2 (RamanujanSelberg.fin_inf k n σ ψ m τ), lev, e, ψ, he, m, rfl⟩
  obtain ⟨-, -, iff, sat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k n σ v
  obtain ⟨α, hα⟩ := iff.1 sph
  rw [show AutomorphicTensorProduct.sat (σ.loc v) = AutomorphicRepresentationsGL.ms α from sat α hα]
  refine ⟨by simp, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show ψ (e (g * _)) = ψ (e g)
    rw [map_mul, hF]
    exact congrFun (fix v sph x ((RamanujanSelberg.hkL k n v).1 ▸ hx)) (e g)
  · refine Eq.trans ?_ (RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n σ v α hα ψ m (fix v sph) ϖ hϖ i hi (e g))
    simp only [RamanujanSelberg.hecke, map_mul, hF]

variable (O : Foundations k) (S : GeneralLinearForms.MainStatements₂.Spectrum.Free)
include O

theorem vector_unique (c : IsCuspForm φ) (h : IsVector φ σ) (h' : IsVector φ σ') : σ = σ' := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k n
  obtain ⟨ψ, m, ne, -⟩ := RamanujanSelberg.upV k n σ
  have cb := RamanujanSelberg.isoC RamanujanSelberg.isoB k n e (fun g => φ (e.symm g)) he ((comp_symm e φ).symm ▸ c)
  have m' := (mem_generated pos he (O.measure n pos) h'.1 (h'.2 e he) cb).1
    ((mem_generated pos he (O.measure n pos) h.1 (h.2 e he) cb).2 ⟨m.1, ne, (RamanujanSelberg.bdd k n σ pos h.1 ψ m ne).bdd⟩)
  obtain ⟨d, -, s⟩ := s_vector k n σ e pos h.1 he ψ m ne
  refine eq_of_sat pos h.1 h'.1 ?_
  filter_upwards [s, (s_vector k n σ' e pos h'.1 he ψ ⟨m'.1, m.2⟩ ne).2.2] with v a b using sat_unique pos d a b

include S

theorem isVector_of_sat (c : IsCuspForm φ) (u : σ.Unitary) (h : ∀ᶠ v in cofinite, Sat v φ (AutomorphicTensorProduct.sat (σ.loc v))) : IsVector φ σ := ⟨u, fun e he => by
  obtain ⟨ψ, m, ne, -⟩ := RamanujanSelberg.upV k n σ
  obtain ⟨d, -, s⟩ := s_vector k n σ e pos u he ψ m ne
  have eq := (S.strong k n φ _ pos c d (h.mono fun _ x => ⟨_, x⟩) (s.mono fun _ x => ⟨_, x⟩)).1 ((h.and s).mono fun _ x => ⟨_, x⟩)
  refine ((mem_generated pos he (O.measure n pos) u m.1 (RamanujanSelberg.bdd k n σ pos u ψ m ne)).1 ?_).1
  rw [← eq, comp_symm]
  exact (O.eigenforms ⟨n, pos, φ, c⟩).1⟩

theorem exists_vector (c : IsCuspForm φ) (h : IsEigen φ) : ∃ σ, IsVector φ σ ∧ Agrees φ σ :=
  let ⟨σ, u, _, x⟩ := exists_link pos c
  ⟨σ, isVector_of_sat pos O S c u (h.mono fun v ⟨a, s⟩ => (x.satake v a s).2 ▸ s), x⟩

theorem forms : Forms k n pos where
  models := ⟨RamanujanSelberg.exists_adelicModelComparison k n, O.measure n pos⟩
  unique φ c h := existsUnique_of_exists_of_unique ((exists_vector pos O S c h).imp fun _ => And.left) fun _ _ => vector_unique pos O c
  parameters φ a π c h := by
    obtain ⟨σ, v, x⟩ := exists_vector pos O S c (h.mono fun _ s => ⟨_, s⟩)
    have p : satI {cf σ pos} =ᶠ[cofinite] a := h.mono fun w s => (satI_singleton_cf pos w).trans (x.satake w _ s).2
    refine ⟨fun y => ⟨σ, Multiset.singleton_inj.1 (LocalLanglandsTheory.compatibilityPrerequisites_holds.inn.smo k _ _ (Pairs.unit y.1) (Pairs.unit v.1) (y.2.trans p.symm)), v⟩, ?_⟩
    rintro ⟨σ', rfl, v'⟩
    obtain rfl := vector_unique pos O c v v'
    exact ⟨v.1, p⟩
  agrees φ σ c h v := by
    obtain ⟨σ', v', x⟩ := exists_vector pos O S c h
    rwa [vector_unique pos O c v v']
  every φ c := (exists_link pos c).imp fun _ h => ⟨h.1, h.2.2⟩
  back σ u := (back pos u).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  finite σ u := ⟨(RamanujanSelberg.upV k n σ).imp fun _ h => ⟨h.1, h.2.1⟩, fun e he ψ m ne =>
    have h := s_vector k n σ e pos u he ψ m ne
    ⟨h.1, h.2.2.mono fun _ x => ⟨_, x⟩⟩⟩
  square σ μ u inv := by
    obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k n
    obtain ⟨ψ, m, ne, -⟩ := RamanujanSelberg.upV k n σ
    obtain ⟨V, a, b, -, same⟩ := Dict.generate O (s_vector k) pos u he m ne
    obtain ⟨η, ⟨un, cen⟩, -⟩ := S.character k ⟨n, pos, V, a, b⟩
    obtain ⟨sound, H, _, _, _, U, J, sp, -⟩ := S.spectrum k n μ η pos inv un
    refine ⟨η, un, fun φ v bd => ?_⟩
    rcases eq_or_ne φ 0 with rfl | ne
    · exact sp.linear.elim fun P h => (h 0).1 P.zero_mem
    have mem := ((galois_rep_definitions_comparison_holds k).2.2.2 ⟨n, pos, V, a, b⟩ σ e same he fun g => φ (e.symm g)).2
      ⟨v.2 e he, fun z => ne (funext fun g => (congrFun (comp_symm e φ) g).symm.trans (congrFun z (e g))), bd.imp fun _ h _ => h _⟩
    rw [comp_symm] at mem
    exact ((sound.forms φ).1 ⟨((b φ mem).ge mem).1, cen φ mem⟩).1

end MainClauses.ArithmeticGeometry.Eigen
