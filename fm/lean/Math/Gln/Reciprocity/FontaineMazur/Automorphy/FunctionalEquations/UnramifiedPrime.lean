import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Systems
import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.LocalTerms
import Gln.Reciprocity.FontaineMazur.Automorphy.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Global
import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Gamma
import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.AdelicModels
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanFactors

open NumberField Filter Topology

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {n p : ℕ} {Z : System E}

open Equations

theorem Equations.exists_slow_gam {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (hn : 0 < n) (u : π.Unitary) :
    ∃ a b, RankinSelbergTheory.Gam π (trivialForm E) a b ∧ ∃ θ ∈ slow, ∀ᵐ t, (phase a t - phase b t) / 2 = θ t := by
  have u' : (trivialForm E).Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨a, b, gam⟩ := RankinSelbergTheory.Main.fe E n 1 π _ hn one_pos u u'
  replace gam := gam _ _ u u' (BaseChangeAndInduction.SupportCharacterSeparation.same_self _) (BaseChangeAndInduction.SupportCharacterSeparation.same_self _)
  obtain ⟨d, hd⟩ := TotallyRealFunctoriality.Ba.ind_ex π
  obtain ⟨d', hd'⟩ := TotallyRealFunctoriality.Ba.ind_ex (trivialForm E)
  obtain ⟨c, ne, eq⟩ := RankinSelbergTheory.Main.gj0 E n π _ _ _ _ _ _ _ _ _ a b hn u u' hd hd' gam
  obtain ⟨G, G', eq, ⟨hG, θ, mem, line⟩, hG', θ', mem', line'⟩ : ∃ G G' : ℂ → ℂ, (∀ s, a s * G s = b s * G' s) ∧ IsSlow G ∧ IsSlow G' := by
    simp only [mul_comm c (b _), mul_assoc, sub_eq_add_neg ((1 : ℂ) - _)] at eq
    exact ⟨_, _, eq, .mul (.prod fun _ => .prod fun _ => (IsSlow.iR _ _).one_sub) (.prod fun _ => .prod fun _ => (IsSlow.iC _ _).one_sub),
      .mul (.const ne) (.mul (.prod fun _ => .prod fun _ => .iR _ _) (.prod fun _ => .prod fun _ => .iC _ _))⟩
  refine ⟨a, b, gam, (2⁻¹ : ℝ) • (θ' - θ), slow.smul_mem _ (sub_mem mem' mem), ?_⟩
  filter_upwards [line, line', phase_mul ⟨gam.1, gam.2.2.1⟩ hG, phase_mul ⟨gam.2.1, gam.2.2.2.1⟩ hG'] with t h1 h2 h3 h4
  simp only [eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h3 ⊢
  linarith

theorem Equations.terms_eq {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (hn : 0 < n) (u : π.Unitary) (almost : ∀ᶠ v in cofinite, HasSatake v π (Z v))
    (above : ∀ v : Place E, v.residueChar = p → HasSatake v π (Z v)) (norm : ∀ v, HasSatake v π (Z v) → ∀ z ∈ Z v, ‖z‖ ≤ 1)
    (h : HasCompletion (fieldSums Z)) (hp : p.Prime) (j : ℕ) : terms (fieldSums Z) (point p j) = fieldSums Z p (j + 1) := by
  classical
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 almost).exists_finset
  have good {v} (hv : v ∉ S) : HasSatake v π (Z v) := by_contra fun no => hv ((hS v).2 no)
  obtain ⟨Z', out, same⟩ : ∃ Z', LeavesOut (fun v => (factor v π (trivialForm E)).1) Z' S ∧ ∀ v, HasSatake v π (Z v) → Z' v = Z v := by
    refine ⟨fun v => if HasSatake v π (Z v) then Z v else 0, ⟨⟨n, ?_⟩, fun v hv => if_neg ((hS v).1 hv),
      fun v hv => by simpa [good hv] using (good hv).standard hn⟩, fun _ k => if_pos k⟩
    constructor <;> intro v <;> split_ifs with k
    exacts [k.card.le, n.zero_le, norm v k, by simp]
  obtain ⟨a, b, gam, θ, mem, line⟩ := exists_slow_gam hn u
  obtain ⟨κ, e⟩ : ∃ κ : ℝ, EulerPhase (fieldSums Z') fun t =>
      (phase a t - phase b t) / 2 + ∑ v ∈ S, phase (AutomorphicRepresentationsGL.evq v (factor v π (trivialForm E)).1) t - κ :=
    ⟨_, eulerPhase_of_gam hn one_pos u BaseChangeAndInduction.Ar.one_unitary gam out (T := S ∪ dividing E (discr E).natAbs) fun v hv => by
      rw [Finset.notMem_union, mem_dividing (Int.natAbs_ne_zero.2 (discr_ne_zero E))] at hv
      exact (good hv.1).exponent_eq_zero (hasSatake_trivial v) hn one_pos (unram hv.2)⟩
  have completes : Completes (fieldSums Z') (terms (fieldSums Z)) (conductor (fieldSums Z)) :=
    ⟨h.1, (h.2.and (eventually_above (almost.mono same))).mono fun q k => fieldSums_congr k.2 ▸ k.1⟩
  rw [point_of_ae (completes.unique completes.hasCompletion).1 hp j, ← fieldSums_congr fun v hv => same v (above v hv)]
  refine completes.hasCompletion.terms_eq (S := {p}ᶜ) (eulerPhase_congr e (line.mono fun t ht => ?_))
    (Submodule.add_mem_sup (sub_mem mem (const_mem_slow κ)) (sum_mem fun v hv =>
      phase_mem_periodic (T := {p}ᶜ) (v := v) (fun k => (hS v).1 hv (above v k)) (factor v π (trivialForm E)).1)) hp (by simp) j
  simp only [ht, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]; ring

theorem terms_eq_of_heckeM {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {t : Place E → Fin n → ℂ} (hn : 0 < n) (unitary : π.Unitary)
    (almost : ∀ᶠ v in cofinite, AutomorphicRepresentationsGL.HeckeM (π.loc v) (t v)) (above : ∀ v : Place E, v.residueChar = p → AutomorphicRepresentationsGL.HeckeM (π.loc v) (t v))
    (rh : ObeysRiemann (ofFn t)) (h : HasCompletion (fieldSums (ofFn t))) (hp : p.Prime) (j : ℕ) :
    terms (fieldSums (ofFn t)) (point p j) = fieldSums (ofFn t) p (j + 1) := by
  have sat : ∀ᶠ v in cofinite, HasSatake v π (ofFn t v) := almost.mono fun _ k => ⟨_, k, rfl⟩
  exact terms_eq hn unitary sat (fun v hv => ⟨_, above v hv, rfl⟩) (fun _ k => norm_le_one hn unitary sat rh (k.standard hn)) h hp j

theorem terms_eq_of_sat (f : RamanujanSelberg.Form E) (almost : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (Z v))
    (above : ∀ v : Place E, v.residueChar = p → RamanujanSelberg.Sat v f.φ (Z v)) (rh : ObeysRiemann Z) (h : HasCompletion (fieldSums Z))
    (hp : p.Prime) (j : ℕ) : terms (fieldSums Z) (point p j) = fieldSums Z p (j + 1) := by
  obtain ⟨π, α, u, hα⟩ := Bridges.exists_cusp f.pos f.cusp
  have sat : ∀ᶠ v in cofinite, HasSatake v π (Z v) := almost.mono fun v k => ⟨_, hα v _ k⟩
  exact terms_eq f.pos u sat (fun v hv => ⟨_, hα v _ (above v hv)⟩) (fun _ k => norm_le_one f.pos u sat rh (k.standard f.pos)) h hp j

theorem terms_zeta (h : HasCompletion (fieldSums fun _ : Place E => {1})) (hp : p.Prime) (j : ℕ) :
    terms (fieldSums fun _ : Place E => {1}) (point p j) = fieldSums (fun _ : Place E => {1}) p (j + 1) :=
  terms_eq one_pos BaseChangeAndInduction.Ar.one_unitary (.of_forall hasSatake_trivial) (fun v _ => hasSatake_trivial v) (by simp) h hp j

end FontaineMazurTheory.Automorphy.Completion
