import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.InvariantCutoff
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ConjugateStar
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.CochainMaps
section
open scoped Matrix Topology Classical Kronecker
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HomotopyLimitLocality
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}

theorem d_loc {f g : Frm G Gf ι δ} (γ x : G × Gf) (h : ∀ᶠ z in 𝓝 x.1, f (z, x.2) = g (γ * (z, x.2))) :
    dExt w f x = dExt w g (γ * x) := by
  have h0 : f x = g (γ * x) := h.self_of_nhds
  unfold dExt
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : rightDerivative S (S.Y i) f x = rightDerivative S (S.Y i) g (γ * x) := by
    have c : Tendsto (fun t => x.1 * S.ex (S.Y i) t) (𝓝 0) (𝓝 x.1) := by
      have cc : Continuous fun t => x.1 * S.ex (S.Y i) t := continuous_const.mul (S.toLG.ex_cont _)
      simpa [S.toLG.ex_zero] using cc.tendsto 0
    unfold rightDerivative
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [c.eventually h] with t e
    rw [e]
    congr 1
    ext <;> simp [mul_assoc]
  rw [e, h0]

theorem transl_fin (N : Type) [AddCommGroup N] [Module ℂ N] (t : MonoidAlgebra ℂ Gf) : ∃ s : Finset Gf, ∀ (f f' : Gf → N) (g : Gf),
    (∀ a ∈ s, f (g * a) = f' (g * a)) → ArithmeticGroupCohomology.transl N t f g = ArithmeticGroupCohomology.transl N t f' g := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => exact ⟨∅, fun f f' g _ => by simp⟩
  | add t t' h h' =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨s', hs'⟩ := h'
    refine ⟨s ∪ s', fun f f' g e => ?_⟩
    have a := hs f f' g fun a ha => e a (Finset.mem_union_left _ ha)
    have b := hs' f f' g fun a ha => e a (Finset.mem_union_right _ ha)
    simp [a, b]
  | single h c =>
    refine ⟨{h}, fun f f' g e => ?_⟩
    rw [ArithmeticGroupCohomology.transl_single, ArithmeticGroupCohomology.transl_single, e h (Finset.mem_singleton_self h)]

structure Tail (p : ParabolicData S) (Gd : ℕ → G × Gf → Prop) (c : Frm G Gf ι δ) : Prop where
  ex : ∀ x, ∃ n, Gd n x
  mono : ∀ n n' x, n ≤ n' → Gd n x → Gd n' x
  loc : ∀ x : G × Gf, ∃ N, ∀ᶠ z in 𝓝 x.1, Gd N (z, x.2)
  van : ∀ n x, Gd n x → ∀ t : ℝ, (n : ℝ) ≤ t → c (p.flow t x) = 0

variable (w) in
def hi (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (Gd : ℕ → G × Gf → Prop) (c : Frm G Gf ι δ) : Frm G Gf ι δ :=
  fun x => htpy w p D (sInf {n : ℕ | Gd n x} : ℕ) c x

variable {p : ParabolicData S} {D : ℝ → Matrix ι ι ℝ} {Gd : ℕ → G × Gf → Prop} {c : Frm G Gf ι δ}

theorem htpy_stab (hT : Tail p Gd c) (hc : ∀ x, Continuous fun t => pull w p D t (contractFlowGenerator p c) x) {n n' : ℕ} {x : G × Gf}
    (hn : Gd n x) (hl : n ≤ n') : htpy w p D n' c x = htpy w p D n c x := by
  have ii := fun a b => (hc x).intervalIntegrable (μ := volume) a b
  unfold htpy
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 n) (ii n n')]
  have e : ∫ t in (n : ℝ)..n', pull w p D t (contractFlowGenerator p c) x = ∫ t in (n : ℝ)..n', (0 : Finset ι × δ → ℂ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hl' : (n : ℝ) ≤ n' := Nat.cast_le.2 hl
    rw [uIcc_of_le hl'] at ht
    show pull w p D t (contractFlowGenerator p c) x = 0
    simp [pull, contractFlowGenerator, hT.van n x hn t ht.1]
  rw [e]
  simp

theorem hi_eq (hT : Tail p Gd c) (hc : ∀ x, Continuous fun t => pull w p D t (contractFlowGenerator p c) x) {N : ℕ} {x : G × Gf}
    (hN : Gd N x) : hi w p D Gd c x = htpy w p D N c x := by
  have hne : {n : ℕ | Gd n x}.Nonempty := ⟨N, hN⟩
  exact (htpy_stab hT hc (Nat.sInf_mem hne) (Nat.sInf_le hN)).symm

theorem hi_zero (hT : Tail p Gd c) (hc : ∀ x, Continuous fun t => pull w p D t (contractFlowGenerator p c) x) {x : G × Gf}
    (h0 : Gd 0 x) : hi w p D Gd c x = 0 := by
  rw [hi_eq hT hc h0]
  simp [htpy]

theorem hi_form (hT : Tail p Gd c) (hc : ∀ x, Continuous fun t => pull w p D t (contractFlowGenerator p c) x)
    (hF : ∀ t : ℝ, Form w Γ L (htpy w p D t c)) : Form w Γ L (hi w p D Gd c) := by
  have two : ∀ x x' : G × Gf, ∃ N : ℕ, Gd N x ∧ Gd N x' := fun x x' => by
    obtain ⟨n, hn⟩ := hT.ex x
    obtain ⟨n', hn'⟩ := hT.ex x'
    exact ⟨max n n', hT.mono _ _ _ (le_max_left _ _) hn, hT.mono _ _ _ (le_max_right _ _) hn'⟩
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y x₀ => ?_⟩
  · obtain ⟨N, a, b⟩ := two (x.1 * k, x.2) x
    rw [hi_eq hT hc a, hi_eq hT hc b]
    exact (hF N).1.eqK k hk x
  · obtain ⟨N, a, b⟩ := two (γ * x) x
    rw [hi_eq hT hc a, hi_eq hT hc b]
    exact (hF N).1.inv γ hγ x
  · obtain ⟨N, a, b⟩ := two (x.1, x.2 * u) x
    rw [hi_eq hT hc a, hi_eq hT hc b]
    exact (hF N).1.lev u x
  · obtain ⟨N, hN⟩ := hT.loc (x₀, y)
    obtain ⟨F, sF, e⟩ := (hF N).2 y x₀
    refine ⟨F, sF, ?_⟩
    filter_upwards [hN, e] with z a b
    rw [hi_eq hT hc a]
    exact b

theorem hi_d (hT : Tail p Gd c) (hc : ∀ x, Continuous fun t => pull w p D t (contractFlowGenerator p c) x)
    (hd : ∀ t : ℝ, dExt w (htpy w p D t c) + htpy w p D t (dExt w c) = pull w p D t c - c) (h0 : dExt w c = 0) (x : G × Gf) :
    dExt w (hi w p D Gd c) x = -c x := by
  obtain ⟨N, hN⟩ := hT.loc x
  have e := d_loc (w := w) (f := hi w p D Gd c) (g := htpy w p D N c) 1 x (by
    filter_upwards [hN] with z a
    rw [hi_eq hT hc a, one_mul])
  rw [one_mul] at e
  rw [e]
  have e2 := congrFun (hd N) x
  have z0 : htpy w p D N (dExt w c) x = 0 := by
    rw [h0]
    simp [htpy, pull, contractFlowGenerator]
  have hN0 : Gd N x := hN.self_of_nhds
  have z1 : pull w p D N c x = 0 := by
    simp [pull, hT.van N x hN0 N le_rfl]
  simp only [Pi.add_apply, Pi.sub_apply, z0, z1, add_zero, zero_sub] at e2
  exact e2
end HomotopyLimitLocality
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical Kronecker Pointwise
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ParabolicFormGluing
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {Γ Γ' : Subgroup (G × Gf)} {Kf : Subgroup Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} {R : ℝ → G × Gf → Prop}

def gluing₂ (Γ : Subgroup (G × Gf)) (R0 : G × Gf → Prop) (v : Frm G Gf ι δ) : Frm G Gf ι δ := fun x =>
  if h : ∃ γ ∈ Γ, R0 (γ * x) then v (h.choose * x) else 0

theorem glue_eq_of_mem {R0 : G × Gf → Prop} {v : Frm G Gf ι δ} (hU : ∀ γ ∈ Γ, ∀ x, R0 x → R0 (γ * x) → γ ∈ Γ')
    (hv : ∀ γ ∈ Γ', ∀ x, v (γ * x) = v x) {x γ : G × Gf} (hγ : γ ∈ Γ) (h : R0 (γ * x)) : gluing₂ Γ R0 v x = v (γ * x) := by
  have hex : ∃ γ ∈ Γ, R0 (γ * x) := ⟨γ, hγ, h⟩
  unfold gluing₂
  rw [dif_pos hex]
  obtain ⟨hg, hb⟩ := hex.choose_spec
  generalize hex.choose = g at hg hb ⊢
  have hm : g * γ⁻¹ ∈ Γ := Γ.mul_mem hg (Γ.inv_mem hγ)
  have e : g * γ⁻¹ * (γ * x) = g * x := by group
  have hP := hU _ hm (γ * x) h (by rw [e]; exact hb)
  rw [← e]
  exact hv _ hP _

theorem glue_eq_zero_of_not_exists {R0 : G × Gf → Prop} {v : Frm G Gf ι δ} {x : G × Gf} (h : ¬ ∃ γ ∈ Γ, R0 (γ * x)) : gluing₂ Γ R0 v x = 0 := dif_neg h

theorem near_of (hR : InvariantRegionFamily Γ' S.K Kf R) : ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ x₀ : G × Gf, ∀ᶠ z in 𝓝 x₀.1, ∀ (γ : G × Gf) (T : ℝ),
    (R (T + Cl) (γ * x₀) → R T (γ * (z, x₀.2))) ∧ (R (T + Cl) (γ * (z, x₀.2)) → R T (γ * x₀)) := by
  obtain ⟨Q, cQ, nQ⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨Cl, h0, hc⟩ := hR.lip ((Q ∪ Q⁻¹) ×ˢ {(1 : Gf)}) ((cQ.union cQ.inv).prod isCompact_singleton)
  refine ⟨Cl, h0, fun x₀ => ?_⟩
  have ct : Tendsto (fun z : G => x₀.1⁻¹ * z) (𝓝 x₀.1) (𝓝 1) := by
    have cc : Continuous fun z : G => x₀.1⁻¹ * z := continuous_const.mul continuous_id
    simpa using cc.tendsto x₀.1
  filter_upwards [ct.eventually nQ] with z hz γ T
  constructor
  · intro h
    have := hc T _ (x₀.1⁻¹ * z, 1) ⟨Or.inl hz, rfl⟩ h
    have e : γ * x₀ * (x₀.1⁻¹ * z, (1 : Gf)) = γ * (z, x₀.2) := by
      ext <;> simp [mul_assoc]
    rwa [e] at this
  · intro h
    have := hc T _ ((x₀.1⁻¹ * z)⁻¹, 1) ⟨Or.inr (Set.inv_mem_inv.2 hz), rfl⟩ h
    have e : γ * (z, x₀.2) * ((x₀.1⁻¹ * z)⁻¹, (1 : Gf)) = γ * x₀ := by
      ext <;> simp [mul_assoc]
    rwa [e] at this

theorem right_iff (hR : InvariantRegionFamily Γ' S.K Kf R) {k : G} (hk : k ∈ S.K) {u : Gf} (hu : u ∈ Kf) (T : ℝ) (γ x : G × Gf) :
    R T (γ * (x.1 * k, x.2 * u)) ↔ R T (γ * x) := by
  have e : γ * (x.1 * k, x.2 * u) = ((γ * x).1 * k, (γ * x).2 * u) := by
    ext <;> simp [mul_assoc]
  rw [e]
  exact hR.right T k hk u hu _

theorem form_glue (hR : InvariantRegionFamily Γ' S.K Kf R) (hU : ∀ γ ∈ Γ, ∀ x, R 0 x → R 0 (γ * x) → γ ∈ Γ') (hLK : L.K ≤ Kf) {Cl T₁ : ℝ} (h0 : 0 ≤ Cl)
    (hn : ∀ x₀ : G × Gf, ∀ᶠ z in 𝓝 x₀.1, ∀ (γ : G × Gf) (T : ℝ),
      (R (T + Cl) (γ * x₀) → R T (γ * (z, x₀.2))) ∧ (R (T + Cl) (γ * (z, x₀.2)) → R T (γ * x₀)))
    (hT : Cl + Cl ≤ T₁) {v : Frm G Gf ι δ} (hv : Form w Γ' L v) (hs : ∀ x, v x ≠ 0 → R T₁ x) :
    Form w Γ L (gluing₂ Γ (R 0) v) := by
  have ge := fun {x γ : G × Gf} (hγ : γ ∈ Γ) (h : R 0 (γ * x)) => glue_eq_of_mem (v := v) hU hv.1.inv hγ h
  refine ⟨⟨fun k hk x => ?_, fun γ' hγ' x => ?_, fun u x => ?_⟩, fun y x₀ => ?_⟩
  · by_cases hx : ∃ γ ∈ Γ, R 0 (γ * x)
    · obtain ⟨γ, hγ, hb⟩ := hx
      have h1 : R 0 (γ * (x.1 * k, x.2)) := by
        have := (right_iff hR hk Kf.one_mem 0 γ x).2 hb
        simpa using this
      rw [ge hγ h1, ge hγ hb]
      have e : γ * (x.1 * k, x.2) = ((γ * x).1 * k, (γ * x).2) := by
        ext <;> simp [mul_assoc]
      rw [e]
      exact hv.1.eqK k hk (γ * x)
    · have h1 : ¬ ∃ γ ∈ Γ, R 0 (γ * (x.1 * k, x.2)) := fun ⟨γ, hγ, hb⟩ => hx ⟨γ, hγ, by
        have := (right_iff hR hk Kf.one_mem 0 γ x).1 (by simpa using hb)
        exact this⟩
      rw [glue_eq_zero_of_not_exists h1, glue_eq_zero_of_not_exists hx, Matrix.mulVec_zero]
  · by_cases hx : ∃ γ ∈ Γ, R 0 (γ * x)
    · obtain ⟨γ, hγ, hb⟩ := hx
      have e : γ * γ'⁻¹ * (γ' * x) = γ * x := by group
      have hm : γ * γ'⁻¹ ∈ Γ := Γ.mul_mem hγ (Γ.inv_mem hγ')
      rw [ge hm (by rwa [e]), ge hγ hb, e]
    · have h1 : ¬ ∃ γ ∈ Γ, R 0 (γ * (γ' * x)) := fun ⟨γ, hγ, hb⟩ =>
        hx ⟨γ * γ', Γ.mul_mem hγ hγ', by rwa [mul_assoc]⟩
      rw [glue_eq_zero_of_not_exists h1, glue_eq_zero_of_not_exists hx]
  · have hu := hLK u.2
    by_cases hx : ∃ γ ∈ Γ, R 0 (γ * x)
    · obtain ⟨γ, hγ, hb⟩ := hx
      have h1 : R 0 (γ * (x.1, x.2 * u)) := by
        have := (right_iff hR S.K.one_mem hu 0 γ x).2 hb
        simpa using this
      rw [ge hγ h1, ge hγ hb]
      have e : γ * (x.1, x.2 * u) = ((γ * x).1, (γ * x).2 * u) := by
        ext <;> simp [mul_assoc]
      rw [e]
      exact hv.1.lev u (γ * x)
    · have h1 : ¬ ∃ γ ∈ Γ, R 0 (γ * (x.1, x.2 * u)) := fun ⟨γ, hγ, hb⟩ => hx ⟨γ, hγ,
        (right_iff hR S.K.one_mem hu 0 γ x).1 (by simpa using hb)⟩
      rw [glue_eq_zero_of_not_exists h1, glue_eq_zero_of_not_exists hx, smul_zero]
  · have hN := hn (x₀, y)
    by_cases hA : ∃ γ ∈ Γ, R Cl (γ * (x₀, y))
    · obtain ⟨γ, hγ, hb⟩ := hA
      obtain ⟨F, hF, ev⟩ := ((hv.2 (γ.2 * y)).shL γ.1) x₀
      refine ⟨F, hF, ?_⟩
      filter_upwards [hN, ev] with z hz e
      exact (ge hγ ((hz γ 0).1 (by rwa [zero_add]))).trans e
    · refine ⟨fun _ => 0, contDiff_const, ?_⟩
      filter_upwards [hN] with z hz
      by_cases hp : ∃ γ ∈ Γ, R 0 (γ * (z, y))
      · obtain ⟨γ, hγ, hb⟩ := hp
        refine (ge hγ hb).trans ?_
        by_contra hne
        have h1 := hs _ hne
        have h2 : R (Cl + Cl) (γ * (z, y)) := hR.anti _ _ _ hT h1
        exact hA ⟨γ, hγ, (hz γ Cl).2 h2⟩
      · exact glue_eq_zero_of_not_exists hp
end ParabolicFormGluing
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical Kronecker
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FlowTailVanishing
open HomotopyLimitLocality ParabolicFormGluing
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {Γ Γ' : Subgroup (G × Gf)} {Kf : Subgroup Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} {m : ℕ}

theorem form_res (h : Γ' ≤ Γ) {c : Frm G Gf ι δ} (hc : Form w Γ L c) : Form w Γ' L c :=
  ⟨⟨hc.1.eqK, fun γ hγ => hc.1.inv γ (h hγ), hc.1.lev⟩, hc.2⟩

theorem tail_of (C : Cusps S Γ Kf m) (F : Flags C) (σ : Finset (Fin m)) {T₀ T : ℝ} (hT : T ≤ T₀) {c : Frm G Gf ι δ}
    (hc : ∀ x, (∀ j ∈ σ, IsHighInCusp C j T x) → c x = 0) :
    Tail (F.par σ) (fun n x => ∀ j ∈ σ, T₀ < C.b j x + n) c := by
  have ex : ∀ x : G × Gf, ∃ n : ℕ, ∀ j ∈ σ, T₀ < C.b j x + n := fun x => by
    refine ⟨⌈∑ j ∈ σ, |T₀ - C.b j x|⌉₊ + 1, fun j hj => ?_⟩
    have a : |T₀ - C.b j x| ≤ ∑ j ∈ σ, |T₀ - C.b j x| :=
      Finset.single_le_sum (f := fun j => |T₀ - C.b j x|) (fun i _ => abs_nonneg _) hj
    have b := Nat.le_ceil (∑ j ∈ σ, |T₀ - C.b j x|)
    have d := le_abs_self (T₀ - C.b j x)
    push_cast
    linarith
  refine ⟨ex, fun n n' x hl h j hj => ?_, fun x => ?_, fun n x h t ht => ?_⟩
  · have : (n : ℝ) ≤ n' := Nat.cast_le.2 hl
    linarith [h j hj]
  · obtain ⟨Q, cQ, nQ⟩ := exists_compact_mem_nhds (1 : G)
    obtain ⟨Cl, hCl⟩ := C.lip (Q ×ˢ {(1 : Gf)}) (cQ.prod isCompact_singleton)
    obtain ⟨n, hn⟩ := ex x
    refine ⟨n + ⌈Cl⌉₊, ?_⟩
    have ct : Tendsto (fun z : G => x.1⁻¹ * z) (𝓝 x.1) (𝓝 1) := by
      have cc : Continuous fun z : G => x.1⁻¹ * z := continuous_const.mul continuous_id
      simpa using cc.tendsto x.1
    filter_upwards [ct.eventually nQ] with z hz j hj
    have a := (abs_le.1 (hCl j x (x.1⁻¹ * z, 1) ⟨hz, rfl⟩)).1
    have e : x * (x.1⁻¹ * z, (1 : Gf)) = (z, x.2) := by
      ext <;> simp
    rw [e] at a
    have b := Nat.le_ceil Cl
    have d := hn j hj
    push_cast
    linarith
  · have h0 : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg n) ht
    refine hc _ fun j hj => ⟨1, Γ.one_mem, ?_⟩
    rw [one_mul]
    linarith [F.up σ j hj x t h0, h j hj]
end FlowTailVanishing
open HomotopyLimitLocality ParabolicFormGluing FlowTailVanishing in
theorem flowHomotopyLimit_holds : FlowHomotopyLimit := by
  intro hCalc hFlow hCut G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG Γ L Kf m C F σ τ hτ hLK hOL hσ hKA β T hβ hcl
  have hR := RegionCutoff.invariantRegionFamily_par C F σ hσ
  have hle : parabolicRationalPoints Γ (F.par σ) ≤ Γ := inf_le_left
  have hP : ∀ γ ∈ parabolicRationalPoints Γ (F.par σ), γ.1 ∈ (F.par σ).P := fun γ hγ => Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hγ).2
  have hU : ∀ γ ∈ Γ, ∀ x, (∀ j ∈ σ, (0 : ℝ) < C.b j x) → (∀ j ∈ σ, (0 : ℝ) < C.b j (γ * x)) → γ ∈ parabolicRationalPoints Γ (F.par σ) :=
    fun γ hγ x h h' => Subgroup.mem_inf.2 ⟨hγ, Subgroup.mem_comap.2 ((F.mem σ hσ _).2 fun j hj => C.uniq j γ hγ x (h j hj) (h' j hj))⟩
  obtain ⟨D, -, -, -, -, -, hFl⟩ := hFlow G A ι κ Gf δ S w hLG (F.par σ)
  obtain ⟨hF0, hF1⟩ := hFl (parabolicRationalPoints Γ (F.par σ)) L hP
  have hC := hCalc G A ι κ Gf δ S w hLG Γ L
  have hC' := hCalc G A ι κ Gf δ S w hLG (parabolicRationalPoints Γ (F.par σ)) L
  obtain ⟨Fc, -, dd, -, -, -, -, hk, -⟩ := hC.2.1 β hβ
  have Fc' := form_res hle Fc
  have Fβ' := form_res hle hβ
  set T₀ := max T 0 with hT₀
  have hT0 : 0 ≤ T₀ := le_max_right _ _
  have hTail := tail_of C F σ (le_max_left T 0) (c := dExt w β) hcl
  have h0ctr := (hF0 _ ⟨Fc'.1, fun y => (Fc'.2 y).cont⟩).2.2.1
  have hcont : ∀ x, Continuous fun t => pull w (F.par σ) D t (contractFlowGenerator (F.par σ) (dExt w β)) x := fun x =>
    ((hF0 _ h0ctr).1 x.2 |>.comp (continuous_id.prodMk continuous_const) : _)
  have hFh : ∀ t : ℝ, Form w (parabolicRationalPoints Γ (F.par σ)) L (htpy w (F.par σ) D t (dExt w β)) := fun t => (hF1 _ t Fc').2.1
  have hdh := fun t : ℝ => (hF1 _ t Fc').2.2.2
  have hiF := hi_form hTail hcont hFh
  have hid := hi_d hTail hcont hdh dd
  set hh := hi w (F.par σ) D (fun n x => ∀ j ∈ σ, T₀ < C.b j x + n) (dExt w β) with hhh
  obtain ⟨Fb, db, -⟩ := (hC'.1 β hh 1 Fβ' hiF)
  have cl' : dExt w ((1 : ℂ) • β + hh) = 0 := by
    rw [db]
    funext x
    simp [hid x]
  obtain ⟨η', hη', hd⟩ := hKA _ Fb cl'
  obtain ⟨Cl, hCl0, hn⟩ := near_of hR
  obtain ⟨c₀, hc₀, hcut⟩ := CutoffConvolution.cut_fn hR
  obtain ⟨f, fsm, finv, frt, fb, fsup, fone⟩ := hcut (T₀ + Cl + Cl)
  have hv : Form w (parabolicRationalPoints Γ (F.par σ)) L (fun x => f x • η' x) := by
    refine ⟨⟨fun k hk' x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => (fsm y).smul (hη'.2 y)⟩
    · have e : f (x.1 * k, x.2) = f x := by simpa using frt k hk' 1 Kf.one_mem x
      simp only [e, Matrix.mulVec_smul, hη'.1.eqK k hk' x]
    · simp only [hη'.1.inv γ hγ x, finv γ hγ x]
    · have e : f (x.1, x.2 * u) = f x := by simpa using frt 1 S.K.one_mem u (hLK u.2) x
      simp only [e, hη'.1.lev u x]
      exact smul_comm _ _ _
  have hs : ∀ x, f x • η' x ≠ 0 → ∀ j ∈ σ, T₀ + Cl + Cl < C.b j x := fun x h =>
    fsup x fun h0 => h (by simp [h0])
  have hη := form_glue hR hU hLK hCl0 hn (by linarith) hv hs
  obtain ⟨s, hsf⟩ := transl_fin (Finset ι × δ → ℂ) τ
  obtain ⟨Cτ, hCτ⟩ := C.lip (({1} : Set G) ×ˢ (s : Set Gf)) (isCompact_singleton.prod s.finite_toSet.isCompact)
  refine ⟨_, T₀ + Cl + Cl + c₀ + Cl + |Cτ|, hη, fun x hx => ?_⟩
  obtain ⟨γ, hγ, hb⟩ := F.flag σ _ x (by positivity) hx
  have eH : heckeActionForm τ β (γ * x) = heckeActionForm τ β x := (hk τ hτ).1.1.inv γ hγ x
  have eD := ((hC.2.1 _ hη).1.1.inv γ hγ x)
  rw [← eH, ← eD]
  have e1 := d_loc (w := w) (f := gluing₂ Γ (fun x => ∀ j ∈ σ, (0 : ℝ) < C.b j x) fun x => f x • η' x) (g := η') 1 (γ * x) (by
    filter_upwards [hn (γ * x)] with z hz
    have hz1 := (hz 1 (T₀ + Cl + Cl + c₀)).1 (by
      rw [one_mul]
      intro j hj
      linarith [hb j hj, abs_nonneg Cτ])
    rw [one_mul] at hz1 ⊢
    have hz0 : ∀ j ∈ σ, (0 : ℝ) < C.b j (z, (γ * x).2) := fun j hj => by
      linarith [hz1 j hj]
    have := glue_eq_of_mem (Γ' := parabolicRationalPoints Γ (F.par σ)) (v := fun x => f x • η' x) hU hv.1.inv (x := (z, (γ * x).2)) Γ.one_mem (by rwa [one_mul])
    rw [one_mul] at this
    rw [this]
    simp only [fone _ hz1, one_smul])
  rw [one_mul] at e1
  rw [e1, hd]
  unfold heckeActionForm
  refine hsf _ _ _ fun a ha => ?_
  have hz : (∀ j ∈ σ, T₀ < C.b j ((γ * x).1, (γ * x).2 * a) + ((0 : ℕ) : ℝ)) := fun j hj => by
    have l := (abs_le.1 (hCτ j (γ * x) (1, a) ⟨rfl, ha⟩)).1
    have e : γ * x * (1, a) = ((γ * x).1, (γ * x).2 * a) := by
      ext <;> simp
    rw [e] at l
    have := hb j hj
    have := le_abs_self Cτ
    push_cast
    linarith
  have := hi_zero hTail hcont hz
  show β _ = ((1 : ℂ) • β + hh) _
  simp only [Pi.add_apply, Pi.smul_apply, one_smul]
  rw [show hh ((γ * x).1, (γ * x).2 * a) = 0 from this, add_zero]
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FormInnerProductDecay
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
  [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}

theorem form_to_isContinuousEquivariantForm {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : Frm G Gf ι δ} (h : Form w Γ L c) : IsContinuousEquivariantForm w Γ L c :=
  ⟨h.1, fun y => (h.2 y).cont⟩
theorem cont (hCa : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} (ho : OpenLev L) {c : Frm G Gf ι δ}
    (h : Form w Γ L c) : Continuous c :=
  (hCa G A ι κ Gf δ S w hLG Γ L).2.2.1 ho c (form_to_isContinuousEquivariantForm h)
theorem integ (hCa : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} (ho : OpenLev L) {c c' : Frm G Gf ι δ}
    (hc : Form w (latticeImage g) L c) (hc' : Form w (latticeImage g) L c') (s : HasCompactSupportModLattice (latticeImage g) c') :
    Integrable (fun x => ∑ p, c (g.e x) p * conj (c' (g.e x) p)) (g.μ.restrict g.D) := by
  have fin : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  have k1 := cont hCa hLG ho hc
  have k2 := cont hCa hLG ho hc'
  have hu : Continuous fun x : G × Gf => ∑ p, c x p * conj (c' x p) :=
    continuous_finsetSum _ fun p _ => ((continuous_apply p).comp k1).mul
      (Complex.continuous_conj.comp ((continuous_apply p).comp k2))
  obtain ⟨Q, hQ, hs⟩ := s
  obtain ⟨B, hB⟩ := LocallySymmetricDeRham.RightDerivativeIntegral.bdd_of hu (fun γ hγ x => by simp only [hc.1.inv γ hγ, hc'.1.inv γ hγ]) hQ
    (fun x hx => hs x fun h0 => hx (by simp [h0]))
  exact Integrable.of_bound (hu.comp g.e.continuous).aestronglyMeasurable B (.of_forall fun x => hB _)
theorem formInnerProduct_sub_left (hCa : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} (ho : OpenLev L) {a b c' : Frm G Gf ι δ}
    (ha : Form w (latticeImage g) L a) (hb : Form w (latticeImage g) L b) (hc' : Form w (latticeImage g) L c') (s : HasCompactSupportModLattice (latticeImage g) c') :
    formInnerProduct g (a - b) c' = formInnerProduct g a c' - formInnerProduct g b c' := by
  simp only [formInnerProduct]
  rw [← integral_sub (integ hCa hLG ho ha hc' s) (integ hCa hLG ho hb hc' s)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem dec_of (hCa : Calc) (hCu : Cut) (hLG : HasCompactOpenSubgroupBasis Gf) {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} {Kf : Subgroup Gf} {m : ℕ}
    (C : Cusps S (latticeImage g) Kf m) (ho : OpenLev L) {c : Frm G Gf ι δ} (hc : Form w (latticeImage g) L c) (s : HasCompactSupportModLattice (latticeImage g) c) :
    Dec C c := by
  obtain ⟨T, hT⟩ := ((hCu G A ι κ Gf δ S w hLG (latticeImage g) Kf).2.2 m C).2.2 c hc.1.inv |>.1 s
  have k1 := cont hCa hLG ho hc
  obtain ⟨Q, hQ, hs⟩ := s
  have hu : Continuous fun x => ((‖c x‖ : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_norm.comp k1)
  obtain ⟨B, hB⟩ := LocallySymmetricDeRham.RightDerivativeIntegral.bdd_of hu (fun γ hγ x => by simp only [hc.1.inv γ hγ]) hQ
    (fun x hx => hs x fun h0 => hx (by simp [h0]))
  intro N hN
  have hB0 : ∀ x, ‖c x‖ ≤ max B 0 := fun x => by
    have := hB x
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_norm] at this
    exact this.trans (le_max_left _ _)
  have e1 : 1 ≤ Real.exp (N * |T|) := Real.one_le_exp (mul_nonneg hN (abs_nonneg _))
  refine ⟨max B 0 * Real.exp (N * |T|), fun x => ⟨(hB0 x).trans (le_mul_of_one_le_right (le_max_right _ _) e1), fun j => ?_⟩⟩
  by_cases h0 : c x = 0
  · rw [h0, norm_zero]; positivity
  · have hb : C.b j x ≤ T := by
      by_contra hlt
      exact h0 (hT j x ⟨1, one_mem _, by simpa using not_le.mp hlt⟩)
    rw [mul_assoc, ← Real.exp_add]
    have : 0 ≤ N * |T| + -N * C.b j x := by
      have := mul_le_mul_of_nonneg_left (hb.trans (le_abs_self T)) hN
      linarith
    exact (hB0 x).trans (le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_exp this))
end FormInnerProductDecay
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SmoothingIterationReduction
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
  [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}

open FormInnerProductDecay
theorem formSmoothing_map_zero (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) : formSmoothing w μ Φ (0 : Frm G Gf ι δ) = 0 := by
  funext x; simp [formSmoothing]
theorem iter (hSm : SmoothingProperties) (hLG : HasCompactOpenSubgroupBasis Gf) {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}
    (hΦ : EulerPoincareKernel S g.μG Φ)
    (h3 : ∀ c c', Form w (latticeImage g) L c → Form w (latticeImage g) L c' → dExt w c = 0 → dCod w c' = 0 →
      HasCompactSupportModLattice (latticeImage g) c ∨ HasCompactSupportModLattice (latticeImage g) c' → formInnerProduct g (formSmoothing w g.μG Φ c) c' = formInnerProduct g c c')
    {β : Frm G Gf ι δ} {k : ℕ} (hf : Form w (latticeImage g) L β) (hd : HasFormDegree k β) (hx : dExt w β = 0) (n : ℕ) :
    Form w (latticeImage g) L ((formSmoothing w g.μG Φ)^[n] β) ∧ HasFormDegree k ((formSmoothing w g.μG Φ)^[n] β) ∧ dExt w ((formSmoothing w g.μG Φ)^[n] β) = 0 ∧
      ∀ c', Form w (latticeImage g) L c' → HasCompactSupportModLattice (latticeImage g) c' → dCod w c' = 0 → formInnerProduct g ((formSmoothing w g.μG Φ)^[n] β) c' = formInnerProduct g β c' := by
  have := g.hG
  induction n with
  | zero => exact ⟨hf, hd, hx, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨f, d, x, i⟩ := ih
    have s := ((hSm G A ι κ Gf δ S w hLG g.μG).1 Φ hΦ (latticeImage g) L).1 _ (form_to_isContinuousEquivariantForm f)
    refine ⟨s.1, s.2.1 k d, by rw [s.2.2.2.1 f, x, formSmoothing_map_zero], fun c' fc' cc' dc' => ?_⟩
    rw [h3 _ c' f fc' x dc' (Or.inr cc'), i c' fc' cc' dc']
end SmoothingIterationReduction
theorem SmoothingIterationReduction.red_holds : FinitenessReductionStatements.Red := by
  intro hE hCa hSm hCu hD hFt hDu hFl G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG hSt g L Kf m C hLK hO hK k
  have := g.hG
  obtain ⟨V, Vo, KV, h3⟩ := (hSm G A ι κ Gf δ S w hLG g.μG).2.2
  obtain ⟨Φ, hΦ, sΦ⟩ := (hE.1 G A ι κ S g.μG inferInstance inferInstance).1 V Vo KV
  obtain ⟨T', hT'⟩ := hD hCa hFt hSm hCu G A ι κ Gf δ S w hLG g.μG Φ hΦ (latticeImage g) L Kf m C hLK hO 0
  refine ⟨T', fun β hf hd hx hs => ?_⟩
  obtain ⟨β₀, γ, f0, d0, v0, fγ, bγ, e0⟩ :=
    hT' β k hf hd (FormInnerProductDecay.dec_of hCa hCu hLG C hO hf hs) (fun j x _ => by rw [hx]; rfl)
  obtain ⟨fm, dm, xm, im⟩ := SmoothingIterationReduction.iter hSm hLG hΦ (h3 Φ hΦ sΦ g L rfl hO) hf hd hx m
  have sγ := ((hSm G A ι κ Gf δ S w hLG g.μG).1 Φ hΦ (latticeImage g) L).1 γ fγ
  have ce := (hCa G A ι κ Gf δ S w hLG (latticeImage g) L).2.1 _ sγ.1
  have lin := (hCa G A ι κ Gf δ S w hLG (latticeImage g) L).1 _ β (-1) fm hf
  rw [neg_one_smul, neg_add_eq_sub] at lin
  have ex1 := hDu hFl hCa G A ι κ Gf δ S w hLG hSt g L hO hK _ k lin.1
    (fun x p hp => by simp [hd x p hp, dm x p hp]) (by rw [lin.2.1, hx, xm]; simp)
    (fun c' fc' dc' cc' dcod => by rw [FormInnerProductDecay.formInnerProduct_sub_left hCa hLG hO hf fm fc' cc', im c' fc' cc' dcod, sub_self])
  have lin2 := (hCa G A ι κ Gf δ S w hLG (latticeImage g) L).1 _ _ (-1) ce.1 fm
  rw [neg_one_smul, neg_add_eq_sub] at lin2
  refine ⟨β₀, f0, d0, ?_, v0, ?_⟩
  · rw [e0, lin2.2.1, ce.2.2.1, xm]; simp
  · rw [e0, show β - ((formSmoothing w g.μG Φ)^[m] β - dExt w (formSmoothing w g.μG Φ γ)) =
      (β - (formSmoothing w g.μG Φ)^[m] β) + dExt w (formSmoothing w g.μG Φ γ) by abel]
    exact ExactFormsFiniteness.isExactForm_add hCa S w hLG ex1 ⟨_, sγ.1, rfl⟩
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FormInnerProductSum
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
  [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}

open FormInnerProductDecay
theorem sum_form (hCa : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {b0 : Frm G Gf ι δ}
    (h0 : Form w Γ L b0) {n : ℕ} (c : Fin n → Frm G Gf ι δ) (z : Fin n → ℂ) (hc : ∀ j, Form w Γ L (c j)) (s : Finset (Fin n)) :
    Form w Γ L (∑ j ∈ s, z j • c j) ∧ dExt w (∑ j ∈ s, z j • c j) = ∑ j ∈ s, z j • dExt w (c j) := by
  have lin := (hCa G A ι κ Gf δ S w hLG Γ L).1
  induction s using Finset.induction_on with
  | empty =>
    have l := lin b0 b0 (-1) h0 h0
    rw [neg_one_smul, neg_add_cancel] at l
    simp only [Finset.sum_empty]
    exact ⟨l.1, by rw [l.2.1]; simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have l := lin (c a) _ (z a) (hc a) ih.1
    exact ⟨l.1, by rw [l.2.1, ih.2]⟩
theorem inner_sum_smul_left (hCa : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} (ho : OpenLev L) {n : ℕ}
    (c : Fin n → Frm G Gf ι δ) (z : Fin n → ℂ) (hc : ∀ j, Form w (latticeImage g) L (c j)) {c' : Frm G Gf ι δ}
    (hc' : Form w (latticeImage g) L c') (s : HasCompactSupportModLattice (latticeImage g) c') :
    formInnerProduct g (∑ j, z j • c j) c' = ∑ j, z j * formInnerProduct g (c j) c' := by
  simp only [formInnerProduct]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (integ hCa hLG ho (hc j) hc' s).const_mul _]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
end FormInnerProductSum
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
theorem CohomologyQuotientFiniteness.truncatedClosedFormsFinite_of_finCon (hC : CompactSupportFiniteness.FinCon) : FinitenessReductionStatements.TruncatedClosedFormsFinite := by
  intro hE hCa hSm hCu hD hFt hDu hFl G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG hSt g L Kf m C hLK hO hK k T'
  obtain ⟨X, Y, Tm, ℓ, hX, hY, cT, onto, hin⟩ :=
    hC hE hCa hSm hCu hD hFt hDu hFl G A ι κ Gf δ S w hLG hSt g L Kf m C hLK hO hK k T'
  have fd := AbstractFiniteness.fin_abs X Y hX hY Tm cT ℓ onto
  set f : Y →ₗ[ℂ] (CompactSupportFiniteness.CoclosedTestForms w g L k → ℂ) := LinearMap.pi fun i => (ℓ i : Y →ₗ[ℂ] ℂ) with hf
  let v : Frm G Gf ι δ → CompactSupportFiniteness.CoclosedTestForms w g L k → ℂ := fun β i => formInnerProduct g β i.1
  let V : Set (Frm G Gf ι δ) := {β | Form w (latticeImage g) L β ∧ HasFormDegree k β ∧ dExt w β = 0 ∧ VanishesHighInCusps C T' β}
  have sub : Submodule.span ℂ (v '' V) ≤ LinearMap.range f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, hβ, rfl⟩
    obtain ⟨y, hy⟩ := hin β hβ.1 hβ.2.1 hβ.2.2.1 hβ.2.2.2
    exact ⟨y, funext fun i => by simp [hf, hy i, v]⟩
  have : FiniteDimensional ℂ (Submodule.span ℂ (v '' V)) := Submodule.finiteDimensional_of_le sub
  obtain ⟨b, bs, hbspan, hbli⟩ := exists_linearIndependent ℂ (v '' V)
  let u : b → Submodule.span ℂ (v '' V) := fun j => ⟨j, Submodule.subset_span (bs j.2)⟩
  have li : LinearIndependent ℂ u := LinearIndependent.of_comp (Submodule.span ℂ (v '' V)).subtype hbli
  have : Finite b := li.finite
  have : Fintype b := Fintype.ofFinite b
  have hpick : ∀ j : b, ∃ β, β ∈ V ∧ v β = j := fun j => bs j.2
  choose β' hβ' hv using hpick
  let e := Fintype.equivFin b
  have cpt : ∀ c : Frm G Gf ι δ, Form w (latticeImage g) L c → VanishesHighInCusps C T' c → HasCompactSupportModLattice (latticeImage g) c := fun c hc hv =>
    (((hCu G A ι κ Gf δ S w hLG (latticeImage g) Kf).2.2 m C).2.2 c hc.1.inv).2 ⟨T', hv⟩
  refine ⟨Fintype.card b, fun j => β' (e.symm j), fun j => ?_, fun β h1 h2 h3 h4 => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hβ' (e.symm j)
    exact ⟨a1, a2, a3, cpt _ a1 a4⟩
  · have mem : v β ∈ Submodule.span ℂ (Set.range ((↑) : b → (CompactSupportFiniteness.CoclosedTestForms w g L k → ℂ))) := by
      rw [Subtype.range_coe, hbspan]; exact Submodule.subset_span ⟨β, ⟨h1, h2, h3, h4⟩, rfl⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 mem
    refine ⟨fun j => a (e.symm j), ?_⟩
    have hc : ∀ j, Form w (latticeImage g) L (β' (e.symm j)) := fun j => (hβ' _).1
    have sf := FormInnerProductSum.sum_form hCa hLG h1 (fun j => β' (e.symm j)) (fun j => a (e.symm j)) hc Finset.univ
    have lin := (hCa G A ι κ Gf δ S w hLG (latticeImage g) L).1 _ β (-1) sf.1 h1
    rw [neg_one_smul, neg_add_eq_sub] at lin
    refine hDu hFl hCa G A ι κ Gf δ S w hLG hSt g L hO hK _ k lin.1 (fun x p hp => ?_) ?_ (fun c' fc' dc' cc' dcod => ?_)
    · simp [Finset.sum_apply, h2 x p hp, fun j => (hβ' (e.symm j)).2.1 x p hp]
    · rw [lin.2.1, h3, sf.2]
      simp [fun j => (hβ' (e.symm j)).2.2.1]
    · rw [FormInnerProductDecay.formInnerProduct_sub_left hCa hLG hO h1 sf.1 fc' cc', FormInnerProductSum.inner_sum_smul_left hCa hLG hO _ _ hc fc' cc']
      have q := congrArg (LinearMap.proj (R := ℂ) (φ := fun _ : CompactSupportFiniteness.CoclosedTestForms w g L k => ℂ) ⟨c', fc', dc', cc', dcod⟩) ha
      simp only [map_sum, map_smul, smul_eq_mul] at q
      rw [← e.symm.sum_comp] at q
      have q' : formInnerProduct g β c' = ∑ j, a (e.symm j) * (e.symm j : CompactSupportFiniteness.CoclosedTestForms w g L k → ℂ) ⟨c', fc', dc', cc', dcod⟩ := q.symm
      rw [q']
      refine sub_eq_zero.2 (Finset.sum_congr rfl fun j _ => ?_)
      rw [← hv (e.symm j)]
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
theorem FinitenessFromAnalyticCore.interiorCohomologyFinite_of_finCon (h : CompactSupportFiniteness.FinCon) : InteriorCohomologyFinite := ExactFormsFiniteness.interiorCohomologyFinite_of_truncated SmoothingIterationReduction.red_holds (CohomologyQuotientFiniteness.truncatedClosedFormsFinite_of_finCon h)
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CompactOperatorConstruction
open FormSpaceFunctionals
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
  [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S (latticeImage g) Kf m)
  {R : Frm G Gf ι δ → Frm G Gf ι δ} {Q : Set G} {Cn : ℝ}
def rb (H : Hy w g L R Q Cn) (f : BoundedContinuousForms G Gf ι δ) (h : IsContinuousEquivariantForm w (latticeImage g) L f) : BoundedContinuousForms G Gf ι δ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (R f) (H.cont _ (FormInnerProductDecay.form_to_isContinuousEquivariantForm (H.form _ h))) (Cn * ‖f‖) fun x =>
    (H.bd f h.2 x ‖f‖ (norm_nonneg _) fun q _ => f.norm_coe_le_norm _).1
theorem coe_rb (H : Hy w g L R Q Cn) (f : BoundedContinuousForms G Gf ι δ) (h : IsContinuousEquivariantForm w (latticeImage g) L f) : ⇑(rb H f h) = R f := rfl
theorem norm_rb_le (H : Hy w g L R Q Cn) (f : BoundedContinuousForms G Gf ι δ) (h : IsContinuousEquivariantForm w (latticeImage g) L f) : ‖rb H f h‖ ≤ Cn * ‖f‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg H.c0 (norm_nonneg _))).2 fun x =>
    (H.bd f h.2 x ‖f‖ (norm_nonneg _) fun q _ => f.norm_coe_le_norm _).1
variable (w L R) in
def IsTruncatedClosedForm (k : ℕ) (T : ℝ) (f : BoundedContinuousForms G Gf ι δ) : Prop :=
  IsContinuousEquivariantForm w (latticeImage g) L f ∧ HasFormDegree k f ∧ VanishesHighInCusps C T f ∧ dExt w (R f) = 0 ∧
    ∀ i : CompactSupportFiniteness.CoclosedTestForms w g L k, formInnerProduct g (R f) i.1 = formInnerProduct g f i.1
theorem inner_smul_add_left {k : ℕ} {cI : CompactSupportFiniteness.CoclosedTestForms w g L k → BoundedContinuousForms G Gf ι δ} (hc : ∀ i, ⇑(cI i) = i.1) (u v : BoundedContinuousForms G Gf ι δ) (s : ℂ)
    (i : CompactSupportFiniteness.CoclosedTestForms w g L k) : formInnerProduct g (s • ⇑u + ⇑v) i.1 = s * formInnerProduct g u i.1 + formInnerProduct g v i.1 := by
  have e : (⇑(s • u + v) : Frm G Gf ι δ) = s • ⇑u + ⇑v := by ext x p; simp
  have a : formInnerProductFunctional g (cI i) (s • u + v) = s * formInnerProductFunctional g (cI i) u + formInnerProductFunctional g (cI i) v := by simp
  simpa only [formInnerProductFunctional_apply, hc, e] using a
theorem wp_lin (H : Hy w g L R Q Cn) {k : ℕ} {cI : CompactSupportFiniteness.CoclosedTestForms w g L k → BoundedContinuousForms G Gf ι δ} (hc : ∀ i, ⇑(cI i) = i.1) {T : ℝ}
    {f f' : BoundedContinuousForms G Gf ι δ} (s : ℂ) (h : IsTruncatedClosedForm w L C R k T f) (h' : IsTruncatedClosedForm w L C R k T f') : IsTruncatedClosedForm w L C R k T (s • f + f') := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := h'
  have e : (⇑(s • f + f') : Frm G Gf ι δ) = s • ⇑f + ⇑f' := by ext x p; simp
  have fm := H.formLinearity (R f) (R f') s (H.form _ a1) (H.form _ b1)
  refine ⟨by rw [e]; exact isContinuousEquivariantForm_smul_add s a1 b1, ?_, ?_, ?_, ?_⟩
  · intro x p hp; rw [e]; simp [a2 x p hp, b2 x p hp]
  · intro j x hx; rw [e]; simp [a3 j x hx, b3 j x hx]
  · rw [e, H.lin _ _ s a1 b1, fm.2, a4, b4]; simp
  · intro i
    rw [e, H.lin _ _ s a1 b1, inner_smul_add_left hc, ← coe_rb H f a1, ← coe_rb H f' b1, inner_smul_add_left hc, coe_rb, coe_rb, a5, b5]
theorem dExt_zero : dExt w (0 : Frm G Gf ι δ) = 0 := by
  funext x; simp [dExt, rightDerivative]
theorem wp_zero (H : Hy w g L R Q Cn) (k : ℕ) (T : ℝ) : IsTruncatedClosedForm w L C R k T 0 := by
  have e : (⇑(0 : BoundedContinuousForms G Gf ι δ) : Frm G Gf ι δ) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact ⟨⟨by simp, by simp, by simp⟩, fun y => continuous_const⟩
  · intro x p hp; rfl
  · intro j x hx; rfl
  · rw [e, H.r0, dExt_zero]
  · intro i; rw [e, H.r0]
def TruncatedClosedForms (H : Hy w g L R Q Cn) {k : ℕ} {cI : CompactSupportFiniteness.CoclosedTestForms w g L k → BoundedContinuousForms G Gf ι δ} (hc : ∀ i, ⇑(cI i) = i.1) (T : ℝ) :
    Submodule ℂ (BoundedContinuousForms G Gf ι δ) where
  carrier := {f | IsTruncatedClosedForm w L C R k T f}
  add_mem' := fun {a b} ha hb => by simpa using wp_lin C H hc 1 ha hb
  zero_mem' := wp_zero C H k T
  smul_mem' := fun s f h => by simpa using wp_lin C H hc s h (wp_zero C H k T)
theorem small {a d : ℝ} (hd : 0 ≤ d) (h : ∀ ε > 0, a ≤ d * ε) : a ≤ 0 := by
  by_contra ha
  replace ha := not_le.1 ha
  have h1 := h (a / (2 * (d + 1))) (by positivity)
  have h2 : d * (a / (2 * (d + 1))) < a := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith
theorem w_closed (H : Hy w g L R Q Cn) {k : ℕ} {cI : CompactSupportFiniteness.CoclosedTestForms w g L k → BoundedContinuousForms G Gf ι δ} (hc : ∀ i, ⇑(cI i) = i.1) (T : ℝ) :
    IsClosed (TruncatedClosedForms C H hc T : Set (BoundedContinuousForms G Gf ι δ)) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  have sub : (TruncatedClosedForms C H hc T : Set (BoundedContinuousForms G Gf ι δ)) ⊆ {f : BoundedContinuousForms G Gf ι δ | IsEquivariantForm w (latticeImage g) L f ∧ HasFormDegree k f ∧ VanishesHighInCusps C T f} :=
    fun b (hb : IsTruncatedClosedForm w L C R k T b) => ⟨hb.1.1, hb.2.1, hb.2.2.1⟩
  have hz : f ∈ {f : BoundedContinuousForms G Gf ι δ | IsEquivariantForm w (latticeImage g) L f ∧ HasFormDegree k f ∧ VanishesHighInCusps C T f} :=
    closure_minimal sub (z_closed (latticeImage g) L C k T) hf
  have f0 : IsContinuousEquivariantForm w (latticeImage g) L f := ⟨hz.1, fun y => f.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have key : ∀ ε > 0, ∃ (b : BoundedContinuousForms G Gf ι δ) (hb : IsTruncatedClosedForm w L C R k T b) (d : BoundedContinuousForms G Gf ι δ) (d0 : IsContinuousEquivariantForm w (latticeImage g) L d),
      ‖d‖ ≤ ε ∧ (⇑d : Frm G Gf ι δ) = (-1 : ℂ) • ⇑b + ⇑f ∧ R d = (-1 : ℂ) • R b + R f := fun ε hε => by
    obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 hf ε hε
    replace hb : IsTruncatedClosedForm w L C R k T b := hb
    have ed : (⇑((-1 : ℂ) • b + f) : Frm G Gf ι δ) = (-1 : ℂ) • ⇑b + ⇑f := by ext x p; simp
    have d0 : IsContinuousEquivariantForm w (latticeImage g) L ((-1 : ℂ) • b + f) := isContinuousEquivariantForm_smul_add _ hb.1 f0
    refine ⟨b, hb, (-1 : ℂ) • b + f, d0, ?_, ed, H.lin _ _ _ hb.1 f0⟩
    have e0 : (-1 : ℂ) • b + f = f - b := by ext x p; simp [sub_eq_neg_add]
    rw [e0, ← dist_eq_norm]; exact hd.le
  refine ⟨f0, hz.2.1, hz.2.2, ?_, ?_⟩
  · funext x
    have : ‖dExt w (R f) x‖ ≤ 0 := small H.c0 fun ε hε => by
      obtain ⟨b, hb, d, d0, hd, ed, e1⟩ := key ε hε
      have e2 : dExt w (R d) = dExt w (R f) := by
        rw [e1, (H.formLinearity _ _ _ (H.form _ hb.1) (H.form _ f0)).2, hb.2.2.2.1]; simp
      have := (H.bd d d0.2 x ‖d‖ (norm_nonneg _) fun q _ => d.norm_coe_le_norm _).2
      rw [e2] at this
      exact this.trans (mul_le_mul_of_nonneg_left hd H.c0)
    simpa using this
  · intro i
    have c0 := H.c0
    have : ‖formInnerProduct g (R f) i.1 - formInnerProduct g f i.1‖ ≤ 0 := small (d := ‖formInnerProductFunctional g (cI i)‖ * (Cn + 1)) (by positivity) fun ε hε => by
      obtain ⟨b, hb, d, d0, hd, ed, e1⟩ := key ε hε
      have p := inner_smul_add_left hc (rb H b hb.1) (rb H f f0) (-1) i
      have q := inner_smul_add_left hc b f (-1) i
      have e3 : formInnerProduct g (R f) i.1 - formInnerProduct g f i.1 = formInnerProductFunctional g (cI i) (rb H d d0) - formInnerProductFunctional g (cI i) d := by
        rw [formInnerProductFunctional_apply, formInnerProductFunctional_apply, hc, coe_rb, e1, ed]
        simp only [coe_rb] at p
        rw [p, q, hb.2.2.2.2 i]; ring
      rw [e3]
      have n1 := (formInnerProductFunctional g (cI i)).le_opNorm (rb H d d0)
      have n2 := (formInnerProductFunctional g (cI i)).le_opNorm d
      have n3 := norm_rb_le H d d0
      have n4 := norm_nonneg (formInnerProductFunctional g (cI i))
      calc _ ≤ ‖formInnerProductFunctional g (cI i) (rb H d d0)‖ + ‖formInnerProductFunctional g (cI i) d‖ := norm_sub_le _ _
        _ ≤ ‖formInnerProductFunctional g (cI i)‖ * (Cn * ‖d‖) + ‖formInnerProductFunctional g (cI i)‖ * ‖d‖ :=
          add_le_add (n1.trans (mul_le_mul_of_nonneg_left n3 n4)) n2
        _ = ‖formInnerProductFunctional g (cI i)‖ * (Cn + 1) * ‖d‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
theorem cpt_of {T : ℝ} {c : Frm G Gf ι δ} (h : VanishesHighInCusps C T c) : HasCompactSupportModLattice (latticeImage g) c := by
  obtain ⟨Q, hQ, hq⟩ := C.cpt T
  refine ⟨Q, hQ, fun x hx => hq x fun j γ hγ => ?_⟩
  by_contra hlt
  exact hx (h j x ⟨γ, hγ, not_le.1 hlt⟩)
theorem bcf_of {c : Frm G Gf ι δ} (hc : Continuous c) (hi : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (s : HasCompactSupportModLattice (latticeImage g) c) :
    ∃ f : BoundedContinuousForms G Gf ι δ, ⇑f = c := by
  obtain ⟨Q, hQ, hs⟩ := s
  have hu : Continuous fun x => ((‖c x‖ : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_norm.comp hc)
  obtain ⟨B, hB⟩ := LocallySymmetricDeRham.RightDerivativeIntegral.bdd_of hu (fun γ hγ x => by simp only [hi γ hγ]) hQ
    (fun x hx => hs x fun h0 => hx (by simp [h0]))
  refine ⟨.ofNormedAddCommGroup c hc B fun x => ?_, rfl⟩
  have := hB x
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_norm] using this
theorem van_R (H : Hy w g L R Q Cn) {Cq : ℝ}
    (hq : ∀ j x, ∀ q ∈ Q ×ˢ ({1} : Set Gf), |C.b j (x * q) - C.b j x| ≤ Cq) {T : ℝ} {c : Frm G Gf ι δ}
    (hc : ∀ y, Continuous fun x => c (x, y)) (h : VanishesHighInCusps C T c) : VanishesHighInCusps C (T + Cq) (R c) := by
  rintro j x ⟨γ, hγ, hx⟩
  have := (H.bd c hc x 0 le_rfl fun q hq' => ?_).1
  · simpa using this
  · have : c (x.1 * q, x.2) = 0 := by
      refine h j _ ⟨γ, hγ, ?_⟩
      have e : ((x.1 * q, x.2) : G × Gf) = x * (q, 1) := by ext <;> simp
      have h2 := abs_le.1 (hq j (γ * x) (q, 1) ⟨hq', rfl⟩)
      rw [e, ← mul_assoc]
      linarith [h2.1]
    simp [this]
theorem wp_of (H : Hy w g L R Q Cn) {k : ℕ} {T : ℝ} {f : BoundedContinuousForms G Gf ι δ} (hf : Form w (latticeImage g) L f) (hd : HasFormDegree k f)
    (hx : dExt w f = 0) (hv : VanishesHighInCusps C T f) : IsTruncatedClosedForm w L C R k T f :=
  ⟨FormInnerProductDecay.form_to_isContinuousEquivariantForm hf, hd, hv, by rw [H.comm _ hf, hx, H.r0],
    fun i => H.h3 _ i.1 hf i.2.1 hx i.2.2.2.2 i.2.2.2.1⟩
theorem mk_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Submodule ℂ E} (f : X →ₗ[ℂ] Y) (c : ℝ)
    (h : ∀ x, ‖f x‖ ≤ c * ‖x‖) : ∃ F : X →L[ℂ] Y, ∀ x, F x = f x := ⟨f.mkContinuous c h, fun _ => rfl⟩
theorem exists_T (H : Hy w g L R Q Cn) {k : ℕ} {cI : CompactSupportFiniteness.CoclosedTestForms w g L k → BoundedContinuousForms G Gf ι δ} (hc : ∀ i, ⇑(cI i) = i.1) {T T' : ℝ}
    (st : ∀ (f : BoundedContinuousForms G Gf ι δ) (h : IsTruncatedClosedForm w L C R k T f), IsTruncatedClosedForm w L C R k T' (rb H f h.1)) :
    ∃ Tm : TruncatedClosedForms C H hc T →L[ℂ] TruncatedClosedForms C H hc T', ∀ x, ⇑(Tm x).1 = R x.1 := by
  have wp : ∀ x : TruncatedClosedForms C H hc T, IsTruncatedClosedForm w L C R k T x.1 := fun x => x.2
  let f : (TruncatedClosedForms C H hc T) →ₗ[ℂ] (TruncatedClosedForms C H hc T') :=
    { toFun := fun x => (⟨rb H x.1 (wp x).1, st _ (wp x)⟩ : TruncatedClosedForms C H hc T')
      map_add' := fun a b => by
        apply Subtype.ext
        apply DFunLike.coe_injective
        show R (⇑a.1 + ⇑b.1) = R ⇑a.1 + R ⇑b.1
        have := H.lin _ _ 1 (wp a).1 (wp b).1
        rwa [one_smul, one_smul] at this
      map_smul' := fun s a => by
        apply Subtype.ext
        apply DFunLike.coe_injective
        show R (s • ⇑a.1) = s • R ⇑a.1
        have := H.lin ⇑a.1 (0 : Frm G Gf ι δ) s (wp a).1 (wp_zero C H k T).1
        rwa [add_zero, H.r0, add_zero] at this }
  have bd : ∀ x, ‖f x‖ ≤ Cn * ‖x‖ := fun x => norm_rb_le H x.1 (wp x).1
  obtain ⟨F, hF⟩ := mk_clm (E := BoundedContinuousForms G Gf ι δ) f Cn bd
  exact ⟨F, fun x => by rw [hF]; rfl⟩
end CompactOperatorConstruction
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
theorem FinitenessAnalyticCore.finCon_holds : CompactSupportFiniteness.FinCon := by
  intro hE hCa hSm hCu hD hFt hDu hFl G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG hSt g L Kf m C hLK hO hK k T'
  have := g.hG
  obtain ⟨V, Vo, KV, h3⟩ := (hSm G A ι κ Gf δ S w hLG g.μG).2.2
  obtain ⟨Φ, hΦ, sΦ⟩ := (hE.1 G A ι κ S g.μG inferInstance inferInstance).1 V Vo KV
  obtain ⟨T₀, hT₀⟩ := hD hCa hFt hSm hCu G A ι κ Gf δ S w hLG g.μG Φ hΦ (latticeImage g) L Kf m C hLK hO 0
  have sm := (hSm G A ι κ Gf δ S w hLG g.μG).1 Φ hΦ (latticeImage g) L
  obtain ⟨Q, Cn, hQ, hb⟩ := sm.2
  have ca := hCa G A ι κ Gf δ S w hLG (latticeImage g) L
  have h3' := h3 Φ hΦ sΦ g L rfl hO
  have H : FormSpaceFunctionals.Hy w g L (formSmoothing w g.μG Φ) Q (max Cn 0) :=
    { c0 := le_max_right _ _
      cont := ca.2.2.1 hO
      formLinearity := fun c c' s h h' => ⟨(ca.1 c c' s h h').1, (ca.1 c c' s h h').2.1⟩
      fd := fun c h => (ca.2.1 c h).1
      form := fun c h => (sm.1 c h).1
      deg := fun c k h d => (sm.1 c h).2.1 k d
      comm := fun c h => (sm.1 c (FormInnerProductDecay.form_to_isContinuousEquivariantForm h)).2.2.2.1 h
      lin := fun c c' s h h' => (sm.1 c h).2.2.2.2 c' s h'
      bd := fun c hc x B hB0 hB => by
        have e : Cn * B ≤ max Cn 0 * B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB0
        exact ⟨(hb c hc x B hB).1.trans e, (hb c hc x B hB).2.trans e⟩
      r0 := SmoothingIterationReduction.formSmoothing_map_zero _ _
      h3 := fun c c' f f' d d' s => h3' c c' f f' d d' (Or.inr s) }
  obtain ⟨Cq, hCq⟩ := C.lip (Q ×ˢ {1}) (hQ.prod isCompact_singleton)
  have hcI : ∀ i : CompactSupportFiniteness.CoclosedTestForms w g L k, ∃ f : FormSpaceFunctionals.BoundedContinuousForms G Gf ι δ, ⇑f = i.1 := fun i =>
    CompactOperatorConstruction.bcf_of (FormInnerProductDecay.cont hCa hLG hO i.2.1) i.2.1.1.inv i.2.2.2.1
  choose cI hc using hcI
  have mono : ∀ {T T₂ : ℝ} {c : Frm G Gf ι δ}, T ≤ T₂ → VanishesHighInCusps C T c → VanishesHighInCusps C T₂ c := fun hle h j x ⟨γ, hγ, hx⟩ =>
    h j x ⟨γ, hγ, lt_of_le_of_lt hle hx⟩
  have st : ∀ (f : FormSpaceFunctionals.BoundedContinuousForms G Gf ι δ) (h : CompactOperatorConstruction.IsTruncatedClosedForm w L C (formSmoothing w g.μG Φ) k T₀ f),
      CompactOperatorConstruction.IsTruncatedClosedForm w L C (formSmoothing w g.μG Φ) k (max T' (T₀ + Cq)) (CompactOperatorConstruction.rb H f h.1) := fun f h =>
    CompactOperatorConstruction.wp_of C H (H.form _ h.1) (H.deg _ k h.1 h.2.1) h.2.2.2.1
      (mono (le_max_right _ _) (CompactOperatorConstruction.van_R C H hCq h.1.2 h.2.2.1))
  obtain ⟨Tm, hT⟩ := CompactOperatorConstruction.exists_T C H hc st
  obtain ⟨Q₁, hQ₁, hq₁⟩ := C.cpt (max T' (T₀ + Cq))
  refine ⟨_, _, Tm, fun i => (FormSpaceFunctionals.formInnerProductFunctional g (cI i)).comp (Submodule.subtypeL _), CompactOperatorConstruction.w_closed C H hc _,
    CompactOperatorConstruction.w_closed C H hc _, ?_, ?_, ?_⟩
  · have wpx : ∀ (T : ℝ) (x : CompactOperatorConstruction.TruncatedClosedForms C H hc T), CompactOperatorConstruction.IsTruncatedClosedForm w L C (formSmoothing w g.μG Φ) k T x.1 := fun _ x => x.2
    refine CompactKernelOperator.cpt_op H hO hΦ (CompactOperatorConstruction.w_closed C H hc _) (fun x => (wpx _ x).1) hQ₁ (fun y => (wpx _ y).1.1.inv)
      (fun y x hx => ?_) Tm hT
    refine hq₁ x fun j γ hγ => ?_
    by_contra hlt
    exact hx ((wpx _ y).2.2.1 j x ⟨γ, hγ, not_le.1 hlt⟩)
  · intro y
    have hy : CompactOperatorConstruction.IsTruncatedClosedForm w L C (formSmoothing w g.μG Φ) k (max T' (T₀ + Cq)) y.1 := y.2
    have fR := H.form _ hy.1
    have vR := CompactOperatorConstruction.van_R C H hCq hy.1.2 hy.2.2.1
    obtain ⟨β₀, γ, f0, d0, v0, fγ, bγ, e0⟩ := hT₀ _ k fR (H.deg _ k hy.1 hy.2.1)
      (FormInnerProductDecay.dec_of hCa hCu hLG C hO fR (CompactOperatorConstruction.cpt_of C vR)) (fun j x _ => by rw [hy.2.2.2.1]; rfl)
    obtain ⟨fm, dm, xm, im⟩ := SmoothingIterationReduction.iter hSm hLG hΦ h3' fR (H.deg _ k hy.1 hy.2.1) hy.2.2.2.1 m
    have sγ := sm.1 γ fγ
    have ce := ca.2.1 _ sγ.1
    have lin2 := ca.1 _ _ (-1) ce.1 fm
    rw [neg_one_smul, neg_add_eq_sub] at lin2
    have x0 : dExt w β₀ = 0 := by rw [e0, lin2.2.1, ce.2.2.1, xm]; simp
    obtain ⟨b0, hb0⟩ := CompactOperatorConstruction.bcf_of (FormInnerProductDecay.cont hCa hLG hO f0) f0.1.inv (CompactOperatorConstruction.cpt_of C v0)
    subst hb0
    have wx := CompactOperatorConstruction.wp_of C H f0 d0 x0 v0
    refine ⟨⟨b0, wx⟩, fun i => ?_⟩
    show FormSpaceFunctionals.formInnerProductFunctional g (cI i) (Tm ⟨b0, wx⟩).1 = FormSpaceFunctionals.formInnerProductFunctional g (cI i) y.1
    rw [FormSpaceFunctionals.formInnerProductFunctional_apply, FormSpaceFunctionals.formInnerProductFunctional_apply, hc i, hT, wx.2.2.2.2 i, e0, FormInnerProductDecay.formInnerProduct_sub_left hCa hLG hO fm ce.1 i.2.1 i.2.2.2.1,
      im i.1 i.2.1 i.2.2.2.1 i.2.2.2.2, (ca.2.2.2.2 g rfl hO).1 _ _ sγ.1 i.2.1 (Or.inr i.2.2.2.1), i.2.2.2.2, hy.2.2.2.2 i]
    simp [formInnerProduct]
  · intro β fβ dβ xβ vβ
    obtain ⟨f, hf⟩ := CompactOperatorConstruction.bcf_of (FormInnerProductDecay.cont hCa hLG hO fβ) fβ.1.inv (CompactOperatorConstruction.cpt_of C vβ)
    subst hf
    refine ⟨⟨f, CompactOperatorConstruction.wp_of C H fβ dβ xβ (mono (le_max_left _ _) vβ)⟩, fun i => ?_⟩
    show FormSpaceFunctionals.formInnerProductFunctional g (cI i) f = _
    rw [FormSpaceFunctionals.formInnerProductFunctional_apply, hc i]
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem interiorCohomologyFinite_holds : InteriorCohomologyFinite := FinitenessFromAnalyticCore.interiorCohomologyFinite_of_finCon FinitenessAnalyticCore.finCon_holds
end AutomorphicCohomology
end
