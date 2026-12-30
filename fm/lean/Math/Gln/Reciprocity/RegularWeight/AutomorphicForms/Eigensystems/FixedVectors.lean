import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.Eigenvectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.Projection
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsStarShapedChart Disc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicCohomology
namespace PrimitiveOfKilling
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
def hL (t : MonoidAlgebra ℂ Gf) : Frm G Gf ι δ →ₗ[ℂ] Frm G Gf ι δ where
  toFun := heckeActionForm t
  map_add' c c' := by
    funext x
    exact congrFun (map_add (ArithmeticGroupCohomology.transl (Finset ι × δ → ℂ) t) (fun y => c (x.1, y)) (fun y => c' (x.1, y))) x.2
  map_smul' s c := by
    funext x
    exact congrFun (map_smul (ArithmeticGroupCohomology.transl (Finset ι × δ → ℂ) t) s (fun y => c (x.1, y))) x.2
theorem hL_apply_eq_heck (t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι δ) : hL t c = heckeActionForm t c := rfl
theorem heckeActionForm_add (t : MonoidAlgebra ℂ Gf) (c c' : Frm G Gf ι δ) : heckeActionForm t (c + c') = heckeActionForm t c + heckeActionForm t c' := map_add (hL t) c c'
theorem heckeActionForm_sub (t : MonoidAlgebra ℂ Gf) (c c' : Frm G Gf ι δ) : heckeActionForm t (c - c') = heckeActionForm t c - heckeActionForm t c' := map_sub (hL t) c c'
theorem heckeActionForm_smul (t : MonoidAlgebra ℂ Gf) (s : ℂ) (c : Frm G Gf ι δ) : heckeActionForm t (s • c) = s • heckeActionForm t c := map_smul (hL t) s c
theorem heckeActionForm_zero₂ (t : MonoidAlgebra ℂ Gf) : heckeActionForm t (0 : Frm G Gf ι δ) = 0 := map_zero (hL t)
theorem heck_sub_left (x y : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι δ) : heckeActionForm (x - y) c = heckeActionForm x c - heckeActionForm y c := by
  funext p
  show ArithmeticGroupCohomology.transl _ (x - y) _ _ = _
  rw [map_sub]; rfl
theorem heckeActionForm_mul (x y : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι δ) : heckeActionForm (x * y) c = heckeActionForm x (heckeActionForm y c) := by
  funext p
  show ArithmeticGroupCohomology.transl _ (x * y) _ _ = _
  rw [map_mul]; rfl
theorem heck_phiModuleDegree (t : MonoidAlgebra ℂ Gf) {k : ℕ} {c : Frm G Gf ι δ} (h : HasFormDegree k c) : HasFormDegree k (heckeActionForm t c) := by
  intro x p hp
  show ArithmeticGroupCohomology.transl (Finset ι × δ → ℂ) t (fun y => c (x.1, y)) x.2 p = 0
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hs, ht, add_zero]
  | single g r => simp [ArithmeticGroupCohomology.transl_single, h _ p hp]
theorem degreePart₂_zero (k : ℕ) : degreePart₂ k (0 : Frm G Gf ι δ) = 0 := by
  funext x p
  simp [degreePart₂]
theorem phiModuleDegree_degreePart₂ (k : ℕ) (c : Frm G Gf ι δ) : HasFormDegree k (degreePart₂ k c) := fun x p hp => by simp [degreePart₂, hp]
theorem card_le (p : Finset ι) : p.card ≤ Fintype.card ι := Finset.card_le_univ p
theorem sum_degreePart₂ (c : Frm G Gf ι δ) : ∑ j ∈ Finset.range (Fintype.card ι + 1), degreePart₂ j c = c := by
  funext x p
  simp only [Finset.sum_apply, degreePart₂]
  rw [Finset.sum_ite_eq]
  simp [Nat.lt_succ_of_le (card_le p.1)]
variable {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem cpt_zero : HasCompactSupportModLattice Γ (0 : Frm G Gf ι δ) := ⟨∅, isCompact_empty, fun x h => absurd rfl h⟩
theorem cpt_add {c c' : Frm G Gf ι δ} (h : HasCompactSupportModLattice Γ c) (h' : HasCompactSupportModLattice Γ c') : HasCompactSupportModLattice Γ (c + c') := by
  obtain ⟨Q, hQ, hq⟩ := h
  obtain ⟨Q', hQ', hq'⟩ := h'
  refine ⟨Q ∪ Q', hQ.union hQ', fun x hx => ?_⟩
  by_cases e : c x = 0
  · have : c' x ≠ 0 := fun e' => hx (by simp [e, e'])
    obtain ⟨γ, hγ, q, hq, r⟩ := hq' x this
    exact ⟨γ, hγ, q, Or.inr hq, r⟩
  · obtain ⟨γ, hγ, q, hq, r⟩ := hq x e
    exact ⟨γ, hγ, q, Or.inl hq, r⟩
theorem cpt_smul (s : ℂ) {c : Frm G Gf ι δ} (h : HasCompactSupportModLattice Γ c) : HasCompactSupportModLattice Γ (s • c) := by
  obtain ⟨Q, hQ, hq⟩ := h
  exact ⟨Q, hQ, fun x hx => hq x fun e => hx (by simp [e])⟩
theorem cpt_sub {c c' : Frm G Gf ι δ} (h : HasCompactSupportModLattice Γ c) (h' : HasCompactSupportModLattice Γ c') : HasCompactSupportModLattice Γ (c - c') := by
  have := cpt_add h (cpt_smul (-1) h')
  simpa [sub_eq_add_neg] using this
theorem cpt_degreePart₂ (k : ℕ) {c : Frm G Gf ι δ} (h : HasCompactSupportModLattice Γ c) : HasCompactSupportModLattice Γ (degreePart₂ k c) := by
  obtain ⟨Q, hQ, hq⟩ := h
  refine ⟨Q, hQ, fun x hx => hq x fun e => hx ?_⟩
  funext p
  simp [degreePart₂, e]
variable (hC : Calc) (hG : HasCompactOpenSubgroupBasis Gf)
include hC hG
theorem f_zero {c : Frm G Gf ι δ} (hc : Form w Γ L c) : Form w Γ L 0 ∧ dExt w (0 : Frm G Gf ι δ) = 0 := by
  have e : (-1 : ℂ) • c + c = 0 := by simp
  have := (hC G A ι κ Gf δ S w hG Γ L).1 c c (-1) hc hc
  rw [e] at this
  exact ⟨this.1, by rw [this.2.1]; simp⟩
theorem f_add {c c' : Frm G Gf ι δ} (hc : Form w Γ L c) (hc' : Form w Γ L c') :
    Form w Γ L (c + c') ∧ dExt w (c + c') = dExt w c + dExt w c' := by
  have := (hC G A ι κ Gf δ S w hG Γ L).1 c c' 1 hc hc'
  rw [one_smul, one_smul] at this
  exact ⟨this.1, this.2.1⟩
theorem f_smul (s : ℂ) {c : Frm G Gf ι δ} (hc : Form w Γ L c) :
    Form w Γ L (s • c) ∧ dExt w (s • c) = s • dExt w c := by
  have := (hC G A ι κ Gf δ S w hG Γ L).1 c _ s hc (f_zero w hC hG hc).1
  rw [add_zero, (f_zero w hC hG hc).2, add_zero] at this
  exact ⟨this.1, this.2.1⟩
theorem f_sub {c c' : Frm G Gf ι δ} (hc : Form w Γ L c) (hc' : Form w Γ L c') :
    Form w Γ L (c - c') ∧ dExt w (c - c') = dExt w c - dExt w c' := by
  have := (hC G A ι κ Gf δ S w hG Γ L).1 c' c (-1) hc' hc
  have e : (-1 : ℂ) • c' + c = c - c' := by simp [sub_eq_add_neg, add_comm]
  have e' : (-1 : ℂ) • dExt w c' + dExt w c = dExt w c - dExt w c' := by simp [sub_eq_add_neg, add_comm]
  rw [e, e'] at this
  exact ⟨this.1, this.2.1⟩
theorem f_d {c : Frm G Gf ι δ} (hc : Form w Γ L c) : Form w Γ L (dExt w c) ∧ dExt w (dExt w c) = 0 := by
  have := (hC G A ι κ Gf δ S w hG Γ L).2.1 c hc
  exact ⟨this.1, this.2.2.1⟩
theorem f_degreePart₂ (k : ℕ) {c : Frm G Gf ι δ} (hc : Form w Γ L c) :
    Form w Γ L (degreePart₂ k c) ∧ dExt w (degreePart₂ k c) = degreePart₂ (k + 1) (dExt w c) := by
  have := ((hC G A ι κ Gf δ S w hG Γ L).2.1 c hc).2.2.2.2.2.2.1 k
  exact ⟨this.1, this.2.1⟩
theorem form_heck_and_dExt_comm_and_cptS {t : MonoidAlgebra ℂ Gf} (ht : t ∈ L.hecke) {c : Frm G Gf ι δ} (hc : Form w Γ L c) :
    Form w Γ L (heckeActionForm t c) ∧ dExt w (heckeActionForm t c) = heckeActionForm t (dExt w c) ∧ (HasCompactSupportModLattice Γ c → HasCompactSupportModLattice Γ (heckeActionForm t c)) := by
  have := ((hC G A ι κ Gf δ S w hG Γ L).2.1 c hc).2.2.2.2.2.2.2.1 t ht
  exact ⟨this.1, this.2.1, this.2.2.2⟩
theorem f_ideal {t : MonoidAlgebra ℂ Gf} (ht : t ∈ L.ideal) {c : Frm G Gf ι δ} (hc : Form w Γ L c) : heckeActionForm t c = 0 :=
  ((hC G A ι κ Gf δ S w hG Γ L).2.1 c hc).2.2.2.2.2.2.2.2.1 t ht
theorem degr_succ_dExt {c : Frm G Gf ι δ} (hc : Form w Γ L c) {k : ℕ} (h : HasFormDegree k c) : HasFormDegree (k + 1) (dExt w c) :=
  (((hC G A ι κ Gf δ S w hG Γ L).2.1 c hc).2.2.2.2.2.1 k h).1
theorem heckeActionForm_op_comm₂ {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (s t : T) {c : Frm G Gf ι δ} (hc : Form w Γ L c) :
    heckeActionForm (a.op s) (heckeActionForm (a.op t) c) = heckeActionForm (a.op t) (heckeActionForm (a.op s) c) := by
  have e1 := f_ideal w hC hG (a.mul s t) hc
  have e2 := f_ideal w hC hG (a.mul t s) hc
  rw [heck_sub_left, heckeActionForm_mul, sub_eq_zero] at e1 e2
  rw [← e1, ← e2, mul_comm]
theorem isExactForm_add₂ {c c' : Frm G Gf ι δ} (h : IsExactForm w Γ L c) (h' : IsExactForm w Γ L c') : IsExactForm w Γ L (c + c') := by
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨b', hb', rfl⟩ := h'
  exact ⟨b + b', (f_add w hC hG hb hb').1, (f_add w hC hG hb hb').2⟩
theorem annihilates_of_isExactForm_heckeActionForm {τ : MonoidAlgebra ℂ Gf} (hτ : τ ∈ L.hecke)
    (h : ∀ j ≤ Fintype.card ι, ∀ c, Form w Γ L c → HasFormDegree j c → dExt w c = 0 → IsExactForm w Γ L (heckeActionForm τ c)) : MakesClosedFormsExact w Γ L τ := by
  intro c hc hd
  have step : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ Fintype.card ι) → IsExactForm w Γ L (heckeActionForm τ (∑ j ∈ s, degreePart₂ j c)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, (f_zero w hC hG hc).1, by simp [heckeActionForm_zero₂, (f_zero w hC hG hc).2]⟩
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha, heckeActionForm_add]
      refine isExactForm_add₂ w hC hG (h a (hs a (Finset.mem_insert_self _ _)) _ (f_degreePart₂ w hC hG a hc).1 (phiModuleDegree_degreePart₂ _ _) ?_)
        (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
      rw [(f_degreePart₂ w hC hG a hc).2, hd, degreePart₂_zero]
  have := step (Finset.range (Fintype.card ι + 1)) fun j hj => Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rwa [sum_degreePart₂] at this
theorem prim_of {τ : MonoidAlgebra ℂ Gf} (hτ : τ ∈ L.hecke)
    (h : ∀ β k, Form w Γ L β → HasFormDegree k β → HasCompactSupportModLattice Γ (dExt w β) → ∃ η, Form w Γ L η ∧ HasCompactSupportModLattice Γ (heckeActionForm τ β - dExt w η))
    {β : Frm G Gf ι δ} (hβ : Form w Γ L β) (hd : HasCompactSupportModLattice Γ (dExt w β)) :
    ∃ b, Form w Γ L b ∧ HasCompactSupportModLattice Γ b ∧ dExt w b = heckeActionForm τ (dExt w β) := by
  have step : ∀ s : Finset ℕ, ∃ b, Form w Γ L b ∧ HasCompactSupportModLattice Γ b ∧ dExt w b = heckeActionForm τ (dExt w (∑ j ∈ s, degreePart₂ j β)) ∧
      Form w Γ L (∑ j ∈ s, degreePart₂ j β) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have z := f_zero w hC hG hβ
      exact ⟨0, z.1, cpt_zero, by simp [z.2, heckeActionForm_zero₂], by simpa using z.1⟩
    | insert a s ha ih =>
      obtain ⟨b, hb, hbc, hbd, hf⟩ := ih
      have p := f_degreePart₂ w hC hG a hβ
      obtain ⟨η, hη, hc⟩ := h (degreePart₂ a β) a p.1 (phiModuleDegree_degreePart₂ _ _) (by rw [p.2]; exact cpt_degreePart₂ _ hd)
      have h1 := form_heck_and_dExt_comm_and_cptS w hC hG hτ p.1
      have h2 := f_d w hC hG hη
      have h3 := f_sub w hC hG h1.1 h2.1
      have h4 := f_add w hC hG h3.1 hb
      rw [Finset.sum_insert ha]
      have h5 := f_add w hC hG p.1 hf
      refine ⟨_, h4.1, cpt_add hc hbc, ?_, h5.1⟩
      rw [h4.2, h3.2, h1.2.1, h2.2, hbd, h5.2, heckeActionForm_add, sub_zero]
  obtain ⟨b, hb, hc, e, -⟩ := step (Finset.range (Fintype.card ι + 1))
  rw [sum_degreePart₂] at e
  exact ⟨b, hb, hc, e⟩
end PrimitiveOfKilling
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsStarShapedChart Disc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicCohomology
namespace DiscreteLatticeParabolic
open PrimitiveOfKilling
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
theorem lattice_discrete₂ (g : Glob G Gf) : Disc (latticeImage g) := fun Q hQ =>
  ((g.disc (g.e.symm '' Q) (hQ.image g.e.symm.continuous)).image g.e).subset (by
    rintro x ⟨hx, γ, hγ, rfl⟩
    exact ⟨γ, ⟨⟨_, hx, g.e.toMulEquiv.symm_apply_apply γ⟩, hγ⟩, rfl⟩)
theorem par_disc (g : Glob G Gf) (p : ParabolicData S) : Disc (parabolicRationalPoints (latticeImage g) p) := fun Q hQ =>
  (lattice_discrete₂ g Q hQ).subset (by
    rintro x ⟨hx, hg⟩
    exact ⟨hx, hg.1⟩)
variable {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {T : Type} [CommRing T] [Algebra ℂ T] {a : L.Act T} {k : ℕ}
  {cl : Frm G Gf ι δ → latticeCoefficientCohomology w Γ a k}
variable (hC : Calc) (hG : HasCompactOpenSubgroupBasis Gf)
include hC hG
theorem cl_zero (h : ClMap w Γ a k cl) (hz : Form w Γ L (0 : Frm G Gf ι δ)) : cl 0 = 0 := by
  have e : dExt w (0 : Frm G Gf ι δ) = 0 := (f_zero w hC hG hz).2
  exact (h.ker 0 hz (fun x p _ => rfl) e).2 ⟨0, hz, e⟩
theorem cl_eq (h : ClMap w Γ a k cl) {c c' : Frm G Gf ι δ} (hc : Form w Γ L c) (hd : HasFormDegree k c) (h0 : dExt w c = 0)
    (hc' : Form w Γ L c') (hd' : HasFormDegree k c') (h0' : dExt w c' = 0) (he : IsExactForm w Γ L (c - c')) : cl c = cl c' := by
  have e := h.lin c' c (-1) hc' hd' h0' hc hd h0
  have e2 : (-1 : ℂ) • c' + c = c - c' := by simp [sub_eq_add_neg, add_comm]
  rw [e2] at e
  have s := f_sub w hC hG hc hc'
  have z : cl (c - c') = 0 := (h.ker _ s.1 (fun x p hp => by simp [hd x p hp, hd' x p hp]) (by rw [s.2, h0, h0', sub_zero])).2 he
  rw [z, map_neg, map_one, neg_smul, one_smul] at e
  exact (neg_add_eq_zero.1 e.symm).symm
theorem cl_sum (h : ClMap w Γ a k cl) (hz : Form w Γ L (0 : Frm G Gf ι δ)) {n : ℕ} (cc : Fin n → Frm G Gf ι δ) (z : Fin n → ℂ)
    (hcc : ∀ j, Form w Γ L (cc j) ∧ HasFormDegree k (cc j) ∧ dExt w (cc j) = 0) (s : Finset (Fin n)) :
    Form w Γ L (∑ j ∈ s, z j • cc j) ∧ HasFormDegree k (∑ j ∈ s, z j • cc j) ∧ dExt w (∑ j ∈ s, z j • cc j) = 0 ∧
      cl (∑ j ∈ s, z j • cc j) = ∑ j ∈ s, algebraMap ℂ T (z j) • cl (cc j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨hz, fun x p _ => rfl, (f_zero w hC hG hz).2, cl_zero w hC hG h hz⟩
  | insert b s hb ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    obtain ⟨c1, c2, c3⟩ := hcc b
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    have l := (hC G A ι κ Gf δ S w hG Γ L).1 _ _ (z b) c1 i1
    refine ⟨l.1, fun x p hp => ?_, ?_, ?_⟩
    · have := i2 x p hp
      simp only [Pi.add_apply, Pi.smul_apply, this, c2 x p hp]
      simp
    · rw [l.2.1, c3, i3]; simp
    · rw [h.lin _ _ (z b) c1 c2 c3 i1 i2 i3, i4]
omit hC hG in
theorem pick {m : ℕ} (P : Finset (Fin m) → ℕ → Type) [∀ σ j, AddCommGroup (P σ j)] [∀ σ j, Module T (P σ j)] (θ : T →ₐ[ℂ] ℂ) (n : ℕ)
    (h : ∀ σ : Finset (Fin m), σ.Nonempty → ∀ j, ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (P σ j)) :
    ∃ t, θ t ≠ 0 ∧ ∀ σ : Finset (Fin m), σ.Nonempty → ∀ j ≤ n, ∀ x : P σ j, t • x = 0 := by
  have h' : ∀ (σ : Finset (Fin m)) (j : ℕ), ∃ t, θ t ≠ 0 ∧ (σ.Nonempty → ∀ x : P σ j, t • x = 0) := by
    intro σ j
    by_cases e : σ.Nonempty
    · obtain ⟨t, ht, hk⟩ := h σ e j
      exact ⟨t, fun z => ht (RingHom.mem_ker.2 z), fun _ => hk⟩
    · exact ⟨1, by simp, fun z => absurd z e⟩
  choose tt h1 h2 using h'
  refine ⟨∏ σ : Finset (Fin m), ∏ j ∈ Finset.range (n + 1), tt σ j, ?_, fun σ hσ j hj x => ?_⟩
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun σ _ => ?_
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => h1 σ j
  · obtain ⟨r, e⟩ := (Finset.dvd_prod_of_mem (fun j => tt σ j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans
      (Finset.dvd_prod_of_mem (fun σ => ∏ j ∈ Finset.range (n + 1), tt σ j) (Finset.mem_univ σ))
    rw [e, mul_comm, mul_smul, h2 σ j hσ x, smul_zero]
end DiscreteLatticeParabolic
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsStarShapedChart Disc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeKillingCore
open PrimitiveOfKilling DiscreteLatticeParabolic
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
theorem exists_hecke_annihilating_parabolics (hFl : Flat) (hC : Calc) (hD : DeRhamIsomorphism) (hG : HasCompactOpenSubgroupBasis Gf) (hS : IsStarShapedChart S) (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) {Kf : Subgroup Gf} {m : ℕ}
    {C : Cusps S (latticeImage g) Kf m} (F : Flags C) {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ)
    (hO : OpenLev L) (hK : IsCompact (L.K : Set Gf))
    (hDies : ∀ σ : Finset (Fin m), σ.Nonempty → ∀ j, ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (parabolicRationalPoints (latticeImage g) (F.par σ)) a j)) :
    ∃ t, θ t ≠ 0 ∧ ∀ σ : Finset (Fin m), σ.Nonempty → MakesClosedFormsExact w (parabolicRationalPoints (latticeImage g) (F.par σ)) L (a.op t) := by
  obtain ⟨t, ht, hk⟩ := pick (fun σ j => (latticeCoefficientCohomology w (parabolicRationalPoints (latticeImage g) (F.par σ)) a j : Type)) θ (Fintype.card ι) hDies
  refine ⟨t, ht, fun σ hσ => annihilates_of_isExactForm_heckeActionForm w hC hG (a.mem t) fun j hj c hc hd h0 => ?_⟩
  obtain ⟨cl, hcl⟩ := hD hFl hC G A ι κ Gf δ S w hG hS (parabolicRationalPoints (latticeImage g) (F.par σ)) T L a (par_disc g _) hO hK j
  have f := form_heck_and_dExt_comm_and_cptS w hC hG (a.mem t) hc
  refine (hcl.ker _ f.1 (heck_phiModuleDegree _ hd) (by rw [f.2.1, h0, heckeActionForm_zero₂])).1 ?_
  rw [hcl.hk c t hc hd h0]
  exact hk σ hσ j hj _
theorem core (hI : DeRhamInputs) (hD : DeRhamIsomorphism) (hMV : MayerVietorisGermVanishing) (hP : FlowHomotopyLimit) (hF : InteriorCohomologyFinite) (hG : HasCompactOpenSubgroupBasis Gf) (hS : IsStarShapedChart S) (g : Glob G Gf)
    (L : ArithmeticGroupCohomology.Level ℂ Gf) (Kf : Subgroup Gf) (m : ℕ) (C : Cusps S (latticeImage g) Kf m) (F : Flags C) (T : Type) [CommRing T] [Algebra ℂ T]
    (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (k : ℕ) (hK : L.K ≤ Kf) (hO : OpenLev L) (hCpt : IsCompact (L.K : Set Gf))
    (hDies : ∀ σ : Finset (Fin m), σ.Nonempty → ∀ j, ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (parabolicRationalPoints (latticeImage g) (F.par σ)) a j))
    (hND : ¬ ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (latticeImage g) a k)) :
    ∃ c, Form w (latticeImage g) L c ∧ HasFormDegree k c ∧ dExt w c = 0 ∧ HasCompactSupportModLattice (latticeImage g) c ∧
      ¬ IsExactForm w (latticeImage g) L c ∧ ∀ t, ∃ b, Form w (latticeImage g) L b ∧ HasCompactSupportModLattice (latticeImage g) b ∧ heckeActionForm (a.op t) c - θ t • c = dExt w b := by
  obtain ⟨hEP, hFl, hC, hFw, hSm, hCut, hDec, hDu, hHR, hHo⟩ := hI
  obtain ⟨t₀, ht₀, hkA⟩ := exists_hecke_annihilating_parabolics w hFl hC hD hG hS g L F a θ hO hCpt hDies
  have hKill : ∀ σ : Finset (Fin m), σ.Nonempty → Kill w (latticeImage g) L (fun T x => ∀ j ∈ σ, IsHighInCusp C j T x) (a.op t₀) := fun σ hσ =>
    hP hC hFw hCut G A ι κ Gf δ S w hG (latticeImage g) L Kf m C F σ (a.op t₀) (a.mem t₀) hK hO hσ (hkA σ hσ)
  obtain ⟨N, hN⟩ := hMV hC hCut G A ι κ Gf δ S w hG (latticeImage g) L Kf m C T a t₀ hK hO hKill
  have hτ : θ (t₀ ^ N) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ht₀
  generalize t₀ ^ N = τ at hN hτ
  have hop := a.mem τ
  have red : ∀ c, Form w (latticeImage g) L c → HasFormDegree k c → dExt w c = 0 → ∃ β, Form w (latticeImage g) L β ∧ HasFormDegree k β ∧ dExt w β = 0 ∧
      HasCompactSupportModLattice (latticeImage g) β ∧ IsExactForm w (latticeImage g) L (heckeActionForm (a.op τ) c - β) := by
    intro c hc hd h0
    obtain ⟨η, hη, hdη, hk0, hcp⟩ := hN c k hc hd (by rw [h0]; exact cpt_zero)
    have f := form_heck_and_dExt_comm_and_cptS w hC hG hop hc
    have e := f_d w hC hG hη
    have s := f_sub w hC hG f.1 e.1
    have hdd : HasFormDegree k (dExt w η) := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · rw [hk0 rfl, (f_zero w hC hG hc).2]
        exact fun x p _ => rfl
      · have := degr_succ_dExt w hC hG hη hdη
        rwa [Nat.sub_add_cancel hp] at this
    refine ⟨_, s.1, fun x p hp => ?_, ?_, hcp, η, hη, ?_⟩
    · have h1 := heck_phiModuleDegree (a.op τ) hd x p hp
      have h2 := hdd x p hp
      simp [h1, h2]
    · rw [s.2, f.2.1, h0, heckeActionForm_zero₂, e.2, sub_zero]
    · simp
  obtain ⟨cl, hcl⟩ := hD hFl hC G A ι κ Gf δ S w hG hS (latticeImage g) T L a (lattice_discrete₂ g) hO hCpt k
  obtain ⟨n, cc, hcc, hspan⟩ := hF hEP hC hSm hCut hDec hFw hDu hFl G A ι κ Gf δ S w hG hS g L Kf m C hK hO hCpt k
  have hv : ∀ x : latticeCoefficientCohomology w (latticeImage g) a k, ∃ z : Fin n → ℂ, τ • x = ∑ j, algebraMap ℂ T (z j) • cl (cc j) := by
    intro x
    obtain ⟨c, hc, hd, h0, rfl⟩ := hcl.surj x
    obtain ⟨β, b1, b2, b3, b4, b5⟩ := red c hc hd h0
    obtain ⟨z, hz⟩ := hspan β b1 b2 b3 b4
    refine ⟨z, ?_⟩
    have f := form_heck_and_dExt_comm_and_cptS w hC hG hop hc
    have zf := (f_zero w hC hG hc).1
    obtain ⟨s1, s2, s3, s4⟩ := cl_sum w hC hG hcl zf cc z (fun j => ⟨(hcc j).1, (hcc j).2.1, (hcc j).2.2.1⟩) Finset.univ
    rw [← s4, ← cl_eq w hC hG hcl b1 b2 b3 s1 s2 s3 hz, ← hcl.hk c τ hc hd h0]
    exact cl_eq w hC hG hcl f.1 (heck_phiModuleDegree _ hd) (by rw [f.2.1, h0, heckeActionForm_zero₂]) b1 b2 b3 b5
  obtain ⟨y, hy0, hy⟩ := FiniteModuleEigenvector.finEig θ τ hτ hND (fun j => cl (cc j)) hv
  obtain ⟨c₀, hc₀, hd₀, h0₀, rfl⟩ := hcl.surj y
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := red c₀ hc₀ hd₀ h0₀
  have f₀ := form_heck_and_dExt_comm_and_cptS w hC hG hop hc₀
  have ex : τ • cl c₀ = cl β := by
    rw [← hcl.hk c₀ τ hc₀ hd₀ h0₀]
    exact cl_eq w hC hG hcl f₀.1 (heck_phiModuleDegree _ hd₀) (by rw [f₀.2.1, h0₀, heckeActionForm_zero₂]) b1 b2 b3 b5
  rw [ex] at hy0 hy
  have fb := form_heck_and_dExt_comm_and_cptS w hC hG hop b1
  have hzero : ∀ t, heckeActionForm (a.op t) (dExt w β) = 0 := fun t => by rw [b3, heckeActionForm_zero₂]
  refine ⟨_, fb.1, heck_phiModuleDegree _ b2, by rw [fb.2.1, b3, heckeActionForm_zero₂], fb.2.2 b4, fun hex => ?_, fun t => ?_⟩
  · have e := (hcl.ker _ fb.1 (heck_phiModuleDegree _ b2) (by rw [fb.2.1, b3, heckeActionForm_zero₂])).2 hex
    rw [hcl.hk β τ b1 b2 b3, hy τ] at e
    apply hy0
    have := congrArg (fun u => algebraMap ℂ T (θ τ)⁻¹ • u) e
    simpa [smul_smul, ← map_mul, inv_mul_cancel₀ hτ] using this
  · have ft := form_heck_and_dExt_comm_and_cptS w hC hG (a.mem t) b1
    have l := (hC G A ι κ Gf δ S w hG (latticeImage g) L).1 β _ (-(θ t)) b1 ft.1
    have dl : dExt w ((-(θ t)) • β + heckeActionForm (a.op t) β) = 0 := by rw [l.2.1, ft.2.1, b3, heckeActionForm_zero₂]; simp
    have dg : HasFormDegree k ((-(θ t)) • β + heckeActionForm (a.op t) β) := fun x p hp => by
      have h1 := heck_phiModuleDegree (a.op t) b2 x p hp
      have h2 := b2 x p hp
      simp [h1, h2]
    have e0 : cl ((-(θ t)) • β + heckeActionForm (a.op t) β) = 0 := by
      rw [hcl.lin β _ (-(θ t)) b1 b2 b3 ft.1 (heck_phiModuleDegree _ b2) (by rw [ft.2.1, b3, heckeActionForm_zero₂]), hcl.hk β t b1 b2 b3, hy t, map_neg, neg_smul]
      simp
    obtain ⟨βt, hβ, e⟩ := (hcl.ker _ l.1 dg dl).1 e0
    have cp : HasCompactSupportModLattice (latticeImage g) (dExt w βt) := by
      rw [e]; exact cpt_add (cpt_smul _ b4) (ft.2.2 b4)
    obtain ⟨b, hb, hbc, hbd⟩ := prim_of w hC hG hop (fun β k h1 h2 h3 => by
      obtain ⟨η, hη, -, -, hcp⟩ := hN β k h1 h2 h3
      exact ⟨η, hη, hcp⟩) hβ cp
    refine ⟨b, hb, hbc, ?_⟩
    rw [hbd, e, heckeActionForm_add, heckeActionForm_smul, heckeActionForm_op_comm₂ w hC hG a τ t b1, neg_smul]
    abel
end HeckeKillingCore
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem coreN_holds : EigensystemOffParabolicCohomology := by
  intro hI hD hMV hP hF G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hG hS g L Kf m C F T _ _ a θ k hK hO hC hDies hND
  exact HeckeKillingCore.core w hI hD hMV hP hF hG hS g L Kf m C F T a θ k hK hO hC hDies hND
end AutomorphicCohomology
end
section
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DoubleCosetOrbitIsotypic
theorem orbit_quotient_eq_doubleCoset {H : Type} [Group H] (K : Subgroup H) (t : H) : MulAction.orbit K (t : H ⧸ K) = UnitaryTraceComparison.dc K t := by
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
theorem monoidAlgebra_mapDomain_finset_sum {G H ι S : Type} [CommRing S] [Monoid G] (f : G → H) (s : Finset ι) (g : ι → MonoidAlgebra S G) :
    MonoidAlgebra.mapDomain f (∑ i ∈ s, g i) = ∑ i ∈ s, MonoidAlgebra.mapDomain f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.mapDomain_add, ih]
theorem dbl_map {H 𝒢 : Type} [Group H] [Group 𝒢] (j : H →* 𝒢) (K : Subgroup H) (t : H) (hf : (UnitaryTraceComparison.dc K t).Finite) :
    ArithmeticGroupCohomology.dbl ℂ j K t = MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id H) K t) := by
  unfold ArithmeticGroupCohomology.dbl
  rw [orbit_quotient_eq_doubleCoset, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, monoidAlgebra_mapDomain_finset_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MonoidAlgebra.mapDomain_single]
  rfl
theorem act_dbl {H : Type} [Group H] (ρ : Rp H) (K : Subgroup H) (t : H) (hf : (UnitaryTraceComparison.dc K t).Finite) (y : ρ.Y) :
    ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id H) K t) y = UnitaryBaseChange.hk ρ K t y := by
  unfold ArithmeticGroupCohomology.dbl UnitaryBaseChange.hk
  rw [orbit_quotient_eq_doubleCoset, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}
theorem cmp_loc (w : Pl E) (x : GL (Fin N) (Fv E w)) : ArithmeticGroupCohomology.localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl E} (h : w' ≠ w) (x : GL (Fin N) (Fv E w)) : ArithmeticGroupCohomology.localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem loc_mem (J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))) {w : Pl E} {x : GL (Fin N) (Fv E w)} (h : x ∈ J w) :
    localToAdelicGL w x ∈ prodGL J := by
  refine Subgroup.mem_iInf.2 fun w' => ?_
  rw [Subgroup.mem_comap]
  by_cases e : w' = w
  · subst e
    rwa [cmp_loc]
  · rw [cmp_loc_ne e]
    exact one_mem _
variable [IsCMField E]
theorem iso_mono {S : Finset (Pl E)} {c : Pl E → ℕ → ℂ} (h : IsIsobaricEigensystem N 2 S c) : IsIsobaricEigensystem N 1 S c := by
  obtain ⟨B, hB, r⟩ := h
  exact ⟨B, by omega, r⟩
theorem iso_of (o : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (hh : UnitaryTraceFormula.HeckePreservesSpherical) (lo : UnitaryTraceFormula.LocalTraceProperties) (hN : 0 < N) {L : Level ℂ (GLa E N)} {S : Finset (Pl E)} {T : Type} [CommRing T]
    [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T) (hL : IsProductLevelGL L S)
    (hs : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ActsAsSphericalHeckeOperator a v j (s v j)) {Pi : Cusp E (Fin N)} {wt : (E →+* ℂ) → Fin N → ℤ}
    (hw : Pi.Wt wt) (hloc : LocEig a θ Pi) : IsIsobaricEigensystem N 1 S (fun v j => θ (s v j)) := by
  refine ⟨{AutomorphicTensorProduct.cf Pi hN}, by simp, by simp [AutomorphicTensorProduct.rank], ?_, fun v hv => ?_⟩
  · intro π hπ
    rw [Multiset.mem_singleton] at hπ
    subst hπ
    show (Pi.twAbs (((N : ℂ) - N) / 2)).IsRegularAlgebraic
    rw [sub_self, zero_div, AutomorphicRepresentationsGL.twAbs_zero]
    exact ⟨wt, hw⟩
  obtain ⟨y, y0, hfix, heig⟩ := hloc v
  obtain ⟨J, -, hK, hJ⟩ := hL.prod
  obtain ⟨J', -, hJ', hχ⟩ := hL.ker
  have hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), (Pi.loc v).π k y = y := by
    intro k hk
    have m1 : localToAdelicGL v k ∈ L.K := by
      rw [hK]; exact loc_mem J (by rw [hJ v hv]; exact hk)
    have m2 : localToAdelicGL v k ∈ prodGL J' := loc_mem J' (by rw [hJ' v hv]; exact hk)
    rw [hfix k m1, hχ ⟨_, m1⟩ m2]
    simp
  have good : (Pi.loc v).Good := (LocalHarmonicAnalysis.locAll.1 E N Pi v).1.1
  have sph : (Pi.loc v).Sph := ⟨y, y0, hy⟩
  refine ⟨?_, fun k hk => ?_⟩
  · intro π hπ
    rw [Multiset.mem_singleton] at hπ
    subst hπ
    exact sph
  have hf : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k)).Finite := (hh o E v N (UnitaryTraceFormula.tk v N k)).1
  have e1 := heig (s v k) (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k))
    (by rw [← dbl_map _ _ _ hf]; exact hs v hv k hk)
  rw [act_dbl _ _ _ hf] at e1
  have Lc := (lo o hh E N v hN (Pi.loc v) good).2.2.2.2.2.2.2 sph
  have e2 := Lc.2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) k (Finset.mem_Icc.1 hk).2
  have e3 : AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf Pi hN} v = AutomorphicTensorProduct.sat (Pi.loc v) := by simp [AutomorphicTensorProduct.satI]
  rw [e3]
  exact smul_left_injective ℂ y0 (e1.symm.trans e2)
end DoubleCosetOrbitIsotypic
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalHeckeSystem
section gen
variable {T 𝒢 Γ N N' : Type} [CommRing T] [Algebra ℂ T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup N'] [Module ℂ N'] {L : Level ℂ 𝒢}
theorem transl_comp (φ : N →ₗ[ℂ] N') (t : MonoidAlgebra ℂ 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => φ (f y)) g = φ (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
def fnLin (a : L.Act T) (φ : N →ₗ[ℂ] N') : ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun F := ⟨fun x => φ (F.val x), fun k g => by
    show φ (F.val _) = _ • φ (F.val _)
    rw [← map_smul]; exact congrArg φ (F.2 k g)⟩
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => map_add φ _ _
  map_smul' t F := ArithmeticGroupCohomology.Fn.ext fun g => by
    show φ (ArithmeticGroupCohomology.transl N (a.op t) F.val g) = ArithmeticGroupCohomology.transl N' (a.op t) (fun y => φ (F.val y)) g
    exact (transl_comp φ (a.op t) F.val g).symm
def fnHom (a : L.Act T) (ι : Γ →* 𝒢) (ρ : Representation ℂ Γ N) (ρ' : Representation ℂ Γ N') (φ : N →ₗ[ℂ] N')
    (hφ : ∀ γ x, φ (ρ γ x) = ρ' γ (φ x)) : coefficientModule a ρ ι ⟶ coefficientModule a ρ' ι :=
  Rep.ofHom { toLinearMap := fnLin a φ, isIntertwining' := fun γ => LinearMap.ext fun F => ArithmeticGroupCohomology.Fn.ext fun g => hφ γ _ }
def evH (a : L.Act T) (N : Type) [AddCommGroup N] [Module ℂ N] (g : 𝒢) : ArithmeticGroupCohomology.Fn a N →+ N where
  toFun F := F.val g
  map_zero' := rfl
  map_add' _ _ := rfl
end gen
theorem matRep_apply {Γ δ : Type} [Group Γ] [Fintype δ] [DecidableEq δ] (W : Γ →* Matrix δ δ ℂ) (γ : Γ) (v : δ → ℂ) :
    matRep W γ v = W γ *ᵥ v := rfl
theorem parS_eq_top_of_not_exists (R : Type) [CommRing R] (N : ℕ) (σ : Finset ℕ) (h : ¬ ∃ j ∈ σ, 0 < j ∧ j < N) : standardParabolic R N σ = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  unfold standardParabolic
  simp only [Subgroup.mem_iInf]
  intro j hj
  have hj' : j = 0 ∨ N ≤ j := by
    by_contra c
    exact h ⟨j, hj, by omega, by omega⟩
  have hb : ∀ x y : Fin N, decide (j ≤ x.val) = decide (j ≤ y.val) := fun x y => by
    have := x.2
    have := y.2
    rcases hj' with rfl | hN
    · simp
    · exact decide_eq_decide.2 ⟨fun e => by omega, fun e => by omega⟩
  have A : ∀ M : Matrix (Fin N) (Fin N) R, M.BlockTriangular (fun x => decide (j ≤ x.val)) := fun M x y hlt => by
    simp only [hb x y] at hlt
    exact absurd hlt (lt_irrefl _)
  exact ⟨A _, A _⟩
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem dies_cohW_parabolic_of_eq_top (hCI : CohIso) {σ : Finset ℕ} (hσ : standardParabolic E N σ = ⊤) {L : Level ℂ (GLa E N)} {T : Type} [CommRing T] [Algebra ℂ T]
    (a : L.Act T) (m : Ideal T) {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ) (k : ℕ)
    (h : LocalisationVanishes m (coefficientCohomology a (matRep W) (rationalToAdelicGL₅ E N) k)) :
    LocalisationVanishes m (coefficientCohomology a (matRep (W.comp (standardParabolic E N σ).subtype)) ((rationalToAdelicGL₅ E N).comp (standardParabolic E N σ).subtype) k) := by
  let e : standardParabolic E N σ ≃* GLq E N := (MulEquiv.subgroupCongr hσ).trans Subgroup.topEquiv
  obtain ⟨ψ⟩ := hCI.1 T _ _ e (coefficientModule a (matRep (W.comp (standardParabolic E N σ).subtype)) ((rationalToAdelicGL₅ E N).comp (standardParabolic E N σ).subtype))
    (coefficientModule a (matRep W) (rationalToAdelicGL₅ E N)) (LinearEquiv.refl T _) (fun γ x => rfl) k
  obtain ⟨t, ht, hk⟩ := h
  exact ⟨t, ht, fun x => ψ.injective (by rw [map_smul, hk, map_zero])⟩
theorem dies_cohW_of_algebraic (hCI : CohIso) (hW : HighestWeightDecomposition) {L : Level ℂ (GLa E N)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ)
    (k : ℕ) (hl : ∀ (l : GeneralLinearWeight E N) (Wl : GLq E N →* Matrix l.δ l.δ ℂ),
      (∀ γ, Wl γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) →
      LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a (matRep Wl) (rationalToAdelicGL₅ E N) k))
    {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ) (hA : IsAlgebraicWeightRep W) :
    LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a (matRep W) (rationalToAdelicGL₅ E N) k) := by
  obtain ⟨r, l, p, s, hsum, hps⟩ := (hW E N).1 δ W hA
  have hex : ∀ j, ∃ Wl : GLq E N →* Matrix (l j).δ (l j).δ ℂ,
      ∀ γ, Wl γ = Matrix.of ((l j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) := fun j => by
    obtain ⟨⟨W', -, h⟩, -⟩ := (hW E N).2 (l j)
    exact ⟨W', h⟩
  choose Wl hWl using hex
  have hp : ∀ j γ x, (p j).mulVecLin (matRep W γ x) = matRep (Wl j) γ ((p j).mulVecLin x) := fun j γ x => by
    simp only [Matrix.mulVecLin_apply, matRep_apply, Matrix.mulVec_mulVec, hWl j γ, (hps j γ).1]
  have hs : ∀ j γ x, (s j).mulVecLin (matRep (Wl j) γ x) = matRep W γ ((s j).mulVecLin x) := fun j γ x => by
    simp only [Matrix.mulVecLin_apply, matRep_apply, Matrix.mulVec_mulVec, hWl j γ, (hps j γ).2]
  let P := fun j => fnHom a (rationalToAdelicGL₅ E N) (matRep W) (matRep (Wl j)) (p j).mulVecLin (hp j)
  let Sx := fun j => fnHom a (rationalToAdelicGL₅ E N) (matRep (Wl j)) (matRep W) (s j).mulVecLin (hs j)
  have hx : ∀ x : ArithmeticGroupCohomology.Fn a (δ → ℂ), ∑ j, (Sx j).hom ((P j).hom x) = x := fun x => ArithmeticGroupCohomology.Fn.ext fun g => by
    have e := map_sum (evH a (δ → ℂ) g) (fun j => (Sx j).hom ((P j).hom x)) Finset.univ
    refine e.trans ?_
    show ∑ j, (s j) *ᵥ ((p j) *ᵥ x.val g) = x.val g
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
  obtain ⟨f, hf⟩ := hCI.2.1 T (GLq E N) (Fin r) (coefficientModule a (matRep W) (rationalToAdelicGL₅ E N)) (fun j => coefficientModule a (matRep (Wl j)) (rationalToAdelicGL₅ E N)) P Sx hx k
  have hd : ∀ j, ∃ t : T, t ∉ RingHom.ker θ ∧ ∀ x : coefficientCohomology a (matRep (Wl j)) (rationalToAdelicGL₅ E N) k, t • x = 0 := fun j => hl (l j) (Wl j) (hWl j)
  choose t ht hk using hd
  refine ⟨∏ j, t j, fun hm => ?_, fun x => hf ?_⟩
  · rw [RingHom.mem_ker, map_prod] at hm
    obtain ⟨j, -, e⟩ := Finset.prod_eq_zero_iff.1 hm
    exact ht j (RingHom.mem_ker.2 e)
  · rw [map_smul, map_zero]
    funext j
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ j)
    rw [Pi.smul_apply, e, mul_comm, mul_smul, hk j, smul_zero]
    rfl
theorem levG_levP₂ (o : UnitaryTraceFormula.LocalOrbitalIntegralBasics) {m : Pl E → ℕ} {S : Finset (Pl E)} (hm : ∀ v ∉ S, m v = 0) : IsProductLevelGL (principalLevel₂ (E := E) N m) S := by
  have J : IsLev fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) := by
    refine ⟨fun w => ⟨((o E w N).2.2.2.2.2.1 (m w)).1, (Subgroup.closure_le _).2 fun g hg => hg.1⟩, ?_⟩
    refine S.finite_toSet.subset fun w hw => ?_
    by_contra c
    exact hw (by
      show UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) = _
      rw [hm w c]; exact (o E w N).2.2.2.2.1)
  have K : ∀ w ∉ S, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) = SymplecticTransfer.IntegralGLSubgroup w (Fin N) := fun w hw => by
    rw [hm w hw]; exact (o E w N).2.2.2.2.1
  exact ⟨⟨_, J, rfl, K⟩, ⟨_, J, K, fun x _ => rfl⟩⟩
theorem isWt_of (l : GeneralLinearWeight E N) (Wl : GLq E N →* Matrix l.δ l.δ ℂ)
    (h : ∀ γ, Wl γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) : IsWt l.a (matRep Wl) := by
  refine ⟨l, LinearEquiv.refl ℂ _, rfl, fun γ v p => ?_⟩
  show (Wl γ *ᵥ v) p = _
  rw [h γ]
  rfl
variable (E N) in
def sOf (S : Finset (Pl E)) (v : Pl E) (k : ℕ) : TS S N :=
  if h : v ∉ S ∧ 1 ≤ k ∧ k ≤ N then MvPolynomial.X (⟨v, h.1⟩, ⟨k - 1, by omega⟩) else 0
theorem sOf_sys {S : Finset (Pl E)} (θ : TS S N →ₐ[ℂ] ℂ) : (fun v j => θ (sOf E N S v j)) = heckeEigensystemOfHom θ := by
  funext v j
  unfold sOf heckeEigensystemOfHom
  split_ifs <;> simp
theorem sOf_sph {S : Finset (Pl E)} {L : Level ℂ (GLa E N)} (a : L.Act (TS S N)) (ha : IsSph a) :
    ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ActsAsSphericalHeckeOperator a v j (sOf E N S v j) := by
  intro v hv j hj
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  have e : sOf E N S v j = MvPolynomial.X (⟨v, hv⟩, ⟨j - 1, by omega⟩) := dif_pos ⟨hv, h1, h2⟩
  have q : ActsAsSphericalHeckeOperator a v (j - 1 + 1) (MvPolynomial.X (⟨v, hv⟩, ⟨j - 1, by omega⟩)) := ha (⟨v, hv⟩, ⟨j - 1, by omega⟩)
  rw [Nat.sub_add_cancel h1] at q
  rw [e]
  exact q
end SphericalHeckeSystem
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace MonoidAlgebraImageCommute
variable {Λ 𝒢 G Y : Type} [CommRing Λ] [Group 𝒢] [Group G] [AddCommGroup Y] [Module ℂ Y]
def img (ψ : 𝒢 →* G) (φ : Λ →+* ℂ) : MonoidAlgebra Λ 𝒢 →+* MonoidAlgebra ℂ G :=
  (MonoidAlgebra.mapRingHom G φ).comp (MonoidAlgebra.mapDomainAlgHom Λ Λ ψ).toRingHom
theorem img_single (ψ : 𝒢 →* G) (φ : Λ →+* ℂ) (g : 𝒢) (c : Λ) :
    img ψ φ (MonoidAlgebra.single g c) = MonoidAlgebra.single (ψ g) (φ c) := by
  simp [img]
def fx (π : Representation ℂ G Y) (H : Subgroup G) : Submodule ℂ Y where
  carrier := {y | ∀ k ∈ H, π k y = y}
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  zero_mem' k hk := by simp
  smul_mem' c y hy k hk := by simp [hy k hk]
theorem kill (K : Subgroup 𝒢) (e : G →* 𝒢) (ψ : 𝒢 →* G) (φ : Λ →+* ℂ) (π : Representation ℂ G Y)
    (hK : ∀ g ∈ K, e (ψ g) ∈ K) {x : MonoidAlgebra Λ 𝒢} (hx : x ∈ (Level.triv Λ K).ideal)
    {y : Y} (hy : y ∈ fx π (K.comap e)) : π.asAlgebraHom (img ψ φ x) y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    show π.asAlgebraHom (img ψ φ (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 ((Level.triv Λ K).χ k).val)) y = 0
    rw [HeckeProjectionAwayFactor.triv_chi, map_sub, img_single, img_single, map_one, map_sub, LinearMap.sub_apply,
      Representation.asAlgebraHom_single, Representation.asAlgebraHom_single, one_smul, one_smul, map_one,
      hy _ (hK _ k.2)]
    simp
  | zero => simp
  | add x x' _ _ h h' => rw [map_add, map_add, LinearMap.add_apply, h, h', add_zero]
  | smul a x _ h => rw [smul_eq_mul, map_mul, map_mul, Module.End.mul_apply, h, map_zero]
theorem inv (K : Subgroup 𝒢) (e : G →* 𝒢) (ψ : 𝒢 →* G) (φ : Λ →+* ℂ) (π : Representation ℂ G Y)
    (hK : ∀ g ∈ K, e (ψ g) ∈ K) (he : ∀ g, ψ (e g) = g) {m : MonoidAlgebra Λ 𝒢} (hm : m ∈ (Level.triv Λ K).hecke)
    {y : Y} (hy : y ∈ fx π (K.comap e)) : π.asAlgebraHom (img ψ φ m) y ∈ fx π (K.comap e) := by
  intro k hk
  have hx : MonoidAlgebra.single (e k) (1 : Λ) - MonoidAlgebra.single 1 ((Level.triv Λ K).χ ⟨e k, hk⟩).val ∈
      (Level.triv Λ K).ideal := Ideal.subset_span ⟨⟨e k, hk⟩, rfl⟩
  have h2 := kill K e ψ φ π hK (hm _ hx) hy
  rw [HeckeProjectionAwayFactor.triv_chi, map_mul, map_sub, img_single, img_single, he, map_one, map_one, map_mul, Module.End.mul_apply,
    map_sub, LinearMap.sub_apply, Representation.asAlgebraHom_single, Representation.asAlgebraHom_single, one_smul,
    one_smul, map_one, sub_eq_zero] at h2
  exact h2
theorem comm (K : Subgroup 𝒢) (e : G →* 𝒢) (ψ : 𝒢 →* G) (φ : Λ →+* ℂ) (π : Representation ℂ G Y)
    (hK : ∀ g ∈ K, e (ψ g) ∈ K) {m m' : MonoidAlgebra Λ 𝒢} (h : m * m' - m' * m ∈ (Level.triv Λ K).ideal)
    {y : Y} (hy : y ∈ fx π (K.comap e)) : π.asAlgebraHom (img ψ φ m) (π.asAlgebraHom (img ψ φ m') y) =
      π.asAlgebraHom (img ψ φ m') (π.asAlgebraHom (img ψ φ m) y) := by
  have h2 := kill K e ψ φ π hK h hy
  rw [map_sub, map_mul, map_mul, map_sub, LinearMap.sub_apply, sub_eq_zero, map_mul, map_mul] at h2
  exact h2
theorem hecke_of {L : Level Λ 𝒢} {t m : MonoidAlgebra Λ 𝒢} (ht : t ∈ L.hecke) (h : t - m ∈ L.ideal) : m ∈ L.hecke := by
  show ∀ x ∈ L.ideal, x * m ∈ L.ideal
  intro x hx
  have : x * m = x * t - x * (t - m) := by noncomm_ring
  rw [this]
  exact L.ideal.sub_mem (ht x hx) (L.ideal.mul_mem_left x h)
theorem prod_of {L : Level Λ 𝒢} {T : Type} [CommRing T] [Algebra Λ T] (a : L.Act T) {s s' : T} {m m' : MonoidAlgebra Λ 𝒢}
    (h : a.op s - m ∈ L.ideal) (h' : a.op s' - m' ∈ L.ideal) : a.op (s * s') - m * m' ∈ L.ideal := by
  have e1 : a.op (s * s') - m * m' = (a.op (s * s') - a.op s * a.op s') + ((a.op s - m) * a.op s' + m * (a.op s' - m')) := by
    noncomm_ring
  rw [e1]
  exact L.ideal.add_mem (a.mul s s') (L.ideal.add_mem (a.mem s' _ h) (L.ideal.mul_mem_left m h'))
theorem comm_of {L : Level Λ 𝒢} {T : Type} [CommRing T] [Algebra Λ T] (a : L.Act T) {s s' : T} {m m' : MonoidAlgebra Λ 𝒢}
    (h : a.op s - m ∈ L.ideal) (h' : a.op s' - m' ∈ L.ideal) : m * m' - m' * m ∈ L.ideal := by
  have e1 : m * m' - m' * m = (a.op (s' * s) - m' * m) - (a.op (s * s') - m * m') := by rw [mul_comm s' s]; noncomm_ring
  rw [e1]
  exact L.ideal.sub_mem (prod_of a h' h) (prod_of a h h')
end MonoidAlgebraImageCommute
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ModelPolynomialCalculus
variable {Λ 𝒢 G Y : Type} [CommRing Λ] [Group 𝒢] [Group G] [AddCommGroup Y] [Module ℂ Y]
theorem monoidAlgebra_mapDomain_hom_mul (e : G →* 𝒢) (u v : MonoidAlgebra Λ G) :
    MonoidAlgebra.mapDomain e (u * v) = MonoidAlgebra.mapDomain e u * MonoidAlgebra.mapDomain e v := by
  simpa using map_mul (MonoidAlgebra.mapDomainAlgHom Λ Λ e) u v
theorem monoidAlgebra_mapDomain_hom_add (e : G →* 𝒢) (u v : MonoidAlgebra Λ G) :
    MonoidAlgebra.mapDomain e (u + v) = MonoidAlgebra.mapDomain e u + MonoidAlgebra.mapDomain e v := by
  simpa using map_add (MonoidAlgebra.mapDomainAlgHom Λ Λ e) u v
theorem poly {L : Level Λ 𝒢} {T : Type} [CommRing T] [Algebra Λ T] (a : L.Act T) (e : G →* 𝒢) (φ : Λ →+* ℂ)
    (π : Representation ℂ G Y) (V : Submodule ℂ Y) {X : Type} (s : X → T) (z : X → MonoidAlgebra Λ G)
    (Θ : MvPolynomial X Λ →+* Module.End ℂ V)
    (h : ∀ x, a.op (s x) - MonoidAlgebra.mapDomain e (z x) ∈ L.ideal)
    (hX : ∀ x (y : V), π.asAlgebraHom (MonoidAlgebra.mapRingHom G φ (z x)) y = (Θ (MvPolynomial.X x) y : Y))
    (hC : ∀ c (y : V), (Θ (MvPolynomial.C c) y : Y) = φ c • (y : Y)) (R : MvPolynomial X Λ) :
    ∃ z' : MonoidAlgebra Λ G, a.op (MvPolynomial.aeval s R) - MonoidAlgebra.mapDomain e z' ∈ L.ideal ∧
      ∀ y : V, π.asAlgebraHom (MonoidAlgebra.mapRingHom G φ z') y = (Θ R y : Y) := by
  induction R using MvPolynomial.induction_on with
  | C c =>
    refine ⟨MonoidAlgebra.single 1 c, ?_, fun y => ?_⟩
    · rw [MvPolynomial.aeval_C, MonoidAlgebra.mapDomain_single, map_one]
      simpa [MonoidAlgebra.coe_algebraMap] using a.alg c
    · rw [hC, MonoidAlgebra.mapRingHom_single, Representation.asAlgebraHom_single, map_one, LinearMap.smul_apply,
        Module.End.one_apply]
  | add R1 R2 h1 h2 =>
    obtain ⟨z1, a1, b1⟩ := h1
    obtain ⟨z2, a2, b2⟩ := h2
    refine ⟨z1 + z2, ?_, fun y => ?_⟩
    · rw [map_add, monoidAlgebra_mapDomain_hom_add]
      have e1 : a.op (MvPolynomial.aeval s R1 + MvPolynomial.aeval s R2) -
          (MonoidAlgebra.mapDomain e z1 + MonoidAlgebra.mapDomain e z2) =
          (a.op (MvPolynomial.aeval s R1 + MvPolynomial.aeval s R2) - (a.op (MvPolynomial.aeval s R1) +
            a.op (MvPolynomial.aeval s R2))) + (a.op (MvPolynomial.aeval s R1) - MonoidAlgebra.mapDomain e z1) +
          (a.op (MvPolynomial.aeval s R2) - MonoidAlgebra.mapDomain e z2) := by abel
      rw [e1]
      exact L.ideal.add_mem (L.ideal.add_mem (a.add _ _) a1) a2
    · rw [map_add, map_add, LinearMap.add_apply, b1, b2, map_add, LinearMap.add_apply, Submodule.coe_add]
  | mul_X R1 x h1 =>
    obtain ⟨z1, a1, b1⟩ := h1
    refine ⟨z1 * z x, ?_, fun y => ?_⟩
    · rw [map_mul, MvPolynomial.aeval_X, monoidAlgebra_mapDomain_hom_mul]
      exact MonoidAlgebraImageCommute.prod_of a a1 (h x)
    · rw [map_mul, map_mul, Module.End.mul_apply, hX x y, b1, map_mul, Module.End.mul_apply]
end ModelPolynomialCalculus
end AutomorphicCohomology
end
end
