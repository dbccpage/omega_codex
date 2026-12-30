import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter MeasureTheory

noncomputable section
namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp IsAutC FiniteAdelicGLAwayFrom finitePlaceEmbeddingGL)
open AutomorphicRepresentationsGL.Loc (cp)
open AdelicSymplecticBasics (Pl)

namespace FinPart
section
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ G V}
  {K : Subgroup G} (hK : IsCompact (K : Set G)) (s : SymplecticTransfer.Smooth τ)
include hK s

theorem form {z : V} (z0 : z ≠ 0) (hz : ∀ k ∈ K, τ k z = z) : ∃ l : V →ₗ[ℂ] ℂ, l z = 1 ∧ ∀ k ∈ K, ∀ x, l (τ k x) = l x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  borelize ↥K
  obtain ⟨f, hf⟩ : ∃ f : V →ₗ[ℂ] ℂ, f z = 1 :=
    let ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ z).1 z0); ⟨(f z)⁻¹ • f, inv_mul_cancel₀ hf⟩
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have it x : Integrable (fun k : K => f (τ k⁻¹ x)) μ := by
    refine (IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun a =>
      ⟨_, (s x).preimage (f := fun k : K => a.1 * k.1⁻¹) (by fun_prop), by simp, fun k (h : τ _ x = x) => ?_⟩)).integrable_of_hasCompactSupport (.of_compactSpace _)
    conv_rhs => rw [← h, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]
  refine ⟨⟨⟨fun x => ∫ k : K, f (τ k⁻¹ x) ∂μ, fun x y => by simp [integral_add (it x) (it y)]⟩, fun c x => by simp [integral_const_mul]⟩, ?_, fun k hk x => ?_⟩
  · simp [fun k : K => hz _ (inv_mem k.2), hf]
  · exact (integral_mul_left_eq_self _ (⟨k, hk⟩ : K)).symm.trans (by simp [← Module.End.mul_apply, ← map_mul])

theorem mean (x : V) : ∃ (Q : Type) (_ : Fintype Q) (q : Q → K), (Fintype.card Q : ℂ) ≠ 0 ∧ ∀ k ∈ K, τ k (∑ c, τ (q c) x) = ∑ c, τ (q c) x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨Q, _, _, q, h⟩ := DefiniteUnitaryGroup.avg (τ.comp K.subtype) {x} fun y _ => (s y).preimage continuous_subtype_val
  exact ⟨Q, _, q, by simp, fun k hk => h x (by simp) ⟨k, hk⟩⟩

variable {σ : Rp G} {Φ : G → ℂ} (L : IsLine σ K Φ) (sep : ∀ x ≠ 0, ∃ p : V →ₗ[ℂ] σ.Y, (∀ g y, p (τ g y) = σ.π g (p y)) ∧ p x ≠ 0)
include L sep

theorem coeff {y : V} (hy : ∀ k ∈ K, τ k y = y) {l : V →ₗ[ℂ] ℂ} (hl : ∀ k ∈ K, ∀ x, l (τ k x) = l x) (g : G) : l (τ g y) = Φ g * l y := by
  obtain ⟨y₀, l₀, e, a, b, c⟩ := L
  obtain ⟨Q, _, q, q0, h⟩ := mean hK s (τ g y - Φ g • y)
  have : ∑ c, τ (q c) (τ g y - Φ g • y) = 0 := by_contra fun z => by
    obtain ⟨p, p1, p2⟩ := sep _ z
    obtain ⟨t, ht⟩ := (a (p y)).1 fun k hk => by rw [← p1, hy k hk]
    obtain ⟨u, hu⟩ := (a (p _)).1 fun k hk => (p1 _ _).symm.trans (congrArg p (h k hk))
    have := congrArg l₀ hu
    simp only [map_sum, p1, (b l₀).2 ⟨1, by simp⟩ _ (q _).2, map_sub, map_smul, ht, ← c, e] at this
    exact p2 (by rw [hu, show u = 0 by simpa [mul_comm] using this.symm, zero_smul])
  have := congrArg l this
  simp only [map_sum, hl _ (q _).2, Finset.sum_const, nsmul_eq_mul, map_zero] at this
  simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_left q0

theorem fixed (hσ : SymplecticTransfer.Irred σ.π) (U : Submodule ℂ V) (hU : ∀ g, ∀ x ∈ U, τ g x ∈ U) {x : V} (hx : x ∈ U) (x0 : x ≠ 0) :
    ∃ z ∈ U, z ≠ 0 ∧ ∀ k ∈ K, τ k z = z := by
  obtain ⟨y₀, l₀, e, a, -⟩ := L
  obtain ⟨p, p1, p2⟩ := sep x x0
  obtain ⟨u, hu, rfl⟩ : y₀ ∈ U.map p := ((hσ.2 (U.map p) (by rintro g _ ⟨y, h, rfl⟩; exact ⟨_, hU g y h, p1 g y⟩)).resolve_left
    fun z => p2 ((Submodule.eq_bot_iff _).1 z _ ⟨x, hx, rfl⟩)).ge trivial
  obtain ⟨Q, _, q, q0, h⟩ := mean hK s u
  refine ⟨_, U.sum_mem fun c _ => hU _ _ hu, fun z => q0 ?_, h⟩
  simpa [p1, (a _).2 ⟨1, (one_smul _ _).symm⟩ _ (q _).2, e] using congrArg (fun w => l₀ (p w)) z
end

theorem one {G : Type} [Group G] {σ : Rp G} {K Φ} (L : IsLine σ K Φ) {k} (hk : k ∈ K) : Φ k = 1 := by
  obtain ⟨y, l, e, a, -, c⟩ := L
  rw [c, (a y).2 ⟨1, by simp⟩ k hk, e]

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def pr (v : Pl F) : FiniteAdelicGLAwayFrom (K := F) ∅ n →* GLv (Fin n) v := (cp v).comp (Subgroup.subtype _)
def em (v : Pl F) : GLv (Fin n) v →* FiniteAdelicGLAwayFrom (K := F) ∅ n := ((MonoidHom.snd _ _).comp (finitePlaceEmbeddingGL v)).codRestrict _ fun _ => LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.2 (by simp)
theorem pr_em_self (v : Pl F) (g : GLv (Fin n) v) : pr v (em v g) = g := AutomorphicRepresentationsGL.Loc.cp_jF_snd v g
theorem pr_em_of_ne {v w : Pl F} (h : w ≠ v) (g : GLv (Fin n) v) : pr w (em v g) = 1 := AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h g
theorem projection_ext {g h : FiniteAdelicGLAwayFrom (K := F) ∅ n} (e : ∀ v, pr v g = pr v h) : g = h := Subtype.ext (AutomorphicRepresentationsGL.Loc.gl_ext e)
theorem continuous_pr₆ (v : Pl F) : Continuous (pr (n := n) v) := (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v).comp continuous_subtype_val
theorem comm {v : Pl F} {a : FiniteAdelicGLAwayFrom (K := F) ∅ n} (h : pr v a = 1) (g) : em v g * a = a * em v g := projection_ext fun w => by
  by_cases e : w = v
  · subst e; simp [h]
  · simp [pr_em_of_ne e]
theorem split (v : Pl F) (g : FiniteAdelicGLAwayFrom (K := F) ∅ n) : ∃ a, g = em v (pr v g) * a ∧ pr v a = 1 ∧ ∀ w ≠ v, pr w a = pr w g :=
  ⟨(em v (pr v g))⁻¹ * g, by simp, by simp [pr_em_self], fun w e => by simp [pr_em_of_ne e]⟩

variable {Q : Cusp F (Fin n)} {ρ : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ n)} (h : Q.IsFin ρ)
include h
theorem separate (v : Pl F) (x : ρ.Y) (x0 : x ≠ 0) : ∃ p : ρ.Y →ₗ[ℂ] (Q.loc v).Y, (∀ g y, p (ρ.π (em v g) y) = (Q.loc v).π g (p y)) ∧ p x ≠ 0 := by
  obtain ⟨g, j, j0, j1, j2⟩ := h
  obtain ⟨σ, g0, -, hs⟩ := (LocalHarmonicAnalysis.flathAll F n Q).fin v
  have e0 : j x ≠ 0 := (map_ne_zero_iff _ (AutomorphicRepresentationsGL.Loc.inj_of g.2 j0 fun g y e => by rw [j2, e]; rfl)).2 x0
  obtain ⟨_, ⟨i, i1, i2, y, rfl⟩, i0⟩ := DefiniteUnitaryGroup.ex_ne e0 (hs (j1 x))
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds F n Q v).2.2.1 σ ⟨g0, i, by rintro rfl; exact i0 rfl, fun y => (i1 y).1, i2⟩
  obtain ⟨p, p1, p2⟩ := AutomorphicRepresentationsGL.Loc.exists_back' (fun g => (AutomorphicRepresentationsGL.Loc.rtL (finitePlaceEmbeddingGL v g)).graph) (fun g y h => by simpa using h)
    σ.π g0.2.2 {j | (∀ y, j y ∈ Q.fin) ∧ ∀ g y, j (σ.π g y) = SymplecticTransfer.rt (finitePlaceEmbeddingGL v g) (j y)}
    (fun T h i m => h.2 i m) (by simp only [Set.mem_ofPred_eq, and_assoc]) (hs (j1 x)) e0
  exact ⟨e.toLinearMap ∘ₗ p ∘ₗ j, fun g y => (congrArg e (p1 g _ (hs (j1 y)) _ (j2 (em v g) y))).trans (he _ _), by simpa using p2⟩

theorem line {K : ∀ v : Pl F, Subgroup (GLv (Fin n) v)} {Φ : ∀ v : Pl F, GLv (Fin n) v → ℂ} (le : ∀ v, K v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (op : ∀ v, IsOpen (K v : Set (GLv (Fin n) v)))
    (ae : ∀ᶠ v in cofinite, K v = SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (L : ∀ v, IsLine (Q.loc v) (K v) (Φ v)) :
    IsLine ρ (⨅ v, (K v).comap (pr v)) fun g => ∏ᶠ v, Φ v (pr v g) := by
  classical
  set J := ⨅ v, (K v).comap (pr v)
  have mem {g} : g ∈ J ↔ ∀ v, pr v g ∈ K v := Subgroup.mem_iInf
  have cl v := (K v).isClosed_of_isOpen (op v)
  have cv v : IsCompact (K v : Set (GLv (Fin n) v)) := SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (cl v) (le v)
  have cJ : IsCompact (J : Set (FiniteAdelicGLAwayFrom (K := F) ∅ n)) := ((LocalHarmonicAnalysis.NumberFieldFlath.isClosed_trivialAtSubgroup ∅).isClosedEmbedding_subtypeVal.isCompact_preimage AutomorphicRepresentationsGL.Loc.Kf_compact).of_isClosed_subset
    (by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun v => (cl v).preimage (continuous_pr₆ v)) fun g hg => AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => le v (mem.1 hg v)
  have sm v : SymplecticTransfer.Smooth (ρ.π.comp (em v)) := fun y => (h.1.1 y).preimage (f := em v) ((continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)).subtype_mk _)
  have eJ v k (hk : k ∈ K v) : em v k ∈ J := mem.2 fun w => by
    by_cases e : w = v
    · subst e; rwa [pr_em_self]
    · rw [pr_em_of_ne e]; exact one_mem _
  have cm v a (ha : pr v a = 1) g y : ρ.π (em v g) (ρ.π a y) = ρ.π a (ρ.π (em v g) y) := by
    rw [← Module.End.mul_apply, ← map_mul, comm ha, map_mul, Module.End.mul_apply]
  have down (S : Finset (Pl F)) : ∀ y ≠ 0, (∀ g ∈ J, (∀ v ∈ S, pr v g = 1) → ρ.π g y = y) → ∃ y ≠ 0, ∀ g ∈ J, ρ.π g y = y := by
    induction S using Finset.induction_on with
    | empty => exact fun y y0 hy => ⟨y, y0, fun g hg => hy g hg (by simp)⟩
    | insert v S hv ih =>
      intro y y0 hy
      obtain ⟨z, z1, z0, z2⟩ := fixed (cv v) (sm v) (L v) (separate h v) (LocalCoefficients.locF_holds F n Q v).1.1.2
        ⟨⟨⟨{y | ∀ g ∈ J, (∀ w ∈ insert v S, pr w g = 1) → ρ.π g y = y}, fun a b g c d => by rw [map_add, a g c d, b g c d]⟩, fun _ _ _ => map_zero _⟩,
          fun _ _ a g c d => by rw [map_smul, a g c d]⟩ (fun k x a g c d => (cm v g (d v (by simp)) k x).symm.trans (congrArg _ (a g c d))) hy y0
      refine ih z z0 fun g hg d => ?_
      obtain ⟨a, e, a1, a2⟩ := split v g
      rw [e, map_mul, Module.End.mul_apply, z1 a ((J.mul_mem_cancel_left (eJ v _ (mem.1 hg v))).1 (e ▸ hg)) (Finset.forall_mem_insert ..|>.2
        ⟨a1, fun w hw => (a2 w (by rintro rfl; exact hv hw)).trans (d w hw)⟩)]
      exact z2 _ (mem.1 hg v)
  obtain ⟨y, y0, hy⟩ : ∃ y ≠ 0, ∀ g ∈ J, ρ.π g y = y := by
    obtain ⟨y, y0⟩ := @exists_ne _ h.1.2.1 0
    obtain ⟨S, hS⟩ := (cJ.diff (h.1.1 y)).elim_finite_subfamily_closed _ (fun v => (LocalHarmonicAnalysis.NumberFieldFlath.isClosed_trivialAtSubgroup {v}).preimage continuous_subtype_val)
      (Set.disjoint_left.2 fun g a b => a.2 (by
        simp [show g = 1 from projection_ext fun v => (LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 (Set.mem_iInter.1 b v) v (by simp)).trans (map_one _).symm]))
    exact down S y y0 fun g hg d => by_contra fun c => Set.disjoint_left.1 hS ⟨hg, c⟩ (Set.mem_iInter₂.2 fun v hv =>
      LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.2 fun w hw => Finset.mem_singleton.1 hw ▸ d v hv)
  have co (l : ρ.Y →ₗ[ℂ] ℂ) (hl : ∀ k ∈ J, ∀ x, l (ρ.π k x) = l x) g : l (ρ.π g y) = (∏ᶠ v, Φ v (pr v g)) * l y := by
    have S (S : Finset (Pl F)) : ∀ g, (∀ v ∉ S, pr v g ∈ K v) → l (ρ.π g y) = (∏ v ∈ S, Φ v (pr v g)) * l y := by
      induction S using Finset.induction_on with
      | empty => exact fun g d => by simp [hl g (mem.2 fun v => d v (by simp))]
      | insert v S hv ih =>
        intro g d
        obtain ⟨a, e, a1, a2⟩ := split v g
        rw [Finset.prod_insert hv, mul_assoc, ← Finset.prod_congr rfl fun w hw => congrArg (Φ w) (a2 w (by rintro rfl; exact hv hw)), ← ih a fun w hw => by
          by_cases e : w = v
          · subst e; rw [a1]; exact one_mem _
          · rw [a2 w e]; exact d w (by simp [e, hw]), ← coeff (cv v) (sm v) (L v) (separate h v)
          (fun k hk => (cm v a a1 k y).trans (congrArg _ (hy _ (eJ v k hk)))) fun k hk => hl _ (eJ v k hk)]
        conv_lhs => rw [e, map_mul]
        rfl
    have f : {v | pr v g ∉ K v}.Finite := eventually_cofinite.1 (((AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ g.1).and ae).mono fun v d => d.2.ge d.1)
    rw [finprod_eq_prod_of_mulSupport_subset (s := f.toFinset) _ fun v hv => by simpa using fun d => hv (one (L v) d), S f.toFinset g (by simp)]
  obtain ⟨l, l1, hl⟩ := form cJ h.1.1 y0 hy
  have un (l' : ρ.Y →ₗ[ℂ] ℂ) (hl' : ∀ k ∈ J, ∀ x, l' (ρ.π k x) = l' x) : l' = l' y • l :=
    LinearMap.ext_on_range (v := fun g => ρ.π g y) ((h.1.2.2 (.span ℂ (Set.range fun g => ρ.π g y)) fun g x hx => (Submodule.span_le (p := Submodule.comap (ρ.π g) (.span ℂ (Set.range fun g => ρ.π g y)))).2
      (Set.range_subset_iff.2 fun a => Submodule.mem_comap.2 (Submodule.subset_span ⟨g * a, by simp⟩)) hx).resolve_left fun z => y0 (Submodule.span_eq_bot.1 z y ⟨1, by simp⟩))
      fun g => by simp [co l' hl', co l hl, l1, mul_comm]
  refine ⟨y, l, l1, fun z => ⟨fun hz => ⟨l z, sub_eq_zero.1 (by_contra fun c => ?_)⟩, ?_⟩, fun l' => ⟨fun d => ⟨_, un l' d⟩, ?_⟩, fun g => by simp [co l hl, l1]⟩
  · obtain ⟨m, m1, m2⟩ := form cJ h.1.1 c fun k hk => by rw [map_sub, map_smul, hz k hk, hy k hk]
    rw [un m m2] at m1
    simp [l1] at m1
  · rintro ⟨c, rfl⟩ k hk; rw [map_smul, hy k hk]
  · rintro ⟨c, rfl⟩ k hk x; simp [hl k hk]
end FinPart

open FinPart in
theorem finitePart (hl : St_line) (hn : St_newVector) : St_finitePart := fun F _ r Q hr => by
  have good (Q : Cusp F (Fin r)) v : (Q.loc v).Good := (LocalCoefficients.locF_holds F r Q v).1.1
  have gen v : AutomorphicRepresentationsGL.Generic (Q.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV F v)) := (AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds F r Q v hr).2.1
  have (v : Pl F) : ∃ (K : Subgroup (GLv (Fin r) v)) (Φ : _), K ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin r) ∧ IsOpen (K : Set (GLv (Fin r) v)) ∧
      ((Q.loc v).Sph → K = SymplecticTransfer.IntegralGLSubgroup v (Fin r)) ∧ IsLine (Q.loc v) K Φ := by
    obtain ⟨a, b⟩ := hn (WeilDeligneTheory.ptV F v) r (Q.loc v) hr (good Q v)
    by_cases s : (Q.loc v).Sph
    · obtain ⟨Φ, L⟩ := b s
      exact ⟨_, Φ, le_rfl, SymplecticTransfer.integralGLSubgroup_open, fun _ => rfl, L⟩
    · obtain ⟨K, c, d, Φ, L⟩ := a (gen v)
      exact ⟨K, Φ, c, d, fun t => (s t).elim, L⟩
  choose K Φ le op sp L using this
  have ae := (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Q).mono sp
  have loc v := (hl _ _ _ _ (good Q v).2 (L v)).2.1
  refine ⟨gen, fun ρ h => ?_⟩
  obtain ⟨a, b, c⟩ := hl _ ρ _ _ h.1.2 (line h le op ae L)
  refine ⟨fun γ Q' ρ' h' d => (b γ ρ' h'.1.2).2 ?_, fun γ d v => (loc v γ _ (good Q v).2).2 ?_, c⟩
  · convert line h' le op ae fun v => (loc v γ _ (good Q' v).2).1 (d v) using 1
    exact funext fun g => γ.toMulEquiv.map_finprod _
  · have e g : ∏ᶠ w, Φ w (pr w (em v g)) = Φ v g := by
      rw [finprod_eq_single _ v fun w e => by rw [pr_em_of_ne e]; exact one (L w) (one_mem _), pr_em_self]
    convert L v using 1
    exact funext fun g => by simpa [e] using congrFun (a _ ((b γ ρ h.1.2).1 d)) (em v g)

end LocalLanglandsTheory.ConjugatesUnderAutComplex
