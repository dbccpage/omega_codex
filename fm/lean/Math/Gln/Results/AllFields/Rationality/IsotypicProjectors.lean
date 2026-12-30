import Gln.Reciprocity.LocalLanglands.Conjugates.FinitePart
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.CharactersMatchingElements
import Gln.Reciprocity.LocalLanglands.Conjugates.FixedLine
import Gln.Reciprocity.LocalLanglands.Conjugates.FixedLinearForms
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.CuspidalSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (FiniteAdelicGLAwayFrom)
open AdelicSymplecticBasics (Pl)
open LocalLanglandsTheory.ConjugatesUnderAutComplex LocalLanglandsTheory.ConjugatesUnderAutComplex.FinPart

namespace GhProjector
section
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ G V} {σ : Rp G}

def Isotypic (τ : Representation ℂ G V) (σ : Rp G) : Prop :=
  ∀ x, x ∈ Submodule.span ℂ {z | ∃ j ∈ {j : σ.Y →ₗ[ℂ] V | ∀ g y, j (σ.π g y) = τ g (j y)}, z ∈ j.range}

theorem Isotypic.separate (h : Isotypic τ σ) (irr : SymplecticTransfer.Irred σ.π) (x : V) (x0 : x ≠ 0) :
    ∃ p : V →ₗ[ℂ] σ.Y, (∀ g y, p (τ g y) = σ.π g (p y)) ∧ p x ≠ 0 :=
  AutomorphicRepresentationsGL.Loc.exists_back (fun g => τ g) (fun g => σ.π g) irr.2 _ (fun _ h => h) h x0

theorem Isotypic.projector (h : Isotypic τ σ) (irr : SymplecticTransfer.Irred σ.π) (schur : ∀ T : Module.End ℂ σ.Y, (∀ g, T * σ.π g = σ.π g * T) → ∃ c : ℂ, T = c • 1)
    {y : σ.Y} {l : σ.Y →ₗ[ℂ] ℂ} (one : l y = 1) : ∃ P : V →ₗ[ℂ] V, (∀ T : V →ₗ[ℂ] V, (∀ g x, T (τ g x) = τ g (T x)) → ∀ x, T (P x) = P (T x)) ∧
      (∀ g x, P (τ g (P x)) = l (σ.π g y) • P x) ∧ ∀ x ≠ 0, ∃ g, P (τ g x) ≠ 0 := by
  have ext {a b : V} (e : ∀ p : V →ₗ[ℂ] σ.Y, (∀ g y, p (τ g y) = σ.π g (p y)) → p a = p b) : a = b := sub_eq_zero.1 (by_contra fun c => by
    obtain ⟨p, p1, p2⟩ := h.separate irr _ c
    exact p2 (by rw [map_sub, e p p1, sub_self]))
  have ex (x : V) : ∃ w, ∀ p : V →ₗ[ℂ] σ.Y, (∀ g y, p (τ g y) = σ.π g (p y)) → p w = l (p x) • y := by
    have hx := h x
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, m, rfl⟩ := hx
      refine ⟨l m • j y, fun p hp => ?_⟩
      obtain ⟨c, hc⟩ := schur (p ∘ₗ j) fun g => LinearMap.ext fun z => (congrArg p (hj g z)).trans (hp g _)
      have e z : p (j z) = c • z := LinearMap.congr_fun hc z
      simp [e, smul_smul, mul_comm]
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨w, hw⟩ := hb
      exact ⟨u + w, fun p hp => by simp [hu p hp, hw p hp, add_smul]⟩
    | smul c a _ ha =>
      obtain ⟨u, hu⟩ := ha
      exact ⟨c • u, fun p hp => by simp [hu p hp, smul_smul]⟩
  choose P hP using ex
  refine ⟨⟨⟨P, fun a b => ext fun p hp => by simp [hP _ p hp, add_smul]⟩, fun c a => ext fun p hp => by simp [hP _ p hp, smul_smul]⟩,
    fun T hT x => ext fun p hp => ?_, fun g x => ext fun p hp => ?_, fun x x0 => ?_⟩
  · exact (hP x (p ∘ₗ T) fun g z => (congrArg p (hT g z)).trans (hp g _)).trans (hP _ p hp).symm
  · change p (P (τ g (P x))) = p (_ • P x)
    simp [hP _ p hp, hp, smul_smul, mul_comm]
  · obtain ⟨p, p1, p2⟩ := h.separate irr x x0
    by_contra! c
    refine p2 (eq_of_coeff irr one fun g => ?_)
    have := congrArg l ((hP _ p p1).symm.trans (congrArg p (c g)))
    simpa [one, p1] using this
end

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {σ : ∀ v : Pl F, Rp (GLv (Fin n) v)} {ρ : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ n)}

theorem commute {v : Pl F} {a : FiniteAdelicGLAwayFrom (K := F) ∅ n} (ha : pr v a = 1) (g) (y : ρ.Y) : ρ.π a (ρ.π (em v g) y) = ρ.π (em v g) (ρ.π a y) := by
  rw [← Module.End.mul_apply, ← map_mul, ← comm ha, map_mul, Module.End.mul_apply]

theorem isotypic (h : ρ.Good ∧ ∀ v, ∃ j : (σ v).Y →ₗ[ℂ] ρ.Y, j ≠ 0 ∧ ∀ g y, j ((σ v).π g y) = ρ.π (em v g) (j y)) (v : Pl F) : Isotypic (ρ.π.comp (em v)) (σ v) := by
  obtain ⟨j, j0, hj⟩ := h.2 v
  refine fun x => ((h.1.2.2 _ fun g z hz => (Submodule.span_le (p := Submodule.comap (ρ.π g) _)).2 ?_ hz).resolve_left fun e => j0 ?_).ge Submodule.mem_top
  · rintro _ ⟨i, hi, m, rfl⟩
    obtain ⟨a, e, a1, -⟩ := split v g
    refine Submodule.subset_span ⟨ρ.π a ∘ₗ i, fun k z => (congrArg (ρ.π a) (hi k z)).trans (commute a1 k _), (σ v).π (pr v g) m, ?_⟩
    refine ((congrArg (ρ.π a) (hi _ m)).trans (commute a1 _ _)).trans ?_
    conv_rhs => rw [e, map_mul]
    rfl
  · exact LinearMap.ext fun m => Submodule.span_eq_bot.1 e _ ⟨j, hj, m, rfl⟩

theorem line_of {v : Pl F} {π : Rp (GLv (Fin n) v)} (s : SymplecticTransfer.Smooth π.π) {y : π.Y} (ne : y ≠ 0) (fix : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), π.π k y = y)
    (line : ∀ z, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), π.π k z = z) → ∃ a : ℂ, z = a • y) : ∃ Φ, IsLine π (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) Φ := isLine_of s SymplecticTransfer.integralGLSubgroup_compact ne fix line

theorem sphericalLine {F : CharactersWithLocalConditions.Fld} [NumberField F] {v : Pl F} {π : Rp (GLv (Fin n) v)} (g : π.Good) (s : π.Sph) : ∃ Φ, IsLine π (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) Φ :=
  let ⟨y, ne, fix⟩ := s; line_of g.1 ne fix fun z => UnitaryBaseChange.UQ.sph_line π g y z ne fix

theorem closed (v : Pl F) : IsClosed ({1} : Set (GLv (Fin n) v)) := by
  convert ((LocalHarmonicAnalysis.NumberFieldFlath.isClosed_trivialAtSubgroup {v}).preimage (continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)) :) using 1
  exact Set.ext fun g => ⟨fun e => LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.2 fun w hw => (by obtain rfl := Finset.mem_singleton.1 hw; exact (AutomorphicRepresentationsGL.Loc.cp_jF_snd _ g).trans e),
    fun e => (AutomorphicRepresentationsGL.Loc.cp_jF_snd v g).symm.trans (LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 e v (Finset.mem_singleton_self v))⟩

theorem compact {K : ∀ v : Pl F, Subgroup (GLv (Fin n) v)} (le : ∀ v, K v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (cl : ∀ v, IsClosed (K v : Set (GLv (Fin n) v))) :
    IsCompact ((⨅ v, (K v).comap (pr v) : Subgroup _) : Set (FiniteAdelicGLAwayFrom (K := F) ∅ n)) :=
  ((LocalHarmonicAnalysis.NumberFieldFlath.isClosed_trivialAtSubgroup ∅).isClosedEmbedding_subtypeVal.isCompact_preimage AutomorphicRepresentationsGL.Loc.Kf_compact).of_isClosed_subset
    (by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun v => (cl v).preimage (continuous_pr₆ v)) fun g hg => AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => le v (Subgroup.mem_iInf.1 hg v)

theorem almost (s : SymplecticTransfer.Smooth ρ.π) (y : ρ.Y) : ∃ S : Finset (Pl F), ∀ g, (∀ v, pr v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → (∀ v ∈ S, pr v g = 1) → ρ.π g y = y := by
  obtain ⟨S, hS⟩ := ((compact (fun _ => le_rfl) fun v => (SymplecticTransfer.IntegralGLSubgroup v (Fin n)).isClosed_of_isOpen SymplecticTransfer.integralGLSubgroup_open).diff (s y)).elim_finite_subfamily_closed
    (fun v => pr v ⁻¹' {1}) (fun v => (closed v).preimage (continuous_pr₆ v))
    (Set.disjoint_left.2 fun g a b => a.2 (by simp [show g = 1 from projection_ext fun v => (Set.mem_iInter.1 b v).trans (map_one _).symm]))
  exact ⟨S, fun g hg d => by_contra fun c => Set.disjoint_left.1 hS ⟨Subgroup.mem_iInf.2 hg, c⟩ (Set.mem_iInter₂.2 d)⟩

theorem main (lines : ∀ v, (σ v).Sph → ∃ Φ, IsLine (σ v) (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) Φ) {y : ∀ v, (σ v).Y} {l : ∀ v, (σ v).Y →ₗ[ℂ] ℂ} (good : ∀ v, (σ v).Good) (h : ρ.Good ∧ ∀ v, ∃ j : (σ v).Y →ₗ[ℂ] ρ.Y, j ≠ 0 ∧ ∀ g y, j ((σ v).π g y) = ρ.π (em v g) (j y))
    (one : ∀ v, l v (y v) = 1) (ae : ∀ᶠ v in cofinite, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), (σ v).π k (y v) = y v ∧ ∀ z, l v ((σ v).π k z) = l v z) :
    ∃ (Y : ρ.Y) (L : ρ.Y →ₗ[ℂ] ℂ), L Y = 1 ∧ ∀ g, L (ρ.π g Y) = ∏ᶠ v, l v ((σ v).π (pr v g) (y v)) := by
  classical
  choose P P1 P2 P3 using fun v => (isotypic h v).projector (good v).2 ((LocalHarmonicAnalysis.Jac.glD v _).schur (good v).1 (good v).2) (one v)
  have PP v x : P v (P v x) = P v x := by simpa [one] using P2 v 1 x
  have Pa v a (ha : pr v a = 1) x : ρ.π a (P v x) = P v (ρ.π a x) := P1 v _ (commute ha) x
  have Pw v w (e : w ≠ v) x : P w (P v x) = P v (P w x) := P1 v _ (fun g x => (Pa w _ (pr_em_of_ne e g) x).symm) x
  obtain ⟨y₀, y0⟩ := @exists_ne _ h.1.2.1 0
  obtain ⟨S₀, hS₀⟩ := almost h.1.1 y₀
  obtain ⟨S, sub, sph⟩ : ∃ S : Finset (Pl F), S₀ ⊆ S ∧ ∀ v ∉ S, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), (σ v).π k (y v) = y v ∧ ∀ z, l v ((σ v).π k z) = l v z :=
    ⟨S₀ ∪ (eventually_cofinite.1 ae).toFinset, Finset.subset_union_left, fun v hv => by_contra fun c => hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 c))⟩
  obtain ⟨K, K1, K2⟩ : ∃ K : ∀ v : Pl F, Subgroup (GLv (Fin n) v), (∀ v ∈ S, K v = ⊥) ∧ ∀ v ∉ S, K v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) :=
    ⟨fun v => if v ∈ S then ⊥ else SymplecticTransfer.IntegralGLSubgroup v (Fin n), fun v c => by simp only [c, ite_true], fun v c => by simp only [c, ite_false]⟩
  have le v : K v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := (Classical.em (v ∈ S)).elim (fun c => (K1 v c).le.trans bot_le) fun c => (K2 v c).le
  have cJ := compact le fun v => by
    by_cases c : v ∈ S
    · rw [K1 v c]; exact closed v
    · rw [K2 v c]; exact (SymplecticTransfer.IntegralGLSubgroup v (Fin n)).isClosed_of_isOpen SymplecticTransfer.integralGLSubgroup_open
  set J := ⨅ v, (K v).comap (pr v)
  have mem {g} : g ∈ J ↔ ∀ v, pr v g ∈ K v := Subgroup.mem_iInf
  have triv {g} (hg : g ∈ J) v (hv : v ∈ S) : pr v g = 1 := Subgroup.mem_bot.1 ((K1 v hv).le (mem.1 hg v))
  have eJ v k (hk : k ∈ K v) : em v k ∈ J := mem.2 fun w => by
    by_cases e : w = v
    · subst e; rwa [pr_em_self]
    · rw [pr_em_of_ne e]; exact one_mem _
  have vec (T : Finset (Pl F)) : T ⊆ S → ∃ Y ≠ 0, (∀ g ∈ J, ρ.π g Y = Y) ∧ ∀ v ∈ T, P v Y = Y := by
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨y₀, y0, fun g hg => hS₀ g (fun v => le v (mem.1 hg v)) fun v hv => triv hg v (sub hv), by simp⟩
    | insert v T hv ih =>
      intro d
      obtain ⟨Y, Y0, Y1, Y2⟩ := ih ((Finset.subset_insert _ _).trans d)
      obtain ⟨k, hk⟩ := P3 v Y Y0
      refine ⟨P v (ρ.π (em v k) Y), hk, fun g hg => ?_, Finset.forall_mem_insert ..|>.2 ⟨PP _ _, fun w hw => ?_⟩⟩
      · have := triv hg v (d (by simp))
        rw [Pa v g this, commute this, Y1 g hg]
      · have e : w ≠ v := by rintro rfl; exact hv hw
        rw [Pw v w e, ← Pa w _ (pr_em_of_ne e k), Y2 w hw]
  obtain ⟨Y, Y0, Y1, Y2⟩ := vec S subset_rfl
  have frm (T : Finset (Pl F)) : T ⊆ S → ∃ L : ρ.Y →ₗ[ℂ] ℂ, L Y = 1 ∧ (∀ g ∈ J, ∀ x, L (ρ.π g x) = L x) ∧ ∀ v ∈ T, ∀ x, L (P v x) = L x := by
    induction T using Finset.induction_on with
    | empty => exact fun _ => let ⟨L, a, b⟩ := form cJ h.1.1 Y0 Y1; ⟨L, a, b, by simp⟩
    | insert v T hv ih =>
      intro d
      obtain ⟨L, L0, L1, L2⟩ := ih ((Finset.subset_insert _ _).trans d)
      have m : v ∈ S := d (by simp)
      exact ⟨L ∘ₗ P v, (congrArg L (Y2 v m)).trans L0, fun g hg x => (congrArg L (Pa v g (triv hg v m) x).symm).trans (L1 g hg _), Finset.forall_mem_insert ..|>.2
        ⟨fun x => congrArg L (PP v x), fun w hw x => (congrArg L (Pw v w (by rintro rfl; exact hv hw) x).symm).trans (L2 w hw _)⟩⟩
  obtain ⟨L, L0, L1, L2⟩ := frm S subset_rfl
  have step v a (ha : pr v a = 1) k : L (ρ.π (em v k) (ρ.π a Y)) = l v ((σ v).π k (y v)) * L (ρ.π a Y) := by
    by_cases c : v ∈ S
    · have e : P v (ρ.π a Y) = ρ.π a Y := by rw [← Pa v a ha, Y2 v c]
      have := congrArg L (P2 v k (ρ.π a Y))
      rw [L2 v c, e, map_smul] at this
      exact this
    · obtain ⟨Φ, line⟩ := lines v ⟨y v, fun e => by simpa [e] using one v, fun k hk => (sph v c k hk).1⟩
      have sm : SymplecticTransfer.Smooth (ρ.π.comp (em v)) := fun y => (h.1.1 y).preimage (f := em v) ((continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)).subtype_mk _)
      rw [coeff SymplecticTransfer.integralGLSubgroup_compact (good v).1 line (fun x x0 => ⟨.id, fun _ _ => rfl, x0⟩) (fun k hk => (sph v c k hk).1) (fun k hk => (sph v c k hk).2), one, mul_one]
      exact coeff SymplecticTransfer.integralGLSubgroup_compact sm line ((isotypic h v).separate (good v).2)
        (fun k hk => (commute ha k Y).symm.trans (congrArg _ (Y1 _ (eJ v k ((K2 v c).ge hk))))) (fun k hk => L1 _ (eJ v k ((K2 v c).ge hk))) k
  have prod (T : Finset (Pl F)) : ∀ g, (∀ v ∉ T, pr v g ∈ K v) → L (ρ.π g Y) = ∏ v ∈ T, l v ((σ v).π (pr v g) (y v)) := by
    induction T using Finset.induction_on with
    | empty => exact fun g d => by simp [Y1 g (mem.2 fun v => d v (by simp)), L0]
    | insert v T hv ih =>
      intro g d
      obtain ⟨a, e, a1, a2⟩ := split v g
      rw [Finset.prod_insert hv, ← Finset.prod_congr rfl fun w hw => congrArg (fun k => l w ((σ w).π k (y w))) (a2 w (by rintro rfl; exact hv hw)), ← ih a fun w hw => by
        by_cases e : w = v
        · subst e; rw [a1]; exact one_mem _
        · rw [a2 w e]; exact d w (by simp [e, hw]), ← step v a a1]
      conv_lhs => rw [e, map_mul]
      rfl
  refine ⟨Y, L, L0, fun g => ?_⟩
  have f : {v | ¬(pr v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ v ∉ S)}.Finite := eventually_cofinite.1 ((AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ g.1).and S.eventually_cofinite_notMem)
  have out v (hv : v ∉ f.toFinset) : pr v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ v ∉ S := by_contra fun c => hv (f.mem_toFinset.2 c)
  rw [finprod_eq_prod_of_mulSupport_subset (s := f.toFinset) _ fun v hv => by_contra fun c => hv (by
    rw [(sph v (out v c).2 _ (out v c).1).1, one]), prod f.toFinset g fun v hv => (K2 v (out v hv).2).ge (out v hv).1]

theorem goodLocal {γ : ℂ ≃+* ℂ} {v : Pl F} {π π' : Rp (GLv (Fin n) v)} (a : AutomorphicRepresentationsGL.IsAutC γ π π') (g : π.Good) : π'.Good := DefiniteUnitaryGroup.good_aut a g
theorem goodGlobal {γ : ℂ ≃+* ℂ} {ρ' : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ n)} (a : AutomorphicRepresentationsGL.IsAutC γ ρ ρ') (g : ρ.Good) : ρ'.Good := DefiniteUnitaryGroup.good_aut a g
end GhProjector

end SectionsAndComplements.Close.RationalityOfParameters
