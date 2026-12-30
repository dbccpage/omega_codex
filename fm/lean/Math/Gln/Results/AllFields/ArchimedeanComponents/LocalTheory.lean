import Gln.Results.AllFields.ArchimedeanComponents.Steps

set_option autoImplicit false

open NumberField Matrix
open scoped InnerProductSpace

namespace MainClauses.ArithmeticGeometry.Infinity
open SymplecticTransfer (URep)
open AutomorphicRepresentation (UnitaryMatrices rt HasExponentRealPart)
open LanglandsQuotient (IsGKSubmodule)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {σ σ' : URep (GL (Fin n) 𝕜)} {P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} {T : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] σ.E}

namespace Loc
theorem mem_maximalCompact_iff_mem_unitary₂ {k : GL (Fin n) 𝕜} : k ∈ UnitaryMatrices n 𝕜 ↔ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin n) := Matrix.mem_unitaryGroup_iff'.trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm

theorem stable (h : AutomorphicRepresentationsGL.IsGK P) : IsGKSubmodule P := fun f hf => ⟨fun k hk => (h f hf).2.2.1 k (mem_maximalCompact_iff_mem_unitary₂.1 hk), (h f hf).2.2.2⟩

theorem ex_ne (h : HarishChandra σ) : ∃ u ∈ finite σ, u ≠ 0 := by
  have := σ.nontriv
  obtain ⟨u, a, b⟩ := h.dense.inter_open_nonempty {0}ᶜ isOpen_compl_singleton (exists_ne 0)
  exact ⟨u, b, a⟩

theorem image (h : HarishChandra σ) {M} (t : MapFrom σ M T) (le : ↑P ⊆ M) (s : IsGKSubmodule P) : (∀ f ∈ P, T f = 0) ∨ T '' P = finite σ := by
  refine (h.irreducible (P.map T) ?_ ?_).imp (fun e f hf => e.le ⟨f, hf, rfl⟩) id
  · rintro _ ⟨f, hf, rfl⟩
    exact (t f (le hf)).1
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun k hk => ⟨_, (s f hf).1 k hk, (t f (le hf)).2.1 k hk⟩, fun X u' a => ⟨_, (s f hf).2 X, HasDerivAt.unique ((t f (le hf)).2.2 X) a⟩⟩

theorem kernel (t : MapFrom σ P T) (s : IsGKSubmodule P) : IsGKSubmodule (P ⊓ LinearMap.ker T) := fun f hf => by
  have z : T f = 0 := hf.2
  refine ⟨fun k hk => ⟨(s f hf.1).1 k hk, ((t f hf.1).2.1 k hk).trans (by rw [z, map_zero])⟩, fun X => ⟨(s f hf.1).2 X, ?_⟩⟩
  have a := (t f hf.1).2.2 X
  simp only [Acts, z, map_zero] at a
  exact a.unique (hasDerivAt_const _ _)

theorem proper (t0 : ∃ f ∈ (P : Set _), T f ≠ 0) : ((P ⊓ LinearMap.ker T : Submodule ℂ _) : Set (GL (Fin n) 𝕜 → ℂ)) ⊂ P :=
  ⟨fun _ h => h.1, fun h => t0.elim fun _ c => c.2 (h c.1).2⟩

theorem langlands (h : HarishChandra σ) (s : IsGKSubmodule P) (q : LanglandsQuotient.OneQuot (P : Set (GL (Fin n) 𝕜 → ℂ))) (r : Receives σ P) : IsLanglandsQuotient σ P := by
  obtain ⟨T, t, t0⟩ := r
  obtain ⟨R, lt, sR, big⟩ := q
  refine ⟨T, t, (image h t le_rfl s).resolve_left fun z => t0.elim fun f c => c.2 (z f c.1), fun N a b f hf => ?_⟩
  refine (image h t lt.1 sR).resolve_right (fun e => lt.2 fun x hx => ?_) f (big N a b hf)
  obtain ⟨y, hy, e⟩ := e.ge (t x hx).1
  have : x - y ∈ R := big _ (proper t0) (kernel t s) ⟨P.sub_mem hx (lt.1 hy), (map_sub T x y).trans (sub_eq_zero.2 e.symm)⟩
  simpa using R.add_mem this hy

theorem nonzero (h : HarishChandra σ) {M} (e : finite σ ⊆ T '' M) : ∃ f ∈ M, T f ≠ 0 := by
  obtain ⟨u, a, b⟩ := ex_ne h
  obtain ⟨f, hf, rfl⟩ := e a
  exact ⟨f, hf, b⟩

theorem model (h : HarishChandra σ) (g : AutomorphicRepresentationsGL.IsGK P) (s : InducedModule.Simp P) (q : IsLanglandsQuotient σ P) : IsModel σ P := by
  obtain ⟨T, t, e, -⟩ := q
  have k := kernel t (stable g)
  have z := (s.2 _ inf_le_left fun f hf => ⟨(g f hf.1).1, (g f hf.1).2.1, fun x hx => (k f hf).1 x (mem_maximalCompact_iff_mem_unitary₂.2 hx), (k f hf).2⟩).resolve_right
    fun c => (proper (nonzero h e.ge)).ne (congrArg SetLike.coe c)
  exact ⟨T, t, fun f hf => (t f hf).1, fun x hx y hy c => sub_eq_zero.1 (z.le ⟨P.sub_mem hx hy, (map_sub T x y).trans (sub_eq_zero.2 c)⟩), e.ge⟩

theorem pull {M M'} (q : LanglandsQuotient.IsQuot M' M) (r : Receives σ M) : Receives σ M' := by
  obtain ⟨A, rfl, a⟩ := q
  obtain ⟨T, t, _, ⟨f, hf, rfl⟩, c⟩ := r
  refine ⟨T ∘ₗ A, fun x hx => ?_, f, hf, c⟩
  have := t _ ⟨x, hx, rfl⟩
  refine ⟨this.1, fun k hk => (congrArg T ((a x hx).1 k hk)).trans (this.2.1 k hk), fun X => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, (a x hx).2 X]
  exact this.2.2 X

theorem push {M} (e : Equivalent σ σ') (r : Receives σ M) : Receives σ' M := by
  obtain ⟨e, he⟩ := e
  obtain ⟨T, t, f, hf, c⟩ := r
  refine ⟨e.toLinearEquiv.toLinearMap ∘ₗ T, fun x hx => ⟨?_, fun k hk => (congrArg e ((t x hx).2.1 k hk)).trans (he _ _), fun X => ?_⟩, f, hf, fun z => c (e.map_eq_zero_iff.1 z)⟩
  · have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => σ.ρ k (T x)) '' UnitaryMatrices n 𝕜)) := (t x hx).1
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => σ.ρ k (T x)) '' UnitaryMatrices n 𝕜)).map e.toLinearEquiv.toLinearMap) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨k, hk, rfl⟩, he _ _⟩
  · have := (e.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((t x hx).2.2 X)
    exact this.congr_of_eventuallyEq (.of_forall fun s => (he _ _).symm)

theorem equivalent (pos : 0 < n) (x : St_extend) (c : St_schur) (h : HarishChandra σ) (h' : HarishChandra σ') (s : IsGKSubmodule P)
    (q : IsLanglandsQuotient σ P) (q' : IsLanglandsQuotient σ' P) : Equivalent σ σ' := by
  obtain ⟨T, t, e, -⟩ := q
  obtain ⟨T', t', e', z⟩ := q'
  have z := z _ (proper (nonzero h e.ge)) (kernel t s)
  obtain ⟨r, hr⟩ := (T.domRestrict P).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (T'.domRestrict P ∘ₗ r)
  have l (f) (hf : f ∈ P) : L (T f) = T' f := by
    let y : LinearMap.range (T.domRestrict P) := ⟨T f, ⟨f, hf⟩, rfl⟩
    have a : T (r y).1 = T f := (congrArg Subtype.val (DFunLike.congr_fun hr y) :)
    refine (DFunLike.congr_fun hL y).trans (sub_eq_zero.1 ((map_sub T' _ _).symm.trans (z _ ⟨P.sub_mem (r _).2 hf, ?_⟩)))
    exact (map_sub T _ _).trans (sub_eq_zero.2 a)
  obtain ⟨S, a, b⟩ := x 𝕜 n pos σ (LocalHarmonicAnalysis.ur σ') L fun u hu => by
    obtain ⟨f, hf, rfl⟩ := e.ge hu
    refine ⟨fun k hk => ?_, fun X u' d y => ?_⟩
    · rw [← (t f hf).2.1 k hk, l _ ((s f hf).1 k hk), l f hf]
      exact (t' f hf).2.1 k hk
    · rw [HasDerivAt.unique d ((t f hf).2.2 X), l _ ((s f hf).2 X), l f hf]
      exact ((innerSL ℂ y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((t' f hf).2.2 X)
  obtain ⟨f, hf, ne⟩ := nonzero h' e'.ge
  exact (c 𝕜 n pos σ).2 σ' S a fun o => ne (by rw [← l f hf, ← b _ (t f hf).1, o]; rfl)

theorem laws (pos : 0 < n) (br : St_bridge) : Laws σ := by
  obtain ⟨fin, d, -⟩ := br 𝕜 n pos σ
  intro u hu X Y a b p q
  lift u to LocalHarmonicAnalysis.NumberFieldFlath.KFiniteVectorSpace σ using fin.le hu
  obtain rfl := (d X u a).1 p
  obtain rfl := (d Y u b).1 q
  refine ⟨fun r => (d _ u _).2 (by rw [map_add, map_smul]; rfl), fun a' b' p q => (d _ u _).2 ?_,
    fun k hk => (d _ (LocalHarmonicAnalysis.NumberFieldFlath.kV σ (mem_maximalCompact_iff_mem_unitary₂.1 hk) u) _).2 (congrArg Subtype.val (LocalHarmonicAnalysis.NumberFieldFlath.D_K σ (mem_maximalCompact_iff_mem_unitary₂.1 hk) X u))⟩
  rw [(d Y _ a').1 p, (d X _ b').1 q, LocalHarmonicAnalysis.NumberFieldFlath.lieAction_comm_bracket σ Y X u, Submodule.coe_add, add_sub_cancel_right]
end Loc

structure Steps : Prop where
  bridge : St_bridge
  module : St_module
  xi : St_xi
  trivial : St_trivial
  all : St_all
  one : St_one
  decay : St_decay
  extend : St_extend
  schur : St_schur
  regular : St_regular

variable {F : Type} [Field F] [NumberField F] {τ : F →+* ℂ} {rc : (Set (GL (Fin n) 𝕜 → ℂ) → Prop) → Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ) → Prop}
open Loc

theorem quotient (s : Steps) (pos : 0 < n) (k : Standard rc) (σ : URep (GL (Fin n) 𝕜)) (a M) (r : rc (Receives σ) a) (m : rc (· = M) a) :
    IsLanglandsQuotient σ M ∧ (HasExponentRealPart a 0 → IsModel σ M) := by
  obtain ⟨M₀, r, m₀⟩ := (k.module _ _).1 r
  obtain ⟨χ, ν, P, S, rfl, A, -, p⟩ := k.data a M m
  have h := (s.module 𝕜 n pos σ).1
  have q := langlands h (stable A.gk) (k.quotient a _ m).1 (pull ((k.quotient a _ m₀).2 _ m) r)
  exact ⟨q, fun u => model h A.gk (p u) q⟩

theorem agree (s : Steps) (pos : 0 < n) (k : Standard rc) (σ : URep (GL (Fin n) 𝕜)) (a) (r : rc (Receives σ) a) : (senses rc σ a).TFAE := by
  obtain ⟨M, rM, m⟩ := (k.module _ _).1 r
  have h := (s.module 𝕜 n pos σ).1
  have all := s.all 𝕜 n pos σ
  unfold senses
  tfae_have 1 ↔ 2 := k.bounded a M m
  tfae_have 1 → 3 := fun u => ⟨a, u, (k.module _ _).2 ⟨M, (quotient s pos k σ a M r m).2 u, m⟩⟩
  tfae_have 3 → 7 := fun ⟨b, u, i⟩ => by
    obtain ⟨N, ⟨T, t, bij⟩, mN⟩ := (k.module _ _).1 i
    obtain ⟨χ, ν, P, S, rfl, A, z, -⟩ := k.data b N mN
    exact (s.decay 𝕜 n pos σ χ ν P S A ⟨T, t, nonzero h bij.2.2⟩).2 (z.1 u)
  tfae_have 7 → 6 := fun x => all.1.1 (all.2 x)
  tfae_have 6 → 5 := fun x => by
    obtain ⟨u, -, u0⟩ := ex_ne h
    refine ⟨u, u, fun z => u0 (inner_self_eq_zero (𝕜 := ℂ).1 ?_), x u u⟩
    have : ⟪u, σ.ρ 1 u⟫_ℂ = 0 := congrFun z 1
    rwa [show σ.ρ 1 u = u from (LocalHarmonicAnalysis.ur σ).one u] at this
  tfae_have 5 → 4 := fun ⟨u, v, x, y⟩ => s.one 𝕜 n pos σ u v x y
  tfae_have 4 → 1 := fun x => by
    obtain ⟨χ, ν, P, S, rfl, A, z, -⟩ := k.data a M m
    exact z.2 ((s.decay 𝕜 n pos σ χ ν P S A rM).1 x)
  tfae_have 8 ↔ 6 := (s.regular 𝕜 n pos σ).trans all.1
  tfae_finish

theorem localTheory (s : Steps) (pos : 0 < n) (k : Standard rc) (ex : ∃ σ : URep (GL (Fin n) 𝕜), WeaklyRegular σ) : Local rc where
  xi := s.xi 𝕜 n pos
  module σ := ⟨(s.module 𝕜 n pos σ).1, laws pos s.bridge⟩
  parameter := k.parameter
  determines σ σ' a r := by
    obtain ⟨M, rM, m⟩ := (k.module _ _).1 r
    refine ⟨fun r' => ?_, fun e => (k.module _ _).2 ⟨M, push e rM, m⟩⟩
    have q := (quotient s pos k σ a M r m).1
    have q' := (quotient s pos k σ' a M r' m).1
    obtain ⟨χ, ν, P, S, rfl, A, -⟩ := k.data a M m
    exact equivalent pos s.extend s.schur (s.module 𝕜 n pos σ).1 (s.module 𝕜 n pos σ').1 (stable A.gk) q q'
  quotient := quotient s pos k
  agree := agree s pos k
  examples := ⟨ex, fun two => by
    obtain ⟨σ, h⟩ := s.trivial 𝕜 n pos two
    obtain ⟨u, -, u0⟩ := ex_ne (s.module 𝕜 n pos σ).1
    exact ⟨σ, fun w => h ⟨u, u0, (s.regular 𝕜 n pos σ).1 w u u⟩⟩⟩

end MainClauses.ArithmeticGeometry.Infinity
