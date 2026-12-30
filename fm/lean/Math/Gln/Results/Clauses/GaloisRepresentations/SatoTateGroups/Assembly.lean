import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Chebotarev

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Function
open FontaineMazurTheory.SatoTate (IsMaximalCompact algebraicGroup)
open GeneralLinearForms.Unique (Cpt Alike Same St_same)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)

theorem slice {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] {G : Subgroup (A × B)} {O : Set G} (o : O ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 (1 : B), ∀ u : G, u.val.1 = 1 → u.val.2 ∈ W → u ∈ O := by
  obtain ⟨P, p, h⟩ := (mem_nhds_subtype _ _ _).1 o
  exact ⟨Prod.mk 1 ⁻¹' P, (Continuous.prodMk_right 1).continuousAt p, fun u a b => h (show u.val ∈ P from (Prod.ext a.symm rfl : (1, u.val.2) = u.val) ▸ b)⟩

theorem secondU (n : ℕ) : SecondCountableTopology (U n) :=
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  TopologicalSpace.Subtype.secondCountableTopology _

theorem subGroup {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (G : Subgroup A) : IsTopologicalGroup G := inferInstance
theorem prodGroup (A B : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] : IsTopologicalGroup (A × B) := inferInstance
theorem matGroup {n : ℕ} (K : Subgroup (GL (Fin n) ℂ)) : IsTopologicalGroup K :=
  have : ContinuousAdd ℂ := (SeminormedAddCommGroup.toIsTopologicalAddGroup (E := ℂ)).toContinuousAdd
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul (α := ℂ)
  have : IsTopologicalRing ℂ := NonUnitalSeminormedRing.toIsTopologicalRing (α := ℂ)
  have : IsTopologicalRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.topologicalRing
  have : IsTopologicalGroup (GL (Fin n) ℂ) := inferInstanceAs (IsTopologicalGroup (Matrix (Fin n) (Fin n) ℂ)ˣ)
  subGroup K
theorem alike_congr {ι G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] {x : ι → G} {y y' : ι → G'} (e : y' = y) (h : Alike (InConjClassAt x) (InConjClassAt y)) : Alike (InConjClassAt x) (InConjClassAt y') := e ▸ h

variable {D : Datum} {k : Fld} [NumberField k] {n ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : AdicGaloisHom k ℓ n} {ρ : Rep D k n} {L : IntermediateField k Qb} {q : image ρ →* Gal(L/k)}
  {c : Qb ≃ₐ[k] AlgebraicClosure k} {γ : Grp D k →ₜ* AbsGaloisGroupOf k} {K : Subgroup (GL (Fin n) ℂ)}

def down {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] (G : Subgroup (A × B)) : G →ₜ* B :=
  ⟨(MonoidHom.snd _ _).comp G.subtype, continuous_snd.comp continuous_subtype_val⟩

theorem exists_fits {G : Subgroup (K × AbsGaloisGroupOf k)} (B : IsBig σ R G) (g : IsGal c γ) {v z} (f : IsFrobenius v z) : ∃ x : K, (x, γ z) ∈ G ∧ ((ℓ : 𝓞 k) ∉ v.asIdeal → Fits σ R (γ z) x) := by
  by_cases h : (ℓ : 𝓞 k) ∈ v.asIdeal
  · exact (B.right _).imp fun x m => ⟨m, fun h' => (h' h).elim⟩
  · exact (B.fits v _ h (g.frob v _ f)).imp fun x m => ⟨m.1, fun _ => m.2⟩

omit [NumberField k] in
theorem bigGroup (G : Subgroup (K × AbsGaloisGroupOf k)) : IsTopologicalGroup G :=
  have := matGroup K
  have := prodGroup K (AbsGaloisGroupOf k)
  subGroup G

variable (gen : St_generic) (den : St_dense) (near : St_near) (big : St_big) (art : St_artin) (step : St_step) (fib : St_fibre) (sm : St_sum) (equi : SatoTateEquidistribution) (lev : St_level)
    (lim : St_limit) (ov : St_over) (cls : St_classes) (al : St_align) (same : St_same) (I : In D k) (F : IsField ρ L q) (g : IsGal c γ) (geo : IsGeometric R) (tied : Tied σ R γ ρ)
    (max : IsMaximalCompact (algebraicGroup σ.toRingHom R) K)
include gen den near art step fib sm equi lev lim ov cls al same I F g geo tied max

set_option maxHeartbeats 800000 in
theorem core {G : Subgroup (K × AbsGaloisGroupOf k)} [IsTopologicalGroup G] (B : IsBig σ R G) {z : RamanujanSelberg.Pl k → Grp D k} (fz : ∀ v, IsFrobenius v (z v)) {x : RamanujanSelberg.Pl k → K} (mem : ∀ v, (x v, γ (z v)) ∈ G)
    (fit : ∀ v, (ℓ : 𝓞 k) ∉ v.asIdeal → Fits σ R (γ (z v)) (x v)) : Same (InConjClassAt (toImage (ρ.prod γ) ∘ z)) (InConjClassAt fun v => (⟨_, mem v⟩ : G)) (down _) (down G) ∧
      ∃ (p : K →* Gal(L/k)) (e : _), Agree σ R q c p e ∧ Aligned p q e ∧ (∀ a y, e (.mk a) = .mk y ↔ GeneralLinearForms.Unique.Rel (InConjClassAt x) (InConjClassAt (toImage ρ ∘ z)) a y) ∧
        ∃ (u : K →ₜ* U n) (b : GL (Fin n) ℂ), (∀ a, (u a).val = (b * a * b⁻¹).val) ∧ SameEigenvaluesAlmostEverywhere (u ∘ x) (ρ ∘ z) := by
  obtain ⟨i1, i2, i3, generic, basis⟩ := gen k
  have := generic.td
  have := secondGL
  have := secondU
  have := F.finite
  have N := near k n ℓ σ R
  have : CompactSpace K := isCompact_iff_compactSpace.1 max.prop.2
  have := compact_image ρ
  have := compact_image (ρ.prod γ)
  have : IsTopologicalGroup K := matGroup K
  have : IsTopologicalGroup (AbsGaloisGroupOf k) := inferInstance
  have : IsTopologicalGroup (K × AbsGaloisGroupOf k) := prodGroup _ _
  have : IsTopologicalGroup (image (ρ.prod γ)) := subGroup _
  have : CompactSpace G := isCompact_iff_compactSpace.1 B.closed.isCompact
  obtain ⟨r, j', δ, cl, val, sj, up', qr, ker⟩ := fib D k n ρ L q c γ F g
  obtain rfl : δ = down _ := ContinuousMonoidHom.ext fun u => (val u).2
  let X (v : RamanujanSelberg.Pl k) : G := ⟨(x v, γ (z v)), mem v⟩
  let Y : RamanujanSelberg.Pl k → image (ρ.prod γ) := toImage (ρ.prod γ) ∘ z
  let j : G →ₜ* K := ⟨(MonoidHom.fst _ _).comp G.subtype, continuous_fst.comp continuous_subtype_val⟩
  let ε := down G
  let δ := down (image (ρ.prod γ))
  have alike : Alike (InConjClassAt X) (InConjClassAt Y) := by
    refine lim _ ⟨G⟩ ⟨image (ρ.prod γ)⟩ X Y fun O o O' o' => ?_
    obtain ⟨W, w, hW⟩ := slice o
    obtain ⟨W', w', hW'⟩ := slice o'
    obtain ⟨V, nV, oV, sV⟩ := basis _ (inter_mem w w')
    obtain ⟨m, a, R', ka, geo', eR, ph⟩ := art k n ℓ σ R geo V nV oV
    obtain ⟨K', π, max', sπ, kπ, rep⟩ := step k n ℓ σ R K max G B m a R' (by simp only [ka]; exact oV) eR
    obtain ⟨ρ', π', e', sπ', kπ'⟩ := sm D k n m ρ γ a
    have : CompactSpace K' := isCompact_iff_compactSpace.1 max'.prop.2
    have := compact_image ρ'
    have := matGroup K'
    have := subGroup (image ρ')
    refine ⟨⟨K'⟩, ⟨image ρ'⟩, π, π', sπ, sπ', fun u h => hW u (kπ u h).1 (sV ((ka _).1 (kπ u h).2)).1, fun u h => hW' u (kπ' u h).1 (sV ((ka _).1 (kπ' u h).2)).2, ?_⟩
    have e : π' ∘ Y = toImage ρ' ∘ z := funext fun v => (e' (z v)).2
    refine alike_congr e ?_
    exact lev k _ ℓ σ R' D c γ ρ' K' (π ∘ X) z ⟨I, g, geo', tied.mono fun v h w f => by rw [(e' w).1, ph, h w f], max', fz, (den k ℓ).1.mono fun v h => rep (X v) (fit v h)⟩
  obtain ⟨tw, up⟩ := ov _ ⟨G⟩ ⟨image (ρ.prod γ)⟩ ⟨AbsGaloisGroupOf k⟩ X Y ε δ alike fun v => (val (Y v)).2.symm
  replace up := up (fun h => (B.right h).elim fun a m => ⟨⟨_, m⟩, rfl⟩) up'
  refine ⟨same _ ⟨image (ρ.prod γ)⟩ ⟨G⟩ ⟨AbsGaloisGroupOf k⟩ (InConjClassAt Y) (InConjClassAt X) δ ε generic up' up alike.symm fun f h => (tw f h).mono fun v t u u' a b m => (t u' u b a m).symm, ?_⟩
  have S := same _ ⟨G⟩ ⟨image (ρ.prod γ)⟩ ⟨AbsGaloisGroupOf k⟩ (InConjClassAt X) (InConjClassAt Y) ε δ generic up up' alike tw
  have l : Level σ R c γ ρ x z := ⟨I, g, geo, tied, max, fz, (den k ℓ).1.mono fun v h => (fit v h).imp fun y m => ⟨(N.univ y).1 (m.1 _ univ_mem), m.2⟩⟩
  obtain ⟨-, -, conj, u, b, hu, tu⟩ := equi k n ℓ σ R D c γ ρ K x z l
  obtain ⟨e, laws, rel, fr⟩ := cls _ n K (image ρ) x (toImage ρ ∘ z) (lev k n ℓ σ R D c γ ρ K x z l)
  have eY : j' ∘ Y = toImage ρ ∘ z := funext fun v => Subtype.ext (val (Y v)).1
  obtain ⟨p, comp, pj, aligned⟩ := al _ ⟨G⟩ ⟨image (ρ.prod γ)⟩ ⟨AbsGaloisGroupOf k⟩ n K (image ρ) Gal(L/k) ε δ j j' X Y r q e u b S (fun a => (B.left a).elim fun h m => ⟨⟨_, m⟩, rfl⟩) sj F.components.1 qr ker hu
    (tu.mono fun v h => h.trans (congrArg _ (val (Y v)).1.symm)) (by rw [← eY] at rel; exact rel)
  refine ⟨p, e, ⟨comp, fun a s => ?_, laws, (conj.and fr).mono fun v h φ x' z' f1 f2 f3 => ?_⟩, aligned, rel, u, b, hu, tu⟩
  · rw [← (cl s).2]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨w, m⟩ := B.left a
      exact (B.mem a w).1 m _ ((cl s).1.isOpen.mem_nhds ((pj ⟨_, m⟩).symm.trans h))
    · obtain ⟨w, hw, m⟩ := N.point _ _ (cl s).1.isClosed.isCompact h
      exact (pj ⟨(a, w), (B.mem a w).2 m⟩).trans hw
  · obtain ⟨c1, c2⟩ := h.1 φ x' z' f1 f2 f3
    rw [← ConjClasses.mk_eq_mk_iff_isConj.2 c1, ← ConjClasses.mk_eq_mk_iff_isConj.2 c2]
    exact h.2

include big in
theorem agree : ∃ (p : K →* Gal(L/k)) (e : _), Agree σ R q c p e ∧ Aligned p q e := by
  obtain ⟨G, B⟩ := big k n ℓ σ R K max
  have := bigGroup G
  choose z fz using I.sums.frobenius
  choose x mem fit using fun v => exists_fits B g (fz v)
  obtain ⟨-, p, e, h, h', -⟩ := core gen den near art step fib sm equi lev lim ov cls al same I F g geo tied max B fz mem fit
  exact ⟨p, e, h, h'⟩

end MainClauses.ArithmeticGeometry.Name
