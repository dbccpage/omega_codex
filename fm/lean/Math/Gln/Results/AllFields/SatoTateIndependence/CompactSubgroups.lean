import Gln.Results.AllFields.SatoTateIndependence.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ConjugacyClassBijection
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ComponentConjugations
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ImageClosureProjections

set_option autoImplicit false

noncomputable section

open Filter Function
open GeneralLinearForms.Unique (Cpt tr isCh_tr_rep incl componentMapKernel Alike Same Over Inside Cheb)

namespace SectionsAndComplements.Close.Gr.Two.AgreeP
open MainClauses.ArithmeticGeometry
open Lift (U)
open Name (IsComponents)

variable {H : Cpt} {I : Type} {n : I → ℕ} (p : ∀ i, H →ₜ* U (n i))

theorem faithful [Fintype I] (inj : Injective fun h i => p i h) : ∃ (N : ℕ) (J : H →ₜ* U N), Injective J := by
  have (s : Finset I) : ∃ (N : ℕ) (J : H →ₜ* U N), ∀ h, J h = 1 → ∀ i ∈ s, p i h = 1 := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 1, fun _ _ _ m => absurd m (Finset.notMem_empty _)⟩
    | insert a s _ ih =>
      obtain ⟨N, J, hJ⟩ := ih
      obtain ⟨t, -, ht⟩ := Name.Fibre.exists_sum (n a) N
      refine ⟨_, t.comp ((p a).prod J), fun h e i m => ?_⟩
      have o := Prod.ext_iff.1 (ht (p a h, J h) e)
      rcases Finset.mem_insert.1 m with rfl | m
      exacts [o.1, hJ h o.2 i m]
  obtain ⟨N, J, hJ⟩ := this Finset.univ
  exact ⟨N, J, (injective_iff_map_eq_one J).2 fun h e => inj (funext fun i => (hJ h e i (Finset.mem_univ i)).trans (map_one _).symm)⟩

theorem blocks (bij : Bijective fun h i => p i h) (G G' : Cpt) (a : G →ₜ* H) (a' : G' →ₜ* H) (C : Subgroup (G × G'))
    (h : ∀ w ∈ C, ∀ i, tr (p i) (a w.1) = tr (p i) (a' w.2)) : ∃ c : H, ∀ w ∈ C, a' w.2 = c * a w.1 * c⁻¹ := by
  choose B hB using fun i => Name.Align.conj_on G G' ((p i).comp a) ((p i).comp a') C {w | tr ((p i).comp a) w.1 = tr ((p i).comp a') w.2}
    (isClosed_eq ((isCh_tr_rep _).continuous.comp continuous_fst) ((isCh_tr_rep _).continuous.comp continuous_snd)) (fun w m => h w m i) fun _ m => m
  obtain ⟨c, hc⟩ := bij.2 B
  refine ⟨c, fun w m => bij.1 (funext fun i => ?_)⟩
  show p i _ = p i _
  rw [map_mul, map_mul, map_inv, show p i c = B i from congrFun hc i]
  exact hB i w m

theorem rel_map {ι G G' K K' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] [Group K] [TopologicalSpace K] [Group K'] [TopologicalSpace K']
    (j : G →ₜ* K) (j' : G' →ₜ* K') {F : ι → G → Prop} {F' : ι → G' → Prop} {E : ι → K → Prop} {E' : ι → K' → Prop} (s : ∀ v a, F v a → E v (j a)) (s' : ∀ v a, F' v a → E' v (j' a))
    {g : G} {g' : G'} (h : GeneralLinearForms.Unique.Rel F F' g g') : GeneralLinearForms.Unique.Rel E E' (j g) (j' g') := by
  rintro f f' ⟨d, t, rfl⟩ ⟨d', t', rfl⟩ ft k
  rw [← map_pow, ← map_pow]
  refine h (tr (t.comp j)) (tr (t'.comp j')) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (Filter.Eventually.mono ft fun v hv a a' ha ha' m => ?_) k
  have := hv (j a) (j' a') (s v a ha) (s' v a' ha') m
  rw [← map_pow, ← map_pow] at this
  exact this

theorem keeps {ι G : Type} {S : G → H → Prop} {F : ι → G → Prop} {F' : ι → H → Prop} (k : GeneralLinearForms.Unique.Keeps F F' S) {d : ℕ} (π : H →ₜ* U d) (i : Injective π) :
    ∀ᶠ v in cofinite, ∀ u u' b, F v u → F' v u' → S u b → IsConj u' b := by
  have := GeneralLinearForms.Unique.QuotP.lie π
  refine (k (H ⧸ componentMapKernel π) ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩).mono fun v hv u u' b f f' s => ?_
  obtain ⟨z, e⟩ := hv u u' b f f' s
  have m : b⁻¹ * (z * u' * z⁻¹) ∈ componentMapKernel π := QuotientGroup.eq.1 e
  have o : b⁻¹ * (z * u' * z⁻¹) = 1 := i (m.trans (map_one π).symm)
  exact isConj_iff.2 ⟨z, (inv_mul_eq_one.1 o).symm⟩

theorem classes {ι : Type} {K K' : Subgroup H} [CompactSpace K] [CompactSpace K'] {F : ι → K → Prop} {F' : ι → K' → Prop} (h : Alike F F') {N : ℕ} (J : H →ₜ* U N) (inj : Injective J) :
    ∃ e : ConjClasses K ≃ ConjClasses K', KeepsLaws e ∧ (∀ a b, e (.mk a) = .mk b ↔ GeneralLinearForms.Unique.Rel F F' a b) ∧ IsClosed {w : K × K' | e (.mk w.1) = .mk w.2} ∧
      ∀ᶠ v in cofinite, ∀ u u', F v u → F' v u' → e (.mk u) = .mk u' := by
  obtain ⟨m, k⟩ := GeneralLinearForms.Unique.t_match ι (Cpt.mk K) (Cpt.mk K') F F' h
  have c := GeneralLinearForms.Unique.t_classes (Cpt.mk K) (Cpt.mk K') _ m
  obtain ⟨e, he⟩ := Name.Classes.exists_equiv (G := K) (G' := K') m.1 m.2 c.classes
  refine ⟨e, fun f => ?_, he, ?_, ?_⟩
  · have w (a : K) (b : K') (r : GeneralLinearForms.Unique.Rel F F' a b) : f (e (.mk a)) = f (.mk b) := congrArg f ((he a b).2 r)
    have c₁ : (Continuous fun b : K' => f (.mk b)) → Continuous fun a : K => f (e (.mk a)) := Name.Classes.cont (G := K) (G' := K') m.1.total c.closed w
    refine ⟨⟨Name.Classes.cont (G := K') (G' := K) m.2.total (c.closed.preimage continuous_swap) fun b a r => (w a b r).symm, c₁⟩,
      ⟨Name.Classes.char (G := K) (G' := K') m.1 m.2.total w, Name.Classes.char (G := K') (G' := K) m.2 m.1.total fun b a r => (w a b r).symm⟩, ?_⟩
    intro _ _ ν _ _ _ _ μ _ _ j
    exact GeneralLinearForms.Unique.Classes.haar (G := K) (G' := K') c ν μ _ _ (c₁ j) j w
  · simp only [he]
    exact c.closed
  · refine (keeps (G := K) (H := Cpt.mk K') k (J.comp (incl K')) (inj.comp Subtype.val_injective)).mono fun v hv u u' f f' => ?_
    obtain ⟨b, r⟩ := m.1.total u
    exact ((he _ b).2 r).trans (ConjClasses.mk_eq_mk_iff_isConj.2 (hv u u' b f f' r).symm)

theorem components {G Γ : Cpt} {Δ : Type} [Group Δ] [Finite Δ] {γ : G →ₜ* Γ} (ov : Over γ) {K : Subgroup H} (j : G →ₜ* K) (q : K →* Δ) (sq : Surjective q)
    (ker : ∀ a, q a = 1 ↔ a ∈ j '' (componentMapKernel γ : Set G)) : IsComponents q := by
  refine ⟨sq, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (ov.2.image j j.continuous.continuousOn).isPreconnected.subset_connectedComponent ((ker 1).1 (map_one q)) ((ker a).1 h)
  · have cl : IsClosed (q.ker : Set K) := by
      rw [show (q.ker : Set K) = j '' (componentMapKernel γ : Set G) from Set.ext ker]
      exact ((isClosed_singleton.preimage γ.continuous : IsClosed (γ ⁻¹' {1})).isCompact.image j.continuous).isClosed
    exact Name.Align.comp_le q cl h

end SectionsAndComplements.Close.Gr.Two.AgreeP
