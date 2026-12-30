import Gln.Reciprocity.FontaineMazur.Local.Towers.Measures
import Gln.Reciprocity.FontaineMazur.Local.Towers.Frobenius

noncomputable section

open MeasureTheory Set
open scoped Matrix

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} {V : FontaineMazurTheory.Places Λ} {emb : Ω →+* AlgebraicClosure ℚ}

variable (G V emb) in
def HasLevelCurves : Prop := ∀ N : Level Ω, ∃ Q, G.HasCurve (V.field (emb.comp (algebraMap N.Fixed Ω))).galois.toPlaces Q

section

variable (h : HasLevelCurves G V emb) (gal : K →* Gal(Ω/ℚ)) (cont : Continuous gal) (onto : Function.Surjective gal) (N : Level Ω)

@[reducible] def HasLevelCurves.cover : LieCover K G V.primes :=
  ⟨Gal(N.Fixed/ℚ), galoisLaw N.Fixed, N.res.comp gal, N.continuous_res.comp cont, N.res_surjective.comp onto, _, _, (h N).choose_spec⟩

theorem HasLevelCurves.fits {L : Lifting V.primes} {s : L.Place → K} (hs : L.IsFrobeniusMap emb (gal ∘ s)) :
    (h.cover gal cont onto N).Fits L s := fun good f _ => hs.chart_eq N.Fixed good.1 good.2 f

end

variable (K G V emb) in
structure TowerData where
  curves : HasLevelCurves G V emb
  gal : K →* Gal(Ω/ℚ)
  continuous_gal : Continuous gal
  surjective_gal : Function.Surjective gal
  rank : ℕ
  rep : K →* Matrix (Fin rank) (Fin rank) ℝ
  rep_inv : ∀ k, rep k⁻¹ = (rep k)ᵀ
  continuous_rep : Continuous rep
  faithful : ∀ {k}, gal k = 1 → rep k = 1 → k = 1
  bad : Finset ℕ
  joint : Level Ω → LieCover K G V.primes
  joint_bad : ∀ N, (joint N).law.bad ⊆ bad ∪ Primes.ramified N.Fixed
  joint_ker : ∀ N k, (joint N).π k = 1 ↔ gal k ∈ N ∧ rep k = 1

namespace TowerData

variable (D : TowerData K G V emb) {L : Lifting V.primes} {s : L.Place → K}

def cover : Level Ω ⊕ Level Ω → LieCover K G V.primes :=
  Sum.elim (D.curves.cover D.gal D.continuous_gal D.surjective_gal) D.joint

theorem isCofinal : LieCover.IsCofinal D.cover where
  nonempty := ⟨.inl default⟩
  directed i j := by
    have ex i : ∃ N : Level Ω, ∀ M ≤ N, (D.joint M).π.ker ≤ (D.cover i).π.ker := by
      rcases i with N | N
      · exact ⟨N, fun M le k m => N.res_eq_one.2 (le ((D.joint_ker M k).1 m).1)⟩
      · exact ⟨N, fun M le k m => (D.joint_ker N k).2 (((D.joint_ker M k).1 m).imp_left (le ·))⟩
    obtain ⟨N, a⟩ := ex i
    obtain ⟨M, b⟩ := ex j
    exact ⟨.inr (N ⊓ M), a _ inf_le_left, b _ inf_le_right⟩
  separates k h := D.faithful (Level.eq_one_of_forall_mem fun N => ((D.joint_ker N k).1 (h (.inr N))).1)
    ((D.joint_ker default k).1 (h (.inr default))).2

structure IsSheet (L : Lifting V.primes) (s : L.Place → K) : Prop where
  measurable : Measurable s
  isFrobenius : ∀ v, (L.prime v).Prime → Primes.IsFrobenius (L.prime v) (D.gal (s v))
  galois : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω] {p : ℕ}, p.Prime → p ∉ Primes.ramified F →
    ∀ f : Gal(F/ℚ) → ℝ, ∑ g, f g • (V.field (emb.comp (algebraMap F Ω))).galois p g =
      L.chart ({v | L.prime v = p}.indicator fun v => f (AlgEquiv.restrictNormalHom F (D.gal (s v))))
  joint : ∀ N, (D.joint N).Fits L s

variable {D} (h : D.IsSheet L s)

include h in
theorem IsSheet.fits : ∀ i, (D.cover i).Fits L s
  | .inl N => fun good f _ => h.galois N.Fixed good.1 good.2 f
  | .inr N => h.joint N

@[reducible] def IsSheet.tower {M : L.Measures K} (m : ∀ i, (D.cover i).Measured M) : Tower K Ω G :=
  { D with
    toSites := L.sites h.measurable M
    isFrobenius := h.isFrobenius
    galoisCover N := ⟨_, _, LieCover.Fits.isCover (h.fits (.inl N)) h.measurable (m (.inl N))⟩
    jointCover N := ⟨_, _, _, _, _, _, _, LieCover.Fits.isCover (h.joint N) h.measurable (m (.inr N)), D.joint_bad N, D.joint_ker N⟩
    one_le_kernel hp hj := .of_forall (M.one_le hp hj)
    solid := L.solid
    places := V
    emb := emb
    places_primes := rfl
    depth_eq F _ _ _ _ p hp good g := by
      classical
      have := h.galois F hp good fun k => if k = g then 1 else 0
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      rw [this]
      exact congrArg L.chart (funext fun v => by simp [indicator_apply, ite_and]) }

end TowerData

theorem HasLevelCurves.exists_tower [G.SplitPlaces] (h : HasLevelCurves G V emb) :
    ∃ (K : Type) (_ : Group K) (_ : TowerGroup K) (T : Tower K Ω G), T.rank = 0 ∧ T.bad = ∅ ∧ T.places = V ∧ T.emb = emb := by
  borelize Gal(Ω/ℚ)
  obtain ⟨K, _, _, ⟨e⟩⟩ : ∃ (K : Type) (_ : Group K) (_ : TowerGroup K), Nonempty (K ≃ₜ* Gal(Ω/ℚ)) :=
    ⟨Gal(Ω/ℚ), _, .ofCompact _, ⟨.refl _⟩⟩
  let D : TowerData K G V emb :=
    { curves := h, gal := e.toMonoidHom, continuous_gal := e.continuous, surjective_gal := e.surjective
      rank := 0, rep := 1, rep_inv _ := Subsingleton.elim .., continuous_rep := continuous_const
      faithful k _ := e.map_eq_one_iff.1 k, bad := ∅
      joint := h.cover e.toMonoidHom e.continuous e.surjective
      joint_bad _ := Finset.subset_union_right
      joint_ker N _ := N.res_eq_one.trans (and_iff_left rfl).symm }
  have sheet (L : Lifting V.primes) : ∃ s, D.IsSheet L s := by
    obtain ⟨s, meas, fr⟩ := L.exists_isFrobeniusMap emb
    have : L.IsFrobeniusMap emb (D.gal ∘ e.symm ∘ s) := by convert fr; exact funext fun _ => e.apply_symm_apply _
    exact ⟨_, e.symm.continuous.measurable.comp meas, this.isFrobenius, fun F _ _ _ _ _ => this.chart_eq F,
      fun N => h.fits _ e.continuous e.surjective N this⟩
  obtain ⟨d, measures⟩ := D.isCofinal.exists_measures (sheet (Lifting.exists_mem _ 0).choose).choose_spec.fits
  obtain ⟨L, mem⟩ := Lifting.exists_mem V.primes d
  obtain ⟨M, m⟩ := measures L mem
  exact ⟨K, _, _, (sheet L).choose_spec.tower m, rfl, rfl, rfl, rfl⟩

end FontaineMazurTheory.Local
