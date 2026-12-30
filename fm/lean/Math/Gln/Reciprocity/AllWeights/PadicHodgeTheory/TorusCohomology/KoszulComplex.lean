import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TorusCohomology.CoordinateCupProducts
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.KoszulComplexes

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {d q : ℕ} {S : Type} [CommRing S]

structure Splitting (N : Sm.{0} S (Fin d → ℤ_[p])) {N₀ : Type} [AddCommGroup N₀] [Module S N₀] (i : N₀ →ₗ[S] N.N) (c : S) where
  π : N.N →ₗ[S] N₀
  u : Fin d → Module.End S N.N
  π_i : ∀ x, π (i x) = x
  fix : ∀ g x, N.ρ g (i x) = i x
  π_ρ : ∀ g x, π (N.ρ g x) = π x
  comm : ∀ j l, Commute (u j) (N.D l)
  sum : ∀ x, ∑ j, N.D j (u j x) = c • (x - i (π x))

namespace Koszul

variable {N N₀ : Type} [AddCommGroup N] [Module S N] [AddCommGroup N₀] [Module S N₀]

def ext (i : N₀ →ₗ[S] N) (s : Sub d q → ℤˣ) : (Sub d q → N₀) →ₗ[S] (Finset (Fin d) → N) where
  toFun x I := if h : I.card = q then (s ⟨I, h⟩ : ℤ) • i (x ⟨I, h⟩) else 0
  map_add' x y := by
    funext I
    by_cases h : I.card = q <;> simp [h]
  map_smul' a x := by
    funext I
    by_cases h : I.card = q
    · simp only [h, dite_true, Pi.smul_apply, map_smul, RingHom.id_apply]
      exact smul_comm _ _ _
    · simp [h]

theorem ext_pos (i : N₀ →ₗ[S] N) (s : Sub d q → ℤˣ) (x : Sub d q → N₀) (J : Sub d q) :
    ext i s x J.1 = (s J : ℤ) • i (x J) := dif_pos J.2

theorem ext_neg (i : N₀ →ₗ[S] N) (s : Sub d q → ℤˣ) (x : Sub d q → N₀) {I : Finset (Fin d)} (h : I.card ≠ q) :
    ext i s x I = 0 := dif_neg h

theorem sign_sign (s : ℤˣ) (x : N) : (s : ℤ) • (s : ℤ) • x = x := by
  rw [smul_smul, Int.units_coe_mul_self, one_smul]

def cocycle {D : Fin d → Module.End S N} (h : ∀ j l, Commute (D j) (D l)) (i : N₀ →ₗ[S] N) (hi : ∀ j x, D j (i x) = 0)
    (s : Sub d q → ℤˣ) : (Sub d q → N₀) →ₗ[S] (kos D h).Z q :=
  LinearMap.codRestrict _ (show (Sub d q → N₀) →ₗ[S] (kos D h).X q from
    (ext i s).codRestrict (KX S d N q) fun x _ hI => ext_neg i s x hI) fun x => Subtype.ext (funext fun I => by
      change totalKoszulDifferential D (ext i s x) I = 0
      rw [koszulDifferential_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases e : (I.erase j).card = q
      · rw [show ext i s x (I.erase j) = _ from ext_pos i s x ⟨_, e⟩, map_zsmul, hi, smul_zero, smul_zero]
      · rw [ext_neg i s x e, map_zero, smul_zero])

theorem apply_B {D : Fin d → Module.End S N} (h : ∀ j l, Commute (D j) (D l)) (π : N →ₗ[S] N₀) (hπ : ∀ j x, π (D j x) = 0)
    (q : ℕ) (w : (kos D h).X q) (hw : w ∈ (kos D h).B q) (I : Finset (Fin d)) : π (w.1 I) = 0 := by
  cases q with
  | zero =>
    rw [show w = 0 from hw]
    exact map_zero π
  | succ q =>
    obtain ⟨y, rfl⟩ := hw
    change π (totalKoszulDifferential D y.1 I) = 0
    rw [koszulDifferential_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, hπ, smul_zero]

theorem isoUp {D : Fin d → Module.End S N} (h : ∀ j l, Commute (D j) (D l)) (i : N₀ →ₗ[S] N) (hi : ∀ j x, D j (i x) = 0)
    (s : Sub d q → ℤˣ) (π : N →ₗ[S] N₀) (hπ : ∀ j x, π (D j x) = 0) (πi : ∀ x, π (i x) = x)
    (u : Fin d → Module.End S N) (hu : ∀ j l, Commute (u j) (D l)) {c : S}
    (hs : ∀ x, ∑ j, D j (u j x) = c • (x - i (π x))) : PerfectRingCohomology.IsoUp c ((kos D h).cl q ∘ₗ cocycle h i hi s) := by
  refine ⟨fun x hx => ?_, fun a => ?_⟩
  · have hB := ((kos D h).cl_eq_zero (cocycle h i hi s x)).1 hx
    have : x = 0 := funext fun J => by
      have e : π (ext i s x J.1) = 0 := apply_B h π hπ q _ hB J.1
      rw [ext_pos, map_zsmul, πi] at e
      rw [← sign_sign (s J) (x J), e, smul_zero]
      rfl
    rw [this, smul_zero]
  · obtain ⟨w, rfl⟩ := (kos D h).cl_surj q a
    have hE : ∀ x, (∑ j, D j * u j : Module.End S N) x = c • (x - i (π x)) := fun x => by
      rw [← hs, LinearMap.sum_apply]
      rfl
    have e : ∀ j x, (∑ j, D j * u j : Module.End S N) (D j x) = D j ((∑ j, D j * u j : Module.End S N) x) := fun j x => by
      rw [hE, hE, hπ, map_zero, map_smul, map_sub, hi]
    have k := ha2_all.{0}.2.2.1 S d N D u h hu _ rfl e q ((kos D h).cl q w)
    rw [Cx.Hom.H_cl] at k
    refine ⟨fun J => c • (s J : ℤ) • π (w.1.1 J.1), ?_⟩
    have t : cocycle h i hi s (fun J => c • (s J : ℤ) • π (w.1.1 J.1)) = c • w - (kosMap h h _ e).z q w :=
      Subtype.ext (Subtype.ext (funext fun I => by
        change ext i s (fun J => c • (s J : ℤ) • π (w.1.1 J.1)) I = c • w.1.1 I - (∑ j, D j * u j : Module.End S N) (w.1.1 I)
        rw [hE, smul_sub, sub_sub_cancel]
        by_cases b : I.card = q
        · rw [show ext i s _ I = _ from ext_pos i s _ ⟨I, b⟩, map_smul, map_zsmul, smul_comm, sign_sign]
        · rw [ext_neg i s _ b, w.1.2 I b, map_zero, map_zero, smul_zero]))
    rw [LinearMap.comp_apply, t, map_sub, k, sub_zero, map_smul]

end Koszul

theorem Splitting.exists_isoUp (z : ℤ_[p] →+* S) {N : Sm.{0} S (Fin d → ℤ_[p])} {N₀ : Type} [AddCommGroup N₀] [Module S N₀]
    {i : N₀ →ₗ[S] N.N} {c : S} (s : Splitting N i c) {n : ℕ} (kill : ∀ x : N.N, (p : S) ^ n • x = 0) (q : ℕ) :
    ∃ Φ : (Sub d q → N₀) →ₗ[S] N.cont.H q, PerfectRingCohomology.IsoUp c Φ ∧ ∀ x, ∃ (φ : N.HomogeneousLocallyConstantCochains q) (h : N.cont.d q φ = 0),
      (∀ γ, φ.1 γ = ∑ J, z (kappa J.e γ) • i (x J)) ∧ Φ x = N.cont.cl q ⟨φ, h⟩ := by
  obtain ⟨κ, hκ, hb⟩ := ha2_all.{0}.2.1 S p d N
  have hb' := hb ⟨n, fun x => by rw [← Nat.cast_smul_eq_nsmul S, Nat.cast_pow, kill]⟩ q
  let e : N.cont.H q ≃ₗ[S] N.kos.H q := LinearEquiv.ofBijective (κ.H q) hb'
  choose t ht using fun J : Sub d q => kv_kappa_eq_ite (p := p) J
  have hi : ∀ j x, N.D j (i x) = 0 := fun j x => sub_eq_zero.2 (s.fix _ x)
  have hπ : ∀ j x, s.π (N.D j x) = 0 := fun j x => (map_sub s.π _ x).trans (sub_eq_zero.2 (s.π_ρ _ x))
  obtain ⟨a, b⟩ := Koszul.isoUp N.D_comm i hi t s.π hπ s.π_i s.u s.comm s.sum
  let Ψ : (Sub d q → N₀) →ₗ[S] N.kos.H q := (kos N.D N.D_comm).cl q ∘ₗ Koszul.cocycle N.D_comm i hi t
  refine ⟨e.symm.toLinearMap ∘ₗ Ψ, ⟨fun y hy => a y (e.symm.map_eq_zero_iff.1 hy), fun w => ?_⟩, fun x => ?_⟩
  · obtain ⟨y, hy⟩ := b (e w)
    refine ⟨y, e.symm_apply_eq.2 ?_⟩
    rw [map_smul]
    exact hy
  · choose φ h₁ h₂ using fun J : Sub d q => exists_cocycle z N J.e (i (x J)) (kill _) fun g => s.fix g _
    have h₃ : N.cont.d q (∑ J, φ J : N.HomogeneousLocallyConstantCochains q) = 0 :=
      (map_sum (N.cont.d q) φ _).trans (Finset.sum_eq_zero fun J _ => h₂ J)
    refine ⟨∑ J, φ J, h₃, fun γ => ?_, e.symm_apply_eq.2 ?_⟩
    · exact (map_sum ((LocallyConstant.evalₗ S γ).comp (N.HomogeneousLocallyConstantCochains q).subtype) φ _).trans (Finset.sum_congr rfl fun J _ => h₁ J γ)
    · refine congrArg (N.kos.cl q) (Subtype.ext (Subtype.ext (funext fun I => ?_)))
      let ev : N.cont.X q →ₗ[S] N.N := (LinearMap.proj I ∘ₗ (KX S d N.N q).subtype) ∘ₗ (show N.cont.X q →ₗ[S] KX S d N.N q from κ.f q)
      have h₄ : ∀ J, ev (φ J) = if I = J.1 then (t J : ℤ) • i (x J) else 0 := fun J => by
        have := ht J N.N ((LinearMap.toSpanSingleton S N.N (i (x J))).toAddMonoidHom.comp z.toAddMonoidHom) I
        refine (hκ q (φ J) I).trans ((congrArg (kv q I) (funext (h₁ J))).trans (this.trans ?_))
        simp [Units.smul_def]
      refine Eq.trans ?_ ((map_sum ev φ Finset.univ).trans (Finset.sum_congr rfl fun J _ => h₄ J)).symm
      change Koszul.ext i t x I = _
      by_cases r : I.card = q
      · rw [Finset.sum_eq_single (⟨I, r⟩ : Sub d q) (fun J _ hJ => if_neg fun g => hJ (Subtype.ext g.symm))
          (fun g => absurd (Finset.mem_univ _) g), if_pos rfl]
        exact Koszul.ext_pos i t x ⟨I, r⟩
      · rw [Koszul.ext_neg i t x r]
        exact (Finset.sum_eq_zero fun J _ => if_neg fun g : I = J.1 => r (g ▸ J.2)).symm

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
