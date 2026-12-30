import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.Main

namespace RamanujanBound.Variety
open CategoryTheory Filter

variable {k : Type} [Field k] {X : Variety k} {h : X.G} {D : ℕ} {x : X.Point}

namespace Duality
variable {M N : X.Mod} {ι κ : Type} {g : X.G}

theorem eventually_mapCohomology_lapply_eq_zero (c : X.H D (κ →₀ X.A)) : ∀ᶠ j in cofinite, X.mapH D (Finsupp.lapply j) c = 0 := by
  obtain ⟨_, ⟨T, rfl⟩, c, rfl⟩ := exists_fg_H c
  filter_upwards [T.eventually_all.2 fun v _ => eventually_cofinite.2 v.hasFiniteSupport] with j z
  have e : Finsupp.lapply j ∘ₗ (Submodule.span X.A (T : Set (κ →₀ X.A))).subtype = 0 := LinearMap.ext fun v =>
    Submodule.span_le (p := (Finsupp.lapply j).ker) |>.2 z v.2
  rw [mapH_mapH, e, mapH_zero, LinearMap.zero_apply]

theorem eventually_eq_zero (fin : Module.Finite k (M.deg h)) (e : h + g = 0) {f : κ → M.Functional} (hf : ∀ j, f j ∈ M.kDual.deg g)
    (H : ∀ m ∈ M.deg h, ∀ᶠ j in cofinite, (f j).lin m = 0) : ∀ᶠ j in cofinite, f j = 0 := by
  obtain ⟨T, hT⟩ := Module.Finite.iff_fg.1 fin
  filter_upwards [T.eventually_all.2 fun m hm => H m (hT ▸ Submodule.subset_span hm)] with j z
  exact Mod.Functional.ext_deg (hf j) (zero_mem _) e fun m hm => Submodule.span_le (p := (f j).lin.ker) |>.2 z (hT ▸ hm)

theorem exists_family (u : M ⟶ N) (e : h + g = 0) (f : κ → M.Functional) (hf : ∀ j, f j ∈ M.kDual.deg g)
    (ker : ∀ j, ∀ m ∈ M.deg h, u m = 0 → (f j).lin m = 0) (H : ∀ m, ∀ᶠ j in cofinite, (f j).lin m = 0) : ∃ f' : κ → N.Functional,
    (∀ j, f' j ∈ N.kDual.deg g) ∧ (∀ j, u.shifts.dual (f' j) = f j) ∧ ∀ n ∈ N.deg h, ∀ᶠ j in cofinite, (f' j).lin n = 0 := by
  let v : M.deg h →ₗ[k] N.deg h := (u.hom.restrictScalars k).restrict fun _ => u.map_mem
  obtain ⟨r, hr⟩ := v.rangeRestrict.exists_rightInverse_of_surjective v.range_rangeRestrict
  obtain ⟨r, rfl⟩ := r.exists_extend
  choose f' hf' E using fun j => Mod.exists_functional e ((f j).lin ∘ₗ (M.deg h).subtype ∘ₗ r)
  refine ⟨f', hf', fun j => Mod.Functional.ext_deg (fun d m hm => hf' j d _ (u.map_mem hm)) (hf j) e fun m hm => ?_,
    fun n hn => (H (r ⟨n, hn⟩)).mono fun j => (E j ⟨n, hn⟩).trans⟩
  refine (E j (v ⟨m, hm⟩)).trans (LinearMap.sub_mem_ker_iff.1 (ker j _ (sub_mem (r _).2 hm) (LinearMap.sub_mem_ker_iff.2 ?_)))
  exact congr(($hr (v.rangeRestrict ⟨m, hm⟩)).1.1)

theorem exists_retraction [IsNoetherianRing X.A] (M : X.Mod) [Module.Finite X.A M] (ρ : M →ₗ[X.A] x.Ring) {w : M} (hw : w ∈ M.deg g)
    (u : IsUnit (ρ w)) : ∃ c : X.Form, c.val ∉ x.ideal ∧ ∃ r : M →ₗ[X.A] X.A, r w = c.val := by
  have := Module.finitePresentation_of_finite X.A M
  obtain ⟨r, s, e⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule x.ideal.primeCompl (Algebra.linearMap X.A x.Ring) ρ
  have n : r w ∉ x.ideal := (IsLocalization.AtPrime.isUnit_to_map_iff x.Ring x.ideal _).1 <| by
    rw [show algebraMap X.A x.Ring (r w) = s.1 • ρ w from congr($e w), Algebra.smul_def]
    exact (IsLocalization.map_units _ s).mul u
  clear e
  induction r using (M.ihom X.O).induction with
  | mem d r hr => exact ⟨⟨_, _, hr g w hw⟩, n, r, rfl⟩
  | add r r' hr hr' => exact (not_and_or.1 fun m => n (add_mem m.1 m.2)).elim hr hr'

theorem lin_linearCombination (μ : X.H D (ι →₀ X.A) →ₗ[k] k) (θ : (ι →₀ X.A) →ₗ[X.A] (X.O.H D).Functional)
    (H : ∀ i z, (θ (.single i 1)).lin z = μ (X.mapH D (Finsupp.lsingle i) z)) (m : ι →₀ X.A) (z : X.H D X.A) :
    (θ m).lin z = μ (X.mapH D (.toSpanSingleton X.A _ m) z) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n hm hn => simp [LinearMap.toSpanSingleton_add, hm, hn]
  | single i a =>
    rw [show LinearMap.toSpanSingleton X.A _ (Finsupp.single i a) = a • Finsupp.lsingle i from LinearMap.ext_ring (by simp),
      ← Finsupp.smul_single_one, map_smul, Mod.Functional.lin_smul, H, mapH_smul, map_smul, LinearMap.smul_apply]

theorem mapCohomology_toSpanSingleton {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] (u : M →ₗ[X.A] N) (m : M) (y : X.H D X.A) :
    X.mapH D u (X.mapH D (.toSpanSingleton X.A M m) y) = X.mapH D (.toSpanSingleton X.A N (u m)) y := by
  rw [mapH_mapH, LinearMap.comp_toSpanSingleton]

theorem exists_functionals {e : X.G} (u : M ⟶ N) (φ : M ⟶ X.free fun _ : κ => e) {w : (X.O.H D).Functional} (hw : w ∈ (X.O.dualCohomology D).deg (-g - e))
    (H : ∀ z ∈ (M.H D).deg g, X.mapH D u.hom z = 0 → ∀ v : M →ₗ[X.A] X.A, w.lin (X.mapH D v z) = 0) : ∃ μ : κ → (N.H D).Functional,
    (∀ j, μ j ∈ (N.dualCohomology D).deg (-g)) ∧ (∀ z ∈ (N.H D).deg g, ∀ᶠ j in cofinite, (μ j).lin z = 0) ∧
      ∀ j m y, (μ j).lin (X.mapH D (.toSpanSingleton X.A N (u m)) y) = (φ m j • w).lin y := by
  have hφ (j) : X.mapH D (Finsupp.lapply j ∘ₗ φ.hom) ∈ (M.H D).homDeg (X.O.H D) e := fun _ _ =>
    Mod.mapH_mem (M := M) (N := X.O) fun _ _ hm => (Submodule.mem_iInf _).1 (φ.map_mem hm) j
  have s (j) : (M.H D).Shifts (X.O.H D) _ := ⟨e, hφ j⟩
  obtain ⟨μ, hμ, E, z⟩ := exists_family (Mod.mapH u D) (add_neg_cancel g) (fun j => (s j).dual w)
    (fun j => by simpa only [sub_add_cancel] using (s j).dual_mem (hφ j) hw) (fun j z hz k => by rw [Mod.Shifts.lin_dual, H z hz k])
    fun z => (eventually_mapCohomology_lapply_eq_zero (X.mapH D φ.hom z)).mono fun j k => by rw [Mod.Shifts.lin_dual, ← mapH_mapH, k, LinearMap.map_zero]
  refine ⟨μ, hμ, z, fun j m y => ?_⟩
  have e := congr(Mod.Functional.lin $(E j) (X.mapH D (.toSpanSingleton X.A M m) y))
  rw [Mod.Shifts.lin_dual, Mod.Shifts.lin_dual, Mod.mapH_hom, mapCohomology_toSpanSingleton, mapCohomology_toSpanSingleton] at e
  rw [e, Mod.Functional.lin_smul, ← mapH_lsmul]
  exact congrArg (fun f => w.lin (X.mapH D f y)) (LinearMap.ext_ring (by simp))

theorem exists_matrix [X.Projective] {b e : X.G} (K : Submodule X.A (ι →₀ X.A)) [(X.free fun _ : ι => -b).Homog K]
    (φ : (X.free fun _ : ι => -b).sub K ⟶ X.free fun _ : κ => e) {w : (X.O.H D).Functional} (hw : w ∈ (X.O.dualCohomology D).deg (-g - e))
    (H : ∀ z ∈ (((X.free fun _ : ι => -b).sub K).H D).deg g, X.mapH D K.subtype z = 0 → ∀ u : K →ₗ[X.A] X.A, w.lin (X.mapH D u z) = 0) :
    ∃ θ : κ → ι → (X.O.H D).Functional, (∀ i j, θ j i ∈ (X.O.dualCohomology D).deg (-g + b)) ∧ (∀ i, ∀ᶠ j in cofinite, θ j i = 0) ∧
      ∀ (m : K) j, Finsupp.linearCombination X.A (θ j) m = φ m j • w := by
  let F := X.free fun _ : ι => -b
  have hι (i) : X.mapH D (Finsupp.lsingle i) ∈ (X.O.H D).homDeg (F.H D) b := fun _ _ =>
    Mod.mapH_mem (M := X.O) (N := F) fun _ _ hm => (Submodule.mem_iInf _).2 fun j => by
      change Finsupp.single i _ j ∈ X.deg _
      obtain rfl | ne := eq_or_ne i j
      exacts [by simpa using hm, by simp [ne]]
  have s (i) : (X.O.H D).Shifts (F.H D) _ := ⟨b, hι i⟩
  obtain ⟨μ, hμ, z, E⟩ := exists_functionals (F.incl K) φ hw H
  have mem (i j) := (s i).dual_mem (hι i) (hμ j)
  refine ⟨fun j i => (s i).dual (μ j), mem, fun i => ?_, fun m j => Mod.Functional.ext fun y => ?_⟩
  · refine eventually_eq_zero (Coherent.finite_H (M := X.O) .of_finite D (g - b)) (by abel) (mem i) fun m hm => ?_
    exact z (X.mapH D (Finsupp.lsingle i) m) (by simpa only [sub_add_cancel] using hι i _ m hm)
  · rw [← E]
    exact lin_linearCombination (μ j).lin _ (fun i y => by rw [Finsupp.linearCombination_single, one_smul, Mod.Shifts.lin_dual]) m.1 y

theorem exists_of_matrix {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {S : Submodule R W} (r : S →ₗ[R] R) (w : S) {θ : κ → ι → W}
    (mem : ∀ i j, θ j i ∈ S) (z : ∀ i, ∀ᶠ j in cofinite, θ j i = 0) :
    ∃ ψ : (ι →₀ R) →ₗ[R] κ →₀ R, ∀ m (v : κ →₀ R), (∀ j, Finsupp.linearCombination R (θ j) m = v j • w.1) → ψ m = r w • v := by
  let η (j i) : S := ⟨_, mem i j⟩
  have supp (i) : ∀ᶠ j in cofinite, r (η j i) = 0 := (z i).mono fun j k => by rw [show η j i = 0 from Subtype.ext k, map_zero]
  refine ⟨Finsupp.linearCombination R fun i => .ofSupportFinite _ (eventually_cofinite.1 (supp i)), fun m v H => Finsupp.ext fun j => ?_⟩
  have e : Finsupp.linearCombination R (η j) m = v j • w := Subtype.ext ((Finsupp.apply_linearCombination R S.subtype ..).trans (H j))
  refine (Finsupp.apply_linearCombination R (Finsupp.lapply j) ..).trans ((Finsupp.apply_linearCombination R r (η j) m).symm.trans ?_)
  rw [e, map_smul]
  exact mul_comm ..

end Duality

open Duality
variable [X.Projective]

theorem exists_extend (hh : X.Ample h) (hx : IsMax x) [IsRegularLocalRing x.Ring] (hD : ringKrullDim x.Ring = D) (b e g : X.G)
    (a : X.Form) (ha : a.val ∉ x.ideal) : ∃ c : X.Form, c.val ∉ x.ideal ∧
    ∀ (ι κ : Type) (K : Submodule X.A (ι →₀ X.A)) [(X.free fun _ : ι => -b).Homog K]
      (φ : (X.free fun _ : ι => -b).sub K ⟶ X.free fun _ : κ => e),
      (∀ n : ℕ, ∀ z ∈ (((X.free fun _ : ι => -b).sub K).H D).deg (g - n • h), X.mapH D K.subtype z = 0 → a.val • z = 0) →
      ∃ ψ : (ι →₀ X.A) →ₗ[X.A] κ →₀ X.A, ∀ m : K, ψ m = c.val • φ m := by
  let W := X.O.dualCohomology D
  have fin := Coherent.finite_H (M := X.O) .of_finite D
  obtain ⟨ρ, d, w, hw, u⟩ := exists_isUnit hx hD
  obtain ⟨n, t, ht, hn⟩ := (hh x (-g - e - a.deg - d)).exists
  have hw : a.val • t • w ∈ W.deg (-(g - n • h) - e) := W.smul_mem' a.mem (W.smul_mem ht hw)
  let S := W.spanDeg {-(g - n • h) - e, -(g - n • h) + b}
  let w' : S := ⟨_, Mod.mem_spanDeg hw (Set.mem_insert ..)⟩
  have : Module.Finite X.A S := Module.Finite.iff_fg.2 (Mod.fg_spanDeg_of_fg (Set.toFinite _) fun _ => Mod.fg_kDual (fin _))
  obtain ⟨c, hc, r, hr⟩ := exists_retraction (W.sub S) (ρ ∘ₗ S.subtype) (w := w') hw <| by
    change IsUnit (ρ (a.val • t • w))
    rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
    exact (IsLocalization.map_units _ (⟨_, ha⟩ : x.ideal.primeCompl)).mul ((IsLocalization.map_units _ (⟨t, hn⟩ : x.ideal.primeCompl)).mul u)
  refine ⟨c, hc, fun ι κ K _ φ H => ?_⟩
  obtain ⟨θ, mem, z, E⟩ := exists_matrix K φ hw fun z hz k u => by
    rw [Mod.Functional.lin_smul, ← LinearMap.map_smul, H n z hz k, LinearMap.map_zero, LinearMap.map_zero]
  exact (exists_of_matrix (S := S) r w' (fun i j => Mod.mem_spanDeg (mem i j) (.inr rfl)) z).imp fun ψ e m => hr ▸ e m _ (E m)

end RamanujanBound.Variety
