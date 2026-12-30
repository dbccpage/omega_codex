import Gln.GaussianModel.Ramanujan.Cycles.Tor.LongExactSequence
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage
import Gln.GaussianModel.Ramanujan.Variety.Smooth.PerfectSheaves

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Tor Filter
variable {k k' : Type} [Field k] [CommRing k'] {X : Variety k} {Y : Variety k'} {T : X.RightExact Y} {U U' : Set Y.Point} {S : Set X.Point}
  {R V W : X.Mod} {K : X.Chain}

namespace RightExact
variable {u : R ⟶ V} {v : V ⟶ W}

variable (T) in
@[simp] theorem tor_zero (V : X.Mod) : T.tor V 0 = T.obj V := rfl

theorem tor_add_two (V : X.Mod) (i : ℕ) : T.tor V (i + 1 + 1) = T.tor (syz V) (i + 1) := rfl
theorem disjoint_first : Disjoint U (Y.supp (T.tor V 1)) ↔ Y.InjOn U (T.map (toCover V)).hom := injOn_iff_disjoint.symm

theorem acyclic_of_class (P : X.Mod → Prop) (h : ∀ {R F V : X.Mod} (u : R ⟶ F) (v : F ⟶ V), Short u v → Module.Flat X.A F → P V →
    P R ∧ Y.InjOn U (T.map u).hom) (hV : P V) : T.Acyclic U V := fun i => by
  induction i generalizing V with
  | zero => exact disjoint_first.2 (h _ _ (short_cover V) inferInstance hV).2
  | succ i ih => rw [tor_add_two]; exact ih (h _ _ (short_cover V) inferInstance hV).1

theorem acyclic_of_injOn (h : ∀ ⦃V W : X.Mod⦄ (u : V ⟶ W), Injective u → Y.InjOn U (T.map u).hom) (V : X.Mod) : T.Acyclic U V :=
  acyclic_of_class (fun _ => True) (fun u _ s _ t => ⟨t, h u s.inj⟩) trivial

theorem acyclic_of_flatOn (h : X.FlatOn S V) (m : Set.MapsTo T.pt U S) : T.Acyclic U V :=
  acyclic_of_class (fun V => X.FlatOn S V) (fun _ _ s _ h =>
    ⟨flatOn_of_flat.kernel h (.of_injective s.inj) (.of_exact s.exact) (.of_surjective s.surj), (T.injOn s h).mono m⟩) h

theorem acyclic_of_flat (h : Module.Flat X.A V) : T.Acyclic U V := acyclic_of_flatOn flatOn_of_flat (Set.mapsTo_univ ..)

variable (T) in
theorem supp_tor (V : X.Mod) : ∀ i, Y.supp (T.tor V i) ⊆ T.pt ⁻¹' X.supp V
  | 0 => T.supp V
  | i + 1 => Set.disjoint_compl_left_iff_subset.1 (acyclic_of_flatOn (flatOn_of_disjoint disjoint_compl_left) (fun _ => id) i)

variable (T) in
theorem like_tor (h : Mod.Like S V W) (i : ℕ) : Mod.Like (T.pt ⁻¹' S) (T.tor V i) (T.tor W i) := by
  have z {V : X.Mod} (d : Disjoint S (X.supp V)) (i) := (d.preimage T.pt).mono_right (T.supp_tor V i)
  have right {R V W : X.Mod} {u : R ⟶ V} {v : V ⟶ W} (s : Short u v) (d : Disjoint S (X.supp R)) :
      Mod.Like (T.pt ⁻¹' S) (T.tor V i) (T.tor W i) := by
    refine .of_isoOn (T.torMap v i) (.mk ((ExactOn.of_exact (T.exact_torMap s i)).inj (z d i)) ?_)
    cases i with
    | zero => exact .of_surjective (T.surj s.surj)
    | succ i => obtain ⟨δ, a, -⟩ := T.exists_connecting s i; exact (ExactOn.of_exact a).surj (z d i)
  have left {R V W : X.Mod} {u : R ⟶ V} {v : V ⟶ W} (s : Short u v) (d : Disjoint S (X.supp W)) :
      Mod.Like (T.pt ⁻¹' S) (T.tor R i) (T.tor V i) := by
    obtain ⟨δ, -, a⟩ := T.exists_connecting s i
    exact .of_isoOn _ (.mk ((ExactOn.of_exact a).inj (z d _)) ((ExactOn.of_exact (T.exact_torMap s i)).surj (z d i)))
  have one {V W : X.Mod} (u : V ⟶ W) (h : X.IsoOn S u.hom) := (right (short_image u) (injOn_iff_disjoint.1 h.inj)).trans
    (left (short_sub W u.hom.range) (surjOn_iff_disjoint.1 h.surj))
  obtain ⟨_, u, v, a, b⟩ := h
  exact (one u a).symm.trans (one v b)

theorem disjoint_tor {n i : ℕ} (h : X.ProjDimLE S V n) (m : Set.MapsTo T.pt U S) (l : n < i) : Disjoint U (Y.supp (T.tor V i)) := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + n + 1 := ⟨i - n - 1, by omega⟩
  clear l
  induction n generalizing V with
  | zero =>
    refine acyclic_of_flatOn (fun x hx => ?_) m i
    have := (IsProjective.iff_projective _).2 (projective_iff_hasProjectiveDimensionLT_one.2 (h x hx))
    infer_instance
  | succ n ih =>
    have s := short_cover V
    have p : X.ProjDimLE S (cover V) 0 := fun x _ => projective_iff_hasProjectiveDimensionLT_one.1 ((IsProjective.iff_projective _).1
      (Module.projective_of_isLocalizedModule x.ideal.primeCompl (LocalizedModule.mkLinearMap _ (cover V))))
    rw [← add_assoc, tor_add_two]
    exact ih (ProjDimLE.kernel (.of_injective s.inj) (.of_exact s.exact) (.of_surjective s.surj) (p.mono le_rfl n.zero_le) h)

namespace Acyclic

theorem mono (h : T.Acyclic U V) (l : U' ⊆ U) : T.Acyclic U' V := fun i => (h i).mono_left l
theorem null (h : T.Acyclic .univ V) (i : ℕ) : Y.Null (T.tor V (i + 1)) := null_of_disjoint (h i)

theorem generise (h : T.Acyclic U V) (l : ∀ y ∈ U', T.pt y ∈ X.supp V → ∃ z ∈ U, y ≤ z) : T.Acyclic U' V := fun i =>
  Set.disjoint_left.2 fun y hy s => let ⟨_, hz, le⟩ := l y hy (T.supp_tor V _ s); Set.disjoint_left.1 (h i) hz (mem_supp_of_le s le)

theorem of_like (h : T.Acyclic U V) (e : Mod.Like S V W) (m : Set.MapsTo T.pt U S) : T.Acyclic U W := fun i =>
  ((T.like_tor e _).mono m).disjoint_iff.1 (h i)

theorem of_iso (h : T.Acyclic U V) (e : V ≅ W) : T.Acyclic U W := h.of_like (.of_iso e) (Set.mapsTo_univ ..)

theorem injOn (h : T.Acyclic U W) (s : Short u v) : Y.InjOn U (T.map u).hom :=
  let ⟨_, _, a⟩ := T.exists_first s; (ExactOn.of_exact a).inj (h 0)

theorem like_ker (h : T.Acyclic U V) (s : Short u v) : Mod.Like U (T.tor W 1) (Mod.ker (T.map u)) := by
  obtain ⟨δ, a, b⟩ := T.exists_onto_ker s 0
  exact Mod.Like.of_isoOn δ (.mk ((ExactOn.of_exact a).inj (h 0)) (.of_surjective b))

theorem like_shift (h : T.Acyclic U V) (s : Short u v) (i : ℕ) : Mod.Like U (T.tor W (i + 1 + 1)) (T.tor R (i + 1)) := by
  obtain ⟨δ, a, b⟩ := T.exists_connecting s (i + 1)
  exact .of_isoOn δ (.mk ((ExactOn.of_exact a).inj (h _)) ((ExactOn.of_exact b).surj (h _)))

theorem kernel (hV : T.Acyclic U V) (hW : T.Acyclic U W) (s : Short u v) : T.Acyclic U R := fun i => (hV.like_shift s i).disjoint_iff.1 (hW _)

theorem extension (hR : T.Acyclic U R) (hW : T.Acyclic U W) (s : Short u v) : T.Acyclic U V := fun i =>
  ((hR i).union_right (hW i)).mono_right (supp_subset_of_exact (T.exact_torMap s _))

theorem cokernel (hR : T.Acyclic U R) (hV : T.Acyclic U V) (s : Short u v) (i : Y.InjOn U (T.map u).hom) : T.Acyclic U W
  | 0 => (hV.like_ker s).disjoint_iff.2 (injOn_iff_disjoint.1 i)
  | i + 1 => (hV.like_shift s i).disjoint_iff.2 (hR i)

end Acyclic
end RightExact

namespace Chain.Resolves
variable {e : K.obj 0 ⟶ V} (h : K.Resolves e S) (m : Set.MapsTo T.pt U S) (a : ∀ n, T.Acyclic U (K.obj n))
include h m a

theorem like_tor (i : ℕ) : Mod.Like U (T.tor V i) ((K.map T.1).H i) := by
  obtain ⟨s⟩ := K.nonempty_split
  refine ((T.like_tor (h.like.symm.trans (.of_iso s.first.some)) i).mono m).trans ?_
  obtain _ | i := i
  · exact (Mod.Like.of_iso (s.first_map T).some).symm
  suffices ∀ n j, n + i = j → Mod.Like U (T.tor (s.C n) (i + 1)) ((K.map T.1).H (j + 1)) from this 0 i (zero_add i)
  induction i with
  | zero =>
    rintro n _ (rfl : n = _)
    obtain ⟨j, hj⟩ := s.next n
    obtain ⟨u, v, iu, e, sv⟩ := s.next_map T n
    have d := (((disjoint_H.2 (h.exact n)).preimage T.pt).mono_right (T.supp _)).mono_left m
    exact ((a n).like_ker (s.short n)).trans (.symm (.of_isoOn v (.mk ((ExactOn.of_exact (f := u.hom) (g := v.hom) e).inj
      (injOn_iff_disjoint.1 ((ExactOn.of_exact (T.exact hj.exact hj.surj)).inj d))) (.of_surjective sv))))
  | succ i ih =>
    intro n _ c
    obtain ⟨j, hj⟩ := s.next n
    have q := Mod.Like.of_isoOn (s.q n) (.mk ((ExactOn.of_exact hj.exact).inj (disjoint_H.2 (h.exact n))) (.of_surjective hj.surj))
    exact ((a n).like_shift (s.short n) i).trans (((T.like_tor q.symm _).mono m).trans (ih _ _ (by omega)))

theorem acyclic_iff : T.Acyclic U V ↔ ∀ n, Y.ExactOn U (T.map (K.d (n + 1))).hom (T.map (K.d n)).hom :=
  forall_congr' fun n => (h.like_tor m a (n + 1)).disjoint_iff.trans (disjoint_H (K := K.map T.1))

end Chain.Resolves

theorem Mod.exists_flat_chain (V : X.Mod) : ∃ (K : X.Chain) (e : K.obj 0 ⟶ V), (∀ n, Module.Flat X.A (K.obj n)) ∧ Surjective e.hom ∧
    Exact (K.d 0).hom e.hom ∧ (∀ n, Exact (K.d (n + 1)).hom (K.d n).hom) ∧ ∀ S, K.Resolves e S := by
  let Z (n : ℕ) : X.Mod := n.rec V fun _ => syz
  have a (V : X.Mod) : Exact (toBase (syz V) ≫ toCover V).hom (toBase V).hom := fun m => ((short_cover V).exact m).trans (short_cover _).surj.exists
  have b (V : X.Mod) : Exact (toBase (syz (syz V)) ≫ toCover (syz V)).hom (toBase (syz V) ≫ toCover V).hom := fun m =>
    (map_eq_zero_iff _ (short_cover V).inj).trans (a _ m)
  exact ⟨⟨fun n => cover (Z n), fun n => toBase (syz (Z n)) ≫ toCover (Z n), fun n => (b (Z n)).apply_apply_eq_zero⟩, toBase V,
    fun n => inferInstanceAs (Module.Flat X.A (cover (Z n))), (short_cover V).surj, a V, fun n => b (Z n),
    fun _ => ⟨(a V).apply_apply_eq_zero, .of_surjective (short_cover V).surj, .of_exact (a V), fun n => .of_exact (b (Z n))⟩⟩

def Tor.syzygyLinearMap (a : V →ₗ[X.A] W) : syz V →ₗ[X.A] syz W :=
  ((a.restrictScalars k).baseChange X.A).restrict (p := (toBase V).hom.ker) (q := (toBase W).hom.ker) fun x h => by
    have : (toBase W).hom ∘ₗ (a.restrictScalars k).baseChange X.A = a ∘ₗ (toBase V).hom :=
      TensorProduct.AlgebraTensorModule.ext fun r m => (a.map_smul r m).symm
    exact (LinearMap.congr_fun this x).trans ((congrArg a h).trans a.map_zero)

theorem Map.acyclic_of_retract (f : Map Y X) {ι : Type} {F : ι → X.Mod} (h : ∀ i, f.Acyclic U (F i)) (a : ∀ i, V →ₗ[X.A] F i)
    (b : ∀ i, F i →ₗ[X.A] V) (e : ∀ m, ∀ᶠ t in atTop, ∑ i ∈ t, b i (a i m) = m) : f.Acyclic U V := fun n => by
  have step {V : X.Mod} {F : ι → X.Mod} {a : ∀ i, V →ₗ[X.A] F i} {b : ∀ i, F i →ₗ[X.A] V} (e : ∀ m, ∀ᶠ t in atTop, ∑ i ∈ t, b i (a i m) = m)
      (m : syz V) : ∀ᶠ t in atTop, ∑ i ∈ t, syzygyLinearMap (b i) (syzygyLinearMap (a i) m) = m := by
    have (x : TensorProduct k X.A V) :
        ∀ᶠ t in atTop, ∑ i ∈ t, ((b i).restrictScalars k).baseChange X.A (((a i).restrictScalars k).baseChange X.A x) = x := by
      induction x with
      | tmul r m => exact (e m).mono fun t c => by simp [← TensorProduct.tmul_sum, c]
      | add x y p q => exact (p.and q).mono fun t c => by simp only [map_add, Finset.sum_add_distrib, c]
    exact (this (toCover V m)).mono fun t c => (short_cover V).inj ((map_sum ..).trans c)
  replace h := fun i => h i n
  induction n generalizing V F with
  | succ n ih => rw [RightExact.tor_add_two]; exact ih _ _ (step (a := a) (b := b) e) fun i => f.rightExact.tor_add_two (F i) n ▸ h i
  | zero =>
    refine RightExact.disjoint_first.2 (injOn_iff.2 fun y hy (z : f.Pull (syz V)) (hz : f.pullLin (toCover V).hom z = 0) => ?_)
    have (z : f.Pull (syz V)) : ∀ᶠ t in atTop, ∑ i ∈ t, f.pullLin (syzygyLinearMap (b i)) (f.pullLin (syzygyLinearMap (a i)) z) = z := by
      induction z using Map.Pull.induction with
      | of m => exact (step e m).mono fun t c => by simp only [pullLin_toPull, ← map_sum, c]
      | add x y p q => exact (p.and q).mono fun t c => by simp only [map_add, Finset.sum_add_distrib, c]
      | smul r x p => exact p.mono fun t c => by simp only [map_smul, ← Finset.smul_sum, c]
    obtain ⟨t, c⟩ := (this z).exists
    clear this
    have (i : ι) : ∃ r ∉ y.ideal, r • f.pullLin (syzygyLinearMap (a i)) z = 0 := by
      refine injOn_iff.1 (RightExact.disjoint_first.1 (h i)) y hy _ ?_
      have : f.pullLin (toCover (F i)).hom ∘ₗ f.pullLin (syzygyLinearMap (a i)) =
          f.pullLin (((a i).restrictScalars k).baseChange X.A) ∘ₗ f.pullLin (toCover V).hom := Pull.ext f fun _ => rfl
      exact (LinearMap.congr_fun this z).trans (by rw [LinearMap.comp_apply, hz, map_zero]; rfl)
    choose r n hr using this
    suffices (∏ i ∈ t, r i) • z = 0 from ⟨_, y.ideal.primeCompl.prod_mem fun i _ => n i, this⟩
    rw [← c, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i m => ?_
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem r m
    rw [hd, mul_comm, mul_smul, ← map_smul, hr, map_zero, smul_zero]

theorem Map.acyclic_of_sum (f : Map Y X) {ι : Type} {F : ι → X.Mod} (h : ∀ i, f.Acyclic U (F i)) (e : V ≃ₗ[X.A] DirectSum ι fun i => F i) :
    f.Acyclic U V := by
  classical
  refine f.acyclic_of_retract h (fun i => DirectSum.component X.A ι (fun i => F i) i ∘ₗ e.toLinearMap)
    (fun i => e.symm.toLinearMap ∘ₗ DirectSum.lof X.A ι (fun i => F i) i) fun m => (eventually_ge_atTop (e m).support).mono fun t l => e.injective ?_
  simp only [map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
  exact (Finset.sum_subset l fun i _ n => (congrArg _ (DFinsupp.notMem_support_iff.1 n)).trans (map_zero _)).symm.trans (DirectSum.sum_support_of (e m))

theorem Map.acyclic_of_equiv (f : Map Y X) (h : f.Acyclic U W) (e : V ≃ₗ[X.A] W) : f.Acyclic U V :=
  f.acyclic_of_sum (fun _ : Unit => h) (e.trans (DirectSum.lid X.A W Unit).symm)

theorem Mod.supp_tor (V W : X.Mod) (i : ℕ) : X.supp (V.tor W i) ⊆ X.supp V ∩ X.supp W := by
  refine Set.subset_inter (W.rightExact.supp_tor V i) ?_
  have z (V : X.Mod) : X.supp (W.rightExact.obj V) ⊆ X.supp W := fun _ h => (supp_tensor_subset h).2
  obtain _ | i := i
  · exact z V
  induction i generalizing V with
  | zero => exact (supp_sub (W.rightExact.map (toCover V)).hom.ker).trans (z _)
  | succ i ih => rw [Mod.tor, RightExact.tor_add_two]; exact ih _

variable [IsNoetherianRing X.A]

theorem RightExact.coherent_tor [IsNoetherianRing Y.A] (co : ∀ V : X.Mod, X.Coherent V → Y.Coherent (T.obj V)) (h : X.Coherent V) (i : ℕ) :
    Y.Coherent (T.tor V i) := by
  induction i generalizing V with
  | zero => exact co V h
  | succ i ih =>
    obtain ⟨P, _, fg, n⟩ := h.exists_homog
    have : Module.Finite X.A (V.sub P) := Module.Finite.iff_fg.2 fg
    obtain ⟨r, d, u, s⟩ := (V.sub P).exists_finite_free
    obtain ⟨δ, a, -⟩ := T.exists_connecting (short_ker s) i
    have l : Mod.Like .univ (V.sub P) V := .of_isoOn (V.incl P) (isoOn_subtype.2 (by simp [n.supp_eq]))
    exact ((T.like_tor l _).on ⟨Coherent.of_exact ((acyclic_of_flat (V := X.free d) inferInstance).null i).coherent
      (ih ((Coherent.of_finite (M := X.free d)).sub _)) a, le_rfl⟩).coherent

theorem Mod.coherent_tor (hV : X.Coherent V) (hW : X.Coherent W) (i : ℕ) : X.Coherent (V.tor W i) :=
  RightExact.coherent_tor (fun _ h => h.tensor hW) hV i

theorem Map.coherent_tor [IsNoetherianRing Y.A] (f : Map Y X) (h : X.Coherent V) (i : ℕ) : Y.Coherent (f.tor V i) :=
  RightExact.coherent_tor (fun _ h => h.pull f) h i

theorem Map.on_tor [IsNoetherianRing Y.A] (f : Map Y X) (h : V.IsCoherentSupportedIn S) (i : ℕ) : (f.tor V i).IsCoherentSupportedIn (f.pt ⁻¹' S) :=
  ⟨f.coherent_tor h.coherent i, fun _ m => h.supp (f.rightExact.supp_tor V i m)⟩

omit [IsNoetherianRing X.A] in
theorem RightExact.null_tor {n i : ℕ} (s : X.supp V ⊆ S) (d : X.ProjDimLE S V n) (l : n < i) : Y.Null (T.tor V i) :=
  (T.tor V i).null_iff.2 ((disjoint_tor d (Set.mapsTo_preimage ..) l).eq_bot_of_ge fun _ m => s (T.supp_tor V i m))

theorem Map.finOn_tor [IsNoetherianRing Y.A] (f : Map Y X) {n : ℕ} (h : V.IsCoherentSupportedIn S) (d : X.ProjDimLE S V n) : FinOn (f.pt ⁻¹' S) (f.tor V) :=
  ⟨f.on_tor h, (eventually_gt_atTop n).mono fun _ => RightExact.null_tor h.supp d⟩

end RamanujanBound.Variety
