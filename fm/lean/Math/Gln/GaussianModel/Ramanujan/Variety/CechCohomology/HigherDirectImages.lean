import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.FiniteOnRay
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HilbertPolynomial
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FibreDimension

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function Filter Variety.Mod

section
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} (f : Map Y X) {N N' : Y.Mod} {x : X.Point} {h : Y.G}

theorem Map.notMem_supp_push (H : ∀ g, ∀ n ∈ N.deg (f.deg g), ∃ s : X.Form, s.val ∉ x.ideal ∧ f.ring s.val • n = 0) : x ∉ X.supp (f.push N) :=
  (f.push N).notMem_supp_of_deg fun g m hm =>
    let ⟨s, hs, z⟩ := H g _ (f.fromPush_mem hm)
    ⟨_, hs, f.push_eq ((f.push N).smul_mem s.mem hm) (zero_mem _) (by simpa)⟩

theorem IsoOn.push_H {U : Set X.Point} {u : N ⟶ N'} (h : Y.IsoOn (f.pt ⁻¹' U) u.hom) (hU : IsOpen U) (i : ℕ) :
    X.IsoOn U (f.pushMap (Mod.mapH u i)).hom := by
  have key (x) (hx : x ∈ U) : ∃ s : X.Form, (∀ r : ℕ, s.val ^ r ∉ x.ideal) ∧ (∀ c, Y.mapH i u.hom c = 0 → ∃ a ∈ Submonoid.powers (f.ring s.val), a • c = 0) ∧
      ∀ c, ∃ a ∈ Submonoid.powers (f.ring s.val), ∃ b, Y.mapH i u.hom b = a • c := by
    obtain ⟨s, -, hs, sub⟩ := exists_chart hU hx
    have z (P : Y.Mod) (d : Disjoint (f.pt ⁻¹' U) (Y.supp P)) {i} (c : Y.H i P) : ∃ a ∈ Submonoid.powers (f.ring s.val), a • c = 0 :=
      let ⟨n, e⟩ := P.exists_pow_smul_of_supp (fun y l => (f.mem_pt s.mem).1 (by_contra fun n => Set.disjoint_right.1 d l (sub n))) c
      ⟨_, ⟨n, rfl⟩, e⟩
    exact ⟨s, fun r => mt (x.isPrime.mem_of_pow_mem r) hs,
      mapH_local_of _ (z (ker u) (injOn_iff_disjoint.1 h.inj)) (z (coker u) (surjOn_iff_disjoint.1 h.surj)) i⟩
  refine .mk (injOn_of_deg _ fun x hx d m hm z => ?_) (surjOn_of_deg _ fun x hx d m hm => ?_) <;> obtain ⟨s, hs, inj, surj⟩ := key x hx
  · obtain ⟨_, ⟨r, rfl⟩, e⟩ := inj (f.fromPush _ m) ((f.fromPush_pushMap (Mod.mapH u i) m).symm.trans (by rw [z, map_zero]))
    exact ⟨_, hs r, f.push_eq (Mod.smul_mem _ (X.pow_mem s.mem r) hm) (zero_mem _) (by simpa)⟩
  · obtain ⟨_, ⟨r, rfl⟩, e⟩ := surj (f.fromPush _ m)
    exact ⟨_, hs r, f.exists_pushMap _ (Mod.smul_mem _ (X.pow_mem s.mem r) hm) (by simpa using e)⟩

theorem Generated.exists_embedding (hh : Y.Generated h) (N : Y.Mod) :
    ∃ (n : ℕ) (Q : Y.Mod) (u : N ⟶ pi fun _ : Fin n => N.twist h) (v : pi (fun _ : Fin n => N.twist h) ⟶ Q), Y.ShortExact u.hom v.hom := by
  obtain ⟨n, s, hs, irr⟩ := hh.exists_forms
  have key {P : Y.Mod} (u : N ⟶ P) (h : Y.Null u.hom.ker) : ∃ (Q : Y.Mod) (v : P ⟶ Q), Y.ShortExact u.hom v.hom := ⟨_, P.toQuot u.hom.range, .coker h⟩
  obtain ⟨Q, v, E⟩ := key (piLift (F := fun _ : Fin n => N.twist h) fun j => N.mul ⟨h, s j, hs j⟩) <| null_submodule.2 fun m z =>
    mem_torsion_iff_radical.2 <| irr.trans <| Ideal.radical_mono <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun j => congrFun z j
  exact ⟨n, Q, _, v, E⟩

variable [Y.Projective]

theorem Ample.eventually_smul_H (hh : Y.Ample h) (hN : Y.Coherent N) {ι : Type} [Fintype ι] {e : Y.G} {s : ι → Y.A} (hs : ∀ j, s j ∈ Y.deg e)
    (irr : Y.irr ≤ (Ideal.span (.range s)).radical) (g : Y.G) : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ c ∈ N.cohomologyDegreePart 0 (g + n • h + r • e + e),
      ∃ v : ι → Y.H 0 N, (∀ j, v j ∈ N.cohomologyDegreePart 0 (g + n • h + r • e)) ∧ ∑ j, s j • v j = c := by
  obtain ⟨K, j, u, hu, E⟩ : ∃ (K : Y.Mod) (j : K ⟶ pi fun _ : ι => N) (u : pi (fun _ : ι => N) ⟶ N.twist e),
      u.hom = ∑ j, s j • .proj j ∧ Y.ShortExact j.hom u.hom := let ⟨u, a, b⟩ := N.exists_shortExact_forms hs irr; ⟨ker u, incl _ _, u, a, b⟩
  filter_upwards [hh.eventually_H_eq_bot_uniform (M := K) (E.coherent₁ (.pi fun _ => hN)) g {e} (by simpa using Generated.of_forms hs irr)] with n z r
  replace z := z (r • e) (nsmul_mem (AddSubmonoid.subset_closure (by simp)) r) 0
  generalize g + n • h + r • e = d at z
  intro c hc
  replace hc : c ∈ ((N.twist e).H 0).deg d := (N.cohomologyDegreePart_twist e 0 d).ge hc
  obtain ⟨b, hb, eq⟩ := E.exists₃ hc (z.le (E.δ_mem hc))
  refine ⟨fun j => Mod.mapH (piProj (fun _ : ι => N) j) 0 b, fun j => (Mod.mapH (piProj (fun _ : ι => N) j) 0).map_mem hb, ?_⟩
  simp only [← eq, hu, mapH_sum, mapH_smul, LinearMap.sum_apply, LinearMap.smul_apply, mapH_hom, piProj_hom]

theorem Ample.eventually_null_push [X.Projective] (hh : Y.Ample h) (hN : Y.Coherent N) (g : Y.G) :
    ∀ᶠ n : ℕ in atTop, ∀ i, X.Null (f.push ((N.twist (g + n • h)).H (i + 1))) := by
  obtain ⟨e, he, gen⟩ := X.exists_polarises_generated
  filter_upwards [hh.eventually_H_eq_bot_uniform hN g {f.deg e} (by simpa using gen.comap f)] with n z i
  refine (Mod.null_iff _).2 (Set.eq_empty_of_forall_notMem fun x => f.notMem_supp_push fun d c hc => ?_)
  obtain ⟨r, a, ha, l⟩ := (he.ample x (-d)).exists
  exact ⟨⟨_, a, ha⟩, l, (z (r • f.deg e) (nsmul_mem (AddSubmonoid.subset_closure (by simp)) r) i).le
    ((N.H _).smul_mem' (f.map_mem ha) ((N.cohomologyDegreePart_twist ..).le hc) (by simp; abel))⟩

end

section
variable {k : Type} [CommRing k] {X Y : Variety k} [X.Projective] [Y.Projective] (f : Map Y X) [f.Linear] {N N' : Y.Mod} {x : X.Point} {e : X.G}

theorem Map.exists_finiteOnRay_twist (hN : Y.Coherent N) (he : X.Generated e) (g : X.G) :
    ∃ h, Y.Generated h ∧ ∀ i, (f.push ((N.twist h).H i)).FiniteOnRay g e := by
  obtain ⟨h, hh⟩ := Y.exists_ample
  obtain ⟨_, s, hs, irr⟩ := he.exists_forms
  have irr' : Y.irr ≤ (Ideal.span (.range (f.ring ∘ s))).radical := f.irr_le.trans <| Ideal.radical_le_radical_iff.2 <| by
    rw [Set.range_comp, ← Ideal.map_span]; exact (Ideal.map_mono irr).trans (Ideal.map_radical_le _)
  obtain ⟨n, gen, step, z⟩ := (hh.generated.and ((hh.eventually_smul_H hN (fun j => f.map_mem (hs j)) irr' (f.deg g)).and
    (hh.eventually_H_eq_bot_uniform hN (f.deg g) {f.deg e} (by simpa using he.comap f)))).exists
  have eq (i r : ℕ) : ((N.twist (n • h)).H i).deg (f.deg (g + r • e)) = N.cohomologyDegreePart i (f.deg g + n • h + r • f.deg e) :=
    (cohomologyDegreePart_twist ..).trans (by rw [map_add, map_nsmul, add_right_comm])
  refine ⟨_, gen, fun i => ?_⟩
  obtain _ | i := i
  · have := Coherent.finite_H (M := N.twist (n • h)) hN 0 (f.deg g)
    refine .of_step (Module.Finite.iff_fg.1 (.equiv (f.pushLinearEquiv _ g).symm)) fun r m hm => ?_
    obtain ⟨v, hv, sum⟩ := step r (f.fromPush _ m) (by rw [add_assoc, ← succ_nsmul] at hm ⊢; exact (eq ..).le (f.fromPush_mem hm))
    obtain rfl : m = ∑ j, s j • f.toPush _ (g + r • e) ⟨v j, (eq ..).ge (hv j)⟩ :=
      f.push_eq hm (sum_mem fun j _ => Mod.smul_mem' _ (hs j) (f.toPush_mem ..) (add_comm ..)) <| by
        rw [← sum, map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smulₛₗ, f.fromPush_toPush]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (f.toPush_mem ..))
  · exact ⟨⊥, Submodule.fg_bot, fun r m hm => f.push_eq hm (zero_mem _) <| Eq.trans
      ((z _ (nsmul_mem (AddSubmonoid.subset_closure (by simp)) r) i).le ((eq ..).le (f.fromPush_mem hm))) (map_zero _).symm⟩

theorem Coherent.finiteOnRay_push (hN : Y.Coherent N) (he : X.Generated e) (i : ℕ) (g : X.G) : (f.push (N.H i)).FiniteOnRay g e := by
  have key {N : Y.Mod} (hN : Y.Coherent N) : ∃ (P Q : Y.Mod) (u : N ⟶ P) (v : P ⟶ Q), Y.ShortExact u.hom v.hom ∧ Y.Coherent P ∧
      ∀ i, (f.push (P.H i)).FiniteOnRay g e := by
    obtain ⟨h, gen, H⟩ := f.exists_finiteOnRay_twist hN he g
    obtain ⟨n, Q, u, v, E⟩ := gen.exists_embedding N
    exact ⟨_, Q, u, v, E, .pi fun _ => hN, fun i => (H i).of_maps (fun j => f.pushMap (Mod.mapH (piProj (fun _ : Fin n => N.twist h) j) i))
      fun d m hm z => f.push_eq hm (zero_mem _) <| (H_pi_eq_zero fun j =>
        (f.fromPush_pushMap (Mod.mapH (piProj (fun _ : Fin n => N.twist h) j) i) m).symm.trans
          ((congrArg (f.fromPush _) (z j)).trans (map_zero _))).trans (map_zero _).symm⟩
  induction i generalizing N with obtain ⟨P, Q, u, v, E, hP, H⟩ := key hN
  | zero => exact (H 0).of_injective _ (f.pushMap_injective (u := Mod.mapH u 0) E.injective)
  | succ i ih => exact (ih (E.coherent₃ hP)).of_exact (H _) _ _ (f.pushMap_exact (u := E.delta i) (v := Mod.mapH u _) (E.exact₁ i))

theorem Coherent.push_H (hN : Y.Coherent N) (i : ℕ) : X.Coherent (f.push (N.H i)) :=
  let ⟨_, he, gen⟩ := X.exists_polarises_generated
  (hN.finiteOnRay_push f gen i 0).coherent he.ample

theorem Coherent.eventually_good_push (hN : Y.Coherent N) (he : X.Polarises e) (gen : X.Generated e) (i : ℕ) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, (f.push (N.H i)).Good (g + n • e) := (hN.finiteOnRay_push f gen i g).eventually_good he

theorem Coherent.notMem_supp_push_of_cover (hN : Y.Coherent N) {ι : Type} [Fintype ι] (t : ι → Y.Form) (ht : ∀ j, Y.Affine (t j).val)
    (h : ∀ y ∈ Y.supp N, f.pt y = x → ∃ j, (t j).val ∉ y.ideal) {i : ℕ} (hi : Fintype.card ι ≤ i) : x ∉ X.supp (f.push (N.H i)) := by
  obtain ⟨s, -, hs, H⟩ := f.exists_chart_subset (x := x) (hN.isClosed_supp.isOpen_compl.union (isOpen_iUnion fun j => (t j).isOpen_chart))
    fun y e => imp_iff_not_or.1 fun l => Set.mem_iUnion.2 (h y l e)
  refine f.notMem_supp_push fun _ c _ => ?_
  obtain ⟨r, z⟩ := N.exists_pow_smul_of_cover (a := f.ring s.val) t ht (fun y l n => Set.mem_iUnion.1 (imp_iff_not_or.2 (H y n) l)) hi c
  exact ⟨s ^ r, mt (x.isPrime.mem_of_pow_mem r) hs, by simpa⟩

theorem Coherent.supp_push_H (hN : Y.Coherent N) (i : ℕ) : X.supp (f.push (N.H i)) ⊆ f.pt '' Y.supp N := fun _ hx => by_contra fun n =>
  hN.notMem_supp_push_of_cover f Empty.elim (by simp) (fun y h e => (n ⟨y, h, e⟩).elim) (by simp) hx

end

theorem Coherent.notMem_supp_push_of_dim {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] (f : Map Y X) [f.Linear] {N : Y.Mod}
    (hN : Y.Coherent N) {x : X.Point} {i : ℕ} (h : ∀ y ∈ Y.supp N, f.pt y = x → y.dim < x.dim + i) : x ∉ X.supp (f.push (N.H i)) := by
  suffices ∃ t : Fin i → Y.Form, (∀ j, (t j).val ∈ Y.irr) ∧ ∀ y ∈ Y.supp N, f.pt y = x → ∃ j, (t j).val ∉ y.ideal from
    let ⟨t, a, b⟩ := this
    hN.notMem_supp_push_of_cover f t (fun j => affine_of_mem (Ideal.le_radical (a j))) b (by simp)
  have hZ := hN.isClosed_supp
  generalize Y.supp N = Z at h hZ
  induction i generalizing Z with
  | zero => exact ⟨Fin.elim0, by simp, fun y l e => ((h y l e).not_ge (e ▸ f.dim_pt_le y)).elim⟩
  | succ i ih =>
    obtain ⟨T, hT⟩ := exists_finset_generic (hZ.inter ((isClosed_Ici (a := x)).preimage f.continuous_pt))
    obtain ⟨_, am⟩ := Y.exists_ample
    obtain ⟨_, s, -, irr, hs, -⟩ := (am.exists_chart T.finite_toSet isOpen_univ (Set.subset_univ _)).exists
    obtain ⟨t, a, b⟩ := ih (Z \ s.chart) (fun y l e => by
      obtain ⟨w, hw, le⟩ := (hT y).1 ⟨l.1, e.ge⟩
      obtain ⟨z, ge⟩ := (hT w).2 ⟨w, hw, le_rfl⟩
      have := h w z (le_antisymm ((f.pt_mono le).trans e.le) ge)
      have := Point.dim_lt (le.lt_of_ne fun e => l.2 (e ▸ hs hw))
      omega) (hZ.sdiff s.isOpen_chart)
    exact ⟨Fin.cons s t, Fin.cases irr a, fun y l e => Fin.exists_fin_succ.2 (or_iff_not_imp_left.2 fun n => b y ⟨l, n⟩ e)⟩

theorem Coherent.euler_push {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] (f : Map Y X) [f.Linear] {N : Y.Mod}
    (hN : Y.Coherent N) {r : ℕ} (hr : ∀ i ≥ r, ∀ c : Y.H i N, c = 0) (g : X.G) :
    N.euler (f.deg g) = ∑ i ∈ .range r, (-1) ^ i * (f.push (N.H i)).euler g := by
  obtain ⟨e, he, gen⟩ := X.exists_polarises_generated
  obtain ⟨P, -, hP⟩ := hN.exists_polynomial (fun y _ => y.dim_le) (f.deg g) (f.deg e)
  choose Q _ hQ using fun i => (hN.push_H f i).exists_polynomial (fun x _ => x.dim_le) g e
  have key (n : ℤ) : P.eval (n : ℚ) = (∑ i ∈ .range r, (-1) ^ i * Q i).eval (n : ℚ) ↔
      N.euler (f.deg (g + n • e)) = ∑ i ∈ .range r, (-1) ^ i * (f.push (N.H i)).euler (g + n • e) := by
    simp [← Int.cast_inj (α := ℚ), hP, hQ, Polynomial.eval_finsetSum]
  suffices P = ∑ i ∈ .range r, (-1) ^ i * Q i by simpa using (key 0).1 (by rw [this])
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((Finset.range r).eventually_all.2 fun i _ => hN.eventually_good_push f he gen i g)
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (((n + j : ℕ) : ℤ) : ℚ))
    (fun _ _ => by simp) fun j => (key _).2 ?_)
  rw [natCast_zsmul, euler_eq_sum fun i l => eq_bot_iff.2 fun c _ => hr i l c]
  exact Finset.sum_congr rfl fun i hi => by rw [(hn _ (by omega) i hi).euler, (f.pushLinearEquiv _ _).finrank_eq, Mod.h]

end RamanujanBound.Variety
