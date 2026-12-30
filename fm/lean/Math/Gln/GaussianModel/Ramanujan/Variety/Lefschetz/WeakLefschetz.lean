import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.DirectSums
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.ArtinRees
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Pullback
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees
import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

noncomputable section
namespace RamanujanBound.Variety
open Function Point
variable {k : Type} [Field k] {X : Variety k} {I : Ideal X.A} {x : X.Point}

theorem Lefschetz₂.exists_stable {W : Type*} [AddCommGroup W] [Module k W] (V : Submodule k W) [Module.Finite k V] (K : ℕ → Submodule k W)
    (h : Antitone K) : ∃ n, ∀ v ∈ V, v ∈ K n → ∀ n', v ∈ K n' :=
  (IsArtinian.monotone_stabilizes (R := k) (M := V) ⟨fun n => OrderDual.toDual ((K n).comap V.subtype), fun _ _ l _ e => h l e⟩).imp
    fun n e v hv hn n' => h (le_max_right n n') ((SetLike.ext_iff (A := Submodule k V)).1 (e _ (le_max_left n n')) ⟨v, hv⟩ |>.1 hn)

theorem Point.exists_denominator (x : X.Point) {M : Type} [AddCommGroup M] [Module X.A M] [Module k M] [IsScalarTower k X.A M]
    (V : Submodule k M) [Module.Finite k V] (S : Submodule X.A M) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ v ∈ V, v ∈ x.near S → s.val • v ∈ S := by
  classical
  obtain ⟨n, v, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (Module.Finite.iff_fg.1 (inferInstance : FiniteDimensional k ↥(V ⊓ (x.near S).restrictScalars k)))
  choose s a b using fun i => mem_near.1 (e.le (Submodule.subset_span ⟨i, rfl⟩)).2
  refine ⟨∏ i, s i, by simpa [x.isPrime.prod_mem_iff], fun m hV hm => ?_⟩
  refine Submodule.span_le (p := (S.comap (LinearMap.lsmul X.A M _)).restrictScalars k) |>.2 (Set.range_subset_iff.2 fun i => ?_) (e.ge ⟨hV, hm⟩)
  simpa [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul] using S.smul_mem _ (b i)

variable [X.Homog I]

namespace Mod
variable {M : X.Mod}

theorem LocalWeakLefschetz.twist (w : M.LocalWeakLefschetz I) (d : X.G) : (M.twist d).LocalWeakLefschetz I := fun g => by simpa only [formalDeg_twist] using w (g + d)

theorem localWeakLefschetz_of_isSum {ι : Type} [Finite ι] {L : ι → X.Mod} {u : ∀ j, L j ⟶ M} {p : ∀ j, M ⟶ L j}
    (h : X.IsSum (fun j => (u j).hom) fun j => (p j).hom) (w : ∀ j, (L j).LocalWeakLefschetz I) : M.LocalWeakLefschetz I := fun g x z => by
  classical
  have := Fintype.ofFinite ι
  choose s a b using fun j => w j g x z
  refine ⟨∏ i, s i, by simpa [x.isPrime.prod_mem_iff], fun F hF => ?_⟩
  choose m e using fun j => b j _ (mapFormal_mem (p j) hF)
  have : ∑ j, (u j).hom ∘ₗ (p j).hom = .id := LinearMap.ext fun m => by simpa [Filter.OrderTop.atTop_eq] using h.sum m
  have : ∑ j, X.mapFormal I (u j).hom (X.mapFormal I (p j).hom F) = F := by simpa [mapFormal_sum, mapFormal_comp] using congr(X.mapFormal I $this F)
  refine ⟨∑ j, (∏ i ∈ Finset.univ.erase j, (s i).val) • u j (m j), ?_⟩
  rw [← this, Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [Form.val_prod, ← Finset.prod_erase_mul _ _ hj, mul_smul, ← map_smul, e]; simp

theorem LocalWeakLefschetz.free (w : X.O.LocalWeakLefschetz I) {ι : Type} [Finite ι] (d : ι → X.G) : (X.free d).LocalWeakLefschetz I :=
  let ⟨_, _, h⟩ := exists_isSum_free X d
  localWeakLefschetz_of_isSum h fun _ => w.twist _

theorem LocalWeakLefschetz.exists_ideal (w : M.LocalWeakLefschetz I) (g : X.G) : ∃ J : Ideal X.A, X.Homog J ∧ Disjoint (X.zeros J) (X.zeros I) ∧
    ∀ a ∈ J, ∀ F ∈ M.formalDeg I g, ∃ m, a • F = X.toFormal M I m := by
  obtain ⟨J, l, h, -, d⟩ := exists_ideal_of_closed (isClosed_zeros I) (J := (X.toFormal M I).range.colon (M.formalDeg I g))
    (by simpa [Submodule.mem_colon, eq_comm, -Subtype.forall] using w g)
  exact ⟨J, h, d.symm, fun a ha F hF => (Submodule.mem_colon.1 (l ha) F hF).imp fun _ => Eq.symm⟩

theorem LocalWeakLefschetz.of_isoOn {N : X.Mod} (w : M.LocalWeakLefschetz I) (f : M ⟶ N) (h : X.IsoOn (X.zeros I) f.hom) : N.LocalWeakLefschetz I := fun g x z =>
  (w g x z).imp fun _ ⟨hs, e⟩ => ⟨hs, h.mapFormal_bijective.2.forall.2 fun F hF =>
    (e F (h.formalEmbedding.mem_iff.1 hF)).elim fun m e => ⟨f m, by rw [← map_smul, e, mapFormal_toFormal]⟩⟩

variable [X.Projective] [Module.Finite X.A M]

variable (M I) in
theorem exists_formal_lift (g : X.G) (n : ℕ) : ∃ (n' : ℕ) (h : n ≤ n'), ∀ u ∈ ((M.modIdeal (I ^ n')).H 0).deg g,
    ∃ F ∈ M.formalDeg I g, F.1 n = X.mapH 0 (Submodule.factorPow I M h) u := by
  let V (n : ℕ) := (M.modIdeal (I ^ n)).cohomologyDegreePart 0 g
  let r {i j} (h : i ≤ j) := X.mapH 0 (Submodule.factorPow I M h)
  have rr {i j l} (h : i ≤ j) (h' : j ≤ l) (u) : r h (r h' u) = r (h.trans h') u := by simp [r, mapH_mapH]
  have mem {i j} (h : i ≤ j) {u} (hu : u ∈ V j) : r h u ∈ V i :=
    (mapH (ofHom (M.modIdeal (I ^ j)) (M.modIdeal (I ^ i)) (Submodule.factorPow I M h) (by rintro g _ ⟨m, h, rfl⟩; exact ⟨m, h, rfl⟩)) 0).map_mem hu
  let Stable (i) (u) := ∀ j (h : i ≤ j), ∃ v ∈ V j, r h v = u
  have stable (i) : ∃ j, ∃ h : i ≤ j, ∀ v ∈ V j, Stable i (r h v) := by
    have : Module.Finite k (V i) := Coherent.finite_H .of_finite 0 g
    obtain ⟨c, e⟩ := Lefschetz₂.exists_stable (V i) (fun c => (V (i + c)).map ((r (Nat.le_add_right i c)).restrictScalars k))
      (by rintro a b l _ ⟨v, hv, rfl⟩; exact ⟨_, mem (by omega) hv, rr ..⟩)
    refine ⟨i + c, by omega, fun v hv j l => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
    exact e _ (mem _ hv) ⟨v, hv, rfl⟩ j
  refine (stable n).imp fun n' ⟨h, e⟩ => ⟨h, fun u hu => ?_⟩
  let T (i) := {w // Stable i w ∧ ∀ l : i ≤ n, w = r (l.trans h) u}
  let low {i} (l : i ≤ n) : T i := ⟨r (l.trans h) u, fun j o => (e u hu (max n j) (by simp)).elim fun v e =>
    ⟨_, mem (le_max_right n j) e.1, by rw [← rr l h, ← e.2, rr, rr]⟩, fun _ => rfl⟩
  have next (i) (w : T i) : ∃ w' : T (i + 1), r i.le_succ w'.1 = w.1 := by
    by_cases l : i + 1 ≤ n
    · exact ⟨low l, (rr ..).trans (w.2.2 (by omega)).symm⟩
    obtain ⟨j, o, e⟩ := stable (i + 1)
    obtain ⟨v, hv, e'⟩ := w.2.1 j (by omega)
    exact ⟨⟨_, e v hv, (absurd · l)⟩, (rr ..).trans e'⟩
  choose next eq using next
  let w (i) : T i := Nat.rec (low n.zero_le) next i
  refine ⟨⟨fun i => (w i).1, fun i j l => ?_⟩, fun i => ?_, (w n).2.2 le_rfl⟩
  · induction j, l using Nat.le_induction with
    | base => simp [Submodule.factorPow, Submodule.factor]
    | succ j l ih => exact (rr l j.le_succ _).symm.trans ((congrArg _ (eq j (w j))).trans ih)
  · obtain ⟨v, hv, e⟩ := (w i).2.1 i le_rfl
    exact show (w i).1 ∈ V i from e ▸ mem _ hv

variable (M) in
theorem weakLef_of_zeros_eq_univ (h : X.zeros I = .univ) : M.LocalWeakLefschetz I := by
  refine LocalWeakLefschetz.of_zeros_eq (I := ⊥) (fun g x _ => ?_) (by simp [h])
  have := Coherent.finite_H (M := M.modIdeal (⊥ ^ 1)) .of_finite 0 g
  refine (x.exists_denominator ((M.modIdeal (⊥ ^ 1)).cohomologyDegreePart 0 g) (X.toH _).range).imp fun s ⟨hs, e⟩ => ⟨hs, fun F hF => ?_⟩
  refine ((Submodule.Quotient.mk_surjective _).exists.1 (e _ (hF 1) ((X.exists_approx F 1 x).imp fun _ ⟨a, _, b⟩ => ⟨a, _, b.symm⟩))).imp fun m e => ?_
  refine sub_eq_zero.1 <| formal_eq_zero_of_near fun n y _ => (X.exists_approx _ (n + 1) y).imp fun t ⟨ht, m', a⟩ => ⟨ht, m', ?_, a.mono n.le_succ⟩
  exact near_mono (by simp) ((a.mono (Nat.le_add_left 1 n)).near (sub_eq_zero.2 e.symm) y)

theorem exists_eq_toFormal {F : X.formal M I} {g : X.G} (hF : F ∈ M.formalDeg I g) {s : X.Form} (h : ∀ n, ∃ m, X.Approx F n s.val m) :
    ∃ m, s.val • F = X.toFormal M I m := by
  choose m a using h
  replace a (n) := X.O.proj_of_mem s.mem ▸ approx_proj hF (a n) s.deg
  obtain ⟨n, e⟩ := Lefschetz₂.exists_stable (M.deg (s.deg + g)) (fun n => (⨅ x : X.Point, x.near (I ^ n • ⊤)).restrictScalars k)
    fun _ _ l => Submodule.restrictScalars_mono _ (iInf_mono fun _ => near_mono (Lefschetz₂.pow_smul_anti l))
  simp only [Submodule.restrictScalars_mem, Submodule.mem_iInf, ← Lefschetz₂.toCohomology_mk_eq_zero_iff] at e
  refine ⟨M.proj (s.deg + g) (m n), smul_eq_toFormal.2 fun i => ((a (max n i)).mono (le_max_right n i)).trans ?_⟩
  simpa [sub_eq_zero] using e _ (sub_mem (M.proj_mem _ (m (max n i))) (M.proj_mem _ (m n)))
    (by simpa [sub_eq_zero] using ((a (max n i)).mono (le_max_left n i)).symm.trans (a n)) i

theorem LocalWeakLefschetz.finite (w : M.LocalWeakLefschetz I) (g : X.G) : Module.Finite k (M.formalDeg I g) := by
  obtain ⟨n, s, e, c⟩ := exists_forms_of_closed (isClosed_zeros I) (w g)
  let φ : X.formal M I →ₗ[k] Fin n → X.formal M I := .pi fun i => (LinearMap.lsmul X.A _ (s i).val).restrictScalars k
  have fg := Submodule.fg_pi fun i => (M.fg_deg ((s i).deg + g)).map ((X.toFormal M I).restrictScalars k)
  refine Module.Finite.iff_fg.2 <| Submodule.fg_of_fg_map_injective φ ?_ (Submodule.FG.of_le (M := Fin n → X.formal M I) fg ?_)
  · exact (injective_iff_map_eq_zero φ).2 fun F h => formal_eq_zero fun x z => (c x z).elim fun i a => ⟨s i, a, congrFun h i⟩
  · rintro _ ⟨F, hF, rfl⟩ i -
    exact (exists_numerator hF (s i).mem (e i F hF)).imp fun _ e => ⟨e.1, e.2.symm⟩

theorem LocalWeakLefschetz.exists_thickening (w : M.LocalWeakLefschetz I) (g : X.G) : ∃ n, ∀ F ∈ M.formalDeg I g, F.1 n = 0 → F = 0 :=
  have := w.finite g
  (Lefschetz₂.exists_stable (M.formalDeg I g) (fun n => (.proj n ∘ₗ (X.formal M I).subtype : _ →ₗ[X.A] _).ker.restrictScalars k)
    fun i j l F (e : F.1 j = 0) => show F.1 i = 0 by rw [← F.2 i j l, e, map_zero]).imp fun _ e F hF h => Subtype.ext (funext (e F hF h))

theorem LocalWeakLefschetz.of_injOn {N : X.Mod} (w : M.LocalWeakLefschetz I) (f : N ⟶ M) (h : X.InjOn (X.zeros I) f.hom) : N.LocalWeakLefschetz I := fun g x z => by
  obtain ⟨s, hs, e⟩ := w g x z
  obtain ⟨t, ht, e'⟩ := x.exists_denominator (M.deg (s.deg + g)) f.hom.range
  refine ⟨t * s, x.isPrime.mul_notMem ht hs, fun F hF => ?_⟩
  obtain ⟨m, hm, e⟩ := exists_numerator (mapFormal_mem f hF) s.mem (e _ (mapFormal_mem f hF))
  exact (e' m hm (near_of_formal ((map_smul ..).trans e) z)).imp fun _ e' => h.formalEmbedding.injective (by simp [mul_smul, e, e'])

end Mod

variable [X.Projective] [X.Integral]

theorem Lefschetz₂.torsionFree_O : ∀ a ∉ X.torsion X.A, ∀ m : X.O, a • m = 0 → m ∈ X.torsion X.O := fun _ h _ e =>
  (Ideal.IsPrime.mem_or_mem_of_mul_eq_zero (I := X.torsion X.A) inferInstance e).resolve_left h

section
variable {M : X.Mod} [Module.Finite X.A M] (h : ∀ a ∉ X.torsion X.A, ∀ m : M, a • m = 0 → m ∈ X.torsion M) {t : X.A}
include h

theorem formalEmbedding_smul (ht : t ∉ X.torsion X.A) : X.FormalEmbedding I (t • .id : M →ₗ[X.A] M) :=
  .of_finite fun x _ m e => mem_torsion_iff_forms.1 (h t ht m e) x

theorem formal_cancel (ht : t ∉ X.torsion X.A) {F G : X.formal M I} (e : t • F = t • G) : F = G :=
  (formalEmbedding_smul h ht).injective (by simpa [mapFormal_smul])

theorem Mod.weakLef_of_denominator (H : ∀ g, ∃ t ∉ X.torsion X.A, ∀ F ∈ M.formalDeg I g, ∃ m, t • F = X.toFormal M I m) : M.LocalWeakLefschetz I := by
  intro g x z
  obtain ⟨t, ht, e⟩ := H g
  obtain ⟨d, ht⟩ := not_forall.1 (mt X.O.mem_of_proj_mem ht)
  let s : X.Form := ⟨d, X.O.proj d t, X.O.proj_mem ..⟩
  refine (x.exists_denominator (M.deg (d + g)) (M.mul s).hom.range).imp fun u ⟨hu, e'⟩ => ⟨hu, fun F hF => ?_⟩
  obtain ⟨m, e⟩ := e F hF
  replace e : s.val • F = _ := smul_eq_toFormal.2 fun n => Mod.approx_proj hF (smul_eq_toFormal.1 e n) d
  have eq : (M.mul s).hom = s.val • .id := rfl
  refine (e' _ (M.proj_mem _ m) (near_of_formal (f := M.mul s) (F := F) (by simpa [eq, mapFormal_smul, -Mod.mul_hom]) z)).imp fun m' e' => ?_
  exact formal_cancel (t := s.val) h ht (by rw [smul_comm, e, ← map_smul, ← e', ← map_smul]; rfl)

theorem Mod.LocalWeakLefschetz.exists_jet (w : M.LocalWeakLefschetz I) (g : X.G) (z : x ∈ X.zeros I) :
    ∃ n, ∀ F ∈ M.formalDeg I g, ∀ a ∉ x.ideal, ∀ m ∈ (x.ideal ^ n • ⊤ : Submodule X.A M), X.Approx F n a m → F = 0 := by
  obtain ⟨s, hs, e⟩ := w g x z
  refine (Lefschetz₂.exists_stable (M.deg (s.deg + g)) (fun n => (x.near (x.ideal ^ n • ⊤)).restrictScalars k)
    fun _ _ l => near_mono (Lefschetz₂.pow_smul_anti l)).imp fun n st F hF a ha m hm r => ?_
  obtain ⟨v, hv, e⟩ := Mod.exists_numerator hF s.mem (e F hF)
  obtain ⟨u, hu, c⟩ : a • v ∈ x.near (x.ideal ^ n • ⊤) := by
    simpa using add_mem (near_mono (Submodule.smul_mono_left (Ideal.pow_right_mono z n)) ((smul_eq_toFormal.1 e n).compat r x))
      (le_near (Submodule.smul_mem _ s.val hm))
  obtain ⟨t, ht, c⟩ := M.near_of_forall (S := ⊥) (I := x.ideal) (m := v) (x := x) (le_refl x.ideal)
    (by simpa using st v hv (M.exists_form_smul_mem hv (x.isPrime.mul_notMem hu ha) (by rwa [mul_smul])))
  exact formal_cancel h (fun c => x.isPrime.mul_notMem ht hs (generic_le x (X.generic_ideal.ge c))) (by simp_all [mul_smul, ← map_smul])

end

theorem WeakLefschetz₃.exists_jet (w : X.WeakLefschetz₃ I) (g : X.G) (z : x ∈ X.zeros I) :
    ∃ n, ∀ F ∈ X.O.formalDeg I g, ∀ a ∉ x.ideal, ∀ m ∈ x.ideal ^ n, X.Approx F n a m → F = 0 := by
  simpa only [smul_eq_mul, Ideal.mul_top] using w.out.exists_jet Lefschetz₂.torsionFree_O g z

theorem exists_formal_of_regular {t m : X.A} (ht : t ∉ X.torsion X.A) (h : ∀ x ∈ X.zeros I, m ∈ x.near (Ideal.span {t})) :
    ∃! F : X.formal X.A I, t • F = X.toFormal _ I m := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ a b => formal_cancel (M := X.O) Lefschetz₂.torsionFree_O ht (a.trans b.symm)
  simpa only [mapFormal_smul, mapFormal_id, LinearMap.smul_apply, LinearMap.id_apply] using
    (formalEmbedding_smul (M := X.O) Lefschetz₂.torsionFree_O ht).exists_preimage (G := X.toFormal _ I m) fun n x z =>
      (h x z).imp fun s e => ⟨e.1, (Ideal.mem_span_singleton.1 e.2).imp fun c e => (approx_toFormal m n s.val).congr (by rw [e]; simp)⟩

theorem weakLef_of_denominator (hZ : (X.zeros I).Nonempty)
    (h : ∀ g, ∃ t ∉ X.torsion X.A, ∀ F ∈ X.O.formalDeg I g, ∃ m, t • F = X.toFormal _ I m) : X.WeakLefschetz₃ I :=
  ⟨hZ, Mod.weakLef_of_denominator Lefschetz₂.torsionFree_O h⟩

theorem WeakLefschetz₃.coherent (w : X.WeakLefschetz₃ I) {M : X.Mod} (c : X.Coherent M)
    (h : ∀ s : X.Form, s.val ∉ X.torsion X.A → ∀ g, ∀ m ∈ M.deg g, s.val • m = 0 → m ∈ X.torsion M) : M.LocalWeakLefschetz I := by
  wlog fin : Module.Finite X.A M generalizing M
  · obtain ⟨S, _, fg, null⟩ := c.exists_homog
    have fin := Module.Finite.iff_fg.2 fg
    exact (this (M := M.sub S) .of_finite (fun s hs g m hm e =>
      (map_mem_torsion_iff S.injective_subtype).1 (h s hs g _ hm (congrArg Subtype.val e))) fin).of_isoOn (M.incl S)
        (.mk (.of_injective S.injective_subtype) (.of_null (by rwa [Mod.incl_hom, S.range_subtype])))
  obtain ⟨n, d, u, e⟩ := M.exists_embedding
  have flat : X.FlatOn {X.generic} M := by
    rintro _ rfl
    let := (IsLocalRing.isField_iff_maximalIdeal_eq (R := X.generic.Ring)).2 (by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_eq_bot_iff_le_ker]
      exact fun a ha => (mem_torsion_iff_forms.1 (X.generic_ideal.le ha) X.generic).elim fun b e =>
        (IsLocalization.map_eq_zero_iff X.generic.ideal.primeCompl ..).2 ⟨⟨b.val, e.1⟩, e.2⟩) |>.toField
    infer_instance
  refine (w.out.free d).of_injOn u (.of_null (M.le_of_homog fun g m hg hm => ?_))
  obtain ⟨s, hs, e⟩ := (Mod.injOn_iff u).1 (e _ flat).1 _ rfl m hm
  exact h s (X.generic_ideal ▸ hs) g m hg e

theorem WeakLefschetz₃.mod (w : X.WeakLefschetz₃ I) (M : X.Mod) [Module.Finite X.A M]
    (h : ∀ a ∉ X.torsion X.A, ∀ m : M, a • m = 0 → m ∈ X.torsion M) : M.LocalWeakLefschetz I := w.coherent .of_finite fun _ hs _ m _ => h _ hs m

theorem weakLef_of_zeros_eq_univ (h : X.zeros I = .univ) : X.WeakLefschetz₃ I := ⟨h ▸ Set.univ_nonempty, X.O.weakLef_of_zeros_eq_univ h⟩

end RamanujanBound.Variety
