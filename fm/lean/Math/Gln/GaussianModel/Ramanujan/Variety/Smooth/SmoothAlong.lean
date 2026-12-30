import Gln.GaussianModel.Ramanujan.Variety.Smooth.LaurentChart
import Gln.GaussianModel.Ramanujan.Variety.Points.Topology

noncomputable section
namespace RamanujanBound.Variety
open Algebra (IsSmoothAt)
variable {k k' : Type} [CommRing k] [CommRing k'] {X Y : Variety k} {I J : Ideal X.A}

theorem SmoothAlong.mono (h : X.SmoothAlong I) (l : X.zeros J ⊆ X.zeros I) : X.SmoothAlong J := fun x hx => h x (l hx)

theorem smoothAlong_of_formallySmooth [Algebra.FormallySmooth k X.A] : X.SmoothAlong I := fun _ _ => inferInstance

theorem Point.comap_mkₐ [X.Homog J] (y : (X.cut J).Point) : y.ideal.comap (Ideal.Quotient.mkₐ k J) = ((X.cutMap J).pt y).ideal := by
  have : X.Homog (y.ideal.comap (X.cutMap J).ring) := .of_mod <| X.O.homog_of_proj fun g a h => by
    rw [Ideal.mem_comap, ← X.O.proj_comm (X.cut J).O (X.cutMap J).ring Function.injective_id fun _ _ => (X.cutMap J).map_mem]
    exact (X.cut J).O.proj_mem_of_mem (S := y.ideal) h g
  exact (core_eq (I := y.ideal.comap (X.cutMap J).ring)).symm

theorem Point.isSmoothAt_of_equiv (x : X.Point) {t : X.A} (ht : t ∉ x.ideal) {S : Type} [CommRing S] [Algebra k S] [Algebra.FormallySmooth k S]
    (e : S ≃ₐ[k] Localization.Away t) : IsSmoothAt k x.ideal := Smoothness.of_away ht (.of_equiv e)

variable [X.Projective]

theorem isSmoothAt_iff_point (q : Ideal X.A) [q.IsPrime] (n : ¬ X.irr ≤ q) :
    Algebra.IsSmoothAt k q ↔ Algebra.IsSmoothAt k (Point.of q n).ideal := by
  obtain ⟨s, hx, h⟩ := (Point.of q n).exists_chart
  exact (h.isSmoothAt_iff (mt (mem_core s.mem).2 hx) (p := (Form.prime hx).asIdeal) (Form.chartIdeal_core q).symm).symm.trans (h.isSmoothAt_iff hx rfl)

theorem Point.isSmoothAt_iff (x : X.Point) : Algebra.IsSmoothAt k x.ideal ↔ ∃ s : X.Form, s.val ∉ x.ideal ∧ Algebra.Smooth k s.Away := by
  refine ⟨fun _ => ?_, fun ⟨s, n, h⟩ => Smoothness.of_away n h.1⟩
  obtain ⟨a, na, h⟩ := IsSmoothAt.exists_notMem_smooth k x.ideal
  obtain ⟨g, hg⟩ := not_forall.1 (mt (X.O.mem_of_proj_mem (S := x.ideal)) na)
  obtain ⟨s, hs, hx⟩ := x.exists_form
  refine ⟨s * ⟨g, _, X.O.proj_mem g a⟩, x.isPrime.mul_notMem hx hg, Algebra.basicOpen_subset_smoothLocus_iff_smooth.1 fun q n => ?_⟩
  refine (isSmoothAt_iff_point q.asIdeal fun l => n (Ideal.mul_mem_right _ _ (l hs))).2 (Smoothness.of_away (fun m => n ?_) h.1)
  exact Ideal.mul_mem_left _ _ (core_le (X.O.proj_mem_of_mem (S := X.core q.asIdeal) m g))

theorem Point.exists_smooth_chart (x : X.Point) (h : IsSmoothAt k x.ideal) : ∃ s : X.Form, s.val ∉ x.ideal ∧ s.IsChart ∧ Algebra.Smooth k s.Chart := by
  obtain ⟨s, hs, c⟩ := x.exists_chart
  obtain ⟨t, ht, h⟩ := x.isSmoothAt_iff.1 h
  exact ⟨s * t, x.isPrime.mul_notMem hs ht, c.mul t, (c.mul t).smooth_iff.2 fun y n => Smoothness.of_away (mt (y.ideal.mul_mem_left _) n) h.1⟩

theorem isOpen_smooth : IsOpen {x : X.Point | Algebra.IsSmoothAt k x.ideal} := (Algebra.isOpen_smoothLocus (R := k)).preimage continuous_toSpec

theorem smoothAlong_of_isMax (h : ∀ x ∈ X.zeros I, IsMax x → Algebra.IsSmoothAt k x.ideal) : X.SmoothAlong I := fun x hx => by
  obtain ⟨y, l, m⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ => True) x trivial
  exact Smoothness.of_le (h y (mem_zeros_of_le hx l) fun _ => m.2 trivial) l

theorem Map.isSmoothAt_comap {Y : Variety k'} (f : Map Y X) (y : Y.Point) : IsSmoothAt k (y.ideal.comap f.ring) ↔ IsSmoothAt k (f.pt y).ideal :=
  isSmoothAt_iff_point ..

theorem SmoothAlong.isSmoothAt [X.Homog I] (h : X.SmoothAlong I) {q : Ideal X.A} [q.IsPrime] (n : ¬ X.irr ≤ q) (l : I ≤ q) : IsSmoothAt k q :=
  (isSmoothAt_iff_point q n).2 (h _ (le_core.2 l))

theorem SmoothAlong.isSmoothAt_comap [X.Homog I] (h : X.SmoothAlong I) {Y : Variety k'} (f : Map Y X) {y : Y.Point} (hy : I.map f.ring ≤ y.ideal) :
    IsSmoothAt k (y.ideal.comap f.ring) := h.isSmoothAt (f.irr_not_le y) (Ideal.map_le_iff_le_comap.1 hy)

theorem SmoothAlong.prod [Y.Projective] {J : Ideal Y.A} [X.Homog I] [Y.Homog J] (h : X.SmoothAlong I) (h' : Y.SmoothAlong J) :
    (X.prod Y).SmoothAlong (I.map (X.fst Y).ring ⊔ J.map (X.snd Y).ring) := fun z hz =>
  have : Ideal.IsPrime (α := TensorProduct k X.A Y.A) z.ideal := z.isPrime
  Smoothness.tensor (B := X.A) (A := Y.A) (q := z.ideal) (h.isSmoothAt_comap (X.fst Y) (sup_le_iff.1 ((mem_zeros _).1 hz)).1) (h'.isSmoothAt_comap (X.snd Y) (sup_le_iff.1 ((mem_zeros _).1 hz)).2)

theorem SmoothAlong.extend [X.Homog I] (h : X.SmoothAlong I) (K : Type) [CommRing K] [Algebra k K] :
    (X.extend K).SmoothAlong (I.map (X.extendMap K).ring) := fun z hz =>
  have : Ideal.IsPrime (α := TensorProduct k K X.A) z.ideal := z.isPrime
  Smoothness.baseChange (k := k) (B := K) (A := X.A) (q := z.ideal) (h.isSmoothAt_comap (X.extendMap K) hz)

namespace Map
variable (f : Map Y X) [f.Linear] {y : Y.Point}

theorem isSmoothAt (hf : ((algebraMap Y.A y.Ring).comp f.ring).FormallySmooth) (h : IsSmoothAt k (f.pt y).ideal) : IsSmoothAt k y.ideal := by
  let := f.alg.toAlgebra
  have := IsScalarTower.of_algHom f.alg
  exact Smoothness.comp (A := X.A) ((f.isSmoothAt_comap y).2 h) (RingHom.formallySmooth_algebraMap.1 hf)

theorem isSmoothAt_of_equiv {t : Y.A} (ht : t ∉ y.ideal) {S : Type} [CommRing S] [Algebra X.A S] [Algebra.FormallySmooth X.A S]
    (e : S ≃+* Localization.Away t) (he : ∀ a, e (algebraMap X.A S a) = algebraMap Y.A _ (f.ring a)) (h : IsSmoothAt k (f.pt y).ideal) :
    IsSmoothAt k y.ideal := by
  let := f.alg.toAlgebra
  have := IsScalarTower.of_algHom f.alg
  exact Smoothness.comp (A := X.A) ((f.isSmoothAt_comap y).2 h) (Smoothness.of_away ht (.of_equiv (.ofRingEquiv (f := e) he)))

end Map

theorem SmoothAlong.of_map [X.Homog I] (h : X.SmoothAlong I) (f : Map Y X) [f.Linear]
    (hf : ∀ y ∈ Y.zeros (I.map f.ring), ((algebraMap Y.A y.Ring).comp f.ring).FormallySmooth) : Y.SmoothAlong (I.map f.ring) :=
  fun y hy => f.isSmoothAt (hf y hy) (h _ (f.le_pt.2 hy))

theorem isSmoothAt_cut_iff [X.Homog J] {y : (X.cut J).Point} {x : X.Point} (e : (X.cutMap J).pt y = x) (h : IsSmoothAt k x.ideal) :
    IsSmoothAt k y.ideal ↔ ∀ a ∈ J, Smoothness.Critical k x.ideal a → ∃ b ∉ x.ideal, b * a ∈ x.ideal * J := by
  have := Smoothness.criterion (q := y.ideal) (X.cutMap J).alg Ideal.Quotient.mk_surjective (IsNoetherian.noetherian _) (y.comap_mkₐ.trans (congrArg _ e)) h
  simpa only [← RingHom.mem_ker (f := (X.cutMap J).alg), show RingHom.ker (X.cutMap J).alg = J from Ideal.mk_ker] using this

theorem isSmoothAt_cut [X.Homog J] {y : (X.cut J).Point} {x : X.Point} (e : (X.cutMap J).pt y = x) (h : IsSmoothAt k x.ideal) {ι : Type} [Fintype ι]
    {t : ι → X.A} (mem : ∀ i, t i ∈ J) (span : ∀ a ∈ J, ∃ b ∉ x.ideal, b * a ∈ Ideal.span (.range t)) (i : Smoothness.Independent k x.ideal t) :
    IsSmoothAt k y.ideal :=
  i.isSmoothAt (q := y.ideal) (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective (IsNoetherian.noetherian _) (e ▸ y.comap_mkₐ) h
    (fun i => Ideal.Quotient.eq_zero_iff_mem.2 (mem i)) fun a m => span a (Ideal.Quotient.eq_zero_iff_mem.1 m)

theorem SmoothAlong.cut_of_independent [X.Homog J] {ι : Type} [Fintype ι] {t : ι → X.A} (e : Ideal.span (.range t) = J) (h : X.SmoothAlong (I ⊔ J))
    (n : ∀ x ∈ X.zeros (I ⊔ J), Smoothness.Independent k x.ideal t) : (X.cut J).SmoothAlong (I.map (X.cutMap J).ring) := fun y hy => by
  have : (X.cutMap J).pt y ∈ X.zeros (I ⊔ J) := by
    rw [mem_zeros, ← y.comap_mkₐ]
    exact sup_le (Ideal.map_le_iff_le_comap.1 hy) (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _))
  exact isSmoothAt_cut rfl (h _ this) (fun i => e ▸ Ideal.subset_span ⟨i, rfl⟩) (fun a m => ⟨1, Ideal.one_notMem _, by simpa [e]⟩) (n _ this)

theorem SmoothAlong.cut (t : X.Form) (h : X.SmoothAlong (I ⊔ .span {t.val}))
    (n : ∀ x ∈ X.zeros I, t.val ∈ x.ideal → ∃ D : Derivation k X.A x.ideal.ResidueField, D t.val ≠ 0) :
    (X.cut (.span {t.val})).SmoothAlong (I.map (X.cutMap _).ring) := by
  refine h.cut_of_independent (t := fun _ : Unit => t.val) (by simp) fun x hx c hc i => ?_
  obtain ⟨D, hD⟩ := n x (sup_le_iff.1 (X.mem_zeros.1 hx)).1 (hx (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  simpa [Algebra.smul_def, hD] using hc D

end RamanujanBound.Variety
