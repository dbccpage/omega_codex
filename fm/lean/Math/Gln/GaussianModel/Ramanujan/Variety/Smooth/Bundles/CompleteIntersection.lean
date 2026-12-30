import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.LocalBases
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.ReesQuasiRegular
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions

noncomputable section
namespace RamanujanBound.Variety
open RingTheory.Sequence Bundles Topology TensorProduct
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {x : X.Point} {I J : Ideal X.A} {a s : X.A}

namespace Point

theorem algebraMap_mem_map : algebraMap X.A x.Ring a ∈ I.map (algebraMap X.A x.Ring) ↔ ∃ b ∉ x.ideal, b * a ∈ I :=
  IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl ..

theorem regular_concat {l : List X.A} : IsWeaklyRegular x.Ring (l ++ [s]) ↔
    IsWeaklyRegular x.Ring l ∧ ∀ a, s * a ∈ Ideal.ofList l → ∃ b ∉ x.ideal, b * a ∈ Ideal.ofList l := by
  rw [← isWeaklyRegular_map_algebraMap_iff x.Ring, List.map_append, List.map_singleton, isWeaklyRegular_concat,
    isWeaklyRegular_map_algebraMap_iff, ← Ideal.map_ofList]
  refine and_congr_right' ⟨fun h a m => algebraMap_mem_map.1 (h _ (map_mul (algebraMap X.A x.Ring) .. ▸ Ideal.mem_map_of_mem _ m)), fun h z => ?_⟩
  obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq x.ideal.primeCompl z
  simp only [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mem_iff, algebraMap_mem_map]
  rintro ⟨b, n, m⟩
  obtain ⟨c, n', m⟩ := h (b * a) (by rwa [mul_left_comm])
  exact ⟨_, x.isPrime.mul_notMem n' n, by rwa [mul_assoc]⟩

theorem regular_perm [IsNoetherianRing X.A] {l l' : List X.A} (h : IsWeaklyRegular x.Ring l) (e : l.Perm l') (m : ∀ a ∈ l, a ∈ x.ideal) :
    IsWeaklyRegular x.Ring l' := by
  rw [← isWeaklyRegular_map_algebraMap_iff x.Ring] at h ⊢
  exact IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal h (e.map _)
    (List.forall_mem_map.2 fun a h => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ x.ideal a).2 (m a h))

theorem eventually_mul_mem [IsNoetherianRing X.A] (h : ∀ a ∈ J, ∃ b ∉ x.ideal, b * a ∈ I) : ∀ᶠ y in 𝓝 x, ∀ a ∈ J, ∃ b ∉ y.ideal, b * a ∈ I := by
  have (y : X.Point) : (∀ a ∈ J, ∃ b ∉ y.ideal, b * a ∈ I) ↔ y ∉ X.supp (J ⧸ Submodule.comap J.subtype I) := by
    simp [notMem_supp, (Submodule.Quotient.mk_surjective _).forall, ← Submodule.Quotient.mk_smul]
  simp only [this] at h ⊢
  exact (isClosed_supp _).isOpen_compl.mem_nhds h

namespace Equations
variable {l : List X.Form} (h : x.Equations J l)
include h

theorem le : .ofList (l.map Form.val) ≤ J := Ideal.span_le.2 (List.forall_mem_map.2 h.mem)

theorem map_eq : .ofList ((l.map Form.val).map (algebraMap X.A x.Ring)) = J.map (algebraMap X.A x.Ring) := by
  rw [← Ideal.map_ofList]
  exact (Ideal.map_mono h.le).antisymm (Ideal.map_le_iff_le_comap.2 fun a m => algebraMap_mem_map.2 (h.span a m))

theorem spread [IsNoetherianRing X.A] : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ y : X.Point, s.val ∉ y.ideal → y.Equations J l := by
  have r (l : List X.A) (h : IsWeaklyRegular x.Ring l) : ∀ᶠ y in 𝓝 x, IsWeaklyRegular y.Ring l := by
    induction l using List.reverseRec with
    | nil => simp
    | append_singleton l s ih =>
      simp only [regular_concat] at h ⊢
      exact (ih h.1).and (eventually_mul_mem (J := Submodule.comap (LinearMap.mulLeft X.A s) (Ideal.ofList l)) h.2)
  obtain ⟨U, p, o, m⟩ := eventually_nhds_iff.1 ((r _ h.regular).and (eventually_mul_mem h.span))
  obtain ⟨s, -, n, le⟩ := exists_chart o m
  exact ⟨s, n, fun y n => ⟨h.mem, (p y (le n)).1, (p y (le n)).2⟩⟩

theorem perm [IsNoetherianRing X.A] (hx : x ∈ X.zeros J) {l' : List X.Form} (e : l.Perm l') : x.Equations J l' :=
  ⟨fun s m => h.mem s (e.mem_iff.2 m), regular_perm h.regular (e.map _) (List.forall_mem_map.2 fun s m => hx (h.mem s m)),
    by simpa only [Ideal.ofList, (e.map _).mem_iff] using h.span⟩

theorem exchange [IsNoetherianRing X.A] (hx : x ∈ X.zeros J) {t : X.Form} (ht : t.val ∈ J) (n : ∀ b ∉ x.ideal, b * t.val ∉ x.ideal * J) :
    ∃ l', x.Equations J (t :: l') ∧ l'.length + 1 = l.length := by
  have find (l : List X.Form) : ∀ a ∈ Ideal.ofList (l.map Form.val), (∀ s ∈ l, s.val ∈ J) → a ∉ x.ideal * J →
      ∃ s l', l.Perm (l' ++ [s]) ∧ ∃ c ∉ x.ideal, ∃ z ∈ Ideal.ofList (l'.map Form.val), c * s.val + z = a := by
    induction l with
    | nil => simp
    | cons s l ih =>
      intro a ha m n
      obtain ⟨c, z, hz, rfl⟩ := Ideal.mem_span_singleton_sup.1 ((Ideal.ofList_cons ..).le ha)
      by_cases hc : c ∈ x.ideal
      · obtain ⟨u, l', p, d, hd, w, hw, rfl⟩ := ih z hz (by grind) fun h => n (add_mem (Ideal.mul_mem_mul hc (m s (by simp))) h)
        exact ⟨u, s :: l', p.cons s, d, hd, _, (Ideal.ofList_cons ..).ge (Ideal.mem_span_singleton_sup.2 ⟨c, w, hw, rfl⟩), by ring⟩
      · exact ⟨s, l, (List.perm_append_singleton ..).symm, c, hc, z, hz, rfl⟩
  obtain ⟨b, hb, m⟩ := h.span _ ht
  obtain ⟨s, l', p, c, hc, z, hz, e⟩ := find l _ m h.mem (n b hb)
  obtain ⟨mem, r, sp⟩ := h.perm hx p
  refine ⟨l', .perm ⟨by grind, ?_, fun a ha => ?_⟩ hx (List.perm_append_singleton ..), by simp [p.length_eq]⟩
  · simp only [List.map_append, List.map_singleton, regular_concat] at r ⊢
    refine ⟨r.1, fun a m => ?_⟩
    obtain ⟨d, hd, m⟩ := r.2 (c * a) (by convert sub_mem (Ideal.mul_mem_left _ b m) (Ideal.mul_mem_left _ a hz) using 1; linear_combination a * e)
    exact ⟨_, x.isPrime.mul_notMem hd hc, by rwa [mul_assoc]⟩
  · simp only [List.map_append, List.map_singleton, Ideal.ofList_append, Ideal.ofList_singleton, sup_comm _ (Ideal.span {_}),
      Ideal.mem_span_singleton_sup] at sp ⊢
    obtain ⟨d, hd, u, w, hw, f⟩ := sp a ha
    exact ⟨_, x.isPrime.mul_notMem hc hd, u * b, _, sub_mem (Ideal.mul_mem_left _ c hw) (Ideal.mul_mem_left _ u hz), by linear_combination c * f - u * e⟩

theorem exists_isoOn_pow (n : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (u : (ι → X.A) →ₗ[X.A] ↥(J ^ n)), Fintype.card ι = l.length.multichoose n ∧
    ∀ (Q : Type) [AddCommGroup Q] [Module X.A Q], (∀ a ∈ J, ∀ q : Q, a • q = 0) → X.IsoOn {x} (u.lTensor Q) := by
  obtain ⟨ι, _, v, c, m, b⟩ := exists_basisMod (algebraMap X.A x.Ring) (List.forall_mem_map.2 h.mem)
    ((isWeaklyRegular_map_algebraMap_iff ..).2 h.regular) n
  rw [h.map_eq] at b
  let u := Fintype.linearCombination X.A fun i => (⟨v i, m i⟩ : ↥(J ^ n))
  have val (c) : (u c).1 = ∑ i, c i * v i := by simp [u, Fintype.linearCombination_apply]
  refine ⟨ι, _, u, by simpa using c, fun Q _ _ z => ?_⟩
  have s : X.SurjOn {x} u := surjOn_point.2 fun a => by
    obtain ⟨t, n, m⟩ := (algebraMap_mem_map (x := x) (I := .span (.range v)) (a := a)).1 <| by
      rw [Ideal.map_span, ← Set.range_comp, b.span, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ a.2
    exact ⟨t, n, (Ideal.mem_span_range_iff_exists_fun.1 m).imp fun c e => Subtype.ext ((val c).trans e)⟩
  have e : X.ExactOn {x} (u.ker ⊓ J • ⊤).subtype u := (exactOn_iff fun m => m.2.1).2 <| by
    classical
    rintro y (rfl : y = x) c z
    choose t n m using fun i => algebraMap_mem_map.1 <|
      b.indep (algebraMap X.A y.Ring ∘ c) (by simpa [val] using congr(algebraMap X.A y.Ring ($z).1)) i
    refine ⟨∏ i, t i, y.ideal.primeCompl.prod_mem fun i _ => n i, ⟨_, u.ker.smul_mem _ z, ?_⟩, rfl⟩
    rw [pi_eq_sum_univ (_ • c)]
    exact sum_mem fun i hi => Submodule.smul_mem_smul (J.mem_of_dvd (mul_dvd_mul_right (Finset.dvd_prod_of_mem t hi) _) (m i)) trivial
  refine .mk ((exactOn_zero_left _).1 (?_ : X.ExactOn {x} (0 : Q ⊗[X.A] ↥(u.ker ⊓ J • ⊤) →ₗ[X.A] _) _)) (s.lTensor Q)
  convert e.lTensor Q s
  refine TensorProduct.ext' fun q c => Eq.symm (?_ : q ⊗ₜ c.1 = 0)
  exact Submodule.smul_induction_on c.2.2 (fun a m c _ => by rw [← smul_tmul, z a m, zero_tmul]) fun _ _ p q => by simp [tmul_add, p, q]

theorem flat_pull (f : Map Y X) {y : Y.Point} (le : y.ideal.comap f.ring ≤ x.ideal) (z : ∀ a ∈ J, f.ring a = 0) (n : ℕ) :
    Module.Flat y.Ring (y.Stalk (f.Pull ↥(J ^ n))) ∧ y.freeRank (f.Pull ↥(J ^ n)) = (l.length + n - 1).choose n := by
  obtain ⟨ι, _, u, c, i⟩ := h.exists_isoOn_pow n
  let _ := f.ring.toAlgebra
  replace i := i Y.A fun a m q => mul_eq_zero_of_left (z a m) q
  have e (a : X.A) (N : Type) [AddCommGroup N] [Module X.A N] := algebraMap_smul (M := Y.A ⊗[X.A] N) Y.A a
  have j : Y.IsoOn {y} (f.pullLin u) := .mk
    (injOn_point.2 fun m z => (injOn_point.1 i.inj m z).elim fun a p => ⟨f.ring a, fun m => p.1 (le m), (e a _ m).trans p.2⟩)
    (surjOn_point.2 fun m => (surjOn_point.1 i.surj m).elim fun a p => ⟨f.ring a, fun m => p.1 (le m), p.2.imp fun _ p => p.trans (e a _ m).symm⟩)
  let b : Module.Basis ι Y.A (f.Pull (ι → X.A)) := (Pi.basisFun X.A ι).baseChange Y.A
  have := Module.Free.of_basis b
  exact ⟨j.flatOn_iff.1 flatOn_of_flat y rfl, by rw [← j.freeRank_eq rfl, y.freeRank_basis b, c, Nat.multichoose_eq]⟩

end Equations

theorem Equations.cut {t : X.Form} {l : List X.Form} {y : (X.cut (.span {t.val})).Point} (h : ((X.cutMap _).pt y).Equations J (t :: l)) :
    y.Equations (J.map (X.cutMap _).ring) (l.map (X.cutMap _).form) := by
  let f := X.cutMap (.span {t.val})
  have su : Function.Surjective f.ring := Ideal.Quotient.mk_surjective
  have key (l : List X.Form) (a) : f.ring a ∈ Ideal.ofList ((l.map f.form).map Form.val) ↔ a ∈ Ideal.ofList ((t :: l).map Form.val) := by
    rw [show (l.map f.form).map Form.val = (l.map Form.val).map f.ring by rw [List.map_map, List.map_map]; rfl, ← Ideal.map_ofList,
      List.map_cons, Ideal.ofList_cons, sup_comm]
    exact Ideal.mem_quotient_iff_mem_sup
  have loc {l : List X.Form} {a} (h : ∃ b ∉ (f.pt y).ideal, b * a ∈ Ideal.ofList ((t :: l).map Form.val)) :
      ∃ b ∉ y.ideal, b * f.ring a ∈ Ideal.ofList ((l.map f.form).map Form.val) :=
    h.elim fun b e => ⟨f.ring b, fun m => e.1 ((ideal_pt_cut (y := y)).ge m), (key ..).2 e.2⟩
  refine ⟨List.forall_mem_map.2 fun s m => Ideal.mem_map_of_mem _ (h.mem s (by simp [m])), ?_, fun a m => ?_⟩
  · replace h := h.regular
    induction l using List.reverseRec with
    | nil => exact .nil ..
    | append_singleton l s ih =>
      rw [← List.cons_append] at h
      simp only [List.map_append] at h ⊢
      replace h := regular_concat.1 h
      exact (regular_concat (s := f.ring s.val)).2 ⟨ih h.1, su.forall.2 fun a m => loc (h.2 a ((key ..).1 m))⟩
  · obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ su).1 m
    exact loc (h.span a ha)

end Point
end RamanujanBound.Variety
