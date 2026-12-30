import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.Ideal

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open GaussianCohomology RamanujanBound RamanujanBound.Variety RamanujanBound.Bundles Function GaussianFoundations.Laurent ClassSpace RingTheory.Sequence Ideal

theorem exists_flat_lift {R S : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing S] [Nontrivial S] {π : R →+* S} (s : Surjective π) {p : R}
    (ker : RingHom.ker π = span {p}) (reg : ∀ a, p * a = 0 → a = 0) {J : Ideal R} {l : List S} (h : IsWeaklyRegular S l) (e : J.map π = ofList l) :
    ∃ I ≤ J, J ≤ I ⊔ span {p} ∧ ∀ (n : ℕ) a, p * a ∈ I ^ n → a ∈ I ^ n := by
  by_cases top : J = ⊤
  · exact ⟨J, le_rfl, le_sup_left, by simp [top, top_pow]⟩
  obtain ⟨l, rfl⟩ := (Set.range_list_map fun a : J => π a).ge fun a m =>
    have ⟨b, m, e⟩ := (mem_map_iff_of_surjective π s).1 (e.ge (subset_span m)); ⟨⟨b, m⟩, e⟩
  replace ⟨l, mem, h, e⟩ : ∃ l : List R, (∀ a ∈ l, a ∈ J) ∧ IsWeaklyRegular S (l.map π) ∧ J.map π = ofList (l.map π) :=
    ⟨l.map Subtype.val, by simp +contextual, by rw [List.map_map]; exact ⟨h, e⟩⟩
  have comap (l : List R) : (ofList (l.map π)).comap π = ofList (p :: l) := by rw [← map_ofList, comap_map_of_surjective' π s, ker, ofList_cons, sup_comm]
  refine ⟨ofList l, span_le.2 mem, (map_le_iff_le_comap.1 e.le).trans (by rw [comap, ofList_cons, sup_comm]), ?_⟩
  replace h : IsWeaklyRegular R (p :: l) := by
    clear mem e
    induction l using List.reverseRecOn with
    | nil => exact (isWeaklyRegular_concat (l := [])).2 ⟨.nil .., by simpa⟩
    | append_singleton l a ih =>
      rw [List.map_append, List.map_singleton, isWeaklyRegular_concat] at h
      exact (isWeaklyRegular_concat (l := p :: l)).2 ⟨ih h.1, fun b => by simpa only [← comap, mem_comap, map_mul] using h.2 (π b)⟩
  obtain ⟨h, one⟩ := isWeaklyRegular_concat.1 (IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal h (List.perm_append_singleton p l).symm
    (List.forall_mem_cons.2 ⟨IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top π) (ker.ge (mem_span_singleton_self p)), fun a m => IsLocalRing.le_maximalIdeal top (mem a m)⟩))
  refine Nat.rec (by simp) fun n ih => ?_
  obtain ⟨_, _, v, -, -, b⟩ := exists_basisMod (.id R) mem (by simpa) n
  rw [RingHom.coe_id, List.map_id] at b
  exact pow_succ' (ofList l) n ▸ b.cancel one ih

variable {A k : Type} [CommRing A] [Field k] {X : Variety A} {Y : Variety k} {ρ : Map Y X} {p : A} {E F G : X.Mod}

variable (ρ p) in
structure Reduces : Prop where
  surj : Surjective ρ.ring
  zero {f} : ρ.ring f = 0 ↔ ∃ g, p • g = f
  inj : Injective ρ.deg
  flat (f : X.A) : p • f = 0 → f = 0

variable (ρ p) in
abbrev Clean (E : X.Mod) : Prop := X.InjOn (.range ρ.pt) (LinearMap.lsmul X.A E (algebraMap A _ p))

theorem clean_iff : Clean ρ p E ↔ ∀ y (m : E), p • m = 0 → ∃ a ∉ (ρ.pt y).ideal, a • m = 0 := by simp [Clean, injOn_iff]

theorem Clean.tensor (c : Clean ρ p E) (b : X.FlatOn .univ F) : Clean ρ p (E.tensor F) := by
  convert c.rTensor (b.mono (Set.subset_univ _)) using 1
  exact TensorProduct.ext' fun _ _ => rfl

theorem Clean.sub (c : Clean ρ p F) {u : E →ₗ[X.A] F} (i : X.InjOn .univ u) : Clean ρ p E := clean_iff.2 fun y m z => by
  obtain ⟨a, na, e⟩ := clean_iff.1 c y (u m) (by rw [← u.map_smul_of_tower, z, map_zero])
  obtain ⟨b, nb, e⟩ := injOn_iff.1 i (ρ.pt y) trivial (a • m) (by simpa)
  exact ⟨_, (ρ.pt y).isPrime.mul_notMem nb na, by rwa [mul_smul]⟩

theorem Clean.ext {u : E ⟶ F} {v : F ⟶ G} (s : X.ShortExact u.hom v.hom) (z : ∀ m, v (u m) = 0) (a : Clean ρ p E) (c : Clean ρ p G) : Clean ρ p F := clean_iff.2 fun y m e => by
  obtain ⟨b, nb, e₁⟩ := clean_iff.1 c y (v m) (by rw [← v.hom.map_smul_of_tower, e, map_zero])
  obtain ⟨d, nd, n, e₂⟩ := (exactOn_iff z).1 (s.exactOn (S := .univ)) (ρ.pt y) trivial (b • m) (by simpa)
  obtain ⟨f, nf, e₃⟩ := injOn_iff.1 (s.injOn (S := .univ)) (ρ.pt y) trivial (p • n) (by simp [e₂, smul_comm p, e])
  obtain ⟨g, ng, e₄⟩ := clean_iff.1 a y (f • n) (by rwa [smul_comm])
  exact ⟨g * (f * (d * b)), by simp [(ρ.pt y).isPrime.mul_mem_iff_mem_or_mem, nb, nd, nf, ng], by simpa [mul_smul, e₂] using congr(u $e₄)⟩

namespace Reduces
variable (H : Reduces ρ p)
include H

theorem mem_pt {y a} : a ∈ (ρ.pt y).ideal ↔ ρ.ring a ∈ y.ideal := by
  refine ⟨fun m => core_le (I := y.ideal.comap ρ.ring) m, fun m => X.O.mem_of_proj_mem fun g => (ρ.mem_pt (X.O.proj_mem g a)).2 ?_⟩
  rw [← X.O.proj_comm Y.O ρ.ring H.inj fun _ _ => ρ.map_mem]
  exact Y.O.proj_mem_of_mem m _

theorem ker : RingHom.ker ρ.ring = span {algebraMap A _ p} := by ext; simp [H.zero, mem_span_singleton', Algebra.smul_def, mul_comm]

theorem toPull_eq_zero {m : E} : ρ.toPull E m = 0 ↔ ∃ n, p • n = m := by
  rw [← LinearMap.mem_ker, ρ.ker_toPull H.surj, H.ker, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]; simp

theorem injOn {u : E ⟶ F} {v : F ⟶ G} (s : X.ShortExact u.hom v.hom) (z : ∀ m, v (u m) = 0) (c : Clean ρ p G) : Y.InjOn .univ (ρ.pullMap u).hom := injOn_iff.2 fun y _ m e => by
  obtain ⟨m, rfl⟩ := ρ.toPull_surjective H.surj E m
  obtain ⟨w, e⟩ := H.toPull_eq_zero (m := u m).1 e
  obtain ⟨b, nb, e₁⟩ := clean_iff.1 c y (v w) (by rw [← v.hom.map_smul_of_tower, e, z])
  obtain ⟨d, nd, n, e₂⟩ := (exactOn_iff z).1 (s.exactOn (S := .univ)) (ρ.pt y) trivial (b • w) (by simpa)
  obtain ⟨f, nf, e₃⟩ := injOn_iff.1 (s.injOn (S := .univ)) (ρ.pt y) trivial (p • n - d • b • m) (by simp [e₂, smul_comm p, e])
  refine ⟨ρ.ring (f * (d * b)), H.mem_pt.not.1 (by simp [(ρ.pt y).isPrime.mul_mem_iff_mem_or_mem, nb, nd, nf]),
    ((ρ.toPull E).map_smulₛₗ ..).symm.trans (H.toPull_eq_zero.2 ⟨f • n, ?_⟩)⟩
  simpa [smul_sub, sub_eq_zero, mul_smul, smul_comm p] using e₃

variable [IsNoetherianRing X.A]

theorem ord_add [Y.Projective] (R : Type) [OpField R] [Algebra k R] {u : E ⟶ F} {v : F ⟶ G} (s : X.ShortExact u.hom v.hom) (z : ∀ m, v (u m) = 0) (c : Clean ρ p G)
    (fin : X.Coherent F) : ord R (ρ.pull F) = ord R (ρ.pull E) + ord R (ρ.pull G) :=
  (isAdditive_ord R).of_exactOn ⟨fin.pull ρ, le_top⟩ (ρ.pullMap u) (ρ.pullMap v) (H.injOn s z c) ((s.exactOn (S := .univ)).pull ρ (s.surjOn _)) ((s.surjOn (S := .univ)).pull ρ)

variable {J : Ideal X.A} {K : Ideal Y.A} (lci : Y.IsLocalCompleteIntersection K) (near : ∀ y : Y.Point, (J.map ρ.ring).map (algebraMap _ y.Ring) = K.map (algebraMap _ y.Ring))
include lci near

theorem exists_flat (y : Y.Point) : letI φ := algebraMap X.A (ρ.pt y).Ring
    ∃ I ≤ J.map φ, J.map φ ≤ I ⊔ span {φ (algebraMap A _ p)} ∧ ∀ (n : ℕ) a, φ (algebraMap A _ p) * a ∈ I ^ n → a ∈ I ^ n := by
  have eq : (ρ.pt y).ideal.primeCompl.map ρ.ring = y.ideal.primeCompl :=
    (congrArg _ (SetLike.ext fun _ => H.mem_pt.not)).trans (Submonoid.map_comap_eq_of_surjective H.surj y.ideal.primeCompl)
  obtain ⟨l, reg, e⟩ : ∃ l : List y.Ring, IsWeaklyRegular y.Ring l ∧ K.map (algebraMap _ y.Ring) = ofList l := by
    by_cases m : y ∈ Y.zeros K
    · obtain ⟨l, e⟩ := lci y m
      exact ⟨_, (isWeaklyRegular_map_algebraMap_iff y.Ring _ _).2 e.regular, (((Ideal.map_le_iff_le_comap (f := algebraMap _ y.Ring)).2 fun a m => mem_comap.2 (Point.algebraMap_mem_map.2 (e.span a m))).antisymm (Ideal.map_mono e.le)).trans (map_ofList ..)⟩
    · exact ⟨[1], by simpa using IsSMulRegular.one y.Ring, by simpa using IsLocalization.AtPrime.map_eq_top_of_not_le (S := y.Ring) m⟩
  refine exists_flat_lift (π := IsLocalization.map y.Ring ρ.ring (Submonoid.map_le_iff_le_comap.1 eq.le)) (fun a => ?_)
    (by rw [IsLocalization.ker_map _ _ eq, H.ker, map_span, Set.image_singleton]) (fun a z => ?_) reg (by rw [Ideal.map_map, IsLocalization.map_comp, ← Ideal.map_map, near, e])
  · obtain ⟨a, ⟨s, m⟩, rfl⟩ := IsLocalization.exists_mk'_eq y.ideal.primeCompl a
    obtain ⟨⟨a, rfl⟩, s, n, rfl⟩ := H.surj a, eq.ge m
    exact ⟨IsLocalization.mk' _ a (⟨s, n⟩ : (ρ.pt y).ideal.primeCompl), IsLocalization.map_mk' ..⟩
  · exact (IsLocalization.nonZeroDivisors_le_comap (ρ.pt y).ideal.primeCompl (ρ.pt y).Ring
      (mem_nonZeroDivisors_iff_left.2 fun f z => H.flat f ((Algebra.smul_def ..).trans z))).1 a z

theorem clean_pow [X.Homog J] (h : ∀ y f, p • f ∈ J → ∃ a ∉ (ρ.pt y).ideal, a * f ∈ J) (n : ℕ) : Clean ρ p (X.O.quot (J ^ n)) := clean_iff.2 fun y => by
  obtain ⟨I, le, ge, reg⟩ := H.exists_flat lci near y
  obtain rfl : I = J.map (algebraMap ..) := le.antisymm <| Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson _) fun a m => by
    obtain ⟨b, c, mc, rfl⟩ := mem_span_singleton_sup.1 ((ge.trans_eq (sup_comm ..)) m)
    refine add_mem (mem_sup_right (mul_mem_mul_rev ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ (ρ.pt y).ideal _).2 (H.mem_pt.2 ?_)) ?_)) (mem_sup_left mc)
    · exact (H.ker.ge (mem_span_singleton_self _) : ρ.ring _ = 0) ▸ zero_mem _
    replace m := (Submodule.add_mem_iff_left _ (le mc)).1 m
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq (ρ.pt y).ideal.primeCompl b
    rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mem_map_algebraMap_iff] at m
    obtain ⟨u, nu, m⟩ := m
    obtain ⟨v, nv, m⟩ := h y (u * b) (by rwa [Algebra.smul_def, mul_left_comm])
    exact (IsLocalization.mk'_mem_map_algebraMap_iff ..).2 ⟨_, (ρ.pt y).isPrime.mul_notMem nv nu, by rwa [mul_assoc]⟩
  rintro ⟨f⟩ z
  have := mem_map_of_mem (algebraMap _ (ρ.pt y).Ring) (Quotient.eq_zero_iff_mem (a := p • f).1 z)
  rw [Ideal.map_pow, Algebra.smul_def, map_mul] at this
  exact (Point.algebraMap_mem_map.1 ((Ideal.map_pow ..).ge (reg n _ this))).imp fun _ => And.imp_right Quotient.eq_zero_iff_mem.2

theorem mem_pow_of_smul [X.Homog J] {t j : ℕ} {f g : X.A} (m : p ^ j • (f + p • g) ∈ J ^ (t + (j + 1))) (y : Y.Point) : ∃ a ∉ y.ideal, a * ρ.ring f ∈ J.map ρ.ring ^ t := by
  obtain ⟨I, le, ge, reg⟩ := H.exists_flat lci near y
  set φ := algebraMap X.A (ρ.pt y).Ring
  replace m := sup_pow_add_le_pow_sup_pow (pow_right_mono ge _ ((Ideal.map_pow φ ..).le (mem_map_of_mem φ m)))
  rw [span_singleton_pow, sup_comm, mem_span_singleton_sup] at m
  obtain ⟨a, b, m, e⟩ := m
  have div (j : ℕ) : ∀ a, φ (algebraMap A _ p) ^ j * a ∈ I ^ t → a ∈ I ^ t := Nat.rec (by simp) (fun j ih a m => reg t a (ih _ (by rwa [← mul_assoc, ← pow_succ]))) j
  replace m := div j (φ f + φ (algebraMap A _ p) * (φ g - a)) (by convert m using 1; simp only [Algebra.smul_def, map_mul, map_add, map_pow] at e; linear_combination -e)
  obtain ⟨u, n, m⟩ := (Point.algebraMap_mem_map (x := ρ.pt y) (a := f) (I := span {algebraMap A _ p} ⊔ J ^ t)).1 <| by
    rw [Ideal.map_sup, map_span, Set.image_singleton, Ideal.map_pow]
    exact mem_span_singleton_sup.2 ⟨a - φ g, _, pow_right_mono le t m, by ring⟩
  rw [sup_comm, ← H.ker, ← comap_map_of_surjective' _ H.surj, mem_comap, map_mul, Ideal.map_pow] at m
  exact ⟨_, H.mem_pt.not.1 n, m⟩

end Reduces
end GaussianVarieties.Fibre
