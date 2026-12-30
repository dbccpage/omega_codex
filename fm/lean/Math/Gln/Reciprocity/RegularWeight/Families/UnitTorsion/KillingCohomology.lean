import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

open ChangeOfWeight ChangeOfWeight.CochainCone

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CohomologyKillingQuotient
section
variable {T : Type} [CommRing T]
def SendsCocyclesToCoboundaries (C : NonnegCochainComplex T) (j : ℕ) (b : T) : Prop := ∀ v, C.d j v = 0 → b • v ∈ C.B j
theorem kilZ_iff_forall_smul_eq_zero (C : NonnegCochainComplex T) (j : ℕ) (b : T) : SendsCocyclesToCoboundaries C j b ↔ ∀ x : ComplexCohomology C j, b • x = 0 := by
  constructor
  · intro h x
    obtain ⟨v, hv, rfl⟩ := exists_eq_hcls C j x
    exact (hcls_eq_zero_iff C j (b • v) (by rw [map_smul, hv, smul_zero])).2 (h v hv)
  · intro h v hv
    exact (hcls_eq_zero_iff C j (b • v) (by rw [map_smul, hv, smul_zero])).1 (h (cocycleClass C j v hv))
theorem SendsCocyclesToCoboundaries.mul {C : NonnegCochainComplex T} {j : ℕ} {b : T} (h : SendsCocyclesToCoboundaries C j b) (c : T) : SendsCocyclesToCoboundaries C j (c * b) := fun v hv => by
  rw [mul_smul]; exact Submodule.smul_mem _ _ (h v hv)
theorem SendsCocyclesToCoboundaries.pow {C : NonnegCochainComplex T} {j : ℕ} {b : T} {e e' : ℕ} (h : SendsCocyclesToCoboundaries C j (b ^ e)) (he : e ≤ e') : SendsCocyclesToCoboundaries C j (b ^ e') := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add, mul_comm]; exact h.mul _
theorem dB0 (C : NonnegCochainComplex T) (j : ℕ) (v : C.X j) (h : v ∈ C.B j) : C.d j v = 0 := by
  cases j with
  | zero => rw [(Submodule.mem_bot T).1 h, map_zero]
  | succ k => obtain ⟨w, rfl⟩ := h; exact C.dd k w
theorem exists_coboundary_lift₂ {Y E : NonnegCochainComplex T} (π : NonnegCochainMap Y E) (hs : ∀ j, Function.Surjective (π.f j)) (j : ℕ) (v : E.X j) (h : v ∈ E.B j) :
    ∃ w ∈ Y.B j, π.f j w = v := by
  cases j with
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [(Submodule.mem_bot T).1 h, map_zero]⟩
  | succ k =>
    obtain ⟨w, rfl⟩ := h
    obtain ⟨u, rfl⟩ := hs k w
    exact ⟨Y.d k u, ⟨u, rfl⟩, π.comm k u⟩
theorem SendsCocyclesToCoboundaries.retract {C C' : NonnegCochainComplex T} (f : NonnegCochainMap C C') (g : NonnegCochainMap C' C) (h : ∀ j v, g.f j (f.f j v) = v) {j : ℕ} {b : T}
    (hk : SendsCocyclesToCoboundaries C' j b) : SendsCocyclesToCoboundaries C j b := fun v hv => by
  have := hom_b C' g j _ (hk (f.f j v) (by rw [← f.comm, hv, map_zero]))
  rwa [map_smul, h] at this
theorem cone_d (C : NonnegCochainComplex T) (x : T) (j : ℕ) (a : C.X j) (c : C.shX j) :
    (C.cone (mulC C x)).d j (a, c) = (C.d j a, ofX C j (x • a + shiftedDifferential C j c)) := rfl
theorem cone_mem (C : NonnegCochainComplex T) (x : T) (k : ℕ) (a : C.X (k + 1)) (c : C.X k) :
    ((a, c) : (C.cone (mulC C x)).X (k + 1)) ∈ (C.cone (mulC C x)).B (k + 1) ↔
      ∃ a', C.d k a' = a ∧ c - x • a' ∈ C.B k := by
  constructor
  · rintro ⟨⟨a', c'⟩, h⟩
    have h2 : x • a' + shiftedDifferential C k c' = c := congrArg Prod.snd h
    exact ⟨a', congrArg Prod.fst h, by rw [← h2, add_sub_cancel_left]; exact shiftedDifferential_mem_boundary C k c'⟩
  · rintro ⟨a', rfl, h⟩
    obtain ⟨c', hc⟩ := exists_shiftedDifferential_eq_neg C k _ (Submodule.neg_mem _ h)
    refine ⟨(a', c'), Prod.ext rfl ?_⟩
    show x • a' + shiftedDifferential C k c' = c
    rw [hc]; abel
theorem mem_cone_coboundaries_zero (C : NonnegCochainComplex T) (x : T) (v : (C.cone (mulC C x)).X 0) (h : v.1 = 0) : v ∈ (C.cone (mulC C x)).B 0 :=
  (Submodule.mem_bot T).2 (Prod.ext h rfl)
theorem cone_cyc (C : NonnegCochainComplex T) (x : T) (k : ℕ) (a : C.X (k + 1)) (c : C.X k)
    (h : (C.cone (mulC C x)).d (k + 1) (a, c) = 0) : C.d (k + 1) a = 0 ∧ x • a = C.d k c :=
  ⟨congrArg Prod.fst h, by
    have h2 : x • a + -C.d k c = 0 := congrArg Prod.snd h
    rwa [← sub_eq_add_neg, sub_eq_zero] at h2⟩
theorem cone_sendsCocyclesToCoboundaries_mul (C : NonnegCochainComplex T) (x : T) (j : ℕ) (b b' : T) (h : SendsCocyclesToCoboundaries C j b) (h' : ∀ k, j = k + 1 → SendsCocyclesToCoboundaries C k b') :
    SendsCocyclesToCoboundaries (C.cone (mulC C x)) j (b' * b) := by
  rintro ⟨a, c⟩ hv
  cases j with
  | zero =>
    refine mem_cone_coboundaries_zero C x _ ?_
    show (b' * b) • a = 0
    rw [mul_smul, (Submodule.mem_bot T).1 (h a (congrArg Prod.fst hv)), smul_zero]
  | succ k =>
    obtain ⟨h1, h2⟩ := cone_cyc C x k a c hv
    obtain ⟨a', ha⟩ := h a h1
    refine (cone_mem C x k ((b' * b) • a) ((b' * b) • toX C k c)).2 ⟨b' • a', by rw [map_smul, ha, mul_smul], ?_⟩
    have := h' k rfl (b • toX C k c - x • a') (by
      rw [map_sub, map_smul, map_smul, ha, smul_comm x b, h2]; exact sub_self _)
    rwa [smul_sub, ← mul_smul, smul_comm b' x] at this
theorem cone_div (C : NonnegCochainComplex T) (x : T) (j : ℕ) (b : T) (h : SendsCocyclesToCoboundaries (C.cone (mulC C x)) (j + 1) b) (v : C.X j) (hv : C.d j v = 0) :
    ∃ a, C.d j a = 0 ∧ b • v - x • a ∈ C.B j := by
  have := h (0, v) (Prod.ext (map_zero (C.d (j + 1))) (by
    show x • (0 : C.X (j + 1)) + -C.d j v = 0
    rw [hv]; simp))
  obtain ⟨a, h1, h2⟩ := (cone_mem C x j (b • 0) (b • v)).1 this
  exact ⟨a, by rw [h1, smul_zero], h2⟩

structure Gd {Y E : Type} [AddCommGroup Y] [Module T Y] [AddCommGroup E] [Module T E] (π : Y →ₗ[T] E) (r N : T) : Prop where
  sur : Function.Surjective π
  ker : ∀ v, π v = 0 → ∃ w, v = r • w
  pz : ∀ v, π (r • v) = 0
  kr : ∀ v : Y, r • v = 0 → ∃ w, v = N • w
  kn : ∀ v : Y, N • v = 0 → ∃ w, v = r • w
  zz : ∀ v : Y, N • r • v = 0
variable {Y E : NonnegCochainComplex T} {π : NonnegCochainMap Y E} {r N : T}
theorem exists_smul_sub_smul_mem_coboundaries (hg : ∀ j, Gd (π.f j) r N) {j : ℕ} {b : T} (h : SendsCocyclesToCoboundaries E j b) (v : Y.X j) (u) (hv : Y.d j v = r • u) :
    ∃ w, b • v - r • w ∈ Y.B j := by
  obtain ⟨β, hβ, e⟩ := exists_coboundary_lift₂ π (fun j => (hg j).sur) j _ (h (π.f j v) (by rw [← π.comm, hv, (hg _).pz]))
  obtain ⟨w, hw⟩ := (hg j).ker (b • v - β) (by rw [map_sub, map_smul, e, sub_self])
  exact ⟨w, by rw [← hw, sub_sub_cancel]; exact hβ⟩
theorem exists_coboundary_smul_eq_smul (hg : ∀ j, Gd (π.f j) r N) {j : ℕ} {b : T} (h : SendsCocyclesToCoboundaries E j b) (a : Y.X j) (h1 : Y.d j a = 0) (h2 : r • a = 0) :
    ∃ β ∈ Y.B j, b • a = N • β := by
  obtain ⟨a', rfl⟩ := (hg j).kr a h2
  obtain ⟨u, hu⟩ := (hg (j + 1)).kn (Y.d j a') (by rw [← map_smul, h1])
  obtain ⟨w, hw⟩ := exists_smul_sub_smul_mem_coboundaries hg h a' u hu
  exact ⟨_, hw, by rw [smul_sub, (hg j).zz, sub_zero, smul_comm]⟩
theorem quo_cone (hg : ∀ j, Gd (π.f j) r N) (j : ℕ) (b : T) (h : ∀ k ≤ j, SendsCocyclesToCoboundaries E k b) :
    SendsCocyclesToCoboundaries (Y.cone (mulC Y r)) j (b * b) := by
  rintro ⟨a, c⟩ hv
  cases j with
  | zero =>
    have h2 : r • a + 0 = 0 := congrArg Prod.snd hv
    obtain ⟨β, hβ, e⟩ := exists_coboundary_smul_eq_smul hg (h 0 le_rfl) a (congrArg Prod.fst hv) (by rwa [add_zero] at h2)
    refine mem_cone_coboundaries_zero Y r _ ?_
    show (b * b) • a = 0
    rw [mul_smul, e, (Submodule.mem_bot T).1 hβ, smul_zero, smul_zero]
  | succ k =>
    obtain ⟨h1, h2⟩ := cone_cyc Y r k a c hv
    obtain ⟨w, hw⟩ := exists_smul_sub_smul_mem_coboundaries hg (h k (Nat.le_succ k)) (toX Y k c) a h2.symm
    have h3 := dB0 Y k _ hw
    obtain ⟨_, ⟨u, rfl⟩, e⟩ := exists_coboundary_smul_eq_smul hg (h (k + 1) le_rfl) (b • a - Y.d k w)
      (by rw [map_sub, map_smul, h1, Y.dd, smul_zero, sub_zero])
      (by rw [map_sub, map_smul, map_smul] at h3; rw [smul_sub, smul_comm, h2]; exact h3)
    refine (cone_mem Y r k ((b * b) • a) ((b * b) • toX Y k c)).2 ⟨N • u + b • w, ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, ← e, smul_sub, mul_smul, sub_add_cancel]
    · have := Submodule.smul_mem _ b hw
      rwa [smul_add, smul_comm r N, (hg k).zz, zero_add, mul_smul, smul_comm r b, ← smul_sub]
theorem cone_quo (hg : ∀ j, Gd (π.f j) r N) (b : T) (j : ℕ) (h : ∀ k ≤ j, SendsCocyclesToCoboundaries (Y.cone (mulC Y r)) k b) :
    SendsCocyclesToCoboundaries E j (b ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro z hz
  obtain ⟨x, rfl⟩ := (hg j).sur z
  obtain ⟨u, hu⟩ := (hg (j + 1)).ker (Y.d j x) (by rw [π.comm, hz])
  have h1 := h j le_rfl (N • x, 0) (by
    rw [cone_a0]
    refine Prod.ext ?_ ?_
    · show Y.d j (N • x) = 0
      rw [map_smul, hu, (hg _).zz]
    · show r • N • x = 0
      rw [smul_comm, (hg _).zz])
  suffices H : ∃ β ∈ Y.B j, N • (b ^ (j + 1) • x - β) = 0 by
    obtain ⟨β, hβ, e⟩ := H
    obtain ⟨w, hw⟩ := (hg j).kn _ e
    have h5 := (hg j).pz w
    rw [← hw, map_sub, sub_eq_zero, map_smul] at h5
    rw [h5]; exact hom_b Y π j β hβ
  cases j with
  | zero =>
    have h2 : b • N • x = 0 := congrArg Prod.fst ((Submodule.mem_bot T (M := (Y.cone (mulC Y r)).X 0)).1 h1)
    exact ⟨0, Submodule.zero_mem _, by rw [sub_zero, zero_add, pow_one, smul_comm, h2]⟩
  | succ k =>
    obtain ⟨a, ha, hb⟩ := (cone_mem Y r k (b • N • x) (b • (0 : Y.X k))).1 h1
    rw [smul_zero, zero_sub, neg_mem_iff] at hb
    have H : ∃ β ∈ Y.B k, r • (b ^ (k + 1) • a - β) = 0 := by
      cases k with
      | zero => exact ⟨0, Submodule.zero_mem _, by rw [sub_zero, smul_comm, (Submodule.mem_bot T).1 hb, smul_zero]⟩
      | succ m =>
        obtain ⟨c, hc⟩ := hb
        obtain ⟨w, hw⟩ := exists_smul_sub_smul_mem_coboundaries hg ((ih m (by omega) fun k hk => h k (by omega)).pow (show m + 1 ≤ m + 1 + 1 by omega)) c a hc
        have h3 := dB0 Y m _ hw
        rw [map_sub, map_smul, map_smul, hc] at h3
        exact ⟨Y.d m w, ⟨w, rfl⟩, by rw [smul_sub, smul_comm, h3]⟩
    obtain ⟨β, hβ, e⟩ := H
    obtain ⟨a', ha'⟩ := (hg k).kr _ e
    have h4 := congrArg (Y.d k) ha'
    rw [map_sub, dB0 Y k β hβ, sub_zero, map_smul, map_smul, ha] at h4
    exact ⟨Y.d k a', ⟨a', rfl⟩, by rw [smul_sub, ← h4, pow_succ b (k + 1), mul_smul, smul_comm N, smul_comm N, sub_self]⟩
end
end CohomologyKillingQuotient
end Classicality
end
end
section

open ChangeOfWeight ChangeOfWeight.CochainCone

noncomputable section
namespace Classicality
namespace ConeClassKilling

theorem cohomologyClass_congr₂ {S : Type} [CommRing S] (C : NonnegCochainComplex S) (j : ℕ) (v w : C.X j) (e : v = w) (hv : C.d j v = 0)
    (hw : C.d j w = 0) : cocycleClass C j v hv = cocycleClass C j w hw := by
  subst e; rfl

theorem gam_nat {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} (F : NonnegCochainMap C C')
    (h : ∀ j v, F.f j (φ.f j v) = φ'.f j (F.f j v)) (j : ℕ) (y : C.H j) :
    (NonnegCochainMap.coneMap F h).hmap (j + 1) (gam C φ j y) = gam C' φ' j (F.hmap j y) := by
  obtain ⟨v, hv, rfl⟩ := exists_eq_hcls C j y
  rw [gam_cls, hmap_cocycleClass, hmap_cocycleClass, gam_cls]
  apply cohomologyClass_congr₂
  show ((F.f (j + 1)) 0, F.f j v) = ((0 : C'.X (j + 1)), F.f j v)
  rw [map_zero]

theorem cone_kill {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} (F : NonnegCochainMap C C')
    (h : ∀ j v, F.f j (φ.f j v) = φ'.f j (F.f j v)) (j : ℕ) (g b : S) (hg : ∀ x : C.H (j + 1), g • x = 0)
    (hb : ∀ x : C.H j, b • F.hmap j x = 0) (x : (C.cone φ).H (j + 1)) :
    (g * b) • (NonnegCochainMap.coneMap F h).hmap (j + 1) x = 0 := by
  have h1 : g • x ∈ LinearMap.ker ((proj C φ).hmap (j + 1)) := by
    rw [LinearMap.mem_ker, map_smul]; exact hg _
  rw [← ex3] at h1
  obtain ⟨y, hy⟩ := h1
  rw [mul_comm, mul_smul, ← map_smul, ← hy, gam_nat, ← map_smul, hb, map_zero]

end ConeClassKilling

end Classicality
end
end
