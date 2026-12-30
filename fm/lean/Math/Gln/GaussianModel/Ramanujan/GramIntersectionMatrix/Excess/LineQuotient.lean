import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.ExteriorPowers

noncomputable section
namespace RamanujanBound
open Function CategoryTheory exteriorPower Excess

namespace Excess
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} {φ : M →ₗ[R] R} {z : ⋀[R]^n M}

theorem down_up (h : ct φ z = 0) (m : M) : down φ n (up m n z) = φ m • z := Subtype.ext (by simp [h])

theorem contraction_map_ker_eq_zero (φ : M →ₗ[R] R) (u : ⋀[R]^n φ.ker) : ct φ (map n φ.ker.subtype u) = 0 := by simp [coe_map, contraction_map, φ.comp_ker_subtype]

def toKer (φ : M →ₗ[R] R) (m : M) : M →ₗ[R] φ.ker := (φ m • .id + φ.smulRight (-m)).codRestrict _ (by simp [mul_comm])

theorem map_toKer (h : ct φ z = 0) (m : M) : map n φ.ker.subtype (map n (toKer φ m) z) = φ m ^ n • z := by
  rw [← map_retract .id (φ m • .id) (fun _ => rfl), ← LinearMap.comp_apply, ← map_comp, map_id]
  ext
  rw [coe_map, coe_map, toKer, LinearMap.subtype_comp_codRestrict, map_add_smulRight, h]
  simp

theorem map_powerSemilinearMap {S M' N N' : Type} [CommRing S] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']
    {σ : R →+* S} (u : M →ₛₗ[σ] N) (v : M' →ₛₗ[σ] N') (f : M →ₗ[R] M') (g : N →ₗ[S] N') (e : ∀ m, g (u m) = v (f m)) (x) :
    map n g (exteriorPowerSemilinearMap u n x) = exteriorPowerSemilinearMap v n (map n f x) := by
  induction x using pow_induction with
  | of w => simp [comp_def, e]
  | _ => simp only [map_add, map_zero, LinearMap.map_smulₛₗ, RingHom.id_apply, *]

end Excess

namespace Variety
variable {k : Type} [CommRing k] {X : Variety k} {B : Type*} [AddCommGroup B] {E K : X.Mod} {e n : ℕ} {l : X.Mod → B} {g d : X.G}

namespace Mod

theorem up_mem {m : E} (hm : m ∈ E.deg g) {x} (hx : x ∈ E.wedgeDeg n d) : up m n x ∈ E.wedgeDeg (n + 1) (d + g) :=
  wedge_map_mem ((E.wedge (n + 1)).twist g) _ (fun d v h => by
    simpa [ιMulti_succ, add_comm] using ιMulti_mem (E := E) (d := Fin.cons g d) (v := Fin.cons m v) (Fin.cases hm h)) _ _ hx

theorem down_mem {φ : E →ₗ[X.A] X.A} (h : ∀ {d m}, m ∈ E.deg d → φ m ∈ X.deg (d + g)) {x} (hx : x ∈ E.wedgeDeg (n + 1) d) :
    down φ n x ∈ E.wedgeDeg n (d + g) := by
  induction n using Nat.strong_induction_on generalizing d with | _ n ih
  refine wedge_map_mem ((E.wedge n).twist g) _ (fun d v hv => ?_) _ _ hx
  have t := ιMulti_mem fun j : Fin n => hv j.succ
  rw [ιMulti_succ, Fin.sum_univ_succ]
  generalize ιMulti X.A n (fun j => v j.succ) = y at t
  cases n with
  | zero => rw [down_up (contraction_of_degree_zero ..)]; exact (E.wedge 0).smul_mem' (h (hv 0)) t
  | succ n =>
    rw [show down φ _ (up (v 0) _ y) = φ (v 0) • y - up (v 0) n (down φ n y) from Subtype.ext (contraction_iota_mul ..)]
    exact sub_mem ((E.wedge _).smul_mem' (h (hv 0)) t) ((E.wedge _).mem_of_eq (up_mem (hv 0) (ih n n.lt_succ_self t)))

abbrev wedgeChain (v : E ⟶ X.O) : X.Chain :=
  ⟨E.wedge, fun n => ⟨down v.hom n, fun h => by simpa using down_mem (g := 0) (φ := v.hom) (fun h => by simpa using v.map_mem h) h⟩,
    fun _ => down_down _⟩

theorem mem_cycles_wedge {v : E ⟶ X.O} {z : ⋀[X.A]^n E} : z ∈ (wedgeChain v).cycles n ↔ ct v.hom z = 0 := by
  cases n
  exacts [iff_of_true trivial (contraction_of_degree_zero ..), Subtype.ext_iff (a1 := down v.hom _ z) (a2 := 0)]

end Mod

variable [IsNoetherianRing X.A]

theorem IsAdditive.wedge_succ (hl : IsAdditive .univ l) [Module.Finite X.A E] (v : E ⟶ X.O.twist g) (s : X.SurjOn .univ v.hom) (n : ℕ) :
    l (E.wedge (n + 1)) = l ((Mod.ker v).wedge (n + 1)) + l (((Mod.ker v).wedge n).twist g) := by
  have unit (x : X.Point) : ∃ m, v m ∉ x.ideal := by
    obtain ⟨a, ha, m, e⟩ := surjOn_iff.1 s x trivial (1 : X.A)
    exact ⟨m, by simpa [e]⟩
  choose m hm using unit
  have pow (x : X.Point) (n : ℕ) : v (m x) ^ n ∉ x.ideal := x.ideal.primeCompl.pow_mem (hm x) n
  let j := Mod.wedgeMap (E.incl v.hom.ker)
  let d : E.wedge (n + 1) ⟶ (E.wedge n).twist g := ⟨down v.hom n, Mod.down_mem v.map_mem⟩
  have inj (n) : X.InjOn .univ (j n).hom := injOn_iff.2 fun x _ u h => ⟨_, pow x n, by
    rw [← map_retract v.hom.ker.subtype (toKer v.hom (m x)) fun t => Subtype.ext (by simp [toKer])]
    exact (congrArg _ h).trans (map_zero _)⟩
  rw [← hl.image_add_image (onAll _) (j _) d ((exactOn_iff fun u => Subtype.ext (contraction_map_ker_eq_zero _ u)).2 fun x _ z h =>
    ⟨_, pow x _, _, map_toKer congr($(h).1) _⟩), hl.image_of_injOn (onAll _) _ (inj _),
    ← hl.image_of_injOn (onAll _) (Mod.twistMap (j n) g) (inj n), add_right_inj]
  refine hl.sub_congr (onAll _) ?_ ?_ <;> rintro x _ ⟨z, rfl⟩
  exacts [⟨_, pow x _, _, map_toKer (z := down v.hom n z) (contraction_contraction_self ..) _⟩, ⟨_, hm x, _, down_up (contraction_map_ker_eq_zero _ z) _⟩]

theorem IsAdditive.eulerClass_ker (hl : IsAdditive .univ l) (h : X.BundleOfRank E e) (v : E ⟶ X.O.twist g) (s : X.SurjOn .univ v.hom) :
    E.eulerClass l = (Mod.ker v).eulerClass l - (Mod.ker v).eulerClass fun V => l (V.twist g) := by
  have := h.finite
  have b : X.BundleOfRank (Mod.ker v) (e - 1) :=
    .kernel (.of_injective v.hom.ker.subtype_injective) (.of_exact v.hom.exact_subtype_ker_map) s h bundleOfRank_ring
  rw [hl.eulerClass_eq_sum h (n := e + 1 + 1) (by omega), hl.eulerClass_eq_sum b (n := e + 1 + 1) (by omega),
    (hl.twist g).eulerClass_eq_sum b (n := e + 1) (by omega), Finset.sum_range_succ' _ (e + 1), Finset.sum_range_succ' _ (e + 1)]
  simp only [hl.wedge_succ v s, hl.wedge_zero, smul_add, Finset.sum_add_distrib, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib]
  abel

theorem IsAdditive.eulerClass_of_exactOn (hl : IsAdditive .univ l) (h : X.BundleOfRank E e) [Module.Finite X.A K] (u : K ⟶ E) (v : E ⟶ X.O.twist g)
    (i : X.InjOn .univ u.hom) (x : X.ExactOn .univ u.hom v.hom) (s : X.SurjOn .univ v.hom) :
    E.eulerClass l = K.eulerClass l - K.eulerClass fun V => l (V.twist g) := by
  have a : X.IsoOn .univ (K.incl (u ≫ v).hom.ker).hom := .mk (.of_injective Subtype.val_injective) <| surjOn_iff.2 fun y hy m =>
    let ⟨a, ha, e⟩ := (Point.exact_iff.1 (x y hy)).1 m
    ⟨a, ha, ⟨a • m, by simpa using e⟩, rfl⟩
  have b : X.IsoOn .univ (Mod.subMap u (u ≫ v).hom.ker v.hom.ker fun _ => id).hom :=
    .mk (.of_comp (g := v.hom.ker.subtype) (i.comp a.inj)) <| surjOn_iff.2 fun y hy m =>
      let ⟨a, ha, n, e⟩ := (Point.exact_iff.1 (x y hy)).2 m m.2
      ⟨a, ha, ⟨n, by simp [e]⟩, Subtype.ext e⟩
  rw [hl.eulerClass_ker h v s, ← hl.eulerClass_congr _ a, ← (hl.twist g).eulerClass_congr _ a, hl.eulerClass_congr _ b,
    (hl.twist g).eulerClass_congr _ b]

end Variety
end RamanujanBound
