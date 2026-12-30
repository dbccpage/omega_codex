import Gln.GaussianModel.Ramanujan.Tube.Carrier
import Gln.GaussianModel.Ramanujan.Tube.Display.GrothendieckMessing

noncomputable section
namespace RamanujanBound.Tube.Setup.Carrier
open Matrix TrivSqZeroExt Display
open scoped MatrixGroups DualNumber
variable {𝔖 : Setup} {Γ : Subgroup SL(𝔖.m + 1, 𝔖.F.K)} {S T : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing T] [Algebra 𝔖.k T] (C : 𝔖.Carrier Γ)

def scale (u : Sˣ) (φ : C.X.A →ₐ[𝔖.k] S) : C.X.A →ₐ[𝔖.k] S :=
  (DirectSum.toAlgebra 𝔖.k (fun g => C.X.deg g) (fun g => (u ^ C.weight g).1 • φ.toLinearMap ∘ₗ Submodule.subtype _) (by simp)
    fun _ _ => by simp [_root_.zpow_add, mul_mul_mul_comm]).comp (DirectSum.decomposeAlgEquiv C.X.deg).toAlgHom

theorem scale_apply (u : Sˣ) (φ : C.X.A →ₐ[𝔖.k] S) {g a} (m : a ∈ C.X.deg g) : C.scale u φ a = (u ^ C.weight g).1 * φ a := by
  simp [scale, DirectSum.decomposeAlgEquiv_apply, DirectSum.decompose_of_mem _ m]; exact DirectSum.toSemiring_of ..

theorem map_scale (a : S →ₐ[𝔖.k] T) {u : Sˣ} {v : Tˣ} (e : a u = v) {φ : C.X.A →ₐ[𝔖.k] S} {ψ : C.X.A →ₐ[𝔖.k] T} (h : ∀ f, ψ f = a (φ f))
    (f : C.X.A) : C.scale v ψ f = a (C.scale u φ f) := by
  obtain rfl : u.map a.toMonoidHom = v := Units.ext e
  induction f using C.X.O.induction with
  | mem g f m => rw [C.scale_apply _ _ m, C.scale_apply _ _ m, h, map_mul, ← map_zpow]; rfl
  | add _ _ h h' => simp only [map_add, h, h']

variable [Algebra.FiniteType 𝔖.k S] [Algebra.FiniteType 𝔖.k T] (x : 𝔖.Display S) (u : Sˣ) (v : 𝔖.Dir → S) (f g : C.X.A)

def der : C.X.A →ₗ[𝔖.k] S :=
  (sndHom S S).restrictScalars _ ∘ₗ (C.scale (u.map (algebraMap S S[ε]).toMonoidHom) (C.ev (x.along v))).toLinearMap

theorem map_along : (x.along v).map (fstHom ..) = x := (map_shift ..).trans (shift_eq_self _ _ _ fun _ => rfl)

theorem fst_along : (C.ev (x.along v) f).fst = C.ev x f := (C.ev_map (fstHom 𝔖.k S S) (x.along v) f).symm.trans (by rw [map_along])

theorem der_apply (s : C.X.Form) : C.der x u v s.val = (u ^ C.weight s.deg).1 * (C.ev (x.along v) s.val).snd := by
  simp [der, C.scale_apply _ _ s.mem, ← map_zpow, algebraMap_eq_inl]

theorem der_mul : C.der x u v (f * g) = C.scale u (C.ev x) f * C.der x u v g + C.scale u (C.ev x) g * C.der x u v f := by
  simp [der, C.map_scale (fstHom 𝔖.k S S) (u := u.map (algebraMap S S[ε]).toMonoidHom) (v := u) rfl fun f => (C.fst_along x v f).symm, mul_comm]

theorem der_map (a : S →ₐ[𝔖.k] T) {u' : Tˣ} (e : a u = u') : C.der (x.map a) u' (fun i => a (v i)) f = a (C.der x u v f) := by
  let b : S[ε] →ₐ[𝔖.k] T[ε] :=
    { toFun z := inl (a z.fst) + inr (a z.snd)
      map_one' := by simp
      map_zero' := by simp
      map_add' _ _ := by ext <;> simp
      map_mul' _ _ := by ext <;> simp
      commutes' _ := by simp [algebraMap_eq_inl'] }
  have k : (x.map a).along (fun i => a (v i)) = (x.along v).map b := by
    have : (IsScalarTower.toAlgHom 𝔖.k T T[ε]).comp a = b.comp (IsScalarTower.toAlgHom ..) := AlgHom.ext (by simp [b, algebraMap_eq_inl])
    simp only [along, map_shift, Display.map_map, this, show ∀ z, b (inr z) = inr (a z) by simp [b]]
  exact congr(($(C.map_scale b (u := u.map (algebraMap S S[ε]).toMonoidHom) (v := u'.map (algebraMap T T[ε]).toMonoidHom)
    (by simp [b, algebraMap_eq_inl, e]) (ψ := C.ev ((x.map a).along fun i => a (v i))) (fun f => by rw [k, C.ev_map]) f)).snd).trans (by simp [b, der])

theorem der_zero : C.der x u 0 f = 0 := by
  have : x.along 0 = x.map (IsScalarTower.toAlgHom ..) := shift_eq_self _ _ _ fun _ => rfl
  rw [der, this]; exact congrArg snd (C.map_scale (IsScalarTower.toAlgHom 𝔖.k S S[ε]) (u := u) rfl (C.ev_map _ x) f)

variable (x : 𝔖.Display 𝔖.k) (u : 𝔖.kˣ) (v : 𝔖.Dir → 𝔖.k) (s : C.X.Form)

theorem der_sum : C.der x u v s.val = -∑ i, v i * C.der x u (-Pi.single i 1) s.val := by
  let R := TrivSqZeroExt 𝔖.k (𝔖.Dir → 𝔖.k)
  have : Module.Finite 𝔖.k R := inferInstanceAs (Module.Finite 𝔖.k (𝔖.k × (𝔖.Dir → 𝔖.k)))
  let y : 𝔖.Display R := (x.map (Algebra.ofId ..)).shift (fun i => inr (Pi.single i 1)) fun _ => isNilpotent_inr _
  have (v : 𝔖.Dir → 𝔖.k) : x.along v = y.map (TrivSqZeroExt.map (Fintype.linearCombination 𝔖.k v)) := by
    simp only [y, along, map_shift, Display.map_map, map_inr, Fintype.linearCombination_apply_single, one_smul]
    congr 2; exact Subsingleton.elim ..
  replace this (v : 𝔖.Dir → 𝔖.k) : (C.ev (x.along v) s.val).snd = Fintype.linearCombination 𝔖.k v (C.ev y s.val).snd := by
    rw [this, C.ev_map]; exact snd_map ..
  simp [-Fintype.sum_sum_type, der_apply, this, Fintype.linearCombination_apply, Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

theorem snd_smul (h : 𝔖.Gauge 𝔖.k) (z : C.ev x s.val = 0) :
    (C.ev ((h • x).along (Gauge.tangent h *ᵥ v)) s.val).snd = (Gauge.char h ^ C.weight s.deg).1 * (C.ev (x.along v) s.val).snd := by
  let c := IsScalarTower.toAlgHom 𝔖.k 𝔖.k 𝔖.k[ε]
  have t : Gauge.tangent (Gauge.map c h) *ᵥ (fun i => inr (v i)) = fun i => inr ((Gauge.tangent h *ᵥ v) i) := by
    ext <;> simp [Gauge.tangent_map', mulVec, dotProduct, fst_sum, snd_sum, c, algebraMap_eq_inl]
  obtain ⟨g, e⟩ := (x.map c).shift_smul (Gauge.map c h) (v := fun i => inr (v i)) (fun _ _ => inr_mul_inr ..) (fun _ => isNilpotent_inr _)
    (t ▸ fun _ => isNilpotent_inr _)
  simp only [t, ← Display.map_smul] at e
  replace e : (h • x).along (Gauge.tangent h *ᵥ v) = g • x.along v := e
  have := congr(($e).map (fstHom 𝔖.k 𝔖.k 𝔖.k))
  rw [Display.map_smul, map_along, map_along] at this
  rw [e, C.ev_smul, x.smul_injective this, Gauge.char_map_zpow]; simp [fst_along, z]

variable {x u v} in
theorem snd_scale {y : 𝔖.Display 𝔖.k[ε]} {h : 𝔖.Gauge 𝔖.k[ε]} (e : y = h • x.along v) (red : y.map (fstHom 𝔖.k 𝔖.k 𝔖.k) = x) {t : 𝔖.k[ε]ˣ}
    (k : fstHom 𝔖.k 𝔖.k 𝔖.k t.1 = u.1) (z : C.ev x s.val = 0) : (C.scale t (C.ev y) s.val).snd = C.der x u v s.val := by
  obtain rfl : t.map (fstHom 𝔖.k 𝔖.k 𝔖.k).toMonoidHom = u := Units.ext k
  rw [e, Display.map_smul, map_along] at red
  have c := Gauge.char_map_zpow (fstHom 𝔖.k 𝔖.k 𝔖.k) h (C.weight s.deg)
  rw [x.smul_injective (red.trans (one_smul ..).symm), map_one, _root_.one_zpow] at c
  rw [C.scale_apply _ _ s.mem, e, C.ev_smul, der_apply, ← MonoidHom.map_zpow _ t]
  simp only [DualNumber.snd_mul, fst_mul, fst_along, z, mul_zero, add_zero, show (Gauge.char h ^ C.weight s.deg).1.fst = 1 from c.symm, one_mul]; rfl

end RamanujanBound.Tube.Setup.Carrier
