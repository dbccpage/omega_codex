import Gln.GaussianModel.Ramanujan.Variety.Smooth.Defs
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.FFinite

noncomputable section
namespace RamanujanBound.Variety
variable {k k' : Type} [CommRing k] [CommRing k'] (X : Variety k) {Y : Variety k'} (p : ℕ) [CharDvd k p] [CharDvd k' p]

instance charDvd : CharDvd X.A p := .map p (algebraMap k _)

variable [hp : Fact p.Prime] (n : ℕ)

instance fFinite [FFinite k p] [Algebra.FiniteType k X.A] : FFinite X.A p := .of_essFiniteType k _ p

def frobenius : Map X X where
  ring := frob X.A p n
  deg := nsmulAddMonoidHom (p ^ n)
  map_mem h := X.pow_mem h _
  irr_le _ h := ⟨p ^ n, Ideal.mem_map_of_mem (frob X.A p n) h⟩

@[simp] theorem frobenius_ring (a : X.A) : (X.frobenius p n).ring a = a ^ p ^ n := rfl
@[simp] theorem frobenius_deg (g : X.G) : (X.frobenius p n).deg g = p ^ n • g := rfl
@[simp] theorem frobenius_form (s : X.Form) : (X.frobenius p n).form s = s ^ p ^ n := rfl
@[simp] theorem frobenius_zero : X.frobenius p 0 = .id X := by ext <;> simp

theorem frobenius_add (m : ℕ) : X.frobenius p (n + m) = (X.frobenius p n).comp (X.frobenius p m) := by
  ext <;> simp [pow_add, pow_mul, smul_smul, mul_comm (p ^ m)]

theorem frobenius_deg_injective : Function.Injective (X.frobenius p n).deg := nsmul_right_injective (pow_ne_zero _ hp.out.ne_zero)

@[simp] theorem comap_frobenius (q : Ideal X.A) [h : q.IsPrime] : q.comap (X.frobenius p n).ring = q :=
  Ideal.ext fun _ => h.pow_mem_iff_mem _ (pow_pos hp.out.pos n)

@[simp] theorem frobenius_pt (x : X.Point) : (X.frobenius p n).pt x = x := Point.ext (by simp [Map.pt])

theorem frobenius_finite [FFinite k p] [Algebra.FiniteType k X.A] : (X.frobenius p n).ring.Finite := FFinite.finite X.A p n

theorem map_frobenius_le (I : Ideal X.A) : I.map (X.frobenius p n).ring ≤ I ^ p ^ n :=
  Ideal.map_le_iff_le_comap.2 fun _ h => Ideal.pow_mem_pow h _

theorem le_radical_map_frobenius (I : Ideal X.A) : I ≤ (I.map (X.frobenius p n).ring).radical :=
  fun _ h => ⟨p ^ n, Ideal.mem_map_of_mem (frob X.A p n) h⟩

@[simp] theorem zeros_map_frobenius (I : Ideal X.A) : X.zeros (I.map (X.frobenius p n).ring) = X.zeros I := by
  ext; simp [Ideal.map_le_iff_le_comap]

variable {X} in
theorem Map.frobenius_comm (f : Map Y X) : (X.frobenius p n).comp f = f.comp (Y.frobenius p n) := by ext <;> simp

end RamanujanBound.Variety
