import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Defs

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Motives Function

variable {Z Z' : Flow} {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

def Artin.comap (A : Artin Z F) (f : Z' →ₜ* Z) (onto : Surjective f) (pos : ∀ z, Z.pos (f z) = Z'.pos z) : Artin Z' F where
  rel := A.rel.comap (.prodMap f.1 (.id _))
  closed := A.closed.preimage ((map_continuous f).prodMap continuous_id)
  isOpen := A.isOpen.preimage (map_continuous f)
  pos_eq h := (pos _).symm.trans (A.pos_eq h)
  surjective c := onto.exists.1 (A.surjective c)
  eq_one {c} h := A.eq_one (map_one f ▸ (h : (f 1, c) ∈ A.rel))

def Weil.comap (W : Weil Z) (f : Z' →ₜ* Z) (onto : Surjective f) (pos : ∀ z, Z.pos (f z) = Z'.pos z) : Weil Z' where
  gal := W.gal.comp f
  surjective := W.surjective.comp onto
  artin i := (W.artin i).comap f onto pos
  mem_group {_ _ _ i z} := (Artin.mem_group _).trans (((W.artin i).mem_group (z := f z)).symm.trans W.mem_group)
  conj {_ _ _ i z c} g h := show (f (g * z * g⁻¹), c) ∈ (W.artin ((W.gal (f g) : Qbar →+* Qbar).comp i)).rel by
    rw [map_mul, map_mul, map_inv]; exact W.conj (f g) h
  norm k h := W.norm k h

variable {f : Z' →ₜ* Z} {onto : Surjective f} {pos : ∀ z, Z.pos (f z) = Z'.pos z} {W : Weil Z} {H : Subgroup Z} {H' : Subgroup Z'}

@[simp] theorem Artin.mem_comap {A : Artin Z F} {z c} : (z, c) ∈ (A.comap f onto pos).rel ↔ (f z, c) ∈ A.rel := .rfl
@[simp] theorem Weil.comap_artin (i : F →+* Qbar) : (W.comap f onto pos).artin i = (W.artin i).comap f onto pos := rfl
@[simp] theorem Weil.comap_gal (z) : (W.comap f onto pos).gal z = W.gal (f z) := rfl

def Weil.Local.comap (𝒟 : W.Local p H) (f : Z' →ₜ* Z) (onto : Surjective f) (pos : ∀ z, Z.pos (f z) = Z'.pos z) (e : H'.map f.1 = H) :
    (W.comap f onto pos).Local p H' where
  emb := 𝒟.emb
  val := 𝒟.val.comp ⟨(f.1.comp H'.subtype).codRestrict H fun z => e.le ⟨z, z.2, rfl⟩, ((map_continuous f).comp continuous_subtype_val).subtype_mk _⟩
  surjective := 𝒟.surjective.comp fun z => let ⟨w, m, k⟩ := e.ge z.2; ⟨⟨w, m⟩, Subtype.ext k⟩
  norm_val z := (𝒟.norm_val _).trans (congrArg (fun t => (Real.exp t)⁻¹) (pos z))
  artin h z := 𝒟.artin h ⟨f z, e.le ⟨z, z.2, rfl⟩⟩

end SteinbergRankThree
