import Gln.GaussianModel.Ramanujan.Laminations.Germs
import Gln.GaussianModel.Ramanujan.Variety.Cohomology
import Gln.GaussianModel.Ramanujan.Field.LengthCategories
import Gln.GaussianModel.Ramanujan.Pigeonhole.Defs
import Gln.GaussianModel.Ramanujan.Pigeonhole.Entropy

namespace RamanujanBound.Variety.Covering

open CategoryTheory TensorProduct

variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] (C : X.Covering Γ) {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω)
  [MulAction Γ Ω] [𝒞.Invariant Γ] {K : Type} [Field K] {p : ℕ}

structure Coordinates where
  U : Type
  [group : AddCommGroup U]
  [module : Module k U]
  deg : X.G
  e : 𝒞 → C.Germs (X.A ⊗[k] U)
  e_mem (B : 𝒞) : e B ∈ C.formal (X.const U) deg
  e_sup {A B : 𝒞} : Disjoint A B → e (A ⊔ B) = e A + e B
  e_shift (γ : Γ) (B : 𝒞) : C.shift γ (e (γ • B)) = e B

attribute [instance] Coordinates.group Coordinates.module

variable (Γ) in
structure RandomOps (ι : k →+* K) (D : LenCat K) (F : Fld p) where
  D' : LenCat K
  lies : D'.Over F
  T : LenFunctor K D D' 1
  R : Type
  [group : AddCommGroup R]
  [module : Module k R]
  move : Γ → R →ₗ[k] R
  col : 𝒞 → R
  ρ (W : Coloured 𝒞 D) : R →ₛₗ[ι] (T.obj W.obj ⟶ T.obj W.obj)
  ρ_col (W : Coloured 𝒞 D) (B : 𝒞) : ρ W (col B) = T.map (W.e B)
  natural {γ : Γ} {W W' : Coloured 𝒞 D} {f : W.obj ⟶ W'.obj} (r : R) : W.IsMap γ W' f → ρ W r ≫ T.map f = T.map f ≫ ρ W' (move γ r)

attribute [instance] RandomOps.group RandomOps.module

variable {C 𝒞} in
structure Coordinates.Symbols (E : C.Coordinates 𝒞) (c : X.Form) (ι : k →+* K) (D : LenCat K) (F : Fld p) extends RandomOps Γ 𝒞 ι D F where
  σ : E.U →ₗ[k] C.Germs (X.A ⊗[k] R)
  σ_mem (u : E.U) : σ u ∈ C.formal (X.const R) (c.deg - E.deg)
  σ_shift (γ : Γ) (u : E.U) : C.shift γ (σ u) = C.mapGerms ((move γ).baseChange X.A) (σ u)
  σ_e (B : 𝒞) : C.bind (σ.liftBaseChange X.A) (E.e B) = C.toGerms (c.val ⊗ₜ col B)

structure Label (c : X.Form) (ι : k →+* K) (D : LenCat K) (F : Fld p) where
  D' : LenCat K
  lies : D'.Over F
  T : LenFunctor K D D' 1
  R : Type
  [ring : Ring R]
  [algebra : Algebra k R]
  ρ : R →+* End T.toFunctor
  ρ_algebraMap (a : k) (W : D) : NatTrans.app (ρ (algebraMap k R a)) W = ι a • 𝟙 _
  col : 𝒞 → R
  rules (W : D) : SetRules fun B => NatTrans.app (ρ (col B)) W
  rank_col (W : D) (B : 𝒞) : rank (NatTrans.app (ρ (col B)) W) = 𝒞.mass B * len W
  g : Γ →* R
  g_col (γ : Γ) (B : 𝒞) : g γ * col B = col (γ • B) * g γ
  (frame coord : C.Germs (X.A ⊗[k] R))
  deg : X.G
  frame_mem : frame ∈ C.formal (X.const R) deg
  coord_mem : coord ∈ C.formal (X.const R) (c.deg - deg)
  frame_shift (γ : Γ) : C.shift γ frame = C.toGerms (1 ⊗ₜ g γ) * frame
  coord_shift (γ : Γ) : C.shift γ coord = coord * C.toGerms (1 ⊗ₜ g γ⁻¹)
  frame_coord : frame * coord = C.toGerms (c.val ⊗ₜ 1)
  coord_frame : coord * frame = C.toGerms (c.val ⊗ₜ 1)

attribute [instance] Label.ring Label.algebra

structure Lamination (F : Fld p) extends C.Coordinates 𝒞 where
  (c c' : X.Form)
  frameDeg : X.G
  c_ne : c.val ∉ X.torsion X.A
  c'_ne : c'.val ∉ X.torsion X.A
  symbols {K : Type} [Field K] (ι : k →+* K) (D : LenCat K) : D.Over F → Nonempty (toCoordinates.Symbols c ι D F)
  label {K : Type} [Field K] (ι : k →+* K) (D : LenCat K) : D.Over F → ∃ L : C.Label 𝒞 c' ι D F, L.deg = frameDeg

class IsLamination : Prop where
  projective : X.Projective
  integral : X.Integral
  weakLef : X.WeakLefschetz₃ C.I
  small : C.Small
  entropy : 𝒞.FiniteEntropy Γ
  large {p : ℕ} [Fact p.Prime] [CharP k p] (F : Fld p) [IsHard F.L] : ∃ F' ≥ F, ∀ F'' ≥ F', Nonempty (C.Lamination 𝒞 F'')

variable {C 𝒞} in
theorem IsLamination.out [self : C.IsLamination 𝒞] [Fact p.Prime] [CharP k p] (F : Fld p) [IsHard F.L] : ∃ F' ≥ F, Nonempty (C.Lamination 𝒞 F') :=
  (self.large F).imp fun _ h => ⟨h.1, h.2 _ le_rfl⟩

end RamanujanBound.Variety.Covering
