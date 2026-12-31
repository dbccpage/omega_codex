import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.Scalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Chart

namespace FormsAsCovers.Summit
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Function
open FormsAsCovers.Cover.Model (Independent Scalars isFree_iff exists_many)

variable {K K' F F' E : Type} [OpField K] [OpField K'] [OpField F] [OpField F'] [Consts K F] [AddCommGroup E] [Module ℚ E]

variable (K F E) in
structure Variables where
  G : Type
  [field : OpField G]
  [consts : Consts K G]
  [consts' : Consts F G]
  [points : HasPoints K G]
  x : AddChar E G
  scalar (g : 𝔖) (φ) : g • x φ = x φ
  adjoins : Adjoins K F x
  generates : GaussianFoundations.Laurent.Generates (Sum.elim (emb F G) x)

attribute [instance] Variables.field Variables.consts Variables.consts' Variables.points

instance [HasPoints K F] [Algebra ℚ K] : Nonempty (Variables K F E) := by
  let _ := algebraAlong ℚ (emb K F)
  obtain ⟨R, _, _, _, y, pts, tower, scalar, free⟩ := exists_many K F E
  choose s eq using fun φ => exists_scalar (scalar · φ)
  obtain ⟨G, _, k, t, i, gen, old, new⟩ := exists_adjoin (emb F R) s
  replace old (a) : i (k a) = emb F R a := DFunLike.congr_fun old a
  replace new (φ) : i (algebraMap _ G (t φ)) = y φ := by rw [← OpHom.algebraMap_scalar, new, eq]
  let x : AddChar E G := ⟨(algebraMap _ G <| t ·), i.injective (by simp [new]), fun _ _ => i.injective (by simp [new, AddChar.map_add_eq_mul])⟩
  have fix (g : 𝔖) (φ) : g • x φ = x φ := smul_scalar ..
  replace new (φ) : i (x φ) = y φ := new φ
  replace gen : GaussianFoundations.Laurent.Generates (Sum.elim k x) := gen
  clear_value x
  replace free : Independent k x := fun ι _ e inj z c d => by simpa using isFree_iff.1 free inj (i z) c fun b => by simpa [old, new] using map_dvd i (d b)
  let _ : Consts F G := ⟨k⟩
  let _ : Consts K G := ⟨k.comp (emb K F)⟩
  have const (a) : i (emb K G a) = emb K R a := (old _).trans (tower a)
  have : Serves K G := ⟨fun g T z c h => (pts.out g T (i <| z ·) c h).imp fun θ => .imp_right <| .imp_right fun e n =>
    i.injective (show i (emb K G θ * _) = i (_ * emb K G θ) by simp only [map_mul, const, map_smul]; exact e n)⟩
  have : HasPoints K G := .of_power ((Power.diag late).comp i) fun a => congrArg (Power.diag late) (const a)
  exact ⟨G, x, fix, ⟨fun _ => rfl, isFree_iff.2 free⟩, gen⟩

theorem Variables.lift (𝒮 : Variables K F E) {j : F →ₒ F'} {y : AddChar E F'} (fix : ∀ (g : 𝔖) φ, g • y φ = y φ) (other : Independent j y) :
    ∃ i : 𝒮.G →ₒ F', (∀ a, i (emb F _ a) = j a) ∧ ∀ φ, i (𝒮.x φ) = y φ := by
  have comm (φ s) : Commute (𝒮.x φ) s := (Apart.of_fixed (𝒮.scalar · φ)).commute
  have comm' (φ s) : Commute (y φ) s := (Apart.of_fixed (fix · φ)).commute
  have free := isFree_iff.1 𝒮.adjoins.free
  let a : AddMonoidAlgebra F E →+* 𝒮.G := AddMonoidAlgebra.liftNCRingHom (emb F _).toRingHom 𝒮.x.toMonoidHom fun _ _ => (comm ..).symm
  let b : AddMonoidAlgebra F E →+* F' := AddMonoidAlgebra.liftNCRingHom j.toRingHom y.toMonoidHom fun _ _ => (comm' ..).symm
  have ha (φ c) : a (.single φ c) = emb F _ c * 𝒮.x φ := AddMonoidAlgebra.liftNC_single ..
  have hb (φ c) : b (.single φ c) = j c * y φ := AddMonoidAlgebra.liftNC_single ..
  obtain ⟨i, e⟩ := GaussianFoundations.Laurent.Generates.extend (a := a)
    (fun φ N h => 𝒮.generates φ N (Sum.forall.2 ⟨fun a => by simpa [ha] using h (.single 0 a), fun k => by simpa [ha] using h (.single k 1)⟩))
    b AddMonoidAlgebra.singleZeroRingHom (emb F _) j (by simp [ha, hb])
    (fun p => (free.norm_le other comm comm' p.coeff).antisymm (other.norm_le free comm' comm p.coeff)) fun g p => by
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add _ _ a b => obtain ⟨⟨p, a⟩, q, b⟩ := a, b; exact ⟨p + q, by simp [a, b]⟩
      | single φ a => exact ⟨.single φ (g • a), by simp [ha, hb, fix, 𝒮.scalar]⟩
  exact ⟨i, fun a => by simpa [ha, hb] using! e (.single 0 a), fun k => by simpa [ha, hb] using e (.single k 1)⟩

end FormsAsCovers.Summit
