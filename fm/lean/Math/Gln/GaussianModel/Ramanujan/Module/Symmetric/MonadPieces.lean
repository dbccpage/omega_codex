import Gln.GaussianModel.Ramanujan.Module.Symmetric.TotalModule

noncomputable section
namespace RamanujanBound.Symmetric
open CategoryTheory MvPolynomial Axes Lines

variable {r : ℕ} {R : Type} [Ring R] (B : LinesMod r R) {B' : LinesMod r R} {J J' J₁ J₂ : Ideal (Pairs r)} {a b c d a' b' : Fin r → ℤ}
  {p : Pairs r} {t : Poly r}

def piece (J : Ideal (Pairs r)) (a b : Fin r → ℤ) : Submodule R (Pairs r →ₗ[Poly r] tot B) where
  carrier := {Φ | Kills J Φ ∧ comp _ a b Φ = Φ}
  zero_mem' := ⟨fun _ _ => rfl, comp_zero⟩
  add_mem' h k := ⟨fun p m => by simp [h.1 p m, k.1 p m], by rw [comp_add, h.2, k.2]⟩
  smul_mem' c Φ h := ⟨fun p m => by simp [h.1 p m], .trans (pairs_ext fun d t m => by
    simp only [LinearMap.smul_apply, comp_second m, ← incl_partOf, map_smul, smul_ite, smul_zero]) (congrArg (c • ·) h.2)⟩

def pieceMul (h : HasBidegree c d p) (m : ∀ q ∈ J', p * q ∈ J) (e : c + a = a') (e' : d + b = b') : piece B J a b →ₗ[R] piece B J' a' b' where
  toFun Φ := ⟨times p Φ.1, fun q k => Φ.2.1 _ (m q k), by rw [← e, ← e', h, Φ.2.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem piece_ext {M : ModuleCat R} {f g : M ⟶ .of R (piece B J a b)} (h : ∀ m p, (f m).1 p = (g m).1 p) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (LinearMap.ext (h m)))

variable (J a b) in
abbrev subObj : LinesMod r R :=
  .mk' (fun c => .of R (piece B J (c + a) b))
    (fun _ _ _ h => ModuleCat.ofHom (pieceMul B (bideg_second h) (fun _ => J.mul_mem_left _) (by abel) (zero_add b)))
    (fun _ _ x y _ _ => piece_ext B fun Φ p => show Φ.1 (second (x + y) * p) = Φ.1 (second x * p) + Φ.1 (second y * p) by simp only [map_add, add_mul])
    (fun _ _ => piece_ext B fun Φ p => show Φ.1 (second 1 * p) = Φ.1 p by rw [map_one, one_mul])
    fun _ _ _ x y _ _ _ => piece_ext B fun Φ p => show Φ.1 (second (y * x) * p) = Φ.1 (second x * (second y * p)) by
      rw [mul_comm y, map_mul second, mul_assoc]

theorem sub_act (h : t ∈ linesDeg r (d - c)) (Φ) : ((subObj B J a b).act c d t Φ).1 = times (second t) Φ.1 := by rw [GrMod.mk'_act h]; rfl

variable {B} in
def pieceMap (f : B ⟶ B') : piece B J a b →ₗ[R] piece B' J a b where
  toFun Φ := ⟨(totMap f).hom ∘ₗ Φ.1, fun p m => (congrArg (totMap f).hom (Φ.2.1 p m)).trans (map_zero _), by rw [comp_hom, Φ.2.2]⟩
  map_add' _ _ := Subtype.ext (LinearMap.comp_add ..)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => totMap_smul ..)

variable (R J a b) in
abbrev sub : LinesMod r R ⥤ LinesMod r R where
  obj B := subObj B J a b
  map f := ⟨fun _ => ModuleCat.ofHom (pieceMap f), fun _ _ _ => piece_ext _ fun _ _ => rfl⟩
  map_id _ := GrMod.hom_ext fun _ => piece_ext _ fun Φ p => totMap_id (Φ.1 p)
  map_comp f g := GrMod.hom_ext fun _ => piece_ext _ fun Φ p => totMap_comp f g (Φ.1 p)

instance : (sub R J a b).Additive := ⟨fun {_ _ f g} => GrMod.hom_ext fun _ => piece_ext _ fun Φ p => totMap_add f g (Φ.1 p)⟩

variable (R) in
def subMul (h : HasBidegree c d p) (m : ∀ q ∈ J', p * q ∈ J) (e : c + a = a') (e' : d + b = b') : sub R J a b ⟶ sub R J' a' b' where
  app B := ⟨fun _ => ModuleCat.ofHom (pieceMul B h m (by rw [add_left_comm, e]) e'), fun _ _ _ =>
    piece_ext _ fun Φ _ => congrArg Φ.1 (mul_left_comm ..)⟩
  naturality _ _ _ := rfl

variable (R) in
abbrev Step.complex (s : Step J₁ J J₂ p) (h : HasBidegree c d p) (a b : Fin r → ℤ) : ShortComplex (LinesMod r R ⥤ LinesMod r R) :=
  .mk (subMul R bideg_one (fun _ m => J₁.mul_mem_left _ (s.le m)) (zero_add a) (zero_add b)) (subMul R h s.mul_mem rfl rfl) <|
    NatTrans.ext <| funext fun _ => GrMod.hom_ext fun _ => piece_ext _ fun Φ _ => Φ.2.1 _ (J₁.mul_mem_left _ (J₁.mul_mem_right _ s.mem))

theorem Step.shortExact (s : Step J₁ J J₂ p) (h : HasBidegree c d p) (a b) (k : Charted r (tot B)) :
    ((s.complex R h a b).map ((evaluation _ _).obj B)).ShortExact := by
  have one (Φ : Pairs r →ₗ[Poly r] tot B) : times 1 Φ = Φ := LinearMap.ext (by simp)
  refine (GrMod.shortExact_iff _).2 fun g => ModuleCat.shortComplex_shortExact _ (fun (Φ : piece B _ _ _) => ⟨fun e => ?_, ?_⟩)
    (fun (Φ Ψ : piece B _ _ _) e => Subtype.ext ((one _).symm.trans ((congrArg Subtype.val e).trans (one _)))) fun (Ψ : piece B _ _ _) => ?_
  · exact ⟨⟨Φ.1, s.exact _ _ k Φ.2.1 (congrArg Subtype.val e), Φ.2.2⟩, Subtype.ext (one _)⟩
  · rintro ⟨Ψ, rfl⟩; exact congr((($((s.complex R h a b).zero)).app B).app g Ψ)
  · obtain ⟨Φ, z, e⟩ := s.onto _ _ k Ψ.2.1
    exact ⟨⟨comp _ (g + a) b Φ, s.stable _ _ _ _ z, comp_comp⟩, Subtype.ext ((h ..).symm.trans (by rw [e, add_left_comm, Ψ.2.2]))⟩

end RamanujanBound.Symmetric
