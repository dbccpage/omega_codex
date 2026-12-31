import Gln.GaussianModel.Ramanujan.Module.Large.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.FreeRing

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Function

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] {𝒜 : G → σ} {R : Type} [Ring R]
  {M : GrMod 𝒜 (ModuleCat.{0} R)} {a b c g : G} {x y : B}

namespace Paths

def letter (M : GrMod 𝒜 (ModuleCat.{0} R)) : R ⊕ G × G × B → AddMonoid.End (∀ a, M.obj a)
  | .inl c => AddMonoidHom.mk' (c • ·) (smul_add c)
  | .inr (a, b, x) => AddMonoidHom.mk' (fun v => Pi.single b (M.act a b x (v a))) (by simp [Pi.single_add])

variable (𝒜 R) in
def words : FreeRing (R ⊕ G × G × B) →+* ∀ M : GrMod 𝒜 (ModuleCat.{0} R), AddMonoid.End (∀ a, M.obj a) := FreeRing.lift fun l M => letter M l

end Paths

variable (𝒜 R) in
def Paths : Type := (RingCon.ker (Paths.words 𝒜 R)).Quotient

namespace Paths

instance instRing : Ring (Paths 𝒜 R) := inferInstanceAs (Ring (RingCon.ker (Paths.words 𝒜 R)).Quotient)

variable (𝒜 R) in
def mk : FreeRing (R ⊕ G × G × B) →+* Paths 𝒜 R := RingCon.mk' _

variable (𝒜 R) in
def rep : Paths 𝒜 R →+* ∀ M : GrMod 𝒜 (ModuleCat.{0} R), AddMonoid.End (∀ a, M.obj a) := RingCon.kerLift _

instance : Module (Paths 𝒜 R) (∀ a, M.obj a) :=
  .compHom _ ((Pi.evalRingHom (fun M : GrMod 𝒜 (ModuleCat.{0} R) => AddMonoid.End (∀ a, M.obj a)) M).comp (rep 𝒜 R))

theorem ext {p q : Paths 𝒜 R} (h : ∀ (M : GrMod 𝒜 (ModuleCat.{0} R)) (v : ∀ a, M.obj a), p • v = q • v) : p = q :=
  RingCon.kerLift_injective (words 𝒜 R) (funext fun M => AddMonoidHom.ext (h M))

theorem mk_smul (l) (v : ∀ a, M.obj a) : mk 𝒜 R (.of l) • v = letter M l v := congr($(FreeRing.lift_of (fun l M => letter (𝒜 := 𝒜) M l) l) M v)

theorem inl_smul (c : R) (v : ∀ a, M.obj a) : mk 𝒜 R (.of (.inl c)) • v = c • v := mk_smul ..

theorem inr_smul (v : ∀ a, M.obj a) : mk 𝒜 R (.of (.inr (a, b, x))) • v = Pi.single (M := fun a => M.obj a) b (M.act a b x (v a)) := mk_smul ..

variable (𝒜 R) in
def scalar : R →+* Paths 𝒜 R :=
  .mk' ⟨⟨fun c => mk 𝒜 R (.of (.inl c)), ext (by simp [inl_smul])⟩, fun _ _ => ext (by simp [inl_smul, mul_smul])⟩
    fun _ _ => ext (by simp [inl_smul, add_smul])

variable (𝒜 R) in
def path (a b : G) : B →+ Paths 𝒜 R :=
  .mk' (fun x => mk 𝒜 R (.of (.inr (a, b, x)))) fun _ _ => ext (by simp [inr_smul, add_smul, Pi.single_add])

@[simp] theorem scalar_smul (c : R) (v : ∀ a, M.obj a) : scalar 𝒜 R c • v = c • v := mk_smul ..

@[simp] theorem path_smul (v : ∀ a, M.obj a) : path 𝒜 R a b x • v = Pi.single (M := fun a => M.obj a) b (M.act a b x (v a)) := mk_smul ..

theorem path_scalar (c : R) : path 𝒜 R a b x * scalar 𝒜 R c = scalar 𝒜 R c * path 𝒜 R a b x := ext (by simp [mul_smul, Pi.single_smul])

@[simp] theorem one_path : path 𝒜 R b b 1 * path 𝒜 R a b x = path 𝒜 R a b x := ext (by simp [mul_smul])

@[simp] theorem path_one : path 𝒜 R a b x * path 𝒜 R a a 1 = path 𝒜 R a b x := ext (by simp [mul_smul])

theorem one_path_of_ne (h : c ≠ b) : path 𝒜 R c c 1 * path 𝒜 R a b x = 0 := ext (by simp [mul_smul, h])

theorem path_of_ne (m : x ∈ 𝒜 g) (h : g + a ≠ b) : path 𝒜 R a b x = 0 := ext fun M => by simp [M.act_of_ne m h]

theorem path_mul (m : x ∈ 𝒜 g) (h : g + a = b) : path 𝒜 R a c (y * x) = path 𝒜 R b c y * path 𝒜 R a b x :=
  ext fun M => by simp [mul_smul, M.act_mul c y m h]

instance instAlgebraRat [Algebra ℚ R] : Algebra ℚ (Paths 𝒜 R) := ((scalar 𝒜 R).comp (algebraMap ℚ R)).toAlgebra' fun q p => by
  generalize (scalar 𝒜 R).comp (algebraMap ℚ R) = f
  have c : Commute ((Units.map f.toMonoidHom (.mk0 (q.den : ℚ) (by simp)) : (Paths 𝒜 R)ˣ) : Paths 𝒜 R) p := by simp [Nat.cast_commute]
  rw [← q.num_div_den, div_eq_mul_inv, map_mul, map_intCast]
  exact ((Int.cast_commute _ p).mul_left c.units_inv_left).eq

variable {N L P : Type} [AddCommGroup N] [Module (Paths 𝒜 R) N] [AddCommGroup L] [Module (Paths 𝒜 R) L] [AddCommGroup P] [Module (Paths 𝒜 R) P]

@[simps] def linear (f : N → L) (add : ∀ m n, f (m + n) = f m + f n) (h : ∀ c n, f (scalar 𝒜 R c • n) = scalar 𝒜 R c • f n)
    (k : ∀ a b x n, f (path 𝒜 R a b x • n) = path 𝒜 R a b x • f n) : N →ₗ[Paths 𝒜 R] L where
  toFun := f
  map_add' := add
  map_smul' p := by
    obtain ⟨w, rfl⟩ : ∃ w, mk 𝒜 R w = p := RingCon.mk'_surjective _ p
    induction w using FreeRing.induction_on with
    | neg_one => simpa using map_neg (AddMonoidHom.mk' f add)
    | of l => obtain c | ⟨a, b, x⟩ := l; exacts [h c, k a b x]
    | add _ _ p q => simp [add_smul, add, p, q]
    | mul _ _ p q => simp [mul_smul, p, q]

attribute [irreducible] scalar path

variable (𝒜 R a N) in
def piece : AddSubgroup N where
  carrier := {n | path 𝒜 R a a 1 • n = n}
  zero_mem' := smul_zero _
  add_mem' := by simp +contextual
  neg_mem' := by simp

@[simp] theorem piece_smul (n : piece 𝒜 R a N) : path 𝒜 R a a 1 • n.1 = n := n.2

theorem path_mem (n : N) : path 𝒜 R a b x • n ∈ piece 𝒜 R b N := (smul_smul ..).trans (by rw [one_path])

instance : SMul R (piece 𝒜 R a N) := ⟨fun c n => ⟨scalar 𝒜 R c • n.1, (smul_smul ..).trans (by rw [path_scalar, mul_smul, piece_smul])⟩⟩

@[simp] theorem coe_smul (c : R) (n : piece 𝒜 R a N) : (c • n).1 = scalar 𝒜 R c • n.1 := rfl

instance : Module R (piece 𝒜 R a N) :=
  letI := Module.compHom N (scalar 𝒜 R)
  Subtype.val_injective.module R (piece 𝒜 R a N).subtype fun _ _ => rfl

variable (a) in
@[simps] def pmap (f : N →ₗ[Paths 𝒜 R] L) : piece 𝒜 R a N →ₗ[R] piece 𝒜 R a L where
  toFun n := ⟨f n, (f.map_smul ..).symm.trans (congrArg f n.2)⟩
  map_add' _ _ := Subtype.ext (f.map_add ..)
  map_smul' _ _ := Subtype.ext (f.map_smul ..)

theorem mem_range_pmap {f : N →ₗ[Paths 𝒜 R] L} {l : piece 𝒜 R a L} : l.1 ∈ f.range → l ∈ (pmap a f).range := fun ⟨n, e⟩ =>
  ⟨⟨_, path_mem (a := a) (x := 1) n⟩, Subtype.ext (by simp [e])⟩

theorem pmap_injective {f : N →ₗ[Paths 𝒜 R] L} (h : Injective f) : Injective (pmap a f) := fun _ _ e => Subtype.ext (h congr($(e).1))

theorem pmap_surjective {f : N →ₗ[Paths 𝒜 R] L} (h : Surjective f) : Surjective (pmap a f) := fun _ => mem_range_pmap (h _)

theorem pmap_exact {f : N →ₗ[Paths 𝒜 R] L} {g : L →ₗ[Paths 𝒜 R] P} (h : Exact f g) : Exact (pmap a f) (pmap a g) := fun _ =>
  ⟨fun e => mem_range_pmap ((h _).1 congr($(e).1)), fun ⟨_, e⟩ => e ▸ Subtype.ext (h.apply_apply_eq_zero _)⟩

variable (𝒜 R)

abbrev split : ModuleCat.{0} (Paths 𝒜 R) ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj N :=
    { obj a := .of R (piece 𝒜 R a N)
      act a b := .mk' (fun x => ModuleCat.ofHom ⟨⟨fun n => ⟨path 𝒜 R a b x • n.1, path_mem _⟩, fun _ _ => Subtype.ext (smul_add ..)⟩,
        fun _ _ => Subtype.ext (by simp [smul_smul, path_scalar])⟩) fun _ _ => by ext; simp [add_smul]
      act_of_ne m h := by ext; simp [path_of_ne m h]
      act_one _ := by ext; simp
      act_mul _ _ m h := by ext; simp [path_mul m h, mul_smul] }
  map f := ⟨fun a => ModuleCat.ofHom (pmap a f.hom), fun _ _ _ => by ext; exact f.hom.map_smul ..⟩

abbrev whole : GrMod 𝒜 (ModuleCat.{0} R) ⥤ ModuleCat.{0} (Paths 𝒜 R) where
  obj M := .of _ (∀ a, M.obj a)
  map f := ModuleCat.ofHom <| linear (fun v a => f.app a (v a)) (fun _ _ => by ext; simp) (fun _ _ => by ext; simp) fun a b x v => funext fun c => by
    obtain rfl | n := eq_or_ne c b
    · simp only [path_smul, Pi.single_eq_same]; exact congr($(f.comm a c x) (v a))
    · simp [n]

instance : (split 𝒜 R).Additive where

instance : (whole 𝒜 R).Additive where

variable {𝒜 R} in
@[simps] def pieceEquiv (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) : piece 𝒜 R a (∀ a, M.obj a) ≃ₗ[R] M.obj a where
  toFun v := v.1 a
  invFun m := ⟨Pi.single a m, (path_smul _).trans (by simp)⟩
  map_add' _ _ := rfl
  map_smul' := by simp
  left_inv v := Subtype.ext (.trans (by rw [path_smul]; simp) v.2)
  right_inv _ := by simp

def splitWhole : whole 𝒜 R ⋙ split 𝒜 R ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => GrMod.isoMk (fun a => (pieceEquiv M a).toModuleIso) fun a b x =>
    ModuleCat.hom_ext (LinearMap.ext fun v => (congrFun (path_smul (M := M) v.1) b).trans (Pi.single_eq_same ..))) fun _ => rfl

variable (N) in
def pieces : N →ₗ[Paths 𝒜 R] (whole 𝒜 R).obj ((split 𝒜 R).obj (.of _ N)) :=
  linear (fun n a => ⟨_, path_mem (a := a) (x := 1) n⟩) (fun _ _ => funext fun _ => Subtype.ext (smul_add ..))
    (fun c n => .trans (funext fun _ => Subtype.ext (by simp [smul_smul, path_scalar])) (scalar_smul (M := (split 𝒜 R).obj (.of _ N)) ..).symm)
    fun a b x n => .trans (funext fun c => Subtype.ext <| by
      obtain rfl | h := eq_or_ne c b
      · simp [smul_smul]
      · simp [smul_smul, h, one_path_of_ne h]) (path_smul (M := (split 𝒜 R).obj (.of _ N)) _).symm

def splitAdj : split 𝒜 R ⊣ whole 𝒜 R where
  unit := ⟨fun N => ConcreteCategory.ofHom (C := ModuleCat _) (pieces 𝒜 R N), fun _ _ f =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => Subtype.ext (f.hom.map_smul ..).symm)⟩
  counit := (splitWhole 𝒜 R).hom
  left_triangle_components _ := GrMod.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun n => Subtype.ext n.2)
  right_triangle_components M := ModuleCat.hom_ext (LinearMap.ext fun v => funext fun a => (congrFun (path_smul (M := M) v) a).trans (by simp))

variable {𝒜 R} [BigLength R]

theorem mlen_piece_cokernel (f : N →ₗ[Paths 𝒜 R] L) : moduleLength R (piece 𝒜 R a (L ⧸ f.range)) = moduleLength R (piece 𝒜 R a L ⧸ (pmap a f).range) :=
  (moduleLength_congr ((pmap_exact f.exact_map_mkQ_range).linearEquivOfSurjective (pmap_surjective f.range.mkQ_surjective))).symm

theorem tsum_iSup_le {ι : Type*} [Preorder ι] [IsDirectedOrder ι] (f : G → ι → ENNReal) (h : ∀ a, Monotone (f a)) :
    ∑' a, ⨆ i, f a i ≤ ⨆ i, ∑' a, f a i :=
  ENNReal.summable.tsum_le_of_sum_le fun s => (ENNReal.finsetSum_iSup_of_monotone h).trans_le (iSup_mono fun _ => ENNReal.sum_le_tsum s)

variable (𝒜 R) in
def piecePi (a : G) (N : ℕ → ModuleCat.{0} (Paths 𝒜 R)) : piece 𝒜 R a (∀ n, N n) ≃ₗ[R] ∀ n, piece 𝒜 R a (N n) where
  toFun v n := ⟨v.1 n, congrFun v.2 n⟩
  invFun v := ⟨fun n => v n, funext fun n => (v n).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : BigLength (Paths 𝒜 R) where
  elen N := ∑' a, moduleLength R (piece 𝒜 R a N)
  elength_zero z := by have := ModuleCat.subsingleton_of_isZero z; simp
  elength_add S h := (tsum_congr fun _ => moduleLength_eq_add_of_exact (pmap_exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 h.exact))
    (pmap_injective h.moduleCat_injective_f) (pmap_surjective h.moduleCat_surjective_g)).trans ENNReal.tsum_add
  elength_le_iSup_fg N := by
    classical
    let A a (s : Finset N) := (pmap a (Submodule.span (Paths 𝒜 R) (s : Set N)).subtype).range
    have m a : Monotone (A a) := fun s t l => by rintro _ ⟨n, rfl⟩; exact mem_range_pmap ⟨⟨_, Submodule.span_mono l n.1.2⟩, rfl⟩
    refine (ENNReal.tsum_le_tsum fun a => ?_).trans ((tsum_iSup_le (fun a s => moduleLength R (A a s)) fun a _ _ l => moduleLength_mono (m a l)).trans
      (iSup_le fun s => le_iSup₂_of_le _ ⟨s, rfl⟩ (ENNReal.tsum_le_tsum fun _ => moduleLength_range_le _)))
    rw [← moduleLength_iSup_of_directed (m a).directed_le, ← moduleLength_top]
    exact moduleLength_mono fun n _ => Submodule.mem_iSup_of_mem {n.1} (mem_range_pmap ⟨⟨n, Submodule.subset_span (by simp)⟩, rfl⟩)
  elength_pi_le N := (ENNReal.tsum_le_tsum fun a => (moduleLength_congr (piecePi 𝒜 R a N)).trans_le (moduleLength_pi_le _)).trans ENNReal.tsum_comm.le
  elength_le_iSup_quot N A m z := by
    have e a n := moduleLength_congr (LinearMap.quotKerEquivOfSurjective _ (pmap_surjective (a := a) (A n).mkQ_surjective))
    have k {a n v} : v ∈ (pmap a (A n).mkQ).ker ↔ v.1 ∈ A n := by simp [Subtype.ext_iff]
    have l a : Antitone fun n => (pmap a (A n).mkQ).ker := fun _ _ l _ h => k.2 (m l (k.1 h))
    refine (ENNReal.tsum_le_tsum fun a => ?_).trans (tsum_iSup_le (fun a n => moduleLength R (piece 𝒜 R a (N ⧸ A n))) fun a _ _ l =>
      moduleLength_le_of_surjective _ (pmap_surjective (Submodule.factor_surjective (m l))))
    exact (elength_le_iSup_quot (.of R (piece 𝒜 R a N)) _ (l a) (eq_bot_iff.2 fun v h =>
      Subtype.ext (z.le ((Submodule.mem_iInf _).2 fun n => k.1 ((Submodule.mem_iInf _).1 h n))))).trans (iSup_mono fun n => (e a n).le)
  elength_limOne_le N f := by
    refine (ENNReal.tsum_le_tsum fun a => ?_).trans ENNReal.tsum_comm.le
    refine (mlen_piece_cokernel _).trans_le <| .trans (moduleLength_congr (Submodule.Quotient.equiv _ _ (piecePi 𝒜 R a N) ?_)).le <|
      (elength_limOne_le (fun n => .of R (piece 𝒜 R a (N n))) fun n => pmap a (f n)).trans (ENNReal.tsum_le_tsum fun n => (mlen_piece_cokernel (f n)).ge)
    ext v
    exact ⟨by rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨piecePi 𝒜 R a N u, rfl⟩, by rintro ⟨u, rfl⟩; exact ⟨_, ⟨(piecePi 𝒜 R a N).symm u, rfl⟩, rfl⟩⟩

theorem elen_eq_tsum (N : ModuleCat.{0} (Paths 𝒜 R)) : elen N = ∑' a, elen (((split 𝒜 R).obj N).obj a) := rfl

end Paths
end FormsAsCovers.Shear
