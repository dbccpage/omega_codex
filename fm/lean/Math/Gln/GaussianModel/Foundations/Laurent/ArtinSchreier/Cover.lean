import Gln.GaussianModel.Foundations.Laurent.ArtinSchreier.Operator
import Gln.GaussianModel.Foundations.Laurent.ArtinSchreier.ScalarSeries
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.AbelianCovers

noncomputable section
namespace GaussianFoundations.Laurent.Schreier
open Label Function
variable {R R' : Type} [OpField R] [OpField R'] {p : ℕ} [hp : Fact p.Prime] {f f' : Scalar R} {a b : Frame}

open Polynomial in
variable (p) in
theorem exists_companion {A : Type} [Ring A] [Nontrivial A] (φ : R →+* A) {f : A} (c : ∀ x, Commute x f) (S : Subring A) (h : ∀ x, φ x ∈ S) (k : f ∈ S) :
    ∃ x ∈ S, x ^ p - x = f := by
  suffices e : ∀ (k A : Type) [CommRing k] [Nontrivial k] [Ring A] [Algebra k A] (φ : R →+* A) (f : k), ∃ x : A, x ^ p - x = algebraMap k A f by
    obtain ⟨x, e⟩ := e (Subring.center S) S (φ.codRestrict S h) ⟨⟨f, k⟩, Subring.mem_center_iff.2 fun x => Subtype.ext (c x)⟩
    exact ⟨x, x.2, congrArg Subtype.val e⟩
  intro k A _ _ _ _ φ f
  let P := X ^ p - (X + C f)
  have d : P.natDegree = p := by rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp.out.one_lt]
  have b := (AdjoinRoot.powerBasis' (g := P) (monic_X_pow_sub (by simpa using hp.out.one_lt))).basis.reindex (finCongr d)
  obtain ⟨E, m, s, -⟩ := exists_matrix_units R (Fin p)
  have α : AdjoinRoot P →ₐ[k] A := .comp (.ofLinearMap (∑ i, ∑ j, (Matrix.entryLinearMap k k i j).smulRight (φ (E i j)))
    (by simpa [Matrix.one_apply] using congrArg φ s) fun A B => by
      simp [Finset.sum_mul]; simp [Finset.mul_sum, ← map_mul, m, apply_ite φ, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm) (Algebra.leftMulMatrix b)
  have e : aeval (α (.root P)) (X ^ p - (X + C f)) = 0 := by rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  exact ⟨α (.root P), by simpa [← sub_sub, sub_eq_zero] using e⟩

theorem exists_copies {α : Type} [MulAction Sym α] [Nominal α] (x : α) : ∃ B : Frame →[Sym] α, ∀ a, ∃ g : Sym, B a = g • x := by
  obtain ⟨c, f⟩ := Frame.exists_fresh x
  obtain ⟨a, -, l⟩ := f.symm.exists_frame
  obtain ⟨B, rfl⟩ := a.exists_hom (x := x) fun g e => l.fixed (Set.forall_mem_range.2 (Frame.smul_eq_iff.1 e))
  exact ⟨B, fun b => (a.exists_smul_eq b).imp fun g e => by simp [← e]⟩

variable (p f) in
structure Root where
  toFun : Frame → R
  smul (g : Sym) (a : Frame) : g • toFun a = toFun (g • a)
  eq (a : Frame) : toFun a ^ p - toFun a = algebraMap _ R f

attribute [simp] Root.smul

instance : CoeFun (Root p f) fun _ => Frame → R := ⟨Root.toFun⟩

omit hp in
theorem Root.apply_apart {γ : Type*} [MulAction Sym γ] {z : γ} {B : Root p f} (h : a ⫫ z) : B a ⫫ z := h.of (by simp +contextual)

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply Root.apply_apart)

variable (p f) in
theorem exists_root (φ : R' →ₒ R) (S : Subring R) (h : ∀ x, φ x ∈ S) (k : algebraMap _ R f ∈ S) (c : ∀ g : Sym, ∀ x ∈ S, g • x ∈ S) :
    ∃ B : Root p f, ∀ a, B a ∈ S := by
  obtain ⟨x, m, e⟩ := exists_companion p φ.toRingHom (Algebra.commute_algebraMap_right f) S h k
  obtain ⟨B, q⟩ := exists_copies x
  choose g q using q
  exact ⟨⟨B, by simp, fun a => by simpa [q, smul_sub] using congrArg (g a • ·) e⟩, fun a => by simpa only [q] using c _ _ m⟩

instance : Nonempty (Root p f) := (exists_root p f (.id R) ⊤ (by simp) trivial (by simp)).nonempty

variable [CharP (Scalar R) p] [CharP (Scalar R') p] {Y Z : Cover R (Cyc p)}

theorem op_prod (ab : a ⫫ b) : op ((Y.prod Z).push (.mul _) a b) = op (Y a.fst b.fst) + op (Z a.snd b.snd) := by
  rw [← op_mul (Apart.labels (by apart))]; simp [ab]; rfl

namespace Root
variable (B B' B'' : Root p f)

theorem sub_pow (h : a ⫫ b) : (B a - B' b) ^ p = B a - B' b := by
  rw [sub_pow_char_of_commute p (Apart.commute (by apart))]; linear_combination (norm := abel) B.eq a - B'.eq b

def link : Link R (Cyc p) := .of (fun a b => label (B a - B' b)) fun g a b h => op_injective <| by
  rw [← smul_op, op_label (B.sub_pow B' h), op_label (B.sub_pow B' (h.smul g))]; simp [smul_sub]

@[simp] theorem op_link (h : a ⫫ b) : op (B.link B' a b) = B a - B' b := by rw [link, Link.of_apply h, op_label (B.sub_pow B' h)]

theorem comp : Link.Comp (B.link B') (B'.link B'') (B.link B'') := fun a b c ab ac bc => by
  rw [isMul_iff_op, op_link _ _ ab, op_link _ _ ac, op_link _ _ bc]
  exact ⟨.sub_left (Apart.commute (by apart)) (.sub_right (.refl _) (Apart.commute (by apart))), by abel⟩

def cover : Cover R (Cyc p) := ⟨_, B.comp B B⟩

@[simp] theorem op_cover (h : a ⫫ b) : op (B.cover a b) = B a - B b := B.op_link B h

end Root

variable (p f) in
def artinSchreier : CoverClass R (Cyc p) := (Classical.arbitrary (Root p f)).cover.cls

@[simp] theorem Root.cls_cover (B : Root p f) : B.cover.cls = artinSchreier p f := Cover.cls_eq_iff.2 ⟨B.link _, Root.comp .., Root.comp ..⟩

theorem Root.cls_eq (B : Root p f) (h : ∀ a b, a ⫫ b → op (Y a b) = B a - B b) : Y.cls = artinSchreier p f := by
  rw [← B.cls_cover]; congr 1; exact Cover.ext fun a b ab => op_injective (by simp [h, ab])

theorem artinSchreier_add : artinSchreier p (f + f') = artinSchreier p f * artinSchreier p f' := by
  obtain ⟨B, B'⟩ := Classical.arbitrary (Root p f × Root p f')
  rw [← B.cls_cover, ← B'.cls_cover, ← Cover.cls_mul]
  refine (Root.cls_eq ⟨fun a => B a.fst + B' a.snd, by simp, fun a => ?_⟩ fun a b ab => ?_).symm
  · rw [add_pow_char_of_commute p (Apart.commute (by apart)), map_add, ← B.eq a.fst, ← B'.eq a.snd]; abel
  · rw [op_prod ab, B.op_cover (by apart), B'.op_cover (by apart), add_sub_add_comm]

@[simp] theorem image_artinSchreier (φ : R →ₒ R') : (artinSchreier p f).image φ = artinSchreier p (φ.scalar f) := by
  have B := Classical.arbitrary (Root p f)
  rw [← B.cls_cover, ← Cover.cls_image]
  exact Root.cls_eq ⟨fun a => φ (B a), by simp [← map_smul], fun a => by simpa using congrArg φ (B.eq a)⟩ (by simp +contextual)

theorem exists_scalar_of_frame {x : Frame → R} (s : ∀ (g : Sym) a, g • x a = x (g • a)) (e : ∀ a b, a ⫫ b → x a = x b) :
    ∃ c : Scalar R, ∀ a, x a = algebraMap _ R c := by
  have k (a b) : x a = x b := let ⟨c, f⟩ := Frame.exists_fresh (a, b); (e c a (apart_prod.1 f).1).symm.trans (e c b (apart_prod.1 f).2)
  exact (exists_scalar (x := x default) fun g => (s ..).trans (k ..)).imp fun c q a => (k ..).trans (Eq.symm q)

theorem artinSchreier_eq_one : artinSchreier p f = 1 ↔ ∃ y, y ^ p - y = f := by
  refine ⟨fun h => ?_, fun ⟨y, e⟩ => ?_⟩
  · have B := Classical.arbitrary (Root p f)
    obtain ⟨u, s⟩ := Cover.iso_one_iff.1 (Cover.cls_eq_one.1 (B.cls_cover.trans h))
    obtain ⟨y, e⟩ := exists_scalar_of_frame (x := fun a => B a - op (u a)) (by simp [smul_sub]) fun a b ab =>
      sub_eq_sub_iff_sub_eq_sub.1 ((B.op_cover ab).symm.trans (s.op_eq ab))
    refine ⟨y, (algebraMap _ R).injective ?_⟩
    rw [← B.eq default, eq_add_of_sub_eq (e _), add_pow_char_of_commute p (Algebra.commute_algebraMap_left ..)]; simp
  · rw [← Cover.cls_one]; exact (Root.cls_eq ⟨fun _ => algebraMap _ R y, by simp, by simp [← e]⟩ (by simp)).symm

theorem artinSchreier_sub : artinSchreier p (f - f') = artinSchreier p f / artinSchreier p f' := by
  rw [eq_div_iff_mul_eq', ← artinSchreier_add, sub_add_cancel]

@[simp] theorem artinSchreier_zero : artinSchreier p (0 : Scalar R) = 1 := by simpa using artinSchreier_sub (R := R) (f := 0) (f' := 0)
@[simp] theorem artinSchreier_neg : artinSchreier p (-f) = (artinSchreier p f)⁻¹ := by simpa using artinSchreier_sub (f := 0) (f' := f)

theorem artinSchreier_eq_iff : artinSchreier p f = artinSchreier p f' ↔ f - f' ∈ wp p := by
  rw [← div_eq_one, ← artinSchreier_sub, artinSchreier_eq_one, mem_wp]

theorem exists_equation {B : Frame → R} (s : ∀ (g : Sym) a, g • B a = B (g • a)) (h : ∀ a b, a ⫫ b → op (Y a b) = B a - B b) :
    ∃ f, Y.cls = artinSchreier p f ∧ ∀ a, B a ^ p - B a = algebraMap _ R f := by
  obtain ⟨f, e⟩ := exists_scalar_of_frame (x := fun a => B a ^ p - B a) (by simp [smul_sub, s]) fun a b ab => by
    have : B a ⫫ B b := (ab.symm.of (by simp +contextual [s])).symm.of (by simp +contextual [s])
    rw [sub_eq_sub_iff_sub_eq_sub, ← sub_pow_char_of_commute p this.commute, ← h a b ab, op_pow]
  exact ⟨f, Root.cls_eq ⟨B, s, e⟩ h, e⟩

end GaussianFoundations.Laurent.Schreier
