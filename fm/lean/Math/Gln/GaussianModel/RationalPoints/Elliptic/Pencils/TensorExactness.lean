import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.RestrictionOfPoint
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.ExtensionToPoint
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.PositiveExponents
import Gln.GaussianModel.RationalPoints.Elliptic.FlatProduct

noncomputable section
namespace GaussianFoundations.Points.Pencils
open Variety Matrix
variable {k : Type} [Field k] {X Y Z ι V D : Type} [Variety k X] [Variety k Y] [Variety k Z] [AddCommGroup V] [Module k V]

theorem Mod.square_of_quotients [AddCommGroup D] [Module (Z → k) D] {F : Mod Z D} {s t e} {s' t' : X → k} {e'} (hs : IsForm e s) (ht : IsForm e t)
    (h : ∀ d, ∃ (D' : Type) (_ : AddCommGroup D') (_ : Module (X → k) D') (F' : Mod X D') (d' : _) (Φ : D →+ D'), F'.Square s' t' e' e' ∧
      Function.Surjective Φ ∧ (∀ v, Φ (s • v) = s' • Φ v ∧ Φ (t • v) = t' • Φ v) ∧
      ∀ (n : ℕ) v, (v ∈ F.N (d + n • e) ↔ Φ v ∈ F'.N (d' + n • e')) ∧ (v ∈ F.Z (d + n • e) ↔ Φ v ∈ F'.Z (d' + n • e'))) : F.Square s t e e := by
  refine ⟨hs, ht, fun d => ?_, fun d => ?_, fun d => ?_⟩
  all_goals
    obtain ⟨D', _, _, F', d', Φ, q, o, m, h⟩ := h d
    have h₀ := h 0; have h₁ := h 1; have h₂ := h 2
    simp only [zero_smul, one_smul, two_smul, add_zero, ← add_assoc] at h₀ h₁ h₂
    simp only [h₀, h₁, h₂, map_sub, m]
  exacts [fun {_} => q.left d', fun {_ _} a b c => o.exists.1 (q.middle d' a b c), fun {_} a => by simpa only [o.exists] using q.right d' a]

variable (Z X Y) in
structure Split where
  pt : Z ≃ X × Y
  deg : (Idx Z →₀ ℕ) ≃+ (Idx X →₀ ℕ) × (Idx Y →₀ ℕ)
  form {d f g} : IsForm (deg d).1 f → IsForm (deg d).2 g → IsForm d fun p => f (pt p).1 * g (pt p).2
  span {d h} {A : Submodule k (Z → k)} : IsForm d h → (∀ f g, IsForm (deg d).1 f → IsForm (deg d).2 g → (fun p => f (pt p).1 * g (pt p).2) ∈ A) → h ∈ A

namespace Split
variable (S : Split X Y Z) {d e : Idx Z →₀ ℕ} {a : Idx X →₀ ℕ} {b : Idx Y →₀ ℕ}

def swap : Split Y X Z := ⟨S.pt.trans (.prodComm ..), S.deg.trans .prodComm, fun h h' => (S.form h' h).congr fun _ => mul_comm ..,
  fun h H => S.span h fun f g hf hg => by simpa [mul_comm] using H g f hg hf⟩

def box : (X → k) →ₗ[k] (Y → k) →ₗ[k] Z → k := (LinearMap.mul k _).compl₁₂ (.funLeft k k fun p => (S.pt p).1) (.funLeft k k fun p => (S.pt p).2)

@[simp] theorem box_apply (f g p) : S.box f g p = f (S.pt p).1 * g (S.pt p).2 := rfl
@[simp] theorem box_swap (f g) : S.swap.box g f = S.box f g := funext fun _ => mul_comm ..
@[simp] theorem deg_swap : S.swap.deg d = (S.deg d).swap := rfl
theorem box_mul (f g f' g') : S.box f g * S.box f' g' = S.box (f * f') (g * g') := funext fun _ => mul_mul_mul_comm ..
theorem mul_box (f : X → k) (f' g) : (fun p => f (S.pt p).1) * S.box f' g = S.box (f * f') g := funext fun _ => (mul_assoc ..).symm

theorem forall_boxes {φ : ι → Dual Z V} {W : Submodule k (ι → V)} :
    (∀ h, IsForm d h → (φ · h) ∈ W) ↔ ∀ f g, IsForm (S.deg d).1 f → IsForm (S.deg d).2 g → (φ · (S.box f g)) ∈ W :=
  ⟨fun H _ _ hf hg => H _ (S.form hf hg), fun H _ h => S.span (A := W.comap (.pi fun i => Dual.of.symm (φ i))) h H⟩

theorem null_boxes {φ : Dual Z V} : φ ∈ null V d ↔ ∀ f g, IsForm (S.deg d).1 f → IsForm (S.deg d).2 g → φ (S.box f g) = 0 := by
  simpa [funext_iff, mem_null] using S.forall_boxes (φ := fun _ : Unit => φ) (W := ⊥) (d := d)

def slice (φ : Dual Z V) (g : Y → k) : Dual X V := .of (Dual.of.symm φ ∘ₗ S.box.flip g)

@[simp] theorem slice_apply (φ : Dual Z V) (g f) : S.slice φ g f = φ (S.box f g) := rfl

theorem forall_bas {φ : ι → Dual Z V} {W : Submodule k (ι → V)} (q : S.deg d = (a, b)) :
    (∀ h, IsForm d h → (φ · h) ∈ W) ↔ ∀ l m, (φ · (S.box (bas a l) (bas b m))) ∈ W := by
  rw [S.forall_boxes, q]
  exact ⟨fun h l m => h _ _ (isForm_bas l) (isForm_bas m), fun h f g hf hg => (forall_forms (φ := fun i => S.slice (φ i) g)).2
    (fun l => by simpa using (forall_forms (φ := fun i => S.swap.slice (φ i) (bas a l))).2 (by simpa using h l) g hg) f hf⟩

def along (F : Mod X (Dual X V)) : Mod Z (Dual Z V) where
  N d := ⨅ g, ⨅ _ : IsForm (S.deg d).2 g, (F.N (S.deg d).1).comap (.mk' (S.slice · g) fun _ _ => rfl)
  Z := null V
  smulZ := smul_null
  smulN {d e h φ} hh m := by
    simp only [AddSubgroup.mem_iInf, map_add] at m ⊢
    refine fun g hg => S.span (A := ⟨⟨⟨{h | S.slice (h • φ) g ∈ F.N (S.deg d).1}, fun a b => ?_⟩, ?_⟩, fun c h a => ?_⟩) hh fun f g' hf hg' => ?_
    · exact as (add_mem a b) rfl (by ext; simp [add_mul])
    · exact as (N := F.N) (zero_mem _) rfl (by ext; simp)
    · exact as (F.mulN (.const c) a (S.deg d).1) rfl (by ext; simp [Dual.const_mul, -slice_apply]; simp)
    · exact as (F.smulN hf (m (g * g') (hg.mul hg'))) rfl (Dual.ext fun _ => congrArg φ (by ext; simp; ring))

theorem mem_along {F : Mod X (Dual X V)} {φ} : φ ∈ (S.along F).N d ↔ ∀ g, IsForm (S.deg d).2 g → S.slice φ g ∈ F.N (S.deg d).1 := by
  simp only [along, AddSubgroup.mem_iInf]; rfl

variable (P : VPoint X V) (Q : VPoint Y V)

def both : Mod Z (Dual Z V) where
  N d := (S.along (restrict P.toPrePoint)).N d ⊓ (S.swap.along (restrict Q.toPrePoint)).N d
  Z := null V
  smulN h m := ⟨Mod.smulN _ h m.1, Mod.smulN _ h m.2⟩
  smulZ := smul_null

theorem both_swap : S.swap.both Q P = S.both P Q := by unfold both; congr 1; ext1; exact inf_comm ..
@[simp] theorem both_Z : (S.both P Q).Z = null V := rfl

variable [Ground k] {P Q}

theorem mem_along_bas {R : PrePoint X V} {φ} (q : S.deg d = (a, b)) :
    φ ∈ (S.along (restrict R)).N d ↔ ∀ m, (fun l => φ (S.box (bas a l) (bas b m))) ∈ R (full a) := by
  rw [mem_along, q]; simpa [mem_restrict] using forall_forms (d := b) (W := R (full a)) (φ := fun l => S.swap.slice φ (bas a l))

theorem mem_both {φ} (q : S.deg d = (a, b)) : φ ∈ (S.both P Q).N d ↔
    (∀ m, (fun l => φ (S.box (bas a l) (bas b m))) ∈ P (full a)) ∧ ∀ l, (fun m => φ (S.box (bas a l) (bas b m))) ∈ Q (full b) :=
  (S.mem_along_bas q).and ((S.swap.mem_along_bas (a := b) (b := a) (by simp [q])).trans (by simp))

theorem square_sub {W : Submodule k (ι → V)} (h : ∀ b, P.Flat (tensor W (Q (full b)))) {j} (q : S.deg e = (.single j 1, 0)) :
    ((S.both P Q).sub W).Square (fun p => pen (proj (S.pt p).1 j) 0) (fun p => pen (proj (S.pt p).1 j) 1) e e := by
  have f l : IsForm e fun p => pen (proj (S.pt p).1 j) l := by simpa using S.form (d := e) (g := 1) (by rw [q]; exact .pen j l) (by rw [q]; exact .const 1)
  refine Mod.square_of_quotients (s' := fun p => pen (proj p j) 0) (t' := fun p => pen (proj p j) 1) (e' := .single j 1) (f 0) (f 1) fun d => ?_
  rcases r : S.deg d with ⟨a, b⟩
  let Φ : (ι → Dual Z V) →+ Dual X (ι × Bas b → V) := .mk' (fun φ => .of (.pi fun i => Dual.of.symm (S.slice (φ i.1) (bas b i.2)))) fun _ _ => rfl
  have hΦ φ f : Φ φ f = fun i => φ i.1 (S.box f (bas b i.2)) := rfl
  refine ⟨_, _, _, _, a, Φ, exact_restrict (h b).point j, fun ψ => ?_, fun φ => ?_, fun n φ => ?_⟩
  · choose c hc using fun m : Bas b => exists_dual (d := b) (Pi.single m (1 : k))
    let T m : (Z → k) →ₗ[k] X → k := .pi fun x => Dual.of.symm (c m) ∘ₗ .funLeft k k fun y => S.pt.symm (x, y)
    have hT m f g : T m (S.box f g) = c m g • f := funext fun x => by
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul]; exact congrArg (c m) (by ext; simp)
    exact ⟨fun i => .of (∑ m, LinearMap.proj (i, m) ∘ₗ Dual.of.symm ψ ∘ₗ T m), by ext; simp [hΦ, hT, hc, Pi.single_apply, apply_ite, ite_apply]⟩
  · constructor <;> ext <;> simp [hΦ, ← mul_box]
  · have r : S.deg (d + n • e) = (a + n • .single j 1, b) := by simp [r, q]
    generalize a + n • .single j 1 = a at r
    constructor
    · rw [Mod.mem_sub_N_iff, S.forall_bas r, mem_restrict]; simp [S.mem_both r, hΦ]; constructor <;> simp +contextual
    · have := S.forall_bas (φ := φ) (W := ⊥) r
      rw [Mod.mem_sub_Z_iff, show (restrict _).Z = null _ from rfl, mem_null_bas]; simp [funext_iff, hΦ, mem_null] at this ⊢; grind

theorem exists_kernel (q : S.deg e = (a, 0)) :
    ∃ E : X → Submodule k (Bas a → k), Subbundle E ∧ (S.both P Q).IsKernel (fun l p => bas a l (S.pt p).1) e (P E) := by
  refine ⟨_, (subbundle_full a).perp, fun l => by simpa using S.form (d := e) (g := 1) (by rw [q]; exact isForm_bas l) (by rw [q]; exact .const 1),
    fun p => exists_bas_ne a _, fun d φ m => ?_⟩
  have h g (hg : IsForm (S.deg d).2 g) := matrixAction_mem_null_iff (R := P.toPrePoint) (d := (S.deg d).1) (A := fun p => of fun (_ : Unit) l => bas a l p)
    (fun _ => isForm_bas) (subbundle_full a).perp (fun p v => by simp only [full, mem_perp_span, Set.mem_singleton_iff, forall_eq]; simp [funext_iff, mulVec]) (φ := fun i => S.slice (φ i) g)
    fun i => by simpa [q] using S.mem_along.1 (m i).1 g (by simpa [q])
  rw [both_Z, S.null_boxes, S.forall_boxes]; simp [matrixAction_apply, q, mul_box, mem_null] at h ⊢
  exact ⟨fun H f g hf hg => (h g hg).1 (H · g · hg) f hf, fun H f g hf hg => (h g hg).2 (H · g · hg) f hf⟩

theorem mem_of_gives {R} (h : (S.both P Q).Gives R) (c : P.Commute Q) [Fintype ι] {E : X → Submodule k (ι → k)} (b : Subbundle E) {x} :
    x ∈ R (fun p => E (S.pt p).1) ↔ x ∈ P E ∧ ∀ i, x i ∈ Q.base := by
  obtain ⟨N, n, A, hA, r⟩ := b.exists_steady.exists
  obtain ⟨e, q⟩ := S.deg.surjective (uniform X N, 0)
  have := h (A := fun p => A (S.pt p).1) (a := e) ⟨fun i j => by simpa using S.form (d := e) (g := 1) (by rw [q]; exact hA.deg i j) (by rw [q]; exact .const 1), fun _ _ => hA.rank ..⟩
  simp only [r] at this; rw [this, Mod.mem_image']
  constructor
  · rintro ⟨φ, m, rfl⟩
    refine ⟨?_, fun i => sum_mem fun j _ => ?_⟩
    · convert sum_mem (t := .univ) fun j _ => S.mem_along.1 (m j).1 1 (by rw [q]; exact .const 1) (u := fun i p => A p i j) b (fun i => by rw [q]; exact hA.deg i j)
        fun p => r p ▸ ⟨Pi.single j 1, by ext; simp⟩
      simp; congr! 2; ext; simp
    · convert apply_mem_base (f := 1) (S.swap.mem_along.1 (m j).2 (A · i j) (by simpa [q] using hA.deg i j)) (by rw [deg_swap, q]; exact .const 1)
      simp; congr 1; ext; simp
  · intro m
    obtain ⟨x₀, y₀⟩ := S.pt (Variety.nonempty Z).some
    have fl := c.left (Subbundle.const (⊤ : Submodule k (Unit → k)))
    have m : (fun i _ => x i) ∈ fl.point E := by simpa
    obtain ⟨ψ, hψ, z⟩ := exists_sub_matrixAction_mem_null_point (d := 0) fl.point hA.deg b (by simp [← r]) (φ := fun i => .of ((LinearMap.proj x₀ : (X → k) →ₗ[k] k).smulRight fun _ => x i))
      (fun i => mem_restrict_zero (by simpa using PrePoint.mem_base _ m i)) fun f _ => Submodule.smul_mem _ (f x₀) m
    let φ j : Dual Z V := .of (LinearMap.proj () ∘ₗ Dual.of.symm (ψ j) ∘ₗ .funLeft k k fun x => S.pt.symm (x, y₀))
    have hφ j f g : φ j (S.box f g) = g y₀ • ψ j f () := by rw [← Pi.smul_apply, ← map_smul]; exact congrArg (ψ j · ()) (by ext; simp [mul_comm])
    refine ⟨φ, fun j => ⟨S.mem_along.2 fun g _ => ?_, S.swap.mem_along.2 fun f hf => ?_⟩, funext fun i => ?_⟩
    · rw [q, mem_restrict]; simp only [zero_add, mem_restrict, slice_apply, hφ] at hψ ⊢
      exact Submodule.smul_mem _ (g y₀) ((fl.mem_point.1 (hψ j)).1 ())
    · simp only [deg_swap, q, Prod.swap] at hf ⊢
      exact mem_restrict_zero (by simpa [hφ] using Q.mem_top.1 (apply_mem_base (hψ j) (by simpa using hf)).2 ())
    · have := congrFun (mem_null_zero.1 (z i)) ()
      simp [matrixAction_apply, sub_eq_zero] at this; rw [this]; congr! 1 with j; exact congrArg (ψ j · ()) (by ext; simp)

end Split
end GaussianFoundations.Points.Pencils
