import Gln.GaussianModel.QuaternionForms.Foundations.Ring

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

class CField (E : Type) extends OpField E where
  const : Subring E
  isClosed_const : IsClosed (const : Set E)
  smul_const (g : 𝔖) {c : E} : c ∈ const → g • c ∈ const
  regular_const {c : E} : c ∈ const → ∃ d ∈ const, c * d * c = c
  fraction_const : ∃ c ∈ const, 0 < ‖c‖ ∧ ‖c‖ < 1
  swaps_const (g : 𝔖) (T : Set Site) (x : ℕ → E) : T.Countable → (∀ s ∈ T, g s = s) →
    ∃ θ ∈ const, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, θ * x n = g • x n * θ

abbrev consts (E : Type) [CField E] : Subring E := CField.const

structure IsValuation {E : Type} [CField E] (v : E → EReal) : Prop where
  zero : v 0 = ⊤
  const {c : E} : c ∈ consts E → c ≠ 0 → v c = 0
  add (a b : E) : min (v a) (v b) ≤ v (a + b)
  mul (a b : E) : v a + v b ≤ v (a * b)
  dense : Dense {a : E | ⊥ < v a}
  split (a : E) (s : ℝ) : ∃ g g' : Eˣ, 0 ≤ v g ∧ 0 ≤ v ↑g⁻¹ ∧ 0 ≤ v g' ∧ 0 ≤ v ↑g'⁻¹ ∧ ∃ e ∈ consts E, e * e = e ∧
    ∃ a' a'' b, g * a * g' = a' + a'' ∧ e * a' * e = a' ∧ (1 - e) * a'' * (1 - e) = a'' ∧
      a' * b = e ∧ (-s : ℝ) ≤ v b ∧ s ≤ v a'' ∧ a'' ∈ closure {c | s < v c}
  small {ε : ℝ} : 0 < ε → ∃ a : Eˣ, 0 < v a ∧ (-ε : ℝ) < v ↑a⁻¹

class VField (E : Type) extends CField E where
  v : E → EReal
  isValuation : IsValuation v

export VField (v)

variable {E E' E'' R R' : Type}

section
variable [CField E]

variable (E) in
def Const : Type := consts E

namespace Const

instance instRing : Ring (Const E) := inferInstanceAs (Ring (consts E))
@[coe] def val (c : Const E) : E := c.1
instance : CoeOut (Const E) E := ⟨val⟩
def mk (c : E) (h : c ∈ consts E) : Const E := ⟨c, h⟩

variable (c d : Const E)

@[simp] theorem mem : (c : E) ∈ consts E := c.2
@[ext] theorem ext {c d : Const E} (h : (c : E) = d) : c = d := Subtype.ext h
@[simp, norm_cast] theorem coe_inj {c d : Const E} : (c : E) = d ↔ c = d := Const.ext_iff.symm
@[simp] theorem coe_mk (c : E) (h) : (mk c h : E) = c := rfl
@[simp, norm_cast] theorem coe_zero : ((0 : Const E) : E) = 0 := rfl
@[simp, norm_cast] theorem coe_one : ((1 : Const E) : E) = 1 := rfl
@[simp, norm_cast] theorem coe_add : ((c + d : Const E) : E) = c + d := rfl
@[simp, norm_cast] theorem coe_sub : ((c - d : Const E) : E) = c - d := rfl
@[simp, norm_cast] theorem coe_neg : ((-c : Const E) : E) = -c := rfl
@[simp, norm_cast] theorem coe_mul : ((c * d : Const E) : E) = c * d := rfl
@[simp, norm_cast] theorem coe_pow (n : ℕ) : ((c ^ n : Const E) : E) = (c : E) ^ n := rfl
instance : CanLift E (Const E) val (· ∈ consts E) := ⟨fun c h => ⟨mk c h, rfl⟩⟩
instance : SMul 𝔖 (Const E) := ⟨fun g c => mk (g • (c : E)) (CField.smul_const g c.2)⟩
@[simp, norm_cast] theorem coe_smul (g : 𝔖) : ((g • c : Const E) : E) = g • (c : E) := rfl

instance : MulSemiringAction 𝔖 (Const E) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  smul_one _ := by ext; simp
  smul_mul _ _ _ := by ext; simp

variable {c} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

@[simp] theorem lies_coe {S} : Lies S (c : E) ↔ Lies S c := by simp only [Lies, Const.ext_iff, coe_smul]
@[simp] theorem coe_apart_iff : (c : E) ⫫ z ↔ c ⫫ z := by simp only [Apart, lies_coe]
theorem coe_apart (h : c ⫫ z) : (c : E) ⫫ z := coe_apart_iff.2 h

@[simp] theorem isUnit_coe : IsUnit (c : E) ↔ IsUnit c := by
  refine ⟨fun u => ?_, fun u => IsUnit.map (M := consts E) (consts E).subtype u⟩
  obtain ⟨d, m, e⟩ := CField.regular_const c.mem
  exact isUnit_iff_exists.2 ⟨mk d m, ext (u.mul_right_cancel (by simpa using e)), ext (u.mul_left_cancel (by simpa [mul_assoc] using e))⟩

instance : OpField (Const E) where
  toMetricSpace := inferInstanceAs (MetricSpace (consts E))
  norm c := ‖(c : E)‖
  dist_eq c d := OpField.dist_eq (c : E) d
  norm_one := OpField.norm_one (R := E)
  rank_mul_le_left c d := rank_mul_le_left (c : E) d
  rank_mul_le_right c d := rank_mul_le_right (c : E) d
  rank_add a b c d := rank_add (R := E) (congrArg val a) (congrArg val b) (congrArg val c) (congrArg val d)
  regular c := let ⟨d, m, e⟩ := CField.regular_const c.mem; ⟨mk d m, ext e⟩
  complete := CField.isClosed_const.completeSpace_coe
  lies _ := lies_coe.1 (Nominal.lies _)
  tensor h := (OpField.tensor (coe_apart (coe_apart h).symm).symm).imp ext id
  exists_fraction := let ⟨c, m, h⟩ := CField.fraction_const (E := E); ⟨mk c m, h⟩
  swaps g T x c f :=
    let ⟨θ, m, u, l, e⟩ := CField.swaps_const g T (fun n => (x n : E)) c f
    ⟨mk θ m, isUnit_coe.1 u, lies_coe.1 l, fun n => ext (e n)⟩

variable (E) in
def incl : Const E →ₒ E := ⟨(consts E).subtype, fun _ _ => rfl, fun _ => rfl⟩

@[simp] theorem incl_apply : incl E c = c := rfl
@[simp, norm_cast] theorem rank_coe : ‖(c : E)‖ = ‖c‖ := rfl

end Const
end

variable [VField E] [VField E'] [VField E''] {a b : E} {s s' : ℝ}

@[simp] theorem v_zero : v (0 : E) = ⊤ := VField.isValuation.zero
theorem v_const (h : a ∈ consts E) (n : a ≠ 0) : v a = 0 := VField.isValuation.const h n
theorem v_const_nonneg (h : a ∈ consts E) : 0 ≤ v a := by by_cases n : a = 0 <;> simp [n, v_const h]
@[simp] theorem v_one : v (1 : E) = 0 := v_const (one_mem _) one_ne_zero
theorem le_v_add {r : EReal} (h : r ≤ v a) (k : r ≤ v b) : r ≤ v (a + b) := (le_min h k).trans (VField.isValuation.add a b)
theorem v_add_v_le (a b : E) : v a + v b ≤ v (a * b) := VField.isValuation.mul a b
theorem le_v_mul (h : s ≤ v a) (k : s' ≤ v b) : (s + s' : ℝ) ≤ v (a * b) := (add_le_add h k).trans (v_add_v_le a b)
theorem v_le_mul_left (h : 0 ≤ v a) (b : E) : v b ≤ v (a * b) := (le_add_of_nonneg_left h).trans (v_add_v_le a b)
theorem v_le_mul_right (h : 0 ≤ v b) (a : E) : v a ≤ v (a * b) := (le_add_of_nonneg_right h).trans (v_add_v_le a b)

@[simp] theorem v_neg (a : E) : v (-a) = v a := by
  have h (a : E) : v a ≤ v (-a) := by simpa using v_le_mul_left (v_const_nonneg (neg_mem (one_mem (consts E)))) a
  exact le_antisymm (by simpa using h (-a)) (h a)

@[simp] theorem v_smul (g : 𝔖) (a : E) : v (g • a) = v a := by
  have h (g : 𝔖) (a : E) : v a ≤ v (g • a) := by
    obtain ⟨θ, m, u, -, e⟩ := CField.swaps_const g ∅ (fun _ => a) countable_empty (by simp)
    lift θ to Const E using m
    obtain ⟨d, i⟩ := (Const.isUnit_coe.1 u).exists_right_inv
    have := (v_le_mul_left (v_const_nonneg θ.mem) a).trans (v_le_mul_right (v_const_nonneg d.mem) _)
    rwa [e 0, mul_assoc, ← Const.coe_mul, i, Const.coe_one, mul_one] at this
  exact le_antisymm (by simpa using h g⁻¹ (g • a)) (h g a)

variable (E) in
def integers : Subring E where
  carrier := {a | 0 ≤ v a}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := le_v_add
  mul_mem' h k := le_trans k (v_le_mul_left h _)
  neg_mem' := by simp

@[simp] theorem mem_integers : a ∈ integers E ↔ 0 ≤ v a := .rfl

variable (E) in
def 𝒪 : Type := integers E

namespace 𝒪

instance instRing : Ring (𝒪 E) := inferInstanceAs (Ring (integers E))
@[coe] def val (a : 𝒪 E) : E := a.1
instance : CoeOut (𝒪 E) E := ⟨val⟩
def mk (a : E) (h : 0 ≤ v a) : 𝒪 E := ⟨a, h⟩

variable (c d : 𝒪 E)

@[simp] theorem v_nonneg : 0 ≤ v (c : E) := c.2
@[ext] theorem ext {c d : 𝒪 E} (h : (c : E) = d) : c = d := Subtype.ext h
@[simp, norm_cast] theorem coe_inj {c d : 𝒪 E} : (c : E) = d ↔ c = d := 𝒪.ext_iff.symm
@[simp] theorem coe_mk (a : E) (h) : (mk a h : E) = a := rfl
@[simp, norm_cast] theorem coe_zero : ((0 : 𝒪 E) : E) = 0 := rfl
@[simp, norm_cast] theorem coe_one : ((1 : 𝒪 E) : E) = 1 := rfl
@[simp, norm_cast] theorem coe_add : ((c + d : 𝒪 E) : E) = c + d := rfl
@[simp, norm_cast] theorem coe_sub : ((c - d : 𝒪 E) : E) = c - d := rfl
@[simp, norm_cast] theorem coe_neg : ((-c : 𝒪 E) : E) = -c := rfl
@[simp, norm_cast] theorem coe_mul : ((c * d : 𝒪 E) : E) = c * d := rfl
@[simp, norm_cast] theorem coe_pow (n : ℕ) : ((c ^ n : 𝒪 E) : E) = (c : E) ^ n := rfl
instance : CanLift E (𝒪 E) val (0 ≤ v ·) := ⟨fun a h => ⟨mk a h, rfl⟩⟩
instance : SMul 𝔖 (𝒪 E) := ⟨fun g c => mk (g • (c : E)) (by simp)⟩
@[simp, norm_cast] theorem coe_smul (g : 𝔖) : ((g • c : 𝒪 E) : E) = g • (c : E) := rfl

instance : MulSemiringAction 𝔖 (𝒪 E) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  smul_one _ := by ext; simp
  smul_mul _ _ _ := by ext; simp

variable {c} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

@[simp] theorem lies_coe {S} : Lies S (c : E) ↔ Lies S c := by simp only [Lies, 𝒪.ext_iff, coe_smul]
@[simp] theorem coe_apart_iff : (c : E) ⫫ z ↔ c ⫫ z := by simp only [Apart, lies_coe]
theorem coe_apart (h : c ⫫ z) : (c : E) ⫫ z := coe_apart_iff.2 h

instance : NRing (𝒪 E) where
  lies _ := lies_coe.1 (Nominal.lies _)
  commute h := ext (coe_apart (coe_apart h).symm).symm.commute

variable (E) in
def incl : 𝒪 E →ᵣ E := ⟨(integers E).subtype, fun _ _ => rfl⟩

variable (E) in
def ofConst : Const E →ᵣ 𝒪 E := ⟨⟨⟨⟨fun c => mk c (v_const_nonneg c.mem), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem incl_apply : incl E c = c := rfl
@[simp] theorem coe_ofConst (c : Const E) : (ofConst E c : E) = c := rfl

end 𝒪

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | apply Const.coe_apart | apply 𝒪.coe_apart)

structure Within (s s' : ℝ) (a : E) : Prop where
  unit : IsUnit a
  le : s ≤ v a
  inv : (-s' : ℝ) ≤ v (Ring.inverse a)

def rks (s : ℝ) (a : E) : ℝ := ⨅ b : {b : E // s < v b}, ‖a - b‖

def len (a : E) : ℝ≥0∞ := ∫⁻ s in Ioi 0, .ofReal (1 - rks s a)

def lenTo (s : ℝ) (a : E) : ℝ := ∫ r in Ioc 0 s, (1 - rks r a)

def pole (a : E) : ℝ≥0∞ := ∫⁻ s in Iio 0, .ofReal (rks s a)

def TendstoM {α : Type*} (f : α → E) (l : Filter α) (a : E) : Prop := ∀ s, Tendsto (fun i => rks s (f i - a)) l (𝓝 0)

variable (E) in
class VComplete : Prop where
  out (a : ℕ → E) : TendstoM (fun n : ℕ × ℕ => a n.1 - a n.2) atTop 0 → ∃ b, TendstoM a atTop b

structure ValuedFieldHom (E E' : Type) [VField E] [VField E'] extends E →ₒ E' where
  v_map' (a : E) : v (toOpHom a) = v a

@[inherit_doc] scoped infixr:25 " →ᵥ " => ValuedFieldHom

namespace ValuedFieldHom

instance instFunLike : FunLike (E →ᵥ E') E E' := ⟨fun φ => φ.toOpHom, fun ⟨_, _⟩ ⟨_, _⟩ h => by congr; exact DFunLike.coe_injective h⟩

instance : RingHomClass (E →ᵥ E') E E' where
  map_add φ := map_add φ.toOpHom
  map_zero φ := map_zero φ.toOpHom
  map_mul φ := map_mul φ.toOpHom
  map_one φ := map_one φ.toOpHom

instance : MulActionHomClass (E →ᵥ E') 𝔖 E E' := ⟨fun φ => φ.map_smul'⟩

variable (φ : E →ᵥ E') (ψ : E' →ᵥ E'') {γ : Type*} [MulAction 𝔖 γ] {z : γ}

@[ext] theorem ext {φ ψ : E →ᵥ E'} (h : ∀ a, φ a = ψ a) : φ = ψ := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f : E →ₒ E') (h) : ⇑(mk f h) = f := rfl
@[simp] theorem coe_toOpHom : ⇑φ.toOpHom = φ := rfl
@[simp] theorem v_map (a : E) : v (φ a) = v a := φ.v_map' a
@[simp] theorem rank_map (a : E) : ‖φ a‖ = ‖a‖ := φ.norm_map' a
theorem apart (h : a ⫫ z) : φ a ⫫ z := φ.toOpHom.apart h

variable (E) in
protected def id : E →ᵥ E := ⟨.id E, fun _ => rfl⟩

def comp (ψ : E' →ᵥ E'') (φ : E →ᵥ E') : E →ᵥ E'' := ⟨ψ.toOpHom.comp φ.toOpHom, by simp⟩

def int : 𝒪 E →ᵣ 𝒪 E' where
  toFun a := .mk (φ a) (by simp)
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem id_apply : ValuedFieldHom.id E a = a := rfl
@[simp] theorem comp_apply : ψ.comp φ a = ψ (φ a) := rfl
@[simp] theorem coe_int (a : 𝒪 E) : (φ.int a : E') = φ a := rfl

end ValuedFieldHom

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply ValuedFieldHom.apart)

@[ext] structure Pt (R : Type) [NRing R] where
  lenTo : ℝ → R → ℝ
  out : ∃ (E : Type) (_ : VField E) (x : R →ᵣ 𝒪 E), ∀ s a, lenTo s a = QuaternionForms.lenTo s (x a : E)

variable [NRing R] [NRing R']

instance : TopologicalSpace (Pt R) := .induced Pt.lenTo inferInstance
instance : MeasurableSpace (Pt R) := borel _
instance : BorelSpace (Pt R) := ⟨rfl⟩

def NHom.pt (x : R →ᵣ 𝒪 E) : Pt R := ⟨_, E, _, x, fun _ _ => rfl⟩

def Pt.len (x : Pt R) (a : R) : ℝ≥0∞ := ⨆ n : ℕ, .ofReal (x.lenTo n a)

def Pt.comap (φ : R →ᵣ R') (x : Pt R') : Pt R := ⟨fun s a => x.lenTo s (φ a), let ⟨E, _, y, e⟩ := x.out; ⟨E, _, y.comp φ, fun s a => e s (φ a)⟩⟩

@[simp] theorem NHom.lenTo_pt (x : R →ᵣ 𝒪 E) (s a) : x.pt.lenTo s a = lenTo s (x a : E) := rfl
@[simp] theorem Pt.lenTo_comap (φ : R →ᵣ R') (x : Pt R') (s a) : (x.comap φ).lenTo s a = x.lenTo s (φ a) := rfl
@[simp] theorem Pt.len_comap (φ : R →ᵣ R') (x : Pt R') (a) : (x.comap φ).len a = x.len (φ a) := rfl
@[simp] theorem Pt.comap_pt (φ : R →ᵣ R') (x : R' →ᵣ 𝒪 E) : x.pt.comap φ = (x.comp φ).pt := rfl

end QuaternionForms
