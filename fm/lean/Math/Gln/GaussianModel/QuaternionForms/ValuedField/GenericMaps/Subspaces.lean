import Gln.GaussianModel.QuaternionForms.ValuedField.Defs
import Gln.GaussianModel.QuaternionForms.ValuedField.Field
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers

noncomputable section
namespace QuaternionForms.Valued.Generic
open GaussianFoundations.Laurent Set Function MulOpposite

variable {k R E : Type} [NRing k] [NRing R] [OpField E]

section
variable {M : Type} [AddCommGroup M] [Module Eᵐᵒᵖ M] {X : Submodule Eᵐᵒᵖ M}

theorem exists_generator (h : X.FG) (φ : M →ₗ[Eᵐᵒᵖ] E) : ∃ m ∈ X, ∀ x ∈ X, φ m * φ x = φ x := by
  induction X, h using Submodule.fg_sup_span_induction with
  | bot => simp
  | sup X a _ h =>
    obtain ⟨m, i, e⟩ := h
    obtain ⟨y, q⟩ := OpField.regular (φ a - φ m * φ a)
    have i' := Submodule.mem_sup_left (T := Eᵐᵒᵖ ∙ a) i
    refine ⟨m + op (y * (1 - φ m)) • (a - op (φ a) • m), add_mem i' (Submodule.smul_mem _ _
      (sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)) (Submodule.smul_mem _ _ i'))), fun x h => ?_⟩
    obtain ⟨x, o, _, l, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 l
    simp only [map_add, map_sub, map_smul, smul_eq_mul_unop, MulOpposite.unop_op]
    linear_combination (norm := noncomm_ring) (1 - (φ a - φ m * φ a) * y) * e x o + q * r.unop

theorem fg_ker (h : X.FG) (φ : M →ₗ[Eᵐᵒᵖ] E) : (X ⊓ LinearMap.ker φ).FG := by
  obtain ⟨m, i, e⟩ := exists_generator h φ
  convert h.map (⟨⟨fun x => x - op (φ x) • m, fun x y => by simp [add_smul]; abel⟩, fun r x => by simp [smul_sub, mul_smul]⟩ : M →ₗ[Eᵐᵒᵖ] M)
  refine le_antisymm (fun x h => ⟨x, h.1, by simp [show φ x = 0 from h.2]⟩) ?_
  rintro _ ⟨x, h, rfl⟩
  exact ⟨X.sub_mem h (X.smul_mem _ i), by simp [e x h]⟩

end

def rowMap (a b : E) : E × E →ₗ[Eᵐᵒᵖ] E :=
  ⟨⟨fun x => a * x.1 + b * x.2, fun x y => by simp [mul_add]; abel⟩, fun r x => by simp [mul_assoc]⟩

theorem rowMap_apply (a b : E) (x) : rowMap a b x = a * x.1 + b * x.2 := rfl

theorem exists_kill_right (a u : E) : ∃ z, a * (u * z) = 0 ∧ ‖u‖ ≤ ‖u * z‖ + ‖a * u‖ := by
  obtain ⟨y, q⟩ := OpField.regular (a * u)
  refine ⟨1 - y * (a * u), by linear_combination (norm := noncomm_ring) -q, ?_⟩
  convert norm_add_le_of_le le_rfl (rank_mul_le_right (u * y) (a * u)) using 2; noncomm_ring

theorem exists_kill_left (l a : E) : ∃ z, z * l * a = 0 ∧ ‖l‖ ≤ ‖z * l‖ + ‖l * a‖ := by
  obtain ⟨y, q⟩ := OpField.regular (l * a)
  refine ⟨1 - l * a * y, by linear_combination (norm := noncomm_ring) -q, ?_⟩
  convert norm_add_le_of_le le_rfl (rank_mul_le_left (l * a) (y * l)) using 2; noncomm_ring

variable (c : k →ᵣ R) (A : Set R) (j : k →ᵣ E)

def twist (p : 𝔖 × k) (x : E) : E := p.1⁻¹ • (j p.2 * x)

structure Steady (X : Submodule Eᵐᵒᵖ (E × E)) : Prop where
  fg : X.FG
  mem : ∀ p ∈ swapsOf c A, ∀ x ∈ X, (twist j p x.1, twist j p x.2) ∈ X

def KerOn (l : E) : Prop := ∀ p ∈ swapsOf c A, ∃ y, p.1 • l * j p.2 = y * l

def ImOn (u : E) : Prop := ∀ p ∈ swapsOf c A, ∃ y, p.1 • u = j p.2 * u * y

variable {c A j} {B : Set R} {p : 𝔖 × k} {a b d x y : E} {X : Submodule Eᵐᵒᵖ (E × E)} {γ : k}

theorem swapsOf_anti (l : A ⊆ B) : swapsOf c B ⊆ swapsOf c A := fun _ h => ⟨h.1, fun a m => h.2 a (l m)⟩
theorem KerOn.mono (h : KerOn c A j a) (l : A ⊆ B) : KerOn c B j a := fun p m => h p (swapsOf_anti l m)
theorem ImOn.mono (h : ImOn c A j a) (l : A ⊆ B) : ImOn c B j a := fun p m => h p (swapsOf_anti l m)
theorem twist_eq_iff : twist j p x = y ↔ p.1 • y = j p.2 * x := by rw [twist, inv_smul_eq_iff, eq_comm]
theorem smul_twist : p.1 • twist j p x = j p.2 * x := smul_inv_smul ..
theorem twist_mul (h : j p.2 * a = p.1 • a * j p.2) : twist j p (a * x) = a * twist j p x := by
  simp [twist_eq_iff, smul_twist, ← mul_assoc, h]

theorem exists_inverse (m : p ∈ swapsOf c A) : ∃ q ∈ swapsOf c A, ∀ x, q.1 • x = j q.2 * twist j p x ∧ p.1 • x = j p.2 * twist j q x := by
  obtain ⟨g, _⟩ := p
  obtain ⟨⟨θ, rfl⟩, e⟩ := m
  refine ⟨(g⁻¹, g⁻¹ • θ⁻¹.1), ⟨by simp, fun a m => MulAction.injective g ?_⟩, fun x => ?_⟩
  · have := congr(c θ⁻¹.1 * $(e a m) * c θ⁻¹.1)
    rw [← mul_assoc, ← map_mul] at this
    simpa [mul_assoc, ← map_mul] using this.symm
  · constructor
    · apply MulAction.injective g; simp [twist, ← mul_assoc, ← map_mul]
    · simp [twist, ← mul_assoc, ← map_mul]

def Across (X : Submodule Eᵐᵒᵖ (E × E)) (γ : E) : Prop := (∀ u, (u, γ * u) ∈ X → u = 0) ∨ ∀ w, ∃ x ∈ X, x.2 - γ * x.1 = w

theorem isGeneric_iff : IsGeneric c A γ ↔ ∀ (E : Type) [OpField E] (j : k →ᵣ E) X, Steady c A j X → Across X (j γ) := by
  refine ⟨fun h E _ j X s => h E j X s.fg fun p m x i => ?_, fun h E _ j X f s => h E j X ⟨f, fun p m x i => ?_⟩⟩ <;>
    obtain ⟨q, m, e⟩ := exists_inverse (j := j) m
  · exact ⟨_, s.mem q m x i, Prod.ext (e _).2 (e _).2⟩
  · obtain ⟨y, i, r⟩ := s q m x i
    convert i
    exacts [(m.1.map j).mul_left_cancel ((e _).1.symm.trans congr($r.1)), (m.1.map j).mul_left_cancel ((e _).1.symm.trans congr($r.2))]

theorem Steady.across (s : Steady c A j X) (h : IsGeneric c A γ) : Across X (j γ) := isGeneric_iff.1 h E j X s

def pencil (a b d : E) : Submodule Eᵐᵒᵖ (E × E) := (LinearMap.ker (rowMap a b)).map ((rowMap d 0).prod (.snd _ _ _))

theorem mem_pencil {x} : x ∈ pencil a b d ↔ ∃ w, a * w + b * x.2 = 0 ∧ d * w = x.1 := by
  simp [pencil, rowMap_apply, Prod.ext_iff, ← and_assoc]

theorem steady_pencil (h : ∀ p ∈ swapsOf c A, ∃ l r, j p.2 * d = p.1 • d * r ∧ p.1 • a * r = l * a ∧ p.1 • b * j p.2 = l * b) :
    Steady c A j (pencil a b d) := by
  have : Module.Finite Eᵐᵒᵖ E := ⟨{1}, Submodule.eq_top_iff'.2 fun x => by simp [Submodule.mem_span_singleton]⟩
  refine ⟨.map _ (by simpa using fg_ker Module.Finite.fg_top (rowMap a b)), fun p m x i => ?_⟩
  obtain ⟨l, r, hd, ha, hb⟩ := h p m
  obtain ⟨w, e, f⟩ := mem_pencil.1 i
  refine mem_pencil.2 ⟨p.1⁻¹ • (r * w), MulAction.injective p.1 ?_, MulAction.injective p.1 ?_⟩
  · simpa [smul_twist, ← mul_assoc, ha, hb, mul_add] using congr(l * $e)
  · simp [smul_twist, ← f, ← mul_assoc, hd]

theorem steady_zero (h : KerOn c A j b) (k : ImOn c A j d) : Steady c A j (pencil 0 b d) := steady_pencil fun p m => by
  obtain ⟨l, h⟩ := h p m
  obtain ⟨y, k⟩ := k p m
  obtain ⟨r, e⟩ := mul_dvd_of_rank (a := j p.2 * d) (b := y) (by simpa [← k] using rank_mul_le_right ..)
  exact ⟨l, r, k ▸ e, by simp, h⟩

theorem Across.pencil (h : Across (pencil a b d) x) : (∃ y, d = y * (a + b * x * d)) ∨ a + b * x * d ∣ b := by
  refine h.imp (fun h => ?_) fun h => ?_
  · obtain ⟨y, q⟩ := OpField.regular (a + b * x * d)
    have := h _ (mem_pencil.2 ⟨1 - y * (a + b * x * d), by dsimp only; linear_combination (norm := noncomm_ring) -q, rfl⟩)
    exact ⟨d * y, by linear_combination (norm := noncomm_ring) this⟩
  · obtain ⟨y, m, e⟩ := h (-1)
    obtain ⟨w, f, g⟩ := mem_pencil.1 m
    exact ⟨w, by linear_combination (norm := noncomm_ring) b * e - f - b * x * g⟩

def Error (X : Submodule Eᵐᵒᵖ (E × E)) (γ : E) (ε : ℝ) : Prop :=
  ∀ l u, (∀ x ∈ X, l * (x.2 - γ * x.1) = 0) → (u, γ * u) ∈ X → min ‖l‖ ‖u‖ ≤ ε

theorem exists_image (f : X.FG) (γ : E) : ∃ m ∈ X, ∀ x ∈ X, (1 - (m.2 - γ * m.1)) * (x.2 - γ * x.1) = 0 := by
  obtain ⟨m, i, e⟩ := exists_generator f (rowMap (-γ) 1)
  simp only [rowMap_apply] at e
  exact ⟨m, i, fun x h => by linear_combination (norm := noncomm_ring) -e x h⟩

theorem across_iff (f : X.FG) : Across X a ↔ Error X a 0 := by
  refine ⟨?_, fun h => or_iff_not_imp_right.2 fun n u i => ?_⟩
  · rintro (h | h) l u hl hu
    · simp [h u hu]
    · obtain ⟨x, m, e⟩ := h 1
      simp [show l = 0 by simpa [e] using hl x m]
  · obtain ⟨m, o, e⟩ := exists_image f a
    have := h _ u e i
    simp only [min_le_iff, norm_le_zero_iff] at this
    exact this.resolve_left fun e => n fun w => ⟨(m.1 * w, m.2 * w), X.smul_mem (op w) o, by
      dsimp only; linear_combination (norm := noncomm_ring) -e * w⟩

theorem Error.rank_mul {ε} (h : Error (pencil 0 b d) x ε) : min ‖b‖ ‖d‖ ≤ ‖b * x * d‖ + ε := by
  obtain ⟨y, e, l⟩ := exists_kill_left b (x * d)
  obtain ⟨z, f, r⟩ := exists_kill_right (b * x) d
  have := h (y * b) (d * z) (fun u m => by
    obtain ⟨w, p, q⟩ := mem_pencil.1 m
    linear_combination (norm := noncomm_ring) y * p + y * b * x * q - e * w) (mem_pencil.2 ⟨z, by simpa [mul_assoc] using f, rfl⟩)
  rw [← mul_assoc] at l; grind

theorem Error.near {ε} (h : Error X a ε) (b : E) : Error X b (ε + ‖b - a‖) := fun l u hl hu => by
  obtain ⟨y, e, p⟩ := exists_kill_left l (b - a)
  obtain ⟨z, f, q⟩ := exists_kill_right (b - a) u
  have := h (y * l) (u * z) (fun x m => by linear_combination (norm := noncomm_ring) y * hl x m + e * x.1) (by
    rw [show a * (u * z) = b * u * z by linear_combination (norm := noncomm_ring) -f]; exact X.smul_mem (op z) hu)
  have := rank_mul_le_right l (b - a); have := rank_mul_le_left (b - a) u
  grind

end QuaternionForms.Valued.Generic
