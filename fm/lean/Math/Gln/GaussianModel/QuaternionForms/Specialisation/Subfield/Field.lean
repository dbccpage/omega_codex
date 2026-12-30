import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Defs
import Gln.GaussianModel.QuaternionForms.ValuedField.GenericMaps.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {L L' E E' k R : Type} [CField L] [CField L'] [OpField E] [OpField E'] [OpField k] [NRing R]

namespace SubAux

theorem isUnit_map (φ : E →ₒ E') {a : E} : IsUnit (φ a) ↔ IsUnit a := by simp only [isUnit_iff_rank, φ.rank_map]

theorem map_inverse (φ : E →ₒ E') (a : E) : φ (Ring.inverse a) = Ring.inverse (φ a) := by
  by_cases u : IsUnit a
  · exact (u.map φ).mul_left_cancel (by rw [← map_mul, Ring.mul_inverse_cancel _ u, Ring.mul_inverse_cancel _ (u.map φ), map_one])
  · rw [Ring.inverse_non_unit _ u, Ring.inverse_non_unit _ (mt (isUnit_map φ).1 u), map_zero]

theorem regular {c : k →ᵣ R} (s : c.Serves) (j : R →ᵣ E) (inv : ∀ a, Ring.inverse (j a) ∈ range j) (a : R) : ∃ b, j a * j b * j a = j a := by
  have gen (a b : R) : ∃ γ : R, ‖j (a * γ * b)‖ = min ‖j a‖ ‖j b‖ := by
    obtain ⟨γ, g⟩ := s.exists_generic (toFinite {a, b}).countable
    exact ⟨c γ, by simpa using IsGeneric.rank_mul (j := j.comp c) (image_pair j a b ▸ g.map j)⟩
  obtain ⟨e, i, r⟩ : ∃ e : R, j e * j e = j e ∧ ‖j e‖ = ‖j a‖ := by
    obtain ⟨e, i, r⟩ := exists_idempotent k (norm_nonneg (j a)) (rank_le_one _)
    exact ⟨c e, by simp only [← map_mul, i], ((j.comp c).rank_map e).trans r⟩
  obtain ⟨γ, r₁⟩ := gen e a
  obtain ⟨δ, r₂⟩ := gen (e * γ * a) e
  rw [r, min_self] at r₁
  rw [r₁, r, min_self] at r₂
  obtain ⟨n, hn⟩ := inv (e * γ * a * δ * e + (1 - e))
  simp only [map_mul, map_add, map_sub, map_one] at r₁ r₂ hn
  obtain ⟨x, hx⟩ := exists_mul_of_rank r₁.ge
  obtain ⟨y, hy⟩ := mul_dvd_of_rank (a := j a) (b := j δ * j e) (r₂.ge.trans (by simpa only [mul_assoc] using rank_mul_le_right (j e * j γ) _))
  obtain ⟨m, hm⟩ : ∃ m, m = j e * j γ * j a * j δ * j e := ⟨_, rfl⟩
  rw [← hm] at r₂ hn
  have em : j e * m = m := by simp only [hm, ← mul_assoc, i]
  have u : IsUnit (m + (1 - j e)) := by
    rw [isUnit_iff_rank, rank_add_of_blocks (f := j e) em (by simp [mul_sub, i]) (by simp only [hm, mul_assoc, i]) (by simp [sub_mul, i]),
      rank_one_sub i, r, r₂, add_sub_cancel]
  have mn : m * j n = j e := by simpa [← hn, ← mul_assoc, mul_add, mul_sub, em, i] using congrArg (j e * ·) (Ring.mul_inverse_cancel _ u)
  refine ⟨δ * e * n * (e * γ), ?_⟩
  calc _ = x * (j e * j γ * j a) * j (δ * e * n * (e * γ)) * (j a * (j δ * j e) * y) := by rw [← hx, ← hy]
    _ = x * (m * j n * m) * y := by simp only [hm, map_mul, mul_assoc]
    _ = x * (j e * j γ * j a) * (j δ * j e) * y := by rw [mn, em]; simp only [hm, mul_assoc]
    _ = j a := by rw [← hx, ← hy]

@[instance_reducible] def cField {c : k →ᵣ R} (s : c.Serves) (j : R →ᵣ E) (i : Injective j) (cl : IsClosed (range j))
    (inv : ∀ a, Ring.inverse (j a) ∈ range j) : CField R :=
  letI m := MetricSpace.induced j i inferInstance
  have rk (a) : ‖j (c a)‖ = ‖a‖ := (j.comp c).rank_map a
  { toRing := inferInstance
    toMulSemiringAction := inferInstance
    toMetricSpace := m
    norm a := ‖j a‖
    dist_eq a b := (OpField.dist_eq (j a) (j b)).trans (by simp)
    norm_one := by simp
    rank_mul_le_left a b := by simpa using rank_mul_le_left (j a) (j b)
    rank_mul_le_right a b := by simpa using rank_mul_le_right (j a) (j b)
    rank_add a b p q := by
      simp only [map_add]
      apply rank_add <;> simp only [← map_mul, a, b, p, q, map_zero]
    regular a := (regular s j inv a).imp fun b e => i (by simpa using e)
    complete := (Isometry.isUniformInducing (f := j) fun _ _ => rfl).completeSpace cl.isComplete
    lies := NRing.lies
    tensor h := ⟨NRing.commute h, by simpa using (j.apart (j.apart h).symm).symm.rank_mul⟩
    exists_fraction := let ⟨a, h⟩ := OpField.exists_fraction (R := k); ⟨c a, by simpa only [rk] using h⟩
    swaps g T x t f := let ⟨θ, u, l, e⟩ := s g T x t f; ⟨c θ, u.map c, c.lies l, e⟩
    const := c.toRingHom.range
    isClosed_const := (Isometry.isClosedEmbedding (f := c) fun a b => (j.comp c).toOpHom.isometry a b).isClosed_range
    smul_const g _ := fun ⟨a, e⟩ => ⟨g • a, by simp [← e]⟩
    regular_const := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, e⟩ := OpField.regular a
      exact ⟨c b, ⟨b, rfl⟩, by simpa using congrArg c e⟩
    fraction_const := let ⟨a, h⟩ := OpField.exists_fraction (R := k); ⟨c a, ⟨a, rfl⟩, by simpa only [rk] using h⟩
    swaps_const g T x t f := let ⟨θ, u, l, e⟩ := s g T x t f; ⟨c θ, ⟨θ, rfl⟩, u.map c, c.lies l, e⟩ }

theorem exists_quasi (R : CSubring L) (inv : ∀ a ∈ R, Ring.inverse a ∈ R) {a : L} (h : a ∈ R) : ∃ b ∈ R, a * b * a = a :=
  let ⟨b, e⟩ := regular R.serves R.incl (fun a => ⟨.mk _ (inv _ a.mem), rfl⟩) (.mk a h)
  ⟨b, b.mem, e⟩

end SubAux

namespace ConstSubfield

variable (K : ConstSubfield L) {a : L} {s : Set L}

theorem exists_quasi (h : a ∈ K) : ∃ b ∈ K, a * b * a = a ∧ b * a * b = b := by
  obtain ⟨b, m, e⟩ := SubAux.exists_quasi K.toCSubring (fun _ => K.inverse_mem) h
  exact ⟨b * a * b, mul_mem (mul_mem (show b ∈ K from m) h) m, by simp only [← mul_assoc, e],
    by linear_combination (norm := noncomm_ring) b * e * (b * a * b) + b * e * b⟩

def Field : Type := K.toCSubring.Ty

instance cField : CField K.Field :=
  SubAux.cField (R := K.toCSubring.Ty) K.serves K.toCSubring.incl (fun _ _ => CSubring.Ty.ext)
    (by convert K.isClosed; exact Subtype.range_coe (s := (K : Set L))) fun a => ⟨.mk _ (K.inverse_mem a.mem), rfl⟩

def incl : K.Field →ₒ L := ⟨K.toSubring.subtype, fun _ _ => rfl, fun _ => rfl⟩
@[simp] theorem incl_mem (a : K.Field) : K.incl a ∈ K := a.2
theorem exists_incl (h : a ∈ K) : ∃ b, K.incl b = a := ⟨⟨a, h⟩, rfl⟩
@[simp] theorem range_incl : range K.incl = K := (range_subset_iff.2 K.incl_mem).antisymm fun _ => K.exists_incl

@[simp] theorem incl_mem_consts {a : K.Field} : K.incl a ∈ consts L ↔ a ∈ consts K.Field :=
  ⟨fun h => ⟨.mk _ h, rfl⟩, fun ⟨c, e⟩ => e ▸ c.mem⟩

def lift {A : Type} [Ring A] [MulSemiringAction 𝔖 A] (φ : A →ᵣ L) (h : ∀ a, φ a ∈ K) : A →ᵣ K.Field := K.toCSubring.lift φ h
@[simp] theorem incl_lift {A : Type} [Ring A] [MulSemiringAction 𝔖 A] (φ : A →ᵣ L) (h a) : K.incl (K.lift φ h a) = φ a := (rfl)

def preimage (K : ConstSubfield L') (φ : L →ₒ L') (h : ∀ c ∈ consts L, φ c ∈ K) : ConstSubfield L where
  toSubring := K.toSubring.comap φ.toRingHom
  const_le := h
  smul_mem' := by simp
  isClosed' := K.isClosed.preimage φ.continuous
  inverse_mem' m := by simpa [SubAux.map_inverse] using K.inverse_mem m

def ofRange (φ : E →ₒ L) (h : ↑(consts L) ⊆ range φ) : ConstSubfield L where
  toSubring := φ.toRingHom.range
  const_le := h
  smul_mem' g _ := fun ⟨a, e⟩ => ⟨g • a, by simp [← e]⟩
  isClosed' := φ.isometry.isClosedEmbedding.isClosed_range
  inverse_mem' := fun ⟨a, e⟩ => ⟨_, e ▸ SubAux.map_inverse φ a⟩

def equalizer (φ ψ : L →ₒ E) (h : ∀ c ∈ consts L, φ c = ψ c) : ConstSubfield L where
  toSubring := φ.toRingHom.eqLocus ψ.toRingHom
  const_le := h
  smul_mem' := by simp
  isClosed' := isClosed_eq φ.continuous ψ.continuous
  inverse_mem' := by simp +contextual [SubAux.map_inverse]

@[simp] theorem mem_preimage {K : ConstSubfield L'} {φ : L →ₒ L'} {h} : a ∈ K.preimage φ h ↔ φ a ∈ K := .rfl
@[simp] theorem mem_ofRange {φ : E →ₒ L} {h} : a ∈ ofRange φ h ↔ a ∈ range φ := .rfl
@[simp] theorem mem_equalizer {φ ψ : L →ₒ E} {h} : a ∈ equalizer φ ψ h ↔ φ a = ψ a := .rfl

@[simp] theorem mem_bot : a ∈ (⊥ : ConstSubfield L) ↔ a ∈ consts L := by
  refine ⟨fun h => ?_, const_mem _⟩
  obtain ⟨c, rfl⟩ := (bot_le : ⊥ ≤ ofRange (Const.incl L) fun c m => ⟨.mk c m, rfl⟩) h
  exact c.mem

end ConstSubfield
end QuaternionForms
