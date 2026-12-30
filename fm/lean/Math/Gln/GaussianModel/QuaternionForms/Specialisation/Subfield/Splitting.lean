import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Field
import Gln.GaussianModel.QuaternionForms.ValuedField.Residue.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {L F : Type} [CField L] [VField F]

abbrev IsValuation.vField {w : L → EReal} (h : IsValuation w) : VField L := { ‹CField L› with v := w, isValuation := h }

namespace SubAux

variable {A : Type} [Ring A] [MulSemiringAction 𝔖 A]

def toInt (φ : A →ᵣ F) (h : ∀ a, 0 ≤ v (φ a)) : A →ᵣ 𝒪 F := ⟨φ.toRingHom.codRestrict (integers F) h, fun g a => 𝒪.ext (map_smul φ g a)⟩
@[simp] theorem coe_toInt (φ : A →ᵣ F) (h a) : (toInt φ h a : F) = φ a := rfl

section
variable {s : ℝ} {a b u : F}

theorem splits_mul_right (h : Splits s a b) (i : 0 ≤ v u) (e : u * (a * b) = a * b) : Splits s a (b * u) := by
  have n : -s ≤ v (b * u) := h.inv.trans (v_le_mul_right i _)
  have p : 0 ≤ v (a * (b * u)) := mul_assoc a b u ▸ v_mul_nonneg h.left i
  have z : rks s (a - a * (b * u) * a) = 0 := by
    rw [show a - a * (b * u) * a = (1 - a * (b * u)) * (a - a * b * a) by linear_combination (norm := noncomm_ring) -(a * b * e * a) - a * h.quasi * a]
    exact le_antisymm (h.null ▸ rks_int_mul_le (le_v_sub v_one.ge p) ..) (rks_nonneg ..)
  refine ⟨by linear_combination (norm := noncomm_ring) b * e * u + h.quasi * u, p, ?_, n, le_v_of_rks z, z⟩
  rw [show b * u * a = b * a + b * u * (a - a * b * a) by linear_combination (norm := noncomm_ring) b * e * a + h.quasi * a]
  exact le_v_add h.right (le_v_mul_of_le (r := 0) (s := -s) n h.rest (by simp))

theorem splits_mul_left (h : Splits s a b) (i : 0 ≤ v u) (e : b * a * u = b * a) : Splits s a (u * b) := by
  have n : -s ≤ v (u * b) := h.inv.trans (v_le_mul_left i _)
  have p : 0 ≤ v (u * b * a) := mul_assoc u b a ▸ v_mul_nonneg i h.right
  have z : rks s (a - a * (u * b) * a) = 0 := by
    rw [show a - a * (u * b) * a = (a - a * b * a) * (1 - u * b * a) by linear_combination (norm := noncomm_ring) -(a * e * b * a) - a * h.quasi * a]
    exact le_antisymm (h.null ▸ rks_mul_int_le (le_v_sub v_one.ge p) ..) (rks_nonneg ..)
  refine ⟨by linear_combination (norm := noncomm_ring) u * e * b + u * h.quasi, ?_, p, n, le_v_of_rks z, z⟩
  rw [show a * (u * b) = a * b + (a - a * b * a) * (u * b) by linear_combination (norm := noncomm_ring) a * e * b + a * h.quasi]
  exact le_v_add h.left (le_v_mul_of_le (r := 0) (s' := -s) h.rest n (by simp))

theorem exists_quasi_of_red {z : 𝒪 F} (l : ‖(z : F)‖ ≤ ‖red z‖) : ∃ y : F, 0 ≤ v y ∧ z * y * z = z :=
  let ⟨y, e⟩ := 𝒪.regular_iff.2 ((rks_le_rank ..).antisymm (rank_red z ▸ l))
  ⟨y, y.v_nonneg, mod_cast e⟩

end

variable (φ : L →ₒ F) (h : ∀ c ∈ consts L, 0 ≤ v (φ c)) {s : ℝ} {a : L} {b : F}

def constInt : Const L →ᵣ 𝒪 F := toInt (φ.comp (Const.incl L)).toNHom fun c => h c c.mem
@[simp] theorem coe_constInt (c) : (constInt φ h c : F) = φ c := rfl

theorem exists_generic (a : L) (e : Const L) : ∃ A γ, IsGeneric (Const.incl L).toNHom A γ ∧ ∀ p ∈ swapsOf (Const.incl L).toNHom A,
    ∃ η : Const L, η * p.2 = 1 ∧ φ η * φ p.2 = 1 ∧ p.1 • φ a = φ p.2 * φ a * φ η ∧ p.1 • e = p.2 * e * η := by
  obtain ⟨γ, g⟩ := (CField.serves L).exists_generic (toFinite {a, (e : L)}).countable
  refine ⟨_, γ, g, fun p ⟨u, m⟩ => ?_⟩
  obtain ⟨η, i⟩ := u.exists_left_inv
  have j : (η : L) * p.2 = 1 := mod_cast i
  have c (x) (l : x ∈ ({a, (e : L)} : Set L)) : p.1 • x = p.2 * x * η := by
    simpa [mul_assoc, mul_eq_one_symm j] using congrArg (· * (η : L)) (m x l).symm
  exact ⟨η, i, map_mul_eq_one φ j, by simpa using congrArg φ (c a (by simp)), Const.ext (c e (by simp))⟩

include h

theorem exists_kernel (k : Splits s (φ a) b) : ∃ (α : Const L) (n : F), ‖α‖ ≤ rks s (φ a) ∧ Splits s (φ a) (b * (n * φ α)) := by
  obtain ⟨e, -, r⟩ := exists_idempotent (Const L) (rks_nonneg s (φ a)) (rks_le_one ..)
  obtain ⟨A, γ, g, w⟩ := exists_generic φ a e
  let j := constInt φ h
  let p := 𝒪.mk _ k.left
  have t : ‖red (j (e * γ) * p)‖ = ‖(p : F)‖ := by
    have := g.rank_mul_of_swaps (red.comp j) (a := red.comp j e) (b := red p) fun q m => by
      obtain ⟨η, i, i', c, d⟩ := w q m
      refine ⟨⟨red.comp j q.2, by simp only [← map_smul, ← map_mul, d, mul_assoc, i, mul_one]⟩, red (j η * q.1 • p), ?_⟩
      simp only [NHom.comp_apply, ← map_smul, ← map_mul, red_eq_red]
      rw [show ((q.1 • p : 𝒪 F) : F) - (j q.2 * p * (j η * q.1 • p) : 𝒪 F) = φ q.2 * (φ a - φ a * b * φ a) * φ η * q.1 • b by
        simp only [𝒪.coe_mul, 𝒪.coe_smul, j, p, coe_constInt, 𝒪.coe_mk, smul_mul', c]
        generalize q.1 • b = y
        linear_combination (norm := noncomm_ring) -(φ q.2 * φ a * b * i' * φ a * φ η * y)]
      refine le_antisymm ?_ (rks_nonneg ..)
      grw [rks_mul_le_of_right ((v_smul q.1 b).symm ▸ k.inv), rks_mul_int_le (h _ η.mem), rks_int_mul_le (h _ q.2.mem)]
      simp [k.null]
    rw [(red.comp j).rank_map, rank_red p, 𝒪.coe_mk, rks_idem k.idem_left le_rfl] at this
    simpa [p, k.rank_left, r] using this
  obtain ⟨y, i, q⟩ := exists_quasi_of_red (z := j (e * γ) * p) ((rank_mul_le_right ..).trans t.ge)
  obtain ⟨c, d⟩ := exists_mul_of_rank (a := (p : F)) (b := j (e * γ)) (t.ge.trans ((rank_red _).trans_le (rks_le_rank ..)))
  refine ⟨e * γ, p * y, r ▸ rank_mul_le_left .., splits_mul_right k (v_mul_nonneg (v_mul_nonneg p.v_nonneg i) (h _ (e * γ).mem)) ?_⟩
  change p * y * j (e * γ) * p = (p : F)
  rw [𝒪.coe_mul] at q
  generalize (p : F) = p, (j (e * γ) : F) = α at d q ⊢
  linear_combination (norm := noncomm_ring) d * (y * α * p - 1) + c * q

theorem exists_image (k : Splits s (φ a) b) : ∃ (β : Const L) (n : F), ‖β‖ ≤ rks s (φ a) ∧ Splits s (φ a) (φ β * n * b) := by
  obtain ⟨e, -, r⟩ := exists_idempotent (Const L) (rks_nonneg s (φ a)) (rks_le_one ..)
  obtain ⟨A, γ, g, w⟩ := exists_generic φ a e
  let j := constInt φ h
  let p := 𝒪.mk _ k.right
  have t : ‖red (p * j (γ * e))‖ = ‖(p : F)‖ := by
    have := g.rank_mul_of_swaps (red.comp j) (b := red.comp j e) (a := red p) fun q m => by
      obtain ⟨η, i, i', c, d⟩ := w q m
      refine ⟨⟨red (q.1 • p * j q.2), ?_⟩, red.comp j η, by simp only [← map_smul, ← map_mul, d]⟩
      simp only [NHom.comp_apply, ← map_smul, ← map_mul, red_eq_red]
      rw [show ((q.1 • p * j q.2 : 𝒪 F) : F) - (q.1 • p * j q.2 * p : 𝒪 F) = q.1 • b * (φ q.2 * (φ a - φ a * b * φ a)) by
        simp only [𝒪.coe_mul, 𝒪.coe_smul, j, p, coe_constInt, 𝒪.coe_mk, smul_mul', c]
        generalize q.1 • b = y
        linear_combination (norm := noncomm_ring) y * φ q.2 * φ a * i' * (1 - b * φ a)]
      refine le_antisymm ?_ (rks_nonneg ..)
      grw [rks_mul_le_of_left ((v_smul q.1 b).symm ▸ k.inv), rks_int_mul_le (h _ q.2.mem)]
      simp [k.null]
    rw [(red.comp j).rank_map, rank_red p, 𝒪.coe_mk, rks_idem k.idem_right le_rfl] at this
    simpa [p, k.rank_right, r, mul_assoc] using this
  obtain ⟨y, i, q⟩ := exists_quasi_of_red (z := p * j (γ * e)) ((rank_mul_le_left ..).trans t.ge)
  obtain ⟨c, d⟩ := mul_dvd_of_rank (a := (p : F)) (b := j (γ * e)) (t.ge.trans ((rank_red _).trans_le (rks_le_rank ..)))
  refine ⟨γ * e, y * p, r ▸ rank_mul_le_right .., splits_mul_left k (v_mul_nonneg (h _ (γ * e).mem) (v_mul_nonneg i p.v_nonneg)) ?_⟩
  change p * (j (γ * e) * (y * p)) = (p : F)
  rw [𝒪.coe_mul] at q
  generalize (p : F) = p, (j (γ * e) : F) = β at d q ⊢
  linear_combination (norm := noncomm_ring) (p * β * y - 1) * d + q * c

end SubAux

namespace ValuedSub

variable (φ : L →ₒ F) (h : ∀ c ∈ consts L, 0 ≤ v (φ c))
include h

theorem exists_splits (s : ℝ) (a : L) : ∃ b, Splits s (φ a) (φ b) ∧ (∃ e ∈ consts L, e * b = b ∧ b * a * e = e) ∧ ∃ f ∈ consts L, b * f = b ∧ f * a * b = f := by
  obtain ⟨α, β, n, p, q, k⟩ : ∃ (α β : Const L) (n : F), ‖α‖ ≤ rks s (φ a) ∧ ‖β‖ ≤ rks s (φ a) ∧ Splits s (φ a) (φ β * n * φ α) := by
    obtain ⟨b, k⟩ := QuaternionForms.exists_splits s (φ a)
    obtain ⟨α, n, p, k⟩ := SubAux.exists_kernel φ h k
    obtain ⟨β, m, q, k⟩ := SubAux.exists_image φ h k
    exact ⟨α, β, m * b * n, p, q, by simpa only [mul_assoc] using k⟩
  obtain ⟨x, hx⟩ := exists_mul_of_rank (a := φ α) (b := φ β * n) (by simpa [k.rank])
  obtain ⟨y, hy⟩ := mul_dvd_of_rank (a := φ β) (b := n * φ α) (by simpa [← mul_assoc, k.rank])
  have l : φ α * φ a * (φ β * n * φ α) = φ α := by linear_combination (norm := noncomm_ring) hx * (φ a * (φ β * n * φ α) - 1) + x * k.quasi
  have r : φ β * n * φ α * φ a * φ β = φ β := by linear_combination (norm := noncomm_ring) (φ β * n * φ α * φ a - 1) * hy + k.quasi * y
  obtain ⟨m, e⟩ := OpField.regular (α * a * β)
  replace e : φ β * n * φ α = φ (β * m * α) := by
    replace e := congrArg φ e
    simp only [map_mul] at e ⊢
    linear_combination (norm := noncomm_ring) -k.quasi - φ β * n * e * n * φ α + r * (φ m * φ α * φ a * (φ β * n * φ α)) + φ β * φ m * l
  rw [e] at k l r
  simp only [← map_mul, φ.injective.eq_iff] at l r
  obtain ⟨α', ma, qa⟩ := CField.regular_const α.mem
  obtain ⟨β', mb, qb⟩ := CField.regular_const β.mem
  exact ⟨_, k, ⟨β * β', mul_mem β.mem mb, by simp only [← mul_assoc, qb], by rw [← mul_assoc, r]⟩, α' * α, mul_mem ma α.mem,
    by linear_combination (norm := noncomm_ring) β * m * qa, by linear_combination (norm := noncomm_ring) α' * l⟩

theorem isValuation (small : ∀ ε > 0, ∃ a s s', 0 < s ∧ s' < ε ∧ Within s s' (φ a)) : IsValuation fun a => v (φ a) := by
  have near {a : L} {t : EReal} (l : Filter ℝ) [l.NeBot] (z : Tendsto (rks · (φ a)) l (𝓝 0)) (p : ∀ᶠ s : ℝ in l, t < s) :
      a ∈ closure {c | t < v (φ c)} := Metric.mem_closure_iff.2 fun ε q => by
    obtain ⟨s, p, q⟩ := (p.and (z.eventually_lt_const q)).exists
    obtain ⟨b, k, -⟩ := exists_splits φ h s a
    exact ⟨a - a * b * a, by simpa using p.trans_le k.rest, by rwa [dist_eq_norm, sub_sub_cancel, ← φ.rank_map, map_mul, map_mul, k.rank_first]⟩
  refine ⟨by simp, fun {c} m n => (h c m).antisymm' (not_lt.1 fun p => n ?_), fun a b => by simpa using VField.isValuation.add (φ a) (φ b),
    fun a b => by simpa using v_add_v_le (φ a) (φ b), fun a => near _ (tendsto_rks_atBot _) (by simp), fun a s => ?_, fun {ε} p => ?_⟩
  · simpa [rks_eq_zero p, Const.ext_iff] using ((SubAux.constInt φ h).rks_field (.mk c m) le_rfl).symm
  swap
  · obtain ⟨a, s, s', p, l, w⟩ := small ε p
    obtain ⟨a, rfl⟩ := (SubAux.isUnit_map φ).1 w.unit
    exact ⟨a, w.le.trans_lt' (mod_cast p), by rw [← Ring.inverse_unit, SubAux.map_inverse]; exact w.inv.trans_lt' (mod_cast neg_lt_neg l)⟩
  obtain ⟨b, k, ⟨e, me, eb, be⟩, f, mf, bf, fb⟩ := exists_splits φ h s a
  let O := (integers F).comap φ.toRingHom
  have q : b * a * b = b := φ.injective (by simpa using k.quasi)
  have ee : e * e = e := by linear_combination (norm := noncomm_ring) (1 - e) * be + eb * a * e
  have ff : f * f = f := by linear_combination (norm := noncomm_ring) fb * (1 - f) + f * a * bf
  have conj {p q : L} (mp : p ∈ O) (mq : q ∈ O) (i : p * p = p) (j : q * q = q) (e : p * q + q * p = p + q) :
      ∃ g : Lˣ, ↑g ∈ O ∧ ↑g⁻¹ ∈ O ∧ g * p = q * g :=
    have o : (p + q - 1) * (p + q - 1) = 1 := by linear_combination (norm := noncomm_ring) i + j + e
    have m := sub_mem (add_mem mp mq) (one_mem O)
    ⟨⟨_, _, o, o⟩, m, m, by linear_combination (norm := noncomm_ring) i - j⟩
  obtain ⟨g', m₃, m₄, r⟩ := conj (p := e) (q := b * a) (h e me) (by simpa [O] using k.right) ee (by rw [← mul_assoc, q])
    (by rw [← mul_assoc, eb, be, add_comm])
  obtain ⟨g, m₁, m₂, l⟩ : ∃ g : Lˣ, ↑g ∈ O ∧ ↑g⁻¹ ∈ O ∧ g * (a * b) = e * g := by
    obtain ⟨g, m₁, m₂, l⟩ := conj (p := a * b) (q := f) (by simpa [O] using k.left) (h f mf) (by rw [mul_assoc, ← mul_assoc b, q]) ff
      (by rw [mul_assoc, bf, ← mul_assoc, fb])
    obtain ⟨_, ⟨u, rfl⟩, c⟩ := exists_conjugate (e := Const.mk e me) (f := .mk f mf) (Const.ext ee) (Const.ext ff) <| le_antisymm
      (show ‖e‖ ≤ ‖f‖ by grw [← be, ← bf, rank_mul_le_left, rank_mul_le_mid]) (show ‖f‖ ≤ ‖e‖ by grw [← fb, ← eb, rank_mul_le_right, rank_mul_le_left])
    replace c : e * u.val = u.val * f := congrArg Const.val c
    exact ⟨u.map (Const.incl L) * g, mul_mem (h _ u.val.mem) m₁, mul_mem m₂ (h _ u.inv.mem),
      show u.val * g.val * (a * b) = e * (u.val * g.val) by rw [mul_assoc, l, ← mul_assoc, ← c, mul_assoc]⟩
  have z : rks s (φ (g * (a - a * b * a) * g')) = 0 := le_antisymm (by
    grw [map_mul, map_mul, rks_mul_int_le (show 0 ≤ v (φ g') from m₃), rks_int_mul_le (show 0 ≤ v (φ g) from m₁)]; simp [k.null]) (rks_nonneg ..)
  refine ⟨g, g', m₁, m₂, m₃, m₄, e, me, ee, g * (a * b * a) * g', g * (a - a * b * a) * g', ↑g'⁻¹ * b * ↑g⁻¹, by noncomm_ring, ?_, ?_, ?_, ?_,
    le_v_of_rks z, near (𝓝[>] s) (z ▸ (tendsto_rks_right ..).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
      (eventually_nhdsWithin_of_forall fun _ => EReal.coe_lt_coe_iff.2)⟩
  · linear_combination (norm := noncomm_ring) -l * (a * b * a * g' * e) + g * a * q * a * (g' * e + g') + g * a * b * a * r
  · linear_combination (norm := noncomm_ring) l * ((a - a * b * a) * g' * (1 - e)) + g * a * q * a * (g' * (1 - e) + g') - g * (a - a * b * a) * r
  · linear_combination (norm := noncomm_ring) (g * a * b * a * g'.mul_inv * b + g * a * q + l) * (↑g⁻¹ : L) + e * g.mul_inv
  · rw [map_mul, map_mul]
    exact k.inv.trans ((v_le_mul_left m₄ _).trans (v_le_mul_right m₂ _))

end ValuedSub

class ConstSubfield.Small (K : ConstSubfield F) : Prop where
  out : ∀ ε > 0, ∃ a ∈ K, ∃ s s', 0 < s ∧ s' < ε ∧ Within s s' a

namespace ConstSubfield

variable (K : ConstSubfield F)

theorem Small.of_hom {F₀ : Type} [VField F₀] {K : ConstSubfield F} (φ : F₀ →ᵥ F) (h : ∀ a, φ a ∈ K) : K.Small := ⟨fun ε p =>
  let ⟨a, w⟩ := exists_within F₀ (show ε / 3 < ε / 2 by linarith)
  ⟨_, h a, _, _, by linarith, by linarith, φ.within_map.2 w⟩⟩

theorem isValuation [K.Small] : IsValuation fun a => v (K.incl a) :=
  ValuedSub.isValuation K.incl (fun _ m => v_const_nonneg (K.incl_mem_consts.2 m)) fun ε p =>
    let ⟨_, m, w⟩ := Small.out (K := K) ε p
    let ⟨a, e⟩ := K.exists_incl m
    ⟨a, e ▸ w⟩

instance vField [K.Small] : VField K.Field := K.isValuation.vField
def vIncl [K.Small] : K.Field →ᵥ F := ⟨K.incl, fun _ => rfl⟩
@[simp] theorem vIncl_apply [K.Small] (a) : K.vIncl a = K.incl a := rfl
@[simp] theorem v_incl [K.Small] (a) : v (K.incl a) = v a := rfl

end ConstSubfield
end QuaternionForms
