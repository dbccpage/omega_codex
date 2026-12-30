import Gln.GaussianModel.QuaternionForms.Rings.Main

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set Function
variable {k B B' : Type} [OpField k] [NRing B] [NRing B'] (c : k →ᵣ B) {ε δ : ℝ} {a b : B} {I J : RIdeal B}

def Small (ε : ℝ) (b : B) : Prop := ∃ (q : k) (u w : B), ‖q‖ ≤ ε ∧ b = u * c q * w

namespace Small
variable {c}

theorem zero (h : 0 ≤ ε) : Small c ε 0 := ⟨0, 0, 0, by simpa⟩
theorem nonneg (h : Small c ε a) : 0 ≤ ε := let ⟨q, _, _, l, _⟩ := h; (norm_nonneg q).trans l
theorem const (q : k) : Small c ‖q‖ (c q) := ⟨q, 1, 1, by simp⟩
theorem of_one_le (h : 1 ≤ ε) : Small c ε a := ⟨1, a, 1, by simpa⟩
theorem mono (h : Small c ε a) (l : ε ≤ δ) : Small c δ a := let ⟨q, u, w, m, e⟩ := h; ⟨q, u, w, m.trans l, e⟩
theorem mul_left (h : Small c ε a) (b : B) : Small c ε (b * a) := let ⟨q, u, w, m, e⟩ := h; ⟨q, b * u, w, m, by simp [e, mul_assoc]⟩
theorem mul_right (h : Small c ε a) (b : B) : Small c ε (a * b) := let ⟨q, u, w, m, e⟩ := h; ⟨q, u, w * b, m, by simp [e, mul_assoc]⟩
theorem neg (h : Small c ε a) : Small c ε (-a) := by simpa using h.mul_left (-1)
theorem sub_comm (h : Small c ε (a - b)) : Small c ε (b - a) := by simpa using h.neg
theorem smul (h : Small c ε a) (g : 𝔖) : Small c ε (g • a) := let ⟨q, u, w, m, e⟩ := h; ⟨g • q, g • u, g • w, by simpa, by simp [e]⟩

theorem map (h : Small c ε a) (φ : B →ᵣ B') {c' : k →ᵣ B'} (e : ∀ q, φ (c q) = c' q) : Small c' ε (φ a) :=
  let ⟨q, u, w, m, f⟩ := h; ⟨q, φ u, φ w, m, by simp [f, e]⟩

theorem through (h : Small c ε a) {p : k} (l : ε ≤ ‖p‖) : ∃ u w, a = u * c p * w := by
  obtain ⟨q, u, w, m, rfl⟩ := h
  obtain ⟨x, y, rfl⟩ := exists_factor (m.trans l)
  exact ⟨u * c x, c y * w, by simp [mul_assoc]⟩

theorem add (h : Small c ε a) (k' : Small c δ b) : Small c (ε + δ) (a + b) := by
  obtain l | l := le_total 1 (ε + δ)
  · exact of_one_le l
  obtain ⟨f, j, r⟩ := exists_idempotent k (add_nonneg h.nonneg k'.nonneg) l
  obtain ⟨e, i, fe, ef, s⟩ := exists_part j h.nonneg (by linarith [k'.nonneg])
  obtain ⟨u, w, rfl⟩ := h.through s.ge
  obtain ⟨u', w', rfl⟩ := k'.through (p := f - e) (by linarith [norm_sub_norm_le f e])
  refine ⟨f, u * c e + u' * c (f - e), c e * w + c (f - e) * w', r.le, ?_⟩
  trans u * c (e * f * e) * w + u * c (e * f * (f - e)) * w' + u' * c ((f - e) * f * e) * w + u' * c ((f - e) * f * (f - e)) * w'
  · simp [-map_mul, mul_sub, sub_mul, *]
  · simp only [map_mul]; noncomm_ring

theorem sub (h : Small c ε a) (k' : Small c δ b) : Small c (ε + δ) (a - b) := by simpa [sub_eq_add_neg] using h.add k'.neg

theorem sum {ι : Type*} {s : Finset ι} {ε : ι → ℝ} {a : ι → B} (h : ∀ i ∈ s, Small c (ε i) (a i)) : Small c (∑ i ∈ s, ε i) (∑ i ∈ s, a i) :=
  Finset.sum_hom_rel (r := Small c) (f := fun i : s => ε i) (g := fun i : s => a i) (s := .univ) (zero le_rfl) (fun i _ _ => (h i i.2).add) |>
    fun x => by rwa [Finset.sum_coe_sort, Finset.sum_coe_sort] at x

theorem exists_apart {γ : Type*} [MulAction 𝔖 γ] {z : γ} (h : Small c ε a) (p : a ⫫ z) :
    ∃ (q : k) (u w : B), ‖q‖ ≤ ε ∧ a = u * c q * w ∧ (q, u, w) ⫫ z := by
  obtain ⟨q, u, w, m, e⟩ := h
  obtain ⟨g, f, p⟩ := p.exists_copy (q, u, w)
  exact ⟨g • q, g • u, g • w, by simpa, by rw [← f]; simp [e], p⟩

end Small

def hull (J : RIdeal B) : RIdeal B :=
  .mk' {b | ∀ ε > 0, ∃ a ∈ J, Small c ε (b - a)} (fun _ p => ⟨0, zero_mem _, by simpa using .zero p.le⟩)
    (fun _ h _ h' ε p =>
      let ⟨a, m, s⟩ := h (ε / 2) (by simpa); let ⟨a', m', s'⟩ := h' (ε / 2) (by simpa)
      ⟨a + a', add_mem m m', by simpa [add_sub_add_comm] using s.add s'⟩)
    fun _ h x ε p => let ⟨a, m, s⟩ := h ε p; ⟨a * x, RIdeal.mul_mem m x, by simpa [sub_mul] using s.mul_right x⟩

variable {c}

theorem mem_hull : b ∈ hull c J ↔ ∀ ε > 0, ∃ a ∈ J, Small c ε (b - a) := .rfl
theorem le_hull : J ≤ hull c J := fun b m _ p => ⟨b, m, by simpa using .zero p.le⟩
@[gcongr] theorem hull_mono (l : I ≤ J) : hull c I ≤ hull c J := fun _ h ε p => (h ε p).imp fun _ x => ⟨l x.1, x.2⟩

theorem hull_le (l : I ≤ hull c J) : hull c I ≤ hull c J := fun _ h ε p =>
  let ⟨_, m, s⟩ := h (ε / 2) (by simpa); let ⟨a, m', s'⟩ := l m (ε / 2) (by simpa); ⟨a, m', by simpa using s.add s'⟩

@[simp] theorem hull_hull : hull c (hull c J) = hull c J := (hull_le le_rfl).antisymm le_hull

theorem map_mem_hull (h : b ∈ hull c J) (φ : B →ᵣ B') {c' : k →ᵣ B'} (e : ∀ q, φ (c q) = c' q) {J' : RIdeal B'}
    (l : ∀ a ∈ J, φ a ∈ hull c' J') : φ b ∈ hull c' J' :=
  hull_le le_rfl fun ε p => let ⟨a, m, s⟩ := h ε p; ⟨_, l a m, by simpa using s.map φ e⟩

theorem mul_mem_hull (h : b ∈ hull c J) (x : B) (l : ∀ a ∈ J, x * a ∈ hull c I) : x * b ∈ hull c I :=
  hull_le le_rfl fun ε p => let ⟨a, m, s⟩ := h ε p; ⟨_, l a m, by simpa [mul_sub] using s.mul_left x⟩

theorem smul_mem_hull (h : b ∈ hull c J) (g : 𝔖) (l : ∀ a ∈ J, g • a ∈ hull c I) : g • b ∈ hull c I :=
  hull_le le_rfl fun ε p => let ⟨a, m, s⟩ := h ε p; ⟨_, l a m, by simpa [smul_sub] using s.smul g⟩

end QuaternionForms.Global
