import Gln.GaussianModel.Ramanujan.Variety.Grading

noncomputable section
namespace RamanujanBound.Average.Edge
open Variety Submodule

variable {k : Type} [Field k] {X : Variety k} (F : Type) {R : Type} [Field F] [CommRing R] [Algebra F R] (ι : X.A →+* R)

def forms (g : X.G) : Submodule F R := span F (ι '' X.deg g)

variable {F ι} {g h l : X.G} {x : X.A} {r r' : R} {M N : Submonoid X.Form}

theorem mem_forms (hx : x ∈ X.deg g) : ι x ∈ forms F ι g := subset_span ⟨x, hx, rfl⟩

theorem forms_mul (a : r ∈ forms F ι g) (b : r' ∈ forms F ι h) (e : g + h = l := by module) : r * r' ∈ forms F ι l := by
  have := mul_mem_mul a b
  rw [forms, forms, span_mul_span] at this
  refine span_mono ?_ this
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨x * y, X.mul_mem hx hy e, map_mul ..⟩

variable (F ι) in
def loc (M : Submonoid X.Form) (g : X.G) : Submodule F R where
  carrier := {r | ∃ a ∈ M, ι a.val * r ∈ forms F ι (g + a.deg)}
  zero_mem' := ⟨1, M.one_mem, by simp⟩
  add_mem' := by
    rintro r r' ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    refine ⟨a * b, M.mul_mem ha hb, ?_⟩
    convert add_mem (forms_mul (l := g + (a.deg + b.deg)) (mem_forms b.mem) h) (forms_mul (mem_forms a.mem) h') using 1
    simp; ring
  smul_mem' c _ := fun ⟨a, ha, h⟩ => ⟨a, ha, by simpa using Submodule.smul_mem _ c h⟩

theorem loc_mono (h : M ≤ N) : loc F ι M g ≤ loc F ι N g := fun _ ⟨a, ha, e⟩ => ⟨a, h ha, e⟩
theorem forms_le_loc : forms F ι g ≤ loc F ι M g := fun _ h => ⟨1, M.one_mem, by simpa⟩
theorem mem_loc (hx : x ∈ X.deg g) : ι x ∈ loc F ι M g := forms_le_loc (mem_forms hx)

theorem loc_mul (a : r ∈ loc F ι M g) (b : r' ∈ loc F ι M h) (e : g + h = l := by module) : r * r' ∈ loc F ι M l := by
  obtain ⟨a, ha, h⟩ := a
  obtain ⟨b, hb, h'⟩ := b
  refine ⟨a * b, M.mul_mem ha hb, ?_⟩
  rw [Form.val_mul, map_mul, mul_mul_mul_comm, Form.deg_mul, ← e]
  exact forms_mul h h'

variable (F ι) in
def Step (a b : X.Form) (g : X.G) : Prop :=
  ∀ r ∈ forms F ι (g + a.deg), ∃ y ∈ forms F ι g, ∃ z ∈ forms F ι g, r = ι a.val * y + ι b.val * z

variable (F ι) in
structure Curve where
  a : X.Form
  b : X.Form
  deg : b.deg = a.deg
  irr_a : a.val ∈ X.irr.radical
  irr_b : b.val ∈ X.irr.radical
  unit_a : IsUnit (ι a.val)
  unit_b : IsUnit (ι b.val)
  fg (g : X.G) : (forms F ι g).FG
  high (g : X.G) : ∃ N : ℕ, ∀ n ≥ N, Step F ι a b (g + n • a.deg)

namespace Curve
variable (c : Curve F ι)

abbrev A : Submonoid X.Form := .powers c.a
abbrev B : Submonoid X.Form := .powers c.b

def poles (g : X.G) (i j : ℕ) : Submodule F R :=
  (forms F ι (g + (i + j) • c.a.deg)).comap (LinearMap.mulLeft F (ι c.a.val ^ i * ι c.b.val ^ j))

theorem mem_poles {i j : ℕ} : r ∈ c.poles g i j ↔ ι c.a.val ^ i * ι c.b.val ^ j * r ∈ forms F ι (g + (i + j) • c.a.deg) := .rfl

theorem mem_A : r ∈ loc F ι c.A g ↔ ∃ i, r ∈ c.poles g i 0 := by simp [loc, mem_poles, Submonoid.mem_powers_iff]
theorem mem_B : r ∈ loc F ι c.B g ↔ ∃ j, r ∈ c.poles g 0 j := by simp [loc, mem_poles, Submonoid.mem_powers_iff, c.deg]

theorem mem_AB : r ∈ loc F ι (c.A ⊔ c.B) g ↔ ∃ i j, r ∈ c.poles g i j := by
  constructor
  · rintro ⟨_, hs, h⟩
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hs
    exact ⟨i, j, by simpa [mem_poles, c.deg, add_smul] using h⟩
  · exact fun ⟨i, j, h⟩ => ⟨_, Submonoid.mul_mem_sup ⟨i, rfl⟩ ⟨j, rfl⟩, by simpa [mem_poles, c.deg, add_smul] using h⟩

theorem fg_poles (g : X.G) (i j : ℕ) : (c.poles g i j).FG :=
  fg_of_fg_map_injective (LinearMap.mulLeft F _) ((c.unit_a.pow i).mul (c.unit_b.pow j)).mul_right_injective ((c.fg _).of_le (map_comap_le ..))

theorem poles_mono {i j i' j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') : c.poles g i j ≤ c.poles g i' j' := fun r hr => by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [mem_poles]
  convert forms_mul (l := g + (i + u + (j + v)) • c.a.deg) (mem_forms (c.a ^ u * c.b ^ v).mem) (c.mem_poles.1 hr) (by simp [c.deg]; module) using 1
  simp; ring

theorem poles_step {i j : ℕ} (h : Step F ι c.a c.b (g + (i + j + 1) • c.a.deg)) :
    c.poles g (i + 1) (j + 1) ≤ c.poles g i (j + 1) ⊔ c.poles g (i + 1) j := fun r hr => by
  obtain ⟨y, hy, z, hz, e⟩ := h _ (by convert c.mem_poles.1 hr using 2; module)
  obtain ⟨y, rfl⟩ := ((c.unit_a.pow i).mul (c.unit_b.pow (j + 1))).dvd (a := y)
  obtain ⟨z, rfl⟩ := ((c.unit_a.pow (i + 1)).mul (c.unit_b.pow j)).dvd (a := z)
  exact mem_sup.2 ⟨y, hy, z, by rwa [mem_poles, add_right_comm],
    ((c.unit_a.pow (i + 1)).mul (c.unit_b.pow (j + 1))).mul_left_cancel (by rw [e]; ring)⟩

theorem loc_le {N : ℕ} {D : Submodule F R} (h : ∀ n ≥ N, Step F ι c.a c.b (g + n • c.a.deg)) (hD : 0 < N → c.poles g N N ≤ D) :
    loc F ι (c.A ⊔ c.B) g ≤ loc F ι c.A g ⊔ loc F ι c.B g ⊔ D := by
  suffices ∀ i j, c.poles g i j ≤ loc F ι c.A g ⊔ loc F ι c.B g ⊔ D from fun r hr => let ⟨i, j, h⟩ := c.mem_AB.1 hr; this i j h
  intro i
  induction i with
  | zero => exact fun j r hr => mem_sup_left (mem_sup_right (c.mem_B.2 ⟨j, hr⟩))
  | succ i hi =>
    intro j
    induction j with
    | zero => exact fun r hr => mem_sup_left (mem_sup_left (c.mem_A.2 ⟨_, hr⟩))
    | succ j hj =>
      by_cases l : N ≤ i + j + 1
      · exact (c.poles_step (h _ l)).trans (sup_le (hi _) hj)
      · exact le_sup_of_le_right ((c.poles_mono (by omega) (by omega)).trans (hD (by omega)))

theorem sup_le_loc : loc F ι c.A g ⊔ loc F ι c.B g ≤ loc F ι (c.A ⊔ c.B) g := sup_le (loc_mono le_sup_left) (loc_mono le_sup_right)

theorem finite_one (g : X.G) : ∃ D : Submodule F R, D.FG ∧ loc F ι (c.A ⊔ c.B) g = loc F ι c.A g ⊔ loc F ι c.B g ⊔ D :=
  let ⟨N, h⟩ := c.high g
  ⟨_, c.fg_poles g N N, (c.loc_le h fun _ => le_rfl).antisymm (sup_le c.sup_le_loc fun _ h => c.mem_AB.2 ⟨_, _, h⟩)⟩

theorem vanish_one (g : X.G) : ∀ᶠ n : ℕ in .atTop,
    loc F ι (c.A ⊔ c.B) (g + n • c.a.deg) ≤ loc F ι c.A (g + n • c.a.deg) ⊔ loc F ι c.B (g + n • c.a.deg) := by
  obtain ⟨N, h⟩ := c.high g
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  simpa using c.loc_le (g := g + n • c.a.deg) (N := 0) (D := ⊥) (fun m _ => by simpa [add_smul, add_assoc] using h (n + m) (by omega)) (by simp)

theorem exists_lead {N : ℕ} (h : ∀ n ≥ N, Step F ι c.a c.b (g + n • c.a.deg)) (n : ℕ) (hr : r ∈ forms F ι (g + (N + n + 1) • c.a.deg)) :
    ∃ y ∈ forms F ι (g + (N + n) • c.a.deg), ∃ e ∈ forms F ι (g + N • c.a.deg), r = ι c.a.val * y + ι c.b.val ^ (n + 1) * e := by
  induction n generalizing r with
  | zero => simpa using h N le_rfl r (by convert hr using 2; module)
  | succ n ih =>
    obtain ⟨y, hy, z, hz, rfl⟩ := h (N + n + 1) (by omega) r (by convert hr using 2; module)
    obtain ⟨w, hw, e, he, rfl⟩ := ih hz
    exact ⟨y + ι c.b.val * w, add_mem hy (forms_mul (mem_forms (c.deg ▸ c.b.mem)) hw), e, he, by ring⟩

theorem finite_zero (g : X.G) : (loc F ι c.A g ⊓ loc F ι c.B g).FG := by
  obtain ⟨N, h⟩ := c.high g
  let E (n : ℕ) : Submodule F (forms F ι (g + N • c.a.deg)) := (((forms F ι (g + (N + n) • c.a.deg)).map (LinearMap.mulLeft F (ι c.a.val))).comap
    (LinearMap.mulLeft F (ι c.b.val ^ (n + 1)))).comap (Submodule.subtype _)
  have mem (n e) : e ∈ E n ↔ ∃ y ∈ forms F ι (g + (N + n) • c.a.deg), ι c.a.val * y = ι c.b.val ^ (n + 1) * e := .rfl
  have hb (m : ℕ) : ι c.b.val ^ m ∈ forms F ι (m • c.a.deg) := by simpa [c.deg] using mem_forms (F := F) (ι := ι) (c.b ^ m).mem
  have ha (m : ℕ) : ι c.a.val ^ m ∈ forms F ι (m • c.a.deg) := by simpa using mem_forms (F := F) (ι := ι) (c.a ^ m).mem
  have mono : Monotone E := monotone_nat_of_le_succ fun n e he =>
    let ⟨y, hy, q⟩ := (mem ..).1 he
    (mem ..).2 ⟨_, forms_mul (hb 1) hy, by linear_combination ι c.b.val * q⟩
  obtain ⟨w, hw⟩ := monotone_stabilizes_iff_noetherian.2 (isNoetherian_of_fg_of_noetherian _ (c.fg _)) ⟨E, mono⟩
  refine (c.fg_poles g (N + w) 0).of_le fun r ⟨hr, hr'⟩ => ?_
  obtain ⟨i, hi⟩ := c.mem_A.1 hr
  obtain ⟨m, hm⟩ := c.mem_B.1 hr'
  suffices ∀ n ≥ w, r ∈ c.poles g (N + n) 0 → r ∈ c.poles g (N + w) 0 from this (w + i) (by omega) (c.poles_mono (by omega) le_rfl hi)
  refine Nat.le_induction id fun n hn ih hr => ih ?_
  obtain ⟨y, hy, e, he, q⟩ := c.exists_lead h n (c.mem_poles.1 hr :)
  have : E (n + m) = E n := (hw _ (by omega)).symm.trans (hw _ hn)
  obtain ⟨z, hz, q'⟩ := (mem n ⟨e, he⟩).1 <| this ▸ (mem (n + m) _).2
    ⟨_, sub_mem (forms_mul (ha (N + n)) (c.mem_poles.1 hm)) (forms_mul (hb m) hy), by linear_combination ι c.b.val ^ m * q⟩
  rw [mem_poles, add_zero]
  convert add_mem hy hz using 1
  exact c.unit_a.mul_left_cancel (by linear_combination q - q')

end Curve
end RamanujanBound.Average.Edge
