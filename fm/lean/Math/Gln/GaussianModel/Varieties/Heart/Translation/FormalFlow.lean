import Gln.GaussianModel.Varieties.Heart.Translation.VectorFields
import Mathlib.RingTheory.Nilpotent.Exp

noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound RamanujanBound.Variety Jets Finset Submodule
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} {e : Embedded X S} {B : Type} [CommRing B] [Algebra Qbar B]

theorem span_map {M N : Type} [AddCommGroup M] [Module Qbar M] [AddCommGroup N] [Module Qbar N] (f : M →ₗ[Qbar] N) {s z} (m : z ∈ span Qbar s) {P : Submodule Qbar N}
    (h : ∀ z ∈ s, f z ∈ P) : f z ∈ P := span_le (p := P.comap f) |>.2 h m

def Flow (δ : Derivation Qbar B B) (c : Qbar) (τ : B →ₐ[Qbar] B) : Prop :=
  ∀ P : Submodule Qbar B, (∀ z ∈ P, δ z ∈ P) → ∀ z, δ (δ z) ∈ P → τ z - z - c • δ z ∈ P

theorem Flow.sub {δ : Derivation Qbar B B} {c τ} (h : Flow δ c τ) (P : Submodule Qbar B) (s : ∀ z ∈ P, δ z ∈ P) {z} (m : δ z ∈ P) : τ z - z ∈ P :=
  (P.sub_mem_iff_left (P.smul_mem c m)).1 (h P s z (s _ m))

theorem Flow.fix {δ : Derivation Qbar B B} {c τ z} (h : Flow δ c τ) (m : δ z = 0) : τ z = z := sub_eq_zero.1 (h.sub ⊥ (by simp) m)

theorem flow_id (δ : Derivation Qbar B B) : Flow δ 0 (.id ..) := fun _ => by simp

theorem exists_flow (δ : Derivation Qbar B B) (nil : IsNilpotent δ.toLinearMap) : ∃ τ θ, Flow δ 1 τ ∧ Flow δ (-1) θ ∧ ∀ z, τ (θ z) = z ∧ θ (τ z) = z := by
  let : Module ℚ B := .compHom _ (algebraMap ℚ Qbar)
  have ex (c : Qbar) : ∃ τ, Flow δ c τ ∧ ∀ z, τ z = IsNilpotent.exp (c • δ.toLinearMap) z := by
    obtain ⟨n, z⟩ := nil.smul c
    have s := IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (n.le_add_right 2) z)
    refine ⟨.ofLinearMap _ (by simp [s, sum_range_succ', pow_succ]) (Module.End.exp_mul_of_derivation _ _ _ (by simp [mul_comm]) (nil.smul c)), fun P st z m => ?_, fun _ => rfl⟩
    convert P.sum_mem fun i (_ : i ∈ range n) => P.smul_of_tower_mem ((i + 1 + 1).factorial : ℚ)⁻¹
      (Module.End.pow_apply_mem_of_forall_mem (f' := c • δ.toLinearMap) i (fun z m => P.smul_mem c (st z m)) _ (P.smul_mem c (P.smul_mem c m))) using 1
    simp [s, sum_range_succ', pow_succ]
  choose τ flow val using ex
  have inv (c z) : τ c (τ (-c) z) = z := by rw [val, val, show -c • δ.toLinearMap = -(c • δ.toLinearMap) from LinearMap.ext fun _ => neg_smul c _, ← Module.End.mul_apply, IsNilpotent.exp_mul_exp_neg_self (nil.smul c)]; rfl
  exact ⟨_, _, flow _, flow _, fun z => ⟨inv .., by simpa using inv (-1) z⟩⟩

def power (h : Dir S → B) (α : Multi S) : B := ∏ k, h k ^ α k.1 k.2
def order (α : Multi S) : ℕ := ∑ k : Dir S, α k.1 k.2
def dir (k : Dir S) : Multi S := fun i r => if ⟨i, r⟩ = k then 1 else 0

theorem power_add (h : Dir S → B) (α β) : power h (α + β) = power h α * power h β := by simp [power, pow_add, prod_mul_distrib]
@[simp] theorem power_zero (h : Dir S → B) : power h 0 = 1 := by simp [power]
@[simp] theorem power_dir (h : Dir S → B) (k) : power h (dir k) = h k := by simp [power, dir]
@[simp] theorem order_add (α β : Multi S) : order (α + β) = order α + order β := sum_add_distrib
@[simp] theorem order_zero : order (0 : Multi S) = 0 := by simp [order]
@[simp] theorem order_dir (k : Dir S) : order (dir k) = 1 := by simp [order, dir]

theorem multi_induction {C : Multi S → Prop} (zero : C 0) (succ : ∀ α k, C α → C (α + dir k)) (α) : C α :=
  steps (p := fun s : Dir S → ℕ => C (s ⟨·, ·⟩)) zero (fun s k h => by convert succ _ k h; simp [dir, Pi.single_apply]) fun k => α k.1 k.2

theorem order_le {t} {α : Multi S} (h : α ∈ boundedMultiIndices t) : order α ≤ ∑ i, (t i - 1) :=
  (Fintype.sum_sigma _).trans_le (sum_le_sum fun i _ => Nat.le_sub_one_of_lt (mem_boundedMultiIndices.1 h i))

structure Jet (V : Fields e) (t : S.ι → ℕ) where
  {B : Type}
  [ring : CommRing B]
  [algebra : Algebra X.A B]
  [scalars : Algebra Qbar B]
  [tower : IsScalarTower Qbar X.A B]
  h : Dir S → B
  basis : Module.Basis (boundedMultiIndices t) X.A B
  basis_eq (α) : basis α = power h α.1
  zero {α} : α ∉ boundedMultiIndices t → power h α = 0
  δ : Derivation Qbar B B
  δ_h (k) : δ (h k) = 0
  δ_form (a : X.A) : δ (algebraMap _ _ a) = ∑ k, V.D k a • h k

attribute [instance] Jet.ring Jet.algebra Jet.scalars Jet.tower

open MvPolynomial in
theorem exists_times (t : S.ι → ℕ) : ∃ (K : Type) (_ : CommRing K) (_ : Algebra Qbar K) (h : Dir S → K) (b : Module.Basis (boundedMultiIndices t) Qbar K),
    (∀ α, b α = power h α.1) ∧ ∀ α ∉ boundedMultiIndices t, power h α = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Multi S ≃ (Dir S →₀ ℕ), ∀ α k, f α k = α k.1 k.2 := ⟨(Equiv.piCurry fun _ _ => ℕ).symm.trans Finsupp.equivFunOnFinite.symm, fun _ _ => rfl⟩
  obtain ⟨K, _, _, q, onto, null⟩ : ∃ (K : Type) (_ : CommRing K) (_ : Algebra Qbar K) (q : MvPolynomial (Dir S) Qbar →ₐ[Qbar] K), Function.Surjective q ∧
      ∀ p, q p = 0 ↔ ∀ m, p.coeff m ≠ 0 → f.symm m ∉ boundedMultiIndices t := by
    let J := restrictSupportIdeal Qbar {m | f.symm m ∉ boundedMultiIndices t} <| f.surjective.forall₂.2 fun α β l n m => n <| by
      rw [f.symm_apply_apply, mem_boundedMultiIndices] at m ⊢
      exact fun i => (sum_le_sum fun r _ => by simpa only [hf] using l ⟨i, r⟩).trans_lt (m i)
    exact ⟨_, inferInstance, inferInstance, _, Ideal.Quotient.mkₐ_surjective Qbar J, fun p => Ideal.Quotient.eq_zero_iff_mem.trans ((mem_restrictSupport_iff _).trans (by simp [Set.subset_def]))⟩
  have val α : power (q <| .X ·) α = q (monomial (f α) 1) := by simp [monomial_eq, power, hf]
  have zero (α) (n : α ∉ boundedMultiIndices t) : power (q <| .X ·) α = 0 := by simpa [val, null]
  refine ⟨K, _, _, (q <| .X ·), .mk (v := fun α : boundedMultiIndices t => power (q <| .X ·) α.1) (linearIndependent_iff'.2 fun s c z α m => by_contra fun n => ?_) ?_, Module.Basis.mk_apply _ _, zero⟩
  · simp only [val, ← map_smul q, ← map_sum q, null] at z
    exact z (f α) (by simp [coeff_sum, m, n]) (by simp)
  · refine onto.forall.2 fun p _ => ?_
    refine span_map q.toLinearMap ((basisMonomials ..).mem_span p) (Set.forall_mem_range.2 (f.surjective.forall.2 fun α => show q (monomial _ 1) ∈ span .. from ?_))
    rw [← val]; by_cases m : α ∈ boundedMultiIndices t
    exacts [subset_span ⟨⟨α, m⟩, rfl⟩, zero α m ▸ zero_mem _]

variable {V : Fields e} {t : S.ι → ℕ}

instance : Nonempty (Jet V t) := by
  obtain ⟨K, _, _, h, b, val, zero⟩ := exists_times t
  have p α : power ((1 : X.A) ⊗ₜ[Qbar] h ·) α = 1 ⊗ₜ power h α := 
    show power (Algebra.TensorProduct.includeRight <| h ·) α = Algebra.TensorProduct.includeRight _ by simp only [power, map_prod, map_pow]
  refine ⟨(1 ⊗ₜ h ·), b.baseChange X.A, by simp [p, val], by simp +contextual [p, zero], .mk' (∑ k, TensorProduct.map (V.D k).toLinearMap (.mulLeft Qbar (h k))) fun x y => ?_,
    by simp, by simp [TensorProduct.smul_tmul']⟩
  induction x with
  | add _ _ p q => simp only [add_mul, map_add, p, q, smul_eq_mul]; ring
  | tmul a c => induction y with
    | add _ _ p q => simp only [mul_add, map_add, p, q, smul_eq_mul]; ring
    | tmul => simp [mul_sum, TensorProduct.add_tmul, sum_add_distrib, mul_comm, mul_left_comm]

namespace Jet
variable (J : Jet V t) {g g' l : X.G} {s s' n : ℕ} {z z' : J.B} {a : X.A} {c c' : Qbar} {τ θ : J.B →ₐ[Qbar] J.B}

def fil (g : X.G) (s : ℕ) : Submodule Qbar J.B := span _ {z | ∃ α, s ≤ order α ∧ ∃ a ∈ X.deg (g + (V.γ * order α) • e.step), a • power J.h α = z}

theorem form_mem (m : a ∈ X.deg g) : algebraMap _ _ a ∈ J.fil g 0 := subset_span ⟨0, by simp, a, by simpa, by simp [Algebra.smul_def]⟩

theorem power_mem (α) : power J.h α ∈ J.fil (-((V.γ * order α) • e.step)) (order α) := subset_span ⟨α, le_rfl, 1, by simpa using SetLike.one_mem_graded X.deg, one_smul ..⟩

theorem h_mem (k) : J.h k ∈ J.fil (-(V.γ • e.step)) 1 := by simpa using J.power_mem (dir k)

theorem δ_power (α) : J.δ (power J.h α) = 0 := by induction α using multi_induction <;> simp [power_add, J.δ_h, *]

variable {J}

theorem fil_mono (m : z ∈ J.fil g s) (le : n ≤ s := by omega) : z ∈ J.fil g n := span_mono (fun _ => .imp fun _ => .imp_left le.trans) m

theorem mul_mem (p : z ∈ J.fil g s) (q : z' ∈ J.fil g' s') (w : g + g' = l := by module) (le : n ≤ s + s' := by omega) : z * z' ∈ J.fil l n := by
  refine (span_mul_span ..).trans_le (span_mono ?_) (Submodule.mul_mem_mul p q)
  rintro _ ⟨_, ⟨α, _, a, p, rfl⟩, _, ⟨β, _, b, q, rfl⟩, rfl⟩
  exact ⟨α + β, by simp; omega, a * b, X.O.smul_mem' p q (by rw [order_add, ← w]; module), by rw [power_add, mul_smul_mul_comm]⟩

theorem smul_mem (p : a ∈ X.deg g) (q : z ∈ J.fil g' s) (w : g + g' = l := by module) : a • z ∈ J.fil l s := Algebra.smul_def a z ▸ mul_mem (J.form_mem p) q w

theorem fil_zero (m : z ∈ J.fil g (∑ i, (t i - 1) + 1)) : z = 0 :=
  span_le (p := ⊥) |>.2 (by rintro _ ⟨α, l, a, -, rfl⟩; simp [J.zero fun m => (order_le m).not_gt l]) m

theorem δ_mem (m : z ∈ J.fil g s) : J.δ z ∈ J.fil g (s + 1) := by
  refine span_map J.δ.toLinearMap m (P := J.fil ..) ?_
  rintro _ ⟨α, l, a, m, rfl⟩
  have : J.δ (algebraMap _ _ a) ∈ J.fil (g + (V.γ * order α) • e.step) 1 := J.δ_form a ▸ sum_mem fun k _ => smul_mem (V.D_mem k m) (J.h_mem k)
  simpa [Algebra.smul_def, δ_power] using mul_mem (l := g) (n := s + 1) (J.power_mem α) this

theorem nilpotent : IsNilpotent J.δ.toLinearMap := by
  have all {g z} (m : z ∈ J.fil g 0) (n) : (J.δ.toLinearMap ^ n) z ∈ J.fil g n := n.rec m fun _ h => pow_succ' J.δ.toLinearMap _ ▸ δ_mem h
  refine ⟨∑ i, (t i - 1) + 1, LinearMap.ext fun z => J.basis.sum_repr z ▸ (map_sum ..).trans (sum_eq_zero fun α _ => ?_)⟩
  induction J.basis.repr z α using DirectSum.Decomposition.inductionOn X.deg with
  | zero => simp
  | add _ _ p q => simp [add_smul, p, q]
  | homogeneous a => exact J.basis_eq α ▸ fil_zero (all (fil_mono (smul_mem a.2 (J.power_mem α) rfl)) _)

theorem mem_fil : z ∈ J.fil g 0 ↔ ∀ α, J.basis.repr z α ∈ X.deg (g + (V.γ * order α.1) • e.step) := by
  refine ⟨fun m β => span_le (p := comap ((J.basis.coord β).restrictScalars Qbar) _) |>.2 ?_ m,
    fun h => J.basis.sum_repr z ▸ sum_mem fun α _ => subset_span ⟨α, by simp, _, h α, by rw [J.basis_eq]⟩⟩
  rintro _ ⟨α, -, a, m, rfl⟩
  by_cases k : α ∈ boundedMultiIndices t
  · rw [← J.basis_eq ⟨α, k⟩]; obtain rfl | n := eq_or_ne ⟨α, k⟩ β <;> simp [*]
  · simp [J.zero k]

variable (J) in
def Lead (n : ℕ) (g : X.G) (s : ℕ) (x z : J.B) : Prop := x ∈ J.fil g s ∧ ∃ y ∈ J.fil g (s + 1), z = V.F ^ n • (x + y)

theorem Lead.mul {m x x'} (p : J.Lead n g s x z) (q : J.Lead m g' s' x' z') (w : g + g' = l := by module) : J.Lead (n + m) l (s + s') (x * x') (z * z') := by
  obtain ⟨a, y, b, rfl⟩ := p
  obtain ⟨c, y', d, rfl⟩ := q
  exact ⟨mul_mem a c w, _, add_mem (add_mem (mul_mem a d w) (mul_mem b c w)) (mul_mem b d w), by simp only [Algebra.smul_def, map_pow]; ring⟩

theorem lead_form (f : Flow J.δ c τ) (m : a ∈ X.deg g) : J.Lead 0 g 0 (algebraMap _ _ a) (τ (algebraMap _ _ a)) :=
  ⟨J.form_mem m, _, f.sub _ (fun _ m => fil_mono (δ_mem m)) (δ_mem (J.form_mem m)), by simp⟩

theorem δ_multiple (m : z ∈ J.fil g s) : ∃ y ∈ J.fil g (s + 1), V.F • y = J.δ (V.F • z) := by
  choose a p q using V.D_F
  refine ⟨J.δ z + ∑ k, a k • J.h k * z, add_mem (δ_mem m) (sum_mem fun k _ => mul_mem (smul_mem (p k) (J.h_mem k) rfl) m), ?_⟩
  simp [Algebra.smul_def, J.δ_form, q, mul_add, mul_sum, mul_comm, mul_left_comm, add_comm]

theorem stable : ∀ z ∈ (J.fil g s).map (Algebra.lsmul Qbar Qbar J.B V.F), J.δ z ∈ (J.fil g s).map (Algebra.lsmul Qbar Qbar J.B V.F) :=
  fun _ ⟨_, m, w⟩ => w ▸ (δ_multiple m).imp fun _ => .imp_left (fil_mono ·)

theorem lead_pow (f : Flow J.δ c τ) (n) : J.Lead n 0 0 1 (τ (algebraMap _ _ (V.F ^ n))) := by
  have one := lead_form f (SetLike.one_mem_graded X.deg)
  simp only [map_one] at one
  obtain ⟨y, m, w⟩ := f.sub _ stable (δ_multiple one.1)
  have : J.Lead 1 0 0 1 (τ (algebraMap _ _ V.F)) := ⟨one.1, y, m, by simpa [Algebra.algebraMap_eq_smul_one] using (add_eq_of_eq_sub' w).symm⟩
  induction n with
  | zero => simpa
  | succ n h => simpa [pow_succ] using h.mul this (add_zero _)

theorem lead_minor (f : Flow J.δ c τ) (f' : Flow J.δ c' θ) (ne : c' ≠ c) {k : Dir S} (m : S.moving k.1) :
    J.Lead 1 (-(V.γ • e.step)) 1 (J.h k) ((c' - c)⁻¹ • (θ (algebraMap _ _ (V.x * V.y k)) - τ (algebraMap _ _ (V.x * V.y k)))) := by
  have d : J.δ (algebraMap _ _ (V.x * V.y k)) = V.F • J.h k := by rw [J.δ_form]; simp [V.D_x, V.D_y _ m]
  obtain ⟨y, p, w : V.F • y = _⟩ := f _ stable _ (d ▸ δ_multiple (J.h_mem k))
  obtain ⟨y', p', w' : V.F • y' = _⟩ := f' _ stable _ (d ▸ δ_multiple (J.h_mem k))
  refine ⟨J.h_mem k, (c' - c)⁻¹ • (y' - y), Submodule.smul_mem _ _ (sub_mem p' p), ?_⟩
  rw [pow_one, smul_add, smul_comm V.F, smul_sub V.F, w, w', d]
  have := sub_ne_zero.2 ne
  generalize V.F • J.h k = u
  match_scalars <;> field_simp <;> ring

theorem generate (fixed : ∀ i, ¬ S.moving i → t i = 1) (f : Flow J.δ c τ) (f' : Flow J.δ c' θ) (ne : c' ≠ c) (big : ∑ i, (t i - 1) ≤ s) (le : s ≤ n) (m : z ∈ J.fil g 0) :
    V.F ^ n • z ∈ span Qbar {z | ∃ a ∈ X.deg (g + n • (V.γ + 2) • e.step - s • e.step), ∃ β ∈ boundedMultiIndices t,
      τ (algebraMap _ _ a) * θ (algebraMap _ _ (V.x ^ (s - order β) * power V.y β)) = z} := by
  have fix {c τ} (f : Flow J.δ c τ) : τ (algebraMap _ _ V.x) = algebraMap _ _ V.x := f.fix (by simp [J.δ_form, V.D_x])
  have minors (α) : ∃ m, J.Lead (order α) (-((V.γ * order α) • e.step)) (order α) (power J.h α) m ∧ m ∈ span Qbar {z | ∃ a ∈ X.deg (order α • e.step), ∃ β ≤ α, ∃ j,
      j + order β = order α ∧ τ (algebraMap _ _ a) * θ (algebraMap _ _ (V.x ^ j * power V.y β)) = z} := by
    induction α using multi_induction with
    | zero => exact ⟨1, by simpa using lead_form f (SetLike.one_mem_graded X.deg), subset_span ⟨1, by simpa using SetLike.one_mem_graded X.deg, 0, le_rfl, 0, by simp⟩⟩
    | succ α k ih =>
      obtain ⟨m, p, q⟩ := ih
      rw [order_add, order_dir, power_add, power_dir]
      by_cases mov : S.moving k.1
      swap
      · have := J.zero (α := dir k) fun m => by obtain ⟨i, r⟩ := k; simpa [Multi.ord, dir, fixed _ mov] using mem_boundedMultiIndices.1 m i
        rw [← power_dir J.h, this, mul_zero]
        exact ⟨0, ⟨zero_mem _, 0, by simp⟩, zero_mem _⟩
      refine ⟨_, p.mul (lead_minor f f' ne mov), span_map (.mulRight Qbar _) q (P := span ..) ?_⟩
      rintro _ ⟨a, p, β, l, j, w, rfl⟩
      rw [LinearMap.mulRight_apply, mul_smul_comm, mul_sub]
      refine Submodule.smul_mem _ _ (sub_mem (subset_span ⟨a * V.x, X.O.smul_mem' p V.x_mem (by module), β + dir k, by gcongr, j, by simp; omega, ?_⟩)
        (subset_span ⟨a * V.y k, X.O.smul_mem' p (V.y_mem k) (by module), β, le_add_right l, j + 1, by omega, ?_⟩)) <;> simp only [power_add, power_dir, map_mul, map_pow, fix f, fix f'] <;> ring
  generalize hP : span Qbar (M := J.B) _ = P
  suffices all : ∀ k, J.fil g 0 ≤ P.comap (Algebra.lsmul Qbar Qbar J.B (V.F ^ n)) ⊔ J.fil g k from
    (all _).trans (sup_le le_rfl (le_trans (b := ⊥) (fun _ => fil_zero) bot_le)) m
  refine Nat.rec le_sup_right fun k ih => ih.trans (sup_le le_sup_left (span_le.2 ?_))
  rintro _ ⟨α, l, a, m, rfl⟩
  by_cases mem : α ∈ boundedMultiIndices t
  swap; simp [J.zero mem]
  obtain ⟨s, rfl⟩ := exists_add_of_le ((order_le mem).trans big)
  obtain ⟨n, rfl⟩ := exists_add_of_le le
  obtain ⟨b, d, dvd⟩ := V.x_dvd
  obtain ⟨u, p, q⟩ := minors α
  obtain ⟨-, y, high, w⟩ := p.mul (((lead_pow f (s + n)).mul (lead_form f m) rfl)) (l := g)
  refine mem_sup.2 ⟨a • power J.h α + y, ?_, -y, neg_mem (fil_mono high), by simp⟩
  have : u * (τ (algebraMap _ _ (V.F ^ (s + n))) * τ (algebraMap _ _ a)) ∈ P := by
    refine span_le (p := comap (.mulRight Qbar _) _) |>.2 ?_ q
    rintro _ ⟨a', p, β, l, j, w, rfl⟩
    refine hP.le (subset_span ⟨b ^ s * (V.F ^ n * (a * a')), X.O.smul_mem' (SetLike.pow_mem_graded s d) (SetLike.mul_mem_graded (SetLike.pow_mem_graded n V.F_mem)
      (SetLike.mul_mem_graded m p)) (by module), β, mem_boundedMultiIndices.2 fun i => (sum_le_sum fun r _ => l i r).trans_lt (mem_boundedMultiIndices.1 mem i), ?_⟩)
    rw [show order α + s - order β = j + s by omega, dvd]
    simp only [LinearMap.mulRight_apply, map_mul, map_pow, fix f, fix f']; ring
  rw [w, ← add_assoc] at this
  rw [one_mul, mul_comm, ← Algebra.smul_def] at this
  simpa only [add_zero, add_assoc] using! this

theorem exists_nil (f : Flow J.δ c τ) (i) : ∃ H : Ideal J.B, H ^ t i = ⊥ ∧ ∀ p : MvPolynomial _ Qbar,
    τ (algebraMap X.A _ (p.aeval (e.system i).val)) - algebraMap X.A _ (p.aeval (e.system i).val) ∈ H := by
  let H := Ideal.span (.range fun r => J.h ⟨i, r⟩)
  have le (n) : H ^ n ≤ .span (power J.h '' {α | α.ord i = n}) := n.rec
      (by rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]; exact Ideal.subset_span ⟨0, by simp [Multi.ord]⟩) fun n h => by
    refine (Ideal.mul_mono_left h).trans ((Ideal.span_mul_span ..).trans_le (Ideal.span_mono ?_))
    rintro _ ⟨_, ⟨α, rfl, rfl⟩, _, ⟨r, rfl⟩, rfl⟩
    exact ⟨α + dir ⟨i, r⟩, by simp [Multi.ord, dir, sum_add_distrib], by simp [power_add]⟩
  refine ⟨H, le_bot_iff.1 ((le _).trans (Ideal.span_le.2 <| Set.forall_mem_image.2 fun α o => J.zero fun m => (mem_boundedMultiIndices.1 m i).ne o)), fun p => f.sub (H.restrictScalars Qbar) (fun z m => ?_) ?_⟩
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨J.δ ∘ c, by simp [J.δ_h, mul_comm]⟩
  rw [J.δ_form]
  refine H.sum_mem fun ⟨j, r⟩ _ => ?_
  obtain rfl | n := eq_or_ne j i
  · exact H.smul_of_tower_mem _ (Ideal.subset_span ⟨r, rfl⟩)
  have : V.D ⟨j, r⟩ (p.aeval (e.system i).val) = 0 := by induction p using MvPolynomial.induction_on <;> simp [V.D_other (k := ⟨j, r⟩) _ n, *]
  simp [this]

end Jet
end GaussianVarieties.Heart
