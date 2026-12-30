import Gln.GaussianModel.RationalPoints.Construction.Fourier.Degree
import Gln.GaussianModel.RationalPoints.Construction.Family.GeneralPoints
import Gln.GaussianModel.RationalPoints.Scalars.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter LineBundle
variable {k : Type} [Field k] [Ground k] {X X' V ι : Type} [Variety k X] [Variety k X'] [AddCommGroup V] [Module k V]

namespace LineBundle
variable {ξ η : LineBundle X} {f : X → V}

variable (V) in
def vec (ξ : LineBundle X) : Submodule k (X → V) := .span k {g | ∃ f ∈ ξ.sec, ∃ v, g = fun p => f p • v}

omit [Ground k] in
theorem smul_mem_vec {g} (h : g ∈ ξ.sec) (v : V) : (fun p => g p • v) ∈ ξ.vec V := Submodule.subset_span ⟨g, h, v, rfl⟩

omit [Ground k] in
theorem mul_mem_vec {g} (h : f ∈ ξ.vec V) (m : g ∈ η.sec) : (fun p => g p • f p) ∈ (ξ * η).vec V := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨f, h, v, rfl⟩ := h; simpa only [smul_smul, mul_comm (g _)] using smul_mem_vec (mul_mem h m) v
  | zero => convert zero_mem ((ξ * η).vec V); simp
  | add _ _ _ _ a b => convert add_mem a b using 1; ext; simp
  | smul c _ _ a => convert Submodule.smul_mem _ c a using 1; ext; simp [smul_comm c]

theorem comp_mem_vec (h : f ∈ ξ.vec V) (φ : X' → X) (m : Morphism φ := by fun_prop) : (fun p => f (φ p)) ∈ (pull φ m ξ).vec V := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨f, h, v, rfl⟩ := h; exact smul_mem_vec (comp_mem h φ) v
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul c _ _ a => exact Submodule.smul_mem _ c a

end LineBundle

namespace Transport

variable (k) in
abbrev tors : AddSubgroup (M k) := AddCommGroup.torsion (M k)

theorem mem_tors {s : M k} : s ∈ tors k ↔ ∃ n : ℕ, 0 < n ∧ n • s = 0 := isOfFinAddOrder_iff_nsmul_eq_zero

theorem torsion_le (n : ℕ) [NeZero n] : torsion k n ≤ tors k := fun _ h => mem_tors.2 ⟨n, NeZero.pos n, mem_torsion.1 h⟩

theorem countable_tors : (tors k : Set (M k)).Countable :=
  (Set.countable_iUnion fun n : ℕ+ => (Set.finite_coe_iff.1 (inferInstanceAs (Finite (torsion k n))) : (torsion k n : Set (M k)).Finite).countable).mono fun _ h =>
    let ⟨n, p, e⟩ := mem_tors.1 h; Set.mem_iUnion.2 ⟨⟨n, p⟩, mem_torsion.2 e⟩

instance : Countable (tors k) := countable_tors.to_subtype

instance [CharZero k] : Infinite (tors k) := ⟨fun _ => by
  have := Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective (torsion_le (k := k) (Nat.card (tors k) + 1)))
  rw [card_torsion] at this; nlinarith⟩

variable (k) in
def poles : Set (M k) := {q | ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ m • q = n • Classical.epsilon (· ∉ tors k)}

variable {q s : M k} {Q Q' : Finset (M k)} {ξ η η' : LineBundle (M k)}

theorem add_mem_poles (h : q ∈ poles k) (m : s ∈ tors k) : q + s ∈ poles k := by
  obtain ⟨a, b, u, v, e⟩ := h
  obtain ⟨n, pos, z⟩ := mem_tors.1 m
  exact ⟨n * a, n * b, by simp [u, pos.ne'], by simp [v, pos.ne'], by linear_combination (norm := module) n • e + a • z⟩

theorem notMem_poles [Uncountable k] (m : s ∈ tors k) : s ∉ poles k := fun ⟨a, b, _, v, e⟩ =>
  Classical.epsilon_spec (p := (· ∉ tors k)) (general_notMem (countable_tors (k := k))).exists <| by
    obtain ⟨n, pos, z⟩ := mem_tors.1 (e ▸ zsmul_mem m a)
    exact isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n * b, by simp [v, pos.ne'], by simpa [mul_smul] using z⟩

theorem countable_poles : (poles k).Countable := by
  have (m : ℤ) (n : m ≠ 0) (u : M k) : {q : M k | m • q = u}.Countable :=
    let ⟨s, e⟩ := zsmul_surjective n u
    ((finite_torsion n).countable.preimage (sub_left_injective (b := s))).mono fun q h => by simpa [smul_sub, sub_eq_zero, ← e] using h
  exact (Set.countable_iUnion fun m => Set.countable_iUnion fun z => Set.countable_iUnion fun n : ℤ => this m z (n • Classical.epsilon (· ∉ tors k))).mono
    fun q ⟨m, n, z, _, e⟩ => Set.mem_iUnion₂.2 ⟨m, z, Set.mem_iUnion.2 ⟨n, e⟩⟩

theorem infinite_poles [CharZero k] : (poles k).Infinite :=
  Set.infinite_of_injective_forall_mem ((add_right_injective (Classical.epsilon (· ∉ tors k))).comp Subtype.val_injective) fun s : tors k =>
    add_mem_poles ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩ s.2

structure Vanishes (η : LineBundle (M k)) (Q : Finset (M k)) : Prop where
  mem : theta Q ∈ η.sec
  deg : η.deg = Q.card

theorem vanishes_ofDiv (Q : Finset (M k)) : Vanishes (ofDiv (divOf Q)) Q := ⟨by simpa using theta_mem_sec Q, by simp⟩

theorem Vanishes.mul (h : Vanishes η Q) (h' : Vanishes η' Q') (d : Disjoint Q Q') : Vanishes (η * η') (Q.disjUnion Q' d) := by
  classical
  exact ⟨by rw [Finset.disjUnion_eq_union, theta_union]; exact mul_mem h.mem h'.mem, by simp [h.deg, h'.deg, -Finset.disjUnion_eq_union]⟩

theorem Vanishes.add (h : Vanishes η Q) (s : M k) : Vanishes (pull (· + s) (by fun_prop) η) (Q.map (Equiv.subRight s).toEmbedding) :=
  ⟨mem_cast (comp_mem h.mem (· + s)) rfl fun p => by by_cases m : p + s ∈ Q <;> simp [theta, m],
    by rw [deg_pull _ s 1 (by simp [add_comm])]; simp [h.deg]⟩

theorem Vanishes.exists_unit (h : Vanishes η Q) : ∃ c ∈ (ofDiv (divOf Q) / η).sec, ∀ s ∉ Q, c s = 1 := by
  obtain ⟨c, m, e⟩ := (η.vanishing_sec Q).le ⟨h.mem, fun s m => by simpa⟩
  have one s (n : s ∉ Q) : c s = 1 := by simpa [theta_eq_one n] using congrFun e s
  refine ⟨_, inv_div η _ ▸ inv_mem m fun s z => ?_, fun s n => by simp [one s n]⟩
  obtain ⟨u, n⟩ := Q.exists_notMem
  simpa [(isSystem _).determined (S := {s}) (by simp [h.deg]) c m (by simpa)] using one u n

variable {L : Lin} [Module k L.M] [Linear k L] [Finite ι] {Y Y' : M k → L.Sub ι} {v f : M k → ι → L.M}

def LiftableQuotientSections (ξ : LineBundle (M k)) (Y Y' : M k → L.Sub ι) (Q : Finset (M k)) : AddSubmonoid (M k → ι → L.M) where
  carrier := {v | ∃ f ∈ (ξ * ofDiv (divOf Q)).vec (ι → L.M), (∀ q ∈ poles k, f q ∈ Y' q) ∧ (∀ q ∈ Q, f q ∈ Y q) ∧ ∀ s ∈ tors k, v s - f s ∈ Y s}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := fun ⟨f, a, b, c, d⟩ ⟨g, a', b', c', d'⟩ => ⟨f + g, add_mem a a', fun q m => add_mem (b q m) (b' q m),
    fun q m => add_mem (c q m) (c' q m), fun s m => by simpa only [Pi.add_apply, add_sub_add_comm] using add_mem (d s m) (d' s m)⟩

theorem mem_quotientSections_of_mem (h : ∀ s ∈ tors k, v s ∈ Y s) : v ∈ LiftableQuotientSections ξ Y Y' Q := ⟨0, zero_mem _, by simp, by simp, by simpa only [Pi.zero_apply, sub_zero]⟩

theorem liftableQuotientSections_mono {Z Z' : M k → L.Sub ι} (h : v ∈ LiftableQuotientSections ξ Y Y' Q) (l : ∀ s, s ∈ tors k ∨ s ∈ Q → Y s ≤ Z s) (l' : ∀ q ∈ poles k, Y' q ≤ Z' q) :
    v ∈ LiftableQuotientSections ξ Z Z' Q :=
  let ⟨f, a, b, c, d⟩ := h; ⟨f, a, fun q m => l' q m (b q m), fun q m => l q (.inr m) (c q m), fun s m => l s (.inl m) (d s m)⟩

theorem smul_mem_liftableQuotientSections {g} (h : v ∈ LiftableQuotientSections ξ Y Y' Q) (m : g ∈ η.sec) : (fun s => g s • v s) ∈ LiftableQuotientSections (ξ * η) Y Y' Q :=
  let ⟨_, a, b, c, d⟩ := h
  ⟨_, mul_right_comm ξ _ η ▸ mul_mem_vec a m, fun q m => (Y' q).smul_mem _ (b q m), fun q m => (Y q).smul_mem _ (c q m),
    fun s m => by simpa only [smul_sub] using (Y s).smul_mem (g s) (d s m)⟩

variable [Uncountable k]

theorem Vanishes.secs (h : Vanishes η Q) (p : ↑Q ⊆ poles k) (a : f ∈ (ξ * η).vec _) (b : ∀ q ∈ poles k, f q ∈ Y' q) (c : ∀ q ∈ Q, f q ∈ Y q)
    (d : ∀ s ∈ tors k, v s - f s ∈ Y s) : v ∈ LiftableQuotientSections ξ Y Y' Q := by
  obtain ⟨g, m, e⟩ := h.exists_unit
  exact ⟨fun s => g s • f s, by simpa using mul_mem_vec a m, fun q m => (Y' q).smul_mem _ (b q m), fun q m => (Y q).smul_mem _ (c q m),
    fun s m => by simpa [e s fun n => notMem_poles m (p n)] using d s m⟩

theorem quotientSections_mono_poles (h : v ∈ LiftableQuotientSections ξ Y Y' Q) (l : Q ⊆ Q') (p : ↑Q' ⊆ poles k) : v ∈ LiftableQuotientSections ξ Y Y' Q' := by
  classical
  obtain ⟨f, a, b, c, d⟩ := h
  have w := vanishes_ofDiv (Q' \ Q)
  have u := (vanishes_ofDiv Q).mul w Finset.disjoint_sdiff
  rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset l] at u
  refine u.secs p (mul_assoc ξ _ _ ▸ mul_mem_vec a w.mem) (fun q m => (Y' q).smul_mem _ (b q m)) (fun q m => ?_) fun s m => ?_
  · by_cases n : q ∈ Q <;> simp [theta, n, m, c]
  · simpa [theta, show s ∉ Q' from fun n => notMem_poles m (p n)] using d s m

omit [Uncountable k] in
theorem map_subset_poles (p : ↑Q ⊆ poles k) (m : s ∈ tors k) : ↑(Q.map (Equiv.subRight s).toEmbedding) ⊆ poles k := fun q h => by
  simpa using add_mem_poles (p (Finset.mem_map_equiv.1 h)) (neg_mem m)

theorem general_add (s : M k) : Tendsto (· + s) (general (M k)) (general (M k)) := Morphism.general (by fun_prop) (add_right_surjective s)

theorem quotientSections_translate_torsion (h : v ∈ LiftableQuotientSections ξ Y Y' Q) (p : ↑Q ⊆ poles k) (m : s ∈ tors k) :
    (fun u => v (u + s)) ∈ LiftableQuotientSections (pull (· + s) (by fun_prop) ξ) (fun u => Y (u + s)) (fun u => Y' (u + s)) (Q.map (Equiv.subRight s).toEmbedding) :=
  let ⟨f, a, b, c, d⟩ := h
  ((vanishes_ofDiv Q).add s).secs (f := fun u => f (u + s)) (map_subset_poles p m) (by simpa only [map_mul] using comp_mem_vec a (· + s))
    (fun _ n => b _ (add_mem_poles n m)) (fun _ n => c _ (Finset.mem_map_equiv.1 n)) fun _ n => d _ (add_mem n m)

end Transport
end GaussianFoundations.Points.Construction
