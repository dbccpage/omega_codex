import Gln.GaussianModel.RankTwo.Points.Grid.Cone.VariableExchange
import Gln.GaussianModel.RankTwo.Points.Grid.OrdinaryGridRing

noncomputable section
namespace RankTwoForms.Points.Grid
open Polynomial Finset
open Module (End)

variable {n e k w θ : ℕ} {p : RayPrime} {a b : Side n} {s s' : Finset (Fin n)} {r c : Fin n}

variable (p a s) in
def Side.eqn : (LocalRingAtPrime p)[X] := ∏ r ∈ s, (X - C (a.pt r : LocalRingAtPrime p)) ^ a.d

theorem Side.monic_eqn : (a.eqn p s).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _

@[simp] theorem Side.natDegree_eqn : (a.eqn p s).natDegree = #s * a.d := by
  rw [eqn, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]; simp [-map_natCast]

theorem Side.aeval_eqn_mem {A : Type} [CommRing A] [Algebra (LocalRingAtPrime p) A] {x : A} (h : #s * a.d ≤ k) : aeval x (a.eqn p s) ∈ below (LocalRingAtPrime p) x (k + 1) :=
  aeval_mem_below (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by simpa)))

variable {V : Type} [AddCommGroup V] [Module (LocalRingAtPrime p) V] {Z : Fin n → Fin n → Submodule (LocalRingAtPrime p) V} {F G : End (LocalRingAtPrime p) V}

variable (p V k) in
abbrev deep : Submodule (LocalRingAtPrime p) V := (((p : ℕ) : LocalRingAtPrime p) ^ k • 1 : End (LocalRingAtPrime p) V).range

variable (Z F) in
def KeepsKernels : Prop := ∀ r c, (Z r c).map F ≤ Z r c

namespace Net
variable (N : Net e p a b Z) {f g : ∀ r c, N.T r c} {E : Fin n → Fin n → Prop}

protected abbrev functions := functions (LocalRingAtPrime p) a.ℓ b.ℓ N.t N.u N.x

variable (k E) in
def small : Submodule (LocalRingAtPrime p) (∀ r c, N.T r c) where
  carrier := {f | ∀ v, ∃ v', ∀ r c, E r c → f r c * N.eval r c v = ((p : ℕ) : LocalRingAtPrime p) ^ k • N.eval r c v'}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' h h' v := let ⟨a, h⟩ := h v; let ⟨b, h'⟩ := h' v; ⟨a + b, by simp +contextual [add_mul, h, h']⟩
  smul_mem' c _ h v := by simpa using h (c • v)

theorem mem_stabiliser (h : ∀ v, ∃ v', ∀ r c, E r c → N.eval r c v' = f r c * N.eval r c v) : f ∈ stabiliser (N.small k E) := fun g m v =>
  let ⟨v', h⟩ := h v; (m v').imp fun _ e r c m => by rw [← e r c m, h r c m]; simp only [Pi.mul_apply]; ring

theorem mem_small (h : ∀ r c, E r c → f r c = 0) : f ∈ N.small k E := fun _ => ⟨0, by simp +contextual [h]⟩

theorem exists_mul (h : f ∈ N.functions) (v) : ∃ v', ∀ r c, N.eval r c v' = f r c * N.eval r c v :=
  (N.mem_ring.1 (ring_mono (zero_add e).le (mul_mem_ring (mem_functions.1 h) (N.mem_ring.2 ⟨v, rfl⟩)))).imp fun _ => congrFun₂

variable (k E) in
theorem isModulus : IsModulus a.ℓ b.ℓ k N.t N.u N.x ((p : ℕ) : LocalRingAtPrime p) (N.small k E) where
  rel := by ext r c; simpa using N.t_mul r c
  le _ h := N.mem_stabiliser fun v => (N.exists_mul h v).imp fun _ h r c _ => h r c
  pow v := ⟨v, by simp⟩

theorem exists_u_mul (r v) : ∃ v', ∀ c, N.eval r c v' = N.u r c * N.eval r c v := by
  refine (N.mem_ring_at (fun _ => r) id).1 <| ring_le (U := .comap (LinearMap.mulLeft (LocalRingAtPrime p) (N.u r)) (ring (LocalRingAtPrime p) a.ℓ b.ℓ e (N.t r) (N.u r) (N.x r)))
    (fun i j k _ h => ?_) ((N.mem_ring_at (fun _ => r) id (f := (N.eval r · v))).2 ⟨v, fun _ => rfl⟩)
  have : N.u r ^ (j + 1) ∈ below (LocalRingAtPrime p) (N.u r) a.d :=
    mem_below_of_pow (c := (a.pt r : LocalRingAtPrime p)) (by ext c; simpa using N.u_pow r c) (pow_mem (Algebra.self_mem_adjoin_singleton (LocalRingAtPrime p) _) _)
  change N.u r * (N.t r ^ i * N.u r ^ j * N.x r ^ k) ∈ ring (LocalRingAtPrime p) a.ℓ b.ℓ e (N.t r) (N.u r) (N.x r)
  convert below_mem_ring (t := N.t r) (l := a.ℓ) i (below_mono (by have := N.row.le; grind) this) (pow_mem_below (x := N.x r) (Nat.lt_succ_of_le h)) using 1; ring

theorem u_mem_stabiliser : N.u ∈ stabiliser (N.small k fun r' _ => r' = r) :=
  N.mem_stabiliser fun v => (N.exists_u_mul r v).imp fun _ h _ c e => by subst e; exact h c

theorem x_mem_stabiliser : N.x ∈ stabiliser (N.small k fun _ c' => c' = c) :=
  N.mem_stabiliser fun v => (N.swap.exists_u_mul c v).imp fun _ h r _ e => by subst e; exact h r

theorem mem_stabiliser_inf {I : Fin n → Submodule (LocalRingAtPrime p) (∀ r c, N.T r c)} (h : ∀ r, f ∈ stabiliser (I r)) : f ∈ stabiliser (s.inf I) :=
  fun g m => Submodule.mem_finsetInf.2 fun r k => h r g (Submodule.mem_finsetInf.1 m r k)

variable (k s) in
theorem isModulus_inf (E : Fin n → Fin n → Fin n → Prop) : IsModulus a.ℓ b.ℓ k N.t N.u N.x ((p : ℕ) : LocalRingAtPrime p) (s.inf fun r => N.small k (E r)) :=
  ⟨(N.isModulus k ⊥).rel, fun _ h => N.mem_stabiliser_inf fun _ => (N.isModulus ..).le h, Submodule.mem_finsetInf.2 fun _ _ => (N.isModulus ..).pow⟩

variable (F f) in
def Lifts : Prop := ∀ r c v, N.eval r c (F v) = f r c * N.eval r c v

theorem exists_lifts [Module.Free (LocalRingAtPrime p) V] (h : f ∈ N.functions) : ∃ F, N.Lifts F f := by
  let ev := LinearMap.pi fun r => .pi (N.eval r)
  obtain ⟨F, e⟩ := exists_factor (a := .mulLeft _ f ∘ₗ ev) (b := ev) (by rintro _ ⟨v, rfl⟩; exact (N.exists_mul h v).imp fun _ h => funext₂ h)
  exact ⟨F, fun r c v => congrFun₂ (e v) r c⟩

namespace Lifts
variable {N} (h : N.Lifts F f)
include h

theorem sub (k : N.Lifts G g) : N.Lifts (F - G) (f - g) := fun r c v => by simp [h r c, k r c, sub_mul]

theorem mul (k : N.Lifts G g) : N.Lifts (F * G) (f * g) := fun r c v => by simp [h r c, k r c, mul_assoc]

theorem keeps : KeepsKernels Z F := by rintro r c _ ⟨v, m, rfl⟩; simp_all [← N.ker_eval, h r c]

theorem range_le (m : f ∈ N.small k E) {U} (l : ∀ v, (∀ r c, E r c → v ∈ Z r c) → v ∈ U) : F.range ≤ deep k p V ⊔ U := by
  rintro _ ⟨v, rfl⟩; obtain ⟨v', e⟩ := m v
  exact Submodule.mem_sup.2 ⟨_, ⟨v', rfl⟩, _, l _ fun r c m => by simp [← N.ker_eval, h r c, e r c m], add_sub_cancel ..⟩

theorem range_sup_le (k : N.Lifts G g) (d : g r c ∣ f r c) : F.range ≤ G.range ⊔ Z r c := by
  rintro _ ⟨v, rfl⟩; obtain ⟨q, d⟩ := d; obtain ⟨v', e⟩ := N.surjective r c (q * N.eval r c v)
  exact Submodule.mem_sup.2 ⟨_, ⟨v', rfl⟩, _, by simp [← N.ker_eval, h r c, k r c, e, d, mul_assoc], add_sub_cancel ..⟩

end Lifts

theorem lifts_zero : N.Lifts 0 0 := fun _ _ _ => by simp

variable (k) in
theorem lifts_pow : N.Lifts (((p : ℕ) : LocalRingAtPrime p) ^ k • 1) ((p : ℕ) ^ k) := fun _ _ _ => by
  rw [LinearMap.smul_apply, map_smul, Algebra.smul_def]; simp

variable (s s' w) in
def eqn : ∀ r c, N.T r c := N.t ^ w * aeval N.u (a.eqn p s) * aeval N.x (b.eqn p s')

theorem aeval_eqn (a : Side n) : aeval f (a.eqn p s) r c = ∏ r' ∈ s, (f r c - a.pt r') ^ a.d := by simp [Side.eqn]

theorem aeval_row (h : r ∈ s) : aeval N.u (a.eqn p s) r c = 0 := (N.aeval_eqn a).trans (prod_eq_zero h (N.u_pow r c))

theorem aeval_col (h : c ∈ s) : aeval N.x (b.eqn p s) r c = 0 := (N.aeval_eqn b).trans (prod_eq_zero h (N.x_pow r c))

theorem isUnit_row (h : r ∉ s) : IsUnit (∏ r' ∈ s, (N.u r c - a.pt r') ^ a.d) := IsUnit.prod_iff.2 fun r' m => .pow _ <| by
  simpa using isUnit_pow_sub_pow (p := p) (l := 1) (m := 1) (x := (a.pt r' : N.T r c)) (c := a.pt r') (d' := 1) (N.u_pow r c) (by simp)
    (by simpa using N.row.inj.ne (ne_of_mem_of_not_mem m h).symm)

theorem associated_t : Associated (N.t r c) (p : ℕ) := ⟨(N.isUnit r c).unit, N.t_mul r c⟩

theorem associated_eqn (h : r ∉ s) (k : c ∉ s') : Associated (N.eqn w s s' r c) ((p : ℕ) ^ w) := by
  simp only [eqn, Pi.mul_apply, aeval_eqn]
  exact (associated_mul_unit_left _ _ (N.swap.isUnit_row (c := r) k)).trans ((associated_mul_unit_left _ _ (N.isUnit_row h)).trans N.associated_t.pow_pow)

theorem exists_indicator (r) : ∃ q : (LocalRingAtPrime p)[X], ∀ r' c, aeval N.u q r' c = if r' = r then 1 else 0 := by
  obtain ⟨q, q', e⟩ : IsCoprime (a.eqn p {r}) (a.eqn p {r}ᶜ) := .prod_left fun i h => .prod_right fun j k => .pow <| isCoprime_X_sub_C_of_isUnit_sub <| by
    simpa using LocalRingAtPrime.isUnit_int (p := p) (m := a.pt i - a.pt j) (by simpa [sub_eq_zero] using N.row.inj.ne (by grind [mem_compl]))
  refine ⟨q' * a.eqn p {r}ᶜ, fun r' c => ?_⟩
  split
  · rw [eq_sub_of_add_eq' e]; simp [N.aeval_row (mem_singleton.2 ‹_›)]
  · simp [N.aeval_row (s := {r}ᶜ) (r := r') (by simpa)]

variable (w s s' F) in
structure IsEqn : Prop where
  row : #s * a.d ≤ a.ℓ * w
  col : #s' * b.d ≤ b.ℓ * w
  lifts : N.Lifts F (N.eqn w s s')

theorem exists_isEqn [Module.Free (LocalRingAtPrime p) V] (h : #s * a.d ≤ a.ℓ * w) (k : #s' * b.d ≤ b.ℓ * w) : ∃ F, N.IsEqn w s s' F :=
  (N.exists_lifts (f := N.eqn w s s') (below_mem_ring w (Side.aeval_eqn_mem h) (Side.aeval_eqn_mem k))).imp fun _ l => ⟨h, k, l⟩

namespace IsEqn
variable {N}

theorem swap : N.IsEqn w s s' F → N.swap.IsEqn w s' s ((-1 : LocalRingAtPrime p) ^ w • F) := fun ⟨h, k, l⟩ =>
  ⟨k, h, fun c r v => by
    simp only [Net.eqn, Pi.mul_apply, Net.aeval_eqn]
    change N.eval r c _ = (-N.t r c) ^ w * (∏ i ∈ s', (N.x r c - b.pt i) ^ b.d) * (∏ i ∈ s, (N.u r c - a.pt i) ^ a.d) * N.eval r c v
    rw [LinearMap.smul_apply, map_smul, l, Algebra.smul_def, neg_pow (N.t r c)]; simp [Net.eqn, Net.aeval_eqn]; ring⟩

theorem range_le (m : r ∈ s ∨ c ∈ s') : N.IsEqn w s s' F → F.range ≤ Z r c := fun ⟨_, _, l⟩ => by
  simpa using l.range_sup_le N.lifts_zero (r := r) (c := c) (by obtain m | m := m <;> simp [Net.eqn, N.aeval_row, N.aeval_col, m])

theorem range_sup (h : r ∉ s) (k : c ∉ s') : N.IsEqn w s s' F → F.range ⊔ Z r c = deep w p V ⊔ Z r c := fun ⟨_, _, l⟩ =>
  le_antisymm (sup_le (l.range_sup_le (N.lifts_pow w) (N.associated_eqn h k).dvd') le_sup_right)
    (sup_le ((N.lifts_pow w).range_sup_le l (N.associated_eqn h k).dvd) le_sup_right)

theorem isolates [Module.Free (LocalRingAtPrime p) V] (σ : LocalRingAtPrime p) (h : N.IsEqn w ∅ s' F) (le : #s * a.d ≤ a.ℓ * k) (lt : k + 3 * θ + 2 ≤ 2 * w) (r) :
    ∃ G, KeepsKernels Z G ∧ ∀ r' ∈ s, (G - if r' = r then σ • F else 0).range ≤ deep θ p V ⊔ univ.inf (Z r') := by
  obtain ⟨-, col, l⟩ := h; obtain ⟨q, e⟩ := N.exists_indicator r
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt (show θ < w by omega)
  obtain ⟨f, m, g, small, sum⟩ := Submodule.mem_sup.1 <| (N.isModulus_inf θ s fun r r' _ => r' = r).mul_mem_core (q := a.eqn p s) (k := i)
    (N.mem_stabiliser_inf fun _ => N.u_mem_stabiliser) Side.monic_eqn (Submodule.mem_finsetInf.2 fun r m => N.mem_small fun _ _ e => N.aeval_row (e ▸ m))
    (by rw [Side.natDegree_eqn]; nlinarith) (by omega) (Side.aeval_eqn_mem col) (aeval N.u (σ • q))
    (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton _ N.u))
  obtain ⟨G, h⟩ := N.exists_lifts m
  refine ⟨G, h.keeps, fun r' m => ?_⟩
  have : N.Lifts (if r' = r then σ • F else 0) (if r' = r then σ • N.eqn (θ + i + 1) ∅ s' else 0) := fun a b _ => by split <;> simp [l a b]
  refine (h.sub this).range_le ((Submodule.add_mem_iff_left _ (Submodule.mem_finsetInf.1 small r' m)).1 (N.mem_small ?_)) (by simp +contextual)
  rintro r' c rfl; rw [sub_add_eq_add_sub, sum]
  split <;> simp [Net.eqn, e, *, N.aeval_eqn a]

end IsEqn
end Net
end RankTwoForms.Points.Grid
