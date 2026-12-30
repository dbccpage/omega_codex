import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.PowerSeries
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Levels

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree.Half Filter Set SteinbergForms.Leaf Mass Module
open SteinbergForms.Local (ring)

variable [SteinbergRankThree.Datum] {T ι ν : Type} [Fintype ι] [Fintype ν] {n k m : ℕ} {P : Set (Pt n)} {Z : ι → Pt n → Cl} {β : ν → Pt n → Cl}
  {c : ν → (ι →₀ ℕ) → (Pt n → Cl) →ₗ[Cl] Cl} {C : ℝ → ℝ} {F : Finset (ι →₀ ℕ)} {f : Pt n → Cl}

variable (c F) in
abbrev Mass.jet : (Pt n → Cl) →ₗ[Cl] ν × F → Cl := LinearMap.pi fun r => c r.1 r.2

variable (Z β F) in
def Mass.build : (ν × F → Cl) →ₗ[Cl] Pt n → Cl := Fintype.linearCombination Cl fun r => power Z r.2 * β r.1

theorem Mass.build_jet : build Z β F (jet c F f) = ∑ b, ∑ I ∈ F, c b I f • (power Z I * β b) := by
  simp only [build, Fintype.linearCombination_apply, Fintype.sum_prod_type, ← F.sum_coe_sort]; rfl

namespace Expands
variable (h : Expands P Z k β c C)
include h

theorem build_mem (v) : build Z β F v ∈ ring (zeta k) :=
  sum_mem fun _ _ => Subalgebra.smul_mem _ (mul_mem (prod_mem fun i _ => pow_mem (h.Z_mem i) _) (h.β_mem _)) _

theorem bound {B} (m : f ∈ ofLevel k P) (p : 0 ≤ B) (l : ∀ z ∈ P, ‖f z‖ ≤ B) (a J) : ‖c a J f‖ ≤ C 1 * B := by
  simpa [power] using h.le (r := 1) m one_pos (by simp) p (fun z o => l z o.1) a J

theorem jet_build (l : IsLowerSet (F : Set (ι →₀ ℕ))) (m : f ∈ ofLevel k P) : jet c F (build Z β F (jet c F f)) = jet c F f :=
    funext fun ⟨a, J, i⟩ => eq_of_forall_dist_le fun ε p => by
  obtain ⟨δ, p, o⟩ := exists_pos_mul_lt p (C 1)
  have fin := eventually_cofinite.1 (eventually_all.2 fun a => (h.tendsto m a).norm.eventually_le_const (norm_zero.trans_lt p))
  obtain ⟨G, sub, big⟩ := exists_ge_ge F fin.toFinset
  have := h.bound (sub_mem m (ring_le_ofLevel P (h.build_mem (jet c G f)))) p.le (fun z o => by
    simpa [build_jet, power_apply] using h.rest G m p.le z o fun a J n => (mul_le_of_le_one_right (norm_nonneg _) (power_le_one (by simp) (h.Z_le · z o) J)).trans
      (by_contra fun k => n (big (fin.mem_toFinset.2 (k <| · a))))) a J
  rw [dist_eq_norm']
  refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans o.le)
  simp only [build_jet, LinearMap.pi_apply, map_sub, map_sum (c a J), map_smul, h.shift (ring_le_ofLevel P (h.β_mem _))]
  exact congrArg _ (Finset.sum_congr rfl fun b _ => Finset.sum_subset sub fun I _ n => by rw [ite_eq_right fun k => n (l k i), smul_zero])

theorem finrank_jet (l : IsLowerSet (F : Set (ι →₀ ℕ))) : finrank Cl ((ofLevel k P).toSubmodule.map (jet c F)) = (∑ a, c a 0 (β a)) * F.card := by
  classical
  have p : LinearMap.IsProj ((ofLevel k P).toSubmodule.map (jet c F)) (jet c F ∘ₗ build Z β F) :=
    ⟨fun v => ⟨_, ring_le_ofLevel P (h.build_mem v), rfl⟩, by rintro _ ⟨f, m, rfl⟩; exact h.jet_build l m⟩
  have := Module.Free.of_divisionRing Cl ((ofLevel k P).toSubmodule.map (jet c F))
  have := Module.Free.of_divisionRing Cl (LinearMap.ker (jet c F ∘ₗ build Z β F))
  rw [← p.trace, LinearMap.trace_eq_matrix_trace _ (Pi.basisFun ..)]
  simp [Matrix.trace, build, h.shift (ring_le_ofLevel P (h.β_mem _)), Fintype.sum_prod_type, Finset.mul_sum, mul_comm _ (F.card : Cl)]

theorem exists_isSplit : ∃ m ≤ Fintype.card ν, IsSplit P Z k m β c C :=
  ⟨_, (Submodule.finrank_le ((ofLevel k P).toSubmodule.map (jet c {0}))).trans (by simp), h, by rw [h.finrank_jet (by simp [IsLowerSet]; rintro _ _ l rfl; simpa using l)]; simp⟩

end Expands

theorem IsSplit.jets (h : IsSplit P Z k m β c C) (l : IsLowerSet (F : Set (ι →₀ ℕ))) :
    (∀ f ∈ ofLevel k P, ∀ a, ∀ J ∈ F, c a J (∑ b, ∑ I ∈ F, c b I f • (power Z I * β b)) = c a J f) ∧
      finrank Cl ((ofLevel k P).toSubmodule.map (LinearMap.pi fun r : ν × F => c r.1 r.2)) = m * F.card :=
  ⟨fun _ m a J i => build_jet (c := c) ▸ congrFun (h.jet_build l m) (a, ⟨J, i⟩), by have := h.finrank_jet l; rw [h.trace] at this; exact_mod_cast this⟩

namespace Mass
variable {A : Submodule Cl (T → Cl)} {U V U' V' : Set T} {D D' N : ℕ} {t t' s θ : ℝ} {r : ι → ℝ}

def Ratio (U V : Set T) (t : ℝ) (f : T → Cl) : Prop := ∀ B ≥ 0, (∀ z ∈ U, ‖f z‖ ≤ B) → ∀ z ∈ V, ‖f z‖ ≤ t * B

def Upper (A : Submodule Cl (T → Cl)) (U V : Set T) (D : ℕ) (t : ℝ) : Prop := ∃ j : (T → Cl) →ₗ[Cl] Fin D → Cl, ∀ f ∈ A, j f = 0 → Ratio U V t f

def Lower (A : Submodule Cl (T → Cl)) (U V : Set T) (D : ℕ) (t : ℝ) : Prop :=
  ∃ σ : (Fin D → Cl) →ₗ[Cl] T → Cl, ∀ v, σ v ∈ A ∧ Ratio V U t (σ v) ∧ ((∀ z ∈ U, σ v z = 0) → v = 0)

theorem Lower.le (h : Lower A U V D t) (k : Upper A U' V' D' t') (b : ∀ f ∈ A, ∃ B > 0, ∀ z, ‖f z‖ ≤ B) (u : U' ⊆ U) (w : V ⊆ V') (p : 0 ≤ t) (q : 0 ≤ t')
    (l : t * t' < 1) : D ≤ D' := by
  obtain ⟨⟨σ, h⟩, j, k⟩ := And.intro h k
  suffices Function.Injective (j ∘ₗ σ) by simpa using LinearMap.finrank_le_finrank_of_injective this
  refine (injective_iff_map_eq_zero _).2 fun v e => ?_
  obtain ⟨m, a, z⟩ := h v
  obtain ⟨B, B₀, b⟩ := b _ m
  have (n : ℕ) : ∀ z ∈ U, ‖σ v z‖ ≤ (t * t') ^ n * B := by
    induction n with
    | zero => simp [b]
    | succ n i => exact fun z o => (a _ (by positivity) (fun z o => k _ m e _ (by positivity) (fun z o => i z (u o)) z (w o)) z o).trans (le_of_eq (by ring))
  exact z fun z m => by simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) l).mul_const B) (this · z m)

variable (ι) in
def orders (N : ℕ) : Finset (ι →₀ ℕ) := (Finsupp.finite_of_degree_le N).toFinset

omit [SteinbergRankThree.Datum] in
theorem isLowerSet_orders (N) : IsLowerSet (orders ι N : Set (ι →₀ ℕ)) := fun _ _ l => by simpa [orders] using (Finsupp.degree_mono l).trans

omit [SteinbergRankThree.Datum] in
theorem power_const (r : ℝ) (J : ι →₀ ℕ) : power (fun _ => r) J = r ^ J.degree := by rw [power, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

omit [SteinbergRankThree.Datum] in
theorem power_smul (J : ι →₀ ℕ) : power (θ • r) J = θ ^ J.degree * power r J := by rw [← power_const]; simp [power, mul_pow, Finset.prod_mul_distrib]

abbrev core (P : Set (Pt n)) (Z : ι → Pt n → Cl) := inner P (‖Z · ·‖)

variable (h : IsSplit P Z k m β c C) (p : 0 < s) (o : θ ∈ Ioc 0 1) (l : ∀ i, r i ∈ Icc s 1) (N)
include h p l o

theorem upper : Upper (ofLevel k P).toSubmodule (core P Z r) (core P Z (θ • r)) (m * (orders ι N).card) (C s * θ ^ N) := by
  have := Module.Free.of_divisionRing Cl ((ofLevel k P).toSubmodule.map (jet c (orders ι N)))
  have e := LinearEquiv.ofFinrankEq (R := Cl) _ (Fin (m * (orders ι N).card) → Cl) ((h.jets (isLowerSet_orders N)).2.trans (by simp))
  obtain ⟨π, E⟩ := e.toLinearMap.exists_extend
  have θ₀ := o.1
  have C₁ := h.one_le s
  refine ⟨π ∘ₗ jet c _, fun f i z B B₀ b x u => ?_⟩
  replace z : jet c (orders ι N) f = 0 := congrArg Subtype.val (e.map_eq_zero_iff.1 (congr($E ⟨_, f, i, rfl⟩).symm.trans z))
  have := h.rest (B := C s * θ ^ N * B) (orders ι N) i (by positivity) x u.1 fun a J n => by
    have := power_nonneg (fun i => p.le.trans (l i).1) J
    grw [power_mono (by simp) u.2, mul_right_comm, ← h.le i p l B₀ b a J, ← pow_le_pow_of_le_one (n := J.degree) θ₀.le o.2 (le_of_lt (by simpa [orders] using n)), power_smul]
    linarith
  rwa [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun J m => mul_eq_zero_of_left (congrFun z (a, ⟨J, m⟩)) _, sub_zero] at this

theorem lower (l' : ∀ i, (θ • r) i ∈ Icc s 1) : Lower (ring (zeta k)).toSubmodule (core P Z r) (core P Z (θ • r)) (m * (orders ι N).card) (C s * θ⁻¹ ^ N) := by
  have := Module.Free.of_divisionRing Cl ((ofLevel k P).toSubmodule.map (jet c (orders ι N)))
  have e := (LinearEquiv.ofFinrankEq (R := Cl) _ (Fin (m * (orders ι N).card) → Cl) ((h.jets (isLowerSet_orders N)).2.trans (by simp))).symm
  have θ₀ := o.1
  have C₁ := h.one_le s
  have pos (J) : 0 < power r J := Finset.prod_pos fun i _ => pow_pos (p.trans_le (l i).1) _
  refine ⟨build Z β _ ∘ₗ Submodule.subtype _ ∘ₗ e.toLinearMap, fun v => ?_⟩
  have i := ring_le_ofLevel P (h.build_mem (e v).1)
  have E (q : ν × orders ι N) : c q.1 q.2 (build Z β _ (e v).1) = (e v).1 q := by
    obtain ⟨_, f, m, rfl⟩ := e v; exact congrFun (h.jet_build (isLowerSet_orders N) m) q
  refine ⟨h.build_mem _, fun B B₀ b z u => ?_, fun z => e.map_eq_zero_iff.1 (Subtype.ext (funext fun q => ?_))⟩
  · refine (congrArg _ (Finset.sum_apply ..)).trans_le (sum_le (by positivity) fun q => ?_)
    have r₀ := pos q.2
    have := E q ▸ h.le i p l' B₀ b q.1 q.2
    change ‖(e v).1 q * (power Z q.2 z * β q.1 z)‖ ≤ _
    grw [norm_mul, norm_mul, h.β_le _ z u.1, power_apply, norm_power, power_mono (by simp) u.2, mul_right_comm (C s), ← this, power_smul,
      ← pow_le_pow_right₀ (m := q.2.1.degree) (n := N) ((one_le_inv₀ θ₀).2 o.2) ((Finsupp.finite_of_degree_le N).mem_toFinset.1 q.2.2 :)]
    apply le_of_eq; rw [inv_pow]; field_simp
  · have := E q ▸ h.le i p l le_rfl (fun x m => norm_le_zero_iff.2 (z x m)) q.1 q.2
    rw [mul_zero] at this
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left this (pos _))

end Mass
end SteinbergForms.Filling.Cells
