import Gln.GaussianModel.RationalPoints.Construction.Transport.ValueSpaceLimits
import Gln.GaussianModel.RationalPoints.Construction.Transport.GridRowSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open LineBundle Lin.Sub Function Filter Topology
variable {k : Type} [Field k] [Ground k] {L K : Lin} [Ranked L] [Module k L.M] [Linear k L] [Ranked K] [Module k K.M] [Linear k K]
  {ι Ω F G : Type} [Finite ι] [Finite Ω] [Finite F] [Finite G]

theorem exists_nearly_greatest {p : L.Sub ι → Prop} {X} (x : p X) (sup : ∀ {X Y}, p X → p Y → p (X ⊔ Y)) {ε : ℝ} (pos : 0 < ε) :
    ∃ X, p X ∧ ∀ Y, p Y → exc Y X ≤ ε := by
  obtain ⟨_, ⟨X, x, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := rk '' {X | p X}) ⟨_, X, x, rfl⟩ (sub_lt_self _ pos)
  refine ⟨X, x, fun Y y => ?_⟩
  have := le_csSup (s := rk '' {X | p X}) ⟨_, Set.forall_mem_image.2 fun X _ => rk_le_card X⟩ ⟨_, sup y x, rfl⟩
  rw [exc]; linarith

namespace Fibres
omit [Ground k] [Ranked L]
variable {W : Fibres k L ι} {P : Class L} {p : F → Torus k} {N N' : L.Sub (F × ι)}

omit [Module k L.M] [Linear k L] in
theorem Has.sup (h : W.Has P p N) (h' : W.Has P p N') : W.Has P p (N ⊔ N') := ⟨P.sup h.1 h'.1, le_sup_of_le_left h.2, sup_le h.3 h'.3⟩

theorem Has.rescale [P.HasScalars k] (h : W.Has P p N) (α : F → kˣ) : W.Has P p (rescale α N) :=
  ⟨P.kmap h.1, fun y m => mem_rescale.2 ⟨fun q => ((α q.1)⁻¹ : k) • y q, h.2 (Lin.Sub.mem_pi.2 fun a => (W.lo _).smul_mem (α a : k)⁻¹ (Lin.Sub.mem_pi.1 m a)), by simp⟩,
    fun _ y => by obtain ⟨x, m, rfl⟩ := mem_rescale.1 y; exact Lin.Sub.mem_pi.2 fun a => (W.hi _).smul_mem (α a : k) (Lin.Sub.mem_pi.1 (h.3 m) a)⟩

end Fibres

namespace Layout
variable {W : Layout k L} {N : ℕ → ℕ+} {s : ℝ} {ℓ : ℕ} [NeZero ℓ] {i : Fin 2} {ξ η : LineBundle (Torus k)} {A : ∀ n, Set (W.J n)}

variable (W) in
abbrev Twists := ∀ n, W.J n → LineBundle (Torus k)

abbrev Twists.fibres (τ : W.Twists) (n j) : Fibres k L (W.ι n j) := ⟨(W.fibres n j).lo, (W.fibres n j).hi, τ n j⟩

open Classical in
def only (A : ∀ n, Set (W.J n)) (X : W.Family F) : W.Family F := fun n j => if j ∈ A n then X n j else W.bot n j

namespace Limit
variable (Λ : W.Limit K) {τ : W.Twists} {X : W.Family F} {Y Y' : K.Sub F} {P P' : K.Sub (Mesh k ℓ)} {E : K.Sub Unit}

def IsTestSpaceLimit (τ : W.Twists) (i : Fin 2) (N : ℕ → ℕ+) (ξ : LineBundle (Torus k)) (P : K.Sub (Mesh k ℓ)) : Prop :=
  ∃ X, Λ.To X P ∧ ∀ᶠ n in hyperfilter ℕ, ∀ j, (τ.fibres n j).Rows i (N n) ξ (X n j)

structure Event (A : ∀ n, Set (W.J n)) (E : K.Sub Unit) : Prop where
  only {F : Type} [Finite F] {X : W.Family F} {Y} : Λ.To X Y → Λ.To (only A X) (Y ⊓ E.pow F)
  tendsto : Tendsto (fun n => W.sum n ((A n).indicator (W.size n))) (hyperfilter ℕ) (𝓝 (rk E))

theorem le_of_exc_tendsto_zero {X' : W.Family F} (h : Λ.To X Y) (h' : Λ.To X' Y') {u : ℕ → ℝ} (zero : Tendsto u (hyperfilter ℕ) (𝓝 0))
    (l : ∀ᶠ n in hyperfilter ℕ, W.sum n (fun j => exc (X n j) (X' n j) / Nat.card (W.Offset n)) ≤ u n) : Y ≤ Y' := by
  refine right_eq_sup.1 (eq_of_le_of_rk_le le_sup_right (le_of_tendsto_of_tendsto (Λ.tendsto (Λ.sup h h')) (by simpa using zero.add (Λ.tendsto h')) ?_))
  filter_upwards [l] with n l
  grw [← l]
  simp only [Layout.sum, ← Finset.sum_add_distrib, ← mul_add, ← add_div]
  exact sum_mono fun j => div_le_div_of_nonneg_right ((excess_triangle₄ _ (X' n j) _).trans (by simp [exc])) (by simp)

theorem mono {X' : W.Family F} (h : Λ.To X Y) (h' : Λ.To X' Y') (l : ∀ n j, X n j ≤ X' n j) : Y ≤ Y' :=
  Λ.le_of_exc_tendsto_zero h h' tendsto_const_nhds (by simp [excess_eq_zero₂.2 (l _ _), Layout.sum])

variable [Uncountable k] (sub : ∀ n j (ω : W.Offset n), W.Subsheaves₂ n j ((W.fibres n j).lo ω) ∧ (W.fibres n j).lo ω ≤ (W.fibres n j).hi ω)
  (has : ∀ {F : Type} [Finite F] {X : W.Family F} {Y}, Λ.To X Y → ∀ n j, (W.fibres n j).Has (W.Subsheaves₂ n j) (·.2) (X n j))

include sub has in
variable (τ i N ξ ℓ) in
theorem exists_isGreatest_testSpaceLimit : ∃ P : K.Sub (Mesh k ℓ), IsGreatest {P | Λ.IsTestSpaceLimit τ i N ξ P} P := by
  choose ε pos small using fun n : ℕ => exists_pos_mul_lt (Nat.one_div_pos_of_nat (n := n)) (∑ j, W.weight n j)
  choose X x l using fun n j => exists_nearly_greatest
    (p := fun X => (W.fibres n j).Has (W.Subsheaves₂ n j) (fun p : Mesh k ℓ × W.Offset n => p.2.1) X ∧ (τ.fibres n j).Rows i (N n) ξ X) (X := W.bot n j)
    ⟨⟨Class.pi _ fun _ => (sub ..).1, le_rfl, fun x m => Lin.Sub.mem_pi.2 fun a => (sub ..).2 (Lin.Sub.mem_pi.1 m a)⟩, (τ.fibres n j).rows_lo⟩
    (@fun _ _ a b => ⟨a.1.sup b.1, a.2.sup b.2⟩) (show 0 < ε n * Nat.card (W.Offset n) by simp [pos n])
  obtain ⟨P, p⟩ := Λ.exists_lim fun n j => (x n j).1
  refine ⟨P, ⟨X, p, .of_forall fun n j => (x n j).2⟩, fun _ ⟨X', p', r⟩ => Λ.le_of_exc_tendsto_zero p' p
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop) (r.mono fun n r => ?_)⟩
  exact (sum_mono fun j => (div_le_iff₀ (by simp)).2 (l n j _ ⟨has p' n j, r j⟩)).trans ((Finset.sum_mul ..).ge.trans (small n).le)

variable [CharZero k] (l : W.Level (axis i)) (h : W.Scale N s) {Q : Herm (Fin 2)}

def rows (ξ : LineBundle (Torus k)) : K.Sub (Mesh k ℓ) :=
  (pi fun b : torsion k ℓ => (Λ.levelValueSpace sub l h).values (slice i b.1 ξ) (knots k ℓ)).reindex (node i)

theorem mem_rows {x : Mesh k ℓ → K.M} :
    x ∈ Λ.rows sub l h ξ ↔ ∀ b : torsion k ℓ, (fun a => x (node i (b, a))) ∈ (Λ.levelValueSpace sub l h).values (slice i b.1 ξ) (knots k ℓ) := by
  simp only [rows, mem_reindex, Lin.Sub.mem_pi]

variable (q : ξ.HasMatrix Q) (pos : 0 < (Q i i).re)
include q pos

theorem le_rows (le : 2 * (Q i i).re ≤ ℓ ^ 2) (t : Λ.IsTestSpaceLimit (fun n j => (W.fibres n j).twist) i N ξ P) : P ≤ Λ.rows sub l h ξ := fun x m => by
  obtain ⟨X, p, r⟩ := t
  refine (Λ.mem_rows sub l h).2 fun b => ?_
  have big : Enough (slice i b.1 ξ) (knots k ℓ) := ⟨AddSubgroup.inclusion_injective _, by simpa [deg_slice q], by rw [deg_slice q, card_torsion]; simpa⟩
  rw [SectionValueSpace.values_apply, SectionValueSpace.greatest_eq _ big]
  exact (Λ.levelValueSpace sub l h).le_full big (Y := P.map (.pull fun a => node i (b, a)))
    ⟨_, Λ.part p fun a => node i (b, a), r.mono fun n r j => .sup (r j b) Fibres.pushed_lo⟩ (mem_map.2 ⟨x, m, by simp⟩)

theorem rk_rows_le (e : Λ.Event A E) : rk (Λ.rows sub l h ξ ⊓ E.pow (Mesh k ℓ)) ≤ ℓ ^ 2 * (rk E * (2 * (Q i i).re)) := by
  let := Fintype.ofFinite (torsion k ℓ)
  refine (rk_mono (show Λ.rows sub l h ξ ⊓ E.pow _ ≤ (pi fun b : torsion k ℓ => (Λ.levelValueSpace sub l h).values (slice i b.1 ξ) (knots k ℓ) ⊓ E.pow _).reindex (node i) from
    fun x m => mem_reindex.2 (Lin.Sub.mem_pi.2 fun b => ⟨(Λ.mem_rows sub l h).1 m.1 b, mem_pow.2 fun _ => mem_pow.1 m.2 _⟩))).trans ?_
  rw [rk_reindex, rk_pi]
  refine (Finset.sum_le_card_nsmul _ _ (rk E * (2 * (Q i i).re)) fun b _ => ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_eq_nat_card, card_torsion]; simp)
  obtain ⟨X, p, v⟩ := (Λ.levelValueSpace sub l h).mem_greatest (ξ := slice i b.1 ξ) (z := knots k ℓ)
  obtain ⟨δ, small, few⟩ := l.existsSmallFibreBound
  refine le_of_tendsto_of_tendsto (Λ.tendsto (e.only p)) (by simpa only [add_zero] using (e.tendsto.mul_const (2 * (Q i i).re : ℝ)).add (small.tendsto 0 (1 / s ^ 2))) ?_
  filter_upwards [h.reach (knots k ℓ), h.eq, v] with n r eq v
  simp only [Layout.sum, Finset.sum_mul, mul_assoc, ← Finset.sum_add_distrib, ← mul_add]
  refine sum_mono fun j => (div_le_iff₀ (by simp)).2 ?_
  have := h.pos
  by_cases m : j ∈ A n
  · rw [Layout.only, ite_eq_left m, Set.indicator_of_mem m]
    refine ((few n j).pushed l.one r (AddSubgroup.inclusion_injective _) (v j)).trans_eq ?_
    rw [deg_slice q, max_eq_left (by positivity), eq]; push_cast; field_simp; ring
  · rw [Layout.only, ite_eq_right m, Set.indicator_of_notMem m]
    refine ((few n j).pushed (ξ := 1) l.one r (AddSubgroup.inclusion_injective _) Fibres.pushed_lo).trans_eq ?_
    simp [eq]; field_simp

end Limit
end Layout
end GaussianFoundations.Points.Construction.Transport
