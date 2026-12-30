import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion

noncomputable section
namespace Maass
open GaussianFoundations Lin.Sub Filter Topology
variable {L L' L'' : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {T : Type*} {l : Filter T}
  {P : L.Sub ι → Prop} {e : L.Sub ι → ℝ} {Γ A : L.Sub ι}

section Ranked
variable [Ranked L] [Ranked L'] [Ranked L'']

structure IsApproxLimit (P : L.Sub ι → Prop) (e : L.Sub ι → ℝ) (Γ : L.Sub ι) : Prop where
  near : ∀ ε > 0, ∃ X, P X ∧ e X < ε ∧ dist X Γ < ε
  contains : ∀ ε > 0, ∃ δ > 0, ∀ X, P X → e X < δ → exc X Γ < ε

def approxLimit (P : L.Sub ι → Prop) (e : L.Sub ι → ℝ) : L.Sub ι := Classical.epsilon (IsApproxLimit P e)

private theorem small {ε : ℝ} (h : 0 < ε) : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) < ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const h

theorem isApproxLimit_of_small [Complete L] (start : ∀ ε > 0, ∃ X, P X ∧ e X < ε)
    (sup : ∀ X Y, P X → P Y → P (X ⊔ Y) ∧ e (X ⊔ Y) ≤ e X + e Y) : IsApproxLimit P e (approxLimit P e) := by
  let R := {c | ∀ δ > 0, ∃ X, P X ∧ e X < δ ∧ c ≤ rk X}
  obtain ⟨r, hr⟩ := Real.exists_isLUB (s := R) ⟨0, by simpa [R] using start⟩
    ⟨Nat.card ι, fun c h => let ⟨X, _, _, l⟩ := h 1 one_pos; l.trans (rk_le_card X)⟩
  have lo (δ : ℝ) (d : 0 < δ) : ∃ X, P X ∧ e X < δ ∧ r - δ < rk X := by
    obtain ⟨c, m, l, -⟩ := hr.exists_between (sub_lt_self r d)
    exact (m δ d).imp fun X h => ⟨h.1, h.2.1, l.trans_le h.2.2⟩
  choose X p a b using fun n : ℕ => lo (1 / (n + 1)) (by positivity)
  have key (ε : ℝ) (h : 0 < ε) : ∃ δ > 0, ∀ Y, P Y → e Y < δ → ∀ᶠ n in atTop, exc Y (X n) < ε := by
    have : r + ε / 2 ∉ R := fun m => by linarith [hr.1 m]
    obtain ⟨δ, d, k⟩ : ∃ δ > 0, ∀ X, P X → e X < δ → rk X < r + ε / 2 := by simpa [R] using this
    refine ⟨_, half_pos d, fun Y y z => ?_⟩
    filter_upwards [small (half_pos d), small (half_pos h)] with n u v
    obtain ⟨s, t⟩ := sup _ _ y (p n)
    rw [exc]; linarith [k _ s (by linarith [a n]), b n]
  obtain ⟨Γ, t⟩ := exists_tendsto_of_nearly_increasing (l := atTop) (X := X) fun ε h =>
    let ⟨δ, d, k⟩ := key ε h; (small d).mono fun n u => k _ (p n) ((a n).trans u)
  refine Classical.epsilon_spec (p := IsApproxLimit P e) ⟨Γ, fun ε h => ?_, fun ε h => ?_⟩
  · obtain ⟨n, u, v⟩ := ((small h).and (Metric.tendsto_nhds.1 t ε h)).exists
    exact ⟨X n, p n, (a n).trans u, v⟩
  · obtain ⟨δ, d, k⟩ := key _ (half_pos h)
    exact ⟨δ, d, fun Y y z => lt_of_le_of_lt
      (le_of_tendsto (((continuous_excess₃ continuous_const continuous_id).tendsto Γ).comp t) ((k Y y z).mono fun _ => le_of_lt)) (half_lt_self h)⟩

theorem isApproxLimit [Complete L] (bot : P ⊥) (zero : e ⊥ ≤ 0) (sup : ∀ X Y, P X → P Y → P (X ⊔ Y) ∧ e (X ⊔ Y) ≤ e X + e Y) :
    IsApproxLimit P e (approxLimit P e) := isApproxLimit_of_small (fun _ h => ⟨⊥, bot, zero.trans_lt h⟩) sup

namespace IsApproxLimit
variable (h : IsApproxLimit P e Γ) {X : T → L.Sub ι}
include h

theorem exists_seq_lt : ∃ X : ℕ → L.Sub ι, (∀ n, P (X n)) ∧ (∀ δ > 0, ∀ᶠ n in atTop, e (X n) < δ) ∧ Tendsto X atTop (𝓝 Γ) := by
  choose X p a b using fun n : ℕ => h.near (1 / (n + 1)) (by positivity)
  exact ⟨X, p, fun _ d => (small d).mono fun n => (a n).trans, Metric.tendsto_nhds.2 fun _ d => (small d).mono fun n => (b n).trans⟩

theorem exists_seq (pos : ∀ X, P X → 0 ≤ e X) :
    ∃ X : ℕ → L.Sub ι, (∀ n, P (X n)) ∧ Tendsto (fun n => e (X n)) atTop (𝓝 0) ∧ Tendsto X atTop (𝓝 Γ) :=
  h.exists_seq_lt.imp fun _ ⟨p, a, t⟩ => ⟨p, tendsto_order.2 ⟨fun _ l => .of_forall fun n => l.trans_le (pos _ (p n)), a⟩, t⟩

theorem of_closed {p : L.Sub ι → Prop} (c : IsClosed {X | p X}) {δ : ℝ} (d : 0 < δ) (k : ∀ X, P X → e X < δ → p X) : p Γ :=
  let ⟨_, p, a, t⟩ := h.exists_seq_lt; c.mem_of_tendsto t ((a δ d).mono fun n => k _ (p n))

theorem mem {C : Class L} (c : C.Closed) (k : ∀ X, P X → C X) : C Γ := h.of_closed (c ι) one_pos fun X p _ => k X p

theorem apply_le {f : L.Sub ι → ℝ} {b C : ℝ} (c : Continuous f) (pos : 0 ≤ C) (k : ∀ X, P X → f X ≤ b + C * e X) : f Γ ≤ b :=
  le_of_forall_pos_le_add fun ε p => by
    obtain ⟨δ, d, l⟩ := exists_pos_mul_lt p C
    exact h.of_closed (p := (f · ≤ b + ε)) (isClosed_le c continuous_const) d fun X p u => by nlinarith [k X p]

theorem le (k : ∀ X, P X → X ≤ A) : Γ ≤ A := h.of_closed (p := (· ≤ A)) isClosed_Iic one_pos fun X p _ => k X p

theorem tendsto_excess_of_lt (k : ∀ δ > 0, ∀ᶠ t in l, P (X t) ∧ e (X t) < δ) : Tendsto (fun t => exc (X t) Γ) l (𝓝 0) :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (by simp), fun ε p =>
    let ⟨δ, d, c⟩ := h.contains ε p; (k δ d).mono fun _ k => c _ k.1 k.2⟩

theorem tendsto_excess₂ (p : ∀ᶠ t in l, P (X t)) (z : Tendsto (fun t => e (X t)) l (𝓝 0)) : Tendsto (fun t => exc (X t) Γ) l (𝓝 0) :=
  h.tendsto_excess_of_lt fun _ d => p.and (z.eventually_lt_const d)

theorem ge_of_tendsto [l.NeBot] (k : ∀ δ > 0, ∀ᶠ t in l, P (X t) ∧ e (X t) < δ) (t : Tendsto X l (𝓝 A)) : A ≤ Γ :=
  excess_eq_zero₂.1 (tendsto_nhds_unique (((continuous_excess₃ continuous_id continuous_const).tendsto A).comp t) (h.tendsto_excess_of_lt k))

theorem ge (p : P A) (z : e A ≤ 0) : A ≤ Γ :=
  h.ge_of_tendsto (l := (atTop : Filter ℕ)) (fun _ d => .of_forall fun _ => ⟨p, z.trans_lt d⟩) tendsto_const_nhds

theorem ge_of_near (k : ∀ ε > 0, ∃ X, P X ∧ e X < ε ∧ exc A X < ε) : A ≤ Γ := by
  refine excess_eq_zero₂.1 (le_antisymm (le_of_forall_pos_le_add fun ε p => ?_) (by simp))
  obtain ⟨δ, d, c⟩ := h.contains _ (half_pos p)
  obtain ⟨X, x, a, b⟩ := k _ (lt_min d (half_pos p))
  linarith [c X x (lt_min_iff.1 a).1, (lt_min_iff.1 b).2, excess_triangle₄ A X Γ]

theorem map₂_le {P' e'} {Γ' : L'.Sub κ} (h' : IsApproxLimit P' e' Γ') {P'' e''} {Γ'' : L''.Sub μ} (h'' : IsApproxLimit P'' e'' Γ'')
    {f : L.Sub ι → L'.Sub κ → L''.Sub μ} (c : Continuous fun p : _ × _ => f p.1 p.2) {C : ℝ} (pos : 0 ≤ C)
    (k : ∀ X Y, P X → P' Y → P'' (f X Y) ∧ e'' (f X Y) ≤ C * (e X + e' Y)) : f Γ Γ' ≤ Γ'' := by
  obtain ⟨X, p, a, t⟩ := h.exists_seq_lt
  obtain ⟨Y, q, b, u⟩ := h'.exists_seq_lt
  refine h''.ge_of_tendsto (X := fun n => f (X n) (Y n)) (fun ε z => ?_) ((c.tendsto (Γ, Γ')).comp (t.prodMk_nhds u))
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (half_pos z) C
  filter_upwards [a δ d, b δ d] with n a b
  exact (k _ _ (p n) (q n)).imp_right fun k => by nlinarith

theorem map_le {P' e'} {Γ' : L'.Sub κ} (h' : IsApproxLimit P' e' Γ') {f : L.Sub ι → L'.Sub κ} (c : Continuous f) {C : ℝ} (pos : 0 ≤ C)
    (k : ∀ X, P X → P' (f X) ∧ e' (f X) ≤ C * e X) : f Γ ≤ Γ' := by
  obtain ⟨X, p, a, t⟩ := h.exists_seq_lt
  refine h'.ge_of_tendsto (X := fun n => f (X n)) (fun ε z => ?_) ((c.tendsto Γ).comp t)
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt z C
  exact (a δ d).mono fun n a => (k _ (p n)).imp_right fun k => by nlinarith

theorem mono {P' e'} {Γ' : L.Sub ι} (h' : IsApproxLimit P' e' Γ') (k : ∀ X, P X → P' X ∧ e' X ≤ e X) : Γ ≤ Γ' :=
  h.map_le h' continuous_id zero_le_one (by simpa using k)

theorem unique (h' : IsApproxLimit P e A) : Γ = A := le_antisymm (h.mono h' (by simp)) (h'.mono h (by simp))
theorem approxLimit_eq : approxLimit P e = Γ := (h.unique (Classical.epsilon_spec ⟨Γ, h⟩)).symm

theorem semicontinuous {ε : ℝ} (p : 0 < ε) :
    ∃ δ > 0, ∀ {P' e' Γ'}, IsApproxLimit P' e' Γ' → (∀ X, P' X → P X ∧ e X ≤ e' X + δ) → exc Γ' Γ ≤ ε := by
  obtain ⟨δ, d, c⟩ := h.contains ε p
  exact ⟨_, half_pos d, fun h' k => h'.of_closed (p := (exc · Γ ≤ ε)) (isClosed_le (by fun_prop) continuous_const) (half_pos d)
    fun X x u => (c X (k X x).1 (by linarith [(k X x).2])).le⟩

end IsApproxLimit
end Ranked

theorem IsApproxLimit.on [Sited L] (h : IsApproxLimit P e Γ) {S : Set Site} (hS : S.Countable)
    (k : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → ∀ X, P X → P (perm g X) ∧ e (perm g X) ≤ e X) : On S Γ :=
  (on_iff hS).2 fun g hg => eq_of_le_of_rk_le (h.map_le h (perm g).continuous zero_le_one (by simpa using k g hg)) (by simp)

end Maass
