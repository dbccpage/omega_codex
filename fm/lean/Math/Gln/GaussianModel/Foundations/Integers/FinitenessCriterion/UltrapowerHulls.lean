import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.RationalMatrices
import Gln.GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Filter Topology
variable {L L' N N' : Lin} [Tensor L] [Tensor L'] [Tensor N] [Tensor N'] {ι : Type} [Finite ι] {c : ℝ}

abbrev Power (L L' : Lin) [Ranked L] [Ranked L'] := Ultra (hyperfilter ℕ) (fun _ => L) L'

variable (Λ : Power L L')

include Λ in
theorem HasComplements.power (h : HasComplements L) : HasComplements L' := fun U ε hε => by
  obtain ⟨U, rfl⟩ := Λ.surjective U
  choose V a b using fun m => h (U m) ε hε
  exact ⟨Λ.lim V, by simpa using le_of_tendsto' (Λ.tendsto_rk _) a, by simpa using le_of_tendsto' (Λ.tendsto_excess₂ ..) b⟩

variable [Λ.Termwise]

def diag : SitedFieldEmbedding L L' := ⟨Λ.diag, Λ.diag_perm⟩

theorem diag_apply (X : L.Sub ι) : diag Λ X = Λ.lim fun _ => X := rfl

theorem exists_termwise (Γ : Power N N') [Γ.Termwise] (σ : SitedFieldEmbedding L N) :
    ∃ τ : SitedFieldEmbedding L' N', ∀ {ι : Type} [Finite ι] (X : ℕ → L.Sub ι), τ (Λ.lim X) = Γ.lim fun m => σ (X m) := by
  obtain ⟨τ, e⟩ := Λ.exists_emb Γ (fun _ => σ.toEmb) id
  refine ⟨⟨τ, fun g X => ?_⟩, fun _ => e trivial⟩
  obtain ⟨X, rfl⟩ := Λ.surjective X
  rw [← Λ.lim_perm g trivial, e trivial, e trivial]; simp

def star (K : SubField L) : SubField L' where
  toClass := Λ.image ⟨fun X => ∀ m, K (X m), fun _ => K.top, fun h k m => K.inf (h m) (k m), fun h m => K.map (h m), fun h m => K.comap (h m)⟩
  perm_mem g _ := fun ⟨X, _, k, e⟩ => ⟨_, trivial, fun m => K.perm_mem g (k m), by simp [e]⟩
  closed ι _ := isClosed_of_closure_subset fun X h => by
    obtain ⟨X, rfl⟩ := Λ.surjective X
    have : Nonempty {U : L.Sub ι // K U} := ⟨⊤, K.top⟩
    obtain ⟨U, u⟩ := exists_diagonal_pos (l := hyperfilter ℕ) (p := fun ε m (U : {U : L.Sub ι // K U}) => dist (X m) U.1 < ε) (fun ε hε => by
      obtain ⟨_, ⟨U, -, k, rfl⟩, d⟩ := Metric.mem_closure_iff.1 h ε hε
      exact ((Λ.tendsto_dist X U).eventually_lt_const d).mono fun m d => ⟨⟨_, k m⟩, d⟩) fun _ l d => d.trans_le l
    exact ⟨_, trivial, fun m => (U m).2, (Λ.lim_eq_iff.2 (Metric.tendsto_nhds.2 (by simpa using u))).symm⟩

variable {K : SubField L}

theorem star_apply {Y : L'.Sub ι} : star Λ K Y ↔ ∃ X : ℕ → L.Sub ι, (∀ m, K (X m)) ∧ Λ.lim X = Y := exists_congr fun _ => and_iff_right trivial

theorem star_lim {X : ℕ → L.Sub ι} (h : ∀ m, K (X m)) : star Λ K (Λ.lim X) := (star_apply Λ).2 ⟨X, h, rfl⟩

theorem preimage_star : (star Λ K).preimage (diag Λ) = K := by
  ext ι _ X
  refine ⟨fun h => K.closed.of_dist fun ε hε => ?_, fun h => star_lim Λ fun _ => h⟩
  obtain ⟨U, k, e⟩ := (star_apply Λ).1 h
  obtain ⟨m, d⟩ := ((Λ.lim_eq_iff.1 e.symm).eventually_lt_const hε).exists
  exact ⟨_, k m, d⟩

variable [Complete L] [Complete L'] (h : Degree K c)
include h

omit [Complete L'] in
theorem Degree.mul_exc_lim_hull_le (X : ℕ → L.Sub ι) {U} (k : star Λ K U) : c * exc (Λ.lim fun m => hull K (X m)) U ≤ exc (Λ.lim X) U := by
  obtain ⟨U, u, rfl⟩ := (star_apply Λ).1 k
  exact le_of_tendsto_of_tendsto' ((Λ.tendsto_excess₂ ..).const_mul c) (Λ.tendsto_excess₂ ..) fun m => h.exc_le _ (u m)

theorem Degree.lim_hull (X : ℕ → L.Sub ι) : Λ.lim (fun m => hull K (X m)) = hull (star Λ K) (Λ.lim X) :=
  le_antisymm (excess_eq_zero₂.1 <| le_antisymm (nonpos_of_mul_nonpos_right ((h.mul_exc_lim_hull_le Λ X (hull_mem ..)).trans (excess_eq_zero₂.2 (le_hull ..)).le) h.pos)
    (exc_nonneg ..)) (hull_le (star_lim Λ fun _ => hull_mem ..) (Λ.lim_mono (.of_forall fun _ => le_hull ..)))

theorem Degree.power : Degree (star Λ K) c := ⟨h.pos, fun X _ k => by
  obtain ⟨X, rfl⟩ := Λ.surjective X; exact h.lim_hull Λ X ▸ h.mul_exc_lim_hull_le Λ X k⟩

omit h in
theorem exists_eigen (co : HasComplements L) (p : K.HasPackings) (a : FiniteDegreeCondition K ⊤) :
    ∃ (c : ℝ) (T : Set Site) (E : ℕ → L.Sub Unit), Degree K c ∧ (∀ m, On T (E m)) ∧ Eigen (star Λ K) c T (Λ.lim E) := by
  obtain ⟨c, E, h, t, t'⟩ := exists_degree co ⟨⟨K.closed, K.perm_mem⟩, p⟩ a
  obtain ⟨T, cT, o⟩ := exists_on_family E
  refine ⟨c, T, E, h, o, h.power Λ, cT, Λ.on_lim trivial (.of_forall o), tendsto_nhds_unique (Λ.tendsto_rk E) (t.mono_left Nat.hyperfilter_le_atTop), ?_⟩
  rw [← h.lim_hull Λ, ← rk_eq_card]
  simpa using tendsto_nhds_unique (Λ.tendsto_rk _) (t'.mono_left Nat.hyperfilter_le_atTop)

end GaussianFoundations.Integers.Criterion
