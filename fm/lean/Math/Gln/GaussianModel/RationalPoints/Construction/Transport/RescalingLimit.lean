import Gln.GaussianModel.RationalPoints.Construction.Transport.TestSpaceLimits

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open LineBundle Lin.Sub Function Filter Topology
variable {k : Type} [Field k] {L K : Lin} [Module k L.M] [Linear k L] [Ranked K] [Module k K.M] [Linear k K]
  {ι F G : Type} [Finite ι] [Finite F] [Finite G]

section
variable (α : F → kˣ) (N N' : L.Sub (F × ι))

theorem mem_rescale_iff {y} : y ∈ rescale α N ↔ (fun p => (α p.1 : k)⁻¹ • y p) ∈ N :=
  mem_rescale.trans ⟨by rintro ⟨x, m, rfl⟩; simpa, fun m => ⟨_, m, by simp⟩⟩

@[simp] theorem rescale_one : rescale (fun _ => (1 : kˣ)) N = N := by ext; simp [mem_rescale_iff]

theorem rescale_sup : rescale α (N ⊔ N') = rescale α N ⊔ rescale α N' := scalarMap_sup ..

@[simp] theorem rescale_pi (Y : F → L.Sub ι) : rescale α (pi Y) = pi Y := by
  ext y; simp only [mem_rescale_iff, Lin.Sub.mem_pi]
  exact forall_congr' fun a => ((Y a).toSubmodule k).smul_mem_iff (x := fun i => y (a, i)) (s := (α a : k)⁻¹) (by simp)

theorem part_rescale (e : G → F) : part e (rescale α N) = rescale (fun b => α (e b)) (part e N) := by ext; simp [mem_part, mem_rescale]

theorem rk_rescale [Ranked L] : rk (rescale α N) = rk N :=
  have le (α : F → kˣ) (N : L.Sub (F × ι)) : rk (rescale α N) ≤ rk N := by rw [rescale, ← Lin.Map.image_ofMatrix]; exact Lin.Map.rk_image_le ..
  (le ..).antisymm ((congrArg rk (show N = rescale α⁻¹ (rescale α N) by ext; simp [mem_rescale_iff])).trans_le (le ..))

end

variable [Ground k] [Ranked L]

namespace Layout
variable {W : Layout k L} {N : ℕ → ℕ+} {s : ℝ} {ℓ : ℕ} [NeZero ℓ] {i : Fin 2} {ξ η : LineBundle (Torus k)} {A : ∀ n, Set (W.J n)}

def graph (α : ∀ n, W.J n → F × W.Offset n → kˣ) (X : W.Family F) : W.Family (F ⊕ F) := fun n j =>
  rescale (fun p => Sum.elim 1 (fun a => α n j (a, p.2)) p.1) (part (Prod.map (Sum.elim id id) id) (X n j) ⊔ W.bot n j)

variable (W) in
abbrev top : W.Family F := fun n j => (W.fibres n j).top (·.2)

namespace Limit
variable (Λ : W.Limit K) {τ τ' : W.Twists} {X : W.Family F} {Y Y' : K.Sub F} {P : K.Sub (Mesh k ℓ)} {E : K.Sub Unit}
  (sub : ∀ n j (ω : W.Offset n), W.Subsheaves₂ n j ((W.fibres n j).lo ω) ∧ (W.fibres n j).lo ω ≤ (W.fibres n j).hi ω)
  (has : ∀ {F : Type} [Finite F] {X : W.Family F} {Y}, Λ.To X Y → ∀ n j, (W.fibres n j).Has (W.Subsheaves₂ n j) (·.2) (X n j))

structure Turns (α : ∀ n, W.J n → F × W.Offset n → kˣ) (θ : K.Map F F) : Prop where
  bijective : Bijective θ
  graph : Λ.To (graph α W.top) θ.graph
  image {X : W.Family F} {Y : K.Sub F} : Λ.To X Y → Λ.To (fun n j => rescale (α n j) (X n j)) (θ.image Y)

include has in
theorem exists_turns [∀ n j, (W.Subsheaves₂ n j).HasScalars k] (top : Λ.To (W.top (F := F)) ⊤) (α : ∀ n, W.J n → F × W.Offset n → kˣ) : ∃ θ, Λ.Turns α θ := by
  have unique {X : W.Family F} {Y Y'} (h : Λ.To X Y) (h' : Λ.To X Y') : Y = Y' := (Λ.mono h h' fun _ _ => le_rfl).antisymm (Λ.mono h' h fun _ _ => le_rfl)
  have rank {G : Type} [Finite G] {α : ∀ n, W.J n → G × W.Offset n → kˣ} {X Y Y'} (h : Λ.To X Y) (h' : Λ.To (fun n j => rescale (α n j) (X n j)) Y') : rk Y' = rk Y :=
    tendsto_nhds_unique (Λ.tendsto h') (by simpa only [excess_of_ge₂ (has h' _ _).2, excess_of_ge₂ (has h _ _).2, rk_rescale] using Λ.tendsto h)
  have key {X Y} (h : Λ.To X Y) : ∃ H, Λ.To (graph α X) H ∧ rk H ≤ rk Y ∧ H.map .fst = Y ∧ Λ.To (fun n j => rescale (α n j) (X n j)) (H.map .snd) := by
    obtain ⟨H, g⟩ := Λ.exists_lim (X := graph α X) fun n j => (has (Λ.part h (Sum.elim id id)) n j).rescale _
    have back (e : F → F ⊕ F) (q : ∀ a, Sum.elim id id (e a) = a) n j :
        part (Prod.map e id) (graph α X n j) ⊔ W.bot n j = rescale (fun p => Sum.elim 1 (fun a => α n j (a, p.2)) (e p.1)) (X n j) := by
      rw [graph, part_rescale]
      refine Eq.trans ?_ (congrArg _ (show part (Prod.map e id) (part (Prod.map (Sum.elim id id) id) (X n j) ⊔ W.bot n j) ⊔ W.bot n j = X n j from ?_))
      · rw [rescale_sup, rescale_pi]; rfl
      rw [part, Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (show Lin.Sub.map _ (W.bot n j) ≤ W.bot n j from part_pi_le (Prod.map e id) _)]
      exact (congrArg (· ⊔ _) (by ext; simp [mem_part, Prod.map, q])).trans (sup_eq_left.2 (has h n j).2)
    exact ⟨H, g, (rank (Λ.part h (Sum.elim id id)) g).trans_le (rk_map_le ..),
      unique (by simpa only [back .inl fun _ => rfl, Sum.elim_inl, Pi.one_apply, rescale_one] using Λ.part g .inl) h,
      by simpa only [back .inr fun _ => rfl, Sum.elim_inr] using Λ.part g .inr⟩
  obtain ⟨R, r, le, total, snd⟩ := key top
  have onto : R.map .snd = ⊤ := eq_of_le_of_rk_le le_top (rank top snd).ge
  have zero (f : Mat (F ⊕ F) F) (e : R.map f = ⊤) {x} (m : x ∈ R) (z : f.app x = 0) : x = 0 :=
    have zero : R ⊓ ker f = ⊥ := rk_eq_zero.1 ((rk_nonneg _).antisymm' (by linarith [e ▸ rk_exact f R]))
    Lin.Sub.mem_bot.1 (zero.le (mem_inf.2 ⟨m, z⟩))
  let θ := Lin.Map.ofGraph R total (le_bot_iff.1 fun y m => funext fun a => by simpa using congrFun (zero _ total m (by simp; rfl)) (.inr a))
  have mem x : x ∈ R ↔ θ (fun a => x (.inl a)) = fun a => x (.inr a) := by rw [← Lin.Map.mem_graph, Lin.Map.graph_ofGraph]
  have image {X Y} (h : Λ.To X Y) : Λ.To (fun n j => rescale (α n j) (X n j)) (θ.image Y) := by
    obtain ⟨H, g, -, rfl, s⟩ := key h
    have l := Λ.mono g r fun n j => scalarMap₂_mono _ (sup_le_sup_right (Lin.Sub.map_mono _ (has h n j).3) _)
    convert s; ext y; simpa using exists_congr fun x => and_congr_right fun m => by rw [(mem x).1 (l m)]
  refine ⟨θ, ⟨(injective_iff_map_eq_zero θ).2 fun x z => funext fun a => congrFun (zero _ onto ((mem (Sum.elim x 0)).2 z) (by simp; rfl)) (.inl a), fun y => ?_⟩,
    by rwa [Lin.Map.graph_ofGraph], image⟩
  obtain ⟨x, m, rfl⟩ := mem_map.1 (onto.ge (mem_top (x := y)))
  exact ⟨_, by simpa using (mem x).1 m⟩

theorem IsTestSpaceLimit.round {α θ} (t : Λ.IsTestSpaceLimit τ i N ξ P) (e : Λ.Event A E) (h : Λ.Turns α θ)
    (r : ∀ᶠ n in hyperfilter ℕ, ∀ j ∈ A n, ∀ X, (τ.fibres n j).Rows i (N n) ξ X → (τ'.fibres n j).Rows i (N n) η (rescale (α n j) X)) :
    Λ.IsTestSpaceLimit τ' i N η (θ.image (P ⊓ E.pow _)) := by
  obtain ⟨X, p, v⟩ := t
  refine ⟨_, h.image (e.only p), ?_⟩
  filter_upwards [r, v] with n r v j
  unfold only; split
  exacts [r j ‹_› _ (v j), by rw [rescale_pi]; exact (τ'.fibres n j).rows_lo]

include sub in
variable (ℓ) in
theorem exists_testSpace_rk_ge [CharZero k] [Uncountable k] {Q} (l : W.Level (axis i)) (h : W.Scale N s) (q : ξ.HasMatrix Q) (pos : 0 < (Q i i).re)
    (le : 2 * (Q i i).re ≤ ℓ ^ 2) (e : Λ.Event A E) :
    ∃ P : K.Sub (Mesh k ℓ), Λ.IsTestSpaceLimit (fun n j => (W.fibres n j).twist) i N ξ P ∧ rk E * (ℓ ^ 2 * (2 * (Q i i).re)) ≤ rk (P ⊓ E.pow _) := by
  classical
  let := Fintype.ofFinite (torsion k ℓ)
  obtain ⟨δ, small, many⟩ := l.many
  obtain ⟨a, ea⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 2 * (Q i i).re by omega)
  have inj := (Finite.equivFin (torsion k ℓ)).symm.injective.comp (Fin.castLE_injective (show a ≤ _ by rw [card_torsion]; exact_mod_cast ea ▸ le))
  have key (n : ℕ) j : ∃ X, (W.fibres n j).Has (W.Subsheaves₂ n j) (fun p : Mesh k ℓ × W.Offset n => p.2) X ∧ (Reach (W.unit n * W.unit n) (N n) (knots k ℓ) →
      (W.fibres n j).Rows i (N n) ξ X ∧ ℓ ^ 2 * (Nat.card (W.Offset n) / N n ^ 2 * (W.size n j * (a * N n ^ 2) - δ n j)) ≤ exc X (W.bot n j)) := by
    by_cases r : Reach (W.unit n * W.unit n) (N n) (knots k ℓ)
    swap
    · exact ⟨_, ⟨Class.pi _ fun _ => (sub ..).1, le_rfl, fun x m => Lin.Sub.mem_pi.2 fun a => (sub ..).2 (Lin.Sub.mem_pi.1 m a)⟩, r.elim⟩
    obtain ⟨D, C, fin, m⟩ := (many n j).2
    choose X has v _ large using fun b : torsion k ℓ => (m.forget fin).pushed (ξ := slice i b.1 ξ) l.one r (AddSubgroup.inclusion_injective _)
      (by simpa [deg_slice q]) (by rw [deg_slice q, card_torsion]; simpa) fun _ => (sub ..).1
    refine ⟨_, Fibres.has_glue (e := Fibres.stack k _ ℓ i) (fun _ _ => rfl) has, fun _ => ⟨Fibres.rows_glue v, ?_⟩⟩
    rw [Layout.bot, Fibres.bot_eq_stack i, excess_glue₂]
    refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ _ _ fun b _ =>
      (large b inj (by simp [deg_slice q, ea])).trans ((excess_mono₃ le_rfl (part_pi_le (Prod.map _ id) _)).trans (excess_map_le₃ ..)))
    rw [Finset.card_univ, Fintype.card_eq_nat_card, card_torsion]; simp
  choose X has large using key
  obtain ⟨P, p⟩ := Λ.exists_lim has
  refine ⟨P, ⟨X, p, (h.reach _).mono fun n r j => (large n j r).1⟩, le_of_tendsto_of_tendsto
    (by simpa only [add_zero] using (e.tendsto.mul_const (ℓ ^ 2 * (2 * (Q i i).re) : ℝ)).add (small.tendsto 0 (-(ℓ ^ 2 / s ^ 2)))) (Λ.tendsto (e.only p)) ?_⟩
  filter_upwards [h.reach (knots k ℓ), h.eq] with n r eq
  simp only [Layout.sum, Finset.sum_mul, mul_assoc, ← Finset.sum_add_distrib, ← mul_add]
  refine sum_mono fun j => ?_
  have := h.pos
  by_cases m : j ∈ A n
  · rw [Layout.only, ite_eq_left m, Set.indicator_of_mem m, le_div_iff₀ (by simp)]
    refine le_trans (le_of_eq ?_) (large n j r).2
    rw [show (a : ℝ) = 2 * (Q i i).re from mod_cast ea.symm, eq]; field_simp; ring
  · have := (many n j).1
    simp [Layout.only, m]; positivity

end Limit
end Layout
end GaussianFoundations.Points.Construction.Transport
