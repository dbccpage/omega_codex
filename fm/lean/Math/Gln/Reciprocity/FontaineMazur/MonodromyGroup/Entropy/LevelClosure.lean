import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open CompleteMetricLattice

variable {Λ : DepthSpace} {H : Ground Λ}

variable (H) in
structure Coefficients where
  carrier : Set H.Sub
  isClosed : IsClosed carrier
  bot : ⊥ ∈ carrier
  top : ⊤ ∈ carrier
  sup : SupClosed carrier
  inf : InfClosed carrier
  rename : ∀ f, ∀ ⦃R⦄, R ∈ carrier → (H.rename f).sub R ∈ carrier

theorem exists_trans_eq (a : ℕ ↪ ℕ) {b c : ℕ ↪ ℕ} (ne : ∀ m n, b m ≠ c n) : ∃ g, a.trans g = b :=
  (IndexRelabelling.exists_glue a.injective b.injective c ne).imp fun _ h => Function.Embedding.ext h.1

def Roomy (y : H.Sub) : Prop := ∃ (f c : ℕ ↪ ℕ) (z : H.Sub), (∀ m n, f m ≠ c n) ∧ y = (H.rename f).sub z

variable {y y' R S T T' : H.Sub} {t t' : ℝ}

theorem Roomy.top : Roomy (⊤ : H.Sub) := ⟨IndexRelabelling.even, IndexRelabelling.odd, ⊤, fun m n => by simp; omega, by simp⟩

theorem Roomy.mul (h : Roomy y) (A : H.Sub) : Roomy (H.tensor.left y ⊓ H.tensor.right A) := by
  obtain ⟨f, c, z, ne, rfl⟩ := h
  refine ⟨IndexRelabelling.join (f.trans IndexRelabelling.even) IndexRelabelling.odd (fun m n => by simp; omega), c.trans IndexRelabelling.even,
    H.tensor.left z ⊓ H.tensor.right A, fun m n => ?_, ?_⟩
  · rw [IndexRelabelling.join_apply]
    split_ifs
    · simpa using ne _ _
    · simp; omega
  · simp [Ground.left_eq, Ground.right_eq, Ground.rename_rename_sub]

theorem Roomy.exists_back (h : Roomy y) : ∃ g, (H.rename g).sub (H.tensor.left y) = y := by
  obtain ⟨f, c, z, ne, rfl⟩ := h
  obtain ⟨g, eq⟩ := exists_trans_eq (f.trans IndexRelabelling.even) ne
  exact ⟨g, by rw [H.left_eq, H.rename_rename_sub f, H.rename_rename_sub, eq]⟩

namespace Coefficients

variable (𝓡 : Coefficients H)

theorem left (h : R ∈ 𝓡.carrier) : H.tensor.left R ∈ 𝓡.carrier := H.left_eq ▸ 𝓡.rename _ h

def cost (y : H.Sub) (t : ℝ) (R : H.Sub) : ℝ := t * val R + relVal y R

theorem cost_penalisedRelVal_submodular (y : H.Sub) (t : ℝ) (R S : H.Sub) : cost y t (R ⊔ S) + cost y t (R ⊓ S) ≤ cost y t R + cost y t S := by
  simp only [cost, relVal]
  linarith [val_inf_supermodular y R S, congrArg (t * ·) (val_sup_add_val_inf R S)]

@[simp] theorem cost_levelFunctional_map_embedding (e : Embedding H.toBundle H.toBundle) : cost (e.sub y) t (e.sub R) = cost y t R := by
  simp [cost]

structure IsHull (y : H.Sub) (t : ℝ) (T : H.Sub) : Prop where
  mem : T ∈ 𝓡.carrier
  le : ∀ ⦃R⦄, R ∈ 𝓡.carrier → cost y t T ≤ cost y t R
  least : ∀ ⦃R⦄, R ∈ 𝓡.carrier → cost y t R ≤ cost y t T → T ≤ R

theorem exists_isHull (y : H.Sub) (t : ℝ) : ∃ T, 𝓡.IsHull y t T := by
  have cont : Continuous (cost y t) := by unfold cost relVal; fun_prop
  let K : Set H.Sub := {R | R ∈ 𝓡.carrier ∧ ∀ S ∈ 𝓡.carrier, cost y t R ≤ cost y t (R ⊔ S)}
  have cut {R S} (hR : R ∈ K) (hS : S ∈ 𝓡.carrier) : cost y t (R ⊓ S) ≤ cost y t S := by
    linarith [hR.2 S hS, cost_penalisedRelVal_submodular y t R S]
  have closed : IsClosed K := 𝓡.isClosed.inter (by
    change IsClosed {R | ∀ S ∈ 𝓡.carrier, cost y t R ≤ cost y t (R ⊔ S)}
    simp only [setOf_forall]
    exact isClosed_biInter fun S _ => isClosed_le cont (cont.comp (continuous_id.sup continuous_const)))
  have inf : InfClosed K := fun a ha b hb => ⟨𝓡.inf ha.1 hb.1, fun S hS => by
    have mem := 𝓡.sup (𝓡.inf ha.1 hb.1) hS
    have := (cut ha (𝓡.inf hb.1 mem)).trans (cut hb mem)
    rwa [← inf_assoc, inf_sup_self] at this⟩
  have mem : ⨅ R : K, R.1 ∈ K := inf.iInf_mem_of_isClosed closed ⟨𝓡.top, by simp⟩ fun R => R.2
  have below {R} (h : R ∈ K) : ⨅ R : K, R.1 ≤ R := iInf_le (fun R : K => R.1) ⟨R, h⟩
  have le ⦃R⦄ (hR : R ∈ 𝓡.carrier) : cost y t (⨅ R : K, R.1) ≤ cost y t R := by
    obtain ⟨M, -, hM⟩ := zorn_le_nonempty₀ (𝓡.carrier ∩ {S | cost y t S ≤ cost y t R}) (fun c sub chain a ha => by
      have : Nonempty c := ⟨⟨a, ha⟩⟩
      have : IsDirectedOrder c := ⟨chain.directedOn.directed_val⟩
      exact ⟨sSup c, (𝓡.isClosed.inter (isClosed_le cont continuous_const)).mem_of_tendsto
        (SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ (isLUB_sSup c)) (.of_forall fun x => sub x.2),
        fun _ => le_sSup⟩) R ⟨hR, le_refl (cost y t R)⟩
    have hK : M ∈ K := ⟨hM.1.1, fun S hS => (le_total _ _).elim id fun h =>
      (congrArg _ (hM.eq_of_le ⟨𝓡.sup hM.1.1 hS, h.trans hM.1.2⟩ le_sup_left)).le⟩
    exact (mem.2 M hK.1).trans (by rw [sup_eq_right.2 (below hK)]; exact hM.1.2)
  exact ⟨_, mem.1, le, fun R hR h => below ⟨hR, fun S hS => h.trans (le (𝓡.sup hR hS))⟩⟩

def hull (y : H.Sub) (t : ℝ) : H.Sub := (𝓡.exists_isHull y t).choose

theorem isHull (y : H.Sub) (t : ℝ) : 𝓡.IsHull y t (𝓡.hull y t) := (𝓡.exists_isHull y t).choose_spec

namespace IsHull

variable {𝓡} (h : 𝓡.IsHull y t T)
include h

theorem relVal_le (hS : S ∈ 𝓡.carrier) : relVal (y ⊓ S) T ≤ t * relVal S T := by
  have := h.le (𝓡.sup hS h.mem)
  have sub := cost_penalisedRelVal_submodular y t S T
  simp only [cost, relVal, inf_assoc] at *
  linarith

theorem le_relVal (hS : S ∈ 𝓡.carrier) : t * relVal T S ≤ relVal (y ⊓ T) S := by
  have := h.le (𝓡.inf h.mem hS)
  simp only [cost, relVal, inf_assoc] at *
  linarith

theorem le_of_relVal_le (hS : S ∈ 𝓡.carrier) (le : relVal (y ⊓ T) S ≤ t * relVal T S) : T ≤ S := by
  refine (h.least (𝓡.inf h.mem hS) ?_).trans inf_le_right
  simp only [cost, relVal, inf_assoc] at *
  linarith

theorem mono (h' : 𝓡.IsHull y' t' T') (hy : y ≤ y') (ht : t' ≤ t) : T ≤ T' :=
  h.le_of_relVal_le h'.mem (((relVal_mono (inf_le_inf_right _ hy) le_rfl).trans (h'.relVal_le h.mem)).trans
    (mul_le_mul_of_nonneg_right ht (relVal_nonneg _ _)))

theorem cost_relVal_le_mul_val_add_relVal (ht : 0 ≤ t) (hR : R ∈ 𝓡.carrier) : relVal y T ≤ t * val R + relVal y R :=
  (le_add_of_nonneg_left (mul_nonneg ht (val_nonneg T))).trans (h.le hR)

theorem left (room : Roomy y) : 𝓡.IsHull (H.tensor.left y) t (H.tensor.left T) := by
  obtain ⟨g, back⟩ := room.exists_back
  have same (R) : cost (H.tensor.left y) t R = cost y t ((H.rename g).sub R) := by rw [← cost_levelFunctional_map_embedding (H.rename g), back]
  have eq : cost (H.tensor.left y) t (H.tensor.left T) = cost y t T := by rw [H.left_eq, cost_levelFunctional_map_embedding]
  have k := 𝓡.isHull (H.tensor.left y) t
  have mem := 𝓡.rename g k.mem
  have le := val_mono (h.least mem (by rw [← same, ← eq]; exact k.le (𝓡.left h.mem)))
  rwa [← eq_of_le_of_val_le (k.least (𝓡.left h.mem) (by rw [eq, same]; exact h.le mem)) (by simpa using le)]

end IsHull

theorem hull_one (y : H.Sub) : 𝓡.hull y 1 = ⊥ :=
  le_bot_iff.1 ((𝓡.isHull y 1).le_of_relVal_le 𝓡.bot (by rw [one_mul]; exact relVal_mono inf_le_right le_rfl))

end Coefficients

end FontaineMazurTheory.Monodromy
