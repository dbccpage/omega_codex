import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Field
import Gln.GaussianModel.QuaternionForms.Rings.Subring
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {L E k R : Type} [CField L] [OpField E] [OpField k] [NRing R]

namespace SubAux

def close (R : CSubring L) (h : ∀ a ∈ R, Ring.inverse a ∈ R) : ConstSubfield L where
  toSubring := R.toSubring.topologicalClosure
  const_le := R.const_le.trans (Subring.le_topologicalClosure _)
  smul_mem' g _ m := map_mem_closure (continuous_const_smul g) m fun _ => R.smul_mem g
  isClosed' := isClosed_closure
  inverse_mem' {a} m := by
    by_cases u : IsUnit a
    swap; · simp [Ring.inverse_non_unit _ u]
    obtain ⟨a, rfl⟩ := u
    refine Metric.mem_closure_iff.2 fun ε p => ?_
    obtain ⟨x, l, d⟩ := Metric.mem_closure_iff.1 m (ε / 3) (by positivity)
    obtain ⟨y, l, q⟩ := exists_quasi R h l
    refine ⟨y, l, ?_⟩
    rw [dist_eq_norm] at d ⊢
    rw [← rank_unit_mul a.isUnit, ← rank_mul_unit a.isUnit, Ring.inverse_unit,
      show a * (↑a⁻¹ - y) * a = (a - x) * (1 - y * a) - x * y * (a - x) by linear_combination (norm := noncomm_ring) a.mul_inv * (a : L) - q]
    grw [norm_sub_le, rank_mul_le_left, rank_mul_le_right]
    linarith

variable {i : k →ₒ E}

theorem exists_swap {x : ℕ → E} (h : ∀ n (g : 𝔖), ∃ θ, IsUnit θ ∧ i θ * x n = g • x n * i θ) (g : 𝔖) {T : Set Site} (c : T.Countable)
    (t : ∀ s ∈ T, g s = s) : ∃ θ, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, i θ * x n = g • x n * i θ := by
  have : Nominal Site := ⟨fun s => ⟨{s}, subset_univ _, countable_singleton _, fun _ e => e s rfl⟩⟩
  have := c.to_subtype
  obtain ⟨f, l⟩ := exists_frame x
  obtain ⟨f', a⟩ := Frame.exists_fresh ((x, ((↑) : T → Site)), g • (x, ((↑) : T → Site)))
  obtain ⟨g', e, e'⟩ := (apart_prod.1 a).1.symm.exists_glue (g := g) (h := 1) (apart_prod.1 a).2.symm
  obtain ⟨m, rfl⟩ := f.exists_smul_eq f'
  have l : Lies (range ⇑(m • f)) (m • x) := (l.image m).mono (range_comp ..).ge
  have fx : ∀ s ∈ range ⇑(m • f), g' s = s := forall_mem_range.2 (Frame.smul_eq_iff.1 e')
  choose σ u s using fun n => h n m
  obtain ⟨θ, w, o, p⟩ := OpField.swaps g' (T ∪ range ⇑(m • f)) σ (c.union (countable_range _))
    fun s m => m.elim (fun m => (congrFun (congrArg Prod.snd e) ⟨s, m⟩).trans (t s m)) (fx s)
  refine ⟨θ, w, o.mono (by simp), fun n => ((isUnit_copy_iff (g := g')).2 ((u n).map i)).mul_left_cancel ?_⟩
  have p : i θ * i (σ n) = g' • i (σ n) * i θ := by simpa using congrArg i (p n)
  have q : g' • i (σ n) * g • x n = m • x n * g' • i (σ n) := by
    have := congrArg (g' • ·) (s n)
    simp only [smul_mul'] at this
    rwa [show g' • x n = g • x n from congrFun (congrArg Prod.fst e) n, show g' • m • x n = m • x n from (l.apply n).fixed fx] at this
  have r : i θ * m • x n = m • x n * i θ := (i.apart (o.apart (l.apply n) (disjoint_compl_left.mono_right subset_union_right))).commute
  have s := s n
  generalize g' • i (σ n) = τ, m • x n = y, g • x n = z at *
  linear_combination (norm := noncomm_ring) i θ * s - p * x n + r * i (σ n) + y * p - q * i θ

theorem exists_swap₂ {a b : E} (h : ∀ g : 𝔖, ∃ θ, IsUnit θ ∧ i θ * a = g • a * i θ) (l : ∀ g : 𝔖, ∃ θ, IsUnit θ ∧ i θ * b = g • b * i θ) (g : 𝔖) :
    ∃ θ, IsUnit θ ∧ i θ * a = g • a * i θ ∧ i θ * b = g • b * i θ :=
  let ⟨θ, u, _, e⟩ := exists_swap (i := i) (x := fun n => n.casesOn a fun _ => b) (fun n => n.casesOn h fun _ => l) g countable_empty nofun
  ⟨θ, u, e 0, e 1⟩

variable (i) in
def served : NSubring E where
  carrier := {a | ∀ g : 𝔖, ∃ θ, IsUnit θ ∧ i θ * a = g • a * i θ}
  zero_mem' _ := ⟨1, by simp⟩
  one_mem' _ := ⟨1, by simp⟩
  neg_mem' := by simp
  add_mem' h l g := let ⟨θ, u, p, q⟩ := exists_swap₂ h l g; ⟨θ, u, by simp [mul_add, add_mul, p, q]⟩
  mul_mem' h l g := let ⟨θ, u, p, q⟩ := exists_swap₂ h l g; ⟨θ, u, by rw [← mul_assoc, p, mul_assoc, q, smul_mul', mul_assoc]⟩
  smul_mem' m _ h g := let ⟨θ, u, e⟩ := h (m⁻¹ * g * m); ⟨m • θ, by simpa, by simpa [mul_smul] using congrArg (m • ·) e⟩

theorem isClosed_served : IsClosed (served i : Set E) := IsSeqClosed.isClosed fun _ _ m t g =>
  let ⟨θ, u, _, e⟩ := exists_swap m g countable_empty nofun
  ⟨θ, u, tendsto_nhds_unique ((t.const_mul _).congr e) ((t.const_smul g).mul_const _)⟩

theorem inverse_mem_served {a : E} (h : a ∈ served i) : Ring.inverse a ∈ served i := fun g =>
  let ⟨θ, u, e⟩ := h g
  ⟨θ, u, inverse_mem_swapHull (c := i.toNHom) (subset_swapHull (mem_singleton a)) (g, θ) ⟨u, by simpa⟩⟩

theorem map_mem_served (a : k) : i a ∈ served i := fun g =>
  let ⟨θ, u, _, e⟩ := OpField.swaps g ∅ (fun _ => a) countable_empty nofun
  ⟨θ, u, by simpa using congrArg i (e 0)⟩

variable (i) in
theorem exists_served : ∃ (L : Type) (_ : CField L) (j : L →ₒ E), j '' consts L = range i ∧ range j = served i := by
  let c := i.toNHom.codRestrict (served i) map_mem_served
  have s : c.Serves := fun g T x t f =>
    let ⟨θ, u, l, e⟩ := exists_swap (fun n => (x n).2) g t f
    ⟨θ, u, l, fun n => Subtype.ext (e n)⟩
  have r : range (served i).incl = served i := Subtype.range_coe
  let C := cField s (served i).incl Subtype.val_injective (r ▸ isClosed_served) fun a => r ▸ inverse_mem_served a.2
  exact ⟨_, C, ⟨(served i).incl.toRingHom, fun _ _ => rfl, fun _ => rfl⟩, (range_comp _ c).symm, r⟩

end SubAux

namespace ConstSubfield

variable {a : L} {s : Set L}

theorem adjoin_induction {P : L → Prop} (mem : ∀ a ∈ s, ∀ g : 𝔖, P (g • a)) (const : ∀ c ∈ consts L, P c) (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a b, P a → P b → P (a * b)) (inverse : ∀ a, IsUnit a → P a → P (Ring.inverse a)) (closed : IsClosed {a | P a})
    (h : a ∈ adjoin s) : P a := by
  have c {c} (m : c ∈ consts L) (g : 𝔖) : P (g • c) := const _ (CField.smul_const g m)
  let K : ConstSubfield L :=
    { carrier := {a | ∀ g : 𝔖, P (g • a)}
      zero_mem' := c (zero_mem _)
      one_mem' := c (one_mem _)
      add_mem' h l g := by simpa using add _ _ (h g) (l g)
      mul_mem' h l g := by simpa using mul _ _ (h g) (l g)
      neg_mem' h g := by simpa using mul _ _ (const (-1) (neg_mem (one_mem _))) (h g)
      const_le _ := c
      smul_mem' m _ h g := by simpa [mul_smul] using h (g * m)
      isClosed' := show IsClosed {a | ∀ g : 𝔖, P (g • a)} by
        rw [ofPred_forall]; exact isClosed_iInter fun g => closed.preimage (continuous_const_smul g)
      inverse_mem' {a} h g := by
        rw [smul_inverse]
        by_cases u : IsUnit (g • a)
        exacts [inverse _ u (h g), const _ (by simp [Ring.inverse_non_unit _ u])] }
  simpa using (adjoin_le (K := K)).2 mem h 1

theorem hom_ext (t : adjoin s = ⊤) {φ ψ : L →ₒ E} (c : ∀ c ∈ consts L, φ c = ψ c) (h : ∀ a ∈ s, φ a = ψ a) : φ = ψ :=
  OpHom.ext fun _ => (adjoin_le (K := equalizer φ ψ c)).2 h (t ▸ mem_top)

theorem adjoin_preimage_incl : adjoin ((adjoin s).incl ⁻¹' s) = ⊤ := by
  have r {a} (m : a ∈ adjoin s) (h : a ∈ consts L ∨ a ∈ s) : a ∈ range ((adjoin s).incl.comp (adjoin ((adjoin s).incl ⁻¹' s)).incl) := by
    obtain ⟨a, rfl⟩ := exists_incl _ m
    obtain ⟨a, rfl⟩ := (adjoin ((adjoin s).incl ⁻¹' s)).exists_incl (h.elim (fun h => const_mem _ ((incl_mem_consts _).1 h)) (subset_adjoin ·))
    exact ⟨a, rfl⟩
  refine top_unique fun a _ => ?_
  obtain ⟨b, e⟩ := (adjoin_le (K := ofRange _ fun c m => r (const_mem _ m) (.inl m))).2 (fun a m => r (subset_adjoin m) (.inr m)) (incl_mem _ a)
  exact (adjoin s).incl.injective e ▸ incl_mem _ b

theorem exists_countable (h : a ∈ adjoin s) : ∃ t ⊆ s, t.Countable ∧ a ∈ adjoin t := by
  refine adjoin_induction (P := fun a => ∃ t ⊆ s, t.Countable ∧ a ∈ adjoin t)
    (fun a m g => ⟨{a}, by simpa, by simp, smul_mem _ g (subset_adjoin rfl)⟩) (fun c m => ⟨∅, by simp, by simp, const_mem _ m⟩)
    (fun _ _ ⟨t, l, c, m⟩ ⟨t', l', c', m'⟩ =>
      ⟨_, union_subset l l', c.union c', add_mem (adjoin_mono subset_union_left m) (adjoin_mono subset_union_right m')⟩)
    (fun _ _ ⟨t, l, c, m⟩ ⟨t', l', c', m'⟩ =>
      ⟨_, union_subset l l', c.union c', mul_mem (adjoin_mono subset_union_left m) (adjoin_mono subset_union_right m')⟩)
    (fun _ _ ⟨t, l, c, m⟩ => ⟨t, l, c, inverse_mem _ m⟩) (IsSeqClosed.isClosed fun x a m e => ?_) h
  choose t l c m using m
  exact ⟨_, iUnion_subset l, countable_iUnion c, (isClosed _).mem_of_tendsto e (.of_forall fun n => adjoin_mono (subset_iUnion t n) (m n))⟩

theorem coe_adjoin_eq_closure (R : CSubring L) (h : ∀ a ∈ R, Ring.inverse a ∈ R) : (adjoin (R : Set L) : Set L) = closure R :=
  Subset.antisymm ((adjoin_le (K := SubAux.close R h)).2 subset_closure) (closure_minimal subset_adjoin (isClosed _))

theorem coe_iSup_of_directed {I : Type*} [Nonempty I] {K : I → ConstSubfield L} (d : Directed (· ≤ ·) K) : ↑(⨆ i, K i) = closure (⋃ i, (K i : Set L)) := by
  have m {a} : a ∈ ⨆ i, (K i).toSubring ↔ ∃ i, a ∈ K i := Subring.mem_iSup_of_directed d
  let R : CSubring L := ⟨⨆ i, (K i).toSubring, fun _ h => m.2 ⟨Classical.arbitrary I, const_mem _ h⟩, by simp [m]⟩
  have l : ⨆ i, K i ≤ SubAux.close R fun _ h => m.2 ((m.1 h).imp fun _ => inverse_mem _) := iSup_le fun i _ h => subset_closure (m.2 ⟨i, h⟩)
  exact Subset.antisymm (fun _ h => closure_mono (fun _ h => mem_iUnion.2 (m.1 h)) (l h))
    (closure_minimal (iUnion_subset (le_iSup K)) (isClosed _))

theorem exists_generated (i : k →ₒ E) {s : Set E} (h : ∀ a ∈ s, ∀ g : 𝔖, ∃ θ, IsUnit θ ∧ i θ * a = g • a * i θ) :
    ∃ (L : Type) (_ : CField L) (j : L →ₒ E), j '' consts L = range i ∧ s ⊆ range j ∧ adjoin (j ⁻¹' s) = ⊤ := by
  obtain ⟨L, _, j, c, r⟩ := SubAux.exists_served i
  refine ⟨_, _, j.comp (adjoin (j ⁻¹' s)).incl, c ▸ Subset.antisymm ?_ ?_, fun a m => ?_, adjoin_preimage_incl⟩
  · exact fun _ ⟨a, m, e⟩ => ⟨_, (incl_mem_consts _).2 m, e⟩
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨a, rfl⟩ := (adjoin (j ⁻¹' s)).exists_incl (const_mem _ m)
    exact ⟨a, (incl_mem_consts _).1 m, rfl⟩
  · obtain ⟨a, rfl⟩ := r.ge (h a m)
    obtain ⟨a, rfl⟩ := (adjoin (j ⁻¹' s)).exists_incl (subset_adjoin m)
    exact ⟨a, rfl⟩

theorem exists_generated_hom {c : k →ᵣ R} (s : c.Serves) (x : R →ᵣ E) : ∃ (L : Type) (_ : CField L) (j : L →ₒ E) (y : R →ᵣ L),
    (∀ a, j (y a) = x a) ∧ ↑(consts L) = range (y.comp c) ∧ adjoin (range y) = ⊤ := by
  obtain ⟨L, _, j, h, r, t⟩ := exists_generated (x.comp c).toOpHom (s := range x) <| forall_mem_range.2 fun a g =>
    let ⟨θ, u, _, e⟩ := s g ∅ (fun _ => a) countable_empty nofun
    ⟨θ, u, by simpa using congrArg x (e 0)⟩
  choose y e using range_subset_iff.1 r
  refine ⟨L, _, j, ⟨.mk' ⟨⟨y, j.injective (by simp [e])⟩, fun _ _ => j.injective (by simp [e])⟩ fun _ _ => j.injective (by simp [e]),
    fun g a => j.injective (show j (y _) = j (g • y a) by simp [e])⟩, e, j.injective.image_injective ?_, ?_⟩
  · rw [h, ← range_comp]
    exact congrArg range (funext fun a => (e (c a)).symm)
  · exact top_unique (t ▸ adjoin_mono fun a ⟨b, m⟩ => ⟨b, j.injective ((e b).trans m)⟩)

end ConstSubfield
end QuaternionForms
