import Gln.GaussianModel.Foundations.Moduli.Invariant.Invariants

noncomputable section
namespace GaussianFoundations.Moduli.TripodRankType
open Lin.Sub Filter Topology Galois Set Integers
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {q : ℝ} {k k' F M : SubField Ω} {τ : TripodRankType Ω} {τ' : TripodRankType Ω'} {σ σ' : PartialFieldEmb F Ω'}
  {X : Ω.Sub ι}

def field (τ : TripodRankType Ω) (k : SubField Ω) : SubField Ω := sInf {M | k ≤ M ∧ ∀ ⦃ι : Type⦄ [Finite ι] (r : InvariantExpression Ω ι), k r.rel → ∀ s, M (r.shadow τ s)}

theorem le_field : k ≤ τ.field k := le_sInf fun _ h => h.1

theorem shadow_mem (r : InvariantExpression Ω ι) (m : k r.rel) (s) : τ.field k (r.shadow τ s) := SubField.sInf_apply.2 fun _ h => h.2 r m s

theorem field_le (l : k ≤ M) (h : ∀ ⦃ι : Type⦄ [Finite ι] (r : InvariantExpression Ω ι), k r.rel → ∀ s, M (r.shadow τ s)) : τ.field k ≤ M := sInf_le ⟨l, h⟩

@[gcongr] theorem field_mono (l : k ≤ k') : τ.field k ≤ τ.field k' := field_le (l.trans le_field) fun _ _ r m => shadow_mem r (l m)

@[simp] theorem field_rescale (h : 0 < q) : (τ.rescale h).field k = τ.field k := by
  have l {q} (h : 0 < q) (τ : TripodRankType Ω) : (τ.rescale h).field k ≤ τ.field k := field_le le_field fun _ _ r => shadow_mem (r.rescale h)
  refine (l h τ).antisymm (le_trans (le_of_eq ?_) (l (inv_pos.2 h) _))
  refine congrArg (field · k) (funext fun α => funext fun _ => funext fun p => ?_)
  exact congrArg (τ ·) (show p = (p.rescale (inv_pos.2 h)).rescale h from Pattern.ext (by simp [h.ne']) (by simp [funext_iff, h.ne']))

theorem exists_countable (h : τ.field k X) : ∃ D ≤ k.toClass, D.IsCountable ∧ ∀ k' : SubField Ω, D ≤ k'.toClass → τ.field k' X := by
  let I := {D : Class Ω // D ≤ k.toClass ∧ D.IsCountable}
  let N (D : I) : SubField Ω := ⨅ (k' : SubField Ω) (_ : D.1 ≤ k'.toClass), τ.field k'
  have m {D D' : I} (l : D.1 ≤ D'.1) : N D ≤ N D' := biInf_mono fun _ => l.trans
  have : Nonempty I := ⟨⊥, bot_le, Class.isCountable_bot⟩
  have d : Directed (· ≤ ·) fun D => (N D).toClass := fun D D' =>
    ⟨⟨D.1 ⊔ D'.1, sup_le D.2.1 D'.2.1, D.2.2.sup D'.2.2⟩, m le_sup_left, m le_sup_right⟩
  have one {ι κ : Type} [Finite ι] [Finite κ] {C : Ω.Sub ι} {Y : Ω.Sub κ} (c : k C) (h : ∀ k' : SubField Ω, k' C → τ.field k' Y) : (⨆ D, N D) Y :=
    SubField.mem_iSup ⟨.gen fun _ : Unit => C, Class.gen_le.2 fun _ => c, Class.isCountable_gen _⟩ (by simpa [N, Class.gen_le] using h)
  replace h := field_le (M := ⨆ D, N D) (fun _ _ _ c => one c fun _ c => le_field c) (fun _ _ r c s => one c fun _ c => shadow_mem r c s) h
  rw [SubField.iSup_toClass, Class.closure_iff_seq] at h
  obtain ⟨Y, y, t⟩ := h
  choose D y using fun n => (Class.iSup_apply d).1 (y n)
  let E : I := ⟨⨆ n, (D n).1, iSup_le fun n => (D n).2.1, Class.isCountable_iSup fun n => (D n).2.2⟩
  exact ⟨E.1, E.2.1, E.2.2, by simpa only [N, SubField.iInf_apply] using (N E).closed.of_tendsto t (.of_forall fun n => m (le_iSup (fun n => (D n).1) n) (y n))⟩

variable [Complete Ω] [Complete Ω']

theorem In.field_le (h : τ.In F) (p : F.HasPackings) (l : k ≤ F) : τ.field k ≤ F := TripodRankType.field_le l fun _ _ r m s => (h.takes.shadow p r (l m) s).1

theorem Takes.range_field (h : Takes σ τ τ') (p : F.HasPackings) (l : k ≤ F) :
    (σ.restrict (h.left.field_le p l)).range = τ'.field (σ.restrict l).range := by
  refine le_antisymm ?_ (field_le (fun _ _ _ ⟨X, m, e⟩ => ⟨X, le_field m, e⟩) ?_)
  · rintro _ _ _ ⟨X, m, rfl⟩
    refine (field_le (M := into σ (τ'.field (σ.restrict l).range)) (fun _ _ X m => ⟨l m, le_field ⟨X, m, rfl⟩⟩) (fun _ _ r m s => ?_) m).2
    obtain ⟨f, e⟩ := h.shadow p r (l m) s
    exact into_apply.2 ⟨f, e ▸ shadow_mem (k := (σ.restrict l).range) (r.map σ) ⟨_, m, rfl⟩ s⟩
  · rintro ι _ r ⟨K, m, (e : σ K = _)⟩ s
    exact ⟨_, shadow_mem ⟨r.p, K, r.S, r.countable⟩ m s, (h.shadow p ⟨r.p, K, r.S, r.countable⟩ (l m) s).2.trans (by simp only [InvariantExpression.map, e])⟩

theorem Takes.agree (h : Takes σ τ τ') (h' : Takes σ' τ τ') (p : F.HasPackings) (l : k ≤ agree σ σ') : τ.field k ≤ agree σ σ' :=
  field_le l fun _ _ r m s =>
    have ⟨⟨m, _⟩, e⟩ := agree_apply.1 (l m)
    have a := h.shadow p r m s
    agree_apply.2 ⟨⟨a.1, a.1⟩, by rw [a.2, (h'.shadow p r m s).2, InvariantExpression.map, e]⟩

end GaussianFoundations.Moduli.TripodRankType
