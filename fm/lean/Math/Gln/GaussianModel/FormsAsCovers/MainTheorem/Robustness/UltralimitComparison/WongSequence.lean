import Gln.GaussianModel.QuaternionForms.Length.GaugeConstruction

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open QuaternionForms Submodule Finset
open scoped ENNReal NNReal
variable {Λ ι H U μ μ' : Type} [Ring Λ] [Fintype ι] [AddCommGroup H] [AddCommGroup U] [Module Λ U] {S : ι → Type} [∀ t, AddCommGroup (S t)] [∀ t, Module Λ (S t)]
  [Fintype μ] [Fintype μ'] (G : Gauge Λ) (f : ∀ t, H →+ S t →ₗ[Λ] U) {d e e' : ℝ≥0∞} {C C' : ι → Submodule Λ U}

def rowMap (r : μ → H) (t : ι) : (μ → S t) →ₗ[Λ] U := ∑ i, f t (r i) ∘ₗ .proj i

def kernel (X : μ → μ → H) (t : ι) : Submodule Λ (μ → S t) := ⨅ i, (rowMap f (X i) t).ker

omit [Fintype ι] in
@[simp] theorem rowMap_apply (r : μ → H) (t v) : rowMap f r t v = ∑ i, f t (r i) (v i) := by simp [rowMap]

def Reached (d : ℝ≥0∞) (C : ι → Submodule Λ U) (e : ℝ≥0∞) : Prop := ∃ (μ : Type) (_ : Fintype μ) (X : μ → μ → H) (r : μ → H),
  ∑ t, G (kernel f X t) ⊥ ≤ Fintype.card μ * d + e ∧ ∀ t, C t ≤ (kernel f X t).map (rowMap f r t)

variable {G f}

theorem len_le_add {M M' M'' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] [AddCommGroup M''] [Module Λ M''] {X : Submodule Λ M}
    {A : Submodule Λ M'} {B : Submodule Λ M''} (p : M →ₗ[Λ] M') (q : M →ₗ[Λ] M'') (a : ∀ x ∈ X, p x ∈ A) (b : ∀ x ∈ X, p x = 0 → q x ∈ B ∧ (q x = 0 → x = 0)) :
    G X ⊥ ≤ G A ⊥ + G B ⊥ := by
  rw [← G.map_add_ker p X, ← G.map_add_ker q (X ⊓ _), G.eq_zero (X := X ⊓ p.ker ⊓ q.ker) (Y := ⊥) fun x m => (b x m.1.1 m.1.2).2 m.2, add_zero]
  exact add_le_add (G.mono_left (map_le_iff_le_comap.2 a)) (G.mono_left (map_le_iff_le_comap.2 fun x m => (b x m.1 m.2).1))

namespace Reached
theorem bot : Reached G f d ⊥ e := ⟨Empty, inferInstance, 0, 0, by simp [Subsingleton.elim (kernel f (0 : Empty → Empty → H) _) ⊥], by simp⟩

theorem mono (l : C' ≤ C) (k : e ≤ e') : Reached G f d C e → Reached G f d C' e' | ⟨μ, i, X, r, a, b⟩ => ⟨μ, i, X, r, a.trans (add_le_add le_rfl k), fun t => (l t).trans (b t)⟩

theorem sup : Reached G f d C e → Reached G f d C' e' → Reached G f d (C ⊔ C') (e + e')
  | ⟨μ, _, X, r, a, b⟩, ⟨μ', _, X', r', a', b'⟩ => by
    refine ⟨μ ⊕ μ', inferInstance, Sum.elim (fun i => Sum.elim (X i) 0) fun i => Sum.elim 0 (X' i), Sum.elim r r', ?_, fun t => sup_le ((b t).trans ?_) ((b' t).trans ?_)⟩
    · refine le_trans (b := ∑ t, (G (kernel f X t) ⊥ + G (kernel f X' t) ⊥)) (sum_le_sum fun t _ => ?_) (by grw [sum_add_distrib, a, a']; simp [add_mul, add_add_add_comm])
      refine len_le_add (.funLeft _ _ .inl) (.funLeft _ _ .inr) ?_ ?_ <;> simp +contextual [kernel, funext_iff]
    · rintro _ ⟨v, m, rfl⟩; exact ⟨Sum.elim v 0, by simpa [kernel] using m, by simp⟩
    · rintro _ ⟨v, m, rfl⟩; exact ⟨Sum.elim 0 v, by simpa [kernel] using m, by simp⟩

theorem finsetSup {α : Type} (s : Finset α) {C : α → ι → Submodule Λ U} (h : ∀ a, Reached G f d (C a) e) : Reached G f d (s.sup C) (#s * e) := by
  induction s using Finset.cons_induction with
  | empty => exact .bot
  | cons a s _ k => rw [sup_cons, card_cons]; exact ((h a).sup k).mono le_rfl (by simp [add_mul, add_comm])

theorem exists_step (M M' : H) : Reached G f d C e → ∃ (μ : Type) (_ : Fintype μ) (X : μ → μ → H) (r : μ → H),
    ∑ t, G (kernel f X t) ⊥ + ∑ t, G (C t) (f t M).range + d ≤ Fintype.card μ * d + e + ∑ t, G (f t M).ker ⊥ ∧
      ∀ t, ((C t).comap (f t M)).map (f t M') ≤ (kernel f X t).map (rowMap f r t)
  | ⟨μ, _, X, r, a, b⟩ => by
    let Y (i j : Option μ) : H := i.elim (j.elim (-M) r) (j.elim 0 <| X ·)
    have mem (t v) : v ∈ kernel f Y t ↔ f t M (v none) = rowMap f r t (v ∘ some) ∧ v ∘ some ∈ kernel f X t := by simp [kernel, Option.forall, Y, neg_add_eq_zero]
    refine ⟨Option μ, inferInstance, Y, (·.elim M' 0), ?_, ?_⟩
    · have this (t) : G (kernel f Y t) ⊥ + G (C t) (f t M).range ≤ G (kernel f X t) ⊥ + G (f t M).ker ⊥ := by
        grw [len_le_add (A := kernel f X t ⊓ (f t M).range.comap (rowMap f r t)) (B := (f t M).ker) (.funLeft _ _ some) (.proj none)
          (fun v m => ⟨((mem t v).1 m).2, _, ((mem t v).1 m).1⟩) fun v m z => ⟨((mem t v).1 m).1.trans ((congrArg _ z).trans (map_zero _)),
            fun k => funext (Option.rec k (congrFun z))⟩, b t, G.map_left, ← G.self_inf (kernel f X t), add_right_comm, add_comm (G (_ ⊓ _) ⊥), G.add_of_le inf_le_left bot_le]
      grw [← sum_add_distrib, sum_le_sum fun t _ => this t, sum_add_distrib, a]
      exact le_of_eq (by simp; ring)
    · rintro t _ ⟨w, m, rfl⟩
      obtain ⟨v, m, e⟩ := b t m
      exact ⟨(·.elim w v), (mem ..).2 ⟨e.symm, m⟩, by simp⟩
end Reached

theorem exists_tight (fin : ∀ t, G (⊤ : Submodule Λ (S t)) ⊥ ≠ ∞)
    (flat : ∀ (μ : Type) [Fintype μ] [Nonempty μ] (X : μ → μ → H), ∃ M, ∀ t, Fintype.card μ * G (f t M).ker ⊥ ≤ G (kernel f X t) ⊥) (k : ℕ) {δ : ℝ≥0∞} (pos : 0 < δ) :
    ∃ (M : H) (C : ι → Submodule Λ U), (∀ t, G (C t) (f t M).range ≤ δ) ∧ ∀ (M' : Fin k → H) t t' (B : Set (Module.End Λ U)),
      (∀ β ∈ B, ∃ α : S t → S t', ∀ h v, f t' h (α v) = β (f t h v)) → G (⨆ β ∈ B, ⨆ i, (((C t).comap (f t M)).map (f t (M' i))).map β) (C t') ≤ δ := by
  let d := ⨅ M, ∑ t, G (f t M).ker ⊥
  have tot : ∑ t, G (⊤ : Submodule Λ (S t)) ⊥ ≠ ∞ := ENNReal.sum_ne_top.2 fun t _ => fin t
  have fd : d ≠ ∞ := ne_top_of_le_ne_top tot (iInf_le_of_le 0 (by simp))
  have best {e} (p : e ≠ 0) : ∃ M, ∑ t, G (f t M).ker ⊥ ≤ d + e := (iInf_lt_iff.1 (ENNReal.lt_add_right fd p)).imp fun _ => le_of_lt
  have step {C e e' M} (h : Reached G f d C e) (l : ∑ t, G (f t M).ker ⊥ ≤ d + e') (M') :
      ∑ t, G (C t) (f t M).range ≤ e + e' ∧ Reached G f d (fun t => ((C t).comap (f t M)).map (f t M')) (e + e') := by
    obtain ⟨μ, _, X, r, a, b⟩ := h.exists_step M M'
    replace a := a.trans (add_le_add le_rfl l)
    rw [add_comm d, ← add_assoc, ENNReal.add_le_add_iff_right fd, add_assoc] at a
    refine ⟨?_, μ, inferInstance, X, r, le_self_add.trans a, b⟩
    have : Fintype.card μ * d ≤ ∑ t, G (kernel f X t) ⊥ := by
      cases isEmpty_or_nonempty μ; · simp
      obtain ⟨M, l⟩ := flat μ X
      exact (mul_le_mul_right (iInf_le _ M) _).trans ((mul_sum ..).trans_le (sum_le_sum fun t _ => l t))
    exact (ENNReal.add_le_add_iff_left (by finiteness)).1 ((add_le_add this le_rfl).trans a)
  let size (e) := ⨆ C : {C // Reached G f d C e}, ∑ t, G (C.1 t) ⊥
  have le {C e} (h : Reached G f d C e) : ∑ t, G (C t) ⊥ ≤ size e := le_iSup_of_le ⟨C, h⟩ le_rfl
  let s := ⨅ e : {e : ℝ≥0∞ // 0 < e}, size e
  have fs : s ≠ ∞ := by
    obtain ⟨M, l⟩ := best one_ne_zero
    refine ne_top_of_le_ne_top (b := 1 + 1 + ∑ t, G (⊤ : Submodule Λ (S t)) ⊥) (by finiteness) (iInf_le_of_le ⟨1, one_pos⟩ (iSup_le fun C => ?_))
    grw [← (step C.2 l 0).1, ← sum_add_distrib]
    exact sum_le_sum fun t _ => (G.triangle _ (f t M).range _).trans (add_le_add le_rfl (le_self_add.trans (G.range_add_ker _).le))
  obtain ⟨η, p, two⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2) (by simp) pos.ne'
  have pη : (η : ℝ≥0∞) ≠ 0 := by simpa using p.ne'
  obtain ⟨e₀, near⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right fs pη)
  obtain ⟨e, p, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2 * k + 2) (by finiteness) (lt_min e₀.2 pos).ne'
  have pe : (0 : ℝ≥0∞) < e := by simpa
  obtain ⟨C, h, big⟩ : ∃ C, Reached G f d C e ∧ s ≤ ∑ t, G (C t) ⊥ + η := by
    by_cases z : s = 0; · exact ⟨⊥, .bot, by simp [z]⟩
    obtain ⟨C, l⟩ := lt_iSup_iff.1 ((ENNReal.sub_lt_self fs z pη).trans_le (iInf_le _ ⟨e, pe⟩))
    exact ⟨C, C.2, tsub_le_iff_right.1 l.le⟩
  obtain ⟨M, l⟩ := best pe.ne'
  refine ⟨M, C, fun t => ((single_le_sum (by simp) (mem_univ t)).trans (step h l 0).1).trans (le_trans (by grw [← le_add_self (a := (2 : ℝ≥0∞)), mul_two])
    (small.le.trans inf_le_right)), fun M' t t' B nat => ?_⟩
  obtain ⟨μ, _, X, r, a, b⟩ := (h.sup (.finsetSup univ fun i => (step h l (M' i)).2)).mono le_rfl (e' := e₀) <| le_trans (b := e * (2 * k + 1 : ℝ≥0∞))
    (le_of_eq (by simp; ring)) (le_trans (by gcongr; norm_num) (small.le.trans inf_le_left))
  let D (t) := (kernel f X t).map (rowMap f r t)
  refine le_trans (G.mono_left (X' := D t') (iSup₂_le fun β m => iSup_le fun i => le_trans (map_mono (p' := D t) ?_) ?_)) ?_
  · exact le_trans (le_sup_of_le_right (le_sup (f := fun i t => ((C t).comap (f t M)).map (f t (M' i))) (mem_univ i) t)) (b t)
  · obtain ⟨α, e⟩ := nat β m
    rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
    have e (r : μ → H) : rowMap f r t' (α ∘ v) = β (rowMap f r t v) := by simp [e]
    exact ⟨α ∘ v, (mem_iInf _).2 fun i => (e _).trans ((congrArg β ((mem_iInf _).1 m i)).trans (map_zero β)), e r⟩
  have key := (le (C := D) ⟨μ, inferInstance, X, r, a, fun _ => le_rfl⟩).trans near.le
  simp only [← fun t => G.add_of_le (le_sup_left.trans (b t) : C t ≤ D t) bot_le, sum_add_distrib] at key
  have fC := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨fs, ENNReal.coe_ne_top⟩) (le_add_self.trans key)
  refine (single_le_sum (f := fun t => G (D t) (C t)) (by simp) (mem_univ t')).trans ((ENNReal.add_le_add_iff_right fC).1 (key.trans ?_))
  refine (add_le_add big le_rfl).trans ?_
  grw [← two]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Robustness.Bridge
