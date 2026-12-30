import Gln.Reciprocity.FontaineMazur.LinearSystem.Basic

noncomputable section

open Filter Topology MetricLattice ValuedModule Matrix

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {M N : System Λ} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

namespace Skolem

theorem onTuples_submatrix (e : ι ≃ μ) (f : κ ≃ ν) (t : Matrix κ ι ℚ) (x : μ → N.Carrier) :
    (t.submatrix f.symm e.symm).onTuples N.Carrier x ∘ f = t.onTuples N.Carrier (x ∘ e) := by
  ext k
  simp [onTuples_apply, ← e.sum_comp]

theorem reindex_infComap (e : ι ≃ μ) (f : κ ≃ ν) (A : N.Sub ι) (t : Matrix κ ι ℚ) (B : N.Sub κ) :
    (reindexSub e A).infComap (t.submatrix f.symm e.symm) (reindexSub f B) = reindexSub e (A.infComap t B) := by
  ext
  simp only [Sub.mem_infComap, mem_reindexSub, onTuples_submatrix]

theorem reindex_mono (e : ι ≃ μ) : Monotone (reindexSub (M := N.toRankModule) e) := .of_map_inf (reindexSub_inf e)

theorem reindex_mapSup (e : ι ≃ μ) (f : κ ≃ ν) (A : N.Sub ι) (t : Matrix κ ι ℚ) (B : N.Sub κ) :
    (reindexSub e A).mapSup (t.submatrix f.symm e.symm) (reindexSub f B) = reindexSub f (A.mapSup t B) := by
  refine eq_of_le_of_val_le (Sub.mapSup_le_iff.2 ⟨Sub.mem_hom.2 fun x hx => ?_,
    reindex_mono f (Sub.right_le_mapSup _ _ _)⟩) ?_
  · rw [mem_reindexSub] at hx ⊢
    rw [onTuples_submatrix]
    exact Sub.mem_hom.1 (Sub.mem_hom_mapSup A t B) _ hx
  · have := val_mapSup_add_val_infComap (reindexSub e A) (t.submatrix f.symm e.symm) (reindexSub f B)
    simp only [reindex_infComap, val_reindexSub] at this ⊢
    linarith [val_mapSup_add_val_infComap A t B]

theorem isometry_reindex (e : ι ≃ μ) : Isometry (reindexSub (M := N.toRankModule) e) := .of_dist_eq fun _ _ => by
  simp only [MetricLattice.dist_eq, ← reindexSub_sup, ← reindexSub_inf, val_reindexSub]

variable (N) in
def Exceeds (δ : ι → Λ) (a h : ℝ) (T' T U : N.Sub ι) : Prop :=
  N.FinDeg T' ∧ N.FinDeg U ∧ T' ≤ U ∧ U ≤ T ∧ h < N.deg δ U - N.deg δ T' - a * (val U - val T')

theorem Exceeds.reindex {δ : ι → Λ} {a h T' T U} (H : Exceeds N δ a h T' T U) (e : ι ≃ μ) :
    Exceeds N (δ ∘ e.symm) a h (reindexSub e T') (reindexSub e T) (reindexSub e U) := by
  obtain ⟨hT', hU, ge, le, lt⟩ := H
  refine ⟨hT'.reindex e, hU.reindex e, reindex_mono e ge, reindex_mono e le, ?_⟩
  simpa [deg_reindexSub _ _ hT', deg_reindexSub _ _ hU, Function.comp_assoc] using lt

inductive Term (Λ : DepthSpace) (B : ℕ → Type) : ℕ → Type
  | bot {n} : Term Λ B n
  | top {n} : Term Λ B n
  | base {n} (b : B n) : Term Λ B n
  | mapSup {m n} (x : Term Λ B m) (t : Matrix (Fin n) (Fin m) ℚ) (y : Term Λ B n) : Term Λ B n
  | infComap {m n} (x : Term Λ B m) (t : Matrix (Fin n) (Fin m) ℚ) (y : Term Λ B n) : Term Λ B m
  | act {n} (g : Move) (x : Term Λ B n) : Term Λ B n
  | lim {n} (u : ℕ → Term Λ B n) : Term Λ B n
  | witness {n} (δ : Fin n → Λ) (a h : ℝ) (x y : Term Λ B n) : Term Λ B n

variable {B : ℕ → Type} (b : ∀ n, B n → N.Sub (Fin n))

def eval : ∀ {n}, Term Λ B n → N.Sub (Fin n)
  | _, .bot => ⊥
  | _, .top => ⊤
  | _, .base x => b _ x
  | _, .mapSup x t y => (eval x).mapSup t (eval y)
  | _, .infComap x t y => (eval x).infComap t (eval y)
  | _, .act g x => (N.act g).app (eval x)
  | _, .lim u => limUnder atTop fun k => eval (u k)
  | _, .witness δ a h x y => Classical.epsilon (Exceeds N δ a h (eval x) (eval y))

def IsTermValue (S : N.Sub ι) : Prop := reindexSub (Fintype.equivFin ι) S ∈ Set.range (eval b)

def subsystem : N.Subsystem where
  Mem S := N.FinDeg S ∧ IsTermValue b S
  finDeg h := h.1
  closed := by
    refine ⟨fun ι _ => ⟨.bot, .bot, by simp [eval, reindexSub_eq_map]⟩, ?_, ?_⟩ <;>
      rintro ι κ _ _ S ⟨hS, x, hx⟩ t T ⟨hT, y, hy⟩
    · exact ⟨hS.mapSup t hT, .mapSup x (t.submatrix (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm) y,
        by rw [eval, hx, hy, reindex_mapSup]⟩
    · exact ⟨hS.infComap t hT, .infComap x (t.submatrix (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm) y,
        by rw [eval, hx, hy, reindex_infComap]⟩
  top := ⟨.top, .top, (Sub.comap_top _).symm⟩
  act m _ := fun ⟨hS, x, hx⟩ => ⟨hS.act m, .act m x, by rw [eval, hx, app_reindexSub]⟩

theorem isClosed_setOf_named : IsClosed {S : N.Sub ι | IsTermValue b S} := by
  refine IsClosed.preimage (t := Set.range (eval b)) (isometry_reindex _).continuous
    (IsSeqClosed.isClosed fun u S mem lim => ?_)
  choose x hx using mem
  exact ⟨.lim x, by simpa only [eval, hx] using lim.limUnder_eq⟩

theorem isSmall : (N.restrict (subsystem b)).IsSmall := fun ι _ =>
  small_of_injective (β := Set.range (eval b (n := Fintype.card ι)))
    (f := fun S => ⟨reindexSub (M := N.toRankModule) (Fintype.equivFin ι) S.1, S.2.2⟩)
    fun _ _ h => Subtype.ext ((isometry_reindex (N := N) _).injective congr($h.1))

theorem excessLE {δ : ι → Λ} {T' T : N.Sub ι} {a h} (H : (N.restrict (subsystem b)).ExcessLE δ T' T a h) :
    N.ExcessLE δ T' T a h := by
  obtain ⟨⟨hT', x, hx⟩, ⟨hT, y, hy⟩, le, bound⟩ := H
  refine ⟨hT', hT, le, fun U hU ge le => not_lt.1 fun lt => ?_⟩
  have : Exceeds N (δ ∘ (Fintype.equivFin ι).symm) a h (eval b x) (eval b y)
      (eval b (.witness (δ ∘ (Fintype.equivFin ι).symm) a h x y)) :=
    Classical.epsilon_spec ⟨_, hx ▸ hy ▸ Exceeds.reindex ⟨hT', hU, ge, le, lt⟩ (Fintype.equivFin ι)⟩
  have := this.reindex (Fintype.equivFin ι).symm
  simp only [hx, hy, reindexSub_symm, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id] at this
  obtain ⟨-, hV, ge, le, lt⟩ := this
  exact (bound ⟨hV, _, (reindexSub_symm (Fintype.equivFin ι).symm _).symm⟩ ge le).not_gt lt

theorem isPerfect (h : N.IsPerfect) : (N.restrict (subsystem b)).IsPerfect where
  isNeutral := h.isNeutral
  independent hZ _ _ _ hT := h.independent hZ.1 hT.1
  degMultiplies γ _ hZ _ _ δ _ _ hT' hT le := h.degMultiplies γ hZ.1 δ hT'.1 hT.1 le
  isComplete ι _ c := by
    convert (h.isComplete ι c).inter (isClosed_setOf_named b) using 1
    exact Set.ext fun _ => and_right_comm
  excessLE hT hS :=
    have H := h.excessLE (excessLE b hT) (excessLE b hS)
    ⟨(hT.1.left.inf hS.2.right).sup (hT.2.left.inf hS.1.right), hT.2.left.inf hS.2.right, H.le,
      fun _ hU => H.bound hU.1⟩

end Skolem

theorem exists_isSmall (small : M.IsSmall) (φ : M.Map N) (perfect : N.IsPerfect) (const : N.HasConstants) :
    ∃ P : System Λ, P.IsSmall ∧ P.IsPerfect ∧ P.HasConstants ∧ Nonempty (M.Map P) := by
  choose c hc using const
  have (n : ℕ) := small (Fin n)
  let b (n : ℕ) : Shrink.{0} {S : M.Sub (Fin n) // M.FinDeg S} ⊕
      (Unit ≃ Fin n) × (Σ k : {k : ℕ // 0 < k}, Submodule ℚ (Fin k.1 → ℚ)) → N.Sub (Fin n) :=
    Sum.elim (fun S => φ.app ((equivShrink _).symm S).1) fun p => reindexSub p.1 (c p.2.1.1 p.2.1.2 p.2.2)
  refine ⟨N.restrict (Skolem.subsystem b), Skolem.isSmall b, Skolem.isPerfect b perfect,
    fun k pos => ⟨c k pos, fun V => ?_⟩, ⟨φ.toHom, φ.app_act, fun {ι} _ S hS => ?_, φ.le_deg, φ.deg_sub⟩⟩
  · obtain ⟨eq, fin, le⟩ := hc k pos V
    exact ⟨eq, ⟨fin, .base (.inr (Fintype.equivFin Unit, ⟨⟨k, pos⟩, V⟩)), rfl⟩, le⟩
  · refine ⟨φ.finDeg hS, .base (.inl (equivShrink _ ⟨_, hS.reindex (Fintype.equivFin ι)⟩)), ?_⟩
    simp only [Skolem.eval, b, Sum.elim_inl, Equiv.symm_apply_apply, app_reindexSub]

end FontaineMazurTheory.System
