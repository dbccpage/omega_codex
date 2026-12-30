import Gln.GaussianModel.Foundations.Lines.PolynomialModel.Expansion
import Gln.GaussianModel.Foundations.Lines.PolynomialModel.Field
import Gln.GaussianModel.Foundations.Lines.PolynomialModel.Coordinates
import Gln.GaussianModel.Foundations.Lines.Space.Main

noncomputable section
namespace GaussianFoundations.Lines.Example
open Lin.Sub Filter Topology Module
open scoped Nat
variable {K I V ι κ : Type} {C : ℕ → Type} [Field K] [AddCommGroup V] [Module K V] [Finite ι] [Finite κ]

variable (K I V C) in
structure Chart where
  window (n) : Window (Fin n !) (C n)
  vec (n) : I × C n → V
  indep (n) : LinearIndependent K (vec n)
  box : ℕ → Finset I
  exists_box (F) : ∃ w, F ⊆ box w

namespace Chart
variable (Γ : Chart K I V C)

def cube (n w : ℕ) : Submodule K V := .span K (Γ.vec n '' {p | p.1 ∈ Γ.box w})

theorem cube_eq (n w) : Γ.cube n w = .span K (.range fun p : Γ.box w × C n => Γ.vec n (p.1, p.2)) := by
  rw [cube]; congr 1; ext; simp

theorem excess_eq (X Y : Ind (field K) I) : X.excess Y = ⨆ w, .ofReal (exc (X.on (Γ.box w)) (Y.on (Γ.box w))) := by
  refine le_antisymm (iSup_mono' fun F => (Γ.exists_box F).imp fun w l => ENNReal.ofReal_le_ofReal ?_) (iSup_le fun _ => Ind.ofReal_excess_part_le_excess ..)
  have e (X : Ind (field K) I) : X.on F = _ := X.part_comp (Subtype.val : Γ.box w → I) fun i : F => ⟨i, l i.2⟩
  rw [e X, e Y]; exact excess_comap_le₄ ..

theorem le_of_box {X Y : Ind (field K) I} (h : ∀ w, X.on (Γ.box w) ≤ Y.on (Γ.box w)) : X ≤ Y :=
  Ind.isExcess.eq_zero.1 (by simp [Γ.excess_eq, excess_eq_zero₂.2 (h _)])

variable [∀ n, Fintype (C n)]

instance (n w) : FiniteDimensional K (Γ.cube n w) := by rw [cube_eq]; exact .span_of_finite _ (Set.finite_range _)

def stage (n) (U : Submodule K V) (f : ι → I) : (lin K (Fin n !)).Sub ι :=
  letI := Fintype.ofFinite ι; (Γ.window n).sub (U.comap (Fintype.linearCombination K fun p => Γ.vec n (f p.1, p.2)))

theorem stage_eq [Fintype ι] (n U) (f : ι → I) :
    Γ.stage n U f = (Γ.window n).sub (U.comap (Fintype.linearCombination K fun p => Γ.vec n (f p.1, p.2))) := by
  rw [stage]; congr!

theorem stage_comp (n U) (f : κ → I) (g : ι → κ) : Γ.stage n U (f ∘ g) = (Γ.stage n U f).comap (.push g) := by
  classical
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  ext x; rw [Lin.Sub.mem_comap]; simp only [stage_eq, Window.mem_sub, Submodule.mem_comap, Fintype.linearCombination_apply]
  refine forall_congr' fun ω => iff_of_eq (congrArg (· ∈ U) ?_)
  simp only [Fintype.sum_prod_type_right, Mat.push_app, Finset.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_fiberwise Finset.univ g]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i h => by simp [(Finset.mem_filter.1 h).2]

theorem exists_up (U : ℕ → Submodule K V) :
    ∃ X : Ind (field K) I, ∀ {ι : Type} [Finite ι] (f : ι → I), X.part f = (Λ K).lim fun n => Γ.stage n (U n) f :=
  Ind.exists_parts _ (by simp [stage_comp])

def up (U : ℕ → Submodule K V) : Ind (field K) I := (Γ.exists_up U).choose

variable {U U' U'' : ℕ → Submodule K V}

theorem part_up (f : ι → I) : (Γ.up U).part f = (Λ K).lim fun n => Γ.stage n (U n) f := (Γ.exists_up U).choose_spec f

theorem up_inf : Γ.up (fun n => U n ⊓ U' n) = Γ.up U ⊓ Γ.up U' := Ind.ext_on fun F => by
  have (n : ℕ) : Γ.stage n (U n ⊓ U' n) (Subtype.val : F → I) = Γ.stage n (U n) Subtype.val ⊓ Γ.stage n (U' n) Subtype.val := by
    ext; simp only [mem_inf, stage, Window.mem_sub]; exact forall_and
  simp [Ind.on, part_up, this]

@[simp] theorem up_top : Γ.up (fun _ => ⊤) = ⊤ := Ind.ext_on fun F => by
  have (n : ℕ) : Γ.stage n ⊤ (Subtype.val : F → I) = ⊤ := top_unique fun _ _ => (Window.mem_sub _).2 fun _ => trivial
  simp [Ind.on, part_up, this]

theorem up_mono (h : ∀ n, U n ≤ U' n) : Γ.up U ≤ Γ.up U' := by rw [← inf_eq_left, ← up_inf]; simp only [inf_eq_left.2 (h _)]

variable (U) in
theorem tendsto_rk (w) : Tendsto (fun n => (finrank K ↥(U n ⊓ Γ.cube n w) / Nat.card (C n) : ℝ)) 𝒰 (𝓝 (rk ((Γ.up U).on (Γ.box w)))) := by
  rw [Ind.on, part_up]; refine ((Λ K).tendsto_rk _).congr fun n => ?_
  have i : LinearIndependent K fun p : Γ.box w × C n => Γ.vec n (p.1, p.2) :=
    (Γ.indep n).comp _ (Subtype.val_injective.prodMap Function.injective_id)
  rw [stage_eq, Window.rk_sub, (Submodule.equivMapOfInjective _ i.fintypeLinearCombination_injective _).finrank_eq, Submodule.map_comap_eq,
    Fintype.range_linearCombination, inf_comm, cube_eq]

theorem on_le_sup {w} (h : ∀ n, U n ⊓ Γ.cube n w ≤ U' n ⊓ Γ.cube n w ⊔ U'' n ⊓ Γ.cube n w) :
    (Γ.up U).on (Γ.box w) ≤ (Γ.up U').on _ ⊔ (Γ.up U'').on _ := by
  let Φ U := (Γ.up U).on (Γ.box w)
  have mono {U U' : ℕ → Submodule K V} (h : ∀ n, U n ≤ U' n) : Φ U ≤ Φ U' := Ind.part_mono (Γ.up_mono h) _
  have t {U : ℕ → Submodule K V} (l : ∀ n, U n ≤ Γ.cube n w) : Tendsto (fun n => (finrank K (U n) / Nat.card (C n) : ℝ)) 𝒰 (𝓝 (rk (Φ U))) :=
    (Γ.tendsto_rk U w).congr fun n => by rw [inf_eq_left.2 (l n)]
  have sup {U U' : ℕ → Submodule K V} (l : ∀ n, U n ≤ Γ.cube n w) (l' : ∀ n, U' n ≤ Γ.cube n w) : Φ U ⊔ Φ U' = Φ fun n => U n ⊔ U' n := by
    refine eq_of_le_of_rk_le (sup_le (mono fun _ => le_sup_left) (mono fun _ => le_sup_right)) ?_
    have e := tendsto_nhds_unique ((t l).add (t l')) (((t fun n => sup_le (l n) (l' n)).add
      (t fun n => (inf_le_left (b := U' n)).trans (l n))).congr fun n => by
        have := Submodule.finiteDimensional_of_le (l n); have := Submodule.finiteDimensional_of_le (l' n)
        simp only [← add_div, ← Nat.cast_add, Submodule.finrank_sup_add_finrank_inf_eq])
    rw [show Φ (fun n => U n ⊓ U' n) = Φ U ⊓ Φ U' by simp [Φ, Ind.on, up_inf]] at e
    linarith [rk_sup_add_inf (Φ U) (Φ U')]
  have e : Φ (fun n => U n ⊓ Γ.cube n w) = Φ U :=
    eq_of_le_of_rk_le (mono fun _ => inf_le_left) (tendsto_nhds_unique (Γ.tendsto_rk U w) (t fun _ => inf_le_right)).le
  exact e.ge.trans <| (mono h).trans <| (sup (fun _ => inf_le_right) fun _ => inf_le_right).ge.trans <|
    sup_le_sup (mono fun _ => inf_le_left) (mono fun _ => inf_le_left)

theorem up_le_sup (h : ∀ n w, U n ⊓ Γ.cube n w ≤ U' n ⊓ Γ.cube n w ⊔ U'' n ⊓ Γ.cube n w) : Γ.up U ≤ Γ.up U' ⊔ Γ.up U'' :=
  Γ.le_of_box fun w => (Γ.on_le_sup (h · w)).trans (sup_le (Ind.part_mono le_sup_left _) (Ind.part_mono le_sup_right _))

theorem up_union {α : Type} {e : Basis α K V} {B : ℕ → ℕ → Set α} (h : ∀ n w, Γ.cube n w = sp e (B n w)) (S T : ℕ → Set α) :
    Γ.up (fun n => sp e (S n ∪ T n)) = Γ.up (fun n => sp e (S n)) ⊔ Γ.up fun n => sp e (T n) :=
  le_antisymm (Γ.up_le_sup fun n w => by simp only [h, ← sp_inter_eq_inf, ← basisSpan_union, Set.union_inter_distrib_right, le_refl])
    (sup_le (Γ.up_mono fun _ => basisSpan_mono _ (by simp)) (Γ.up_mono fun _ => basisSpan_mono _ (by simp)))

theorem of_up {w} (h : ∀ n, U n ≤ Γ.cube n w) : .of Subtype.val ((Γ.up U).on (Γ.box w)) = Γ.up U := by
  refine Ind.isExcess.eq_of_rank_le (Ind.of_le_iff.2 le_rfl) ?_ (by simp [Ind.excess_of])
  rw [Ind.excess_of, Γ.excess_eq]; simp only [Ind.on, Ind.part_bot Subtype.val_injective, excess_bot₂]
  refine iSup_le fun v => ENNReal.ofReal_le_ofReal (le_of_tendsto_of_tendsto' (Γ.tendsto_rk U v) (Γ.tendsto_rk U w) fun n => ?_)
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Submodule.finrank_mono (inf_le_left.trans (le_inf le_rfl (h n))))) (by positivity)

theorem rank_up {w r} (h : ∀ n, U n ≤ Γ.cube n w) (t : Tendsto (fun n => (finrank K (U n) / Nat.card (C n) : ℝ)) 𝒰 (𝓝 r)) :
    (Γ.up U).excess ⊥ = .ofReal r := by
  rw [← Γ.of_up h, Ind.excess_of, Ind.part_bot Subtype.val_injective, excess_bot₂,
    tendsto_nhds_unique t ((Γ.tendsto_rk U w).congr fun n => by rw [inf_eq_left.2 (h n)])]

end Chart
end GaussianFoundations.Lines.Example
