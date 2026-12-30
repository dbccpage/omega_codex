import Gln.GaussianModel.AllRanks.Variety.StructureModule

noncomputable section
namespace FormsAsCovers.Tests.Sec
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal
open MulOpposite Submodule
variable (V : Type) [OpField V] (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module Vᵐᵒᵖ (M n)]

local notation "up" => UltraPower.mk (F := V) late

variable {V} in
theorem exists_idem {N : Type} [AddCommGroup N] [Module Vᵐᵒᵖ N] (x : N) (Y) {ε : ℝ} (p : 0 < ε) :
    ∃ e : V, op e • x ∈ Y ∧ ‖1 - e‖ ≤ (Rk (Vᵐᵒᵖ ∙ x) Y).toReal + ε := by
  have := (ENNReal.lt_ofReal_iff_toReal_lt (Rk_ne_top (fg_span_singleton (R := Vᵐᵒᵖ) x) Y)).2 (lt_add_of_pos_right _ p)
  nth_rw 1 [Rk_span] at this
  simp only [iInf_lt_iff, rkOf_field, ENNReal.ofReal_lt_ofReal_iff'] at this
  obtain ⟨a, m, l, -⟩ := this
  obtain ⟨w, reg⟩ := OpField.regular a
  exact ⟨a * w, by rw [op_mul, mul_smul]; exact Y.smul_mem _ m, by rw [rank_one_sub (by rw [← mul_assoc, reg]), rank_mul_quasi reg]; exact l.le⟩

def nulls : AddSubgroup (∀ n, M n) := .ofSub {x | Tendsto (fun n => Rk (Vᵐᵒᵖ ∙ x n) ⊥) late (𝓝 0)} ⟨0, by simp⟩ fun x h y k =>
  tendsto_nhds_bot_mono' (by simpa using Tendsto.add h k) fun n => (Rk.mono_left ((span_singleton_le_iff_mem ..).2
    (add_mem_sup (mem_span_singleton_self (x n)) (neg_mem (mem_span_singleton_self (y n)))))).trans (Rk.sup_le_add ..)

def ModuleUltraproduct : Type := (∀ n, M n) ⧸ nulls V M

instance : AddCommGroup (ModuleUltraproduct V M) := inferInstanceAs (AddCommGroup (_ ⧸ _))

namespace ModuleUltraproduct
variable {M}

def mk : (∀ n, M n) →+ ModuleUltraproduct V M := QuotientAddGroup.mk' _

theorem mk_surjective : Function.Surjective (mk V (M := M)) := QuotientAddGroup.mk'_surjective _

variable {V} {x y : ∀ n, M n} {a : ℕ → V} {X Y : ∀ n, Submodule Vᵐᵒᵖ (M n)}

theorem mk_eq_zero : mk V x = 0 ↔ Tendsto (fun n => Rk (Vᵐᵒᵖ ∙ x n) ⊥) late (𝓝 0) := QuotientAddGroup.eq_zero_iff _

def map (f : ∀ n, M n →+ M n) (h : ∀ n v, Rk (Vᵐᵒᵖ ∙ f n v) ⊥ ≤ Rk (Vᵐᵒᵖ ∙ v) ⊥) : ModuleUltraproduct V M →+ ModuleUltraproduct V M :=
  QuotientAddGroup.map _ _ (.mk' (fun x n => f n (x n)) fun _ _ => funext fun _ => map_add ..) fun _ m => tendsto_nhds_bot_mono' m fun n => h n _

theorem mk_smul_congr {b} (e : up a = up b) : mk V (fun n => op (a n) • x n) = mk V fun n => op (b n) • x n := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]
  exact tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal ((UltraPower.mk_eq_mk late).1 e)) fun n => by simpa [sub_smul] using Rk_smul_le (a n - b n) (x n) ⊥

instance : SMul (UltraPower V late)ᵐᵒᵖ (ModuleUltraproduct V M) := ⟨fun a => map (fun n => DistribSMul.toAddMonoidHom _ (op ((UltraPower.mk_surjective late a.unop).choose n)))
  fun _ _ => Rk.mono_left (span_singleton_smul_le ..)⟩

theorem smul_mk : op (up a) • mk V x = mk V fun n => op (a n) • x n := mk_smul_congr (UltraPower.mk_surjective late _).choose_spec

theorem op_surj : Function.Surjective fun a => op (up a) := op_surjective.comp (UltraPower.mk_surjective late)

instance : Module (UltraPower V late)ᵐᵒᵖ (ModuleUltraproduct V M) := .ofMinimalAxioms (fun _ => (map ..).map_add)
  (op_surj.forall₂.2 fun a b => (mk_surjective V).forall.2 fun x => by
    rw [← op_add, ← map_add, smul_mk, smul_mk, smul_mk, ← map_add]; exact congrArg _ (funext fun _ => add_smul ..))
  (op_surj.forall₂.2 fun a b => (mk_surjective V).forall.2 fun x => by rw [← op_mul, ← map_mul, smul_mk, smul_mk, smul_mk]; simp [mul_smul])
  ((mk_surjective V).forall.2 fun x => by rw [← op_one, ← map_one up, smul_mk]; simp)

def lim (X : ∀ n, Submodule Vᵐᵒᵖ (M n)) : Submodule (UltraPower V late)ᵐᵒᵖ (ModuleUltraproduct V M) where
  carrier := {ξ | ∃ x, (∀ n, x n ∈ X n) ∧ mk V x = ξ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨x, m, e⟩ ⟨y, n, f⟩ => ⟨x + y, fun i => add_mem (m i) (n i), by simp [e, f]⟩
  smul_mem' := op_surj.forall.2 fun _ _ ⟨_, m, e⟩ => ⟨_, fun n => (X n).smul_mem _ (m n), e ▸ smul_mk.symm⟩

theorem exists_one (h : Tendsto (fun n => Rk (Vᵐᵒᵖ ∙ x n) (X n)) late (𝓝 0)) : ∃ a, up a = 1 ∧ ∀ n, op (a n) • x n ∈ X n := by
  choose a m l using fun n : ℕ => exists_idem (x n) (X n) (ε := 1 / (n + 1)) (by positivity)
  refine ⟨a, .trans ((UltraPower.mk_eq_mk late (x := 1)).2 (squeeze_zero (fun _ => norm_nonneg _) l ?_)).symm (map_one _), m⟩
  simpa using ((ENNReal.tendsto_toReal (by simp)).comp h).add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)

theorem mk_smul_one (e : up a = 1) : mk V (fun n => op (a n) • x n) = mk V x := by rw [← smul_mk, e, op_one, one_smul]

theorem mk_mem : mk V x ∈ lim X ↔ Tendsto (fun n => Rk (Vᵐᵒᵖ ∙ x n) (X n)) late (𝓝 0) := by
  refine ⟨fun ⟨y, m, e⟩ => tendsto_nhds_bot_mono' (mk_eq_zero (V := V) (x := x - y).1 (by simp [e])) fun n => ?_,
    fun h => let ⟨_, e, m⟩ := exists_one h; ⟨_, m, mk_smul_one e⟩⟩
  refine le_trans (Rk.mono_left ((span_singleton_le_iff_mem ..).2 ?_)) ((Rk.sup_self _ (X n)).trans_le (Rk.anti_right bot_le))
  simpa using add_mem_sup (mem_span_singleton_self (x n - y n)) (m n)

theorem lim_le (h : Tendsto (fun n => Rk (X n) (Y n)) late (𝓝 0)) : lim X ≤ lim Y := fun _ ⟨_, m, e⟩ =>
  e ▸ mk_mem.2 (tendsto_nhds_bot_mono' h fun n => Rk.mono_left ((span_singleton_le_iff_mem ..).2 (m n)))

theorem lim_mono (h : ∀ n, X n ≤ Y n) : lim X ≤ lim Y := fun _ ⟨x, m, e⟩ => ⟨x, fun n => h n (m n), e⟩

@[simp] theorem lim_bot : lim (V := V) (M := M) (fun _ => ⊥) = ⊥ := eq_bot_iff.2 fun _ ⟨x, m, e⟩ => by simp [← e, show x = 0 from funext m]

theorem exists_one_all {ι : Type} [Fintype ι] {x : ι → ∀ n, M n} {X : ι → ∀ n, Submodule Vᵐᵒᵖ (M n)} (h : ∀ i, mk V (x i) ∈ lim (X i)) :
    ∃ a, up a = 1 ∧ ∀ n i, op (a n) • x i n ∈ X i n := by
  refine (exists_one (V := V) (M := fun _ => Vᵐᵒᵖ) (x := 1) (X := fun n => ⨅ i, (X i n).comap (LinearMap.toSpanSingleton _ _ (x i n)))
    (tendsto_nhds_bot_mono' (by simpa using tendsto_finsetSum .univ fun i _ => mk_mem.1 (h i)) fun n => (Rk.iInf_le_sum ..).trans ?_)).imp (by simp +contextual)
  simp [← Rk.map_left, ← LinearMap.span_singleton_eq_range]

theorem lim_span_sup : lim (fun n => Vᵐᵒᵖ ∙ x n ⊔ Y n) = (UltraPower V late)ᵐᵒᵖ ∙ mk V x ⊔ lim Y := by
  refine le_antisymm ?_ (sup_le ((span_singleton_le_iff_mem ..).2 ⟨x, fun _ => mem_sup_left (mem_span_singleton_self _), rfl⟩) (lim_mono fun _ => le_sup_right))
  rintro _ ⟨z, m, rfl⟩
  simp only [Submodule.mem_sup, mem_span_singleton, exists_exists_eq_and] at m ⊢
  choose a y m e using m
  exact ⟨op (up fun n => (a n).unop), _, ⟨y, m, rfl⟩, by rw [smul_mk, ← map_add]; exact congrArg _ (funext e)⟩

theorem tendsto_Rk_span : Tendsto (fun n => Rk (Vᵐᵒᵖ ∙ x n) (Y n)) late (𝓝 (Rk ((UltraPower V late)ᵐᵒᵖ ∙ mk V x) (lim Y))) := by
  obtain ⟨c, -, t : Tendsto (fun n => Rk (Vᵐᵒᵖ ∙ x n) (Y n)) late (𝓝 c)⟩ := isCompact_univ.ultrafilter_le_nhds (late.map fun n => Rk (Vᵐᵒᵖ ∙ x n) (Y n)) (by simp)
  have fin : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_tendsto' t fun _ => Rk_span_le ..)
  convert t
  rw [Rk_span]
  refine le_antisymm ?_ (le_iInf₂ ((UltraPower.mk_surjective late).forall.2 fun a m => ?_))
  · choose a m l using fun n : ℕ => exists_idem (x n) (Y n) (ε := 1 / (n + 1)) (by positivity)
    have := le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank late (1 - a))
      (((ENNReal.tendsto_toReal fin).comp t).add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)) l
    refine iInf₂_le_of_le (up a) ⟨_, m, smul_mk.symm⟩ (ENNReal.ofReal_le_of_le_toReal ?_)
    rw [map_sub, map_one, add_zero] at this
    simpa using (norm_sub_norm_le ..).trans this
  · obtain ⟨e, o, m⟩ := exists_one (mk_mem.1 (smul_mk (V := V) (M := M) ▸ m))
    have := ENNReal.tendsto_ofReal ((UltraPower.tendsto_rank late (a * e)).const_sub 1)
    rw [map_mul, o, mul_one] at this
    exact le_of_tendsto_of_tendsto' t this fun n => (Rk_span ..).trans_le (iInf₂_le (a n * e n) (by simpa [mul_smul] using m n))

theorem tendsto_Rk (g : ∀ n, (X n).FG) {k : ℕ} (b : ∀ᶠ n in late, Rk (X n) ⊥ ≤ k) : (lim X).FG ∧ Tendsto (fun n => Rk (X n) (Y n)) late (𝓝 (Rk (lim X) (lim Y))) := by
  classical
  have key {k} (s : Finset (Fin k)) (z : ∀ n, Fin k → M n) Y : (lim fun n => span _ (z n '' s) ⊔ Y n) = span _ ((fun i => mk V (z · i)) '' s) ⊔ lim Y ∧
      Tendsto (fun n => Rk (span _ (z n '' s)) (Y n)) late (𝓝 (Rk (span _ ((fun i => mk V (z · i)) '' s)) (lim Y))) := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s _ ih =>
      simp only [Finset.coe_insert, Set.image_insert_eq, span_insert, sup_assoc, lim_span_sup, ← ih.1, true_and]
      simp only [sup_comm (span _ {_}), Rk.sup_left, ← ih.1]
      exact ih.2.add tendsto_Rk_span
  have (n : ℕ) : ∃ z : Fin (k + 1) → M n, span Vᵐᵒᵖ (.range z) ≤ X n ∧ (Rk (X n) ⊥ ≤ k → Rk (X n) (span _ (.range z)) = 0) := by
    by_cases l : Rk (X n) ⊥ ≤ k
    · exact (exists_generators (g n) k.succ_pos (l.trans (by simp))).imp fun _ h => ⟨span_le.2 (Set.range_subset_iff.2 h.1), fun _ => by simpa using h.2⟩
    · exact ⟨0, by simp [l]⟩
  choose z le null using this
  have e : lim X = span _ (.range fun i => mk V (z · i)) :=
    (le_antisymm (lim_le (tendsto_const_nhds.congr' (b.mono fun n l => (null n l).symm))) (lim_mono le)).trans (by simpa using (key .univ z fun _ => ⊥).1)
  have t := (key .univ z Y).2
  simp only [Finset.coe_univ, Set.image_univ, ← e] at t
  exact ⟨e ▸ fg_span (Set.toFinite _), t.congr' (b.mono fun n l => (Rk.mono_left (le n)).antisymm ((Rk.triangle ..).trans (by rw [null n l, zero_add])))⟩

variable {A : ℕ → Type} [∀ n, Ring (A n)] [∀ n, Module (A n) (M n)] [∀ n, SMulCommClass (A n) Vᵐᵒᵖ (M n)]

instance : SMul (∀ n, A n) (ModuleUltraproduct V M) := ⟨fun s => map (fun n => DistribSMul.toAddMonoidHom _ (s n)) fun n v => by
  simpa [map_span] using Rk.map_le (DistribSMul.toLinearMap Vᵐᵒᵖ _ (s n)) (Vᵐᵒᵖ ∙ v) ⊥⟩

theorem act_mk (s : ∀ n, A n) : s • mk V x = mk V (s • x) := rfl

instance : Module (∀ n, A n) (ModuleUltraproduct V M) := (mk_surjective V).module _ _ fun _ _ => rfl

instance : SMulCommClass (∀ n, A n) (UltraPower V late)ᵐᵒᵖ (ModuleUltraproduct V M) := ⟨fun s => op_surj.forall.2 fun a => (mk_surjective V).forall.2 fun x => by
  rw [smul_mk, act_mk, act_mk, smul_mk]; exact congrArg _ (funext fun n => smul_comm (s n) _ (x n))⟩

end ModuleUltraproduct
end FormsAsCovers.Tests.Sec
