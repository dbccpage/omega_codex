import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.Projection
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace AutomorphicCohomology
namespace PeriodicTotalDifferential
variable {S F ι : Type} [CommRing S] [AddCommGroup F] [Module S F]
def nm (w : S) (M : ℕ) : S := ∑ i ∈ Finset.range M, w ^ i
def opS (w : S) (M r : ℕ) : S := if Even r then w - 1 else nm w M
def sgn (T : List ι) (b : ι → ℕ) (v : F) : F := if Even (T.map b).sum then v else -v
def sL (w : ι → S) (M : ℕ) (l : ι) (T : List ι) (x : (ι → ℕ) → F) (b : ι → ℕ) : F :=
  if b l = 0 then 0 else sgn T b (opS (w l) M (b l - 1) • x (Function.update b l (b l - 1)))
def dL (w : ι → S) (M : ℕ) : List ι → ((ι → ℕ) → F) → (ι → ℕ) → F
  | [], _ => 0
  | l :: T, x => dL w M T x + sL w M l T x

theorem totalDifferential_nil (w : ι → S) (M : ℕ) (x : (ι → ℕ) → F) : dL w M [] x = 0 := rfl
theorem totalDifferential_cons (w : ι → S) (M : ℕ) (l : ι) (T : List ι) (x : (ι → ℕ) → F) :
    dL w M (l :: T) x = dL w M T x + sL w M l T x := rfl
theorem sgn_neg (T : List ι) (b : ι → ℕ) (v : F) : sgn T b (-v) = -sgn T b v := by
  unfold sgn; split_ifs <;> rfl
theorem sgn_add (T : List ι) (b : ι → ℕ) (v v' : F) : sgn T b (v + v') = sgn T b v + sgn T b v' := by
  unfold sgn; split_ifs <;> abel
theorem sgn_sgn (T : List ι) (b : ι → ℕ) (v : F) : sgn T b (sgn T b v) = v := by
  unfold sgn; split_ifs <;> simp
theorem map_totalDifferential {F' : Type} [AddCommGroup F'] [Module S F'] (w : ι → S) (M : ℕ) (e : F →+ F')
    (he : ∀ l r v, e (opS (w l) M r • v) = opS (w l) M r • e v) :
    ∀ (T : List ι) (x : (ι → ℕ) → F) b, e (dL w M T x b) = dL w M T (fun c => e (x c)) b
  | [], x, b => by simp [dL]
  | l :: T, x, b => by
    rw [totalDifferential_cons, totalDifferential_cons, Pi.add_apply, Pi.add_apply, map_add, map_totalDifferential w M e he T x b]
    congr 1
    unfold sL sgn
    split_ifs <;> simp [he]

variable (w : ι → S) (M : ℕ)
theorem sL_add (l : ι) (T : List ι) (x y : (ι → ℕ) → F) : sL w M l T (x + y) = sL w M l T x + sL w M l T y := by
  funext b; simp only [sL, Pi.add_apply, smul_add, sgn_add]; split_ifs <;> simp
theorem differential_linear : ∀ (T : List ι) (x y : (ι → ℕ) → F), dL w M T (x + y) = dL w M T x + dL w M T y
  | [], x, y => by simp [dL]
  | l :: T, x, y => by rw [totalDifferential_cons, totalDifferential_cons, totalDifferential_cons, differential_linear T, sL_add]; abel
theorem sgn_smul (T : List ι) (b : ι → ℕ) (c : S) (v : F) : sgn T b (c • v) = c • sgn T b v := by
  unfold sgn; split_ifs <;> simp
theorem sgn_update_of_not_mem {T : List ι} {l : ι} (h : l ∉ T) (b : ι → ℕ) (s : ℕ) (v : F) :
    sgn T (Function.update b l s) v = sgn T b v := by
  unfold sgn
  rw [List.map_congr_left (fun i hi => Function.update_of_ne (fun (e : i = l) => h (by rw [← e]; exact hi)) _ _)]
theorem sum_map_update_of_mem : ∀ {T : List ι}, T.Nodup → ∀ {l : ι}, l ∈ T → ∀ (b : ι → ℕ), b l ≠ 0 →
    (T.map (Function.update b l (b l - 1))).sum + 1 = (T.map b).sum
  | [], _, l, h, _, _ => absurd h (by simp)
  | i :: T, hT, l, h, b, hb => by
    rw [List.nodup_cons] at hT
    simp only [List.map_cons, List.sum_cons]
    by_cases e : i = l
    · subst e
      rw [Function.update_self, List.map_congr_left (fun j hj => Function.update_of_ne (fun (e : j = i) => hT.1 (by rw [← e]; exact hj)) _ _)]
      have h1 : (fun j => b j) = b := rfl
      rw [h1]; omega
    · have hl : l ∈ T := by simpa [e, eq_comm] using h
      rw [Function.update_of_ne e, ← sum_map_update_of_mem hT.2 hl b hb]; ring
theorem sgn_update_sub_one_of_mem {T : List ι} (hT : T.Nodup) {l : ι} (h : l ∈ T) (b : ι → ℕ) (hb : b l ≠ 0) (v : F) :
    sgn T (Function.update b l (b l - 1)) v = -sgn T b v := by
  have e := sum_map_update_of_mem hT h b hb
  unfold sgn
  rw [← e]
  by_cases h2 : Even (T.map (Function.update b l (b l - 1))).sum
  · have : ¬ Even ((T.map (Function.update b l (b l - 1))).sum + 1) := by rw [Nat.even_add_one]; exact not_not.2 h2
    simp [h2, this]
  · have : Even ((T.map (Function.update b l (b l - 1))).sum + 1) := by rw [Nat.even_add_one]; exact h2
    simp [h2, this]

theorem sgn_zero (T : List ι) (b : ι → ℕ) : sgn T b (0 : F) = 0 := by unfold sgn; split_ifs <;> simp
theorem sgn_comm (T T' : List ι) (b b' : ι → ℕ) (v : F) : sgn T b (sgn T' b' v) = sgn T' b' (sgn T b v) := by
  unfold sgn; split_ifs <;> simp
theorem sL_zero (l : ι) (T : List ι) : sL w M l T (0 : (ι → ℕ) → F) = 0 := by
  funext b; simp [sL, sgn_zero]
theorem periodicOp_succ_smul_periodicOp_eq_zero (hM : ∀ l (v : F), w l ^ M • v = v) (l : ι) (r : ℕ) (v : F) :
    opS (w l) M (r + 1) • opS (w l) M r • v = 0 := by
  rw [smul_smul]
  have h : opS (w l) M (r + 1) * opS (w l) M r = w l ^ M - 1 := by
    unfold opS nm
    rcases Nat.even_or_odd r with h | h
    · have h' : ¬ Even (r + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
      rw [if_neg h', if_pos h, geom_sum_mul]
    · have h' : Even (r + 1) := by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.2 h
      rw [if_pos h', if_neg (Nat.not_even_iff_odd.2 h), mul_comm, geom_sum_mul]
  rw [h, sub_smul, one_smul, hM, sub_self]
theorem sL_sL (hM : ∀ l (v : F), w l ^ M • v = v) {l : ι} {T : List ι} (h : l ∉ T) (x : (ι → ℕ) → F) :
    sL w M l T (sL w M l T x) = 0 := by
  funext b
  simp only [sL, Function.update_self, Function.update_idem, Pi.zero_apply]
  by_cases h1 : b l = 0
  · simp [h1]
  · by_cases h2 : b l - 1 = 0
    · simp [h1, h2, sgn_zero]
    · obtain ⟨t, ht⟩ : ∃ t, b l = t + 2 := ⟨b l - 2, by omega⟩
      rw [if_neg h1, if_neg h2, sgn_update_of_not_mem h, ← sgn_smul, sgn_sgn, ht]
      simp only [show t + 2 - 1 = t + 1 by omega, show t + 1 - 1 = t by omega]
      rw [periodicOp_succ_smul_periodicOp_eq_zero w M hM]
theorem sL_comm {T T'' : List ι} (hT : T.Nodup) {l l' : ι} (hne : l ≠ l') (hl' : l' ∈ T) (hl : l ∉ T'')
    (x : (ι → ℕ) → F) : sL w M l T (sL w M l' T'' x) + sL w M l' T'' (sL w M l T x) = 0 := by
  funext b
  simp only [sL, Pi.add_apply, Pi.zero_apply, Function.update_of_ne hne, Function.update_of_ne hne.symm]
  by_cases h1 : b l = 0
  · by_cases h2 : b l' = 0 <;> simp [h1, h2, sgn_zero]
  · by_cases h2 : b l' = 0
    · simp [h1, h2, sgn_zero]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, sgn_update_of_not_mem hl, sgn_update_sub_one_of_mem hT hl' b h2,
        Function.update_comm hne, ← sgn_smul, smul_neg, ← sgn_smul, sgn_neg, smul_smul, smul_smul,
        mul_comm (opS (w l') M (b l' - 1)), sgn_comm T'' T, add_neg_cancel]

theorem sL_dL_anticomm {T : List ι} (hT : T.Nodup) {l : ι} (hl : l ∉ T) :
    ∀ (T' : List ι), l ∉ T' → (∀ i ∈ T', i ∈ T) → ∀ x : (ι → ℕ) → F,
      sL w M l T (dL w M T' x) + dL w M T' (sL w M l T x) = 0
  | [], _, _, x => by rw [totalDifferential_nil, totalDifferential_nil, sL_zero, add_zero]
  | l' :: T'', h1, h2, x => by
    have hne : l ≠ l' := fun e => h1 (e ▸ List.mem_cons_self)
    have hl'' : l ∉ T'' := fun h => h1 (List.mem_cons_of_mem _ h)
    rw [totalDifferential_cons, totalDifferential_cons, sL_add]
    have e1 := sL_dL_anticomm hT hl T'' hl'' (fun i hi => h2 i (List.mem_cons_of_mem _ hi)) x
    have e2 := sL_comm w M hT hne (h2 l' List.mem_cons_self) hl'' x
    calc _ = (sL w M l T (dL w M T'' x) + dL w M T'' (sL w M l T x)) +
          (sL w M l T (sL w M l' T'' x) + sL w M l' T'' (sL w M l T x)) := by abel
      _ = 0 := by rw [e1, e2, add_zero]
theorem dL_dL_eq_zero (hM : ∀ l (v : F), w l ^ M • v = v) : ∀ (T : List ι), T.Nodup → ∀ x : (ι → ℕ) → F, dL w M T (dL w M T x) = 0
  | [], _, x => by rw [totalDifferential_nil]
  | l :: T, hT, x => by
    rw [List.nodup_cons] at hT
    rw [totalDifferential_cons, totalDifferential_cons, differential_linear, sL_add, dL_dL_eq_zero hM T hT.2 x, sL_sL w M hM hT.1 x]
    have := sL_dL_anticomm w M hT.2 hT.1 T hT.1 (fun i hi => hi) x
    calc _ = sL w M l T (dL w M T x) + dL w M T (sL w M l T x) := by abel
      _ = 0 := this
end PeriodicTotalDifferential
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace AutomorphicCohomology
namespace TateVanishingSupport
open PeriodicTotalDifferential
variable {S ι : Type} [CommRing S] (w : ι → S) (M : ℕ)
def Ids (F : Type) [AddCommGroup F] [Module S F] (A : Set ι) : Submodule S F :=
  (Ideal.span ((fun i => w i - 1) '' A)) • ⊤
def Tate (F : Type) [AddCommGroup F] [Module S F] (A : Set ι) (l : ι) : Prop :=
  (∀ v : F, (w l - 1) • v ∈ Ids w F A → ∃ v', v - nm (w l) M • v' ∈ Ids w F A) ∧
  (∀ v : F, nm (w l) M • v ∈ Ids w F A → ∃ v', v - (w l - 1) • v' ∈ Ids w F A)
def TateConditionForList (F : Type) [AddCommGroup F] [Module S F] (T : List ι) : Prop :=
  ∀ A : Set ι, (∀ i ∈ A, i ∈ T) → ∀ l ∈ T, l ∉ A → Tate w M F A l
def NormProductOfList (T : List ι) : S := (T.map fun i => nm (w i) M).prod
def Sup {F : Type} [AddCommGroup F] (T : List ι) (n : ℕ) (x : (ι → ℕ) → F) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, i ∉ T → b i = 0) ∧ (T.map b).sum = n
variable {F : Type} [AddCommGroup F] [Module S F]
theorem ids_empty : Ids w F ∅ = ⊥ := by simp [Ids]
theorem mem_ids_insert (l : ι) (A : Set ι) (y : F) :
    y ∈ Ids w F (insert l A) ↔ ∃ z ∈ Ids w F A, ∃ z', y = z + (w l - 1) • z' := by
  constructor
  · intro hy
    unfold Ids at hy
    rw [Set.image_insert_eq, Ideal.span_insert, Submodule.sup_smul] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨b, hb, ?_⟩
    obtain ⟨z', hz'⟩ : ∃ z', a = (w l - 1) • z' := by
      refine Submodule.smul_induction_on ha (fun r hr n _ => ?_) (fun x y ⟨u, hu⟩ ⟨u', hu'⟩ => ⟨u + u', by rw [hu, hu', smul_add]⟩)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      exact ⟨c • n, by rw [smul_smul, mul_comm]⟩
    exact ⟨z', by rw [hz', add_comm]⟩
  · rintro ⟨z, hz, z', rfl⟩
    unfold Ids at hz ⊢
    rw [Set.image_insert_eq, Ideal.span_insert, Submodule.sup_smul]
    rw [add_comm]
    exact Submodule.add_mem_sup (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top) hz
theorem smul_ids (c : S) {A : Set ι} {y : F} (h : y ∈ Ids w F A) : c • y ∈ Ids w F A := Submodule.smul_mem _ c h
theorem per {l : ι} (h : Tate w M F ∅ l) (r : ℕ) (v : F) (hv : opS (w l) M (r + 1) • v = 0) :
    ∃ u, v = opS (w l) M r • u := by
  rw [Tate, ids_empty] at h
  unfold opS at hv ⊢
  rcases Nat.even_or_odd r with hr | hr
  · have h' : ¬ Even (r + 1) := by rw [Nat.even_add_one]; exact not_not.2 hr
    rw [if_neg h'] at hv
    obtain ⟨u, hu⟩ := h.2 v (by rw [hv]; exact Submodule.zero_mem _)
    exact ⟨u, by rw [if_pos hr]; exact sub_eq_zero.1 ((Submodule.mem_bot S).1 hu)⟩
  · have h' : Even (r + 1) := by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.2 hr
    rw [if_pos h'] at hv
    obtain ⟨u, hu⟩ := h.1 v (by rw [hv]; exact Submodule.zero_mem _)
    exact ⟨u, by rw [if_neg (Nat.not_even_iff_odd.2 hr)]; exact sub_eq_zero.1 ((Submodule.mem_bot S).1 hu)⟩
theorem dL_apply_level_of_notMem {l : ι} {s : ℕ} : ∀ {T' : List ι}, l ∉ T' → ∀ (x : (ι → ℕ) → F), (∀ c, c l = s → x c = 0) →
    ∀ b, b l = s → dL w M T' x b = 0
  | [], _, x, hx, b, hb => rfl
  | l' :: T'', h, x, hx, b, hb => by
    have hne : l ≠ l' := fun e => h (e ▸ List.mem_cons_self)
    rw [totalDifferential_cons, Pi.add_apply, dL_apply_level_of_notMem (fun h' => h (List.mem_cons_of_mem _ h')) x hx b hb]
    unfold sL
    split_ifs
    · simp
    · rw [hx _ (by rw [Function.update_of_ne hne]; exact hb), smul_zero, sgn_zero, zero_add]
theorem sup_sub {T : List ι} {n : ℕ} {x y : (ι → ℕ) → F} (hx : Sup T n x) (hy : Sup T n y) : Sup T n (x - y) := by
  intro b hb
  by_cases h : x b = 0
  · exact hy b (fun h' => hb (by simp [h, h']))
  · exact hx b h
theorem sup_add {T : List ι} {n : ℕ} {x y : (ι → ℕ) → F} (hx : Sup T n x) (hy : Sup T n y) : Sup T n (x + y) := by
  intro b hb
  by_cases h : x b = 0
  · exact hy b (fun h' => hb (by simp [h, h']))
  · exact hx b h
end TateVanishingSupport
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace AutomorphicCohomology
namespace PeriodicSupportSubmodule
open PeriodicTotalDifferential TateVanishingSupport
variable {S ι : Type} [CommRing S] (w : ι → S) (M : ℕ) {F : Type} [AddCommGroup F] [Module S F]
abbrev NormImageSubmodule (l : ι) : Submodule S F := LinearMap.range (LinearMap.lsmul S F (nm (w l) M))
theorem mem_NF {l : ι} {v : F} : v ∈ NormImageSubmodule w M l ↔ ∃ u, nm (w l) M • u = v := by simp [NormImageSubmodule]
theorem norm_smul_sub_one_smul_eq_zero (hM : ∀ l (v : F), w l ^ M • v = v) (l : ι) (v : F) : nm (w l) M • (w l - 1) • v = 0 := by
  rw [smul_smul, nm, geom_sum_mul, sub_smul, one_smul, hM, sub_self]
theorem memIds' (l : ι) (A : Set ι) (u : ↥(NormImageSubmodule (F := F) w M l)) :
    u ∈ Ids w ↥(NormImageSubmodule (F := F) w M l) A ↔ ∃ z ∈ Ids w F A, (u : F) = nm (w l) M • z := by
  constructor
  · intro hu
    refine Submodule.smul_induction_on hu (fun r hr n _ => ?_) (fun x y ⟨z, hz, e⟩ ⟨z', hz', e'⟩ => ⟨z + z', Submodule.add_mem _ hz hz', by
      rw [Submodule.coe_add, e, e', smul_add]⟩)
    obtain ⟨v, hv⟩ := mem_NF w M |>.1 n.2
    exact ⟨r • v, Submodule.smul_mem_smul hr Submodule.mem_top, by rw [Submodule.coe_smul, ← hv, smul_comm]⟩
  · rintro ⟨z, hz, e⟩
    revert u
    refine Submodule.smul_induction_on hz (fun r hr n _ => fun u e => ?_) (fun x y hx hy => fun u e => ?_)
    · have hm : nm (w l) M • n ∈ NormImageSubmodule w M l := (mem_NF w M).2 ⟨n, rfl⟩
      have : u = r • (⟨_, hm⟩ : NormImageSubmodule w M l) := Subtype.ext (by rw [e, Submodule.coe_smul, smul_comm])
      rw [this]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    · have hx' : nm (w l) M • x ∈ NormImageSubmodule w M l := (mem_NF w M).2 ⟨x, rfl⟩
      have hy' : nm (w l) M • y ∈ NormImageSubmodule w M l := (mem_NF w M).2 ⟨y, rfl⟩
      have : u = (⟨_, hx'⟩ : NormImageSubmodule w M l) + ⟨_, hy'⟩ := Subtype.ext (by rw [e, Submodule.coe_add, smul_add])
      rw [this]; exact Submodule.add_mem _ (hx _ rfl) (hy _ rfl)

theorem exists_eq_sub_one_smul_of_norm_smul_eq_zero {l : ι} (h : Tate w M F ∅ l) (v : F) (hv : nm (w l) M • v = 0) : ∃ v', v = (w l - 1) • v' := by
  rw [Tate, ids_empty] at h
  obtain ⟨u, hu⟩ := h.2 v (by rw [hv]; exact Submodule.zero_mem _)
  exact ⟨u, sub_eq_zero.1 ((Submodule.mem_bot S).1 hu)⟩
theorem ker_w {l : ι} (h : Tate w M F ∅ l) (v : F) (hv : (w l - 1) • v = 0) : ∃ v', v = nm (w l) M • v' := by
  rw [Tate, ids_empty] at h
  obtain ⟨u, hu⟩ := h.1 v (by rw [hv]; exact Submodule.zero_mem _)
  exact ⟨u, sub_eq_zero.1 ((Submodule.mem_bot S).1 hu)⟩
theorem tate_NF (hM : ∀ l (v : F), w l ^ M • v = v) {l l' : ι} {A : Set ι} (h0 : Tate w M F ∅ l)
    (h1 : Tate w M F (insert l A) l') : Tate w M ↥(NormImageSubmodule (F := F) w M l) A l' := by
  constructor
  · rintro ⟨u, hu⟩ hw
    obtain ⟨v, rfl⟩ := (mem_NF w M).1 hu
    obtain ⟨z, hz, e⟩ := (memIds' w M l A _).1 hw
    have e' : nm (w l) M • ((w l' - 1) • v - z) = 0 := by
      rw [smul_sub, smul_comm, ← e]; simp
    obtain ⟨v'', hv''⟩ := exists_eq_sub_one_smul_of_norm_smul_eq_zero w M h0 _ e'
    have hin : (w l' - 1) • v ∈ Ids w F (insert l A) :=
      (mem_ids_insert w l A _).2 ⟨z, hz, v'', by rw [← hv'']; abel⟩
    obtain ⟨v', hv'⟩ := h1.1 v hin
    obtain ⟨z₁, hz₁, z₂, e₂⟩ := (mem_ids_insert w l A _).1 hv'
    refine ⟨⟨nm (w l) M • v', (mem_NF w M).2 ⟨v', rfl⟩⟩, (memIds' w M l A _).2 ⟨z₁, hz₁, ?_⟩⟩
    have := congrArg (nm (w l) M • ·) e₂
    simp only [smul_sub, smul_add, norm_smul_sub_one_smul_eq_zero w M hM, add_zero] at this
    rw [Submodule.coe_sub, Submodule.coe_smul, ← this, smul_comm (nm (w l') M)]
  · rintro ⟨u, hu⟩ hw
    obtain ⟨v, rfl⟩ := (mem_NF w M).1 hu
    obtain ⟨z, hz, e⟩ := (memIds' w M l A _).1 hw
    have e' : nm (w l) M • (nm (w l') M • v - z) = 0 := by
      rw [smul_sub, smul_comm, ← e]; simp
    obtain ⟨v'', hv''⟩ := exists_eq_sub_one_smul_of_norm_smul_eq_zero w M h0 _ e'
    have hin : nm (w l') M • v ∈ Ids w F (insert l A) :=
      (mem_ids_insert w l A _).2 ⟨z, hz, v'', by rw [← hv'']; abel⟩
    obtain ⟨v', hv'⟩ := h1.2 v hin
    obtain ⟨z₁, hz₁, z₂, e₂⟩ := (mem_ids_insert w l A _).1 hv'
    refine ⟨⟨nm (w l) M • v', (mem_NF w M).2 ⟨v', rfl⟩⟩, (memIds' w M l A _).2 ⟨z₁, hz₁, ?_⟩⟩
    have := congrArg (nm (w l) M • ·) e₂
    simp only [smul_sub, smul_add, norm_smul_sub_one_smul_eq_zero w M hM, add_zero] at this
    rw [Submodule.coe_sub, Submodule.coe_smul, ← this, smul_comm (w l' - 1)]
theorem ht_NF (hM : ∀ l (v : F), w l ^ M • v = v) {l : ι} {T : List ι} (hT : (l :: T).Nodup) (h : TateConditionForList w M F (l :: T)) :
    TateConditionForList w M ↥(NormImageSubmodule (F := F) w M l) T := by
  intro A hA l' hl' hA'
  have hlT : l ∉ T := (List.nodup_cons.1 hT).1
  refine tate_NF w M hM (h ∅ (by simp) l List.mem_cons_self (by simp)) (h _ ?_ l' (List.mem_cons_of_mem _ hl') ?_)
  · intro i hi
    rcases hi with rfl | hi
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hA i hi)
  · rintro (e | e)
    · exact hlT (e ▸ hl')
    · exact hA' e
theorem dL_support_degree_succ {T : List ι} (hT : T.Nodup) {n : ℕ} {x : (ι → ℕ) → F} (hx : Sup T n x) :
    ∀ T' : List ι, (∀ i ∈ T', i ∈ T) → Sup T (n + 1) (dL w M T' x)
  | [], _ => fun b hb => absurd rfl hb
  | l' :: T'', h => by
    intro b hb
    rw [totalDifferential_cons, Pi.add_apply] at hb
    by_cases h1 : dL w M T'' x b = 0
    · rw [h1, zero_add] at hb
      unfold sL at hb
      split_ifs at hb with h2
      · exact absurd rfl hb
      · have h3 : x (Function.update b l' (b l' - 1)) ≠ 0 := fun h4 => hb (by rw [h4, smul_zero, sgn_zero])
        obtain ⟨h5, h6⟩ := hx _ h3
        have hl' : l' ∈ T := h l' List.mem_cons_self
        refine ⟨fun i hi => ?_, ?_⟩
        · have hne : i ≠ l' := fun e => hi (e ▸ hl')
          have := h5 i hi
          rwa [Function.update_of_ne hne] at this
        · rw [← sum_map_update_of_mem hT hl' b h2, h6]
    · exact dL_support_degree_succ hT hx T'' (fun i hi => h i (List.mem_cons_of_mem _ hi)) b h1
end PeriodicSupportSubmodule
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace AutomorphicCohomology
namespace StaircaseExactness
open PeriodicTotalDifferential TateVanishingSupport PeriodicSupportSubmodule
variable {S ι : Type} [CommRing S] (w : ι → S) (M : ℕ) {F : Type} [AddCommGroup F] [Module S F]
theorem dL_map_sub (T : List ι) (x y : (ι → ℕ) → F) : dL w M T (x - y) = dL w M T x - dL w M T y := by
  have := differential_linear w M T (x - y) y
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]
theorem sgn_inj (T : List ι) (b : ι → ℕ) (v : F) (h : sgn T b v = 0) : v = 0 := by
  rw [← sgn_sgn T b v, h, sgn_zero]
def TotalComplexExactOn (F : Type) [AddCommGroup F] [Module S F] (T : List ι) : Prop :=
  ∀ n (x : (ι → ℕ) → F), Sup T (n + 1) x → dL w M T x = 0 → ∃ y, Sup T n y ∧ dL w M T y = x
theorem staircase_exact_cons {l : ι} {T : List ι} (hT : (l :: T).Nodup) (h0 : Tate w M F ∅ l)
    (hM : ∀ l (v : F), w l ^ M • v = v) (E : TotalComplexExactOn w M ↥(NormImageSubmodule (F := F) w M l) T) (n : ℕ) (x : (ι → ℕ) → F)
    (hx : Sup (l :: T) (n + 1) x) (hd : dL w M (l :: T) x = 0) (h0x : ∀ c, 0 < c l → x c = 0) :
    ∃ y, Sup (l :: T) n y ∧ dL w M (l :: T) y = x := by
  have hlT : l ∉ T := (List.nodup_cons.1 hT).1
  have hA : ∀ c, (w l - 1) • x c = 0 := by
    intro c
    by_cases hc : c l = 0
    · have e := congrFun hd (Function.update c l 1)
      rw [totalDifferential_cons, Pi.add_apply, dL_apply_level_of_notMem w M hlT x (s := 1) (fun c' hc' => h0x c' (by omega)) _ (Function.update_self _ _ _),
        zero_add] at e
      have hu : Function.update (Function.update c l 1) l (Function.update c l 1 l - 1) = c := by
        rw [Function.update_self, Function.update_idem]; exact Function.update_eq_self_iff.2 (by rw [hc])
      have hs : sL w M l T x (Function.update c l 1) = sgn T (Function.update c l 1) (opS (w l) M 0 • x c) := by
        unfold sL; rw [if_neg (by simp), hu, Function.update_self]
      rw [hs, opS, if_pos ⟨0, rfl⟩] at e
      exact sgn_inj T _ _ e
    · rw [h0x c (Nat.pos_of_ne_zero hc), smul_zero]
  have hmem : ∀ c, x c ∈ NormImageSubmodule (F := F) w M l := fun c => by
    obtain ⟨v, hv⟩ := ker_w w M h0 _ (hA c); exact (mem_NF w M).2 ⟨v, hv.symm⟩
  let x' : (ι → ℕ) → ↥(NormImageSubmodule (F := F) w M l) := fun c => ⟨x c, hmem c⟩
  have hdT : dL w M T x = 0 := by
    funext b
    by_cases hb : b l = 0
    · have e := congrFun hd b
      rw [totalDifferential_cons, Pi.add_apply] at e
      unfold sL at e
      rw [if_pos hb, add_zero] at e
      exact e
    · exact dL_apply_level_of_notMem w M hlT x (s := b l) (fun c hc => h0x c (by omega)) b rfl
  have he : ∀ l' r (v : ↥(NormImageSubmodule (F := F) w M l)), ((NormImageSubmodule (F := F) w M l).subtype (opS (w l') M r • v)) =
      opS (w l') M r • (NormImageSubmodule (F := F) w M l).subtype v := fun _ _ _ => rfl
  have hdx' : dL w M T x' = 0 := by
    funext b
    apply Subtype.ext
    have := map_totalDifferential w M (NormImageSubmodule (F := F) w M l).subtype.toAddMonoidHom he T x' b
    exact this.trans (congrFun hdT b)
  have hsx' : Sup T (n + 1) x' := by
    intro c hc
    have hc' : x c ≠ 0 := fun e => hc (Subtype.ext e)
    obtain ⟨h1, h2⟩ := hx c hc'
    have hcl : c l = 0 := by by_contra h; exact hc' (h0x c (Nat.pos_of_ne_zero h))
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases e : i = l
      · rw [e]; exact hcl
      · exact h1 i (by simp [e, hi])
    · rw [List.map_cons, List.sum_cons, hcl, zero_add] at h2; exact h2
  obtain ⟨y', hy', hdy'⟩ := E n x' hsx' hdx'
  let y : (ι → ℕ) → F := fun c => (y' c : F)
  have hyl : ∀ c, c l ≠ 0 → y c = 0 := by
    intro c hc
    by_contra h
    have : y' c ≠ 0 := fun e => h (by simp [y, e])
    exact hc ((hy' c this).1 l hlT)
  refine ⟨y, fun c hc => ?_, ?_⟩
  · have : y' c ≠ 0 := fun e => hc (by simp [y, e])
    obtain ⟨h1, h2⟩ := hy' c this
    refine ⟨fun i hi => h1 i (fun h => hi (List.mem_cons_of_mem _ h)), ?_⟩
    rw [List.map_cons, List.sum_cons, h1 l hlT, zero_add, h2]
  · funext b
    rw [totalDifferential_cons, Pi.add_apply]
    have e1 : dL w M T y b = x b := by
      have := map_totalDifferential w M (NormImageSubmodule (F := F) w M l).subtype.toAddMonoidHom he T y' b
      exact this.symm.trans (congrArg Subtype.val (congrFun hdy' b))
    rw [e1]
    unfold sL
    split_ifs with hb
    · rw [add_zero]
    · by_cases hb1 : b l - 1 = 0
      · obtain ⟨v, hv⟩ := (mem_NF w M).1 (y' (Function.update b l (b l - 1))).2
        have : y (Function.update b l (b l - 1)) = nm (w l) M • v := hv.symm
        rw [this, hb1, opS, if_pos ⟨0, rfl⟩, smul_comm, norm_smul_sub_one_smul_eq_zero w M hM, sgn_zero, add_zero]
      · rw [hyl _ (by rw [Function.update_self]; exact hb1), smul_zero, sgn_zero, add_zero]

theorem sL_ne {l : ι} {T : List ι} (x : (ι → ℕ) → F) {b : ι → ℕ} (hb : b l ≠ 0) :
    sL w M l T x b = sgn T b (opS (w l) M (b l - 1) • x (Function.update b l (b l - 1))) := by
  unfold sL; rw [if_neg hb]
theorem stair {l : ι} {T : List ι} (hT : (l :: T).Nodup) (h0 : Tate w M F ∅ l)
    (hM : ∀ l (v : F), w l ^ M • v = v) (E : TotalComplexExactOn w M ↥(NormImageSubmodule (F := F) w M l) T) (n : ℕ) :
    ∀ t (x : (ι → ℕ) → F), Sup (l :: T) (n + 1) x → dL w M (l :: T) x = 0 → (∀ c, t < c l → x c = 0) →
      ∃ y, Sup (l :: T) n y ∧ dL w M (l :: T) y = x
  | 0, x, hx, hd, ht => staircase_exact_cons w M hT h0 hM E n x hx hd ht
  | t + 1, x, hx, hd, ht => by
    have hlT : l ∉ T := (List.nodup_cons.1 hT).1
    have hz : ∀ b, ∃ z, (b l = t + 1 → x b = opS (w l) M t • z) ∧ (x b = 0 → z = 0) := by
      intro b
      by_cases hb : b l = t + 1
      · by_cases hxb : x b = 0
        · exact ⟨0, fun _ => by rw [hxb, smul_zero], fun _ => rfl⟩
        · have e := congrFun hd (Function.update b l (t + 2))
          rw [totalDifferential_cons, Pi.add_apply, dL_apply_level_of_notMem w M hlT x (s := t + 2) (fun c hc => ht c (by omega)) _
            (Function.update_self _ _ _), zero_add, sL_ne w M x (by simp), Function.update_self, Function.update_idem,
            show t + 2 - 1 = t + 1 by omega, ← hb, Function.update_eq_self] at e
          rw [hb] at e
          obtain ⟨u, hu⟩ := per w M h0 t (x b) (sgn_inj T _ _ e)
          exact ⟨u, fun _ => hu, fun h => absurd h hxb⟩
      · exact ⟨0, fun h => absurd h hb, fun _ => rfl⟩
    choose z hz using hz
    let y₁ : (ι → ℕ) → F := fun c => if c l = t then sgn T (Function.update c l (t + 1)) (z (Function.update c l (t + 1))) else 0
    have hy₁ : Sup (l :: T) n y₁ := by
      intro c hc
      by_cases hct : c l = t
      · have hz0 : z (Function.update c l (t + 1)) ≠ 0 := fun e => hc (by simp [y₁, hct, e, sgn_zero])
        have hxb : x (Function.update c l (t + 1)) ≠ 0 := fun e => hz0 ((hz _).2 e)
        obtain ⟨h1, h2⟩ := hx _ hxb
        have hb0 : Function.update c l (t + 1) l ≠ 0 := by simp
        have key := sum_map_update_of_mem hT List.mem_cons_self _ hb0
        have hcu : Function.update c l t = c := Function.update_eq_self_iff.2 hct.symm
        rw [Function.update_self, Function.update_idem, show t + 1 - 1 = t by omega, hcu, h2] at key
        refine ⟨fun i hi => ?_, by omega⟩
        have hne : i ≠ l := fun e => hi (e ▸ List.mem_cons_self)
        have := h1 i hi
        rwa [Function.update_of_ne hne] at this
      · exact absurd (by simp [y₁, hct]) hc
    have hy₁l : ∀ c, c l ≠ t → y₁ c = 0 := fun c hc => by simp [y₁, hc]
    have hD1 : ∀ b, b l = t + 1 → dL w M (l :: T) y₁ b = x b := by
      intro b hb
      rw [totalDifferential_cons, Pi.add_apply, dL_apply_level_of_notMem w M hlT y₁ (s := b l) (fun c hc => hy₁l c (by omega)) b rfl, zero_add,
        sL_ne w M y₁ (by omega)]
      have hu : Function.update b l (b l - 1) l = t := by rw [Function.update_self]; omega
      simp only [y₁, hu, if_true, Function.update_idem]
      rw [← hb, Function.update_eq_self, hb, show t + 1 - 1 = t by omega, ← sgn_smul, sgn_sgn]
      exact ((hz b).1 hb).symm
    have hD2 : ∀ b, t + 1 < b l → dL w M (l :: T) y₁ b = 0 := by
      intro b hb
      rw [totalDifferential_cons, Pi.add_apply, dL_apply_level_of_notMem w M hlT y₁ (s := b l) (fun c hc => hy₁l c (by omega)) b rfl, zero_add,
        sL_ne w M y₁ (by omega), hy₁l _ (by rw [Function.update_self]; omega), smul_zero, sgn_zero]
    have hx₂ : Sup (l :: T) (n + 1) (x - dL w M (l :: T) y₁) := sup_sub hx (dL_support_degree_succ w M hT hy₁ (l :: T) (fun i hi => hi))
    have hd₂ : dL w M (l :: T) (x - dL w M (l :: T) y₁) = 0 := by
      rw [dL_map_sub, hd, dL_dL_eq_zero w M hM _ hT, sub_zero]
    have ht₂ : ∀ c, t < c l → (x - dL w M (l :: T) y₁) c = 0 := by
      intro c hc
      rw [Pi.sub_apply]
      by_cases e : c l = t + 1
      · rw [hD1 c e, sub_self]
      · rw [ht c (by omega), hD2 c (by omega), sub_zero]
    obtain ⟨y₂, hy₂, hdy₂⟩ := stair hT h0 hM E n t _ hx₂ hd₂ ht₂
    refine ⟨y₁ + y₂, sup_add hy₁ hy₂, ?_⟩
    rw [differential_linear, hdy₂, add_sub_cancel]
end StaircaseExactness
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace AutomorphicCohomology
namespace TotalComplexExactness
open PeriodicTotalDifferential TateVanishingSupport PeriodicSupportSubmodule StaircaseExactness
variable {S ι : Type} [CommRing S] (w : ι → S) (M : ℕ)
def Concl (F : Type) [AddCommGroup F] [Module S F] (T : List ι) : Prop :=
  (∀ v : F, (∀ i ∈ T, (w i - 1) • v = 0) → ∃ u, v = NormProductOfList w M T • u) ∧
  (∀ v : F, NormProductOfList w M T • v = 0 → v ∈ Ids w F {i | i ∈ T}) ∧ TotalComplexExactOn w M F T
theorem nT_cons_eq_nm_mul (l : ι) (T : List ι) : NormProductOfList w M (l :: T) = nm (w l) M * NormProductOfList w M T := by
  simp [NormProductOfList]
theorem main : ∀ (T : List ι), T.Nodup → ∀ (F : Type) [AddCommGroup F] [Module S F],
    (∀ l (v : F), w l ^ M • v = v) → TateConditionForList w M F T → Concl w M F T
  | [], _, F, _, _, hM, h => by
    refine ⟨fun v _ => ⟨v, by simp [NormProductOfList]⟩, fun v hv => ?_, fun n x hx _ => ⟨0, fun b hb => absurd rfl hb, ?_⟩⟩
    · have : v = 0 := by simpa [NormProductOfList] using hv
      rw [this]; exact Submodule.zero_mem _
    · funext b
      by_contra hb
      have := (hx b (Ne.symm hb)).2
      simp at this
  | l :: T, hT, F, _, _, hM, h => by
    have hlT : l ∉ T := (List.nodup_cons.1 hT).1
    have h0 : Tate w M F ∅ l := h ∅ (by simp) l List.mem_cons_self (by simp)
    have hM' : ∀ l' (v : ↥(NormImageSubmodule (F := F) w M l)), w l' ^ M • v = v := fun l' v => Subtype.ext (hM l' v)
    obtain ⟨Z1, Z2, E⟩ := main T (List.nodup_cons.1 hT).2 ↥(NormImageSubmodule (F := F) w M l) hM' (ht_NF w M hM hT h)
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun n x hx hd => stair w M hT h0 hM E n (n + 1) x hx hd (fun c hc => by
      by_contra hne
      have := (hx c hne).2
      rw [List.map_cons, List.sum_cons] at this
      omega)⟩
    · obtain ⟨v₀, hv₀⟩ := ker_w w M h0 v (hv l List.mem_cons_self)
      have hm : v ∈ NormImageSubmodule (F := F) w M l := (mem_NF w M).2 ⟨v₀, hv₀.symm⟩
      obtain ⟨u', hu'⟩ := Z1 ⟨v, hm⟩ (fun i hi => Subtype.ext (hv i (List.mem_cons_of_mem _ hi)))
      obtain ⟨v₁, hv₁⟩ := (mem_NF w M).1 u'.2
      refine ⟨v₁, ?_⟩
      have := congrArg Subtype.val hu'
      rw [Submodule.coe_smul, ← hv₁] at this
      rw [nT_cons_eq_nm_mul, mul_comm, mul_smul]; exact this
    · have hm : nm (w l) M • v ∈ NormImageSubmodule (F := F) w M l := (mem_NF w M).2 ⟨v, rfl⟩
      have h1 : NormProductOfList w M T • (⟨_, hm⟩ : ↥(NormImageSubmodule (F := F) w M l)) = 0 := Subtype.ext (by
        rw [Submodule.coe_smul, smul_smul, mul_comm, ← nT_cons_eq_nm_mul]; exact hv)
      obtain ⟨z, hz, e⟩ := (memIds' w M l _ _).1 (Z2 _ h1)
      obtain ⟨v', hv'⟩ := exists_eq_sub_one_smul_of_norm_smul_eq_zero w M h0 (v - z) (by rw [smul_sub, sub_eq_zero]; exact e)
      have hs : {i | i ∈ l :: T} = insert l {i | i ∈ T} := by ext i; simp
      rw [hs, mem_ids_insert]
      exact ⟨z, hz, v', by rw [← hv']; abel⟩
end TotalComplexExactness
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory
namespace AutomorphicCohomology
namespace TotalComplexRepresentations
open PeriodicTotalDifferential TateVanishingSupport PeriodicSupportSubmodule StaircaseExactness
variable {k H : Type} [CommRing k] [Group H] (ι : Type) [Fintype ι] (E : Rep.{0} k H) (w : ι → k) (Mo : ℕ)
abbrev TT (ι : Type) [Fintype ι] : List ι := (Finset.univ : Finset ι).toList
theorem TT_nodup : (TT ι).Nodup := Finset.nodup_toList _
variable {ι}
def dLin : ((ι → ℕ) → E.V) →ₗ[k] ((ι → ℕ) → E.V) where
  toFun := dL w Mo (TT ι)
  map_add' := differential_linear w Mo _
  map_smul' c x := by
    funext b
    exact (map_totalDifferential w Mo (DistribMulAction.toAddMonoidHom E.V c) (fun l r v => smul_comm c _ v) (TT ι) x b).symm
variable (ι)
def DegreeTermSubmodule (j : ℕ) : Submodule k ((ι → ℕ) → E.V) where
  carrier := {x | Sup (TT ι) j x}
  zero_mem' := fun b hb => absurd rfl hb
  add_mem' := sup_add
  smul_mem' c x hx b hb := hx b (fun h => hb (by simp [h]))
variable {ι}
def CocyclesOfDegree (j : ℕ) : Submodule k ((ι → ℕ) → E.V) := DegreeTermSubmodule ι E j ⊓ LinearMap.ker (dLin E w Mo)
def pointwiseAction (h : H) : ((ι → ℕ) → E.V) →ₗ[k] ((ι → ℕ) → E.V) := LinearMap.pi fun b => E.ρ h ∘ₗ LinearMap.proj b
theorem pointwiseAction_apply (h : H) (x : (ι → ℕ) → E.V) (b : ι → ℕ) : pointwiseAction E h x b = E.ρ h (x b) := rfl
theorem pointwiseAction_mem_terms {j : ℕ} (h : H) {x : (ι → ℕ) → E.V} (hx : x ∈ DegreeTermSubmodule ι E j) : pointwiseAction E h x ∈ DegreeTermSubmodule ι E j :=
  fun b hb => hx b (fun e => hb (by rw [pointwiseAction_apply, e, map_zero]))
theorem dLin_pointwiseAction_comm (h : H) (x : (ι → ℕ) → E.V) : dLin E w Mo (pointwiseAction E h x) = pointwiseAction E h (dLin E w Mo x) := by
  funext b
  exact (map_totalDifferential w Mo (E.ρ h).toAddMonoidHom (fun l r v => (E.ρ h).map_smul _ v) (TT ι) x b).symm
theorem pointwiseAction_mem_cocyclesOfDegree {j : ℕ} (h : H) {x : (ι → ℕ) → E.V} (hx : x ∈ CocyclesOfDegree E w Mo j) : pointwiseAction E h x ∈ CocyclesOfDegree E w Mo j :=
  ⟨pointwiseAction_mem_terms E h hx.1, by
    show dLin E w Mo (pointwiseAction E h x) = 0
    rw [dLin_pointwiseAction_comm, show dLin E w Mo x = 0 from hx.2, map_zero]⟩
variable (ι) in
def totalTermRepresentation (j : ℕ) : Representation k H (DegreeTermSubmodule ι E j) where
  toFun h := (pointwiseAction E h).restrict (fun x hx => pointwiseAction_mem_terms E h hx)
  map_one' := by ext x b; simp [pointwiseAction_apply]
  map_mul' h h' := by ext x b; simp [pointwiseAction_apply]
def totalCocycleRepresentation (j : ℕ) : Representation k H (CocyclesOfDegree E w Mo j) where
  toFun h := (pointwiseAction E h).restrict (fun x hx => pointwiseAction_mem_cocyclesOfDegree E w Mo h hx)
  map_one' := by ext x b; simp [pointwiseAction_apply]
  map_mul' h h' := by ext x b; simp [pointwiseAction_apply]
variable (ι) in
abbrev TotalTermRep (j : ℕ) : Rep.{0} k H := Rep.of (totalTermRepresentation ι E j)
abbrev TotalCycleRep (j : ℕ) : Rep.{0} k H := Rep.of (totalCocycleRepresentation E w Mo j)
end TotalComplexRepresentations
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory
namespace AutomorphicCohomology
namespace TotalTermProjectionBijective
open PeriodicTotalDifferential TateVanishingSupport PeriodicSupportSubmodule StaircaseExactness TotalComplexRepresentations
variable {k H : Type} [CommRing k] [Group H] {ι : Type} [Fintype ι] (E : Rep.{0} k H) (w : ι → k) (Mo : ℕ)
def mkI {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (ρ : Representation k H V)
    (σ : Representation k H W) (f : V →ₗ[k] W) (hf : ∀ g v, f (ρ g v) = σ g (f v)) : ρ.IntertwiningMap σ :=
  ⟨f, fun g => LinearMap.ext (hf g)⟩
theorem mkI_apply {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (ρ : Representation k H V)
    (σ : Representation k H W) (f : V →ₗ[k] W) (hf : ∀ g v, f (ρ g v) = σ g (f v)) (v : V) : mkI ρ σ f hf v = f v := rfl
def incl (j : ℕ) : TotalCycleRep E w Mo j ⟶ TotalTermRep ι E j :=
  Rep.ofHom (mkI _ _ (Submodule.inclusion (inf_le_left : CocyclesOfDegree E w Mo j ≤ DegreeTermSubmodule ι E j)) (fun h v => rfl))
theorem dLin_mem_zS_succ (hM : ∀ l (v : E.V), w l ^ Mo • v = v) {j : ℕ} (x : DegreeTermSubmodule ι E j) :
    dLin E w Mo x.1 ∈ CocyclesOfDegree E w Mo (j + 1) :=
  ⟨dL_support_degree_succ w Mo (TT_nodup ι) x.2 (TT ι) (fun i hi => hi), by
    show dLin E w Mo (dLin E w Mo x.1) = 0
    exact dL_dL_eq_zero w Mo hM _ (TT_nodup ι) x.1⟩
def dZ (hM : ∀ l (v : E.V), w l ^ Mo • v = v) (j : ℕ) : TotalTermRep ι E j ⟶ TotalCycleRep E w Mo (j + 1) :=
  Rep.ofHom (mkI _ _ (LinearMap.codRestrict (CocyclesOfDegree E w Mo (j + 1)) ((dLin E w Mo).comp (DegreeTermSubmodule ι E j).subtype)
    (fun x => dLin_mem_zS_succ E w Mo hM x)) (fun h v => Subtype.ext (dLin_pointwiseAction_comm E w Mo h v.1)))
variable (ι) in
abbrev MultiIndicesOfDegree (j : ℕ) : Type := {b : ι → ℕ // ((TT ι).map b).sum = j}
theorem multiIndicesOfDegree_apply_le {j : ℕ} (b : MultiIndicesOfDegree ι j) (i : ι) : b.1 i ≤ j := by
  have h := b.2
  calc b.1 i ≤ ((TT ι).map b.1).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩)
    _ = j := h
instance (j : ℕ) : Finite (MultiIndicesOfDegree ι j) :=
  Finite.of_injective (fun b : MultiIndicesOfDegree ι j => fun i => (⟨b.1 i, Nat.lt_succ_of_le (multiIndicesOfDegree_apply_le b i)⟩ : Fin (j + 1)))
    (fun b b' e => Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i)))
variable (ι) in
def eD (j : ℕ) : MultiIndicesOfDegree ι j ≃ Fin (Nat.card (MultiIndicesOfDegree ι j)) := Finite.equivFin _
def pr (j : ℕ) (i : Fin (Nat.card (MultiIndicesOfDegree ι j))) : TotalTermRep ι E j ⟶ E :=
  Rep.ofHom (mkI (totalTermRepresentation ι E j) E.ρ ((LinearMap.proj ((eD ι j).symm i).1).comp (DegreeTermSubmodule ι E j).subtype) (fun h v => rfl))
theorem totalTermRep_proj_bijective (j : ℕ) : Function.Bijective fun (x : TotalTermRep ι E j) i => (pr E j i).hom x := by
  constructor
  · intro x x' e
    apply Subtype.ext
    funext b
    by_cases hb : ((TT ι).map b).sum = j
    · have := congrFun e (eD ι j ⟨b, hb⟩)
      simpa [pr, mkI_apply] using this
    · have h1 : x.1 b = 0 := by by_contra h; exact hb (x.2 b h).2
      have h2 : x'.1 b = 0 := by by_contra h; exact hb (x'.2 b h).2
      rw [h1, h2]
  · intro f
    refine ⟨⟨fun b => if h : ((TT ι).map b).sum = j then f (eD ι j ⟨b, h⟩) else 0, fun b hb => ?_⟩, ?_⟩
    · refine ⟨fun i hi => absurd (Finset.mem_toList.2 (Finset.mem_univ i)) hi, ?_⟩
      by_contra h
      exact hb (dif_neg h)
    · funext i
      show (if h : ((TT ι).map ((eD ι j).symm i).1).sum = j then f (eD ι j ⟨_, h⟩) else 0) = f i
      rw [dif_pos ((eD ι j).symm i).2]
      simp
end TotalTermProjectionBijective
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory
namespace AutomorphicCohomology
namespace ShortExactClass
open PeriodicTotalDifferential TateVanishingSupport PeriodicSupportSubmodule StaircaseExactness TotalComplexRepresentations TotalTermProjectionBijective
theorem shortExact_of {T Γ : Type} [CommRing T] [Group Γ] (X : ShortComplex (Rep.{0} T Γ)) (hf : Function.Injective X.f.hom)
    (hex : ∀ y, X.g.hom y = 0 → ∃ x, X.f.hom x = y) (hg : Function.Surjective X.g.hom) : X.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful X (forget₂ (Rep T Γ) (ModuleCat T)), ShortComplex.moduleCat_exact_iff]
    exact hex
  mono_f := (Rep.mono_iff_injective _).2 hf
  epi_g := (Rep.epi_iff_surjective _).2 hg
variable {k H : Type} [CommRing k] [Group H] {ι : Type} [Fintype ι] (E : Rep.{0} k H) (w : ι → k) (Mo : ℕ)
theorem cls (hM : ∀ l (v : E.V), w l ^ Mo • v = v) (hEx : TotalComplexExactOn w Mo E.V (TT ι)) (M₀ : Rep.{0} k H)
    (φ₀ : M₀ ⟶ TotalTermRep ι E 0) (hinj : Function.Injective φ₀.hom) (hz : ∀ m, dLin E w Mo (φ₀.hom m).1 = 0)
    (hex : ∀ x : TotalTermRep ι E 0, dLin E w Mo x.1 = 0 → ∃ m, φ₀.hom m = x) :
    ∃ 𝒦 : Rep.{0} k H → Prop, 𝒦 M₀ ∧ ∀ M, 𝒦 M → ∃ (V C : Rep.{0} k H) (φ : M ⟶ V) (ψ : V ⟶ C) (w' : φ ≫ ψ = 0),
      (ShortComplex.mk φ ψ w').ShortExact ∧ 𝒦 C ∧ ∃ (g : ℕ) (p : Fin g → (V ⟶ E)), Function.Bijective fun x i => (p i).hom x := by
  refine ⟨fun M => M = M₀ ∨ ∃ j, M = TotalCycleRep E w Mo (j + 1), Or.inl rfl, ?_⟩
  have surj : ∀ j, Function.Surjective (dZ E w Mo hM j).hom := by
    intro j z
    obtain ⟨y, hy, hdy⟩ := hEx j z.1 z.2.1 z.2.2
    exact ⟨⟨y, hy⟩, Subtype.ext hdy⟩
  rintro M (rfl | ⟨j, rfl⟩)
  · have hw : φ₀ ≫ dZ E w Mo hM 0 = 0 := by
      ext m
      exact congrFun (hz m) _
    refine ⟨TotalTermRep ι E 0, TotalCycleRep E w Mo 1, φ₀, dZ E w Mo hM 0, hw, shortExact_of _ hinj (fun y hy => hex y ?_) (surj 0),
      Or.inr ⟨0, rfl⟩, _, pr E 0, totalTermRep_proj_bijective E 0⟩
    exact congrArg Subtype.val hy
  · have hw : incl E w Mo (j + 1) ≫ dZ E w Mo hM (j + 1) = 0 := by
      ext z
      exact congrFun z.2.2 _
    refine ⟨TotalTermRep ι E (j + 1), TotalCycleRep E w Mo (j + 2), incl E w Mo (j + 1), dZ E w Mo hM (j + 1), hw,
      shortExact_of _ (fun a b e => Subtype.ext (by have := congrArg Subtype.val e; exact this)) (fun y hy => ⟨⟨y.1, y.2, congrArg Subtype.val hy⟩, rfl⟩)
      (surj (j + 1)), Or.inr ⟨j + 1, rfl⟩, _, pr E (j + 1), totalTermRep_proj_bijective E (j + 1)⟩
end ShortExactClass
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory
namespace AutomorphicCohomology
namespace PeriodicNormQuotient
open PeriodicTotalDifferential TateVanishingSupport PeriodicSupportSubmodule StaircaseExactness TotalComplexExactness TotalComplexRepresentations
variable {R ι : Type} [CommRing R] [Fintype ι] (δ : ι → Rˣ) (Pp : ι → R) (y : ι → R) (Mo : ℕ)
def twistedVariable (l : ι) : R := (δ l : R) * y l
variable {N : Type} [AddCommGroup N] [Module R N]
theorem wR_sub_one_smul_eq (hy : ∀ l (v : N), (y l * (1 + Pp l)) • v = v) (l : ι) (v : N) :
    (twistedVariable δ y l - 1) • v = ((δ l : R) - 1 - Pp l) • (y l • v) := by
  calc (twistedVariable δ y l - 1) • v = ((δ l : R) * y l) • v - (y l * (1 + Pp l)) • v := by rw [sub_smul, one_smul, twistedVariable, hy]
    _ = (((δ l : R) - 1 - Pp l) * y l) • v := by rw [← sub_smul]; congr 1; ring
    _ = _ := mul_smul _ _ _
theorem sub_one_sub_smul_eq_wR_sub_one_smul (hy : ∀ l (v : N), (y l * (1 + Pp l)) • v = v) (l : ι) (v : N) :
    ((δ l : R) - 1 - Pp l) • v = (twistedVariable δ y l - 1) • ((1 + Pp l) • v) := by
  calc ((δ l : R) - 1 - Pp l) • v = (δ l : R) • ((y l * (1 + Pp l)) • v) - (1 + Pp l) • v := by
        rw [hy, ← sub_smul]; congr 1; ring
    _ = ((twistedVariable δ y l - 1) * (1 + Pp l)) • v := by rw [smul_smul, ← sub_smul]; congr 1; rw [twistedVariable]; ring
    _ = _ := mul_smul _ _ _
theorem ids_eq (hy : ∀ l (v : N), (y l * (1 + Pp l)) • v = v) (S : Set ι) :
    Ids (twistedVariable δ y) N S = (Classicality.relationIdealOn δ Pp S) • (⊤ : Submodule R N) := by
  apply le_antisymm
  · refine Submodule.smul_le.2 fun r hr n _ => ?_
    induction hr using Submodule.span_induction generalizing n with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rw [wR_sub_one_smul_eq δ Pp y hy]
      exact Submodule.smul_mem_smul (Ideal.subset_span ⟨l, hl, rfl⟩) Submodule.mem_top
    | zero => rw [zero_smul]; exact Submodule.zero_mem _
    | add x x' _ _ h h' => rw [add_smul]; exact Submodule.add_mem _ (h n Submodule.mem_top) (h' n Submodule.mem_top)
    | smul c x _ h => rw [smul_eq_mul, mul_comm, mul_smul]; exact h _ Submodule.mem_top
  · refine Submodule.smul_le.2 fun r hr n _ => ?_
    induction hr using Submodule.span_induction generalizing n with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rw [sub_one_sub_smul_eq_wR_sub_one_smul δ Pp y hy]
      exact Submodule.smul_mem_smul (Ideal.subset_span ⟨l, hl, rfl⟩) Submodule.mem_top
    | zero => rw [zero_smul]; exact Submodule.zero_mem _
    | add x x' _ _ h h' => rw [add_smul]; exact Submodule.add_mem _ (h n Submodule.mem_top) (h' n Submodule.mem_top)
    | smul c x _ h => rw [smul_eq_mul, mul_comm, mul_smul]; exact h _ Submodule.mem_top

theorem tate_of (hc : ∀ (S : Set ι) (l : ι), l ∉ S → ∀ v : N ⧸ (Classicality.relationIdealOn δ Pp S • ⊤ : Submodule R N),
      (((δ l : R) * y l - 1) • v = 0 → ∃ v', v = (∑ i ∈ Finset.range Mo, ((δ l : R) * y l) ^ i) • v') ∧
      ((∑ i ∈ Finset.range Mo, ((δ l : R) * y l) ^ i) • v = 0 → ∃ v', v = ((δ l : R) * y l - 1) • v'))
    (hy : ∀ l (v : N), (y l * (1 + Pp l)) • v = v) : TateConditionForList (twistedVariable δ y) Mo N (TT ι) := by
  intro S _ l _ hl
  unfold Tate
  rw [ids_eq δ Pp y hy]
  constructor
  · intro v hv
    obtain ⟨q', hq'⟩ := (hc S l hl (Submodule.Quotient.mk v)).1 (by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hv)
    obtain ⟨v', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    refine ⟨v', ?_⟩
    rw [← Submodule.Quotient.mk_smul] at hq'
    exact (Submodule.Quotient.eq _).1 hq'
  · intro v hv
    obtain ⟨q', hq'⟩ := (hc S l hl (Submodule.Quotient.mk v)).2 (by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hv)
    obtain ⟨v', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    refine ⟨v', ?_⟩
    rw [← Submodule.Quotient.mk_smul] at hq'
    exact (Submodule.Quotient.eq _).1 hq'
theorem totalNorm_smul_eq_zero_of_mem (hord : ∀ l (v : N), twistedVariable δ y l ^ Mo • v = v) (v : N) (hv : v ∈ Ids (twistedVariable δ y) N Set.univ) :
    NormProductOfList (twistedVariable δ y) Mo (TT ι) • v = 0 := by
  have key : ∀ r ∈ Ideal.span ((fun i => twistedVariable δ y i - 1) '' Set.univ), ∀ n : N, NormProductOfList (twistedVariable δ y) Mo (TT ι) • r • n = 0 := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, _, rfl⟩ := hx
      intro n
      obtain ⟨c, hc⟩ : nm (twistedVariable δ y i) Mo ∣ NormProductOfList (twistedVariable δ y) Mo (TT ι) :=
        List.dvd_prod (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩)
      rw [hc, mul_comm, mul_smul, norm_smul_sub_one_smul_eq_zero (twistedVariable δ y) Mo hord, smul_zero]
    | zero => intro n; rw [zero_smul, smul_zero]
    | add x x' _ _ h h' => intro n; rw [add_smul, smul_add, h, h', add_zero]
    | smul c x _ h => intro n; rw [smul_eq_mul, mul_comm, mul_smul]; exact h _
  exact Submodule.smul_induction_on hv (fun r hr n _ => key r hr n) (fun x x' h h' => by rw [smul_add, h, h', add_zero])
theorem elimI_eq_elimS_univ : NormFunctor.diamondEliminationIdeal δ Pp = Classicality.relationIdealOn δ Pp Set.univ := by
  unfold NormFunctor.diamondEliminationIdeal Classicality.relationIdealOn; rw [Set.image_univ]
theorem setOf_mem_TT_eq_univ : {i | i ∈ TT ι} = Set.univ := by ext i; simp
def Nbar (hy : ∀ l (v : N), (y l * (1 + Pp l)) • v = v) (hord : ∀ l (v : N), twistedVariable δ y l ^ Mo • v = v) :
    N ⧸ (NormFunctor.diamondEliminationIdeal δ Pp • ⊤ : Submodule R N) →ₗ[R] N :=
  Submodule.liftQ _ (LinearMap.lsmul R N (NormProductOfList (twistedVariable δ y) Mo (TT ι))) (fun v hv => by
    rw [elimI_eq_elimS_univ, ← ids_eq δ Pp y hy] at hv
    exact totalNorm_smul_eq_zero_of_mem δ y Mo hord v hv)
theorem Nbar_mk (hy : ∀ l (v : N), (y l * (1 + Pp l)) • v = v) (hord : ∀ l (v : N), twistedVariable δ y l ^ Mo • v = v) (v : N) :
    Nbar δ Pp y Mo hy hord (Submodule.Quotient.mk v) = NormProductOfList (twistedVariable δ y) Mo (TT ι) • v := rfl
end PeriodicNormQuotient
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory ChangeOfWeight
namespace AutomorphicCohomology
namespace InducedPeriodicExactness
open PeriodicTotalDifferential TateVanishingSupport StaircaseExactness TotalComplexRepresentations PeriodicNormQuotient Classicality
theorem map_dL_of_compatible {S S' F F' ι : Type} [CommRing S] [CommRing S'] [AddCommGroup F] [Module S F] [AddCommGroup F']
    [Module S' F'] (w : ι → S) (w' : ι → S') (M : ℕ) (e : F →+ F')
    (he : ∀ l r v, e (opS (w l) M r • v) = opS (w' l) M r • e v) :
    ∀ (T : List ι) (x : (ι → ℕ) → F) b, e (dL w M T x b) = dL w' M T (fun c => e (x c)) b
  | [], x, b => by simp [dL]
  | l :: T, x, b => by
    rw [totalDifferential_cons, totalDifferential_cons, Pi.add_apply, Pi.add_apply, map_add, map_dL_of_compatible w w' M e he T x b]
    congr 1
    unfold sL sgn
    split_ifs <;> simp [he]
theorem opS_C {R σ : Type} [CommRing R] (w : R) (M r : ℕ) :
    opS (MvPolynomial.C w : MvPolynomial σ R) M r = MvPolynomial.C (opS w M r) := by
  unfold opS nm; split_ifs <;> simp [map_sum, map_pow]
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ)
def val (f : Ind P F a) : 𝒢 → FX P F a := (show IndS P F a from f).1
theorem val_ext {f f' : Ind P F a} (h : ∀ g, val P F a f g = val P F a f' g) : f = f' :=
  Subtype.ext (funext h)
theorem val_mem (f : Ind P F a) : ∀ k (hk : k ∈ P.K) g, fm F (a.act ⟨k, P.le k hk⟩) (val P F a f (g * k)) = val P F a f g :=
  (show IndS P F a from f).2
theorem val_C (r : R) (f : Ind P F a) (g : 𝒢) : val P F a ((MvPolynomial.C r : MvPolynomial σ R) • f) g = r • val P F a f g := by
  show ((indA P F a (MvPolynomial.C r)) (show IndS P F a from f)).1 g = _
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
theorem val_add (f f' : Ind P F a) (g : 𝒢) : val P F a (f + f') g = val P F a f g + val P F a f' g := rfl
theorem val_zero (g : 𝒢) : val P F a 0 g = 0 := rfl
def ev (g : 𝒢) : Ind P F a →+ FX P F a where
  toFun f := val P F a f g
  map_zero' := rfl
  map_add' _ _ := rfl
def rep (g : 𝒢) : 𝒢 := (QuotientGroup.mk g : 𝒢 ⧸ P.K).out
theorem rep_mem (g : 𝒢) : g⁻¹ * rep P g ∈ P.K :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk g : 𝒢 ⧸ P.K)).symm
theorem rep_mul (g k : 𝒢) (hk : k ∈ P.K) : rep P (g * k) = rep P g := by
  unfold rep; congr 1; exact QuotientGroup.eq.2 (by simpa using inv_mem hk)
def sec (v : 𝒢 → FX P F a) : 𝒢 → FX P F a := fun g => fm F (a.act ⟨g⁻¹ * rep P g, P.le _ (rep_mem P g)⟩) (v (rep P g))
theorem sec_mem (v : 𝒢 → FX P F a) : sec P F a v ∈ IndS P F a := by
  intro k hk g
  have e : rep P (g * k) = rep P g := rep_mul P g k hk
  show fm F (a.act ⟨k, _⟩) (fm F (a.act ⟨(g * k)⁻¹ * rep P (g * k), _⟩) (v (rep P (g * k)))) =
    fm F (a.act ⟨g⁻¹ * rep P g, _⟩) (v (rep P g))
  rw [functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul]
  have hΔ : (⟨k, P.le k hk⟩ : P.Δ) * ⟨(g * k)⁻¹ * rep P (g * k), P.le _ (rep_mem P _)⟩ = ⟨g⁻¹ * rep P g, P.le _ (rep_mem P g)⟩ :=
    Subtype.ext (by show k * ((g * k)⁻¹ * rep P (g * k)) = g⁻¹ * rep P g; rw [e]; group)
  rw [hΔ, e]
theorem val_rep (f : Ind P F a) (g : 𝒢) :
    val P F a f g = fm F (a.act ⟨g⁻¹ * rep P g, P.le _ (rep_mem P g)⟩) (val P F a f (rep P g)) := by
  have := val_mem P F a f _ (rep_mem P g) g
  rw [mul_inv_cancel_left] at this
  exact this.symm

variable {ι : Type} [Fintype ι]
theorem C_pow_smul_induced_eq_self (w : ι → R) (Mo : ℕ) (hord : ∀ l (v : FX P F a), w l ^ Mo • v = v) :
    ∀ l (f : Ind P F a), (MvPolynomial.C (w l) : MvPolynomial σ R) ^ Mo • f = f := by
  intro l f; apply val_ext; intro g; rw [← map_pow, val_C, hord]
theorem ev_op (w : ι → R) (Mo : ℕ) (g : 𝒢) : ∀ l r (f : Ind P F a),
    ev P F a g (opS ((fun l => (MvPolynomial.C (w l) : MvPolynomial σ R)) l) Mo r • f) = opS (w l) Mo r • ev P F a g f := by
  intro l r f
  show val P F a (opS (MvPolynomial.C (w l) : MvPolynomial σ R) Mo r • f) g = _
  rw [opS_C, val_C]; rfl
theorem exN_ind (w : ι → R) (Mo : ℕ) (hEx : TotalComplexExactOn w Mo (FX P F a) (TT ι)) :
    TotalComplexExactOn (fun l => (MvPolynomial.C (w l) : MvPolynomial σ R)) Mo (Ind P F a) (TT ι) := by
  intro j z hz hdz
  have h1 : ∀ g, ∃ yg : (ι → ℕ) → FX P F a, Sup (TT ι) j yg ∧ dL w Mo (TT ι) yg = fun b => val P F a (z b) g := by
    intro g
    apply hEx j
    · intro b hb
      exact hz b (fun e => hb (by show val P F a (z b) g = 0; rw [e]; rfl))
    · funext b
      have := map_dL_of_compatible (fun l => (MvPolynomial.C (w l) : MvPolynomial σ R)) w Mo (ev P F a g) (ev_op P F a w Mo g) (TT ι) z b
      rw [hdz] at this
      exact this.symm
  choose yg hyg using h1
  let Y : (ι → ℕ) → Ind P F a := fun b => (⟨sec P F a (fun g => yg g b), sec_mem P F a _⟩ : IndS P F a)
  have hY : ∀ b g, val P F a (Y b) g = fm F (a.act ⟨g⁻¹ * rep P g, P.le _ (rep_mem P g)⟩) (yg (rep P g) b) := fun _ _ => rfl
  refine ⟨Y, fun b hb => ?_, ?_⟩
  · have : ∃ g, yg (rep P g) b ≠ 0 := by
      by_contra h
      push_neg at h
      apply hb
      apply val_ext
      intro g
      rw [hY, h g, map_zero]; rfl
    obtain ⟨g, hg⟩ := this
    exact (hyg (rep P g)).1 b hg
  · funext b
    apply val_ext
    intro g
    have e1 := map_dL_of_compatible (fun l => (MvPolynomial.C (w l) : MvPolynomial σ R)) w Mo (ev P F a g) (ev_op P F a w Mo g) (TT ι) Y b
    have e2 := map_totalDifferential w Mo (fm F (a.act ⟨g⁻¹ * rep P g, P.le _ (rep_mem P g)⟩)).toAddMonoidHom
      (fun l r v => (fm F _).map_smul _ v) (TT ι) (yg (rep P g)) b
    show ev P F a g (dL _ Mo (TT ι) Y b) = val P F a (z b) g
    rw [e1]
    have e3 : (fun c => ev P F a g (Y c)) = fun c => fm F (a.act ⟨g⁻¹ * rep P g, P.le _ (rep_mem P g)⟩) (yg (rep P g) c) :=
      funext fun c => hY c g
    rw [e3]
    have e4 := e2.symm
    simp only [LinearMap.toAddMonoidHom_coe] at e4
    rw [e4, (hyg (rep P g)).2]
    exact (val_rep P F a (z b) g).symm
end InducedPeriodicExactness
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory ChangeOfWeight
namespace AutomorphicCohomology
namespace DifferentialAtZero
open PeriodicTotalDifferential TateVanishingSupport PeriodicSupportSubmodule StaircaseExactness TotalComplexExactness TotalComplexRepresentations PeriodicNormQuotient InducedPeriodicExactness Classicality
section deg0
variable {S F ι : Type} [CommRing S] [AddCommGroup F] [Module S F] (w : ι → S) (M : ℕ)
theorem sL_eq_zero_of_supported_at_zero {l : ι} {T : List ι} (x : (ι → ℕ) → F) (hx : ∀ b, b ≠ 0 → x b = 0) (h : (w l - 1) • x 0 = 0) :
    sL w M l T x = 0 := by
  funext b
  unfold sL
  split_ifs with hb
  · rfl
  · by_cases e : Function.update b l (b l - 1) = 0
    · have h1 : b l - 1 = 0 := by have := congrFun e l; rwa [Function.update_self] at this
      rw [e, h1, opS, if_pos ⟨0, rfl⟩, h, sgn_zero]; rfl
    · rw [hx _ e, smul_zero, sgn_zero]; rfl
theorem sub_one_smul_apply_zero_of_dL_eq_zero : ∀ (T : List ι) (x : (ι → ℕ) → F), (∀ b, b ≠ 0 → x b = 0) → (∀ i ∈ T, (w i - 1) • x 0 = 0) →
    dL w M T x = 0
  | [], x, _, _ => rfl
  | l :: T, x, hx, h => by
    rw [totalDifferential_cons, sub_one_smul_apply_zero_of_dL_eq_zero T x hx (fun i hi => h i (List.mem_cons_of_mem _ hi)), sL_eq_zero_of_supported_at_zero w M x hx (h l List.mem_cons_self),
      add_zero]
theorem sub_one_smul_eq_zero_of_dL_eq_zero : ∀ (T : List ι), T.Nodup → ∀ (x : (ι → ℕ) → F), (∀ b, b ≠ 0 → x b = 0) → dL w M T x = 0 →
    ∀ i ∈ T, (w i - 1) • x 0 = 0
  | [], _, x, _, _, i, hi => absurd hi (by simp)
  | l :: T, hT, x, hx, hd, i, hi => by
    have hlT : l ∉ T := (List.nodup_cons.1 hT).1
    have hl : (w l - 1) • x 0 = 0 := by
      have e := congrFun hd (Function.update 0 l 1)
      rw [totalDifferential_cons, Pi.add_apply, dL_apply_level_of_notMem w M hlT x (s := 1) (fun c hc => hx c (fun h => by rw [h] at hc; simp at hc)) _
        (Function.update_self _ _ _), zero_add] at e
      unfold sL at e
      rw [if_neg (by simp), Function.update_self, Function.update_idem, show (1 : ℕ) - 1 = 0 from rfl,
        opS, if_pos ⟨0, rfl⟩] at e
      have h0 : Function.update (0 : ι → ℕ) l 0 = 0 := by
        funext j; by_cases hj : j = l
        · subst hj; simp
        · simp [hj]
      rw [h0] at e
      exact sgn_inj T _ _ e
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hl
    · have hd' : dL w M T x = 0 := by
        rw [totalDifferential_cons, sL_eq_zero_of_supported_at_zero w M x hx hl, add_zero] at hd; exact hd
      exact sub_one_smul_eq_zero_of_dL_eq_zero T (List.nodup_cons.1 hT).2 x hx hd' i hi
end deg0
end DifferentialAtZero
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory ChangeOfWeight
namespace AutomorphicCohomology
namespace NormLiftLinear
open PeriodicTotalDifferential TateVanishingSupport PeriodicSupportSubmodule StaircaseExactness TotalComplexExactness TotalComplexRepresentations PeriodicNormQuotient InducedPeriodicExactness DifferentialAtZero Classicality
variable {A R Γ 𝒢 σ ι : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Fintype ι] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (δ : ι → Rˣ) (Pp : ι → R) (y : ι → R) (Mo : ℕ)
  (hy : ∀ l (v : FX P F a), (y l * (1 + Pp l)) • v = v) (hord : ∀ l (v : FX P F a), twistedVariable δ y l ^ Mo • v = v)
abbrev EliminationQuotientFunctor₂ : ModuleCat.{0} A ⥤ Rep.{0} R Γ := F ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal δ Pp)
def NormMapOnValues : FX P (EliminationQuotientFunctor₂ F δ Pp) a →ₗ[R] FX P F a := Nbar δ Pp y Mo hy hord
theorem nX_mk_eq_nT_smul (v : FX P F a) : NormMapOnValues P F a δ Pp y Mo hy hord (Submodule.Quotient.mk v) = NormProductOfList (twistedVariable δ y) Mo (TT ι) • v := rfl
theorem nX_fm_comm (φ : a.X →ₗ[A] a.X) (q : FX P (EliminationQuotientFunctor₂ F δ Pp) a) :
    NormMapOnValues P F a δ Pp y Mo hy hord (fm (EliminationQuotientFunctor₂ F δ Pp) φ q) = fm F φ (NormMapOnValues P F a δ Pp y Mo hy hord q) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  show NormMapOnValues P F a δ Pp y Mo hy hord (Submodule.Quotient.mk (fm F φ v)) = _
  rw [nX_mk_eq_nT_smul, nX_mk_eq_nT_smul, map_smul]
theorem nX_equivariant (γ : Γ) (q : FX P (EliminationQuotientFunctor₂ F δ Pp) a) :
    NormMapOnValues P F a δ Pp y Mo hy hord (((EliminationQuotientFunctor₂ F δ Pp).obj (ModuleCat.of A a.X)).ρ γ q) =
      (F.obj (ModuleCat.of A a.X)).ρ γ (NormMapOnValues P F a δ Pp y Mo hy hord q) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  show NormMapOnValues P F a δ Pp y Mo hy hord (Submodule.Quotient.mk ((F.obj (ModuleCat.of A a.X)).ρ γ v)) = _
  rw [nX_mk_eq_nT_smul, nX_mk_eq_nT_smul, map_smul]
def Lift (m : Ind P (EliminationQuotientFunctor₂ F δ Pp) a) : Ind P F a :=
  (⟨fun g => NormMapOnValues P F a δ Pp y Mo hy hord (val P (EliminationQuotientFunctor₂ F δ Pp) a m g), fun k hk g => by
    rw [← nX_fm_comm, val_mem P _ a m k hk g]⟩ : IndS P F a)
theorem val_Lift (m : Ind P (EliminationQuotientFunctor₂ F δ Pp) a) (g : 𝒢) :
    val P F a (Lift P F a δ Pp y Mo hy hord m) g = NormMapOnValues P F a δ Pp y Mo hy hord (val P (EliminationQuotientFunctor₂ F δ Pp) a m g) := rfl
theorem val_X {F' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} (i : σ) (m : Ind P F' a) (g : 𝒢) :
    val P F' a ((MvPolynomial.X i : MvPolynomial σ R) • m) g = ∑ x ∈ P.rep i, fm F' (a.act x) (val P F' a m (g * x)) := by
  show ((indA P F' a (MvPolynomial.X i)) (show IndS P F' a from m)).1 g = _
  rw [indA_X]; rfl
theorem Lift_add (m m' : Ind P (EliminationQuotientFunctor₂ F δ Pp) a) :
    Lift P F a δ Pp y Mo hy hord (m + m') = Lift P F a δ Pp y Mo hy hord m + Lift P F a δ Pp y Mo hy hord m' :=
  val_ext P F a fun g => by rw [val_add, val_Lift, val_Lift, val_Lift, val_add, map_add]
theorem Lift_smul (c : MvPolynomial σ R) : ∀ m : Ind P (EliminationQuotientFunctor₂ F δ Pp) a,
    Lift P F a δ Pp y Mo hy hord (c • m) = c • Lift P F a δ Pp y Mo hy hord m := by
  induction c using MvPolynomial.induction_on with
  | C r => intro m; exact val_ext P F a fun g => by rw [val_Lift, val_C, val_C, map_smul, val_Lift]
  | add p q hp hq => intro m; rw [add_smul, add_smul, Lift_add, hp, hq]
  | mul_X p i hp =>
    intro m
    rw [mul_smul, mul_smul, hp]
    congr 1
    exact val_ext P F a fun g => by
      rw [val_Lift, val_X, val_X, map_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [nX_fm_comm, val_Lift]
end NormLiftLinear
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory ChangeOfWeight
namespace AutomorphicCohomology
namespace NormMapInjective
open PeriodicTotalDifferential TateVanishingSupport PeriodicSupportSubmodule StaircaseExactness TotalComplexExactness TotalComplexRepresentations TotalTermProjectionBijective ShortExactClass PeriodicNormQuotient InducedPeriodicExactness DifferentialAtZero NormLiftLinear Classicality
variable {A R Γ 𝒢 σ ι : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Fintype ι] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (δ : ι → Rˣ) (Pp : ι → R) (y : ι → R) (Mo : ℕ)
  (hy : ∀ l (v : FX P F a), (y l * (1 + Pp l)) • v = v) (hord : ∀ l (v : FX P F a), twistedVariable δ y l ^ Mo • v = v)
theorem Lift_rho (γ : Γ) (m : Ind P (EliminationQuotientFunctor₂ F δ Pp) a) :
    Lift P F a δ Pp y Mo hy hord ((indRep P (EliminationQuotientFunctor₂ F δ Pp) a).ρ γ m) = (indRep P F a).ρ γ (Lift P F a δ Pp y Mo hy hord m) :=
  val_ext P F a fun g => nX_equivariant P F a δ Pp y Mo hy hord γ _
theorem sub_one_smul_nX_eq_zero (i : ι) (q : FX P (EliminationQuotientFunctor₂ F δ Pp) a) : (twistedVariable δ y i - 1) • NormMapOnValues P F a δ Pp y Mo hy hord q = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [nX_mk_eq_nT_smul]
  obtain ⟨c, hc⟩ : nm (twistedVariable δ y i) Mo ∣ NormProductOfList (twistedVariable δ y) Mo (TT ι) :=
    List.dvd_prod (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩)
  rw [hc, mul_comm, mul_smul, smul_comm, smul_comm (twistedVariable δ y i - 1), norm_smul_sub_one_smul_eq_zero (twistedVariable δ y) Mo hord, smul_zero]
theorem nX_injective (hT : TateConditionForList (twistedVariable δ y) Mo (FX P F a) (TT ι)) : Function.Injective (NormMapOnValues P F a δ Pp y Mo hy hord) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [nX_mk_eq_nT_smul] at hq
  have := (main (twistedVariable δ y) Mo (TT ι) (TT_nodup ι) (FX P F a) hord hT).2.1 v hq
  rw [setOf_mem_TT_eq_univ, ids_eq δ Pp y hy, ← elimI_eq_elimS_univ] at this
  exact (Submodule.Quotient.mk_eq_zero _).2 this
end NormMapInjective
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory ChangeOfWeight
namespace AutomorphicCohomology
namespace DegreeZeroLinearMap
open PeriodicTotalDifferential TateVanishingSupport PeriodicSupportSubmodule StaircaseExactness TotalComplexExactness TotalComplexRepresentations TotalTermProjectionBijective ShortExactClass PeriodicNormQuotient InducedPeriodicExactness DifferentialAtZero NormLiftLinear NormMapInjective Classicality
variable {A R Γ 𝒢 σ ι : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Fintype ι] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (δ : ι → Rˣ) (Pp : ι → R) (y : ι → R) (Mo : ℕ)
  (hy : ∀ l (v : FX P F a), (y l * (1 + Pp l)) • v = v) (hord : ∀ l (v : FX P F a), twistedVariable δ y l ^ Mo • v = v)
  (Hs : Subgroup Γ)
def L0 : (Rep.res Hs.subtype (indRep P (EliminationQuotientFunctor₂ F δ Pp) a)).V →ₗ[MvPolynomial σ R]
    DegreeTermSubmodule ι (Rep.res Hs.subtype (indRep P F a)) 0 where
  toFun m := ⟨fun b => if b = 0 then Lift P F a δ Pp y Mo hy hord m else 0, fun b hb => by
    have : b = 0 := by by_contra h; exact hb (if_neg h)
    subst this
    exact ⟨fun i hi => rfl, by simp⟩⟩
  map_add' m m' := Subtype.ext (funext fun b => by
    by_cases hb : b = 0
    · simp only [hb, Submodule.coe_add, Pi.add_apply, if_true]; exact Lift_add P F a δ Pp y Mo hy hord m m'
    · simp [hb])
  map_smul' c m := Subtype.ext (funext fun b => by
    by_cases hb : b = 0
    · simp only [hb, Submodule.coe_smul, Pi.smul_apply, if_true, RingHom.id_apply]
      exact Lift_smul P F a δ Pp y Mo hy hord c m
    · simp [hb])
theorem L0_apply (m : (Rep.res Hs.subtype (indRep P (EliminationQuotientFunctor₂ F δ Pp) a)).V) (b : ι → ℕ) :
    (L0 P F a δ Pp y Mo hy hord Hs m).1 b = if b = 0 then Lift P F a δ Pp y Mo hy hord m else 0 := rfl
def coresolutionAugmentation : Rep.res Hs.subtype (indRep P (EliminationQuotientFunctor₂ F δ Pp) a) ⟶ TotalTermRep ι (Rep.res Hs.subtype (indRep P F a)) 0 :=
  Rep.ofHom (mkI _ _ (L0 P F a δ Pp y Mo hy hord Hs) (fun h m => Subtype.ext (funext fun b => by
    show (L0 P F a δ Pp y Mo hy hord Hs _).1 b =
      (Rep.res Hs.subtype (indRep P F a)).ρ h ((L0 P F a δ Pp y Mo hy hord Hs m).1 b)
    rw [L0_apply, L0_apply]
    by_cases hb : b = 0
    · rw [if_pos hb, if_pos hb]
      exact Lift_rho P F a δ Pp y Mo hy hord h m
    · rw [if_neg hb, if_neg hb]
      exact (map_zero _).symm)))
end DegreeZeroLinearMap
end AutomorphicCohomology
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory ChangeOfWeight
namespace AutomorphicCohomology
namespace InducedCoresolutionClass
open PeriodicTotalDifferential TateVanishingSupport PeriodicSupportSubmodule StaircaseExactness TotalComplexExactness TotalComplexRepresentations TotalTermProjectionBijective ShortExactClass PeriodicNormQuotient InducedPeriodicExactness DifferentialAtZero NormLiftLinear NormMapInjective DegreeZeroLinearMap Classicality
variable {A R Γ 𝒢 σ ι : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Fintype ι] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (δ : ι → Rˣ) (Pp : ι → R) (Mo : ℕ) (Hs : Subgroup Γ)
theorem exists_shortExact_into_power_indRep (hct : CTv F Mo δ Pp) : ∃ 𝒦 : Rep.{0} (MvPolynomial σ R) Hs → Prop,
    𝒦 (Rep.res Hs.subtype (indRep P (F ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal δ Pp)) a)) ∧
    ∀ M, 𝒦 M → ∃ (V C : Rep.{0} (MvPolynomial σ R) Hs) (φ : M ⟶ V) (ψ : V ⟶ C) (w : φ ≫ ψ = 0),
      (ShortComplex.mk φ ψ w).ShortExact ∧ 𝒦 C ∧
      ∃ (g : ℕ) (p : Fin g → (V ⟶ Rep.res Hs.subtype (indRep P F a))), Function.Bijective fun x i => (p i).hom x := by
  obtain ⟨y, hy0⟩ := hct
  obtain ⟨h1, h2⟩ := hy0 (ModuleCat.of A a.X) a.fin
  have hy : ∀ l (v : FX P F a), (y l * (1 + Pp l)) • v = v := fun l v => (h1 l v).1
  have hord : ∀ l (v : FX P F a), twistedVariable δ y l ^ Mo • v = v := fun l v => (h1 l v).2
  have hT := tate_of δ Pp y Mo h2 hy
  obtain ⟨Z1, Z2, Ex⟩ := main (twistedVariable δ y) Mo (TT ι) (TT_nodup ι) (FX P F a) hord hT
  have hME := C_pow_smul_induced_eq_self P F a (twistedVariable δ y) Mo hord
  have hExE := exN_ind P F a (twistedVariable δ y) Mo Ex
  have hCw : ∀ i, ((MvPolynomial.C (twistedVariable δ y i) : MvPolynomial σ R) - 1) = MvPolynomial.C (twistedVariable δ y i - 1) := fun i => by simp
  refine cls (Rep.res Hs.subtype (indRep P F a)) (fun l => (MvPolynomial.C (twistedVariable δ y l) : MvPolynomial σ R)) Mo hME hExE _
    (coresolutionAugmentation P F a δ Pp y Mo hy hord Hs) ?_ ?_ ?_
  · intro m m' e
    have e' := congrArg (fun x => (x : DegreeTermSubmodule ι (Rep.res Hs.subtype (indRep P F a)) 0).1 0) e
    simp only at e'
    change (L0 P F a δ Pp y Mo hy hord Hs m).1 0 = (L0 P F a δ Pp y Mo hy hord Hs m').1 0 at e'
    rw [L0_apply, L0_apply, if_pos rfl, if_pos rfl] at e'
    exact val_ext P (EliminationQuotientFunctor₂ F δ Pp) a (f := m) (f' := m') fun g => nX_injective P F a δ Pp y Mo hy hord hT (by
      have := congrArg (fun f => val P F a f g) e'
      exact this)
  · intro m
    show dLin _ _ Mo (L0 P F a δ Pp y Mo hy hord Hs m).1 = 0
    refine sub_one_smul_apply_zero_of_dL_eq_zero _ Mo _ _ (fun b hb => by rw [L0_apply, if_neg hb]; rfl) (fun i _ => ?_)
    rw [L0_apply, if_pos rfl]
    exact val_ext P F a fun g => by
      rw [hCw]
      exact (val_C P F a _ _ g).trans (sub_one_smul_nX_eq_zero P F a δ Pp y Mo hy hord i _)
  · intro x hd
    have hx0 : ∀ b, b ≠ 0 → x.1 b = 0 := fun b hb => by
      by_contra h
      have hs := (x.2 b h).2
      apply hb
      funext i
      have := multiIndicesOfDegree_apply_le (⟨b, hs⟩ : MultiIndicesOfDegree ι 0) i
      simp only at this
      simp only [Pi.zero_apply]
      omega
    have hw := sub_one_smul_eq_zero_of_dL_eq_zero _ Mo (TT ι) (TT_nodup ι) x.1 hx0 hd
    have hwg : ∀ g, ∀ i ∈ TT ι, (twistedVariable δ y i - 1) • val P F a (x.1 0) g = 0 := by
      intro g i hi
      have := congrArg (fun f => val P F a f g) (hw i hi)
      simp only at this
      rw [hCw] at this
      exact (val_C P F a _ (x.1 0) g).symm.trans (this.trans (val_zero P F a g))
    have hu : ∀ g, ∃ u, val P F a (x.1 0) g = NormProductOfList (twistedVariable δ y) Mo (TT ι) • u := fun g => Z1 _ (hwg g)
    choose u hu using hu
    let m : Ind P (EliminationQuotientFunctor₂ F δ Pp) a := (⟨fun g => (Submodule.Quotient.mk (u g) : FX P (EliminationQuotientFunctor₂ F δ Pp) a), fun k hk g => by
      apply nX_injective P F a δ Pp y Mo hy hord hT
      show NormMapOnValues P F a δ Pp y Mo hy hord (fm (EliminationQuotientFunctor₂ F δ Pp) (a.act ⟨k, P.le k hk⟩) (Submodule.Quotient.mk (u (g * k)))) =
        NormMapOnValues P F a δ Pp y Mo hy hord (Submodule.Quotient.mk (u g))
      calc _ = fm F (a.act ⟨k, P.le k hk⟩) (NormMapOnValues P F a δ Pp y Mo hy hord (Submodule.Quotient.mk (u (g * k)))) := nX_fm_comm _ _ _ _ _ _ _ _ _ _ _
        _ = fm F (a.act ⟨k, P.le k hk⟩) (val P F a (x.1 0) (g * k)) := by rw [hu (g * k)]; rfl
        _ = val P F a (x.1 0) g := val_mem P F a _ k hk g
        _ = _ := hu g⟩ : IndS P (EliminationQuotientFunctor₂ F δ Pp) a)
    refine ⟨m, Subtype.ext (funext fun b => ?_)⟩
    show (if b = 0 then Lift P F a δ Pp y Mo hy hord m else 0) = x.1 b
    by_cases hb : b = 0
    · subst hb
      rw [if_pos rfl]
      exact val_ext P F a fun g => (hu g).symm
    · rw [if_neg hb, hx0 b hb]; rfl
end InducedCoresolutionClass
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Induces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientModuleHom
section fn
variable {S T 𝒢 Γ N N' : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N'] {L : Level S 𝒢}
theorem transl_comp (φ : N →ₗ[S] N') (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => φ (f y)) g = φ (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
def fnLin (a : L.Act T) (φ : N →ₗ[S] N') : ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun F := ⟨fun x => φ (F.val x), fun k g => by
    show φ (F.val _) = _ • φ (F.val _)
    rw [← map_smul]; exact congrArg φ (F.2 k g)⟩
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => map_add φ _ _
  map_smul' t F := ArithmeticGroupCohomology.Fn.ext fun g => by
    show φ (ArithmeticGroupCohomology.transl N (a.op t) F.val g) = ArithmeticGroupCohomology.transl N' (a.op t) (fun y => φ (F.val y)) g
    exact (transl_comp φ (a.op t) F.val g).symm
theorem fnLin_val (a : L.Act T) (φ : N →ₗ[S] N') (F : ArithmeticGroupCohomology.Fn a N) (x : 𝒢) : (fnLin a φ F).val x = φ (F.val x) := rfl
def fnHom (a : L.Act T) (ι : Γ →* 𝒢) (ρ : Representation S Γ N) (ρ' : Representation S Γ N') (φ : N →ₗ[S] N')
    (hφ : ∀ γ x, φ (ρ γ x) = ρ' γ (φ x)) : coefficientModule a ρ ι ⟶ coefficientModule a ρ' ι :=
  Rep.ofHom { toLinearMap := fnLin a φ, isIntertwining' := fun γ => LinearMap.ext fun F => ArithmeticGroupCohomology.Fn.ext fun g => hφ γ _ }
theorem fnHom_val (a : L.Act T) (ι : Γ →* 𝒢) (ρ : Representation S Γ N) (ρ' : Representation S Γ N') (φ : N →ₗ[S] N')
    (hφ : ∀ γ x, φ (ρ γ x) = ρ' γ (φ x)) (F : (coefficientModule a ρ ι).V) (x : 𝒢) :
    ArithmeticGroupCohomology.Fn.val (a := a) (N := N') ((fnHom a ι ρ ρ' φ hφ).hom F) x = φ (ArithmeticGroupCohomology.Fn.val (a := a) (N := N) F x) := rfl
end fn
section sq
variable {T T₂ T' T₄ Γ Γ' : Type} [CommRing T] [CommRing T₂] [CommRing T'] [CommRing T₄] [Group Γ] [Group Γ']
theorem sq_induces (π : Γ' →* Γ) (A : Rep.{0} T Γ) (A' : Rep.{0} T₂ Γ) (B : Rep.{0} T' Γ') (B' : Rep.{0} T₄ Γ') (f : A.V →+ B.V) (f' : A'.V →+ B'.V)
    (b : A.V →+ A'.V) (u : B.V →+ B'.V) (n : ℕ) (β : groupCohomology A n →+ groupCohomology B n)
    (β' : groupCohomology A' n →+ groupCohomology B' n) (β0 : groupCohomology A n →+ groupCohomology A' n)
    (βu : groupCohomology B n →+ groupCohomology B' n) (hf : Induces π A B f n β) (hf' : Induces π A' B' f' n β')
    (hb : Induces (MonoidHom.id Γ) A A' b n β0) (hu : Induces (MonoidHom.id Γ') B B' u n βu) (hc : ∀ x, u (f x) = f' (b x))
    (y : groupCohomology A n) : β' (β0 y) = βu (β y) := by
  induction y using groupCohomology_induction_on with
  | h z =>
  obtain ⟨z0, h0, e0⟩ := hb z
  obtain ⟨z1, h1, e1⟩ := hf z
  obtain ⟨z2, h2, e2⟩ := hf' z0
  obtain ⟨z3, h3, e3⟩ := hu z1
  rw [e0, e2, e1, e3]
  congr 1
  apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles B' n)).1 inferInstance
  funext γ
  have k2 := h2 γ
  have k3 := h3 γ
  simp only [MonoidHom.id_apply] at k2 k3
  rw [k2, k3, h0, h1]
  exact (hc _).symm
end sq
end CoefficientModuleHom
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace OperatorTransfer
def OpTr : Prop := ∀ (Λ Λ' 𝒢 X T : Type) [CommRing Λ] [CommRing Λ'] [Group 𝒢] [CommRing T] [Algebra Λ' T] (f : Λ →+* Λ')
  (e : 𝒢 →* 𝒢) (he : HeckeProjectionAwayFactor.Idem e) (K : Subgroup 𝒢) (L : Level Λ' 𝒢) (a : L.Act T) (r : MvPolynomial X Λ' →ₐ[Λ'] T)
  (o : X → MonoidAlgebra Λ 𝒢) (R : MvPolynomial X Λ) (z : MonoidAlgebra Λ 𝒢),
  HeckeProjectionAwayFactor.Fit he K L → (∀ x, ∀ g ∈ (o x).coeff.support, e g = 1) → (∀ g ∈ z.coeff.support, e g = 1) →
  (∀ x, MonoidAlgebra.mapRingHom 𝒢 f (o x) ∈ L.hecke) →
  (∀ x y, MonoidAlgebra.mapRingHom 𝒢 f (o x) * MonoidAlgebra.mapRingHom 𝒢 f (o y) -
    MonoidAlgebra.mapRingHom 𝒢 f (o y) * MonoidAlgebra.mapRingHom 𝒢 f (o x) ∈ L.ideal) →
  (∀ x, a.op (r (MvPolynomial.X x)) - MonoidAlgebra.mapRingHom 𝒢 f (o x) ∈ L.ideal) →
  ArithmeticGroupCohomology.polyOp o R - z ∈ (Level.triv Λ K).ideal → a.op (r (MvPolynomial.map f R)) - MonoidAlgebra.mapRingHom 𝒢 f z ∈ L.ideal
end OperatorTransfer
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialOperatorTransfer
theorem map_smul_ring {Λ Λ' 𝒢 : Type} [CommRing Λ] [CommRing Λ'] [Group 𝒢] (f : Λ →+* Λ') (c : Λ)
    (x : MonoidAlgebra Λ 𝒢) : MonoidAlgebra.mapRingHom 𝒢 f (c • x) = f c • MonoidAlgebra.mapRingHom 𝒢 f x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  show MonoidAlgebra.mapRingHom 𝒢 f (MonoidAlgebra.single 1 c) = MonoidAlgebra.single 1 (f c)
  simp
theorem map_polyOp {Λ Λ' 𝒢 X : Type} [CommRing Λ] [CommRing Λ'] [Group 𝒢] (f : Λ →+* Λ')
    (o : X → MonoidAlgebra Λ 𝒢) (R : MvPolynomial X Λ) :
    MonoidAlgebra.mapRingHom 𝒢 f (ArithmeticGroupCohomology.polyOp o R) =
      ArithmeticGroupCohomology.polyOp (fun x => MonoidAlgebra.mapRingHom 𝒢 f (o x)) (MvPolynomial.map f R) := by
  unfold ArithmeticGroupCohomology.polyOp
  rw [map_sum]
  calc _ = ∑ d ∈ R.support, MvPolynomial.coeff d (MvPolynomial.map f R) •
        (d.support.toList.map fun i => MonoidAlgebra.mapRingHom 𝒢 f (o i) ^ d i).prod := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_smul_ring, CompatibilityTheory.MvPolynomial.coeff_map, map_list_prod, List.map_map]
        congr 2
        refine List.map_congr_left fun i _ => ?_
        simp
    _ = _ := (Finset.sum_subset (MvPolynomial.support_map_subset f R) fun d _ hd => by
        rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hd, zero_smul]).symm
def comp {Λ' 𝒢 A T : Type} [CommRing Λ'] [Group 𝒢] [CommRing A] [Algebra Λ' A] [CommRing T] [Algebra Λ' T]
    {L : Level Λ' 𝒢} (a : L.Act T) (r : A →ₐ[Λ'] T) : L.Act A where
  op t := a.op (r t)
  mem t := a.mem _
  add s t := by rw [map_add]; exact a.add _ _
  mul s t := by rw [map_mul]; exact a.mul _ _
  alg s := by rw [AlgHom.commutes]; exact a.alg s
theorem op_tr : OperatorTransfer.OpTr := by
  intro Λ Λ' 𝒢 X T _ _ _ _ _ f e he K L a r o R z hF ho hz hm hc ha hR
  have h1 := HeckeProjectionAwayFactor.phi_op f hF hR hz
  have hs : ∀ g ∈ (ArithmeticGroupCohomology.polyOp o R).coeff.support, e g = 1 := fun g hg =>
    (ArithmeticGroupCohomology.actMk Λ 𝒢 X (Level.triv Λ K)).2.2.1 o e.ker (fun x g hg => MonoidHom.mem_ker.2 (ho x g hg)) R g hg
  rw [HeckeProjectionAwayFactor.phi_fix he f _ hs, map_polyOp] at h1
  obtain ⟨b, hb1, hb2⟩ := (ArithmeticGroupCohomology.actMk Λ' 𝒢 X L).1 _ hm hc
  have h2 := (ArithmeticGroupCohomology.actMk Λ' 𝒢 X L).2.1 (comp a r) b (fun x => by rw [hb2]; exact ha x) (MvPolynomial.map f R)
  rw [hb1] at h2
  have h3 := add_mem h2 h1
  convert h3 using 1
  show _ = a.op (r _) - _ + _
  abel
end PolynomialOperatorTransfer
end AutomorphicCohomology
end
end
