import Gln.GaussianModel.RankTwo.Lift.Basic.AmbientMonoid

noncomputable section

namespace RankTwoForms.Lift

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N M F : Amb K P} {S T : Set Site} {X Y Γ : K.Mod Unit} {θ a : ℝ} {i : Bool}

namespace Kit.Data

section

variable {𝒦 : Kit.Data K P}

structure Rod (𝒦 : Kit.Data K P) (i : Bool) (a : ℝ) (F : Amb K P) : Prop where
  plain : 𝒦.Plain F
  gen : F.gen = 0
  deg : F.deg i = a
  deg' : F.deg (!i) = 0

theorem Rod.tot (h : 𝒦.Rod i a F) : F.tot = a := by simp [F.tot_eq i, h.deg, h.deg']

theorem plain_of_basic (h : 𝒦.Basic N) : 𝒦.Plain N := .of (.inl h)

theorem plain_of_isConst (h : N.IsConst) : 𝒦.Plain N := .of (.inr h)

theorem Late.plain : 𝒦.Late N → 𝒦.Plain N := fun ⟨_, _, t, m, _, d, e⟩ => e ▸ (plain_of_basic t).mul m d

theorem Late.gen_pos : 𝒦.Late N → 0 < N.gen := by rintro ⟨T, M, -, -, g, -, rfl⟩; simp only [Amb.mul_gen]; omega

theorem positiveFrame_of_basic_of_gen_pos (h : 𝒦.Basic N) (g : 0 < N.gen) : 𝒦.Late N := ⟨N, 1, h, .one, g, by simp, by simp⟩

theorem Late.mul (n : 𝒦.Late N) (m : 𝒦.Plain M) (g : M.gen < N.gen) (d : Disjoint N.sites M.sites) : 𝒦.Late (N * M) := by
  obtain ⟨T, R, t, r, l, e, rfl⟩ := n
  simp only [Amb.mul_sites, Amb.mul_gen] at d g
  exact ⟨T, R * M, t, r.mul m (by sites), by simp only [Amb.mul_gen]; omega, by simp only [Amb.mul_sites]; sites, (mul_assoc ..).symm⟩

theorem Late.mul' (n : 𝒦.Late N) (m : 𝒦.Plain M) (g : M.gen < N.gen) (d : Disjoint M.sites N.sites) : 𝒦.Late (M * N) :=
  mul_comm N M ▸ n.mul m g d.symm

theorem Late.frame (n : 𝒦.Late N) (s : N.size ≤ 𝒦.H) : 𝒦.Frame N := ⟨n, s⟩

theorem Frame.plain (n : 𝒦.Frame N) : 𝒦.Plain N := n.late.plain

theorem Frame.size_le (n : 𝒦.Frame N) : N.size ≤ 𝒦.H := n.size

theorem Frame.mul_const (n : 𝒦.Frame N) (m : M.IsConst) (d : Disjoint N.sites M.sites) : 𝒦.Frame (N * M) :=
  (n.late.mul (plain_of_isConst m) (m.gen ▸ n.late.gen_pos) d).frame (by simpa [m.size] using n.size_le)

theorem zero_le (h : 0 ≤ θ) : 𝒦.zero N θ ≤ N.source := sup_le (twist_le _ h) inf_le_left

theorem twist_le_zero (𝒦 : Kit.Data K P) (N θ) : twist θ N.source ≤ 𝒦.zero N θ := le_sup_left

end

variable {𝒦 : Kit K P}

theorem Plain.valid (h : 𝒦.Plain N) : N.Valid := h.valid_of fun _ h => h.elim 𝒦.valid (·.1)

theorem Late.valid (h : 𝒦.Late N) : N.Valid := h.plain.valid

theorem Frame.valid (h : 𝒦.Frame N) : N.Valid := h.plain.valid

theorem Rod.valid (h : 𝒦.Rod i a N) : N.Valid := h.plain.valid

theorem Frame.lies_zero (h : 𝒦.Frame N) (θ) : Lies N.sites (𝒦.zero N θ) := by unfold zero; sites [h.valid.lies, 𝒦.rel_on h]

theorem Frame.jet_le (h : 𝒦.Frame N) (t : 1 ≤ θ) : 𝒦.jet N θ ≤ N.source := (𝒦.jet_mem h t).2

theorem Plain.exists_split (h : 𝒦.Plain N) (i) : ∃ M F, 𝒦.Plain M ∧ 𝒦.Rod i (N.deg i) F ∧ M.deg i = 0 ∧ Disjoint M.sites F.sites ∧ M * F = N := by
  obtain ⟨M, F, m, f, d, rfl⟩ := h.split (·.deg i = 0)
  have z : M.deg i = 0 := m.deg_eq_zero fun _ h => h.2
  have b {N} (h : (𝒦.Basic N ∨ N.IsConst) ∧ ¬N.deg i = 0) : 𝒦.Basic N := h.1.resolve_right fun c => h.2 (c.deg i)
  have t {N} (h : (𝒦.Basic N ∨ N.IsConst) ∧ ¬N.deg i = 0) : N.deg (!i) = 0 := by simpa [N.vol_eq i, h.2] using 𝒦.thin (b h)
  refine ⟨M, F, m.mono fun _ h => h.1, ⟨f.mono fun _ h => h.1, ?_, by simp [z], f.deg_eq_zero fun _ => t⟩, z, d, rfl⟩
  exact Nat.le_zero.1 (f.gen_le fun N h => not_lt.1 fun g => h.2 (by simpa [N.tot_eq i, t h] using 𝒦.base (b h) g))

theorem Late.exists_split (h : 𝒦.Late N) (i) : ∃ M F, 𝒦.Late M ∧ 𝒦.Rod i (N.deg i) F ∧ M.deg i = 0 ∧ Disjoint M.sites F.sites ∧ M * F = N := by
  obtain ⟨T, R, t, r, l, e, rfl⟩ := h
  obtain ⟨M, F, m, f, z, d, rfl⟩ := r.exists_split i
  have o : T.deg i = 0 := le_antisymm (((𝒦.valid t).deg_le_tot i).trans (𝒦.base t (by omega)).le) ((𝒦.valid t).deg_nonneg i)
  simp only [Amb.mul_sites, Amb.mul_gen] at e l
  exact ⟨T * M, F, ⟨T, M, t, m, by omega, by sites, rfl⟩, by simpa [o] using f, by simp [o, z], by simp only [Amb.mul_sites]; sites, mul_assoc ..⟩

end Kit.Data

namespace Auto

open Kit.Data

variable {𝒦 : Kit K P} {𝒟 : Kit.Data K P} {z : P}

theorem basic (h : 𝒦.Basic N) : N.Valid := 𝒦.valid h
grind_pattern basic => 𝒦.Basic N
theorem plain {p : Amb K P → Prop} (_ : Amb.Prod p N) : 𝒦.Plain N → N.Valid := Plain.valid
grind_pattern plain => Amb.Prod p N, 𝒦.toData
theorem late (h : 𝒦.Late N) : N.Valid := h.valid
grind_pattern late => 𝒦.Late N
theorem frame (h : 𝒦.Frame N) : N.Valid := h.valid
grind_pattern frame => 𝒦.Frame N
theorem rod (h : 𝒦.Rod i a N) : N.Valid := h.valid
grind_pattern rod => 𝒦.Rod i a N
theorem isConst (h : N.IsConst) : N.Valid := h.1
grind_pattern isConst => N.IsConst
theorem source (h : N.Valid) : Lies N.sites N.source := h.lies
grind_pattern source => N.source
theorem kernel (h : N.Valid) : On N.sites (N.kernel z) := h.kernel_on z
grind_pattern kernel => N.kernel z
theorem rel (h : 𝒦.Frame N) : On N.sites (𝒦.rel N) := 𝒦.rel_on h
grind_pattern rel => 𝒦.rel N
theorem zero (h : 𝒦.Frame N) : Lies N.sites (𝒦.zero N θ) := h.lies_zero θ
grind_pattern zero => 𝒦.zero N θ
theorem jet (h : 𝒦.Frame N) (t : 1 ≤ θ) : Lies N.sites (𝒦.jet N θ) := 𝒦.jet_lies h t
grind_pattern jet => 𝒦.jet N θ
theorem general {𝒥} (h : IsGeneral 𝒥 S T X Γ) : Disjoint S T ∧ Lies (S ∪ T) Γ := ⟨h.disjoint, h.lies⟩
grind_pattern general => IsGeneral 𝒥 S T X Γ

macro_rules | `(tactic| sites) => `(tactic| sites using [usr Lies.misses_product, usr Lies.misses_smul, usr Lies.misses_mul, usr Lies.misses_one,
  usr Lies.misses_summands, usr Lies.summands, usr Lies.misses_finsetProd, usr Auto.basic, usr Auto.plain, usr Auto.late,
  usr Auto.frame, usr Auto.rod, usr Auto.isConst, usr Auto.source, usr Auto.kernel, usr Auto.rel, usr Auto.zero, usr Auto.jet, usr Auto.general,
  = Amb.mul_sites, = Amb.mul_source, = Amb.mul_kernel, = Amb.const_sites, = Amb.const_source, = Amb.const_kernel, = Amb.one_sites, = Amb.one_source])

theorem num_valid (h : N.Valid) : 0 ≤ N.deg true ∧ 0 ≤ N.deg false ∧ N.tot ≤ N.size := ⟨h.deg_nonneg _, h.deg_nonneg _, N.tot_le_size⟩
grind_pattern num_valid => N.Valid
theorem num_nonneg (h : N.Valid) : 0 ≤ N.deg i := h.deg_nonneg _
grind_pattern num_nonneg => N.Valid, N.deg i
theorem num_deg : N.tot = N.deg i + N.deg (!i) := N.tot_eq i
grind_pattern num_deg => N.deg i
theorem num_tot : N.tot = N.deg true + N.deg false := rfl
grind_pattern num_tot => N.tot
theorem num_count : N.size = N.tot + N.count := rfl
grind_pattern num_count => N.count
theorem num_basic (h : 𝒦.Basic N) : N.size = N.tot + 1 := by simp [Amb.size, 𝒦.count h]
grind_pattern num_basic => 𝒦.Basic N
theorem gen_pos_of_positiveFrame (h : 𝒟.Late N) : 0 < N.gen := h.gen_pos
grind_pattern gen_pos_of_positiveFrame => 𝒟.Late N
theorem num_frame (h : 𝒟.Frame N) : 0 < N.gen ∧ N.size ≤ 𝒟.H := ⟨h.late.gen_pos, h.size⟩
grind_pattern num_frame => 𝒟.Frame N
theorem gen_eq_zero_and_deg_eq_and_tot_eq (h : 𝒟.Rod i a N) : N.gen = 0 ∧ N.deg i = a ∧ N.tot = a := ⟨h.gen, h.deg, h.tot⟩
grind_pattern gen_eq_zero_and_deg_eq_and_tot_eq => 𝒟.Rod i a N
theorem num_const (h : N.IsConst) : N.gen = 0 ∧ N.size = 0 := ⟨h.gen, h.size⟩
grind_pattern num_const => N.IsConst
theorem one_le_H_and_eta_pos : 1 ≤ 𝒦.H ∧ 0 < 𝒦.η := ⟨𝒦.one_le, 𝒦.η_pos⟩
grind_pattern one_le_H_and_eta_pos => 𝒦.toData

syntax (name := degsTactic) &"degs" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| degs [$ts,*]) => `(tactic| (($[have := $ts:term];*); degs))
  | `(tactic| degs) => `(tactic| first
    | with_reducible assumption
    | positivity
    | grind -ring -ac -order -ext -funext -mbtc -verbose (ematch := 30) (gen := 30) (splits := 30) only [usr Auto.basic,
        usr Auto.plain, usr Auto.late, usr Auto.frame, usr Auto.rod, usr Auto.isConst, usr num_valid, usr num_nonneg, usr num_deg, usr num_tot,
        usr num_count, usr num_basic, usr gen_pos_of_positiveFrame, usr num_frame, usr gen_eq_zero_and_deg_eq_and_tot_eq, usr num_const, usr one_le_H_and_eta_pos, = Amb.mul_size, = Amb.mul_tot,
        = Amb.mul_deg, = Amb.mul_gen, = Amb.const_size, = Amb.const_deg, = Amb.const_gen, = Amb.one_size, = Amb.one_deg, = Amb.one_gen,
        = Set.mem_Icc, = Nat.max_def])

theorem mul_le (l : X ≤ N.source) (l' : Y ≤ M.source) (a : Apart X Y) (b : Apart (X ⊔ N.source) M.source) (c : Apart X M.source) :
    X * Y ≤ (N * M).source := mul_le_mul_of_apart l l' a c (by rwa [sup_eq_right.2 l] at b)

theorem le_const (l : X ≤ Γ) : X ≤ (Amb.const S Γ : Amb K P).source := l

theorem twist_le (l : X ≤ N.source) (t : 0 ≤ θ) : twist θ X ≤ N.source := (ValuedField.twist_le _ t).trans l

theorem source_le (l : N.source * M.source ≤ F.source) : (N * M).source ≤ F.source := l

theorem const_le (l : Γ ≤ F.source) : (Amb.const S Γ : Amb K P).source ≤ F.source := l

theorem general_le {𝒥} (h : IsGeneral 𝒥 S T X Γ) (l : X ≤ Y) : Γ ≤ Y := h.le.trans l

theorem mul_condition_of_gen_lt_of_disjoint (g : M.gen < N.gen) (n : 𝒟.Late N) (m : 𝒟.Plain M) (d : Disjoint N.sites M.sites) : 𝒟.Late (N * M) := n.mul m g d

theorem is_valid (h : N.Valid) : N.Valid := h
theorem is_le (h : X ≤ N.source) : X ≤ N.source := h
theorem is_prod {p} (h : Amb.Prod p N) : Amb.Prod p N := h
theorem positiveFrame_self (h : 𝒟.Late N) : 𝒟.Late N := h
theorem is_frame (h : 𝒟.Frame N) : 𝒟.Frame N := h
theorem is_countable (h : S.Countable) : S.Countable := h

macro "hyp" : tactic => `(tactic| with_reducible first
  | assumption
  | solve_by_elim -exfalso -symm -intro -constructor (transparency := .reducible) (maxDepth := 2) only [*])

syntax (name := ambTactic) &"amb" (" [" term,* "]")? : tactic

syntax "source_step" "(" tactic ")" : tactic

macro_rules | `(tactic| source_step ($t)) => `(tactic| first
  | hyp
  | with_reducible exact le_rfl
  | with_reducible exact bot_le
  | (with_reducible apply sup_le) <;> source_step ($t)
  | (with_reducible apply inf_le_of_left_le); source_step ($t)
  | (with_reducible apply inf_le_of_right_le); source_step ($t)
  | (with_reducible apply Auto.mul_le); source_step ($t); source_step ($t); sites; sites; sites
  | (with_reducible apply Auto.le_const); source_step ($t)
  | (with_reducible apply Auto.source_le); source_step ($t)
  | (with_reducible apply Auto.const_le); source_step ($t)
  | (with_reducible apply Auto.twist_le); source_step ($t); degs
  | (with_reducible apply Kit.Data.zero_le); degs
  | (with_reducible apply Frame.jet_le); amb; degs
  | (with_reducible apply Auto.general_le); (with_reducible assumption); source_step ($t)
  | (with_reducible apply le_trans); (with_reducible assumption); $t:tactic
  | with_reducible solve_by_elim -exfalso -symm -intro -constructor (transparency := .reducible) (maxDepth := 4) only [*, le_trans, IsGeneral.le])

macro "in_source" : tactic => `(tactic| source_step (source_step (source_step (source_step (fail)))))

macro "plain_hyp" : tactic => `(tactic| first
  | hyp
  | (with_reducible apply Frame.plain); hyp
  | (with_reducible apply Late.plain); hyp
  | (with_reducible apply Rod.plain); hyp
  | (with_reducible apply plain_of_basic); hyp)

macro_rules
  | `(tactic| amb [$ts,*]) => `(tactic| (($[have := $ts:term];*); amb))
  | `(tactic| amb) => `(tactic| focus first
    | hyp
    | (with_reducible intro _); amb
    | (with_reducible apply And.intro) <;> amb
    | (with_reducible apply is_valid); first
      | (with_reducible apply Plain.valid); plain_hyp; done
      | (with_reducible apply Amb.IsConst.valid); hyp
      | (with_reducible apply Amb.Valid.mul); amb; amb; sites
      | with_reducible exact Amb.Valid.one
    | (with_reducible apply is_le); in_source
    | (with_reducible apply is_prod); first
      | plain_hyp; done
      | (with_reducible apply plain_of_isConst); hyp
      | (with_reducible apply Amb.Prod.mul); amb; amb; sites
      | with_reducible exact Amb.Prod.one
    | (with_reducible apply positiveFrame_self); first
      | (with_reducible apply Frame.late); hyp
      | (with_reducible apply mul_condition_of_gen_lt_of_disjoint); degs; amb; amb; sites
      | (with_reducible apply Late.mul'); amb; amb; degs; sites
      | (with_reducible apply positiveFrame_of_basic_of_gen_pos); hyp; degs
    | (with_reducible apply Late.frame); amb; degs
    | (with_reducible apply is_countable); first
      | (with_reducible apply Set.Countable.union) <;> amb
      | (with_reducible apply Set.countable_iUnion); amb
      | (with_reducible apply Amb.Valid.countable); amb
      | (with_reducible apply @IsGeneral.countable _ (_) (_)); (with_reducible assumption); done
      | with_reducible exact Set.countable_empty
    | (with_reducible apply Amb.IsConst.mul); amb; amb; sites
    | with_reducible exact Amb.IsConst.one
    | sites; done
    | degs
    | fail "amb could not prove this goal")

macro_rules | `(tactic| gcongr_discharger) => `(tactic| first
  | (with_reducible apply is_valid); amb
  | (with_reducible apply is_frame); amb
  | (with_reducible apply is_le); in_source)

end Auto

end RankTwoForms.Lift
