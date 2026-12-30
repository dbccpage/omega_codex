import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.LeadingDigits.NearestFlag
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.LeadingDigits.Circle
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Carries

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Projection
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function MeasureTheory ProbabilityTheory
variable {L : Lin} [World L] {ℓ N n : ℕ} {α : Type} (R : Digits L ℓ) {S T V : Finset Digit} {K K' : Control ℓ Digit} {k : State ℓ → α}
  {x x' z f : State ℓ → UnitAddCircle} {γ : Gate Digit (Fin ℓ)} {ε : ℝ}

def seen (N : ℕ) (T : Finset Digit) (z : State ℓ → UnitAddCircle) : L.SubspaceFlag := R.flag fun ω => (T.restrict ω, lead (ℓ ^ N) (z ω))

theorem on_ones (T : Finset Digit) : (R.q (ones T)).In (On (R.site '' T) ·) := by simpa using R.on_q (ones T)

def proj (N : ℕ) (T : Finset Digit) (z : State ℓ → UnitAddCircle) : L.SubspaceFlag := (exists_nearest (on_ones R T) (seen R N T z)).choose

theorem nearest (N) (T : Finset Digit) (z) : Nearest (R.site '' T) (R.q (ones T)) (seen R N T z) (proj R N T z) := Exists.choose_spec _

def err (N : ℕ) (K : Control ℓ Digit) (ε : ℝ) : ℝ := 2 * √(N + 6) * (2 * ((ℓ ^ N : ℕ) * (2 * ε + K.U⁻¹))) ^ (3⁻¹ : ℝ)

variable [l : Fact (1 < ℓ)]

theorem varies_pair (h : VariesOn N k x) (t : DependsOn k S) (s : DependsOn x S) (D : Disjoint S T) (d : DependsOn f T) :
    VariesOn N (fun ω => (T.restrict ω, k ω)) fun ω => x ω + f ω :=
  (h.apart ⟨S, t⟩ t s ((dependsOn_digits T).mono (Finset.disjoint_coe.2 D).subset_compl_left)).add ⟨T, d⟩
    fun _ _ e => d (restrict_eq_iff_eqOn.1 congr($e.1))

theorem varies (h : IsVariable N x) (s : DependsOn x S) (D : Disjoint S T) (d : DependsOn f T) : VariesOn N T.restrict fun ω => x ω + f ω :=
  (varies_pair h (fun _ _ _ => rfl) s D d).of_factors fun _ _ => congrArg Prod.fst

omit l in
theorem dependsOn_add (s : DependsOn x S) (d : DependsOn f T) :
    DependsOn (fun ω => (T.restrict ω, lead (ℓ ^ N) (x ω + f ω))) (S ∪ T : Set Digit) := fun _ _ e => by
  simp only [s (eqOn_union.1 e).1, d (eqOn_union.1 e).2, dependsOn_digits T (eqOn_union.1 e).2]

def cut (N : ℕ) (K : Control ℓ Digit) (x : State ℓ → UnitAddCircle) : L.SubspaceFlag := proj R N K.digits fun ω => x ω + K.offset ω

theorem seen_gate (v : VariesOn N T.restrict z) (e : ∀ a b, T.restrict (γ.1 a) = T.restrict (γ.1 b) ↔ T.restrict a = T.restrict b) :
    R.gate γ⁻¹ • seen R N T z = seen R N T fun ω => z (γ.1 ω) := (R.flag_comp_eq_gate_inv_smul (v.reads (.digits T)) γ).symm.trans (R.flag_congr (by simp [e]))

theorem proj_gate (v : VariesOn N T.restrict z) (g : GateOn T γ.1) : proj R N T (fun ω => z (γ.1 ω)) = proj R N T z := by
  have e {w : L.SubspaceFlag} (m : w.In (Off (R.site '' T))) : d2 (seen R N T fun ω => z (γ.1 ω)) (w + R.q (ones T)) = d2 (seen R N T z) (w + R.q (ones T)) := by
    rw [← d2_aut (R.gate γ), ← seen_gate R v (by simp [restrict_eq_iff_eqOn, g.eqOn]), aut_add, R.gate_smul_q_of_const_on g (by simp +contextual),
      Aut.smul_flag_eq_self (y := w) (R.on_gate g) fun t => (m t).2]; simp
  have a := nearest R N T z; have b := nearest R N T fun ω => z (γ.1 ω)
  exact b.eq a.off (le_antisymm (by simpa only [e a.off, e b.off] using a.le b.off) (b.le a.off))

theorem d2_proj_le (s : DependsOn x S) (D : Disjoint S K.digits) (v : VariesOn N T.restrict fun ω => x ω + K.offset ω) (v' : VariesOn N T.restrict z)
    (e : ∀ ω, dist (z ω) (x ω + K.offset ω) ≤ ε) : d2 (proj R N T fun ω => x ω + K.offset ω) (proj R N T z) ≤ err N K ε :=
  ((nearest ..).d2_le (nearest ..)).trans <| R.readings.d2_pair_le_of_rare (v.reads (.digits T)) (v'.reads (.digits T)) (by simp)
    (unif_lead_ne K _ ⟨S, s⟩ (s.mono (Finset.disjoint_coe.2 D).subset_compl_right) e)

variable (h : IsVariable N x) (s : DependsOn x S) (D : Disjoint S K.digits)
include h s D

theorem reads_seen : Reads (fun ω => (K.digits.restrict ω, lead (ℓ ^ N) (x ω + K.offset ω))) (K.digits.card + N) :=
  (varies h s D K.dependsOn_offset).reads (.digits _)

theorem on_seen : (seen R N K.digits fun ω => x ω + K.offset ω).In (On (R.site '' (S ∪ K.digits)) ·) :=
  R.on_flag (reads_seen h s D) (dependsOn_add s K.dependsOn_offset)

theorem on_cut : (cut R N K x).In (On (R.site '' S) ·) := fun t =>
  On.mono (On.inter (S := R.site '' (S ∪ K.digits)) ((nearest ..).sites (on_seen R h s D) (image_mono subset_union_right) (to_countable _) t)
    ((nearest ..).off t).2) (by grind)

theorem seen_add (r : Reads k n) (t : DependsOn k T) (d : Disjoint (S ∪ K.digits : Set Digit) T) :
    ∃ m, let y ω := ((K.digits.restrict ω, lead (ℓ ^ N) (x ω + K.offset ω)), k ω)
      Reads y m ∧ R.flag y = seen R N K.digits (fun ω => x ω + K.offset ω) + R.flag k :=
  have p := (reads_seen h s D).pair r (dependsOn_add s K.dependsOn_offset) (t.mono d.subset_compl_left)
  ⟨_, p, (R.flag_indep (reads_seen h s D) r p).1⟩

theorem d2_cut_proj (a : Disjoint S T) (b : Disjoint K.digits T) (t : DependsOn f T) :
    d2 (cut R N K x) (proj R N (K.digits ∪ T) fun ω => x ω + (K.offset ω + f ω)) ≤ err N K K.U⁻¹ := by
  have d : Disjoint (S ∪ K.digits : Set Digit) T := by simp [a, b]
  have v {f} := varies (T := K.digits ∪ T) (f := f) h s (by simp [D, a])
  have n := (nearest ..).add_idle (on_seen R h s D) (image_mono subset_union_right) (to_countable _) (on_ones R T) (R.disjoint_sites d)
  obtain ⟨_, -, e⟩ := seen_add R h s D (.digits T) (dependsOn_digits T) d
  rw [← image_union, ← Finset.coe_union, ← R.q_add, ← ones_union b, ← R.flag_digits T, ← e,
    R.flag_congr (k' := fun ω => ((K.digits ∪ T).restrict ω, lead (ℓ ^ N) (x ω + K.offset ω))) (by simp [restrict_eq_iff_eqOn]; tauto)] at n
  choose j near using Motives.Digit.exists_round (ℓ ^ K.digits.card)
  obtain ⟨δ, g, w, e⟩ := K.exists_add (dependsOn_map t (-j ·)) b.symm
  have u := v (f := fun ω => K.offset ω + f ω) (by simpa using dependsOn_map (dependsOn_union K.dependsOn_offset t) fun a => a.1 + a.2)
  rw [cut, n.unique (nearest ..), ← proj_gate R u (g.mono (by simp))]
  refine d2_proj_le R s D (v (K.dependsOn_offset.mono (by simp))) ((u.comp δ).of_factors fun _ _ => ?_) fun ω => ?_
  · simp only [restrict_eq_iff_eqOn]; exact (g.mono (by simp)).eqOn.1
  rw [e, s fun i m => w ω i (Finset.disjoint_left.1 D m), t fun i m => w ω i (Finset.disjoint_right.1 b m)]
  simpa [add_assoc, Control.U, dist_eq_norm_neg_add] using (dist_comm ..).trans_le (near (f ω))

theorem d2_cut_cut (a : Disjoint S K'.digits) (b : Disjoint K.digits K'.digits) : d2 (cut R N K x) (cut R N K' x) ≤ err N K K.U⁻¹ + err N K' K'.U⁻¹ := by
  grw [← d2_cut_proj R h s D a b K'.dependsOn_offset, ← d2_cut_proj R h s a D b.symm K.dependsOn_offset, d2_comm (cut R N K' x)]
  simpa only [Finset.union_comm K'.digits, add_comm (K'.offset _)] using d2_triangle ..

theorem mean_cut : (cut R N K x).mean = 0 := by simpa [cut] using (nearest R ..).mean_eq.symm.trans (R.mean_flag (reads_seen h s D))

theorem gate_cut (g : GateOn S γ.1) : R.gate γ • cut R N K x = cut R N K (x ∘ γ⁻¹.1) := by
  have d := Finset.disjoint_coe.2 D
  have g' : GateOn S γ⁻¹.1 := g.inv
  have l := (R.disjoint_sites d).subset_compl_right
  have e := seen_gate R (γ := γ⁻¹) (varies h s D K.dependsOn_offset) (by simp only [g'.fix (dependsOn_digits _) d.symm, implies_true])
  simp only [inv_inv, g'.fix K.dependsOn_offset d.symm] at e
  have n := e ▸ (nearest R ..).aut (On.mono (R.on_gate g) l) (map_inv R.gate γ ▸ On.mono (R.on_gate g') l)
  exact n.unique (nearest ..)

theorem cut_near : d2 (cut R N K x) (R.flag fun ω => lead (ℓ ^ N) (x ω)) ≤ 2 * √2 := by
  have v : VariesOn N K.digits.restrict x := by simpa using varies (f := 0) h s D fun _ _ _ => rfl
  have o : (1 : ℝ) < ℓ := mod_cast l.out
  refine ((nearest ..).d2_le (.self (on_ones R _) fun t =>
    ⟨R.neutral_flag h.reads_lead t, On.compl (R.on_flag h.reads_lead (dependsOn_map s _) t) (R.disjoint_sites (mod_cast D.symm))⟩)).trans ?_
  rw [add_comm, ← R.flag_digits, ← (v.flag _ (.digits _)).1]
  refine (R.d2_flag_le_of_carry (reads_seen h s D) (v.reads (.digits _)) (fun ω => carry_mem (ℓ ^ N) (x ω) (K.offset ω)) fun a b e => ?_).trans ?_
  · rw [Prod.mk.injEq] at e; simp [e, K.dependsOn_offset (restrict_eq_iff_eqOn.1 e.1)]
  gcongr; linarith [Real.logb_self_eq_one o, Real.logb_le_logb_of_le o (x := ({0, 1} : Finset (ZMod (ℓ ^ N))).card) (y := ℓ) (by simp)
    (mod_cast Finset.card_le_two.trans l.out)]

theorem cost_cut {φ} (Y : IsYoung φ) : cost φ (cut R N K x) 0 ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 N := by
  have v := varies h s D K.dependsOn_offset
  grw [cut, (nearest ..).cost_le Y, ← R.law_flag v.reads_lead, ← cost_differenceMean_zero _ Y.continuous.measurable, ← Y.cost_differenceMean_add_le _ 0 (R.q (ones K.digits)),
    seen, (v.flag _ (.digits _)).1]
  simp [add_comm]

theorem d2_cut_le (h' : IsVariable N x') (s' : DependsOn x' S) (e : ∀ ω, dist (x ω) (x' ω) ≤ ε) : d2 (cut R N K x) (cut R N K x') ≤ err N K ε :=
  d2_proj_le R s D (varies h s D K.dependsOn_offset) (varies h' s' D K.dependsOn_offset) (by simpa [dist_comm] using e)

theorem pair_cut_nonneg (r : Reads k n) (t : DependsOn k S) (v : VariesOn N k x) : 0 ≤ pair (cut R N K x) (R.flag k) := by
  have d := Finset.disjoint_coe.2 D
  have m : (R.flag k).In (Off (R.site '' K.digits)) := fun u => ⟨R.neutral_flag r u, On.compl (R.on_flag r t u) (R.disjoint_sites d.symm)⟩
  have n := nearest R N K.digits fun ω => x ω + K.offset ω
  have p := (varies_pair v t s D K.dependsOn_offset).reads ((Reads.digits _).pair r (dependsOn_digits _) (t.mono d.subset_compl_right))
  rw [add_right_comm] at p
  simpa [cut, seen, (factors_off _).pair_add_left n.off n.on m, (R.flag_indep (reads_seen h s D) r (p.congr (by simp; tauto))).2] using n.le_pair m

theorem carry_cut {f : α → UnitAddCircle} (r : Reads k n) (t : DependsOn k T) (a : Disjoint S T) (b : Disjoint T K.digits) (g : GateOn V γ.1)
    (c : Disjoint V K.digits) (H : ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) (fine : ∀ ω, ∃ j : ZMod (ℓ ^ K.digits.card), j.toAddCircle = f (k ω)) :
    R.gate γ • (cut R N K x + R.flag k) = cut R N K x + R.flag k := by
  have d : Disjoint (S ∪ K.digits : Set Digit) T := by simp [a, b.symm]
  replace c := Finset.disjoint_coe.2 c
  have l := (R.disjoint_sites c).subset_compl_right
  obtain ⟨δ, G, w, e⟩ := K.exists_add (dependsOn_map t fun a => invFun ZMod.toAddCircle (f a)) b
  simp only [invFun_eq (fine _)] at e
  have dx ω := s fun i m => w ω i (Finset.disjoint_left.1 D m)
  have dk ω := t fun i m => w ω i (Finset.disjoint_left.1 b m)
  have o (a b) : K.digits.restrict a = K.digits.restrict b ↔ K.offset a = K.offset b := restrict_eq_iff_eqOn.trans K.offset_eq.symm
  have n := (nearest ..).add (on_seen R h s D) (image_mono subset_union_right) (to_countable _)
    (fun u => ⟨R.neutral_flag r u, On.compl (R.on_flag r t u) (R.disjoint_sites d)⟩) (R.mean_flag r)
  have fix : R.gate δ⁻¹ • (cut R N K x + R.flag k + R.q (ones K.digits)) = cut R N K x + R.flag k + R.q (ones K.digits) := by
    have p := r.pair (.digits K.digits) t ((dependsOn_digits _).mono (Finset.disjoint_coe.2 b).subset_compl_left)
    have d : Disjoint (S : Set Digit) (T ∪ K.digits) := by simp [a, D]
    rw [← R.flag_digits, (R.factors d).add_assoc (on_cut R h s D) (R.on_flag r (t.mono (by simp))) (R.on_flag (.digits _) ((dependsOn_digits _).mono (by simp))),
      ← (R.flag_indep r (.digits _) p).1, aut_add, R.gate_eq_self (γ := δ⁻¹) G.inv (on_cut R h s D) d, ← R.flag_comp_eq_gate_inv_smul p]
    exact congrArg _ (R.flag_congr (by simp +contextual [dk, o, e]))
  obtain ⟨_, p, y⟩ := seen_add R h s D r t d
  rw [← y] at n
  refine (inv_smul_eq_iff.1 <| (n.aut (map_inv R.gate γ ▸ On.mono (R.on_gate (γ := γ⁻¹) g.inv) l) (On.mono (R.on_gate g) l)).eq n.off ?_).symm
  conv_rhs => rw [← d2_aut (R.gate γ), aut_add, smul_inv_smul, smul_inv_smul, R.gate_eq_self g (on_ones R _) c.symm, ← d2_aut (R.gate δ⁻¹)]
  refine congrArg₂ _ ?_ fix.symm
  rw [← map_inv, ← R.flag_comp_eq_gate_inv_smul p, ← R.flag_comp_eq_gate_inv_smul p]
  exact R.flag_congr (by simp +contextual [H, dk, dx, o, e, g.fix K.dependsOn_offset c.symm, add_assoc, add_comm (f _)])

end GaussianFoundations.SlidingFunctions.Projection
