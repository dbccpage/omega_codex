import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.MaximumOnLine
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.GenericMargin

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set Matrix Function
open MvPolynomial (aeval)
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {m : ℕ} {ι : Type} {M : Axes m} {U : Set (Pt (m + 1))} {x z : Pt (m + 1)} {F : MvPolynomial ι ℤ}

section
variable {E : Type} [NormedField E] [IsUltrametricDist E] [i : Algebra ℤ E] {s t : ι → E}

theorem unit_congr [Finite ι] (F : MvPolynomial ι ℤ) (a : ∀ i, ‖s i‖₊ ≤ 1) (l : ∀ i, ‖s i - t i‖₊ < 1) : 1 ≤ ‖aeval s F‖₊ ↔ 1 ≤ ‖aeval t F‖₊ := by
  obtain rfl := Subsingleton.elim i (Ring.toIntAlgebra E); exact (Akin.of_lt (aeval_lt F a l)).ge_iff

theorem unit_of_dvd {G} (h : F ∣ G) (a : ∀ i, ‖s i‖₊ ≤ 1) (l : 1 ≤ ‖aeval s G‖₊) : 1 ≤ ‖aeval s F‖₊ := by
  obtain rfl := Subsingleton.elim i (Ring.toIntAlgebra E); exact l.trans (le_of_dvd h a)

end

theorem nn_aeval (w : ι → Cl) (F : MvPolynomial ι ℤ) : ‖aeval (fun i => toC (w i)) F‖₊ = ‖aeval w F‖₊ := by
  rw [← nnnorm_toC]; exact congrArg _ (MvPolynomial.comp_aeval_apply (R := ℤ) w ⟨(toC (K := Cl)).toRingHom, by simp⟩ F).symm

theorem Loose.update [DecidableEq ι] {S : Type} {l : Filter S} {e} (h : Loose l e) {w : ι → Cl} {i} (b : ‖w i‖₊ ≤ 1) (F : MvPolynomial ι ℤ) :
    ∀ᶠ z in l, ‖aeval w F‖₊ ≤ ‖aeval (update w i (e z)) F‖₊ := by
  obtain ⟨P, k⟩ : ∃ P : Polynomial Cl, ∀ x, P.eval x = aeval (Function.update w i x) F := ⟨aeval (Function.update (fun j => .C (w j)) i .X) F, fun x =>
    (MvPolynomial.comp_aeval_apply _ (Polynomial.evalRingHom x).toIntAlgHom F).trans (by congr 2; ext j; by_cases e : j = i <;> simp [e])⟩
  filter_upwards [P.support.eventually_all.2 fun j _ => h.le P j] with z h
  rw [← k, ← update_eq_self i w, ← k, Polynomial.eval_eq_sum]
  exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j m => by simpa using mul_le_of_le_of_le_one (h j m) (pow_le_one' b j)

theorem steady_over (A : Annulus) : Steady {z : Pt (m + 1) | z.base ∈ A.set 0} := by
  obtain ⟨c, p, h⟩ := A.off
  refine ⟨⟨max (pw A.depth) ‖A.centre‖, max_lt (powNeg_lt_one_iff.2 (mod_cast A.pos)) A.centre.norm_lt_one, c, p, fun z m => ?_⟩, by simp⟩
  simp only [Annulus.set, add_zero, sub_zero] at m
  exact ⟨by simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max (z.base - A.centre) A.centre).trans (max_le_max_right _ (NNReal.coe_le_coe.2 m.1)), h _ m.1 m.2⟩

variable (M) in
theorem exists_row (h : Steady U) (k) : ∃ c > 0, ∀ z ∈ U, ∃ i, c ≤ ‖z.form k (M k i)‖₊ := by
  obtain ⟨C, p, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j => let ⟨C, l⟩ := h.leg_le k ((M k)⁻¹.1 j)
    (eventually_ge_atTop C).mono (q := fun C => ∀ z ∈ U, ∀ i, (z.side k).leg ((M k)⁻¹.1 j i) ≤ C) fun _ o z m i => (l z m i).trans o)).exists
  refine ⟨_, inv_pos.2 p, fun z m => (Finite.exists_max fun i => ‖z.form k (M k i)‖₊).imp fun i top => ?_⟩
  obtain ⟨j, e, -⟩ := Shtuka.cross (h.log_ne m) k
  rw [inv_le_iff_one_le_mul₀' p, ← e, ← one_mulVec (z.vector k), ← (M k).inv_mul, ← mulVec_mulVec]
  exact Valuation.map_sum_le (s := .univ) _ fun a _ => (Valuation.map_mul ..).trans_le (mul_le_mul' (l j z m a) ((nn_form ..).ge.trans (top a)))

variable (M) in
def poly : Set (Pt (m + 1)) := {z | (∀ k, z.form k (M k 0) ≠ 0) ∧ ∀ j, ‖gap M j 0 z‖₊ ≤ 1}

@[simp] theorem smul_mem_poly (γ : SL(m + 1, ℚ_[ℓ])) : γ • z ∈ poly M ↔ z ∈ poly M := by simp [poly]

variable (M) (A : Annulus)

theorem dom_poly (j s) {ε} (e : 0 < ε) : Dom fun U Y => U ⊆ {z ∈ poly M | z.base ∈ A.set 0} ∧ Slide M U Y ε j s := by
  have h := steady_over (m := m) A
  refine dom_line ⟨let ⟨r, l, c, p, h⟩ := h.out; ⟨r, l, c, p, fun z m => h z m.2⟩, by simp +contextual⟩ (fun k => ?_) j s e
  refine (exists_row M h k).imp fun c => .imp_right fun h z m => (h z m.2).elim (Fin.cases id fun i l => l.trans ?_)
  simpa [gap, div_le_one, m.1.1] using m.1.2 (k, i)

theorem dom_periods (I : Finset (Fin 2 × Fin m)) : Dom fun U Y => ∃ D ⊆ A.set 0, IsOpen D ∧ ∃ (F : MvPolynomial _ ℤ) (w : Option _ → Cl), (∀ i, ‖w i‖₊ ≤ 1) ∧ 1 ≤ ‖aeval w F‖₊ ∧
    U = {z ∈ poly M | z.base ∈ D ∧ ∀ j ∉ I, ‖toC (w (some j)) - gap M j 0 z‖₊ < 1} ∧ Y = {z | 1 ≤ ‖aeval (fun j => j.elim (toC (w none)) (gap M · 0 z)) F‖₊} := by
  induction I using Finset.induction with
  | empty =>
    refine fun K b => ⟨K, b, 0, le_rfl, ?_⟩
    rintro _ _ ⟨D, -, -, F, w, l, u, rfl, rfl⟩ σ E L - h z m
    refine (h z m ((unit_congr F (s := fun i => toC (w i)) (by simpa only [nnnorm_toC]) ?_).1 (u.trans (nn_aeval w F).ge))).trans (by simp)
    rintro (_ | j); exacts [by simp, m.2.2.2 j (by simp)]
  | insert i I out ih =>
  refine (dom_poly M A (some i) ∅ one_pos).trans ih ?_
  rintro _ _ ⟨D, sub, o, F, w, l, u, rfl, rfl⟩
  refine ⟨{z | 1 ≤ ‖aeval (update w (some i) (drop (gap M i 0 z))) F‖₊}, ⟨fun z m => ⟨m.1, sub m.2.1⟩, fun γ z m => by simpa using m, fun x m => ?_⟩, fun z ⟨m, y⟩ _ => ?_⟩
  · obtain ⟨η, p, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (o.mem_nhds m.2.1)
    refine ⟨⟨η, p.le⟩, p, {fun z => drop (gap M i 0 z)}, ∅, by simp, fun V p => by simpa using hasAnalyticLeadingTerm₂_drop (p.leading i 0) 1, fun z a n => ?_, ?_⟩
    · simp only [mem_singleton_iff, forall_eq, nn_drop]
      refine ⟨fun m => ⟨m.1.2 i, nofun⟩, fun h => ⟨⟨a.ne, fun j => ?_⟩, ball (mem_closedBall_iff_norm.2 (n nofun)), fun j o => ?_⟩⟩
      · obtain rfl | e := eq_or_ne j i; exacts [h.1, (a.akin j (by simpa)).le_iff.1 (m.1.2 j)]
      · simpa using nn_add_lt (m.2.2 j o) ((a.akin j (by grind)).lt (m.1.2 j))
    · rintro 𝓕 - e (rfl | ⟨⟨⟩⟩) h; exact (h.update (l _) F).mono fun _ => u.trans
  refine ⟨_, _, ⟨D, sub, o, F, _, (forall_update_iff w fun _ a => ‖a‖₊ ≤ 1).2 ⟨by simpa using m.1.2 i, fun j _ => l j⟩, y, rfl, rfl⟩, ⟨m.1, m.2.1, fun j o => ?_⟩,
    fun z m => ⟨m.1, m.2.1, fun j o => ?_⟩, fun z m => by simpa using m.2⟩
  · obtain rfl | e := eq_or_ne j i
    exacts [by simpa using (akin_drop one_pos).symm.lt (by simpa using m.1.2 j), by simpa [e] using m.2.2 j (by simp [e, o])]
  · simp only [Finset.mem_insert, not_or] at o; simpa [o.1] using m.2.2 j o.2

def discMinusDiscs (up down : Set (Roots ℂ_[ℓ] × ℚ)) : Set (Roots ℂ_[ℓ]) := {y | (∀ e ∈ up, ‖y - e.1‖₊ ≤ pw e.2) ∧ ∀ e ∈ down, pw e.2 ≤ ‖y - e.1‖₊}

def rim (e : Roots ℂ_[ℓ] × ℚ) (y : Roots ℂ_[ℓ]) : ℂ_[ℓ] := untilt (Curve.tilt (y - e.1) - 1) / toC (scalar e.2)

@[simp] theorem nnnorm_discCoordinate (e y) : ‖rim e y‖₊ = ‖y - e.1‖₊ / pw e.2 := by simp only [rim, nnnorm_div, nnnorm_untilt, Curve.nnnorm_tilt_sub]; simp

theorem nnnorm_discCoordinate_sub_lt_one {e} {x y : Roots ℂ_[ℓ]} (h : ‖rim e x‖₊ ≤ 1) (k : ‖y - x‖₊ < pw e.2) : ‖rim e x - rim e y‖₊ < 1 := by
  rw [nnnorm_discCoordinate, div_le_one (negPower_pos _)] at h
  rw [rim, rim, ← sub_div, nnnorm_div, nnnorm_toC, nnnorm_scalar, div_lt_one (negPower_pos _)]
  have d : ‖Curve.tilt (y - e.1) - Curve.tilt (x - e.1)‖₊ < pw e.2 := by
    rw [← sub_add_sub_cancel y x, Curve.tilt_add, ← sub_one_mul, nnnorm_mul, Curve.nnnorm_tilt_sub]; simpa
  have := (untilt_add (Curve.tilt (y - e.1) - Curve.tilt (x - e.1)) (Curve.tilt (x - e.1) - 1)).trans (mul_le_mul_right (max_le d.le ((Curve.nnnorm_tilt_sub _).trans_le h)) _)
  rw [sub_add_sub_cancel] at this
  rw [← nnnorm_neg]; convert nn_add_lt (this.trans_lt (mul_lt_of_lt_one_left (negPower_pos _) (by simp))) ((nnnorm_untilt _).trans_lt d) using 2; ring

theorem dom_chart : Dom fun U Y => ∃ up down, (up ∪ down).Finite ∧ discMinusDiscs up down ⊆ A.set 0 ∧ ∃ F : MvPolynomial (Option _) ℤ, Prim F ∧
    U = {z ∈ poly M | z.base ∈ discMinusDiscs up down} ∧ Y = {z | ∃ e ∈ up ∪ down, ‖rim e z.base‖₊ = 1 ∧ (∀ j, ‖gap M j 0 z‖₊ = 1) ∧
      1 ≤ ‖aeval (fun j => j.elim (rim e z.base) (gap M · 0 z)) F‖₊} := by
  refine (dom_poly M A none ∅ one_pos).trans (dom_periods M A .univ) ?_
  rintro _ _ ⟨up, down, f, sub, F, p, rfl, rfl⟩
  obtain ⟨G, p, a, b⟩ : ∃ G, Prim G ∧ F ∣ G ∧ ∀ j, .X j ∣ G :=
    ⟨F * ∏ j, .X j, p.mul (by simp [Finset.prod_eq_zero_iff]), by simp, fun j => (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_left _⟩
  obtain ⟨w, l, u⟩ := exists_unit_value p
  let β (e) (z : Pt (m + 1)) := drop (rim e z.base)
  refine ⟨{z | ∃ e ∈ up ∪ down, ‖β e z‖₊ = 1 ∧ 1 ≤ ‖aeval (update w none (β e z)) G‖₊}, ⟨fun z m => ⟨m.1, sub m.2⟩, fun γ z m => ?_, fun x m => ?_⟩, fun z ⟨m, e, i, one, y⟩ _ => ?_⟩
  · simpa only [β, mem_ofPred, smul_mem_poly, Shtuka.base_sl_smul, imp_self, and_true] using m
  · refine ⟨1, one_pos, β '' up, β '' down, ?_⟩
    simp only [← image_union, forall_mem_image]
    refine ⟨f.image _, fun V p e _ => hasAnalyticLeadingTerm₂_drop (p.bounded.leading_tilt _) _, fun z a _ => ?_, fun 𝓕 _ e m h => (h.one.and (h.update (l _) G)).mono fun z h => ⟨e, m, h.1, u.trans h.2⟩⟩
    simp only [β, nn_drop, nnnorm_discCoordinate, div_le_one (negPower_pos _), one_le_div (negPower_pos _)]
    exact and_iff_right ⟨a.ne, fun j => (a.akin j nofun).le_iff.1 (m.1.2 j)⟩
  have o : IsOpen (discMinusDiscs up down) := by
    simp only [discMinusDiscs, ofPred_and, ofPred_forall, ← nndist_eq_nnnorm]
    exact ((f.subset subset_union_left).isOpen_biInter fun e _ => IsUltrametricDist.isOpen_closedBall e.1 (r := pw e.2) (by simp)).inter
      ((f.subset subset_union_right).isOpen_biInter fun e _ => by simpa only [← not_lt] using! (IsUltrametricDist.isClosed_ball e.1 (pw e.2)).isOpen_compl)
  have r := (nn_drop _).symm.trans one
  refine ⟨_, _, ⟨_, inter_subset_left.trans sub, o.inter (Metric.isOpen_ball (x := z.base) (ε := pw e.2)), G, _,
    (forall_update_iff w fun _ a => ‖a‖₊ ≤ 1).2 ⟨one.le, fun j _ => l j⟩, y, rfl, rfl⟩, ⟨m.1, ⟨m.2, by simp⟩, by simp⟩, fun z m => ⟨m.1, m.2.1.1⟩, fun x ⟨m, y⟩ => ?_⟩
  have k := (akin_drop one_pos).symm.trans (.of_lt (nnnorm_discCoordinate_sub_lt_one r.le (mem_ball_iff_norm.1 m.2.1.2)))
  rw [← nnnorm_toC] at one
  have r := (k.le_iff.1 one.le).antisymm (k.ge_iff.1 one.ge)
  have le : ∀ j : Option _, ‖j.elim (rim e x.base) (gap M · 0 x)‖₊ ≤ 1 := Option.rec r.le m.1.2
  replace y := (unit_congr G le (by rintro (_ | j); exacts [k.symm.lt r.le, by simp])).2 y
  exact ⟨e, i, r, fun j => (m.1.2 j).antisymm (by simpa using unit_of_dvd (b (some j)) le y), unit_of_dvd a le y⟩

end SteinbergForms.Leaf.Potential
