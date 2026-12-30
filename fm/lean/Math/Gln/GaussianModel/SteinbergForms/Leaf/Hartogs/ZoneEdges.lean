import Gln.GaussianModel.SteinbergForms.Leaf.Weight.CutoffIdeal
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.CompactMonodromyBumps

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter Finset
open scoped NNReal MatrixGroups Topology
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {U Y : Set (Pt n)} {W : Finset (Fin 2 × (Fin n → ℚ_[ℓ]))} {c c' ε : ℝ≥0} {μ ν : ℝ} {Θ w : Pt n → ℝ≥0}

theorem GoodWeight.subset (h : GoodWeight U ε w) (l : Y ⊆ U) : GoodWeight Y ε w :=
  have : readingsFilter Y ε ≤ readingsFilter U ε := inf_le_inf_right _ (principal_mono.2 fun _ h => mem_of_superset h l)
  let ⟨t, a, b⟩ := h.1
  ⟨⟨t, fun f m => this (a f m), fun z m => b z (l m)⟩,
    h.2.imp fun _ h z m => h z (l m), fun γ z m => h.3 γ z (l m)⟩

namespace Annulus
variable (A : Annulus)

theorem zone_mono (a : ν ≤ μ) (b : c ≤ c') : A.zone μ W c' ⊆ A.zone ν W c := fun _ m =>
  ⟨⟨m.1.1.trans (by simpa), fun h k => le_trans (negPower_anti (by linarith)) (m.1.2 h k)⟩, fun l k => b.trans (m.2 l k)⟩

variable (W c) in
theorem steady : Steady (A.zone 0 W c) := by
  obtain ⟨d, p, h⟩ := A.off
  replace h (z) (m : z ∈ A.zone 0 W c) := h z.base (by simpa using m.1.1) (by simpa only [sub_zero] using m.1.2)
  refine ⟨⟨max (pw (A.depth + 0)) ‖A.centre‖, max_lt (powNeg_lt_one_iff.2 (by simpa using A.pos)) (Roots.norm_lt_one _), d, p, fun z m => ⟨?_, h z m⟩⟩, fun γ z m => ?_⟩
  · simpa only [sub_add_cancel] using norm_add_le' (le_sup_of_le_left (NNReal.coe_le_coe.2 m.1.1)) (le_sup_right (b := ‖A.centre‖))
  · simpa only [zone, Set.mem_ofPred_eq, Shtuka.base_sl_smul, z.wall_sl_smul (norm_pos_iff.1 (p.trans_le (h z m)))] using m

theorem exists_edge (p : 0 < c) (l : c < c') (o : 0 < μ) : ∃ Θ, Vertical Θ ∧ 1 ≤ Θ ∧ (∀ᶠ ε in 𝓝[>] 0, GoodWeight (A.zone 0 W c) ε Θ) ∧
    (∀ z ∈ A.zone μ W c', Θ z = 1) ∧ ∀ z, Θ z ≤ pw (-2) → z ∈ A.zone 0 W c := by
  let F : Filter (Pt n) :=
    { sets := {V | ∃ Θ, Vertical Θ ∧ 1 ≤ Θ ∧ (∀ᶠ ε in 𝓝[>] 0, GoodWeight (A.zone 0 W c) ε Θ) ∧ (∀ z ∈ A.zone μ W c', Θ z = 1) ∧ ∀ z, Θ z ≤ pw (-2) → z ∈ V}
      univ_sets := ⟨1, .one, le_rfl, .of_forall fun _ => .one, by simp⟩
      sets_of_superset := fun ⟨_, a, b, c, d, e⟩ l => ⟨_, a, b, c, d, fun z h => l (e z h)⟩
      inter_sets := fun ⟨_, a, b, c, d, e⟩ ⟨_, f, _, g, h, i⟩ => ⟨_, a.sup f, le_sup_of_le_left b, g.mp (c.mono fun _ => .sup), fun z m => by simp [d z m, h z m],
        fun z h => (max_le_iff.1 h).imp (e z) (i z)⟩ }
  have H {Θ a} (v : Vertical Θ) (g : ∀ᶠ ε in 𝓝[>] 0, GoodWeight (A.zone 0 W c) ε Θ) (i : ∀ z ∈ A.zone μ W c', Θ z ≤ 1) (o : 1 < a) : ∀ᶠ z in F, Θ z < a :=
    let ⟨k, l⟩ := pow_unbounded_of_one_lt (pw (-2)) o
    ⟨_, Vertical.one.sup (v.pow k), le_sup_left, g.mono fun _ g => GoodWeight.one.sup (g.pow k), fun z m => max_eq_left (pow_le_one' (i z m) k),
      fun z h => lt_of_pow_lt_pow_left' k ((max_le_iff.1 h).2.trans_lt l)⟩
  obtain ⟨q, a, b⟩ := exists_rat_btwn o
  have s := A.steady W c
  refine (Eventually.and (f := F) ?_ (A.holes.eventually_all.2 fun h k => ?_)).and (W.eventually_all.2 fun h k => ?_)
  · refine (H ((Vertical.pw (-(A.depth + q))).mul (vertical_dist A.centre (A.depth + q))) (.of_forall fun _ => .mul (.pw _) (.dist _ _)) (fun z m => ?_)
      (a := pw (-(A.depth + q) : ℚ) * pw (A.depth + 0)) (by rw [← pw_add, ← negPower_zero, powNeg_lt_powNeg_iff]; simpa using a)).mono fun z h => (max_lt_iff.1 (lt_of_mul_lt_mul_left' h)).2.le
    grw [Pi.mul_apply, max_eq_left (m.1.1.trans (by simpa using b.le)), ← pw_add]; simp
  · have e (z) (m : z ∈ A.zone 0 W c) : pw h.2 ≤ ‖z.base - h.1‖₊ := by simpa using m.1.2 h k
    refine (H ((Vertical.pw (h.2 - q)).div (vertical_dist h.1 h.2)) (.of_forall fun _ => ((GoodWeight.pw (h.2 - q)).mul (.inv_dist ⟨_, negPower_pos _, e⟩)).congr s.2
      fun z m => by simp [e z m, div_eq_mul_inv]) (fun z m => div_le_one_of_le₀ (le_sup_of_le_right (le_trans (negPower_anti (by push_cast; linarith)) (m.1.2 h k))) zero_le)
      (a := pw (h.2 - q : ℚ) / pw h.2) (by simpa [one_lt_div₀] using a)).mono fun z l => le_of_not_ge fun e => l.ne ?_
    rw [sub_zero] at e; simp [e]
  obtain ⟨⟨q, a, b⟩, r, -, d⟩ := And.intro (exists_negPower_between l) (exists_negPower_between p)
  refine (H ((Vertical.pw q).div (vertical_wall h.1 h.2 r)) ((s.good_div ⟨c, p, fun z m => m.2 h k⟩).2.mono fun _ g => ((GoodWeight.pw q).mul g.1).congr s.2
    fun z m => by simp [d.le.trans (m.2 h k), div_eq_mul_inv]) (fun z m => div_le_one_of_le₀ (le_sup_of_le_right (b.le.trans (m.2 h k))) zero_le)
    ((one_lt_div₀ p).2 a)).mono fun z l => le_of_not_ge fun e => l.not_ge (div_le_div₀ zero_le le_rfl (by simp) (max_le d.le e))
end Annulus

theorem Steady.exists_exhaustion (s : Steady U) (v : Vertical Θ) (h : ∀ z, Θ z ≤ pw (-2) → z ∈ U) (b : Bounded Y) :
    ∃ χ, Vertical χ ∧ 1 ≤ χ ∧ Bounded {z | χ z ≤ pw (-1)} ∧ {z | χ z ≤ pw (-1)} ⊆ U ∧ ∀ z ∈ Y, Θ z ≤ pw (-1) → χ z = 1 := by
  obtain ⟨⟨r, l, _, -, b⟩, _, -, c, p, k⟩ := And.intro b s.1
  obtain ⟨q, a, o⟩ := exists_negPower_between (Real.toNNReal_lt_one.2 l)
  obtain ⟨M, m⟩ := NNReal.exists_pow_lt_of_lt_one (negPower_pos 2) o
  let e := univ.sup' univ_nonempty fun i (z : Pt n) => max (pw q) ‖z.site (Pi.single i 1)‖₊
  have E (z d) : e z ≤ d ↔ pw q ≤ d ∧ ‖z.entry‖₊ ≤ d := by simp [e, pi_nnnorm_le_iff, Shtuka.site_apply, Pi.single_apply, forall_and]
  let χ := 1 ⊔ (fun _ => pw (1 : ℚ)) * Θ ⊔ (fun _ => pw (-2 : ℚ)) * e ^ M
  have I (z) (m : χ z ≤ pw (-1)) : z ∈ U ∧ e z ^ M ≤ pw 1 :=
    ⟨h z (le_of_mul_le_mul_left ((max_le_iff.1 (max_le_iff.1 m).1).2.trans (by norm_num [← pw_add])) (negPower_pos _)),
      le_of_mul_le_mul_left ((max_le_iff.1 m).2.trans (by norm_num [← pw_add])) (negPower_pos _)⟩
  have o : M ≠ 0 := by rintro rfl; exact m.not_ge (by simp)
  refine ⟨χ, (Vertical.one.sup (.mul (.pw _) v)).sup (.mul (.pw _) (.pow (.sup' _ fun _ _ => vertical_site _ _) _)), le_sup_of_le_left le_sup_left,
    ⟨pw (M : ℝ)⁻¹, powNeg_lt_one_iff.2 (by positivity), c, p, fun z m => ⟨((E z _).1 (le_of_pow_le_pow_left₀ o zero_le (by simpa [negPower_pow, o] using (I z m).2))).2, (k z (I z m).1).2⟩⟩,
    fun z m => (I z m).1, fun z y t => le_antisymm (max_le (max_le le_rfl ?_) ?_) (le_sup_of_le_left le_sup_left)⟩
  · grw [Pi.mul_apply, t]; simp [← pw_add]
  · grw [Pi.mul_apply, Pi.pow_apply, (E z _).2 ⟨le_rfl, (b z y).1.trans (Real.toNNReal_le_iff_le_coe.1 a.le)⟩, m]; simp [← pw_add]

end SteinbergForms.Leaf
