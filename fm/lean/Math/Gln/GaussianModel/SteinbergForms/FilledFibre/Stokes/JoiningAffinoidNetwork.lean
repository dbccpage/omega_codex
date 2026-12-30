import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.GreenFunctions
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.Approximation
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.Defs

noncomputable section
namespace SteinbergForms.Filling.Stokes
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf Filter Topology
open SteinbergForms.Leaf.Roots (unity)
variable [SteinbergRankThree.Datum]

abbrev Disc := Roots ℂ_[ℓ] × ℚ

@[simps] def Disc.real (d : Disc) : Roots ℂ_[ℓ] × ℝ := (d.1, pw d.2)

theorem exists_near_graph {δ : ℝ} (p : 0 < δ) : ∃ c > 0, ∀ y : Roots ℂ_[ℓ], ‖Roots.log y‖ < c → ∃ x, Roots.log x = 0 ∧ ‖x - y‖ < δ := by
  have o : 1 < ℓ := (Fact.out : Nat.Prime ℓ).one_lt
  have z : (ℓ : ℚ_[ℓ]) ≠ 0 := by norm_cast; omega
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one p (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 o))
  refine ⟨(ℓ : ℝ)⁻¹ / ℓ ^ k, by positivity, fun y h => ?_⟩
  have s : ‖((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • Roots.log y‖ < (ℓ : ℝ)⁻¹ := by simpa [norm_smul] using (lt_div_iff₀' (by positivity)).1 h
  obtain ⟨x, e, n⟩ := Roots.exists_log s
  refine ⟨y - (ℓ : ℚ_[ℓ]) ^ k • x, by simp [e, z], l.trans_le' ?_⟩
  have : ‖x‖ ≤ (ℓ : ℝ)⁻¹ := (le_max_left ..).trans (x.max_norm.ge.trans (max_le (n ▸ s.le) le_rfl))
  rw [sub_sub_cancel_left, norm_neg, Roots.norm_smul (pow_ne_zero _ z), show ‖(ℓ : ℚ_[ℓ]) ^ k‖⁻¹ = (ℓ ^ k : ℕ) by simp, Real.rpow_natCast]
  grw [this]; exact pow_le_pow_of_le_one (by positivity) (Nat.cast_inv_le_one _) (Nat.lt_pow_self o).le

theorem off_graphs {c : Roots ℂ_[ℓ]} {a : ℚ} {s : Finset Disc} (h : ∀ y, ‖y - c‖₊ ≤ pw a → (∀ h ∈ s, pw h.2 ≤ ‖y - h.1‖₊) → Roots.log y ≠ 0) :
    ∃ ε > 0, ∀ y, ‖y - c‖₊ ≤ pw a → (∀ h ∈ s, pw h.2 ≤ ‖y - h.1‖₊) → ε ≤ ‖Roots.log y‖ := by
  obtain ⟨d, u, v⟩ := ((eventually_ge_atTop (a : ℝ)).and (s.eventually_all.2 fun h _ => eventually_ge_atTop (h.2 : ℝ))).exists
  obtain ⟨ε, p, k⟩ := exists_near_graph (δ := pw d) (negPower_pos d)
  refine ⟨ε, p, fun y i o => not_lt.1 fun l => ?_⟩
  obtain ⟨x, z, n : ‖x - y‖₊ < pw d⟩ := k y l
  have t (x y c : Roots ℂ_[ℓ]) : ‖x - c‖₊ ≤ max ‖x - y‖₊ ‖y - c‖₊ := by simpa using IsUltrametricDist.nnnorm_add_le_max (x - y) (y - c)
  refine h x ((t x y c).trans (max_le (n.le.trans (negPower_anti u)) i)) (fun b m => not_lt.1 fun l => (o b m).not_gt ((t y x _).trans_lt (max_lt ?_ l))) z
  rw [← nnnorm_neg, neg_sub]; exact n.trans_le (negPower_anti (v b m))

theorem exists_compact_graphs {r : ℝ} (l : r < 1) : ∃ C, IsCompact C ∧ ∀ y : Roots ℂ_[ℓ], Roots.log y = 0 → ‖y‖ ≤ r → y ∈ C := by
  have z : ‖(unity : Roots ℂ_[ℓ])‖ ≠ 0 := fun e => by simpa [norm_eq_zero.1 e] using Roots.size_unity (K := ℂ_[ℓ])
  obtain ⟨t, h⟩ := eventually_atTop.1 (((Real.continuousAt_const_rpow z).tendsto.comp tendsto_inv_atTop_zero).eventually_const_lt (u := r) (by simpa))
  refine ⟨_, (isCompact_closedBall (0 : ℚ_[ℓ]) |t|).image (Roots.continuous_smul (unity : Roots ℂ_[ℓ])), fun y e k => ?_⟩
  obtain ⟨c, rfl⟩ := Roots.log_eq_zero.1 e
  refine ⟨c, mem_closedBall_zero_iff.2 (not_lt.1 fun g => k.not_gt ?_), rfl⟩
  rw [Roots.norm_smul (norm_pos_iff.1 ((abs_nonneg t).trans_lt g))]; exact h _ ((le_abs_self t).trans g.le)

theorem exists_net {C : Set (Roots ℂ_[ℓ])} (k : IsCompact (closure C)) (e : ℚ) : ∃ N : Finset _, ↑N ⊆ C ∧ (N : Set (Roots ℂ_[ℓ])).Pairwise (pw e ≤ ‖· - ·‖₊) ∧
    ∃ f > e, ∀ y ∈ C, ∃ x ∈ N, ‖y - x‖₊ < pw f := by
  classical
  obtain ⟨N, ⟨sub, cover⟩, least⟩ := exists_minimal_of_wellFoundedLT (fun N : Finset _ => ↑N ⊆ C ∧ closure C ⊆ ⋃ x ∈ N, Metric.ball x (pw e)) <|
    let ⟨_, s, f, c⟩ := k.elim_finite_subcover_image (b := C) (c := (Metric.ball · (pw e))) (fun _ _ => Metric.isOpen_ball)
      fun _ h => by simpa using Metric.mem_closure_iff.1 h _ (NNReal.coe_pos.2 (negPower_pos e))
    ⟨f.toFinset, by simpa using And.intro s c⟩
  refine ⟨N, sub, fun x i y j n => le_of_not_gt fun l => N.notMem_erase x (least ⟨by grind, fun z h => ?_⟩ (N.erase_subset x) i), ?_⟩
  · have := IsUltrametricDist.ball_eq_of_mem (mem_ball_iff_norm.2 (NNReal.coe_lt_coe.2 l)); have := cover h
    simp only [Set.mem_iUnion₂] at *; grind
  have : Nonempty (Set.Ioi e) := ⟨e + 1, by simp⟩
  obtain ⟨f, h⟩ := k.elim_directed_cover (fun f : Set.Ioi e => ⋃ x ∈ N, Metric.ball x (pw f.1)) (fun _ => isOpen_biUnion fun _ _ => Metric.isOpen_ball) (fun z h =>
    let ⟨x, i, l⟩ := Set.mem_iUnion₂.1 (cover h); let ⟨f, a, b⟩ := exists_negPower_between (show nndist z x < pw e from l)
    Set.mem_iUnion.2 ⟨⟨f, by simpa using b⟩, Set.mem_biUnion i a⟩) (Antitone.directed_le fun _ _ l => by gcongr)
  exact ⟨f, f.2, fun y i => by simpa [dist_eq_norm] using! h (subset_closure i)⟩

theorem exists_enlarge (A : Leaf.Annulus) {ε : ℝ} (p : 0 < ε) : ∃ (B : Leaf.Annulus) (μ : ℚ), (μ : ℝ) ∈ Set.Ioo 0 ε ∧ ∀ t, B.set t = A.set (t - μ) := by
  classical
  have d : (0 : ℝ) < A.depth := by exact_mod_cast A.pos
  obtain ⟨C, c, h⟩ := exists_compact_graphs (r := max (pw (A.depth / 2)) ‖A.centre‖) (max_lt (by norm_cast; simpa using A.pos) A.centre.norm_lt_one)
  obtain ⟨δ, q, off⟩ := A.off
  have : ∀ᶠ t in 𝓝 0, ∀ y ∈ C ∩ closure {y | Roots.log y = 0}, y ∉ A.set t := by
    refine (c.inter_right isClosed_closure).eventually_forall_of_forall_eventually fun y m => ?_
    have w : Continuous pw := continuous_iff_continuousAt.2 fun _ => tendsto_const_nhds.nnrpow tendsto_id (.inl (by simpa [pw] using pw_ne_zero 1))
    have : IsClosed {x : ℝ × _ | x.2 ∈ A.set x.1} := by
      simp only [Leaf.Annulus.set, Set.mem_ofPred]; simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_biInter fun _ _ => isClosed_le (by fun_prop) (by fun_prop))
    refine this.isOpen_compl.mem_nhds fun i => ?_
    have : ∀ᶠ x in 𝓝 y, δ ≤ ‖Roots.log x‖ := by
      filter_upwards [(IsUltrametricDist.isOpen_closedBall A.centre (r := pw A.depth) (by simp)).mem_nhds (mem_closedBall_iff_norm.2 (by
        simpa [← NNReal.coe_le_coe] using i.1)), A.holes.eventually_all.2 fun h m => (IsUltrametricDist.isClosed_ball h.1 (pw h.2)).isOpen_compl.mem_nhds
          (x := y) (by simpa [← NNReal.coe_le_coe, dist_eq_norm] using i.2 h m)] with x u v
      exact off x (mem_closedBall_iff_norm.1 u) fun h m => not_lt.1 fun l => v h m (mem_ball_iff_norm.2 l)
    obtain ⟨x, z, l⟩ := ((mem_closure_iff_frequently.1 m.2).and_eventually this).exists
    rw [z, norm_zero] at l; exact q.not_ge l
  obtain ⟨η, e, k⟩ := Metric.eventually_nhds_iff.1 this
  obtain ⟨μ, u, v⟩ := exists_rat_btwn (lt_min p (lt_min e (half_pos d)))
  simp only [lt_min_iff] at v
  have s (t : ℝ) (y) : (‖y - A.centre‖₊ ≤ pw ((A.depth - μ : ℚ) + t) ∧ ∀ h ∈ A.holes.image fun h => (h.1, h.2 + μ), pw (h.2 - t) ≤ ‖y - h.1‖₊) ↔
      y ∈ A.set (t - μ) := by simp only [Leaf.Annulus.set, Set.mem_ofPred, Finset.forall_mem_image]; push_cast; ring_nf
  refine ⟨⟨A.centre, A.depth - μ, A.holes.image fun h : Disc => (h.1, h.2 + μ), by rify; linarith, off_graphs fun y a b z => ?_⟩, μ, ⟨u, v.1⟩, fun t => Set.ext (s t)⟩
  exact k (y := 0 - μ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) y ⟨h y z (sub_add_cancel y A.centre ▸
    (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max_right _ (NNReal.coe_le_coe.2 (a.trans (negPower_anti (by push_cast; linarith)))))), subset_closure z⟩
    ((s 0 y).1 (by simpa only [add_zero, sub_zero] using ⟨a, b⟩))

structure Disc.Inside (d : Disc) (A : Leaf.Annulus) : Prop where
  depth : A.depth < d.2
  centre : ‖d.1 - A.centre‖₊ < pw A.depth
  holes : ∀ h ∈ A.holes, d.2 < h.2 ∨ pw h.2 < ‖d.1 - h.1‖₊

structure Network (A : Leaf.Annulus) (c : Fin 2 → Disc) : Prop where
  inside (i) : (c i).Inside A
  holes : ∀ h ∈ A.holes, A.depth < h.2 ∧ ‖h.1 - A.centre‖₊ < pw A.depth
  apart : (A.holes : Set Disc).Pairwise fun h k => pw h.2 < ‖h.1 - k.1‖₊
  linked : Linked (pw A.depth) (c 0).real (c 1).real (Disc.real '' A.holes)

theorem exists_network {c : Fin 2 → Disc} {a b : ℚ} (p : 0 < a) (out : ∀ i, a < (c i).2 ∧ ‖(c i).1‖₊ < pw a)
    (inn : ∀ i, (c i).2 ≤ b ∨ pw b ≤ ‖(c i).1‖₊) {b' : ℚ} (l : b < b') {Z : Set (Roots ℂ_[ℓ])} (fin : Z.Finite)
    (clear : ∀ y : Roots ℂ_[ℓ], Roots.log y = 0 ∨ y ∈ Z → ‖y‖₊ ≠ pw a ∧ ‖y‖₊ ∉ Set.Icc (pw b') (pw b)) :
    ∃ A, Network A c ∧ ∀ y ∈ A.set 0, y ∉ Z ∧ ‖y‖₊ ∈ Set.Icc (pw b') (pw a) := by
  classical
  let P (s : Finset Disc) := Linked (pw a) (c 0).real (c 1).real (Disc.real '' s)
  have step {s} (h : P s) (x) {u v : ℚ} (l : u < v) (f : ∀ i, (c i).2 ≤ u ∨ pw u ≤ ‖x - (c i).1‖₊) (g : ∀ h ∈ s, h.2 ≤ u) :
      ∃ t ∈ Set.Ioo u v, P (insert (x, t) s) := by
    obtain ⟨_, ⟨t, m, rfl⟩, k⟩ := h.insert (c := x) (b := pw u) (by
        rintro _ (rfl | rfl | ⟨h, m, rfl⟩)
        exacts [(f 0).imp_left (by simp), (f 1).imp_left (by simp), .inl (by simpa using g h m)])
      ((Set.Ioo_infinite l).image (f := fun t : ℚ => (pw t : ℝ)) (NNReal.coe_injective.comp (pw_strictAnti.injective.comp Rat.cast_injective)).injOn)
      (by rintro _ ⟨t, m, rfl⟩; simp [m.1.le])
    exact ⟨t, m, by simpa only [P, Finset.coe_insert, Set.image_insert_eq]⟩
  have ab : a < b := (inn 0).elim (out 0).1.trans_le fun h => by simpa using h.trans_lt (out 0).2
  obtain ⟨t, m, first⟩ := step (s := ∅) (by
    simp only [P, Finset.coe_empty, Set.image_empty]
    refine .empty (negPower_pos _) (max_lt ?_ (by simp [out]))
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (out 0).2 ((norm_neg _).trans_lt (out 1).2))) 0 l (by simpa using inn) (by simp)
  obtain ⟨e, te, ce⟩ := ((eventually_ge_atTop t).and (eventually_all.2 fun i => eventually_ge_atTop (c i).2)).exists
  obtain ⟨C, k, graphs⟩ := exists_compact_graphs (r := pw a) (by norm_cast; simpa)
  obtain ⟨N, sub, far, e', lt, cover⟩ := exists_net ((k.union fin.isCompact).closure_of_subset
    (s := {y | (Roots.log y = 0 ∨ y ∈ Z) ∧ ‖y‖₊ ∈ Set.Icc (pw t) (pw a)}) fun y h => h.1.imp_left (graphs y · h.2.2)) e
  have band (x) (i : x ∈ N) : ‖x‖₊ ∈ Set.Ioo (pw t) (pw a) :=
    let ⟨o, u, v⟩ := sub i; ⟨u.lt_of_ne fun e => (clear x o).2 (e ▸ by simp [m.1.le, m.2.le]), v.lt_of_ne (clear x o).1⟩
  have (N : Finset (Roots ℂ_[ℓ])) : ∃ s, ∃ u ∈ Set.Ico e e', P (insert (0, t) s) ∧ (∀ h ∈ s, h.2 ≤ u ∧ h.1 ∈ N ∧ e < h.2) ∧ ∀ x ∈ N, ∃! t, (x, t) ∈ s := by
    induction N using Finset.induction with
    | empty => exact ⟨_, e, by simpa, first, by simp⟩
    | insert x N _ h =>
      obtain ⟨s, u, m, h, f, g⟩ := h
      obtain ⟨v, n, h⟩ := step h x m.2 (fun i => .inl ((ce i).trans m.1)) (by grind)
      exact ⟨insert (x, v) s, v, ⟨m.1.trans n.1.le, n.2⟩, Finset.insert_comm _ _ s ▸ h, by grind,
        (Finset.forall_mem_insert ..).2 ⟨⟨v, by grind⟩, fun y i => (g y i).imp (by grind)⟩⟩
  obtain ⟨s, u, i, h, f, g⟩ := this N
  have small (h) (k : h ∈ s) : pw h.2 < pw e := by simpa using (f h k).2.2
  have omits (y) (v : ‖y - 0‖₊ ≤ pw a) (w : ∀ h ∈ insert (0, t) s, pw h.2 ≤ ‖y - h.1‖₊) (o : Roots.log y = 0 ∨ y ∈ Z) : False := by
    obtain ⟨x, j, n⟩ := cover y ⟨o, by simpa using w (0, t) (by simp), by simpa using v⟩
    obtain ⟨t, j, -⟩ := g x j
    exact n.not_ge ((negPower_anti (Rat.cast_le.2 ((f _ j).1.trans i.2.le))).trans (w _ (Finset.mem_insert_of_mem j)))
  refine ⟨⟨0, a, insert (0, t) s, p, off_graphs fun y v w o => omits y v w (.inl o)⟩, ⟨fun j => ⟨(out j).1, by simpa using (out j).2, fun h k => ?_⟩, fun h k => ?_, ?_, h⟩,
    fun y k => ⟨fun o => omits y (by simpa using k.1) (fun h i => by simpa using k.2 h i) (.inr o),
      (negPower_anti (by simpa using m.2.le)).trans (by simpa using k.2 (0, t) (by simp) : pw t ≤ _), by simpa using k.1⟩⟩
  · obtain rfl | k := Finset.mem_insert.1 k
    exacts [(inn j).imp m.1.trans_le' fun h => by simpa using h.trans_lt' (powNeg_lt_powNeg_iff.2 (Rat.cast_lt.2 m.1)), .inl ((ce j).trans_lt (f h k).2.2)]
  · obtain rfl | k := Finset.mem_insert.1 k
    exacts [by simp [ab.trans m.1], ⟨((out 0).1.trans_le (ce 0)).trans (f h k).2.2, by simpa using (band _ (f h k).2.1).2⟩]
  rw [Finset.coe_insert]
  exact .insert (fun h x k y n => (small h x).trans_le (far (f h x).2.1 (f k y).2.1 fun e => n (Prod.ext e ((g _ (f h x).2.1).unique x (e ▸ y))))) fun h k _ => by
    have := (band _ (f h k).2.1).1; simpa using ⟨this, ((small h k).trans_le (by simpa)).trans this⟩

end SteinbergForms.Filling.Stokes
