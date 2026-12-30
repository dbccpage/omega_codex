import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.AlgebraicFunctions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.DivisorForms

noncomputable section
namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {Γ : Type} [Group Γ]
  {T : Y.Toric Γ} {ε : ℝ}

theorem Rand.near_range {P : Type} {w : ℕ → Weight P} [∀ i, (w i).IsMean] {x u : Rand 𝒰 w K} {b} (h : IsUnit u) (e : x * u = mk 𝒰 w b) :
    Near 𝒰 w (fun i y => (Bop.val (x.out i y)).range) fun i y => (Bop.val (b i y)).range := by
  have r (a : K.Map Unit Unit) : a.graph.map .snd = a.range := by ext; rw [mem_map_snd]; simp
  have := (near_iff (𝒰 := 𝒰) (w := w) (a := x.out * u.out) (b := b)).2 (by simpa) |>.map .snd
  simp only [r] at this
  refine .trans ⟨((joint 𝒰 w).mono (g := fun p => 1 - (u.out p.1 p.2).rank) fun p => ?_).trans (by simpa [← norm_mk] using isUnit_iff_norm.1 h)⟩ this
  have := Bop.le_rank_mul (x.out p.1 p.2) (u.out p.1 p.2)
  rw [dist_comm, Pi.mul_apply, Pi.mul_apply, dist_of_le ((Bop.range_mul ..).trans_le (Lin.Map.image_mono _ le_top))]
  unfold Bop.rank at this ⊢; linarith

namespace Frac

theorem exists_general (x y : Frac Y 𝒰) (e : 0 < ε) : ∃ c c',
    (joint 𝒰 (fun _ => Y.gauss.mean) fun p => rk ((Bop.val ((val x).out p.1 p.2)).range ⊔ (Bop.val ((val y).out p.1 p.2)).range)) - ε ≤
      ‖x * const Y 𝒰 c - y * const Y 𝒰 c'‖ := by
  have old (x : Frac Y 𝒰) : ∃ A, (val x).HasGraph A ∧ (∀ i, Y.gauss.mean.IsMeanExchangeable (A i)) ∧ ∀ i, HasLim (A i) := by
    obtain ⟨c, f, u, e⟩ := x.exists_denom
    have (c : Y.ring) := Y.gauss.base_graph_of_mem_forms c.2.choose_spec
    have (c : Y.ring) : HasLim fun y => (Bop.val (c.1 y)).graph := ⟨Y.exists_on c.2.choose_spec⟩
    have r (c f : Bop K) : ratio c f = (Bop.val f).graph.relComp (Bop.val c).graph.relSymm := rel_ext fun _ _ => by simp [ratio]; simp [Lin.Sub.Rel, Sum.elim_eq_iff]
    refine ⟨_, (hasGraph_iff u e).2 .rfl, fun _ => ?_, fun _ => ?_⟩ <;> simp only [r, relComp, relSymm, reindex] <;> infer_instance
  obtain ⟨Z, near, _, _⟩ : ∃ Z, Near 𝒰 (fun _ => Y.gauss.mean) (fun i p => ((Bop.val ((val x).out i p)).copair (-Bop.val ((val y).out i p))).ker) Z ∧
      (∀ i, Y.gauss.mean.IsMeanExchangeable (Z i)) ∧ ∀ i, HasLim (Z i) := by
    obtain ⟨⟨A, a, _, _⟩, B, b, _, _⟩ := And.intro (old x) (old y)
    have r (a b : K.Map Unit Unit) : (a.copair (-b)).ker = b.graph.relSymm.relComp a.graph := rel_ext fun _ _ => by simp; simp [Lin.Sub.Rel, add_neg_eq_zero]; exact eq_comm
    unfold Rand.HasGraph at a b
    refine ⟨fun i y => (B i y).relSymm.relComp (A i y), ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp only [r, relComp, relSymm, reindex]
    · repeat' with_reducible first | assumption | apply Near.map | apply Near.comap | apply Near.inf
    all_goals infer_instance
  choose c h using fun i => have ⟨_, c, o⟩ := HasLim.exists_on (Z i); FilledFibreForms.exists_general Y.gauss.mean (Z i) c o e
  refine ⟨(c · (.inl ()) ()), (c · (.inr ()) ()), ?_⟩
  have key (a b : Bop K) (c : Matrix (Unit ⊕ Unit) Unit (Bop K)) (Z) : rk ((Bop.val a).range ⊔ (Bop.val b).range) ≤ (min 1 (exc ⊤ Z) - exc (Bop.toMap c).range Z) +
      2 * dist ((Bop.val a).copair (-Bop.val b)).ker Z + (a * c (.inl ()) () - b * c (.inr ()) ()).rank := by
    set π := (Bop.val a).copair (-Bop.val b)
    have p : exc ⊤ π.ker = rk ((Bop.val a).range ⊔ (Bop.val b).range) := by
      rw [← Lin.Map.rk_image]
      refine congrArg rk (Lin.Sub.ext fun z => ?_)
      simpa [π, Lin.Sub.mem_sup] using ⟨fun ⟨v, e⟩ => ⟨(v <| .inl ·), -(v <| .inr ·), by rwa [map_neg]⟩, fun ⟨v, w, e⟩ => ⟨Sum.elim v (-w), by
        change Bop.val a v + -Bop.val b (-w) = z; simpa⟩⟩
    have q : exc (Bop.toMap c).range π.ker = (a * c (.inl ()) () - b * c (.inr ()) ()).rank := by
      rw [← Lin.Map.rk_image, ← Lin.Map.image_comp]
      exact congrArg (rk <| Lin.Map.range ·) (by ext1; simp [π, Bop.toMap_apply, sub_eq_add_neg])
    have := rk_le_one ((Bop.val a).range ⊔ (Bop.val b).range)
    cases min_cases 1 (exc ⊤ Z) <;>
      linarith [excess_triangle₄ ⊤ Z π.ker, excess_triangle₄ (Bop.toMap c).range π.ker Z, dist_eq_excess_add_excess π.ker Z, exc_nonneg Z π.ker, exc_nonneg π.ker Z]
  have p := (joint 𝒰 fun _ => Y.gauss.mean).mono fun p => key ((val x).out p.1 p.2) ((val y).out p.1 p.2) (c p.1) (Z p.1 p.2)
  have q := joint_le 𝒰 (fun _ => Y.gauss.mean) (f := fun p => min 1 (exc ⊤ (Z p.1 p.2)) - exc (Bop.toMap (c p.1)).range (Z p.1 p.2)) (g := fun _ => ε)
    (.of_forall fun i => by rw [Weight.map_sub]; linarith [h i])
  have r := Rand.norm_mk (𝒰 := 𝒰) (w := fun _ => Y.gauss.mean) ((val x).out * (fun i _ => c i (.inl ()) ()) - (val y).out * fun i _ => c i (.inr ()) ())
  simp only [norm_def, map_sub, map_mul, Rand.mk_out, val_const, Pi.sub_apply, Pi.mul_apply] at r ⊢
  simp only [Weight.map_add, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq] at p q
  linarith [near.le]

theorem exists_of_apart {x y u w : Frac Y 𝒰} {f g} (hu : IsUnit u) (hw : IsUnit w) (p : x * u = of 𝒰 f) (q : y * w = of 𝒰 g) (d : f ⫫ g) (e : 0 < ε) :
    ∃ c c', ‖x‖ + (joint 𝒰 (fun _ => Y.gauss.mean) fun p => (1 - ((f p.1).1 p.2).rank) * ((g p.1).1 p.2).rank) - ε ≤ ‖x * const Y 𝒰 c + y * const Y 𝒰 c'‖ := by
  obtain ⟨c, c', h⟩ := exists_general x y e
  obtain ⟨S, a, b⟩ := d
  have := ((Rand.near_range (x := val x) (b := fun i => (f i).1) (hu.map val) (congrArg val p)).of_le₂
    (Rand.near_range (x := val y) (b := fun i => (g i).1) (hw.map val) (congrArg val q)) fun _ _ => dist_sup_sup ..).rk_eq
  refine ⟨c, -c', le_of_eq_of_le ?_ (h.trans_eq (by simp [sub_eq_add_neg]))⟩
  rw [this, ← norm_mul_unit x hu, p, norm_def, val_of, Rand.of_apply, Rand.norm_mk, ← Weight.map_add]
  congr 2; ext ⟨i, y⟩
  rw [Indep.rk_sup ⟨S, Class.HasMap.image (on_of_lies (a.apply i) y) (Class.top _), Class.HasMap.image (on_of_lies (b.apply i) y) (Class.top _)⟩]
  unfold Bop.rank; ring

end Frac

variable (E : T.Ergodic)

def shifts : Set Γ := ⋃ m : ℕ, Set.range (E _ (Nat.one_div_pos_of_nat (n := m))).choose_spec.choose

theorem countable_shifts : (shifts E).Countable := Set.countable_iUnion fun _ => Set.countable_range _

theorem exists_shift (e : 0 < ε) (b : ℕ → _) (r : ℕ → _) (a : ℕ → Y.ring) (h : ℕ × Y.Pt → ℝ) (ψ : ℕ → Bop K → ℝ) {s t m : ℕ → ℝ} {μ : ℝ} (hh : ∀ p, h p ∈ Set.Icc 0 1)
    (hψ : ∀ i c, ψ i c ∈ Set.Icc 0 1) (l : ∀ i, s i < t i) (le : ∀ i c, lenIn (s i) (t i) c ≤ (t i - s i) * ψ i c)
    (ge : ∀ i, (t i - s i) * m i ≤ (T.vertex (b i) (r i)).length (s i) (t i) (a i).1) (lim : Tendsto m 𝒰 (𝓝 μ)) :
    ∃ u ∈ shifts E, joint 𝒰 (fun i => (T.vertex (b i) (r i)).mean) h * μ - ε ≤
      joint 𝒰 (fun i => (T.vertex (b i) (r i)).mean) fun p => h p * ψ p.1 ((a p.1).1 (T.move (u, 1) p.2)) := by
  obtain ⟨N, small⟩ := exists_nat_one_div_lt e
  obtain ⟨k, u, mem, mix⟩ : ∃ (k : ℕ) (g : Fin (k + 1) → Γ), (∀ j, g j ∈ shifts E) ∧ ∀ b r D, ∀ a ∈ Y.forms D, ∀ s t,
      (T.vertex b r).mean (fun y => |(∑ j, lenIn s t (a (T.move (g j, 1) y))) / (k + 1) - (T.vertex b r).length s t a|) ≤ 1 / (N + 1) * |t - s| :=
    ⟨_, _, fun j => Set.mem_iUnion.2 ⟨N, j, rfl⟩, (E _ (Nat.one_div_pos_of_nat (n := N))).choose_spec.choose_spec⟩
  obtain ⟨F, eF⟩ : ∃ F : _ → ℕ × Y.Pt → ℝ, ∀ j p, F j p = ψ p.1 ((a p.1).1 (T.move (u j, 1) p.2)) := ⟨_, fun _ _ => rfl⟩
  have bh : Bdd h := .of_mem hh
  have bF (j) : Bdd (F j) := .of_mem fun p => eF j p ▸ hψ ..
  have := le_of_tendsto_of_tendsto' (((tendsto_joint 𝒰 (fun i => (T.vertex (b i) (r i)).mean) h bh).mul lim).sub_const ε)
    ((tendsto_finsetSum .univ fun j _ => tendsto_joint 𝒰 (fun i => (T.vertex (b i) (r i)).mean) _ (bh.mul (bF j))).div_const (k + 1)) fun i => by
      have p := sub_pos.2 (l i)
      have mix := mix (b i) (r i) _ _ (a i).2.choose_spec (s i) (t i)
      have := (T.vertex (b i) (r i)).mean.mono (f := fun y => h (i, y) * ((t i - s i) * m i))
        (g := fun y => |(∑ j, lenIn (s i) (t i) ((a i).1 (T.move (u j, 1) y))) / (k + 1) - (T.vertex (b i) (r i)).length (s i) (t i) (a i).1| +
          (t i - s i) * ((∑ j, h (i, y) * F j (i, y)) / (k + 1))) (fun y => by
          have : (∑ j, lenIn (s i) (t i) ((a i).1 (T.move (u j, 1) y))) / (k + 1) ≤ (t i - s i) * ((∑ j, F j (i, y)) / (k + 1)) := by
            rw [← mul_div_assoc, Finset.mul_sum]; gcongr; rw [eF]; exact le ..
          rw [← Finset.mul_sum, mul_div_assoc]
          generalize (∑ j, lenIn (s i) (t i) ((a i).1 (T.move (u j, 1) y))) / (k + 1) = x at this
          cases abs_cases (x - (T.vertex (b i) (r i)).length (s i) (t i) (a i).1) <;> nlinarith [(hh (i, y)).1, (hh (i, y)).2, ge i])
        ((bh.comp _).mul (.const _)) (.add (by fun_prop) (.mul (.const _) (.div_const (.sum _ fun j => (bh.mul (bF j)).comp (i, ·)) _)))
      simp only [Weight.map_add, Weight.const_mul, Weight.mul_const, Weight.div_const, Weight.map_sum] at this
      rw [abs_of_pos p] at mix
      exact le_of_mul_le_mul_left (by nlinarith) p
  rw [le_div_iff₀' (by positivity)] at this
  obtain ⟨j, -, h⟩ := Finset.exists_le_of_sum_le (f := fun _ => joint 𝒰 (fun i => (T.vertex (b i) (r i)).mean) h * μ - ε) Finset.univ_nonempty
    (.trans (by simp [mul_sub]) this)
  exact ⟨u j, mem j, by simpa only [eF] using h⟩

theorem Frac.spread (a b : Frac Y 𝒰) (e : 0 < ε) : ∃ u ∈ shifts E, ∀ g : Laurent.Sym, g • move T (fun _ => (u, 1)) b ⫫ a → ∀ θ, IsUnit θ →
    ∃ c c', 1 - (1 - ‖a‖) * (1 - ‖b‖) - ε ≤ ‖a * const Y 𝒰 c + g • move T (fun _ => (u, 1)) b * θ * const Y 𝒰 c'‖ := by
  obtain ⟨⟨c, f, uc, p⟩, d, g, ud, q⟩ := And.intro a.exists_denom b.exists_denom
  have e' : 0 < ε / 4 := by positivity
  choose t pos l using fun i => ((eventually_gt_atTop 0).and ((Y.gauss.tendsto_length (g i).2.choose_spec 0).eventually_const_le (sub_lt_self _ e'))).exists
  obtain ⟨u, mem, h⟩ := exists_shift E e' (fun _ => 1) (fun _ => 0) g (fun p => 1 - ((f p.1).1 p.2).rank) (fun _ c => c.rank)
    (by simp [Bop.rank_nonneg, Bop.rank_le_one]) (by simp [Bop.rank_nonneg, Bop.rank_le_one]) pos
    (fun i _ => (FilledFibreForms.len_inf_ball_le ..).trans (by simp [abs_of_pos (pos i), Bop.rank])) (fun i => by simpa [T.vertex_zero] using (le_div_iff₀' (pos i)).1 (l i))
    ((tendsto_rank 𝒰 g).sub_const (ε / 4))
  have nf : (joint 𝒰 (fun _ => Y.gauss.mean) fun p => ((f p.1).1 p.2).rank) = ‖a‖ := by rw [← norm_mul_unit a uc, p, norm_def, val_of, Rand.of_apply, Rand.norm_mk]
  simp only [T.vertex_zero, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, nf, ← q, norm_mul_unit _ ud] at h
  refine ⟨u, mem, fun s ap θ w => ?_⟩
  obtain ⟨π, fix, ap⟩ := ap.exists_copy (s • fun i => moveRing T (u, 1) (g i))
  obtain ⟨ρ, fix', ap⟩ := ap.symm.exists_copy f
  obtain ⟨c, c', r⟩ := exists_of_apart (x := a) (y := s • move T (fun _ => (u, 1)) b * θ) (u := ρ • of 𝒰 c) (w := θ⁻¹ * π • s • move T (fun _ => (u, 1)) (of 𝒰 d))
    (by simpa) ((isUnit_inv w).mul (by simpa using ud.map _)) (by rw [← smul_of, ← p, smul_mul', fix'])
    (by rw [← smul_of, ← smul_of, ← move_of T fun _ => (u, 1), ← q, map_mul, smul_mul', smul_mul', fix, mul_assoc, mul_inv_left w]) ap (half_pos e)
  simp only [Pi.smul_apply, coe_smul_ring, Bop.rank_perm, coe_moveRing, Function.comp_apply] at r
  exact ⟨c, c', by nlinarith [norm_nonneg a]⟩

end SteinbergForms.Cover
