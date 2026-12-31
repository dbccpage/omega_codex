import Gln.GaussianModel.Varieties.Transfer.GermAction
noncomputable section
namespace GaussianVarieties.Transfer
open Matrix Module Filter Topology GaussianCohomology GaussianFoundations.Laurent
open Fintype (card)
attribute [local irreducible] mrank rdim Problem.sol Germs.dim
variable {S : Blocks} {F R I J α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype J] [Fintype α] {m : J → S.Mark} {a : S.ι → ℝ} {b t ε : ℝ}

theorem Course.ideal_eq {l : Ultrafilter I} (C : Course m a l) {i j} {m' : S.Mark} {u : S.ι → ℕ} (len : ∀ k, (m j k).length = (m' k).length)
    (h : ∀ k t, ((m' k).get (t.cast (len k))).1 = MvPolynomial.map (C.σ k) '' ((m j k).get t).1 ∧ ⌈((m' k).get (t.cast (len k))).2 * u k⌉₊ = C.n k j i t) :
    C.ideal i j = m'.ideal u := iSup_congr fun k => by simp only [mark_eq _ (len k) fun t => (h k t).1, (h ..).2]

theorem Course.ideal_map {l : Ultrafilter I} (C : Course m a l) {i j} {m' : S.Mark} {u : S.ι → ℕ} (r : S.ι → ℝ)
    (e : ∀ k, m' k = (m j k).map fun p => (MvPolynomial.map (C.σ k) '' p.1, r k * p.2)) (h : ∀ k t, C.n k j i t = ⌈((m j k).get t).2 * (r k * u k)⌉₊) : C.ideal i j = m'.ideal u := by
  obtain rfl := funext e
  exact C.ideal_eq (by simp) fun k t => by rw [h, mul_left_comm, ← mul_assoc]; simp

theorem units_mul (s t : ℝ) (k) : S.units (s * t) k = S.units s k * S.units t k := by unfold Blocks.units; split_ifs <;> simp

theorem vol_units_mul (s t : ℝ) : S.vol (S.units (s * t)) = S.vol (S.units s) * S.vol (S.units t) := by simp [Blocks.vol, units_mul, mul_pow, Finset.prod_mul_distrib]

variable (γ : Germs F R)

theorem tendsto_n : Tendsto (fun i => (γ.n i : ℝ)) γ.filter atTop := tendsto_natCast_atTop_iff.2 γ.tendsto

variable (m a) in
abbrev course (σ : Qbar →+* Qbar) (pos : 0 < t) : Course m a γ.filter :=
  .real m a (fun _ => σ) (fun _ i => t * γ.n i) (fun _ _ => by positivity) fun _ => (tendsto_n γ).const_mul_atTop pos

omit [Fintype J] in
theorem Course.sections {l : Ultrafilter I} (C : Course m a l) (pos : ∀ k, S.moving k → 0 < a k) :
    Tendsto (fun i => finrank Qbar (S.sections (C.g · i)) / S.vol (C.u · i)) l (𝓝 (γ.dim (∅ : Problem S F Unit) a)) := by
  obtain ⟨v, h⟩ := exists_sections S a pos
  convert h C
  refine tendsto_nhds_unique (γ.tendsto_dim_lift Set.finite_empty a) ((h (.real m a (fun _ => .id _) _ (by simp) fun _ => tendsto_n γ)).congr fun i => ?_)
  rw [Germs.scaled, Problem.size, Problem.map, Set.image_empty, Problem.rdim_sol_empty_eq_card_mul, Fintype.card_unit, Nat.cast_one, one_mul]
  exact congrArg (fun g => (finrank Qbar (S.sections g) : ℝ) / _) (by simp)

theorem reads (σ : Qbar →+* Qbar) (ht : 0 < t) (hb : 0 < b) (pos : ∀ k, S.moving k → 0 < a k) (f : J → α → F) : ∃ U : Limit R (Leg S) γ.filter fun i => ⌈t * b * γ.n i⌉₊,
    (course m a γ σ ht).Reads Qbar b (fun s => U.x (s.1, σ s.2.1, s.2.2)) (U.φ <| γ.emb <| algebraMap Qbar F ·) (U.φ <| γ.emb <| f · ·)
      (card α * γ.dim (∅ : Problem S F Unit) a - γ.dim (.range fun j => ((m j).move σ t, f j)) (S.units t * a) / S.vol (S.units t)) := by
  have p (i) : (0 : ℝ) < γ.n i := mod_cast γ.pos i
  have eq (i j) : (course m a γ σ ht).ideal i j = ((m j).move σ t).ideal (S.units (γ.n i)) := (course m a γ σ ht).ideal_map (S.units t)
    (fun k => by by_cases h : S.moving k <;> simp [Blocks.Mark.move, Blocks.units, h, MvPolynomial.map_id]) fun k x => by rw [Course.real_n, units_mul, Blocks.cast_units]
  have vol (i) : 0 < S.vol ((course m a γ σ ht).u · i) := S.vol_pos (S.units_pos (mul_pos ht (p i)))
  have width (k : Moving S) : Tendsto (fun i => ⌈t * b * γ.n i⌉₊ / (course m a γ σ ht).u k i) γ.filter (𝓝 b) :=
    (Tendsto.comp (Rate.ceil hb.le) ((tendsto_n γ).const_mul_atTop ht)).congr (by simp [Blocks.units, k.2, mul_left_comm, mul_assoc])
  obtain ⟨U, r, lim, h⟩ := (course m a γ σ ht).exists_limit (m' := fun _ j => (m j).move σ t) (u := fun i => S.units (γ.n i)) (w := fun i => ⌈t * b * γ.n i⌉₊) (b := b)
    eq vol (Course.sections γ _ pos) (fun i => by have := p i; positivity) width (γ.lift <| f · ·)
  use U
  convert h using 1
  · ext s; simp [s.1.1.2]
  · simp [AlgHomClass.commutes]
  · simp
  rw [sub_eq_iff_comm]
  refine tendsto_nhds_unique lim (((γ.tendsto_dim _ f _ (fun _ _ => γ.mk_lift _) _).div_const _).congr fun i => ?_)
  rw [Germs.scaled, div_div, mul_comm (S.vol _), ← vol_units_mul]
  exact congrArg (fun g => rdim R (Problem.sol _ _ g) / _) (by simp [units_mul, mul_left_comm, mul_assoc])

theorem exists_range {X Y : Type} {W : Set (X × Y)} (h : W.Finite) : ∃ (n : ℕ) (m : Fin n → X) (f : Fin n → Y), W = .range fun j => (m j, f j) :=
  h.fin_embedding.imp fun _ ⟨e, h⟩ => ⟨(e · |>.1), (e · |>.2), h.symm⟩

@[simp] theorem move_id (m : S.Mark) : m.move (.id _) 1 = m := funext fun _ => by simp [Blocks.Mark.move, MvPolynomial.map_id]

theorem reads_one (hb : 0 < b) (pos : ∀ k, S.moving k → 0 < a k) (f : J → α → F) : ∃ U : Limit R (Leg S) γ.filter fun i => ⌈1 * b * γ.n i⌉₊,
    (course m a γ (.id _) one_pos).Reads Qbar b U.x (U.φ <| γ.emb <| algebraMap Qbar F ·) (U.φ <| γ.emb <| f · ·)
      (card α * γ.dim (∅ : Problem S F Unit) a - γ.dim (.range fun j => (m j, f j)) a) := by
  simpa [show S.units (1 : ℝ) = 1 from funext fun _ => ite_self _, Blocks.vol] using reads (m := m) γ (.id _) one_pos hb pos f

variable {γ} in
theorem _root_.GaussianVarieties.Germs.MovesLine.isSymmetry {σ : Qbar ≃+* Qbar} {φ : F →ₒ[Qbar] F} (h : γ.MovesLine σ t φ) : γ.IsSymmetry σ t φ := ⟨h.pos, fun {S α _} W a pos => by
  wlog fin : W.Finite generalizing W
  · refine tendsto_nhds_unique (γ.tendsto_dim_of_subset (fun s => Set.image_mono (W.part_subset s)) (Set.forall_mem_image.2 fun w m => ?_) _)
      (((γ.tendsto_dim_part W a).const_mul _).congr fun s => (this _ (W.part_finite s)).symm)
    exact (Problem.eventually_subset_part (Set.finite_singleton w) (by simpa)).mono fun _ h => ⟨w, h rfl, rfl⟩
  obtain ⟨n, m, f, rfl⟩ := exists_range fin
  rw [mul_comm (S.vol _), ← div_eq_iff (S.vol_pos (S.units_pos h.pos)).ne', Problem.move, ← Set.range_comp]
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨E, est⟩ := exists_estimate (m := m) (fun _ _ => good_field) (fun _ _ => over_bar _) (fun k _ => pos k) (half_pos hε)
  obtain ⟨U, x⟩ := reads_one (m := m) γ E.b_pos (fun k _ => pos k) f
  obtain ⟨V, y⟩ := reads (m := m) γ σ h.pos E.b_pos (fun k _ => pos k) (φ <| f · ·)
  have := E.value_congr (x := U.x) (x' := fun s => V.x (s.1, σ s.2.1, s.2.2)) (φ := U.φ.comp γ.emb) (φ' := V.φ.comp (γ.emb.comp φ : F →+* UltraPower R γ.filter)) (fun A => by
    have a := U.lineRank A
    have b := V.lineRank (A.map (Sum.map (fun s => (s.1, σ s.2.1, s.2.2)) φ))
    rw [h.out A E.b_pos, Matrix.map_map, Sum.elim_comp_map] at b
    conv_rhs at a => rw [one_mul]
    convert a.trans b.symm using 3 <;> ext (_ | _) <;> simp) (algebraMap Qbar F) f
  replace x := abs_le.1 (est x); replace y := abs_le.1 (est y)
  simp [Real.dist_eq, abs_le, Function.comp_def, AlgHomClass.commutes] at this x y ⊢
  constructor <;> linarith⟩

variable (R α) in
theorem _root_.GaussianVarieties.Problem.exists_near (m : J → S.Mark) (pos : ∀ k, S.moving k → 0 < a k) (p : 0 < ε) : ∃ η > 0, ∀ᶠ n : ℕ in atTop,
    ∀ (m' : J → S.Mark) (g : S.ι → ℤ) (f : J → α → R), (∀ j, (m j).Near η (m' j)) → (∀ k, if S.moving k then |g k - a k * n| ≤ η * n else g k = ⌈a k⌉) →
      |rdim R (Problem.sol (.range fun j => (m' j, f j)) (S.units n) g) -
        rdim R (Problem.sol (.range fun j => (m j, f j)) (S.units n) fun k => ⌈a k * S.units n k⌉)| ≤ ε * S.vol (S.units (n : ℝ)) := by
  by_contra! bad
  choose n big m' g f near deg bad using fun i : ℕ => (bad (1 / (i + 1)) (by positivity)).forall_exists_of_atTop (i + 1)
  let l := hyperfilter ℕ
  have hn (i) : (0 : ℝ) < n i := mod_cast i.succ_pos.trans_le (big i)
  replace big : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_iff.2 ((tendsto_atTop_mono big (tendsto_add_atTop_nat 1)).mono_left Nat.hyperfilter_le_atTop)
  have lim {x : ℕ → ℝ} {c} (h : ∀ i, |x i - c * n i| ≤ 1 / (i + 1) * n i + 1) : Tendsto (fun i => x i / n i) l (𝓝 c) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (by simp) (fun i => by rw [Real.dist_eq, div_sub' (hn i).ne', abs_div, Nat.abs_cast, mul_comm]; grw [h]; simp [add_div, (hn i).ne'])
      (add_zero (0 : ℝ) ▸ (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).add big.inv_tendsto_atTop)
  let C := Course.real m a (fun _ => .id _) _ (fun _ i => (hn i).le) fun _ => big
  have get (i j k t) := (near i j k).get (i := (t : Fin (m j k).length)) t.2 (t.cast (near i j k).length_eq).2
  let D : Course m a l := { C with
    g k i := g i k
    n k j i t := ⌈((m' i j k).get (t.cast (near i j k).length_eq)).2 * S.units (n i) k⌉₊
    fixed k h i := ⟨(C.fixed k h i).1, by simpa [h] using deg i k, fun j => funext fun t => by have := (get i j k t).2.2; simp [h, sub_eq_zero] at this; simp [Blocks.units, h, this]⟩
    moving k h := by
      simp only [C, Course.real_u, Tends, Blocks.units, h, ite_true]
      refine ⟨(C.moving k h).1, lim fun i => ((ite_eq_left h).mp (deg i k)).trans (by simp), fun j t => ?_⟩
      split_ifs with p
      · refine lim fun i => (abs_sub_le _ (((m' i j k).get (t.cast (near i j k).length_eq)).2 * n i) _).trans ((add_comm ..).trans_le (add_le_add ?_
          (Nat.abs_ceil_sub_le (mul_pos ((get i j k t).2.1.1 p) (hn i)).le)))
        rw [← sub_mul, abs_mul, Nat.abs_cast, abs_sub_comm]; gcongr; exact (get i j k t).2.2.trans_eq (ite_eq_left h)
      · exact fun i => Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 (mt (get i j k t).2.1.2 p)) (hn i).le) }
  obtain ⟨E, est⟩ := exists_estimate (m := m) (fun _ _ => good_field) (fun _ _ => over_bar _) pos (ε := ε / 3) (by positivity)
  obtain ⟨v, hv⟩ := exists_sections S a pos
  have vol (i) := S.vol_pos (S.units_pos (hn i))
  have w (i) := Nat.ceil_pos.2 (mul_pos E.b_pos (hn i))
  have width (k : Moving S) : Tendsto (fun i => ⌈E.b * n i⌉₊ / S.units (n i : ℝ) k) l (𝓝 E.b) := (Tendsto.comp (Rate.ceil E.b_pos.le) big).congr (by simp [Blocks.units, k.2])
  obtain ⟨U, r, t, x⟩ := C.exists_limit (m' := fun _ => m) (u := fun i => S.units (n i)) (fun i j => C.ideal_eq (fun _ => rfl) (by simp [C, MvPolynomial.map_id]))
    vol (hv C) w width fun j p => (f · j p)
  obtain ⟨V, s, t', y⟩ := D.exists_limit (m' := m') (u := fun i => S.units (n i)) (fun i j => D.ideal_eq (fun k => (near i j k).length_eq) fun k t =>
    ⟨by simpa [D, C, MvPolynomial.map_id] using (get i j k t).1.symm, rfl⟩) vol (hv D) w width fun j p => (f · j p)
  have := E.value_congr (x := U.x) (x' := V.x) (φ := U.φ.comp (ultraMk Qbar R l)) (φ' := V.φ.comp (ultraMk Qbar R l))
    (fun A => tendsto_nhds_unique (U.tendsto A id) (V.tendsto A id)) (algebraMap Qbar _) fun j p => (f · j p)
  have far := ge_of_tendsto' (t'.sub t).abs (b := ε) fun i => by
    change _ ≤ |_ / S.vol (S.units _) - _ / S.vol (S.units _)|
    rw [← sub_div, abs_div, abs_of_pos (vol i), le_div_iff₀ (vol i)]
    exact (bad i).le.trans_eq (congrArg (fun g => |_ - rdim R (Problem.sol _ _ g)|) (by simp [C]))
  replace x := abs_le.1 (est x); replace y := abs_le.1 (est y)
  simp [C, D] at this x y
  obtain h | h := le_abs.1 far <;> linarith

end GaussianVarieties.Transfer
