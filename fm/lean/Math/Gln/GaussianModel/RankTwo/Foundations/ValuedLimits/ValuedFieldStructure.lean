import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Length

noncomputable section
namespace RankTwoForms.Prevaluation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Topology Maass.Reduction.ValuationRanks.Valuations
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap ker map_mono comap_mono
open Maass.Adic (Scalars)

variable {L : Lin} [Tensor L] [Complete L] {ι κ : Type} [Finite ι] [Finite κ] {t : ℝ} (ϖ : Prevaluation L)

@[instance_reducible] def data : ValuedField.Data L where
  lin := ϖ.lin
  res := ϖ.Ω
  sub := ϖ.sub
  span := ϖ.span
  integers := ϖ.plain
  twist := ϖ.twist
  scalar t := (LinearEquiv.smulOfNeZero _ (L.Map Unit Unit) _ (ϖ.ne_zero t)).toAddEquiv
  scalarGraph t := (Scalars.val (ϖ t)).graph
  move := ϖ.move
  len := length
  red := ϖ.point
  fib := ϖ.fib
  const := ϖ.const

theorem ball_eq : @ValuedField.ball L _ ι _ ϖ.data t = ϖ.twist t ϖ.plain := congrArg (ϖ.twist t ·) pow_plain
theorem ball_zero : @ValuedField.ball L _ ι _ ϖ.data 0 = ϖ.plain := ϖ.ball_eq.trans twist_zero
theorem lat_eq {X} : @ValuedField.lat L _ ι _ ϖ.data X = ϖ.sub X ⊓ ϖ.plain := congrArg (ϖ.sub X ⊓ ·) ϖ.ball_zero

omit [Complete L] in
theorem col_smul (z : Scalars L) (x : ι → L.Map Unit Unit) : (col fun i => z • x i) = z • col x := by ext; simp [col_apply, smul_def, diag_apply]

variable {ϖ}

theorem exists_lead (Y : ϖ.Mod ι) : ∃ a : L.Map ι ι, ϖ.Integral a ∧ Has Y a ∧ a.range = ϖ.span Y ∧
    ∀ t > 0, rk (ϖ.fib (ϖ.twist (-t) Y)) = rk (ϖ.fib (ϖ.twist (-t) (ϖ.cols a))) := by
  obtain ⟨a, i, e⟩ := exists_cols (inf_le_right (a := Y))
  refine ⟨a, i, cols_le.1 (e.trans_le inf_le_left), by rw [← ϖ.span_cols, e]; simp, fun t p => ?_⟩
  have : (ϖ.plain : ϖ.Mod ι) ≤ ϖ.twist (-t) ϖ.plain := by simpa using twist_le (Y := ϖ.twist (-t) (ϖ.plain : ϖ.Mod ι)) p.le
  rw [e, Hom.map_inf, ← fib_inf_plain (_ ⊓ _), inf_assoc, inf_eq_right.2 this, fib_inf_plain]

theorem Proper.tendsto_zero (h : ϖ.Proper) (Y : ϖ.Mod ι) : Tendsto (fun t => rk (ϖ.fib (ϖ.twist (-t) Y))) (𝓝[>] 0) (𝓝 (rk (ϖ.fib Y))) := by
  obtain ⟨a, i, m, -, e⟩ := exists_lead Y; obtain ⟨g, k⟩ := exists_value i
  refine tendsto_order.2 ⟨fun c l => eventually_nhdsWithin_of_forall fun t p => l.trans_le (rk_mono (ϖ.fib.mono ?_)), fun c l => ?_⟩
  · simpa using twist_le (Y := ϖ.twist (-t) Y) p.out.le
  obtain ⟨s, r, p⟩ := (((h.small k).eventually_lt_const ((rk_mono (m.le_fib k)).trans_lt l)).and self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT p] with t m using (e t m.1).trans_lt ((lead_le_r a m.2).trans_lt r)

theorem Proper.tendsto_atTop (h : ϖ.Proper) (Y : ϖ.Mod ι) : Tendsto (fun t => rk (ϖ.fib (ϖ.twist (-t) Y))) atTop (𝓝 (rk (ϖ.span Y))) := by
  obtain ⟨a, i, -, r, e⟩ := exists_lead Y
  refine r ▸ tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.large i) tendsto_const_nhds ?_ ?_ <;> filter_upwards [eventually_gt_atTop 0] with t p <;> rw [e t p]
  exacts [r_le_lead a, (lead_le_r a (lt_add_one t)).trans (ϖ.r_le_rk ..)]

@[instance_reducible] def Proper.valuedField (h : ϖ.Proper) (s : ϖ.Saturated) : ValuedField L where
  data := ϖ.data
  rich := ⟨ϖ.constants.rich.hasPackingsAndSwaps_of_le_of_le le_top fun _ _ X _ => ϖ.constants.old X⟩
  complete_res := ϖ.complete
  rich_residue := h.rich
  const_isRich := ϖ.constants.rich
  const_compatibility := ϖ.constants.old
  red_sup_const x y := ϖ.val.map_sup_of_rk (ϖ.constants.rk_sup x y)
  red_surjective := h.onto
  span_sub := ϖ.span_sub
  le_sub_span _ := ϖ.span_le.1 le_rfl
  span_integers := ϖ.span_plain
  exists_image {ι} _ (Y : ϖ.Mod ι) := by
    obtain ⟨a, X, rfl⟩ := exists_generator Y
    refine ⟨(X.comap (.snd - .fst)).relComp a.graph, ?_⟩
    rw [ball_zero]; change (ϖ.sub _).relImage ϖ.plain = ϖ.cols a ⊔ ϖ.sub X
    rw [Hom.map_relComp, relImage_relComp, relImage_plain, ← cols_eq_via]; generalize ϖ.cols a = Y
    ext; simp [Lin.Sub.Rel, mem_sup, ← eq_sub_iff_add_eq']
  twist_zero _ := twist_zero (ϖ := ϖ)
  twist_twist _ _ _ := twist_twist (ϖ := ϖ)
  twist_le _ := twist_le (ϖ := ϖ)
  mem_twist {ι _ t Y x} := (mem_iff_has (ϖ := ϖ)).trans (has_twist.trans (.trans
    (congrArg _ ((inv_smul_eq_iff₀ (ϖ.ne_zero t)).2 (col_smul (ϖ t) x))).to_iff mem_iff_has.symm))
  mem_scalarGraph {t} (x : Unit ⊕ Unit → L.Map Unit Unit) := (mem_iff_has (ϖ := ϖ)).trans <| has_sub.trans <|
    show (∀ w, col x w ∈ (Scalars.val (ϖ t)).graph) ↔ x (.inr ()) = ϖ t • x (.inl ()) by
      rw [eq_comm, Lin.Map.ext_iff]; simp only [Lin.Map.mem_graph, col_apply, smul_def, diag_unit]; rfl
  perm_scalarGraph g t := On.fixed (ϖ t).on_val (by simp)
  move_sub := move_sub (ϖ := ϖ)
  move_integers := move_plain (ϖ := ϖ)
  len_sup _ _ := length_sup (ϖ := ϖ)
  len_inf _ _ := length_inf (ϖ := ϖ)
  len_nonneg _ _ := length_nonneg (ϖ := ϖ)
  le_of_len := h.le_of_length
  len_add := length_add (ϖ := ϖ)
  len_exact {ι κ} _ _ f (Y Z : ϖ.Mod ι) (l : Z ≤ Y) w := by
    change length (Y ⊓ ker f) (Z ⊓ ker f) + length (Y.map f) (Z.map f) = length Y Z
    rw [← length_add le_sup_right (sup_le (inf_le_left (b := ker f)) l) w, add_comm, length_sup, length_map, ← length_inf, Lin.Sub.comap_map, inf_comm,
      sup_inf_assoc_of_le _ l, ← length_inf (Y := Y ⊓ ker f) (Z := Z)]
    congr 2 <;> order
  len_move g _ _ := length_move (ϖ := ϖ) g
  len_ball {ι} _ (Y : ϖ.Mod ι) θ l p := by
    obtain ⟨a, i, rfl⟩ := exists_cols (Y := Y) (l.trans_eq ϖ.ball_zero)
    rw [ball_eq]; exact (length_cols i p).trans (intervalIntegral.integral_congr_ae ((ae_lead (ϖ := ϖ) a).mono fun _ e _ => e.symm))
  fib_sub := fib_sub (ϖ := ϖ)
  fib_inf_ball Y := by rw [ball_zero]; exact fib_inf_plain (ϖ := ϖ) Y
  fib_ball {ι _ t} p := by
    rw [ball_eq]
    exact le_bot_iff.1 (fib_le (ϖ := ϖ) (X := ⊥) fun _ _ a g m k => by simp [k.unique (ϖ.hasValue_zero (has_plain.1 (has_twist.1 m)) p)])
  fib_map f _ l := fib_map (ϖ := ϖ) f (l.trans_eq ϖ.ball_zero)
  fib_move := fib_move (ϖ := ϖ)
  exists_lat_le Y := (exists_has_proj (ϖ := ϖ) Y).imp fun X h => ⟨(ϖ.lat_eq.trans (cols_proj X).symm).trans_le (cols_le.2 h.1), h.2⟩
  tendsto_lead_zero := h.tendsto_zero
  tendsto_lead_atTop := h.tendsto_atTop
  exists_limit := s.exists_limit

theorem Proper.exists_valuedField (h : ϖ.Proper) (s : ϖ.Saturated) : ∃ _ : ValuedField L, ValuedField.Data.const = ϖ.const ∧
    (∀ s, ValuedField.scalarGraph s = (Scalars.val (ϖ s)).graph) ∧
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) {θ}, 0 < θ → ValuedField.test θ f X = ϖ.test θ f X :=
  ⟨h.valuedField s, rfl, fun _ => rfl, fun f X θ p => by
    let _ := h.valuedField s
    rw [ValuedField.test, div_eq_iff p.ne', mul_comm, ← length_map_lat f X p]
    exact congrArg₂ (fun Y Z => length (ϖ := ϖ) (Y.map f) Z) ϖ.lat_eq ϖ.ball_eq⟩

end RankTwoForms.Prevaluation
