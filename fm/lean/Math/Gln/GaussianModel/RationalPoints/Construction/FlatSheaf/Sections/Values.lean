import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.ValueSheaf

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Spot
open Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U ι κ : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ] {σ : Spot c U} {A B : L.Sub ι} {X Y : ℕ → L.Sub ι} {s t : Finset ℕ} {T : Set Site}

def unit (σ : Spot c U) : ℝ := σ.grid.ε / (2 * σ.F.width)

theorem unit_pos (σ : Spot c U) : 0 < σ.unit := div_pos σ.good.pos (mul_pos two_pos σ.F.width_pos)

protected def Room (σ : Spot c U) (s : Finset ℕ) : Prop := s.card * σ.grid.ε < σ.w

theorem Room.mono (r : σ.Room s) (l : t ⊆ s) : σ.Room t := lt_of_le_of_lt (by have := σ.good.pos; gcongr) r

variable [c.spectrum.Growth] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]

private theorem sup_pow (Q R : L.Sub Unit) : (Q ⊔ R).pow ι = Q.pow ι ⊔ R.pow ι := by
  simpa only [top_inf_eq] using inf_pow_sup (X := (⊤ : L.Sub ι)) (Q := Q) (Q' := R) .top_left .top_left

namespace Has
variable (h : σ.Has A) (n : ℕ)
include h

protected theorem value_has_scalarMap (f : Matrix κ ι k) : σ.Has (A.scalarMap₂ f ⊔ σ.P.bot) := ⟨h.1.piece_has_scalarMap f, Class.sup _ (Class.kmap _ h.2) σ.has_bot.2⟩
protected theorem value_has_scalarComap (f : Matrix ι κ k) : σ.Has (A.scalarComap f ⊓ σ.P.top) := ⟨h.1.piece_has_scalarComap f, Class.inf _ (Class.kcomap _ h.2) σ.has_top.2⟩

theorem val_eq : σ.val n A = (σ.tr n σ.P.lo ⊔ σ.residue n).pow ι ⊓ σ.tr n A := by
  rw [sup_pow, ← PHom.map_pow _ σ.has_lo.moves, sup_inf_assoc_of_le _ (h.le_tr n), inf_comm]; rfl

theorem rk_val : rk (σ.val n A) = rk (σ.P.bot : L.Sub ι) + 2⁻¹ * σ.P.rk A := by
  rw [val, rk_sup_inf_pow (h.indep_tr n) (σ.has_bot.indep_tr n) (h.le_tr n), rk_residue, PartialRankEmbedding.rk_eq _ h.moves, PartialRankEmbedding.rk_eq _ σ.has_bot.moves, Piece.rk]

theorem val_inf (h' : σ.Has B) : σ.val n (A ⊓ B) = σ.val n A ⊓ σ.val n B := by
  rw [h.val_eq, h'.val_eq, (h.inf h').val_eq, PHom.map_inf _ h.moves h'.moves, inf_inf_distrib_left]

theorem indep_J : Indep (σ.val n A) (σ.grid.J n σ.F) := (On.indep_compl (σ.F.on_value subset_rfl) (h.off_val n)).symm

theorem sup_val_inf (h' : σ.Has B) :
    (σ.grid.J n σ.F).pow ι ⊔ σ.val n (A ⊓ B) = ((σ.grid.J n σ.F).pow ι ⊔ σ.val n A) ⊓ ((σ.grid.J n σ.F).pow ι ⊔ σ.val n B) := by
  simpa only [h.val_inf n h', sup_comm] using inf_sup_pow (h.indep_J n) (h'.indep_J n)

theorem val_kcomap (f : Matrix ι κ k) : σ.val n (A.scalarComap f ⊓ σ.P.top) = (σ.val n A).scalarComap f ⊓ σ.val n σ.P.top := by
  have := pow_le_scalarComap f (σ.tr n σ.P.lo ⊔ σ.residue n)
  rw [(h.value_has_scalarComap f).val_eq, h.val_eq, σ.has_top.val_eq, PHom.map_inf _ (Class.kcomap _ h.moves) σ.has_top.moves, Vars.tr_kcomap h.moves, scalarComap_inf]
  order

variable {v : U} (h' : σ.Has B) (q : σ.P.vars.IsFiniteDegreeSubquotient (σ.P.probe v) A B)
include h' q

theorem subquotient_translate : σ.wide.IsFiniteDegreeSubquotient (σ.P.probe v) (σ.tr n A) (σ.tr n B) := ⟨h.fin_tr n q.1, h'.fin_tr n q.2, PHom.mono _ h.moves h'.moves q.le, h'.tr_le n⟩

theorem splits_val : Splits σ.wide (σ.P.probe v) (σ.val n A) (σ.val n B) σ.P.vars (σ.P.probe v) (fun _ => A) (fun _ => B) {0} 2⁻¹ := by
  have p := splits_const (σ.coef_residue n) (σ.has_bot.subquotient_translate n h ⟨σ.P.fin_bot.fin v, q.1, h.bot_le, h.le_ambient_pow⟩) (h.subquotient_translate n h' q) σ.subset
    (on_residue σ.pole_off n) (σ.has_bot.on_tr n) (h.on_tr n) (h'.on_tr n)
  refine ⟨p.subq, fun _ => q, by norm_num, fun a => (p.h0_eq a).trans ?_⟩
  rw [rk_residue, ← σ.wide_list n, ((σ.fits_list n).agree σ.good.general _).h0 ⟨h.sh, h.le_ambient_pow⟩ ⟨h'.sh, h'.le_ambient_pow⟩ q]

end Has

theorem values_pow {Q : ℕ → L.Sub Unit} (h : ∀ k, σ.Has (Q k)) : (σ.values s Q).pow ι = σ.values s fun k => (Q k).pow ι := by
  have e k : σ.val k ((Q k).pow ι) = (σ.val k (Q k)).pow ι := by
    rw [(h k).val_eq, (h k).pow.val_eq, PHom.map_pow _ (h k).moves, pow_unit]; ext; simp only [Lin.Sub.mem_pow, mem_inf, forall_and]
  simp only [values_eq h, values_eq fun k => (h k).pow, e, pow_unit, ← sup_pow]
  ext; simp only [Lin.Sub.mem_pow, mem_inf, mem_finsetInf]; aesop

theorem pow_Φ_lo : (σ.Φ s σ.P.lo).pow ι = σ.Φ s σ.P.bot := values_pow fun _ => σ.has_lo
theorem pow_Φ_hi : (σ.Φ s σ.P.hi).pow ι = σ.Φ s σ.P.top := values_pow fun _ => σ.has_hi

variable (h : ∀ k, σ.Has (X k))
include h

theorem values_kcomap (f : Matrix ι κ k) : (σ.values s fun k => (X k).scalarComap f ⊓ σ.P.top) = (σ.values s X).scalarComap f ⊓ σ.Φ s σ.P.top := by
  have e n : (σ.grid.J n σ.F).pow κ ⊔ σ.val n ((X n).scalarComap f ⊓ σ.P.top) =
      ((σ.grid.J n σ.F).pow ι ⊔ σ.val n (X n)).scalarComap f ⊓ ((σ.grid.J n σ.F).pow κ ⊔ σ.val n σ.P.top) := by
    rw [(h n).val_kcomap, sup_comm, inf_sup_pow (Q := σ.grid.J n σ.F) (On.indep_compl (σ.F.on_value subset_rfl) (Class.kcomap _ ((h n).off_val n))).symm (σ.has_top.indep_J n),
      sup_comm _ (σ.val n (X n)), kcomap_sup_pow ((h n).indep_J n), sup_comm (σ.val n _)]
  have a := @pow_le_scalarComap _ _ _ _ _ _ _ _ _ f σ.vars.amb
  simp only [Φ, values_eq h, values_eq fun k => (h k).value_has_scalarComap f, values_eq fun _ => σ.has_top, e]
  ext x
  have := @a x
  simp only [mem_inf, mem_finsetInf, mem_scalarComap, forall_and] at this ⊢; tauto

theorem rk_values (r : σ.Room s) : rk (σ.values s X) = rk (σ.Φ s (σ.P.bot : L.Sub ι)) + σ.unit * ∑ k ∈ s, σ.P.rk (X k) := by
  have e {X : ℕ → L.Sub ι} (h : ∀ k, σ.Has (X k)) := rk_onGrid (n := σ.new) σ.good (fun k => (h k).off_val k) r fun k => (h k).val_le k
  rw [Φ, values_eq h, values_eq fun _ => σ.has_bot, ← onGrid, ← onGrid, e h, e fun _ => σ.has_bot]
  simp only [(h _).rk_val, σ.has_bot.rk_val, Finset.sum_add_distrib, ← Finset.mul_sum, Piece.rk_bot, Finset.sum_const_zero, unit]; ring

variable (h' : ∀ k, σ.Has (Y k))
include h'

theorem values_inf : (σ.values s fun k => X k ⊓ Y k) = σ.values s X ⊓ σ.values s Y := by
  simp only [values_eq h, values_eq h', values_eq fun k => (h k).inf (h' k), (h _).sup_val_inf _ (h' _)]
  ext; simp only [mem_inf, mem_finsetInf, forall_and]; tauto
theorem values_sup (r : σ.Room s) : (σ.values s fun k => X k ⊔ Y k) = σ.values s X ⊔ σ.values s Y := by
  have u k := (h k).sup (h' k)
  refine (eq_of_le_of_rk_le (sup_le (values_mono h u fun _ _ => le_sup_left) (values_mono h' u fun _ _ => le_sup_right)) (le_of_eq ?_)).symm
  have a := rk_sup_add_inf (σ.values s X) (σ.values s Y)
  have b := Finset.sum_congr (s₁ := s) rfl fun k _ => σ.P.rk_sup_add_inf (X k) (Y k)
  rw [← values_inf h h', rk_values h r, rk_values h' r, rk_values (fun k => (h k).inf (h' k)) r] at a
  simp only [Finset.sum_add_distrib] at b
  linear_combination rk_values u r + σ.unit * b - a
theorem excess_values_eq_unit_mul_sum (r : σ.Room s) : exc (σ.values s X) (σ.values s Y) = σ.unit * ∑ k ∈ s, exc (X k) (Y k) := by
  rw [excess_eq_rank_sub_rank_inf₂, ← values_inf h h', rk_values h r, rk_values (fun k => (h k).inf (h' k)) r]
  simp only [σ.P.excess_eq_piece_rk_sub, Finset.sum_sub_distrib]; ring
theorem dist_values (r : σ.Room s) : dist (σ.values s X) (σ.values s Y) = σ.unit * ∑ k ∈ s, dist (X k) (Y k) := by
  simp only [dist_eq_excess_add_excess, excess_values_eq_unit_mul_sum h h' r, excess_values_eq_unit_mul_sum h' h r, Finset.sum_add_distrib, mul_add]

theorem values_inf_part (l : t ⊆ s) : σ.values s X ⊓ σ.values t Y = σ.values s fun k => if k ∈ t then X k ⊓ Y k else X k := by
  rw [values_eq h, values_eq h', values_eq fun k => by split; exacts [(h k).inf (h' k), h k]]
  ext x
  have e k : x ∈ (σ.grid.J k σ.F).pow ι ⊔ σ.val k (if k ∈ t then X k ⊓ Y k else X k) ↔
      x ∈ (σ.grid.J k σ.F).pow ι ⊔ σ.val k (X k) ∧ (k ∈ t → x ∈ (σ.grid.J k σ.F).pow ι ⊔ σ.val k (Y k)) := by
    by_cases m : k ∈ t <;> simp [m, (h k).sup_val_inf k (h' k)]
  simp only [mem_inf, mem_finsetInf, e]
  exact ⟨fun a => ⟨a.1.1, fun k m => ⟨a.1.2 k m, a.2.2 k⟩⟩, fun a => ⟨⟨a.1, fun k m => (a.2 k m).1⟩, a.1, fun k m => (a.2 k (l m)).2 m⟩⟩

theorem values_sup_part (r : σ.Room s) (l : t ⊆ s) : σ.values s X ⊔ σ.values t Y = σ.values t fun k => X k ⊔ Y k := by
  have u k := (h k).sup (h' k)
  refine eq_of_le_of_rk_le (sup_le ((values_anti l).trans (values_mono h u fun _ _ => le_sup_left)) (values_mono h' u fun _ _ => le_sup_right)) (le_of_eq ?_)
  have a := rk_sup_add_inf (σ.values s X) (σ.values t Y)
  have b : ∑ k ∈ t, (σ.P.rk (X k ⊔ Y k) - σ.P.rk (Y k)) = ∑ k ∈ s, (σ.P.rk (X k) - σ.P.rk (if k ∈ t then X k ⊓ Y k else X k)) :=
    Finset.sum_subset_zero_on_sdiff l (by simp +contextual) fun k m => by simp only [m, ite_true]; linarith [σ.P.rk_sup_add_inf (X k) (Y k)]
  rw [values_inf_part h h' l, rk_values h r, rk_values h' (r.mono l),
    rk_values (X := fun k => if k ∈ t then X k ⊓ Y k else X k) (fun k => by split; exacts [(h k).inf (h' k), h k]) r] at a
  simp only [Finset.sum_sub_distrib] at b
  linear_combination rk_values u (r.mono l) + σ.unit * b - a

omit h' in
theorem values_scalarMap_sup_bot (r : σ.Room s) (f : Matrix κ ι k) : (σ.values s fun k => (X k).scalarMap₂ f ⊔ σ.P.bot) = (σ.values s X).scalarMap₂ f ⊔ σ.Φ s σ.P.bot := by
  have u n := (h n).value_has_scalarMap f
  have e {A B C : L.Sub ι} (l : A ≤ C) : exc A (B ⊓ C) = exc A B := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order
  refine (eq_of_le_of_rk_le (sup_le (scalarMap_le_iff_le_scalarComap.2 ?_) (values_mono (fun _ => σ.has_bot) u fun _ _ => le_sup_right)) (le_of_eq ?_)).symm
  · exact (values_mono h (fun n => (u n).value_has_scalarComap f) fun n _ => le_inf (scalarMap_le_iff_le_scalarComap.1 le_sup_left) (h n).le_top).trans ((values_kcomap u f).trans_le inf_le_left)
  have a := excess_values_eq_unit_mul_sum h (fun _ => σ.has_bot.value_has_scalarComap f) r
  rw [values_kcomap (fun _ => σ.has_bot) f, e (values_mono h (fun _ => σ.has_top) fun n _ => (h n).le_top)] at a
  simp only [e (h _).le_top, ← excess_scalarMap_eq_excess_scalarComap] at a
  rw [rk_values u r]; exact (eq_add_of_sub_eq' a).symm

variable {v : U} (q : ∀ k, σ.P.vars.IsFiniteDegreeSubquotient (σ.P.probe v) (X k) (Y k)) (r : σ.Room s) (φ : c.spectrum.N)
include q r

theorem splits_values : Splits σ.vars (Function.update (σ.P.probe v) σ.F φ) (σ.values s X) (σ.values s Y) σ.P.vars (σ.P.probe v) X Y s σ.unit := by
  have p k := (h k).splits_val k (h' k) (q k)
  refine ⟨subquotient_values h h' q φ, q, σ.unit_pos.le, fun a => ?_⟩
  rw [values_eq h, values_eq h']
  refine ((splits_onGrid σ.good (fun k => (h k).off_val k) (fun k => (h' k).off_val k) σ.lt_w r (fun k => (p k).subq) φ).h0_eq a).trans ?_
  simp only [(p _).h0_eq, Finset.sum_singleton, ← Finset.mul_sum, unit]; ring

theorem h0_values (a) : σ.vars.h0 (Function.update (σ.P.probe v) σ.F φ) (σ.values s X) (σ.values s Y) a =
    σ.unit * ∑ k ∈ s, σ.P.vars.h0 (σ.P.probe v) (X k) (Y k) a := (splits_values h h' q r φ).h0_eq a

theorem deg_values : σ.vars.deg (Function.update (σ.P.probe v) σ.F φ) (σ.values s Y) - σ.vars.deg (Function.update (σ.P.probe v) σ.F φ) (σ.values s X) =
    σ.unit * ∑ k ∈ s, (σ.P.vars.deg (σ.P.probe v) (Y k) - σ.P.vars.deg (σ.P.probe v) (X k)) := (splits_values h h' q r φ).deg_eq

theorem h1_values (a) : σ.vars.h1 (Function.update (σ.P.probe v) σ.F φ) (σ.values s X) (σ.values s Y) a =
    σ.unit * ∑ k ∈ s, σ.P.vars.h1 (σ.P.probe v) (X k) (Y k) a := (splits_values h h' q r φ).h1_eq a

theorem slopes_values : σ.vars.slopes (Function.update (σ.P.probe v) σ.F φ) (σ.values s X) (σ.values s Y) =
    ENNReal.ofReal σ.unit • ∑ k ∈ s, σ.P.vars.slopes (σ.P.probe v) (X k) (Y k) := (splits_values h h' q r φ).slopes_eq

end GaussianFoundations.Points.Construction.Flat.Spot
