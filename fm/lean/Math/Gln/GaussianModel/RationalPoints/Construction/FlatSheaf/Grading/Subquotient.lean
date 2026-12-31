import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.SequencesInPiece

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages.Chain.Tends
open Lin.Sub Filter Topology
open scoped NNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]
  {W : Stages c U I} {𝒰 : Ultrafilter I} {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K} {x : U}
  {C : W.Chain} {Q : Subquot K Unit} {r : ℝ≥0} (h : C.Tends Λ F fun l => if l = 0 then Q.bot else Q.top) (hr : r * Q.size = 1)
include h hr

theorem exists_limit : ∃ Λ' : (C.stages 1 r).Limit 𝒰 k Q.lin, ∀ {ι : Type} [Finite ι] {X} {Y : Q.lin.Sub ι},
    Λ'.To X Y ↔ C.Inside Λ 0 (fun n j => X n (j, 0)) (Q.raise Y) := by
  have lo {ι : Type} [Finite ι] : Λ.To (C.pow 0) (Q.bot.pow ι) := (h.lim 0).pow
  have hi {ι : Type} [Finite ι] : Λ.To (C.pow 1) (Q.top.pow ι) := (h.lim 1).pow
  refine ⟨⟨fun X Y => C.Inside Λ 0 (fun n j => X n (j, 0)) (Q.raise Y), fun i => ⟨fun | n, (j, 0) => i.has n j, fun | n, (j, 0) => i.lim.has.on n j⟩,
    fun {ι _ X} a => ?_, fun Y => ?_, fun i j => ?_, fun f i => ?_, fun f i => ?_, fun {ι _ X Y} i => ?_⟩, .rfl⟩
  · have t := Λ.to_lim (X := fun n j => X n (j, 0)) ⟨fun n j => ⟨(a.has n (j, 0)).sh, ((C.fin 0).pow.has n j).bot_le.trans (a.has n (j, 0)).bot_le,
      (a.has n (j, 0)).le_top.trans ((C.fin 1).pow.has n j).le_top⟩, fun n j => a.on n (j, 0)⟩
    refine ⟨Q.lax (Λ.lim fun n j => X n (j, 0)), ?_, fun n j => (a.has n (j, 0)).bot_le, fun n j => (a.has n (j, 0)).le_top⟩
    rw [Q.raise_lax]; exact (h.inside t 0).lim.of_eq fun n j => (a.has n (j, 0)).induced_eq
  · obtain ⟨X, t⟩ := Λ.exists_to (Q.raise Y)
    exact ⟨fun n p => X n p.1 ⊓ C.pow 1 n p.1 ⊔ C.pow 0 n p.1, by simpa using h.inside t 0⟩
  · rw [Q.raise_inf]; exact ⟨i.lim.inf j.lim, le_inf i.ge j.ge, inf_le_of_left_le i.le⟩
  · rw [Q.raise_scalarMap]
    exact ⟨i.lim.limit_scalarMap_sup lo f, fun n j => ((i.has n j).piece_has_scalarMap f).bot_le, fun n j => ((i.has n j).piece_has_scalarMap f).le_top⟩
  · rw [Q.raise_kcomap, inf_comm]
    exact ⟨(hi.inf_kcomap i.lim f).of_eq fun _ _ => inf_comm .., fun n j => ((i.has n j).piece_has_scalarComap f).bot_le, fun _ _ => inf_le_right⟩
  · convert (i.lim.tendsto_rk.sub (lo (ι := ι)).tendsto_rk).const_mul (r : ℝ) using 2 with n
    · rw [show X n = fun p => X n (p.1, 0) from funext fun | (j, 0) => rfl]
      exact (C.rk_eq 1 r n fun _ j => X n (j, 0)).trans (by simp)
    · rw [Q.rk_raise, rk_pow]; linear_combination -rk Y * hr

theorem isSubquot {Λ' : (C.stages 1 r).Limit 𝒰 k Q.lin} {F'} (g : Λ'.Gives F')
    (e : ∀ {ι : Type} [Finite ι] {X} {Y : Q.lin.Sub ι}, Λ'.To X Y ↔ C.Inside Λ 0 (fun n j => X n (j, 0)) (Q.raise Y)) : F.IsSubquot Q F' := by
  have pos : (0 : ℝ) < r := pos_of_mul_pos_left (hr ▸ one_pos) Q.size_pos.le
  have up {ι : Type} [Finite ι] {X x} {Y : Q.lin.Sub ι} (i : C.Inside Λ 0 X (Q.raise Y)) (f : W.Fin X) (b : W.Best 𝒰 X x) :
      Λ'.To (fun n p => X n p.1) Y ∧ (C.stages 1 r).Fin (fun n p => X n p.1) ∧ (C.stages 1 r).Best 𝒰 (fun n p => X n p.1) x := by
    have t : Λ'.To (fun n p => X n p.1) Y := e.2 i
    have a := h.gives.fin_of_best i.lim f b
    refine ⟨t, ⟨t.has, fun n p => f.fin n p.1⟩, fun ε p => ?_⟩
    obtain ⟨s, l⟩ := (((((F.tendsto_h0 ⟨a, Class.pow _ (h.neutral 1 x).1, Q.raise_le Y⟩).comp tendsto_neg_atTop_atBot).add
      (F.tendsto_h1 ⟨Class.pow _ (h.neutral 0 x).1, a, Q.le_raise Y⟩)).const_mul (r : ℝ)).eventually_lt_const (u := ε) (by simpa)).exists
    exact ⟨s, (((h.price_tendsto_h0_add_h1_in_piece i f b s).const_mul (r : ℝ)).eventually_le_const l).mono fun n l =>
      (C.price_stageDegreeExcess_eq_mul_sum 1 r n x (fun _ => X n) s).trans_le (by simpa using l)⟩
  refine ⟨fun {ι} _ x Y => ⟨fun a => ?_, fun a => ?_⟩, fun {ι _ x Y' Y} a' a l t => ?_⟩
  on_goal 2 =>
    obtain ⟨X, i, f, b⟩ := h.exists_best (l := 0) a (Q.le_raise Y) (Q.raise_le Y)
    exact g.fin_of_best (up i f b).1 (up i f b).2.1 (up i f b).2.2
  all_goals
    have down {Y : Q.lin.Sub ι} (a : F'.Fin x Y) : F.Fin x (Q.raise Y) := by
      obtain ⟨X, t, f, b⟩ := g.exists_best_at a
      refine (h.gives.ht_le_of_tendsto (e.1 t).lim ⟨(e.1 t).lim.has, fun n j => f.fin n (j, 0)⟩ (.of_forall fun n => ?_)
        (((g.tendsto_ht t f b).div_const (r : ℝ)).add (h.tendsto_ht ι 0 x))).1
      have k := C.ht_eq 1 r n x fun _ j => X n (j, 0)
      rw [← show X n = fun p => X n (p.1, 0) from funext fun | (j, 0) => rfl] at k
      simp [k, pos.ne']
  · exact down a
  obtain ⟨X', i', f', b'⟩ := h.exists_best (l := 0) (down a') (Q.le_raise Y') (Q.raise_le Y')
  obtain ⟨X, ge, i, f, b⟩ := h.exists_ge i' f' b' (down a) (Q.raise_le_iff.2 l) (Q.raise_le Y)
  have u' := up i' f' b'; have u := up i f b
  have := tendsto_nhds_unique (g.tendsto_h0 u'.1 u.1 u'.2.1 u.2.1 u'.2.2 u.2.2 (fun n p => ge n p.1) t)
    (((h.gives.tendsto_h0 i'.lim i.lim f' f b' b ge t).const_mul (r : ℝ)).congr fun n => ((C.h0_eq 1 r n x (fun _ => X' n) (fun _ => X n) t).trans (by simp)).symm)
  rw [this]; linear_combination -F.h0 x (Q.raise Y') (Q.raise Y) t * hr

end GaussianFoundations.Points.Construction.Flat.Stages.Chain.Tends
