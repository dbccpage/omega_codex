import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.Intersection
import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.Ground

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {M : System Λ} (perfect : M.IsPerfect) (small : M.IsSmall) (const : M.HasConstants)
  (meet : M.TwistsMeet)

open Loc (mk_surjective) in
def IsPerfect.preGround : PreGround Λ where
  Sub := M.finiteSub
  subSmall := small Unit
  val_bot := val_bot_sub
  val_top := RankModule.val_top_unit _
  Loc := M.Loc
  locSmall := Loc.small small
  span := Loc.span
  deg := Loc.deg
  deg_modular := Loc.deg_modular
  deg_lt lt eq := lt_of_not_ge fun h => lt.ne (Loc.eq_of_deg_le lt.le eq h)
  deg_eq_zero := Loc.deg_eq_zero
  restrict := Loc.restrict
  le_restrict_iff := Loc.le_restrict_iff
  span_restrict T := mk_surjective.forall.2 (·.span_restrict T)
  vadd_mono := Loc.vadd_mono
  inf_vadd := Loc.inf_vadd perfect.1 meet
  span_vadd := Loc.span_vadd
  deg_vadd := Loc.deg_vadd
  o := Loc.o M
  span_o := Loc.span_o
  deg_o := Loc.deg_o perfect.isNeutral
  exists_le := Loc.exists_le
  deg_nonpos T := (Loc.deg_restrict_o T).trans_le (deg_nonpos T.2)
  isComplete c := Subtype.isComplete_iff.2 <| by
    convert (perfect.isComplete Unit c).isComplete
    simp only [Loc.deg_restrict_o]
    exact Set.ext fun S => ⟨fun ⟨T, h, e⟩ => e ▸ ⟨T.2, h⟩, fun h => ⟨⟨S, h.1⟩, h.2, rfl⟩⟩
  move := M.moveSub
  move_laws := (M.laws Unit).of_injective Subtype.val_injective fun _ _ => rfl
  val_move := M.val_moveSub
  val_inf := Presentation.val_prod perfect.1
  act := Loc.act
  act_laws := Presentation.act_laws.of_surjective mk_surjective fun _ _ => rfl
  span_act m := mk_surjective.forall.2 (·.span_act m)
  deg_act := Loc.deg_act
  act_restrict := Loc.act_restrict
  act_vadd := Loc.act_vadd
  act_o := Loc.act_o
  mul := Loc.mul perfect.1
  span_mul := Loc.span_mul _
  deg_mul := Loc.deg_mul _
  sup_mul := Loc.sup_mul _
  inf_mul := Loc.inf_mul _
  vadd_mul := Loc.vadd_mul _
  mul_o := Loc.mul_o _
  perm_mul := Loc.perm_mul _
  mul_natural := Loc.mul_natural _
  mul_comm := Loc.mul_comm _
  mul_assoc := Loc.mul_assoc _
  deg_quotient {S Y T Z} := by
    obtain ⟨P, rfl⟩ := mk_surjective Y
    obtain ⟨Q, rfl⟩ := mk_surjective Z
    exact Presentation.deg_quotient perfect.1
  excessLE {S Y T Z a b h k} := by
    obtain ⟨P, rfl⟩ := mk_surjective Y
    obtain ⟨Q, rfl⟩ := mk_surjective Z
    intro (hS : S ≤ P.span) (hT : T ≤ Q.span) l r
    have := perfect.excessLE ((P.excessLE_iff hS).2 l) ((Q.excessLE_iff hT).2 r)
    rw [P.val_preimage hS, Q.val_preimage hT, P.val_source, Q.val_source, add_sub_add_right_eq_sub,
      add_sub_add_right_eq_sub, ← P.preimage_stair perfect.1 hS hT] at this
    exact ((P.mul Q).excessLE_iff (P.stair_le perfect.1 hS hT)).1 this
  exists_constants n pos :=
    let ⟨c, h⟩ := const n pos
    ⟨{ toFun V := ⟨c V, (h V).2.1⟩
       map_sup' _ _ := Subtype.ext (map_sup c ..)
       map_inf' _ _ := Subtype.ext (map_inf c ..)
       map_top' := Subtype.ext (map_top c)
       map_bot' := Subtype.ext (map_bot c) }, fun V => ⟨(h V).1, by rw [Loc.deg_restrict_o]; exact (h V).2.2⟩⟩

theorem _root_.FontaineMazurTheory.PreBundle.Completion.vol_inf_cut {C : PreBundle Λ} {E} (j : C.Completion E) {ι : Type}
    {s : Finset ι} (hs : s.Nonempty) (T : ι → C.Sub) (δ : ι → Λ) (η : Λ) (S : C.Sub) :
    (s.inf' hs fun i => (j.sub (T i)).cut (η +ᵥ E.o) (δ i +ᵥ E.o)).vol (j.sub S) =
      C.deg (C.restrict S (s.inf' hs fun i => C.restrict (T i) (η +ᵥ C.o) ⊔ (δ i +ᵥ C.o))) -
        C.deg (C.restrict S C.o) := by
  have := j.lat_deg (s.inf' hs fun i => C.cut (T i) (η +ᵥ C.unit) (δ i +ᵥ C.unit)) S
  rw [← C.Lat.subtype_apply] at this
  simp only [map_finset_inf', Function.comp_def, j.lat_cut, j.lat_vadd, j.lat_unit, Bundle.Lat.deg, j.deg_sub] at this
  exact eq_sub_of_add_eq' this

include perfect small const meet in
theorem IsPerfect.exists_ground : ∃ (G : Ground Λ) (_ : G.Perms), Nonempty (M.FiniteDegreeReading G) := by
  classical
  obtain ⟨G, _, j, rename, perm⟩ := (perfect.preGround small const meet).exists_ground
  obtain ⟨f, hf⟩ : ∃ f : M.Sub Unit → G.Sub, ∀ {S} (h : M.FinDeg S), f S = j.sub ⟨S, h⟩ :=
    ⟨fun S => if h : M.FinDeg S then j.sub ⟨S, h⟩ else ⊥, fun h => dif_pos h⟩
  refine ⟨G, ‹_›, ⟨f, fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun g _ h => ?_, fun g _ h => ?_, fun h => ?_, ?_⟩⟩
  · rw [hf h]; exact j.val_sub _
  · rw [hf h, hf h', hf (h.sup h')]; exact j.sub.map_sup' ⟨_, h⟩ ⟨_, h'⟩
  · rw [hf h, hf h', hf (h.inf h')]; exact j.sub.map_inf' ⟨_, h⟩ ⟨_, h'⟩
  · rw [hf h, hf (h.act _)]; exact rename g ⟨_, h⟩
  · rw [hf h, hf (h.act _)]; exact perm g ⟨_, h⟩
  · rw [hf h]; exact ⟨j.finDeg_iff.2 ⟨_, rfl⟩, ((j.deg_sub _).trans (Loc.deg_restrict_o ⟨_, h⟩)).ge⟩
  · intro ι _ T δ i₀ S hT bot le hS
    simp only [hf hS, hf (hT _)]
    exact (j.vol_inf_cut ..).trans (Loc.deg_restrict_inf (T := fun i => ⟨T i, hT i⟩) (Subtype.ext bot) le ⟨S, hS⟩)

end FontaineMazurTheory.System
