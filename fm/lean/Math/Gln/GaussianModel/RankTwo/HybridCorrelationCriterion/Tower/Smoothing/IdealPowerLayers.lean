import Gln.GaussianModel.RankTwo.Multipliers.Balls.Gauss.PointwiseVariation
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.LocalProportions

noncomputable section
namespace RankTwoForms.Hybrid.Smoothing
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset Surf SubsystemClass

variable {k M : Lin} [Tensor k] [Complete k] [Tensor M] {S : Surf k} {C A Z Y : (Fun k).Sub Unit} {T R : Set Site} {J : SubsystemClass (Fun k)} {ξ : S.SystemClass₂}

theorem exists_powers (h : S.Ideal (subsystemClassMk C ⊤ A)) (r : R.Countable) (z : On R Z) (y : On R Y) (s : ℕ) :
    ∃ (D : ℕ → _) (B : _) (U : Set Site), U.Countable ∧ Disjoint R U ∧ On U B ∧ (∀ j, On U (D j) ∧ S.V.const (D j) ∧ D (j + 1) ≤ D j) ∧ D 0 = ⊤ ∧ D (s + 1) = ⊥ ∧
      subsystemClassMk (D s) ⊤ B = subsystemClassMk C ⊤ A ^ s ∧ ∀ j < s, ∃ P, S.Ideal P ∧ subsystemClassMk (D (j + 1)) ⊤ (B ⊔ Y) = P * (subsystemClassMk C ⊤ A * full (sys ⊤ Y)) ∧
        subsystemClassMk (D (j + 1) ⊔ D j ⊓ Z) ⊤ (B ⊔ Y) = P * (subsystemClassMk C ⊤ A + subsystemClassMk Z ⊤ Y) := by
  induction s with
  | zero => exact ⟨(Nat.casesOn · ⊤ fun _ => ⊥), ⊥, ∅, by simp, by simp, by simp, by rintro (_ | j) <;> simp, rfl, rfl, rfl, by simp⟩
  | succ s ih =>
    obtain ⟨D, B, U, u, d, b, o, top, bot, e, ih⟩ := ih
    obtain ⟨C', N, A', T, t, d', c, -, a, q⟩ := (subsystemClassMk C ⊤ A).exists_off (r.union u)
    obtain rfl : N = ⊤ := by obtain ⟨g, -, rfl, -⟩ := subsystem_eq_iff.1 q.symm; simp
    rw [← q] at h e ih ⊢
    have on (j) := (o j).1
    have kc := (over_subsystemClassMk.1 h.isOver).1
    obtain ⟨_, _⟩ := Set.disjoint_union_left.1 d'
    refine ⟨(Nat.casesOn · ⊤ fun j => C' ⊓ D j), A' ⊔ B, U ∪ T, u.union t, by sites, by sites, ?_, rfl, by simp [bot], ?_, ?_⟩
    · rintro (_ | j)
      exacts [by simp, ⟨by dsimp; sites, Class.inf _ kc (o j).2.1, inf_le_inf_left _ (o j).2.2⟩]
    · rw [pow_succ', ← e, subsystemClassMk_mul (S := T), top_inf_eq] <;> sites
    rintro (_ | j) l
    · refine ⟨_, (e ▸ h.pow s).whole.ideal, ?_⟩
      rw [whole_subsystemClassMk, full_sys, full_sys, subsystemClassMk_mul (S := T), subsystemClassMk_add (S := T), subsystemClassMk_mul (S := U), subsystemClassMk_mul (S := U)]
      · simp [top, sup_left_comm, sup_assoc]
      all_goals sites
    obtain ⟨P, p, e, f⟩ := ih j (by omega)
    refine ⟨_, h.mul p, ?_⟩
    rw [mul_assoc, mul_assoc, ← e, ← f, subsystemClassMk_mul (S := T), subsystemClassMk_mul (S := T), Indep.inf_sup (On.indep_compl c _) (On.indep_compl c _)]
    · simp [sup_assoc, inf_assoc]
    all_goals sites

theorem exists_layers [IsRich k] {ψ : Spot S.V.const S.V.field M} (exact : S.IsExact ξ J ψ) (nef : Nef ξ) (j : S.Ideal J) (h : S.Ideal (subsystemClassMk C ⊤ A))
    (x : S.FixedSub (subsystemClassMk Z ⊤ Y)) (t : T.Countable) (d : Disjoint ψ.sites T) (z : On T Z) (y : On T Y) (s : ℕ) :
    ∃ Λ : ψ.Layers, Λ.length = s + 1 ∧ Disjoint Λ.sites T ∧ (Λ.layerExcess (ψ Z) (ψ Y) / (1 - rk Y) - ψ.share (subsystemClassMk C ⊤ A ^ s)) * dot ξ (S.div J) ≤
      s * dot ξ (S.localShare (subsystemClassMk C ⊤ A) (subsystemClassMk Z ⊤ Y)) := by
  obtain ⟨D, B, U, u, d', b, o, top, bot, e, steps⟩ := exists_powers h (t.union ψ.countable) (On.inl z) (On.inl y) s
  choose on kd anti using o
  obtain ⟨_, _⟩ := Set.disjoint_union_left.1 d'
  obtain ⟨kz, -, -, fy, py⟩ := over_subsystemClassMk.1 x.isOver
  obtain ⟨-, -, -, fb, pb⟩ := over_subsystemClassMk.1 (e ▸ h.pow s).isOver
  replace py : 0 < 1 - rk Y := by simpa [exc] using py
  replace pb : 0 < 1 - rk B := by simpa [exc] using pb
  have fd (j) := S.V.le (kd j)
  have keep (j) : ψ.Keeps U (ψ (D j)) := Spot.keeps_value (fd j) (by sites) (on j)
  have keep' : ψ.Keeps U (ψ B) := Spot.keeps_value fb (by sites) b
  have base (j) : ψ (D j) = ψ.base (D j) := ψ.const (kd j) (by sites)
  replace anti := antitone_nat_of_succ_le anti
  refine ⟨⟨U ∪ ψ.sites, u.union ψ.countable, by simp, fun j => ψ (D j) ⊔ ψ B, fun i j l => sup_le_sup_right (ψ.value_mono (fd j) (fd i) (by sites) (by sites) (anti l)) _,
    fun j => ((keep j).sup keep').mono (by simp), by rw [base]; simp [top], s + 1, B, fb, On.inter (On.inl b) (show On ψ.sitesᶜ B by sites), pb,
    fun l => by rw [base]; simp [le_bot_iff.1 (bot ▸ anti l)]⟩, rfl, by dsimp; sites, ?_⟩
  have ind : Indep B Y := by sites
  have valid {C} (c : S.V.const C) : (subsystemClassMk C ⊤ (B ⊔ Y)).Over S.V.const S.V.field :=
    over_subsystemClassMk.2 ⟨c, le_top, Class.top _, Class.sup _ fb fy, by simp [exc, ind.rk_sup]; nlinarith⟩
  have share {C} (c : S.V.const C) (o : On ψ.sitesᶜ C) : ψ.share (subsystemClassMk C ⊤ (B ⊔ Y)) = exc (ψ.base C) (ψ B ⊔ ψ Y) / (1 - rk B) / (1 - rk Y) := by
    rw [ψ.share_subsys (valid c) o (by simp) (by sites), top_inf_eq, ψ.map_sup_of_indep fb fy (by sites) (by sites) ind, div_div]
    simp [exc, ind.rk_sup]
  have term (j) : exc ((ψ (D j) ⊔ ψ B) ⊓ ψ Z) (ψ (D (j + 1)) ⊔ ψ B ⊔ ψ Y) / (1 - rk B) / (1 - rk Y) =
      ψ.share (subsystemClassMk (D (j + 1) ⊔ D j ⊓ Z) ⊤ (B ⊔ Y)) - ψ.share (subsystemClassMk (D (j + 1)) ⊤ (B ⊔ Y)) := by
    have c := Class.inf _ (kd j) kz
    rw [share (Class.sup _ (kd _) c) (by sites), share (kd _) (by sites), ← sub_div, ← sub_div, (keep j).sup_inf keep' (S.V.le kz) (by sites),
      ψ.base.map_sup (kd _) c, ψ.base.map_inf (kd j) kz, base, base, show ψ Z = _ from ψ.const kz (by sites), exc, exc, exc, sub_sub_sub_cancel_right]
    congr 4 <;> order
  rw [Spot.Layers.layerExcess_unit]
  simp only [sum_div, term]
  have last : ψ.share (subsystemClassMk (D (s + 1) ⊔ D s ⊓ Z) ⊤ (B ⊔ Y)) ≤ ψ.share (subsystemClassMk C ⊤ A ^ s) := by
    rw [← ψ.share_mul_full (h.pow s).isOver x.isOver.whole, ← e, whole_subsystemClassMk, full_sys, subsystemClassMk_mul (S := U), bot, bot_sup_eq, inf_top_eq, inf_top_eq]
    · exact ψ.share_mono (valid (Class.inf _ (kd s) kz)) (valid (kd s)) (subsystemClassMk_le inf_le_left)
    all_goals sites
  have pos : 0 ≤ dot ξ (S.div J) := by simpa using (div_nonneg j.1).dot nef
  rw [sum_range_succ, add_sub_assoc]
  refine (mul_le_mul_of_nonneg_right (add_le_of_nonpos_right (by linarith [ψ.share_nonneg (subsystemClassMk (D (s + 1)) ⊤ (B ⊔ Y))])) pos).trans ?_
  refine (sum_mul ..).trans_le ((sum_le_card_nsmul _ _ (dot ξ (S.localShare (subsystemClassMk C ⊤ A) (subsystemClassMk Z ⊤ Y))) fun i l => ?_).trans (by simp))
  obtain ⟨P, p, e, f⟩ := steps i (mem_range.1 l)
  have w : S.Fixed (sys ⊤ Y) := by simpa using x.whole
  have a := p.mul (h.mul w.ideal)
  have b := p.mul (h.add x)
  have := (localShare_le_of_le j a.1 b.1 (e ▸ f ▸ subsystemClassMk_le le_sup_left)).dot nef
  rw [a.share, b.share, div_mul p (h.mul w.ideal), div_mul p (h.add x), div_mul_full h w] at this
  rw [e, f, _root_.sub_mul, ← exact a.1, ← exact b.1, sub_le_iff_le_add']
  simpa [localShare] using this

end RankTwoForms.Hybrid.Smoothing
