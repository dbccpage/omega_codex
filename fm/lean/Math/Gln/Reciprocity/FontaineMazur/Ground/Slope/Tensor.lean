import Gln.Reciprocity.FontaineMazur.Ground.Slope.ThinSubquotients
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E F P : Bundle Λ} {f : E.Sub → ℝ} {g : F.Sub → ℝ} {h : P.Sub → ℝ}
  {S' S : E.Sub} {T' T : F.Sub} {a b c : ℝ}

namespace Tensor

variable (t : Tensor E F P)

theorem finLE (hS : FinLE S' S) (hT : FinLE T' T) :
    FinLE (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) :=
  ⟨sup_le (inf_le_inf_right _ (t.left_mono hS.le)) (inf_le_inf_left _ (t.right_mono hT.le)), by fin_deg, by fin_deg⟩

theorem val_sub_of_finLE (hS : FinLE S' S) (hT : FinLE T' T) :
    val (t.left S ⊓ t.right T) - val (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') =
      (val S - val S') * (val T - val T') := by
  rw [t.val_inf_sup_inf, t.val_inf, inf_of_le_left hS.le, inf_of_le_right hT.le]; ring

theorem deg_inf (hS : S.FinDeg) (hT : T.FinDeg) :
    (t.left S ⊓ t.right T).deg = val T * S.deg + val S * T.deg := by
  simpa using t.lat_deg_inf E.o F.o hS hT

theorem deg_left [F.IsNeutral] (hS : S.FinDeg) : (t.left S).deg = F.dim * S.deg := by
  simpa using t.deg_inf hS .top

theorem deg_right [E.IsNeutral] (hT : T.FinDeg) : (t.right T).deg = E.dim * T.deg := t.swap.deg_left hT

theorem deg_sup [E.IsNeutral] [F.IsNeutral] (hS : S.FinDeg) (hT : T.FinDeg) :
    (t.left S ⊔ t.right T).deg = (F.dim - val T) * S.deg + (E.dim - val S) * T.deg := by
  have := t.lat_deg_sup E.o F.o hS hT
  rw [t.lat_o, Lat.o_deg, t.deg_inf hS hT, t.deg_left hS, t.deg_right hT] at this
  linarith

theorem slopesLE [t.Degrees f g h] (hS : SlopesLE f S' S a) (hT : SlopesLE g T' T b) :
    SlopesLE h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) (a + b) := by
  obtain ⟨Y, Z, rfl, rfl, rfl⟩ := Degrees.out t f g
  exact t.lat_slopesLE hS hT

include t in
theorem isNeutral [E.IsNeutral] [F.IsNeutral] : P.IsNeutral := by
  have top : SlopesLE Sub.deg (⊥ : P.Sub) ⊤ 0 := by simpa using t.slopesLE (.of_neutral .top) (.of_neutral .top)
  exact ⟨by simpa using t.deg_left .top, fun hV => by simpa using top.bound hV bot_le le_top⟩

section

variable (f g) [t.Degrees f g h]

theorem degrees_swap : t.swap.Degrees g f h := by
  obtain ⟨Y, Z, h₁, h₂, h₃⟩ := Degrees.out t f g
  exact ⟨Z, Y, h₂, h₁, h₃⟩

include t in
theorem isDegree : IsDegree f ∧ IsDegree g ∧ IsDegree h := by
  obtain ⟨Y, Z, rfl, rfl, rfl⟩ := Degrees.out t f g
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem degree_inf (hS : S.FinDeg) (hT : T.FinDeg) : h (t.left S ⊓ t.right T) = val T * f S + val S * g T := by
  obtain ⟨Y, Z, rfl, rfl, rfl⟩ := Degrees.out t f g
  exact t.lat_deg_inf Y Z hS hT

theorem degree_sup_inf {V : P.Sub} (hV : V.FinDeg) (hS : FinLE S' S) (hT : T.FinDeg)
    (ge : t.left S' ⊓ t.right T ≤ V) (le : V ≤ t.left S') :
    h (V ⊔ t.left S ⊓ t.right T) = h V + (val T * (f S - f S') + (val S - val S') * g T) := by
  have d := t.degree_inf f g hS.finDeg_right hT
  have d' := t.degree_inf f g hS.finDeg_left hT
  obtain ⟨Y, Z, -, -, rfl⟩ := Degrees.out t f g
  have l := t.left_mono hS.le
  have h₁ := (t.lat Y Z).deg_supermodular (T := t.left S ⊓ t.right T) hV (by fin_deg)
  have h₂ := (t.lat Y Z).deg_supermodular (S := V ⊔ t.left S ⊓ t.right T) (T := t.left S') (by fin_deg) (by fin_deg)
  have h₃ := (t.lat Y Z).deg_supermodular (S := t.left S ⊓ t.right T ⊔ t.left S') (T := t.right T) (by fin_deg) (by fin_deg)
  have e₁ : V ⊓ (t.left S ⊓ t.right T) = t.left S' ⊓ t.right T :=
    le_antisymm (inf_le_inf le inf_le_right) (le_inf ge (inf_le_inf_right _ l))
  rw [e₁] at h₁
  rw [sup_inf_assoc_of_le _ le, inf_right_comm, inf_of_le_right l, sup_of_le_left ge, sup_assoc,
    sup_of_le_right (le.trans le_sup_right)] at h₂
  rw [sup_inf_assoc_of_le _ inf_le_right, sup_of_le_left (inf_le_inf_right _ l), sup_assoc,
    sup_of_le_right (inf_le_right.trans (le_sup_right (a := t.left S') (b := t.right T)))] at h₃
  linarith [t.lat_deg_sup Y Z hS.finDeg_left hT]

theorem degree_sub (hS : FinLE S' S) (hT : FinLE T' T) :
    h (t.left S ⊓ t.right T) - h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') =
      (val T - val T') * (f S - f S') + (val S - val S') * (g T - g T') := by
  rw [t.degree_sup_inf f g (V := t.left S' ⊓ t.right T) (by fin_deg) hS hT.finDeg_left
    (inf_le_inf_left _ (t.right_mono hT.le)) inf_le_left, t.degree_inf f g hS.finDeg_right hT.finDeg_right,
    t.degree_inf f g hS.finDeg_left hT.finDeg_right]
  ring

theorem degree_stairs {A : ℕ → E.Sub} {B : ℕ → F.Sub} (hA : Monotone A) (hB : Antitone B) (zero : A 0 = ⊥)
    (finA : ∀ i, (A i).FinDeg) (finB : ∀ i, (B i).FinDeg) (n : ℕ) :
    h ((Finset.range n).sup fun i => t.left (A (i + 1)) ⊓ t.right (B i)) =
      ∑ i ∈ .range n, (val (B i) * (f (A (i + 1)) - f (A i)) + (val (A (i + 1)) - val (A i)) * g (B i)) := by
  induction n with
  | zero => simpa using t.degree_inf f g .bot .bot
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.range_add_one, Finset.sup_insert, sup_comm]
    refine t.degree_sup_inf f g ?_ ⟨hA n.le_succ, finA _, finA _⟩ (finB n) ?_ ?_
    · exact Finset.sup_induction .bot (fun _ x _ y => x.sup y) fun i _ => by fin_deg
    · cases n with
      | zero => simp [zero]
      | succ n =>
        exact Finset.le_sup_of_le (Finset.self_mem_range_succ n) (inf_le_inf_left _ (t.right_mono (hB n.le_succ)))
    · exact Finset.sup_le fun i hi => inf_le_left.trans (t.left_mono (hA (Finset.mem_range.1 hi)))

include f g in
theorem slopeExcess_le_add_left {X : E.Sub} (h₁ : FinLE S' X) (h₂ : FinLE X S) (hT : FinLE T' T) (a : ℝ) :
    slopeExcess h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) a ≤
      slopeExcess h (t.left S' ⊓ t.right T ⊔ t.left X ⊓ t.right T') (t.left X ⊓ t.right T) a +
      slopeExcess h (t.left X ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) a := by
  have := (t.isDegree f g).2.2
  have hS := h₁.trans h₂
  refine FontaineMazurTheory.slopeExcess_le (t.finLE hS hT) fun V hV ge le => ?_
  have M := t.finLE h₁ hT
  have l := t.left_mono h₂.le
  have e₁ := le_slopeExcess h a (hV.inf M.finDeg_right)
    (le_inf ((sup_le_sup_left (inf_le_inf_right _ l) _).trans ge) M.le) inf_le_right
  have e₂ := le_slopeExcess h a (hV.sup M.finDeg_right)
    (sup_le le_sup_right ((le_sup_right.trans ge).trans le_sup_left)) (sup_le le (inf_le_inf_right _ l))
  linear_combination e₁ + e₂ + IsDegree.supermodular h hV M.finDeg_right + t.degree_sub f g hS hT -
    t.degree_sub f g h₁ hT - t.degree_sub f g h₂ hT + a * (val_sup_add_val_inf V (t.left X ⊓ t.right T) -
    t.val_sub_of_finLE hS hT + t.val_sub_of_finLE h₁ hT + t.val_sub_of_finLE h₂ hT)

include g in
theorem slopeExcess_le_of_thin (hS : FinLE S' S) (hT : FinLE T' T) (a b c : ℝ)
    (bound : ∀ X Y s, SlopesLE f X Y s →
      slopeExcess h (t.left X ⊓ t.right T ⊔ t.left Y ⊓ t.right T') (t.left Y ⊓ t.right T) (s + b) ≤ (val Y - val X) * c) :
    slopeExcess h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) (a + b) ≤
      c * (val S - val S') + (val T - val T') * slopeExcess f S' S a := by
  obtain ⟨_, -, _⟩ := t.isDegree f g
  refine le_slopeExcess_of_subadditive f hS
    (fun X Y => slopeExcess h (t.left X ⊓ t.right T ⊔ t.left Y ⊓ t.right T') (t.left Y ⊓ t.right T) (a + b))
    (sub_nonneg.2 (val_mono hT.le)) (fun X Y Z h₁ h₂ => t.slopeExcess_le_add_left f g h₁ h₂ hT _)
    (fun X Y s le hs => ?_) fun ε pos => ?_
  · have := slopeExcess_le_add_mul h (t.finLE hs.finLE hT) (show a + b ≤ s + b by linarith)
    rw [t.val_sub_of_finLE hs.finLE hT] at this
    linarith [bound X Y s hs]
  · obtain ⟨C, hC⟩ := exists_slopeExcess_le_of_inf_eq h (t.finLE hS hT) (a + b) pos
    refine ⟨C * (val T - val T'), fun X hX le => (hC _ _ (by fin_deg) (inf_le_inf_right _ (t.left_mono le)) ?_).trans_eq ?_⟩
    · rw [inf_comm, sup_inf_assoc_of_le _ (inf_le_inf_right _ (t.left_mono hX.le)), t.inf_inf_inf,
        inf_of_le_right le, inf_of_le_left hT.le]
    · rw [t.val_sub_of_finLE hX hT]; ring

theorem slopeExcess_le (hS : FinLE S' S) (hT : FinLE T' T) (a b : ℝ) :
    slopeExcess h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) (a + b) ≤
      (val T - val T') * slopeExcess f S' S a + (val S - val S') * slopeExcess g T' T b := by
  refine (t.slopeExcess_le_of_thin f g hS hT a b (slopeExcess g T' T b) fun X Y s hs => ?_).trans_eq (by ring)
  have := t.degrees_swap f g
  have := t.swap.slopeExcess_le_of_thin g f hT hs.finLE b s 0 fun _ _ _ hr => by
    rw [(t.swap.slopesLE hr hs).slopeExcess_eq, mul_zero]
  rw [zero_mul, zero_add, add_comm, sup_comm] at this
  simpa only [swap_left, swap_right, inf_comm (t.right _)] using this

theorem slopeDeficit_le (hS : FinLE S' S) (hT : FinLE T' T) (a b : ℝ) :
    slopeDeficit h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) (a + b) ≤
      (val T - val T') * slopeDeficit f S' S a + (val S - val S') * slopeDeficit g T' T b := by
  obtain ⟨_, _, _⟩ := t.isDegree f g
  rw [slopeDeficit_eq h (t.finLE hS hT), slopeDeficit_eq f hS, slopeDeficit_eq g hT, t.degree_sub f g hS hT,
    t.val_sub_of_finLE hS hT]
  linarith [t.slopeExcess_le f g hS hT a b]

theorem slopeExcess_top_le (hS : S.FinDeg) (hT : T.FinDeg) (a b : ℝ) :
    slopeExcess h (t.left S ⊔ t.right T) ⊤ (a + b) ≤
      (F.dim - val T) * slopeExcess f S ⊤ a + (E.dim - val S) * slopeExcess g T ⊤ b := by
  simpa using t.slopeExcess_le f g (.top hS) (.top hT) a b

theorem slopeDeficit_bot_le (hS : S.FinDeg) (hT : T.FinDeg) (a b : ℝ) :
    slopeDeficit h ⊥ (t.left S ⊓ t.right T) (a + b) ≤
      val T * slopeDeficit f ⊥ S a + val S * slopeDeficit g ⊥ T b := by
  simpa using t.slopeDeficit_le f g (.bot hS) (.bot hT) a b

variable {f g} in
theorem slopesGE (hS : SlopesGE f S' S a) (hT : SlopesGE g T' T b) :
    SlopesGE h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) (a + b) := by
  have := (t.isDegree f g).2.2
  refine slopesGE_of_slopeDeficit_nonpos (t.finLE hS.finLE hT.finLE) ?_
  simpa [hS.slopeDeficit_eq, hT.slopeDeficit_eq] using t.slopeDeficit_le f g hS.finLE hT.finLE a b

theorem le_harderNarasimhanStep (hS : FinLE S' S) (hT : FinLE T' T) (a b : ℝ) :
    t.left (harderNarasimhanStep f S' S a) ⊓ t.right (harderNarasimhanStep g T' T b) ≤
      harderNarasimhanStep h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) (a + b) := by
  obtain ⟨_, _, _⟩ := t.isDegree f g
  have l : t.left (harderNarasimhanStep f S' S a) ≤ t.left S := t.left_mono FontaineMazurTheory.harderNarasimhanStep_le
  have r : t.right (harderNarasimhanStep g T' T b) ≤ t.right T := t.right_mono FontaineMazurTheory.harderNarasimhanStep_le
  exact ((t.slopesGE (slopesGE_harderNarasimhanStep f hS a) (slopesGE_harderNarasimhanStep g hT b)).le_harderNarasimhanStep le_rfl).trans
    (harderNarasimhanStep_mono (t.finLE hS hT) (sup_le_sup (inf_le_inf_left _ r) (inf_le_inf_right _ l)) (inf_le_inf l r))

variable {f} in
theorem harderNarasimhanStep_le_of_le {X : E.Sub} (hX : SlopesLE f X S a) (le : S' ≤ X) (hT : FinLE T' T) (b : ℝ) :
    harderNarasimhanStep h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) (a + b) ≤
      t.left X ⊓ t.right T ⊔ t.left S ⊓ t.right (harderNarasimhanStep g T' T b) := by
  obtain ⟨_, _, _⟩ := t.isDegree f g
  refine le_map_harderNarasimhanStep_of_forall_lt g hT (φ := fun U => t.left X ⊓ t.right T ⊔ t.left S ⊓ t.right U)
    (continuous_const.sup (continuous_const.inf t.continuous_right)) fun s lt => ?_
  exact (t.slopesLE hX (slopesLE_harderNarasimhanStep g hT s)).harderNarasimhanStep_le
    (sup_le_sup (inf_le_inf_right _ (t.left_mono le)) (inf_le_inf_left _ (t.right_mono (FontaineMazurTheory.le_harderNarasimhanStep hT))))
    le_rfl (by linarith)

theorem harderNarasimhanStep_le (hS : FinLE S' S) (hT : FinLE T' T) (a b : ℝ) :
    harderNarasimhanStep h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) (a + b) ≤
      t.left (harderNarasimhanStep f S' S a) ⊓ t.right T ⊔ t.left S ⊓ t.right (harderNarasimhanStep g T' T b) :=
  have := (t.isDegree f g).1
  t.harderNarasimhanStep_le_of_le g (slopesLE_harderNarasimhanStep f hS a) (FontaineMazurTheory.le_harderNarasimhanStep hS) hT b

variable {f}

theorem harderNarasimhanStep_le_of_slopesLE (hS : SlopesLE f S' S a) (hT : FinLE T' T) (c : ℝ) :
    harderNarasimhanStep h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) c ≤
      t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right (harderNarasimhanStep g T' T (c - a)) := by
  simpa using t.harderNarasimhanStep_le_of_le g hS le_rfl hT (c - a)

variable {g}

theorem slopesLE_bot (hS : SlopesLE f ⊥ S a) (hT : SlopesLE g ⊥ T b) :
    SlopesLE h ⊥ (t.left S ⊓ t.right T) (a + b) := by simpa using t.slopesLE hS hT

theorem slopesGE_bot (hS : SlopesGE f ⊥ S a) (hT : SlopesGE g ⊥ T b) :
    SlopesGE h ⊥ (t.left S ⊓ t.right T) (a + b) := by simpa using t.slopesGE hS hT

theorem slopesLE_top (hS : SlopesLE f S ⊤ a) (hT : SlopesLE g T ⊤ b) :
    SlopesLE h (t.left S ⊔ t.right T) ⊤ (a + b) := by simpa using t.slopesLE hS hT

theorem slopesGE_top (hS : SlopesGE f S ⊤ a) (hT : SlopesGE g T ⊤ b) :
    SlopesGE h (t.left S ⊔ t.right T) ⊤ (a + b) := by simpa using t.slopesGE hS hT

end

section

variable [F.IsNeutral] [t.Degrees f Sub.deg h]

theorem slopesLE_left (hS : SlopesLE f S' S a) : SlopesLE h (t.left S') (t.left S) a := by
  simpa using t.slopesLE hS (.of_neutral .top)

theorem slopesGE_left (hS : SlopesGE f S' S a) : SlopesGE h (t.left S') (t.left S) a := by
  simpa using t.slopesGE hS (.of_neutral .bot)

variable (f)

theorem degree_left (hS : S.FinDeg) : h (t.left S) = F.dim * f S := by
  simpa using t.degree_inf f Sub.deg hS .top

theorem harderNarasimhanStep_left (hS : FinLE S' S) (a : ℝ) : harderNarasimhanStep h (t.left S') (t.left S) a = t.left (harderNarasimhanStep f S' S a) := by
  obtain ⟨_, -, _⟩ := t.isDegree f Sub.deg
  exact harderNarasimhanStep_map_of_slopes f hS t.continuous_left (fun _ _ _ => t.slopesLE_left) (fun _ _ _ => t.slopesGE_left) a

theorem slopeExcess_left (hS : FinLE S' S) (a : ℝ) :
    slopeExcess h (t.left S') (t.left S) a = F.dim * slopeExcess f S' S a := by
  obtain ⟨_, -, _⟩ := t.isDegree f Sub.deg
  rw [slopeExcess_eq_harderNarasimhanStep f hS, slopeExcess_eq_harderNarasimhanStep h ⟨t.left_mono hS.le, by fin_deg, by fin_deg⟩,
    t.harderNarasimhanStep_left f hS, t.degree_left f finDeg_harderNarasimhanStep, t.degree_left f hS.finDeg_left, t.val_left, t.val_left]
  ring

theorem slopeDeficit_left (hS : FinLE S' S) (a : ℝ) :
    slopeDeficit h (t.left S') (t.left S) a = F.dim * slopeDeficit f S' S a := by
  obtain ⟨_, -, _⟩ := t.isDegree f Sub.deg
  rw [slopeDeficit_eq f hS, slopeDeficit_eq h ⟨t.left_mono hS.le, by fin_deg, by fin_deg⟩,
    t.slopeExcess_left f hS, t.degree_left f hS.finDeg_right, t.degree_left f hS.finDeg_left, t.val_left, t.val_left]
  ring

end

variable [E.IsNeutral] [t.Degrees Sub.deg g h]

theorem slopesLE_right (hT : SlopesLE g T' T a) : SlopesLE h (t.right T') (t.right T) a :=
  have := t.degrees_swap Sub.deg g
  t.swap.slopesLE_left hT

theorem slopesGE_right (hT : SlopesGE g T' T a) : SlopesGE h (t.right T') (t.right T) a :=
  have := t.degrees_swap Sub.deg g
  t.swap.slopesGE_left hT

variable (g)

theorem degree_right (hT : T.FinDeg) : h (t.right T) = E.dim * g T :=
  have := t.degrees_swap Sub.deg g
  t.swap.degree_left g hT

theorem harderNarasimhanStep_right (hT : FinLE T' T) (a : ℝ) :
    harderNarasimhanStep h (t.right T') (t.right T) a = t.right (harderNarasimhanStep g T' T a) :=
  have := t.degrees_swap Sub.deg g
  t.swap.harderNarasimhanStep_left g hT a

theorem slopeExcess_right (hT : FinLE T' T) (a : ℝ) :
    slopeExcess h (t.right T') (t.right T) a = E.dim * slopeExcess g T' T a :=
  have := t.degrees_swap Sub.deg g
  t.swap.slopeExcess_left g hT a

theorem slopeDeficit_right (hT : FinLE T' T) (a : ℝ) :
    slopeDeficit h (t.right T') (t.right T) a = E.dim * slopeDeficit g T' T a :=
  have := t.degrees_swap Sub.deg g
  t.swap.slopeDeficit_left g hT a

end Tensor

namespace Embedding

variable (e : Embedding E F)

theorem finLE (hS : FinLE S' S) : FinLE (e.sub S') (e.sub S) := ⟨e.sub_le_sub.2 hS.le, by fin_deg, by fin_deg⟩

variable [e.Degrees f g]

theorem slopesLE (hS : SlopesLE f S' S a) : SlopesLE g (e.sub S') (e.sub S) a := by
  obtain ⟨Y, rfl, rfl⟩ := Degrees.out e f
  exact e.lat_slopesLE hS

variable (f)

include e in
theorem isDegree : IsDegree f ∧ IsDegree g := by
  obtain ⟨Y, rfl, rfl⟩ := Degrees.out e f
  exact ⟨inferInstance, inferInstance⟩

theorem degree_sub (hS : S.FinDeg) : g (e.sub S) = f S := by
  obtain ⟨Y, rfl, rfl⟩ := Degrees.out e f
  exact e.lat_deg_sub Y hS

theorem slopeExcess_sub (hS : FinLE S' S) (a : ℝ) :
    slopeExcess g (e.sub S') (e.sub S) a = slopeExcess f S' S a := by
  obtain ⟨_, _⟩ := e.isDegree f
  refine le_antisymm ?_ (slopeExcess_le hS fun X hX ge le => ?_)
  · refine (le_slopeExcess_of_subadditive (a := a) (c := 0) f hS (fun X Y => slopeExcess g (e.sub X) (e.sub Y) a)
      zero_le_one (fun X Y Z h₁ h₂ => slopeExcess_le_add g (e.finLE h₁) (e.finLE h₂) a)
      (fun X Y s le hs => ?_) fun ε pos => ?_).trans_eq (by ring)
    · simpa [(e.slopesLE hs).slopeExcess_eq] using slopeExcess_le_add_mul g (e.finLE hs.finLE) le
    · obtain ⟨C, hC⟩ := exists_slopeExcess_le_of_inf_eq g (e.finLE hS) a pos
      exact ⟨C, fun X hX le => by
        simpa using hC _ _ (e.finLE hX).finDeg_right (e.sub_le_sub.2 le) (inf_of_le_right (e.finLE hX).le)⟩
  · simpa only [e.degree_sub f hX, e.degree_sub f hS.finDeg_left, e.val_sub] using
      le_slopeExcess g a (e.finDeg_sub hX) (e.sub_le_sub.2 ge) (e.sub_le_sub.2 le)

theorem slopeDeficit_sub (hS : FinLE S' S) (a : ℝ) :
    slopeDeficit g (e.sub S') (e.sub S) a = slopeDeficit f S' S a := by
  obtain ⟨_, _⟩ := e.isDegree f
  rw [slopeDeficit_eq f hS, slopeDeficit_eq g (e.finLE hS), e.slopeExcess_sub f hS,
    e.degree_sub f hS.finDeg_right, e.degree_sub f hS.finDeg_left, e.val_sub, e.val_sub]

variable {f} in
theorem slopesGE (hS : SlopesGE f S' S a) : SlopesGE g (e.sub S') (e.sub S) a :=
  have := (e.isDegree f).2
  slopesGE_of_slopeDeficit_nonpos (e.finLE hS.finLE) ((e.slopeDeficit_sub f hS.finLE a).trans hS.slopeDeficit_eq).le

theorem harderNarasimhanStep_sub (hS : FinLE S' S) (a : ℝ) : harderNarasimhanStep g (e.sub S') (e.sub S) a = e.sub (harderNarasimhanStep f S' S a) := by
  obtain ⟨_, _⟩ := e.isDegree f
  exact harderNarasimhanStep_map_of_slopes f hS e.continuous_sub (fun _ _ _ => e.slopesLE) (fun _ _ _ => e.slopesGE) a

end Embedding

end FontaineMazurTheory
