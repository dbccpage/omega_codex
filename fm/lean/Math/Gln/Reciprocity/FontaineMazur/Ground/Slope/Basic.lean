import Gln.Reciprocity.FontaineMazur.Ground.Slope.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Slope.ClosedSetsMetricLattice
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {f g : E.Sub → ℝ} {S' S T' T X U K : E.Sub} {a b c s t ε η : ℝ}
  {ι : Type*} {l : Filter ι}

theorem isDegree_deg : IsDegree (Sub.deg : E.Sub → ℝ) :=
  Sub.deg_eq_o_deg ▸ ⟨E.o.deg_supermodular, E.o.isClosed_le_deg, E.o.exists_deg_le⟩

theorem isDegree_lat_deg (Y : E.Lat) : IsDegree Y.deg := ⟨Y.deg_supermodular, Y.isClosed_le_deg, Y.exists_deg_le⟩

attribute [instance] isDegree_deg isDegree_lat_deg

theorem IsDegree.exists_lt_of_dist_le (f : E.Sub → ℝ) [IsDegree f] (h : S.FinDeg → f S < c) :
    ∃ r > 0, ∀ X : E.Sub, X.FinDeg → dist X S ≤ r → f X < c := by
  obtain ⟨r, pos, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((IsDegree.isClosed f c).compl_mem_nhds (x := S) fun p => (h p.1).not_ge p.2)
  exact ⟨r, pos, fun X hX near => lt_of_not_ge fun ge => sub near ⟨hX, ge⟩⟩

theorem IsDegree.le_of_tendsto (f : E.Sub → ℝ) [IsDegree f] [l.NeBot] {X : ι → E.Sub} {c : ι → ℝ}
    (hX : Tendsto X l (𝓝 S)) (hc : Tendsto c l (𝓝 a)) (h : ∀ᶠ i in l, (X i).FinDeg ∧ c i ≤ f (X i)) :
    S.FinDeg ∧ a ≤ f S := by
  have key (b) (lt : b < a) : S.FinDeg ∧ b ≤ f S := (IsDegree.isClosed f b).mem_of_tendsto hX <| by
    filter_upwards [h, hc.eventually_const_le lt] with i p q using ⟨p.1, q.trans p.2⟩
  exact ⟨(key _ (sub_one_lt a)).1, le_of_forall_lt_imp_le_of_dense fun b lt => (key b lt).2⟩

theorem IsDegree.add_continuous (f : E.Sub → ℝ) [IsDegree f] (cont : Continuous g) (bdd : ∃ C, ∀ S, g S ≤ C)
    (h : ∀ S T, g S + g T ≤ g (S ⊔ T) + g (S ⊓ T)) : IsDegree fun S => f S + g S := by
  refine ⟨fun {S T} hS hT => by linarith [h S T, IsDegree.supermodular f hS hT],
    fun a => IsSeqClosed.isClosed fun X S mem lim => ?_, ?_⟩
  · exact (IsDegree.le_of_tendsto f lim (((cont.tendsto S).comp lim).const_sub a)
      (.of_forall fun n => (mem n).imp_right sub_le_iff_le_add.2)).imp_right sub_le_iff_le_add.1
  · obtain ⟨C, hC⟩ := bdd
    obtain ⟨D, hD⟩ := IsDegree.exists_le f
    exact ⟨D + C, fun S hS => add_le_add (hD S hS) (hC S)⟩

instance (f : E.Sub → ℝ) [IsDegree f] (c : ℝ) : IsDegree fun S => f S + c * val S :=
  IsDegree.add_continuous f (by fun_prop) ⟨|c| * E.dim, fun S => mul_le_mul (le_abs_self c) (val_mono le_top)
    (CompleteMetricLattice.val_nonneg S) (abs_nonneg c)⟩ fun S T => by
      rw [← mul_add, ← mul_add, val_sup_add_val_inf]

theorem IsDegree.le_sum_of_monotone (f : E.Sub → ℝ) [IsDegree f] {A : ℕ → E.Sub} {n : ℕ}
    (hA : ∀ i < n, FinLE (A i) (A (i + 1))) (hX : X.FinDeg) :
    f (X ⊓ A n) - f (X ⊓ A 0) ≤ ∑ i ∈ .range n, (f (X ⊓ A (i + 1) ⊔ A i) - f (A i)) := by
  rw [← Finset.sum_range_sub fun i => f (X ⊓ A i)]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := hA i (Finset.mem_range.1 hi)
  have := IsDegree.supermodular f (hX.inf h.3) h.2
  rw [inf_assoc, inf_of_le_right h.1] at this
  linarith

theorem IsDegree.le_sum_of_antitone (f : E.Sub → ℝ) [IsDegree f] {A : ℕ → E.Sub} {n : ℕ}
    (hA : ∀ i < n, FinLE (A (i + 1)) (A i)) (hX : X.FinDeg) :
    f (X ⊓ A 0) - f (X ⊓ A n) ≤ ∑ i ∈ .range n, (f (X ⊓ A i ⊔ A (i + 1)) - f (A (i + 1))) := by
  rw [← Finset.sum_range_sub' fun i => f (X ⊓ A i)]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := hA i (Finset.mem_range.1 hi)
  have := IsDegree.supermodular f (hX.inf h.3) h.2
  rw [inf_assoc, inf_of_le_right h.1] at this
  linarith

namespace Bundle.Sub

theorem FinDeg.degGE (h : S.FinDeg) : S.DegGE S.deg := ⟨h, le_rfl⟩

theorem FinDeg.finsetSup {s : Finset ι} {X : ι → E.Sub} (h : ∀ i ∈ s, (X i).FinDeg) : (s.sup X).FinDeg :=
  Finset.sup_induction .bot (fun _ p _ q => p.sup q) h

theorem FinDeg.finsetInf {s : Finset ι} {X : ι → E.Sub} (h : ∀ i ∈ s, (X i).FinDeg) : (s.inf X).FinDeg :=
  Finset.inf_induction .top (fun _ p _ q => p.inf q) h

namespace DegGE

theorem mono (h : S.DegGE a) (le : b ≤ a) : S.DegGE b := ⟨h.1, le.trans h.2⟩

theorem bot : (⊥ : E.Sub).DegGE 0 := ⟨.bot, deg_bot.ge⟩

theorem of_forall_lt (h : ∀ b < a, S.DegGE b) : S.DegGE a :=
  ⟨(h _ (sub_one_lt a)).1, le_of_forall_lt_imp_le_of_dense fun b lt => (h b lt).2⟩

theorem of_tendsto [l.NeBot] {X : ι → E.Sub} {c : ι → ℝ} (hX : Tendsto X l (𝓝 S)) (hc : Tendsto c l (𝓝 a))
    (h : ∀ᶠ i in l, (X i).DegGE (c i)) : S.DegGE a :=
  have := IsDegree.le_of_tendsto deg hX hc (h.mono fun _ h => ⟨h.1, h.2⟩)
  ⟨this.1, this.2⟩

theorem of_approx (h : ∀ ε > (0 : ℝ), ∃ X : E.Sub, dist X S ≤ ε ∧ X.DegGE (a - ε)) : S.DegGE a := by
  choose! X near ge using h
  have zero : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  exact of_tendsto (l := 𝓝[>] (0 : ℝ)) (X := X) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (eventually_nhdsWithin_of_forall near) zero)) (by simpa using zero.const_sub a)
    (eventually_nhdsWithin_of_forall ge)

variable [E.IsNeutral]

theorem top : (⊤ : E.Sub).DegGE 0 := ⟨.top, IsNeutral.deg_top.ge⟩

theorem nonpos (h : S.DegGE a) : a ≤ 0 := h.2.trans (IsNeutral.deg_nonpos h.1)

theorem deg_eq_zero (h : S.DegGE 0) : S.deg = 0 := (IsNeutral.deg_nonpos h.1).antisymm h.2

theorem sup (h : S.DegGE a) (h' : T.DegGE b) : (S ⊔ T).DegGE (a + b) :=
  ⟨by fin_deg, by linarith [h.2, h'.2, IsDegree.supermodular deg h.1 h'.1, IsNeutral.deg_nonpos (h.1.inf h'.1)]⟩

theorem inf (h : S.DegGE a) (h' : T.DegGE b) : (S ⊓ T).DegGE (a + b) :=
  ⟨by fin_deg, by linarith [h.2, h'.2, IsDegree.supermodular deg h.1 h'.1, IsNeutral.deg_nonpos (h.1.sup h'.1)]⟩

theorem sup_zero (h : S.DegGE 0) (h' : T.DegGE 0) : (S ⊔ T).DegGE 0 := by simpa using h.sup h'

theorem inf_zero (h : S.DegGE 0) (h' : T.DegGE 0) : (S ⊓ T).DegGE 0 := by simpa using h.inf h'

theorem finsetSup {s : Finset ι} {X : ι → E.Sub} {c : ι → ℝ} (h : ∀ i ∈ s, (X i).DegGE (c i)) :
    (s.sup X).DegGE (∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact bot
  | cons i s _ ih => rw [Finset.forall_mem_cons] at h; simpa using h.1.sup (ih h.2)

theorem finsetInf {s : Finset ι} {X : ι → E.Sub} {c : ι → ℝ} (h : ∀ i ∈ s, (X i).DegGE (c i)) :
    (s.inf X).DegGE (∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact top
  | cons i s _ ih => rw [Finset.forall_mem_cons] at h; simpa using h.1.inf (ih h.2)

theorem iSup_of_hasSum {X : ι → E.Sub} {c : ι → ℝ} (h : ∀ i, (X i).DegGE (c i)) (sum : HasSum c a) :
    (⨆ i, X i).DegGE a := by
  refine of_tendsto (l := atTop) (X := fun s : Finset ι => s.sup X) ?_ sum (.of_forall fun _ => finsetSup fun i _ => h i)
  simp only [iSup_eq_iSup_finset X, ← Finset.sup_eq_iSup]
  exact tendsto_atTop_iSup fun _ _ => Finset.sup_mono

theorem iInf_of_hasSum {X : ι → E.Sub} {c : ι → ℝ} (h : ∀ i, (X i).DegGE (c i)) (sum : HasSum c a) :
    (⨅ i, X i).DegGE a := by
  refine of_tendsto (l := atTop) (X := fun s : Finset ι => s.inf X) ?_ sum (.of_forall fun _ => finsetInf fun i _ => h i)
  simp only [iInf_eq_iInf_finset X, ← Finset.inf_eq_iInf]
  exact tendsto_atTop_iInf fun _ _ => Finset.inf_mono

protected theorem iSup [Fintype ι] {X : ι → E.Sub} {c : ι → ℝ} (h : ∀ i, (X i).DegGE (c i)) :
    (⨆ i, X i).DegGE (∑ i, c i) := iSup_of_hasSum h (hasSum_fintype c)

protected theorem iInf [Fintype ι] {X : ι → E.Sub} {c : ι → ℝ} (h : ∀ i, (X i).DegGE (c i)) :
    (⨅ i, X i).DegGE (∑ i, c i) := iInf_of_hasSum h (hasSum_fintype c)

theorem iSup_zero {κ : Sort*} {X : κ → E.Sub} (h : ∀ i, (X i).DegGE 0) : (⨆ i, X i).DegGE 0 :=
  iSup_plift_down X ▸ iSup_of_hasSum (fun _ => h _) hasSum_zero

theorem iInf_zero {κ : Sort*} {X : κ → E.Sub} (h : ∀ i, (X i).DegGE 0) : (⨅ i, X i).DegGE 0 :=
  iInf_plift_down X ▸ iInf_of_hasSum (fun _ => h _) hasSum_zero

end Bundle.Sub.DegGE

namespace SlopesLE

theorem refl (h : S.FinDeg) : SlopesLE f S S a := ⟨le_rfl, h, h, fun _ p q => by simp [le_antisymm q p]⟩

theorem of_neutral [E.IsNeutral] (h : S.FinDeg) : SlopesLE Sub.deg ⊥ S 0 :=
  ⟨bot_le, .bot, h, fun hX _ _ => by simpa using IsNeutral.deg_nonpos hX⟩

theorem mono (h : SlopesLE f S' S a) (le : a ≤ b) : SlopesLE f S' S b :=
  ⟨h.1, h.2, h.3, fun hX p q => (h.bound hX p q).trans (mul_le_mul_of_nonneg_right le (sub_nonneg.2 (val_mono p)))⟩

theorem of_forall_gt (h : ∀ b > a, SlopesLE f S' S b) : SlopesLE f S' S a :=
  have h₁ := h _ (lt_add_one a)
  ⟨h₁.1, h₁.2, h₁.3, fun hX p q => ge_of_tendsto (x := 𝓝[>] a) ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
    (eventually_nhdsWithin_of_forall fun b lt => (h b lt).bound hX p q)⟩

theorem deg_le (h : SlopesLE f S' S a) : f S - f S' ≤ a * (val S - val S') := h.bound h.3 h.1 le_rfl

theorem sub (h : SlopesLE f S' S a) (hX : X.FinDeg) (h₁ : S' ≤ X) (h₂ : X ≤ S) : SlopesLE f S' X a :=
  ⟨h₁, h.2, hX, fun hY p q => h.bound hY p (q.trans h₂)⟩

theorem shift (h : SlopesLE f S' S a) (e : ∀ X, g X = f X + c * val X) : SlopesLE g S' S (a + c) :=
  ⟨h.1, h.2, h.3, fun hX p q => by rw [e, e]; linarith [h.bound hX p q]⟩

theorem slopesGE (h : SlopesLE f S' S a) (le : a * (val S - val S') ≤ f S - f S') : SlopesGE f S' S a :=
  ⟨h.1, h.2, h.3, fun hX p q => by linarith [h.bound hX p q]⟩

variable [IsDegree f]

theorem deg_inf (h : SlopesLE f S' S a) (hX : X.FinDeg) (le : X ≤ S) : f X - f (X ⊓ S') ≤ a * relVal X S' := by
  rw [relVal_eq_val_sup_sub]
  linarith [h.bound (hX.sup h.2) le_sup_right (sup_le le h.1), IsDegree.supermodular f hX h.2]

theorem inf_left (h : SlopesLE f S' S a) (hX : X.FinDeg) : SlopesLE f (X ⊓ S') (X ⊓ S) a := by
  refine ⟨inf_le_inf_left _ h.1, by fin_deg, by fin_deg, fun {Y} hY p q => ?_⟩
  rw [show X ⊓ S' = Y ⊓ S' by order]
  exact h.deg_inf hY (q.trans inf_le_right)

theorem inf_of_le (h : SlopesLE f S' S a) (hX : X.FinDeg) (le : X ≤ S) : SlopesLE f (X ⊓ S') X a := by
  simpa only [inf_of_le_left le] using h.inf_left hX

theorem trans (h : SlopesLE f S' X a) (h' : SlopesLE f X S a) : SlopesLE f S' S a := by
  refine ⟨h.1.trans h'.1, h.2, h'.3, fun {Y} hY p q => ?_⟩
  have := h'.deg_inf hY q
  rw [relVal] at this
  linarith [h.bound (hY.inf h.3) (le_inf p h.1) inf_le_right]

theorem inf (h : SlopesLE f S' S a) (h' : SlopesLE f T' S a) : SlopesLE f (S' ⊓ T') S a :=
  (h'.inf_of_le h.2 h.1).trans h

theorem inf_inf (h : SlopesLE f S' S a) (h' : SlopesLE f T' T a) : SlopesLE f (S' ⊓ T') (S ⊓ T) a :=
  (h'.inf_left h.2).trans (by simpa only [inf_comm] using h.inf_left h'.3)

theorem of_antitone {A : ℕ → E.Sub} {n : ℕ} (fin : (A 0).FinDeg) (h : ∀ i < n, SlopesLE f (A (i + 1)) (A i) a) :
    SlopesLE f (A n) (A 0) a := by
  induction n with
  | zero => exact refl fin
  | succ n ih => exact (h n (by omega)).trans (ih fun i _ => h i (by omega))

theorem of_monotone {A : ℕ → E.Sub} {n : ℕ} (fin : (A 0).FinDeg) (h : ∀ i < n, SlopesLE f (A i) (A (i + 1)) a) :
    SlopesLE f (A 0) (A n) a := by
  induction n with
  | zero => exact refl fin
  | succ n ih => exact (ih fun i _ => h i (by omega)).trans (h n (by omega))

theorem of_tendsto [l.NeBot] {X : ι → E.Sub} {c : ι → ℝ} (hX : Tendsto X l (𝓝 S')) (hc : Tendsto c l (𝓝 a))
    (h : ∀ᶠ i in l, SlopesLE f (X i) S (c i)) : SlopesLE f S' S a := by
  have le : S' ≤ S := le_of_tendsto hX (h.mono fun _ h => h.1)
  obtain ⟨i, hi⟩ := h.exists
  have key {Y : E.Sub} (hY : Y.FinDeg) (p : S' ≤ Y) (q : Y ≤ S) : S'.FinDeg ∧ f Y - a * (val Y - val S') ≤ f S' := by
    have := IsDegree.le_of_tendsto f ((tendsto_const_nhds (x := Y)).inf_nhds hX)
      ((hc.mul ((tendsto_const_nhds (x := Y)).relVal hX)).const_sub (f Y))
      (h.mono fun _ h => ⟨hY.inf h.2, sub_le_comm.1 (h.deg_inf hY q)⟩)
    rwa [relVal, inf_of_le_right p] at this
  exact ⟨le, (key hi.3 le le_rfl).1, hi.3, fun hY p q => sub_le_comm.1 (key hY p q).2⟩

theorem isClosed : IsClosed {X | SlopesLE f X S a} :=
  IsSeqClosed.isClosed fun _ _ h lim => of_tendsto lim tendsto_const_nhds (.of_forall h)

theorem iInf {κ : Sort*} {X : κ → E.Sub} (fin : S.FinDeg) (h : ∀ i, SlopesLE f (S ⊓ X i) S a) :
    SlopesLE f (S ⊓ ⨅ i, X i) S a :=
  ClosedSet.inf_iInf_mem (isClosed (f := f)) (fun _ p _ q => inf p q) (refl fin) h

theorem iInf_top {κ : Sort*} {X : κ → E.Sub} (h : ∀ i, SlopesLE f (X i) ⊤ a) : SlopesLE f (⨅ i, X i) ⊤ a := by
  simpa using iInf (f := f) (X := X) (a := a) .top (by simpa using h)

end SlopesLE

namespace SlopesGE

theorem refl (h : S.FinDeg) : SlopesGE f S S a := ⟨le_rfl, h, h, fun _ p q => by simp [le_antisymm q p]⟩

theorem of_neutral [E.IsNeutral] (h : S.FinDeg) : SlopesGE Sub.deg S ⊤ 0 :=
  ⟨le_top, h, .top, fun hX _ _ => by simpa using IsNeutral.deg_nonpos hX⟩

theorem mono (h : SlopesGE f S' S a) (le : b ≤ a) : SlopesGE f S' S b :=
  ⟨h.1, h.2, h.3, fun hX p q => (mul_le_mul_of_nonneg_right le (sub_nonneg.2 (val_mono q))).trans (h.bound hX p q)⟩

theorem of_forall_lt (h : ∀ b < a, SlopesGE f S' S b) : SlopesGE f S' S a :=
  have h₁ := h _ (sub_one_lt a)
  ⟨h₁.1, h₁.2, h₁.3, fun hX p q => le_of_tendsto (x := 𝓝[<] a) ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
    (eventually_nhdsWithin_of_forall fun b lt => (h b lt).bound hX p q)⟩

theorem le_deg (h : SlopesGE f S' S a) : a * (val S - val S') ≤ f S - f S' := h.bound h.2 le_rfl h.1

theorem quot (h : SlopesGE f S' S a) (hX : X.FinDeg) (h₁ : S' ≤ X) (h₂ : X ≤ S) : SlopesGE f X S a :=
  ⟨h₂, hX, h.3, fun hY p q => h.bound hY (h₁.trans p) q⟩

theorem shift (h : SlopesGE f S' S a) (e : ∀ X, g X = f X + c * val X) : SlopesGE g S' S (a + c) :=
  ⟨h.1, h.2, h.3, fun hX p q => by rw [e, e]; linarith [h.bound hX p q]⟩

theorem slopesLE (h : SlopesGE f S' S a) (le : f S - f S' ≤ a * (val S - val S')) : SlopesLE f S' S a :=
  ⟨h.1, h.2, h.3, fun hX p q => by linarith [h.bound hX p q]⟩

theorem degGE (h : SlopesGE Sub.deg ⊥ S a) : S.DegGE (a * val S) := ⟨h.3, by simpa using h.le_deg⟩

variable [IsDegree f]

theorem deg_sup (h : SlopesGE f S' S a) (hU : U.FinDeg) (le : S' ≤ U) : a * relVal S U ≤ f (S ⊔ U) - f U := by
  rw [relVal]
  linarith [h.bound (h.3.inf hU) (le_inf h.1 le) inf_le_left, IsDegree.supermodular f h.3 hU]

theorem sup_right (h : SlopesGE f S' S a) (hU : U.FinDeg) : SlopesGE f (S' ⊔ U) (S ⊔ U) a := by
  refine ⟨sup_le_sup_right h.1 _, by fin_deg, by fin_deg, fun {Y} hY p q => ?_⟩
  rw [show S ⊔ U = S ⊔ Y by order, ← relVal_eq_val_sup_sub]
  exact h.deg_sup hY (le_sup_left.trans p)

theorem sup_of_le (h : SlopesGE f S' S a) (hU : U.FinDeg) (le : S' ≤ U) : SlopesGE f U (S ⊔ U) a := by
  simpa only [sup_of_le_right le] using h.sup_right hU

theorem trans (h : SlopesGE f S' X a) (h' : SlopesGE f X S a) : SlopesGE f S' S a := by
  refine ⟨h.1.trans h'.1, h.2, h'.3, fun {Y} hY p q => ?_⟩
  have := h.deg_sup hY p
  rw [relVal_eq_val_sup_sub] at this
  linarith [h'.bound (h.3.sup hY) le_sup_left (sup_le h'.1 q)]

theorem sup (h : SlopesGE f S' S a) (h' : SlopesGE f S' T a) : SlopesGE f S' (S ⊔ T) a :=
  h'.trans (h.sup_of_le h'.3 h'.1)

theorem sup_sup (h : SlopesGE f S' S a) (h' : SlopesGE f T' T a) : SlopesGE f (S' ⊔ T') (S ⊔ T) a :=
  (h.sup_right h'.2).trans (by simpa only [sup_comm] using h'.sup_right h.3)

theorem of_antitone {A : ℕ → E.Sub} {n : ℕ} (fin : (A 0).FinDeg) (h : ∀ i < n, SlopesGE f (A (i + 1)) (A i) a) :
    SlopesGE f (A n) (A 0) a := by
  induction n with
  | zero => exact refl fin
  | succ n ih => exact (h n (by omega)).trans (ih fun i _ => h i (by omega))

theorem of_monotone {A : ℕ → E.Sub} {n : ℕ} (fin : (A 0).FinDeg) (h : ∀ i < n, SlopesGE f (A i) (A (i + 1)) a) :
    SlopesGE f (A 0) (A n) a := by
  induction n with
  | zero => exact refl fin
  | succ n ih => exact (ih fun i _ => h i (by omega)).trans (h n (by omega))

theorem of_tendsto [l.NeBot] {X : ι → E.Sub} {c : ι → ℝ} (hX : Tendsto X l (𝓝 S)) (hc : Tendsto c l (𝓝 a))
    (h : ∀ᶠ i in l, SlopesGE f S' (X i) (c i)) : SlopesGE f S' S a := by
  have le : S' ≤ S := ge_of_tendsto hX (h.mono fun _ h => h.1)
  obtain ⟨i, hi⟩ := h.exists
  have key {Y : E.Sub} (hY : Y.FinDeg) (p : S' ≤ Y) (q : Y ≤ S) : S.FinDeg ∧ a * (val S - val Y) + f Y ≤ f S := by
    have := IsDegree.le_of_tendsto f (hX.sup_nhds (tendsto_const_nhds (x := Y)))
      ((hc.mul (hX.relVal (tendsto_const_nhds (x := Y)))).add_const (f Y))
      (h.mono fun _ h => ⟨h.3.sup hY, le_sub_iff_add_le.1 (h.deg_sup hY p)⟩)
    rwa [relVal_of_ge q, sup_of_le_left q] at this
  exact ⟨le, hi.2, (key hi.2 le_rfl le).1, fun hY p q => le_sub_iff_add_le.2 (key hY p q).2⟩

theorem isClosed : IsClosed {X | SlopesGE f S' X a} :=
  IsSeqClosed.isClosed fun _ _ h lim => of_tendsto lim tendsto_const_nhds (.of_forall h)

theorem iSup {κ : Sort*} {X : κ → E.Sub} (fin : S'.FinDeg) (h : ∀ i, SlopesGE f S' (X i ⊔ S') a) :
    SlopesGE f S' ((⨆ i, X i) ⊔ S') a :=
  ClosedSet.iSup_sup_mem (isClosed (f := f)) (fun _ p _ q => sup p q) (refl fin) h

theorem iSup_bot {κ : Sort*} {X : κ → E.Sub} (h : ∀ i, SlopesGE f ⊥ (X i) a) : SlopesGE f ⊥ (⨆ i, X i) a := by
  simpa using iSup (f := f) (X := X) (a := a) .bot (by simpa using h)

theorem le_of_slopesLE (h : SlopesGE f S' S a) (h' : SlopesLE f K T b) (h₁ : S' ≤ K) (h₂ : S ≤ T) (lt : b < a) :
    S ≤ K := by
  have := (h.deg_sup h'.2 h₁).trans (h'.bound (by fin_deg) le_sup_right (sup_le h₂ h'.1))
  rw [← relVal_eq_val_sup_sub] at this
  exact relVal_nonpos_iff.1 (by nlinarith)

theorem deg_le_add (h : SlopesGE f S' U a) (h' : SlopesLE f U S b) (hX : X.FinDeg) (h₁ : S' ≤ X) (h₂ : X ≤ S) :
    f X ≤ f U + b * relVal X U - a * relVal U X := by
  rw [relVal.eq_1 U, inf_comm]
  linarith [h'.deg_inf hX h₂, h.bound (hX.inf h.3) (le_inf h₁ h.1) inf_le_right]

end SlopesGE

theorem Bundle.Sub.DegGE.slopesGE [E.IsNeutral] (h : S.DegGE 0) (fin : S'.FinDeg) (le : S' ≤ S) :
    SlopesGE Sub.deg S' S 0 :=
  ⟨le, fin, h.1, fun hX _ _ => by linarith [h.2, IsNeutral.deg_nonpos hX]⟩

theorem Bundle.Sub.DegGE.slopesLE [E.IsNeutral] (h : S'.DegGE 0) (fin : S.FinDeg) (le : S' ≤ S) :
    SlopesLE Sub.deg S' S 0 :=
  ⟨le, h.1, fin, fun hX _ _ => by linarith [h.2, IsNeutral.deg_nonpos hX]⟩

end FontaineMazurTheory
