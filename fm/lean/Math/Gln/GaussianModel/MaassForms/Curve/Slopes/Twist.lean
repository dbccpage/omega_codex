import Gln.GaussianModel.MaassForms.Curve.Slopes.FinePointSets

noncomputable section

namespace Maass.Slopes

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Divisor

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P} {E : ι → Divisor G P} {E' : κ → Divisor G P} {F : Divisor G P} {X : Ω.Sub ι} {Y : Ω.Sub κ}

def twist (E : ι → Divisor G P) : Marking Ω G P ι := .range fun i => (E i, ker (.pull fun _ : Unit => i))

theorem marking_twist (d : ∀ i, v.Div (E i)) : v.IsMarking (twist E) :=
  ⟨Set.finite_range _, Set.forall_mem_range.2 d, Set.forall_mem_range.2 fun _ => v.const.comap v.const.bot⟩

theorem on_twist {S : Set Site} : ∀ m ∈ (twist E : Marking Ω G P ι), On S m.2 := Set.forall_mem_range.2 fun _ => (On S).comap (On S).bot

theorem mem_twist {x} : x ∈ T.marks (twist E) ↔ ∀ i, (fun _ => x i) ∈ T.K (E i) := by
  classical
  suffices T.marks (twist E) = inter fun i => (T.K (E i)).comap (.pull fun _ => i) by simp [this]
  refine le_antisymm (fun x h => mem_inter.2 fun i => ?_) (le_marks.2 ⟨fun x h => mem_pow.2 fun i => T.K_le (E i) (by simpa using mem_inter.1 h i), ?_⟩)
  · obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 ((le_marks.1 (le_refl (T.marks (twist E)))).2 _ (Set.mem_range_self i) h)
    have : b i = 0 := by simpa [funext_iff] using (mem_inf.1 q).1
    simpa [this] using mem_pow.1 p i
  · rintro _ ⟨i, rfl⟩ x h
    replace h : ∀ i, (fun _ => x i) ∈ T.K (E i) := by simpa using h
    refine mem_sup.2 ⟨Pi.single i (x i), mem_pow.2 fun j => ?_, x - Pi.single i (x i), mem_inf.2 ⟨by simp, mem_pow.2 fun j => ?_⟩, by simp⟩ <;>
      by_cases e : j = i <;> simp [e, h, T.K_le _ (h j)]

theorem rk_twist (d : ∀ i, v.Div (E i)) (m : T ∈ v.frames) (x : v.dom T X) : rk (v.Γ T X ⊓ T.marks (twist E)) = T.unit * v.h0m (twist E) X T.width :=
  v.rk_Γ_marks (marking_twist d) m on_twist x

theorem exists_dom (x : v.Subbundle₃ X) (y : v.Subbundle₃ Y) (w : ℝ) : ∃ T ∈ v.frames, T.width = w ∧ v.dom T X ∧ v.dom T Y :=
  (exists_off marking_empty X Y w).imp fun _ ⟨m, e, o, o', _⟩ => ⟨m, e, ⟨v.mem_field_of_bdl x, o⟩, v.mem_field_of_bdl y, o'⟩

theorem markedHeight_twist_zero (x : v.Subbundle₃ X) : v.htm (twist fun _ => 0) X = v.ht X := by
  rw [← v.markedHeight_empty]
  refine tendsto_nhds_unique (v.tendsto_markedHeight (marking_twist fun _ => v.div_zero) x) ((v.tendsto_markedHeight marking_empty x).congr fun w => ?_)
  obtain ⟨T, m, rfl, o, -⟩ := exists_dom x x w
  refine congrArg _ (mul_left_cancel₀ T.unit_pos.ne' ?_)
  rw [← rk_twist (fun _ => v.div_zero) m o, v.h0m_empty, ← v.rk_Γ m o, inf_eq_left.2 fun x h => mem_twist.2 (mem_pow.1 (v.Γ_le T X h))]

theorem markedHeight_twist_add (d : ∀ i, v.Div (E i)) (f : v.Div F) (x : v.Subbundle₃ X) : v.htm (twist fun i => F + E i) X = F.mass * rk X + v.htm (twist E) X := by
  refine tendsto_nhds_unique (v.tendsto_markedHeight (marking_twist fun i => f.add (d i)) x)
    ((((v.tendsto_markedHeight (marking_twist d) x).comp (tendsto_atTop_add_const_right _ (-F.mass) tendsto_id)).const_add _).congr fun w => ?_)
  obtain ⟨T, m, rfl, o, -⟩ := exists_dom x x w
  have e : v.Γ (T.sub F) X ⊓ (T.sub F).marks (twist E) = v.Γ T X ⊓ T.marks (twist fun i => F + E i) := by
    ext x; simp only [v.Γ_sub m o f, mem_inf, mem_twist, mem_pow, Frame.sub_K, and_assoc]
    exact and_congr_right' (and_iff_right_of_imp fun h i => T.K_anti le_self_add (h i))
  have := rk_twist (T := T.sub F) d (v.sub_mem m f) o
  rw [e, rk_twist (fun i => f.add (d i)) m o] at this
  rw [mul_left_cancel₀ T.unit_pos.ne' this]; simp [← sub_eq_add_neg]; ring

theorem markedHeight_twist_prod (d : ∀ i, v.Div (E i)) (d' : ∀ i, v.Div (E' i)) (x : v.Subbundle₃ X) (y : v.Subbundle₃ Y) :
    v.htm (twist (Sum.elim E E')) (X.prod Y) = v.htm (twist E) X + v.htm (twist E') Y := by
  have s : ∀ i, v.Div (Sum.elim E E' i) := Sum.forall.2 ⟨d, d'⟩
  refine tendsto_nhds_unique (v.tendsto_markedHeight (marking_twist s) (v.Subbundle₃.prod x y))
    (((v.tendsto_markedHeight (marking_twist d) x).add (v.tendsto_markedHeight (marking_twist d') y)).congr fun w => ?_)
  obtain ⟨T, m, rfl, o, o'⟩ := exists_dom x y w
  have e : v.Γ T (X.prod Y) ⊓ T.marks (twist (Sum.elim E E')) = (v.Γ T X ⊓ T.marks (twist E)).prod (v.Γ T Y ⊓ T.marks (twist E')) := by
    ext x; simp only [v.Γ_prod m o o', mem_inf, mem_twist, Lin.Sub.mem_prod, Sum.forall]; exact and_and_and_comm
  have := rk_twist s m ((v.dom T).prod o o')
  rw [e, rk_prod, rk_twist d m o, rk_twist d' m o', ← mul_add] at this
  rw [← mul_left_cancel₀ T.unit_pos.ne' this, rk_prod]; ring

theorem markedHeight_twist_ker_add_map_le (d : ∀ i, v.Div (E i)) (d' : ∀ i, v.Div (E' i)) (x : v.Subbundle₃ X) {f : Mat ι κ} (h : ∀ k, ∀ i ∈ (f.row k).support, E' k ≤ E i) :
    v.htm (twist E) (X ⊓ ker f) + v.htm (twist E') (X.map f) ≤ v.htm (twist E) X := by
  refine le_of_tendsto_of_tendsto' ((v.tendsto_markedHeight (marking_twist d) (by in_class)).add (v.tendsto_markedHeight (marking_twist d') (by in_class)))
    (v.tendsto_markedHeight (marking_twist d) x) fun w => ?_
  obtain ⟨T, m, rfl, o, -⟩ := exists_dom x x w
  suffices T.unit * v.h0m (twist E) X T.width ≤ T.unit * (v.h0m (twist E) (X ⊓ ker f) T.width + v.h0m (twist E') (X.map f) T.width) by
    rw [← rk_exact f X]; linarith [le_of_mul_le_mul_left this T.unit_pos]
  rw [mul_add, ← rk_twist d m o, ← rk_twist d m (by in_class), ← rk_twist d' m (by in_class), ← rk_exact f]
  refine add_le_add (rk_mono ?_) (rk_mono (le_inf ((Lin.Sub.map_mono f inf_le_left).trans (v.map_Γ_le T f X)) ?_))
  · rw [v.Γ_inf m o (by in_class), v.Γ_comap m (Class.bot _)]
    exact fun x ⟨⟨a, b⟩, c⟩ => ⟨⟨a, Lin.Sub.comap_mono f (bot_le (a := v.Γ T ⊥)) c, v.Γ_le T X a⟩, b⟩
  · rintro _ ⟨x, ⟨-, b⟩, rfl⟩
    refine mem_twist.2 fun k => ?_
    convert sum_mem (S := T.K (E' k)) fun i j => zsmul_mem (T.K_anti (h k i j) (mem_twist.1 b i)) (f.row k i)
    simp [Mat.app, Finsupp.linearCombination_apply, Finsupp.sum]

theorem rk_diagonal_inf (Y : Ω.Sub (Unit ⊕ Unit)) : rk (Lin.Sub.ker (.fst - .snd) ⊓ Y) = rk (Y.comap (.pull fun _ => ())) := by
  have e : (ker (.fst - .snd) : Ω.Sub (Unit ⊕ Unit)) = (⊤ : Ω.Sub Unit).map (.pull fun _ => ()) := by
    refine le_antisymm (fun x h => Lin.Sub.mem_map.2 ⟨fun _ => x (.inl ()), Lin.Sub.mem_top, ?_⟩) (map_le_iff.2 fun x _ => by simp)
    have : x (.inl ()) = x (.inr ()) := by simpa [sub_eq_zero] using congrFun (Lin.Sub.mem_bot.1 (Lin.Sub.mem_comap.1 h)) ()
    ext (_ | _) <;> simp [this]
  rw [e, ← map_inf_comap, top_inf_eq]
  exact rk_map_eq fun x _ h => funext fun _ => by simpa using congrFun h (.inl ())

theorem comap_twist (E : Unit ⊕ Unit → Divisor G P) : (T.marks (twist E)).comap (.pull fun _ => ()) = T.K (E (.inl ()) ⊔ E (.inr ())) := by
  refine Lin.Sub.ext fun x => ?_
  rw [Lin.Sub.mem_comap, mem_twist, T.K_sup, Mat.pull_app, Lin.Sub.mem_inf]
  simp only [show (fun _ => x ()) = x from rfl, Sum.forall, Unique.forall_iff]

theorem markedHeight_twist_diagonal {E : Unit ⊕ Unit → Divisor G P} (d : ∀ i, v.Div (E i)) :
    v.htm (twist E) (Lin.Sub.ker (.fst - .snd)) = (E (.inl ()) ⊔ E (.inr ())).mass := by
  obtain ⟨Δ, e, c, r⟩ : ∃ Δ : Ω.Sub (Unit ⊕ Unit), Lin.Sub.ker (.fst - .snd) = Δ ∧ (∀ Q : Class Ω, Q Δ) ∧
    ∀ Y, rk (Δ ⊓ Y) = rk (Y.comap (.pull fun _ => ())) := ⟨_, rfl, fun Q => Q.comap Q.bot, rk_diagonal_inf⟩
  rw [e]; clear e
  refine tendsto_nhds_unique (v.tendsto_markedHeight (marking_twist d) (c v.Subbundle₃)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (E (.inl ()) ⊔ E (.inr ())).mass] with w l
  obtain ⟨T, m, rfl, o, -⟩ := exists_dom (c v.Subbundle₃) (c v.Subbundle₃) w
  have := rk_twist d m o
  rw [v.Γ_const m (c v.const.toClass) o.2, inf_assoc, inf_eq_right.2 (marks_le (T := T) (M := twist E)), r, comap_twist, T.rk_K_of_le l] at this
  have one : rk Δ = 1 := by rw [← inf_top_eq Δ, r, Lin.Sub.comap_top, rk_top, Nat.card_unique, Nat.cast_one]
  rw [← mul_left_cancel₀ T.unit_pos.ne' this, one]; ring

theorem exists_continuous (d : ∀ i, v.Div (E i)) : ∃ f : Ω.Sub ι → ℝ, Continuous f ∧ ∀ X, v.Subbundle₃ X → v.htm (twist E) X - v.ht X = f X := by
  have := Fintype.ofFinite ι
  have h {X Y : Ω.Sub ι} := v.cost_markedHeight_union_sub_sub_mem_Icc (A := X) (B := Y) (E := ∑ i, E i) marking_empty (marking_twist d)
    (Finset.sum_induction _ v.Div (fun _ _ => .add) v.div_zero fun i _ => d i) nofun
    (Set.forall_mem_range.2 fun i => Finset.single_le_sum_of_canonicallyOrdered (f := E) (Finset.mem_univ i))
  simp only [Set.empty_union, v.markedHeight_empty] at h
  have : LipschitzOnWith _ (fun X => v.htm (twist E) X - v.ht X) {X | v.Subbundle₃ X} := .of_le_add_mul' (∑ i, E i).mass fun X x Y y => by
    have := mul_le_mul_of_nonneg_left ((excess_eq_rank_sub_rank_inf₂ X Y).ge.trans (excess_le_dist₂ X Y)) (∑ i, E i).mass_nonneg
    linarith [(h (v.Subbundle₃.inf x y) x inf_le_left).2, (h (v.Subbundle₃.inf x y) y inf_le_right).1]
  exact this.extend_real.imp fun f h => ⟨h.1.continuous, fun X x => h.2 x⟩

end Maass.Slopes
