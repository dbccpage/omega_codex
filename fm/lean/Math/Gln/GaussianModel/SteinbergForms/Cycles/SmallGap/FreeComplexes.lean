import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.Cone

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable {γ δ : Type} [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq β] {a k : ℕ} {x : ι × Fin 2 → ℝ} {η ε w : ℝ} {Y : Pre 𝒜 α} {C : Round.Cx 𝒜.bundles}
open Matrix (diagonal fromBlocks)

theorem len_nonneg {L : α → 𝒜.Line} {L' : β → 𝒜.Line} {f} (h : 𝒜.IsMap L L' f) : 0 ≤ 𝒜.len L f :=
  have ⟨_, l⟩ := Finite.exists_ge (𝒜.width ∘ L); (mul_nonneg (by unfold Forms.vol; positivity) (rk_nonneg _)).trans (𝒜.le_len h l)

theorem maps_one {L : α → 𝒜.Line} (l : ∀ i, 𝒜.IsLine (L i)) (r : γ → α) (c : δ → α) : Maps U (L ∘ c) (L ∘ r) ((1 : Matrix α α _).submatrix r c) :=
  fun i j => Maps.diagonal (U := U) (L := L) (q := fun _ => 1) (fun i => ⟨𝒜.one_mem_iff.2 (l i), op_one⟩) (r i) (c j)

theorem len_mul_le {L : α → 𝒜.Line} {L' : β → 𝒜.Line} {M : γ → 𝒜.Line} {M' : δ → 𝒜.Line} {f p q} (a : Maps U L' M' p) (h : Maps U L L' f) (b : Maps U M L q) :
    𝒜.len M (p * (f * q)) ≤ 𝒜.len L f := by classical exact (𝒜.len_left (h.mul b).isMap (a.mul (h.mul b)).isMap).trans (𝒜.len_right b.isMap h.isMap)

theorem len_submatrix {L : α → 𝒜.Line} {L' : β → 𝒜.Line} {f} (h : Maps U L L' f) (l : ∀ i, 𝒜.IsLine (L i)) (l' : ∀ i, 𝒜.IsLine (L' i)) (r : γ → β) (c : δ → α) :
    𝒜.len (L ∘ c) (f.submatrix r c) ≤ 𝒜.len L f := by
  classical
  convert len_mul_le (maps_one l' r id) h (maps_one l id c); ext1; simp [Matrix.mul_apply, Matrix.one_apply]

@[simps] def view (C : Round.Cx 𝒜.bundles) : Pre 𝒜 C.ι := ⟨C.line, C.line, fun a i => if C.deg i = -a then 1 else 0, fun _ => C.d⟩

theorem view_mul : diagonal ((view C).q a) * (view C).d k = (view C).d k * diagonal ((view C).q (a + 1)) := by
  ext1 i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases z : (view C).d k i j = 0; simp only [z, mul_zero, zero_mul]
  have := (C.d_mem i j).2 z; simp only [view_q]; split_ifs <;> first | omega | simp

theorem view_zero (h : ∀ i, C.deg i < 0) : (view C).q 0 = 0 := by ext1 i; simp [(h i).ne]

theorem exists_valid (h : ∀ i, C.deg i < 0) : ∃ U, (view C).Valid U := by
  obtain ⟨U, c, o⟩ := exists_on_family fun i : C.ι × C.ι => ((view C).d 0 i.1 i.2).graph
  have l (i) : 𝒜.IsLine (C.line i) ∧ 𝒜.sites (C.line i) ⊆ U ∪ ⋃ i, 𝒜.sites (C.line i) := ⟨𝒜.one_mem_iff.1 (C.one_mem i), fun _ m => .inr (Set.mem_iUnion_of_mem i m)⟩
  refine ⟨_, c.union (Set.countable_iUnion fun _ => 𝒜.countable _), l, l, fun _ => le_rfl, fun a i => ?_, fun _ i j => ⟨(C.d_mem i j).1, On.inl (o (i, j))⟩, view_zero h, ?_,
    fun _ => mul_eq_zero_of_right _ C.square⟩
  · rw [view_q]; split; exacts [⟨C.one_mem i, op_one⟩, ⟨zero_mem _, op_zero⟩]
  · rintro (_ | a); simp only [Nat.zero_sub, view_zero h, Matrix.diagonal_zero', zero_mul, le_rfl]
    rw [Nat.add_sub_cancel, view_mul]; exact Twigs.ker_le_mul ..

theorem splits_ite (c : U.Countable) (p : Prop) [Decidable p] : letI N := (if p then 1 else 0 : Op K).ker; Splits 𝒜 N (fun _ : Unit => N) U w := by
  refine ⟨c, fun _ => Twigs.ker_mem (by split <;> simp), by simp, fun {L y} _ _ m _ => ?_⟩
  split; exacts [⟨0, by simp, fun v m => by simp_all⟩, ⟨fun _ => y, fun _ => ⟨m, fun _ _ => by simp⟩, fun _ _ => by simp⟩]

theorem split_view (c : U.Countable) : (view C).Split U w := fun _ _ => splits_ite (c.mono Set.sdiff_subset) _

theorem mul_eq_zero_of_ker {f : Matrix β α (Op K)} {g : Matrix γ α (Op K)} {z : Matrix α δ (Op K)} (l : (mat f).ker ≤ (mat g).ker) (e : f * z = 0) : g * z = 0 :=
  Twigs.mat_injective (Lin.Map.ext fun v => by
    rw [mat_mul, Twigs.mat_zero]; exact (mem_ker (f := mat g)).1 (l ((mem_ker (v := mat z v)).2 (by rw [← Lin.Map.comp_apply, ← mat_mul, e, Twigs.mat_zero]; rfl))))

theorem ker_fromCols {q : α ⊕ β → Op K} {p : Matrix γ γ (Op K)} {f : Matrix γ α (Op K)} {z : Matrix γ β (Op K)} (l : (mat (diagonal (q ∘ .inl))).ker ≤ (mat (p * f)).ker)
    (h : (∀ j, q (.inr j) = 1) ∨ z = 0) : (mat (diagonal q)).ker ≤ (mat (p * f.fromCols z)).ker := fun v e => by
  rw [mem_ker, mat_diagonal, funext_iff] at e
  have k := congrFun (mem_ker.1 (l (x := v ∘ .inl) (mem_ker.2 (by rw [mat_diagonal]; exact funext fun _ => e _))))
  rw [mem_ker, Matrix.mul_fromCols, mat_apply]; ext i; rw [Fintype.sum_sum_type]
  refine (add_eq_left.2 (Finset.sum_eq_zero fun j _ => ?_)).trans (k i)
  obtain h | rfl := h; exacts [by rw [show v (.inr j) = 0 by simpa [h] using e (.inr j), map_zero], by simp]

namespace Pre

theorem Valid.h_le {Y' : Pre 𝒜 β} (y : Y'.Valid U) (l : 𝒜.IsLine E) (d : Disjoint U (𝒜.sites E)) {e : α → β} (i : e.Injective) (z : ∀ j ∉ Set.range e, Y'.q a j = 0)
    (eq : ⟨Y'.line ∘ e, Y'.line' ∘ e, (Y'.q · ∘ e), (Y'.d · |>.submatrix e e)⟩ = Y) (c : γ → β) :
    Y'.h E a ≤ 𝒜.len (Y.line · * E) (diagonal (Y.q a)) - 𝒜.len (Y.line · * E) (diagonal (Y.q (a - 1)) * Y.d a) -
      𝒜.len (fun j => Y'.line (c j) * E) (diagonal (Y.q a) * (Y'.d (a + 1)).submatrix e c) := by
  subst eq
  have p (j) := 𝒜.isLine_mul.2 ⟨(y.line j).1, l, d.mono_left (y.line j).2⟩; have p' (j) := 𝒜.isLine_mul.2 ⟨(y.line' j).1, l, d.mono_left (y.line' j).2⟩
  have t {f} (h : Maps U Y'.line Y'.line' f) := h.twist (y.line · |>.2) (y.line' · |>.2) l d
  have s {γ} [Fintype γ] (a b) (c : γ → β) := len_submatrix (t (Maps.mul (y.diag a) (y.d b))) p p' e c
  refine sub_le_sub (sub_le_sub ?_ (le_of_eq_of_le (by congr 1; ext1; simp) (s _ _ e))) (le_of_eq_of_le (by congr 1; ext1; simp) (s _ _ c))
  refine le_of_eq_of_le (congrArg _ ?_) (len_mul_le (maps_one p' id e) (.diagonal (q := Y'.q a ∘ e) fun j => by simpa using t (y.diag a) (e j) (e j)) (maps_one p e id))
  ext1 j k; rw [Matrix.mul_apply]
  by_cases m : j ∈ Set.range e
  · obtain ⟨j, rfl⟩ := m; rw [Fintype.sum_eq_single j fun _ n => by simp [i.ne n.symm]]; simp [Matrix.one_apply, Matrix.diagonal_apply]
  · simp [Matrix.diagonal_apply, z j m, show ∀ x, j ≠ e x by grind]

variable [Fact 𝒜.Tied] (y : Y.Valid U)
include y

theorem Valid.le_zero (pos : ∀ i s, 0 < 𝒜.width (Y.line i) s + x s) : Y.HomologyLe 0 x 0 := by
  rintro V E y l d rfl; obtain ⟨R, r⟩ := (y.within (A := ∅) l d (by simp) pos).exists
  exact nonpos_of_mul_nonpos_right (r.hom_eq.symm.trans (excess_eq_zero₂.2 (le_sup_of_le_left fun _ _ => by simp [y.zero]))).le R.sec.scale_pos

theorem Valid.exists_cycles (pos : ∀ i s, 0 < 𝒜.width (Y.line i) s + x s) (p : 0 < ε) (a) : ∃ (r : ℕ) (B : _) (z : Matrix α (Fin r) (Op K)) (V : Set Site), 𝒜.IsLine B ∧
    (∀ s, 0 < 𝒜.width B s + x s) ∧ V.Countable ∧ Maps V (fun _ => B) Y.line z ∧ diagonal (Y.q (a - 1)) * Y.d a * z = 0 ∧
      ∀ E, 𝒜.IsLine E → Disjoint V (𝒜.sites E) → 𝒜.width E = x → 𝒜.len (Y.line · * E) (diagonal (Y.q a)) -
        𝒜.len (Y.line · * E) (diagonal (Y.q (a - 1)) * Y.d a) - 𝒜.len (fun _ => B * E) (diagonal (Y.q a) * z) ≤ ε := by
  obtain ⟨E, l, rfl, d⟩ := 𝒜.exists_apart x y.countable
  have t {f} (h : Maps U Y.line Y.line' f) := h.twist (y.line · |>.2) (y.line' · |>.2) l d
  have qd := Maps.mul (y.diag (a - 1)) (y.d a)
  obtain ⟨r, B, z, b, m, zero, span⟩ : ∃ (r : ℕ) (B : _) (z : Matrix α (Fin r) (Op K)), Ample ∅ B ∧ 𝒜.IsMap (fun _ => B) (Y.line · * E) z ∧
      diagonal (Y.q (a - 1)) * Y.d a * z = 0 ∧
        ∑ j, Forms.vol G.m (𝒜.width (Y.line j * E)) ≤ 𝒜.len (Y.line · * E) (diagonal (Y.q (a - 1)) * Y.d a) + 𝒜.len (fun _ => B) z + ε := by
    obtain ⟨r, B, z, b, m, h⟩ := 𝒜.exists_kernel (fun j => 𝒜.isLine_mul.2 ⟨(y.line j).1, l, d.mono_left (y.line j).2⟩) (t qd).isMap ε p
    by_cases e : Ample ∅ B; exact ⟨r, B, z, e, m, h⟩
    obtain ⟨B', l, w⟩ := 𝒜.exists_line 1
    have o : 𝒜.IsMap (fun _ : Fin 0 => B') (Y.line · * E) 0 := fun _ _ => zero_mem _
    exact ⟨0, B', 0, ⟨l, by simp [w], by simp⟩, o, by simp, by linarith [h.2, len_le_zero m b e, len_nonneg o]⟩
  have key : 𝒜.len (Y.line · * E) (diagonal (Y.q a)) + 𝒜.len (fun _ => B) z ≤ ∑ j, Forms.vol G.m (𝒜.width (Y.line j * E)) + 𝒜.len (fun _ => B) (diagonal (Y.q a) * z) := by
    have e := y.within (A := ∅) l d (by simp) pos
    obtain ⟨R, i, j⟩ := (e.and (large_mat (fun _ => b) (Real.ample <| e.exists.choose_spec.mem ·) m fun _ _ => on_all _)).exists
    refine le_of_mul_le_mul_left ?_ R.sec.scale_pos
    rw [mul_add, mul_add, ← (i.q a).exc_ker_eq_scale_mul_len, ← j.rk_range, ← R.rk_space i.mem, ← j.excess_range_ker (i.q a)]
    grw [excess_triangle₄ _ (R.map (fun _ => B) (Y.line · * E) z).range, excess_of_ge₂ (image_le_iff.2 fun v _ => mem_preimage.2 (j.mem v))]; linarith
  obtain ⟨W, c, o⟩ := exists_on_family fun i : α × Fin r => (z i.1 i.2).graph
  replace c := (y.countable.union (𝒜.countable E)).union (c.union (𝒜.countable B))
  obtain ⟨N, n, wN, dN⟩ := 𝒜.exists_apart (-𝒜.width E) c
  have one : 𝒜.width 1 = 0 := by simpa using 𝒜.width_mul 1 1
  obtain ⟨u, mu, v, -, inv, ou, -⟩ := exists_iso (𝒜.isLine_mul.2 ⟨l, n, by sites⟩) 𝒜.isLine_one (by simp [𝒜.width_mul, wN, one]) y.countable
    (by rw [𝒜.sites_mul, 𝒜.sites_one]; sites)
  obtain ⟨W', c', o'⟩ := exists_on u.graph
  have mz : Maps (U ∪ 𝒜.sites E ∪ (W ∪ 𝒜.sites B)) (fun _ => B) (Y.line · * E) z := fun i j => ⟨m i j, On.inr (On.inl (o (i, j)))⟩
  replace c := c.union ((𝒜.countable N).union c')
  replace mz := (mz.twist (fun _ => by sites) (fun i => by rw [𝒜.sites_mul]; sites [(y.line i).2]) n dN).mono (Set.subset_union_left (t := 𝒜.sites N ∪ W'))
  have du {L : α → 𝒜.Line} (h : ∀ i, 𝒜.IsLine (L i) ∧ 𝒜.sites (L i) ⊆ U) : Maps (U ∪ 𝒜.sites E ∪ (W ∪ 𝒜.sites B) ∪ (𝒜.sites N ∪ W')) (L · * E * N) L (diagonal fun _ => u) :=
    .diagonal fun i => ⟨by
      simpa only [one_mul, mul_comm _ (L i), mul_assoc (L i), mul_one] using twist_mem mu (h i).1 (by rw [𝒜.sites_mul, 𝒜.sites_one]; sites [(h i).2]) (by sites [(h i).2]), by sites⟩
  have comm {f : Matrix α α (Op K)} (h : Maps U Y.line Y.line' f) : f * (diagonal (fun _ : α => u) * z) = diagonal (fun _ : α => u) * (f * z) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; congr 1; ext1 i j; simp [(Twigs.commute (h i j).2 ou).eq]
  refine ⟨r, B * N, _, _, 𝒜.isLine_mul.2 ⟨b.isLine, n, by sites⟩, fun s => by simpa [𝒜.width_mul, wN] using b.pos s, c, (du y.line).mul mz, by rw [comm qd, zero]; simp,
    fun E' l' d' e => ?_⟩
  have same {f} (h : Maps U Y.line Y.line' f) := len_twist h.isMap y.countable y.line (y.line' · |>.2) (h · · |>.2) l' l (by sites) d e
  have qz := ((t (y.diag a)).mono (V := U ∪ 𝒜.sites E ∪ (W ∪ 𝒜.sites B)) (by sites)).mul (f := z) fun i j => ⟨m i j, On.inr (On.inl (o (i, j)))⟩
  have line := 𝒜.isLine_mul.2 ⟨n, l', by sites⟩
  have tgt (i) : 𝒜.sites (Y.line' i * E) ⊆ U ∪ 𝒜.sites E ∪ (W ∪ 𝒜.sites B) := by rw [𝒜.sites_mul]; sites [(y.line' i).2]
  have a₁ := len_twist qz.isMap (c.mono Set.subset_union_left) (fun _ => ⟨b.isLine, by sites⟩) tgt (qz · · |>.2) line 𝒜.isLine_one (by rw [𝒜.sites_mul]; sites)
    (by simp [𝒜.sites_one]) (by simp [𝒜.width_mul, wN, e, one])
  have back : diagonal (fun _ : α => v) * (diagonal (Y.q a) * (diagonal (fun _ : α => u) * z)) = diagonal (Y.q a) * z := by
    rw [comm (y.diag a), ← Matrix.mul_assoc]; simp [inv]
  have a₂ := 𝒜.len_left (g := diagonal fun _ : α => v) (((Maps.mono (y.diag a) (by sites)).mul ((du y.line).mul mz)).twist (fun _ => by rw [𝒜.sites_mul]; sites)
    (fun i => by sites [(y.line' i).2]) l' d').isMap (by rw [back, mul_assoc]; exact (qz.twist (fun _ => by sites) tgt line (by rw [𝒜.sites_mul]; sites)).isMap)
  rw [back, mul_assoc, a₁, mul_one] at a₂; rw [same (y.diag a), same qd, mul_assoc]; linarith

end Pre
end SteinbergForms.Cycle.Small
