import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms
open Filter Topology

theorem Weight.exists_extension {P : Type*} (R : (P → ℝ) → ℝ → Prop) {m : ℝ} (one : R (fun _ => 1) m)
    (add : ∀ {f g a b}, R f a → R g b → R (fun z => f z + g z) (a + b)) (mul : ∀ {f a} (c), R f a → R (fun z => c * f z) (c * a))
    (pos : ∀ {f a}, R f a → Bdd f → (∀ z, 0 ≤ f z) → 0 ≤ a) : ∃ w : Weight P, ∀ f a, R f a → w f = a := by
  have zero : R (fun _ => 0) 0 := by simpa using mul 0 one
  let V : Submodule ℝ (P → ℝ) :=
    { carrier := {g | ∃ f a, R f a ∧ Bdd fun z => g z - f z}
      zero_mem' := ⟨_, _, zero, .const (0 - 0)⟩
      add_mem' := fun ⟨_, _, r, b⟩ ⟨_, _, s, c⟩ => ⟨_, _, add r s, by simpa [add_sub_add_comm] using b.add c⟩
      smul_mem' := fun c _ ⟨_, _, r, b⟩ => ⟨_, _, mul c r, by simpa [mul_sub] using (Bdd.const c).mul b⟩ }
  obtain ⟨W, c⟩ := V.exists_isCompl
  let S : PointedCone ℝ ((P → ℝ) × ℝ) :=
    { carrier := {y | ∃ (f : P → ℝ) (a : ℝ) (b : P → ℝ), ∃ u ∈ W, R f a ∧ Bdd b ∧ 0 ≤ b ∧ y.1 = f + b + u ∧ 0 ≤ y.2 + a}
      zero_mem' := ⟨0, 0, 0, 0, W.zero_mem, zero, .const 0, by simp⟩
      add_mem' := fun ⟨f, _, b, _, u, r, k, p, e, t⟩ ⟨f', _, b', _, u', r', k', p', e', t'⟩ =>
        ⟨f + f', _, b + b', _, W.add_mem u u', add r r', k.add k', add_nonneg p p', by rw [Prod.fst_add, e, e']; abel, by rw [Prod.snd_add]; linarith⟩
      smul_mem' := fun ⟨c, n⟩ y ⟨f, _, b, _, u, r, k, p, e, t⟩ =>
        ⟨c • f, _, c • b, _, W.smul_mem c u, mul c r, (Bdd.const c).mul k, smul_nonneg n p, by simp [e], by simpa [mul_add] using mul_nonneg n t⟩ }
  obtain ⟨G, e, p⟩ := riesz_extension S ((LinearMap.snd ℝ _ _).toPMap (LinearMap.fst ℝ _ _).ker) (by
      rintro ⟨⟨g, t⟩, z⟩ ⟨f, a, b, u, m, r, k, p, e, le⟩
      replace e : 0 = f + b + u := (LinearMap.mem_ker.1 z).symm.trans e
      obtain rfl : u = 0 := Submodule.disjoint_def.1 c.disjoint u
        (eq_neg_of_add_eq_zero_right e.symm ▸ V.neg_mem ⟨f, a, r, by simpa⟩) m
      obtain rfl : f = -b := eq_neg_of_add_eq_zero_left (by simpa using e.symm)
      have := pos (a := -a) (by simpa using mul (-1) r) k p
      show 0 ≤ t; linarith) (fun ⟨g, t⟩ => by
      obtain ⟨v, u, ⟨f, a, r, C, k⟩, n, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 c.codisjoint g
      exact ⟨⟨(0, -t - (a + -C * m)), rfl⟩, _, _, fun z => v z - f z + C, u, n, add r (mul (-C) one), Bdd.add ⟨C, k⟩ (.const C),
        fun z => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (k z)), by ext; dsimp; ring, by dsimp; linarith⟩)
  have k f t : G (f, t) = G (f, 0) + t := by simpa [show G (0, t) = t from e ⟨(0, t), rfl⟩] using G.map_add (f, 0) (0, t)
  let w : Weight P := ⟨G ∘ₗ .inl .., fun f b n => p _ ⟨0, 0, f, 0, W.zero_mem, zero, b, n, by simp⟩⟩
  have k {f a} (r : R f a) : 0 ≤ w f + -a := (p (f, -a) ⟨f, a, 0, 0, W.zero_mem, r, .const 0, by simp⟩).trans_eq (k ..)
  exact ⟨w, fun f a r => by linarith [k r, k (mul (-1) r), w.const_mul f (-1)]⟩

variable {I : Type*} (𝒰 : Ultrafilter I)

theorem exists_ultrafilterLimitMean : ∃ w : Weight I, ∀ f a, Tendsto f 𝒰 (𝓝 a) → w f = a :=
  Weight.exists_extension _ tendsto_const_nhds .add (fun c h => h.const_mul c) fun t _ => ge_of_tendsto' t

def ultrafilterLimitMean : Weight I := (exists_ultrafilterLimitMean 𝒰).choose

section
variable {𝒰} {f g : I → ℝ} {a C : ℝ}

theorem ultrafilterLimitMean_eq (h : Tendsto f 𝒰 (𝓝 a)) : ultrafilterLimitMean 𝒰 f = a := (exists_ultrafilterLimitMean 𝒰).choose_spec f a h

instance : (ultrafilterLimitMean 𝒰).IsMean := ⟨ultrafilterLimitMean_eq tendsto_const_nhds⟩

theorem tendsto_ultrafilterLimitMean_of_le (h : ∀ᶠ i in 𝒰, |f i| ≤ C) : Tendsto f 𝒰 (𝓝 (ultrafilterLimitMean 𝒰 f)) := by
  obtain ⟨a, -, t⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds' (𝒰.map f) (h.mono fun _ => abs_le.1)
  rwa [ultrafilterLimitMean_eq t]

variable (𝒰 f) in
theorem tendsto_ultrafilterLimitMean (b : Bdd f := by fun_prop) : Tendsto f 𝒰 (𝓝 (ultrafilterLimitMean 𝒰 f)) := b.elim fun _ h => tendsto_ultrafilterLimitMean_of_le (.of_forall h)

theorem ultrafilterLimitMean_congr (h : ∀ᶠ i in 𝒰, f i = g i) : ultrafilterLimitMean 𝒰 f = ultrafilterLimitMean 𝒰 g := by
  rw [← sub_eq_zero, ← Weight.map_sub]; exact ultrafilterLimitMean_eq (EventuallyEq.tendsto (h.mono fun _ => sub_eq_zero.2))

@[simp] theorem ae_ultrafilterLimitMean : (ultrafilterLimitMean 𝒰).ae = 𝒰 :=
  𝒰.unique fun s m => ((ultrafilterLimitMean 𝒰).ae_iff_prob (p := (· ∈ s))).2 (ultrafilterLimitMean_congr (mem_of_superset m fun _ h => Set.indicator_of_mem h _))

end

namespace Weight
variable {P : I → Type*} (w : ∀ i, Weight (P i)) [∀ i, (w i).IsMean] {f : ∀ i, P i → ℝ} {F : (∀ i, P i) → ℝ}

theorem eventually_forall [∀ i, Nonempty (P i)] {l : Filter I} {p : ∀ i, P i → Prop} (h : ∀ x : ∀ i, P i, ∀ᶠ i in l, p i (x i)) : ∀ᶠ i in l, ∀ z, p i z := by
  have k i : ∃ x, p i x → ∀ z, p i z := by by_contra! h; exact (h (Classical.arbitrary _)).2.elim fun z n => n (h z).1
  choose x k using k
  exact (h x).mono k

variable {𝒰} in
theorem eventually_bdd [∀ i, Nonempty (P i)] (t : ∀ x, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x))) (b : Bdd F) : ∃ C, ∀ᶠ i in 𝒰, ∀ z, |f i z| ≤ C :=
  let ⟨C, b⟩ := b; ⟨C + 1, eventually_forall fun x => (t x).abs.eventually_le_const ((b x).trans_lt (lt_add_one C))⟩

theorem exists_weight_ultralimit : ∃ v : Weight (∀ i, P i), ∀ F a,
    (∃ f : ∀ i, P i → ℝ, (∀ x, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x))) ∧ Tendsto (fun i => w i (f i)) 𝒰 (𝓝 a)) → v F = a := by
  have _ i := (w i).nonempty
  refine exists_extension _ (m := 1) ⟨fun _ _ => 1, by simp⟩ ?_ ?_ ?_
  · exact fun ⟨f, a, b⟩ ⟨g, c, d⟩ => ⟨fun i z => f i z + g i z, fun x => (a x).add (c x), by simpa using b.add d⟩
  · exact fun c ⟨f, a, b⟩ => ⟨fun i z => c * f i z, fun x => (a x).const_mul c, by simpa using b.const_mul c⟩
  · refine fun ⟨f, s, t⟩ b p => le_of_forall_lt_imp_le_of_dense fun c lt => ge_of_tendsto t ?_
    obtain ⟨C, b⟩ := eventually_bdd s b
    filter_upwards [b, eventually_forall (p := fun i z => c ≤ f i z) fun x => (s x).eventually_const_le (lt.trans_le (p x))] with i b h
    exact (w i).const_le h ⟨C, b⟩

protected def ulim : Weight (∀ i, P i) := (exists_weight_ultralimit 𝒰 w).choose

variable {𝒰}

theorem tendsto_ultralimit₃ (t : ∀ x, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x))) (b : Bdd F := by fun_prop) :
    Tendsto (fun i => w i (f i)) 𝒰 (𝓝 (Weight.ulim 𝒰 w F)) := by
  have _ i := (w i).nonempty
  obtain ⟨C, b⟩ := eventually_bdd t b
  have s := tendsto_ultrafilterLimitMean_of_le (b.mono fun i => (w i).abs_le_const)
  rwa [Weight.ulim, (exists_weight_ultralimit 𝒰 w).choose_spec F _ ⟨f, t, s⟩]

instance : (Weight.ulim 𝒰 w).IsMean :=
  ⟨tendsto_nhds_unique (tendsto_ultralimit₃ (𝒰 := 𝒰) w (f := fun _ _ => 1) fun _ => tendsto_const_nhds) (by simp)⟩

theorem ulim_ultrafilterLimitMean_comm {C : ℝ} (h : ∀ᶠ i in 𝒰, ∀ z, |f i z| ≤ C) : (Weight.ulim 𝒰 w fun x => ultrafilterLimitMean 𝒰 fun i => f i (x i)) = ultrafilterLimitMean 𝒰 fun i => w i (f i) :=
  have t (x : ∀ i, P i) := tendsto_ultrafilterLimitMean_of_le (h.mono fun i h => h (x i))
  (ultrafilterLimitMean_eq (tendsto_ultralimit₃ w t ⟨C, fun x => le_of_tendsto (t x).abs (h.mono fun _ h => h _)⟩)).symm

variable (𝒰) in
theorem tendsto_prob_ulim_eventually (p : ∀ i, P i → Prop) :
    Tendsto (fun i => (w i).prob {z | p i z}) 𝒰 (𝓝 ((Weight.ulim 𝒰 w).prob {x | ∀ᶠ i in 𝒰, p i (x i)})) := by
  refine tendsto_ultralimit₃ w (fun x => EventuallyEq.tendsto ?_) ((Bdd.const 1).indicator _)
  by_cases h : ∀ᶠ i in 𝒰, p i (x i)
  · exact h.mono fun i k => by simp [h, k]
  · exact (Ultrafilter.eventually_not.2 h).mono fun i k => by simp [Set.indicator, h, k]

theorem ae_ulim_iff_tendsto_prob_zero {p : ∀ i, P i → Prop} :
    (∀ᶠ x in (Weight.ulim 𝒰 w).ae, ∀ᶠ i in 𝒰, p i (x i)) ↔ Tendsto (fun i => (w i).prob {z | ¬p i z}) 𝒰 (𝓝 0) := by
  have t := tendsto_prob_ulim_eventually 𝒰 w fun i z => ¬p i z
  simp only [ae_iff, ← Ultrafilter.eventually_not]
  exact ⟨fun h => h ▸ t, tendsto_nhds_unique t⟩

end Weight
end RankTwoForms
