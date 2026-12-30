import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.GenericFibreMass

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves Filter Topology

inductive Made {α : Type*} (E : α → α → α → Prop) : Multiset α → Multiset α → α → Prop
  | good (M) : Made E {M} 0 M
  | bad (M) : Made E 0 {M} M
  | ext {s t s' t' A B C} : E A B C → Made E s t A → Made E s' t' C → Made E (s + s') (t + t') B

theorem Made.map {α β : Type*} {E : α → α → α → Prop} {E' : β → β → β → Prop} {s t M} (h : Made E s t M) (f : α → β)
    (e : ∀ ⦃A B C⦄, E A B C → E' (f A) (f B) (f C)) : Made E' (s.map f) (t.map f) (f M) := by
  induction h with
  | good => exact .good _
  | bad => exact .bad _
  | ext x _ _ a c => simpa using a.ext (e x) c

theorem Made.mem {α : Type*} {E : α → α → α → Prop} {s t M} (h : Made E s t M) {Q : α → Prop} (e : ∀ ⦃A B C⦄, E A B C → Q A → Q C → Q B)
    (x : ∀ N ∈ s, Q N) (y : ∀ N ∈ t, Q N) : Q M := by
  induction h with
  | good => simpa using x
  | bad => simpa using y
  | ext k _ _ a c => simp only [Multiset.mem_add, or_imp, forall_and] at x y; exact e k (a x.1 y.1) (c x.2 y.2)

section
variable {α β : Type*} {s t : Multiset α} {f g : α → ℝ}

def tot (s : Multiset α) : (α → ℝ) →ₗ[ℝ] ℝ := ⟨⟨fun f => (s.map f).sum, fun _ _ => Multiset.sum_map_add⟩, fun _ _ => Multiset.sum_map_mul_left⟩

@[simp] theorem tot_zero : tot 0 f = 0 := rfl
@[simp] theorem tot_one (M) : tot {M} f = f M := by simp [tot]
@[simp] theorem tot_add : tot (s + t) f = tot s f + tot t f := by simp [tot]
@[simp] theorem tot_nsmul (n : ℕ) : tot (n • s) f = n * tot s f := by induction n <;> simp [succ_nsmul, add_mul, *]
@[simp] theorem tot_map (u : α → β) (f : β → ℝ) : tot (s.map u) f = tot s (f <| u ·) := by simp [tot]
theorem tot_le (h : ∀ M ∈ s, f M ≤ g M) : tot s f ≤ tot s g := Multiset.sum_map_le_sum_map _ _ h
theorem tot_congr (h : ∀ M ∈ s, f M = g M) : tot s f = tot s g := (tot_le (h · · |>.le)).antisymm (tot_le (h · · |>.ge))
theorem tot_le_mul {c : ℝ} (h : ∀ M ∈ s, f M ≤ c * g M) : tot s f ≤ c * tot s g := (tot_le h).trans_eq ((tot s).map_smul c g)
theorem tot_nonneg (h : ∀ M, 0 ≤ f M) : 0 ≤ tot s f := (map_zero (tot s)).ge.trans (tot_le fun _ _ => h _)

theorem abs_tot_le {c : ℝ} (h : ∀ M ∈ s, |f M| ≤ c * g M) : |tot s f| ≤ c * tot s g :=
  abs_le'.2 ⟨tot_le_mul fun M m => le_of_abs_le (h M m), (map_neg (tot s) f).ge.trans (tot_le_mul fun M m => (neg_le_abs _).trans (h M m))⟩

end

variable {P : Type} (T : Sheaves P) (Z S : P → ℝ)

structure Swaps : Prop where
  assoc {A X B Y C : T.Ob} : T.Ext A X B → T.Ext X Y C → ∃ W, T.Ext A Y W ∧ T.Ext B W C
  assoc' {A Y X B C : T.Ob} : T.Ext A Y X → T.Ext B X C → ∃ W, T.Ext A W B ∧ T.Ext W Y C
  swap {X Y N : T.Ob} : T.Ext X Y N → T.LiesOn S X → T.LiesOn Z N →
    ∃ N' X' K, T.Ext N' Y X' ∧ T.Ext K N' N ∧ T.Ext K X X' ∧ T.LiesOn Z K ∧ T.mass X' ≤ T.cost 1 * T.mass X

def Near (s : Multiset T.Ob) (η : ℝ) (X : T.Ob) : Prop :=
  ∃ t, Made T.Ext s t X ∧ (∀ N ∈ s, T.LiesOn Z N) ∧ (∀ N ∈ t, T.LiesOn S N) ∧ tot t T.mass ≤ η

variable {T Z S} {s s' t : Multiset T.Ob} {η η' a : ℝ} {A B C X : T.Ob} {δ : T.Ob → ℝ}

theorem Near.mono (h : Near T Z S s η X) (l : η ≤ η') : Near T Z S s η' X := h.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.trans l⟩

theorem near_bad (h : T.LiesOn S X) : Near T Z S 0 (T.mass X) X := ⟨_, .bad X, by simp [h]⟩

theorem Near.ext (e : T.Ext A B C) : Near T Z S s η A → Near T Z S s' η' C → Near T Z S (s + s') (η + η') B
  | ⟨_, a, x, y, l⟩, ⟨_, c, x', y', l'⟩ => ⟨_, a.ext e c, fun N m => (Multiset.mem_add.1 m).elim (x N) (x' N),
    fun N m => (Multiset.mem_add.1 m).elim (y N) (y' N), tot_add.trans_le (add_le_add l l')⟩

variable (sw : Swaps T Z S) (test : T.IsTest (T.LiesOn Z) a δ)

section
include sw test

theorem Made.gather (h : Made T.Ext s t X) (x : ∀ N ∈ s, T.LiesOn Z N) (y : ∀ N ∈ t, T.LiesOn S N) {Y W N I} (e : T.Ext X Y W) (k : T.Ext N W I)
    (z : T.LiesOn Z N) : ∃ N' I', T.Ext N' Y I' ∧ T.LiesOn Z N' ∧ T.mass I' ≤ T.mass I + T.cost 1 * tot t T.mass ∧
      |δ N' - δ N - tot s δ| ≤ a * (1 + T.cost 1) * tot t T.mass := by
  induction h generalizing Y W N I with
  | good X =>
    obtain ⟨N', u, v⟩ := sw.assoc' e k
    replace x := x X (by simp)
    have z' := (thick_liesOn Z).ext₂ u x z
    exact ⟨N', I, v, z', by simp, by simp [test.1 u x z' z]⟩
  | bad X =>
    obtain ⟨Q, u, v⟩ := sw.assoc' e k
    obtain ⟨N', X', K, e₁, e₂, e₃, on, le⟩ := sw.swap u (y X (by simp)) z
    obtain ⟨I', u, v⟩ := sw.assoc e₁ v
    have z' := (thick_liesOn Z).ext₂ e₂ on z
    have := test.nonneg
    refine ⟨N', I', u, z', by grw [T.mass_ext v, le, tot_one, add_comm], ?_⟩
    grw [test.1 e₂ on z' z, tot_zero, add_sub_cancel_right, sub_zero, test.le on, mass_first e₃, le, tot_one]; linarith
  | ext u _ _ first second =>
    simp only [Multiset.mem_add, or_imp, forall_and] at x y
    obtain ⟨V, u, v⟩ := sw.assoc u e
    obtain ⟨_, _, k, z, l₁, m₁⟩ := second x.2 y.2 v k z
    obtain ⟨_, _, k, z, l₂, m₂⟩ := first x.1 y.1 u k z
    rw [abs_le] at m₁ m₂
    exact ⟨_, _, k, z, by rw [tot_add]; linarith, by rw [tot_add, tot_add, abs_le]; constructor <;> linarith⟩

theorem Near.unique : Near T Z S s η X → Near T Z S s' η' X → |tot s δ - tot s' δ| ≤ a * (1 + 4 * T.cost 1) * (η + η') := by
  rintro ⟨t, h, x, y, l⟩ ⟨t', h', x', y', l'⟩
  have o : T.mass (T.cone 0 X) = 0 := T.kills_zero.1 (by simpa using T.kills_cone (D := 0) ⟨zero_mem _, le_rfl⟩ X)
  have ap := test.nonneg; have cp := (cost_cut_constant_pos (T := T) le_rfl).le
  obtain ⟨N, I, e, ⟨n, z⟩, small, -⟩ := h.gather sw test x y ((T.ext_zero o).2 rfl) ((T.ext_zero o).2 rfl) ((thick_liesOn Z).zero o)
  obtain ⟨N', e, -, k⟩ := T.rotate e
  have key {s u} (h : Made T.Ext s u X) (x : ∀ N ∈ s, T.LiesOn Z N) (y : ∀ N ∈ u, T.LiesOn S N) :
      |δ N' + tot s δ| ≤ a * (T.cost 1 * tot t T.mass + (1 + 2 * T.cost 1) * tot u T.mass) := by
    obtain ⟨M, J, e, z, l, m⟩ := h.gather sw test x y e ((T.ext_zero o).2 rfl) ⟨n, (k _).2 z⟩
    have := test.le z
    grw [mass_first e, l, small, o] at this
    rw [abs_le] at *; constructor <;> linarith
  have p := key h x y; have q := key h' x' y'
  have := mul_nonneg (mul_nonneg ap cp) (tot_nonneg (s := t') T.mass_nonneg)
  grw [← l, ← l']
  rw [abs_le] at *; constructor <;> linarith

end

variable {I : Type} (l : Ultrafilter I) (m : I → ℝ) {X Y W : I → T.Ob} {s s' : I → Multiset T.Ob} {b : I → ℝ} {v v' c : ℝ}

variable (T Z S) in
def Tends (X : I → T.Ob) (s : I → Multiset T.Ob) : Prop := ∃ η, Tendsto η l (𝓝 0) ∧ ∀ᶠ i in l, Near T Z S (s i) (η i * m i) (X i)

def HasMean (s : I → Multiset T.Ob) (δ : T.Ob → ℝ) (v : ℝ) : Prop := Tendsto (fun i => tot (s i) δ / m i) l (𝓝 v)

variable {l m}

theorem Tends.ext (e : ∀ᶠ i in l, T.Ext (X i) (Y i) (W i)) : Tends T Z S l m X s → Tends T Z S l m W s' → Tends T Z S l m Y (s + s')
  | ⟨_, x, a⟩, ⟨_, y, b⟩ => ⟨_, add_zero (0 : ℝ) ▸ x.add y, by filter_upwards [e, a, b] with i e a b using add_mul _ _ (m i) ▸ a.ext e b⟩

theorem HasMean.add (h : HasMean l m s δ v) (k : HasMean l m s' δ v') : HasMean l m (s + s') δ (v + v') := by
  simpa [HasMean, add_div] using Tendsto.add h k

variable (pos : ∀ i, 0 < m i)
include sw test pos

theorem Tends.dist_le (h : Tends T Z S l m X s) (k : Tends T Z S l m Y s') (x : HasMean l m s δ v) (y : HasMean l m s' δ v') (lim : Tendsto b l (𝓝 c))
    (e : ∀ᶠ i in l, ∀ s η, Near T Z S s η (X i) → Near T Z S s (η + b i * m i) (Y i)) : |v - v'| ≤ a * (1 + 4 * T.cost 1) * c := by
  obtain ⟨⟨η, p, h⟩, η', q, k⟩ := And.intro h k
  refine (le_of_tendsto_of_tendsto (Tendsto.sub x y).abs (((p.add lim).add q).const_mul (a * (1 + 4 * T.cost 1))) ?_).trans_eq (by simp)
  filter_upwards [h, k, e] with i h k e
  rw [← sub_div, abs_div, abs_of_pos (pos i), div_le_iff₀ (pos i)]
  exact ((e _ _ h).unique sw test k).trans_eq (by ring)

theorem Tends.hasMean (h : Tends T Z S l m X s) (k : Tends T Z S l m X s') (x : HasMean l m s δ v) : HasMean l m s' δ v := by
  obtain ⟨⟨η, p, h⟩, η', q, k⟩ := And.intro h k
  refine Tendsto.congr_dist x (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (by simpa using (p.add q).const_mul (a * (1 + 4 * T.cost 1))))
  filter_upwards [h, k] with i h k
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (pos i), div_le_iff₀ (pos i)]
  exact (h.unique sw test k).trans_eq (by ring)

theorem Tends.exists_mean (h : Tends T Z S l m X s) (e : ∀ᶠ i in l, T.LiesOn S (X i) ∧ T.mass (X i) ≤ c * m i) : ∃ v, HasMean l m s δ v ∧
    |v| ≤ a * (1 + 4 * T.cost 1) * (1 + c) := by
  obtain ⟨η, p, h⟩ := h
  have := test.nonneg; have := cost_cut_constant_pos (T := T) le_rfl
  refine (isCompact_Icc.ultrafilter_le_nhds' (l.map fun i => tot (s i) δ / m i) (mem_map.2 ?_)).imp fun v k => ⟨k.2, abs_le.2 k.1⟩
  filter_upwards [h, e, p.eventually_le_const one_pos] with i h e p
  have := pos i
  refine abs_le.1 ?_
  grw [abs_div, abs_of_pos (pos i), div_le_iff₀ (pos i), ← sub_zero (tot _ _), ← tot_zero (f := δ), h.unique sw test (near_bad e.1), e.2, p]; linarith

end FormsAsCovers.Summit.Fibres.Finer
