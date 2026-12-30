import Gln.GaussianModel.RationalPoints.SharpPoints.TermwiseAction

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Limit
variable {β : Type*} {l : Filter β}

def slow (l : Filter β) : Filter (ℕ → β) :=
  countableGenerate ((fun p : β → ℕ → Prop => {m | ∀ᶠ n in hyperfilter ℕ, p (m n) n}) '' {p | ∀ᶠ b in l, ∀ᶠ n in hyperfilter ℕ, p b n})

instance : CountableInterFilter (slow l) := by unfold slow; infer_instance

theorem eventually_slow {p : β → ℕ → Prop} (h : ∀ᶠ b in l, ∀ᶠ n in hyperfilter ℕ, p b n) : ∀ᶠ m in slow l, ∀ᶠ n in hyperfilter ℕ, p (m n) n :=
  CountableGenerateSets.basic ⟨p, h, rfl⟩

theorem exists_diagonal [l.NeBot] {J : Type*} [Countable J] {p : J → β → ℕ → Prop} (h : ∀ j, ∀ᶠ b in l, ∀ᶠ n in hyperfilter ℕ, p j b n) :
    ∃ m : ℕ → β, ∀ j, ∀ᶠ n in hyperfilter ℕ, p j (m n) n := by
  classical
  obtain ⟨f, inj⟩ := exists_injective_nat J
  have fin (i : ℕ) : {j | f j ≤ i}.Finite := (Set.finite_Iic i).preimage inj.injOn
  choose b q using fun i => ((fin i).eventually_all.2 fun j _ => h j).exists
  refine ⟨fun n => b (Nat.findGreatest (fun i => ∀ j, f j ≤ i → p j (b i) n) n), fun j => ?_⟩
  filter_upwards [(fin _).eventually_all.2 (q (f j)), Nat.hyperfilter_le_atTop (eventually_ge_atTop (f j))] with n k le
  exact Nat.findGreatest_spec (P := fun i => ∀ j, f j ≤ i → p j (b i) n) le k j (Nat.le_findGreatest le k)

instance [l.NeBot] : (slow l).NeBot := forall_mem_nonempty_iff_neBot.1 fun s h => by
  obtain ⟨S, g, c, sub⟩ := mem_countableGenerate_iff.1 h
  have := c.to_subtype
  choose p h e using fun t : S => g t.2
  exact (exists_diagonal h).imp fun m k => sub fun t o => (e ⟨t, o⟩).le (k _)

variable {L L' : Lin} [World L] [World L'] {ι : Type} [Finite ι] {Λ : Power L L'} {X : ℕ → L.Sub ι} {Y : L'.Sub ι} {a C ε : ℝ}

def NearHeight (ε C : ℝ) (Y : L.Sub ι) : Prop := ∃ V, Bdl V ∧ dist V Y ≤ ε ∧ ht V ≤ C

theorem ht_le_iff_near (t : Λ.To X Y) : Bdl Y ∧ ht Y ≤ C ↔ ∀ i : ℕ, ∀ᶠ n in hyperfilter ℕ, NearHeight (1 / (i + 1)) (C + 1 / (i + 1)) (X n) := by
  simp only [Λ.ht_le_iff t, div_one]
  refine ⟨fun h i => h _ (by positivity), fun h ε p => ?_⟩
  obtain ⟨i, l⟩ := exists_nat_one_div_lt p
  exact (h i).mono fun n ⟨V, v, d, k⟩ => ⟨V, v, by linarith, by linarith⟩

def LimitHeightLowerBound (l : Filter β) (Y : β → L.Sub ι) (a : ℝ) : Prop := ∀ C < a, ∃ ε > 0, ∀ᶠ b in l, ¬NearHeight ε C (Y b)

theorem firm_const_height (Y : L.Sub ι) : LimitHeightLowerBound l (fun _ => Y) (ht Y) := fun C lt => by
  obtain ⟨ε, p, h⟩ : ∃ ε > 0, ¬NearHeight ε C Y := by
    by_contra! h
    exact lt.not_ge (bdl_and_height_le_of_approximation fun ε p => (h ε p).imp fun V v => ⟨v.1, v.2.1, by linarith [v.2.2]⟩).2
  exact ⟨ε, p, .of_forall fun _ => h⟩

theorem LimitHeightLowerBound.mono {Y : β → L.Sub ι} (h : LimitHeightLowerBound l Y a) (le : C ≤ a) : LimitHeightLowerBound l Y C := fun _ lt => h _ (lt.trans_le le)

theorem firm_of_tendsto_height_of_stable {Y : β → L.Sub ι} {r : ℝ} (t : Tendsto (fun b => ht (Y b)) l (𝓝 a)) (p : 0 < r) (h : ∀ ε > 0, ∀ᶠ b in l, Stable r ε (Y b)) :
    LimitHeightLowerBound l Y a := fun C lt => by
  have e : 0 < (a - C) / 3 := by linarith
  refine ⟨_, div_pos e p, ?_⟩
  filter_upwards [h _ e, t.eventually_const_lt (sub_lt_self a e)] with b s k ⟨V, v, d, le⟩
  linarith [s V v, (le_div_iff₀' p).1 d]

theorem LimitHeightLowerBound.le_ht (h : LimitHeightLowerBound (hyperfilter ℕ) X a) (t : Λ.To X Y) (b : Bdl Y) : a ≤ ht Y := le_of_not_gt fun lt => by
  obtain ⟨C, l, l'⟩ := exists_between lt
  obtain ⟨ε, p, h⟩ := h C l'
  obtain ⟨n, h, V, v, d, k⟩ := (h.and ((Λ.ht_le_iff t).1 ⟨b, le_rfl⟩ _ (lt_min p (sub_pos.2 l)))).exists
  exact h ⟨V, v, d.trans (min_le_left ..), by linarith [min_le_right ε (C - ht Y), div_one (ht V)]⟩

theorem LimitHeightLowerBound.slow {X : β → ℕ → L.Sub ι} {Y : β → L'.Sub ι} (h : LimitHeightLowerBound l Y a) (t : ∀ b, Λ.To (X b) (Y b)) :
    ∀ᶠ m in slow l, LimitHeightLowerBound (hyperfilter ℕ) (fun n => X (m n) n) a := by
  have (q : {q : ℚ // q < a}) : ∃ ε > 0, ∀ᶠ b in l, ∀ᶠ n in hyperfilter ℕ, ¬NearHeight ε q.1 (X b n) :=
    (h _ q.2).imp fun ε h => h.imp_right fun h => h.mono fun b h => Ultrafilter.eventually_not.2 fun k => by
      obtain ⟨V, k⟩ := k.choice
      obtain ⟨W, s, w, le⟩ := Λ.exists_lim_of_ht (k.mono fun _ k => ⟨k.1, k.2.2⟩)
      exact h ⟨W, w, le_of_tendsto (s.tendsto_dist (t b)) (k.mono fun _ k => k.2.1), le⟩
  choose ε p k using this
  filter_upwards [eventually_countable_forall.2 fun q => eventually_slow (k q)] with m k C lt
  obtain ⟨q, l, l'⟩ := exists_rat_btwn lt
  exact ⟨_, p ⟨q, l'⟩, (k ⟨q, l'⟩).mono fun n k ⟨V, v, d, le⟩ => k ⟨V, v, d, le.trans l.le⟩⟩

end GaussianFoundations.Points
