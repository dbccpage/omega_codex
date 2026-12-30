import Gln.GaussianModel.QuaternionForms.Position.RichConfiguration.MontelAndReadings

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory
open ConfigurationRing (var)
set_option linter.unusedSectionVars false

variable {F D R ι κ : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R]
  {d : Const F →ᵣ R} {S : Scaling F D} (Δ : Disc S) {p : Pt R} {x y w : Point d}

structure Ground where
  ι : Type
  [countable : Countable ι]
  [nonempty : Nonempty ι]
  pt : Pt (ConfigurationRing F ι)
  good (i) : Good pt (var F i)
  near {R : Type} [NRing R] {d : Const F →ᵣ R} {p} {m : ι → Point d} {x} : conf p m = pt → Good p x → ∀ (s : Finset (InnerReading D × Bool)) (M : ℝ), ∀ ε > 0,
    ∃ i, |lev p x - lev p (m i)| < ε ∧ ∀ w, Good p w → |lev p w| ≤ M → ∀ k ∈ s, |read Δ k p x w - read Δ k p (m i) w| < ε

attribute [instance] Ground.countable Ground.nonempty

def Near (t : Finset (InnerReading D × Bool) × ℕ) (p : Pt R) (x y w : Point d) : Prop :=
  |lev p x - lev p y| < 1 / (t.2 + 1) ∧ ∀ k ∈ t.1, |read Δ k p x w - read Δ k p y w| < 1 / (t.2 + 1)

theorem near_comm {t} : Near Δ t p x y w ↔ Near Δ t p y x w := by simp only [Near, abs_sub_comm]
theorem near_configuration_var_iff {t} (x : ι → Point d) (i j k) : Near Δ t (conf p x) (var F i) (var F j) (var F k) ↔ Near Δ t p (x i) (x j) (x k) := by simp [Near]

theorem exists_ground [Countable κ] [ne : Nonempty κ] (q : Pt (ConfigurationRing F κ)) (g : ∀ k, Good q (var F k)) :
    ∃ (Γ : Ground Δ) (f : κ → Γ.ι), (conf Γ.pt fun k => var F (f k)) = q := by
  classical
  let T := Finset (InnerReading D × Bool) × ℕ
  let ι := κ ⊕ T × ℕ × Option ℕ
  let M (t : T) := t.2 + |lev q (var F ne.some)|
  let B := {r : Pt (ConfigurationRing F ι) | (conf r fun k => var F (.inl k)) = q} ∩ ⋂ z, {r | Good r (var F (.inr z)) ∧ |lev r (var F (.inr z))| ≤ M z.1}
  have closed : IsClosed B := (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun z => by
    simpa using isClosed_lev (var F (.inr z : ι)) (isCompact_closedBall 0 (M z.1)))
  let Z (A : Set (T × ℕ)) := {r ∈ B | ∀ t i j, (t, i) ∈ A → (t, j) ∈ A → i ≠ j →
    ¬Near Δ t r (var F (.inr (t, i, none))) (var F (.inr (t, j, none))) (var F (.inr (t, i, some j)))}
  have cz (A) : IsClosed (Z A) := by
    refine isClosed_iff_frequently.2 fun r f => ?_
    have b := isClosed_iff_frequently.1 closed r (f.mono fun _ => And.left)
    have g (z) := (mem_iInter.1 b.2 z).1
    refine ⟨b, fun t i j u v ne n => f ?_⟩
    filter_upwards [((g _).continuousAt.sub (g _).continuousAt).abs.eventually_lt_const n.1, t.1.eventually_all.2 fun k m =>
      ((continuousAt_read Δ k (g _) (g _)).sub (continuousAt_read Δ k (g _) (g _))).abs.eventually_lt_const (n.2 k m)] with r a b z
    exact z.2 t i j u v ne ⟨a, b⟩
  obtain ⟨A, -, ⟨r, ⟨e, b⟩, sep⟩, max⟩ := zorn_subset_nonempty {A | (Z A).Nonempty} (fun c s chain ne => by
    have := ne.to_subtype
    have anti {A A'} (l : A ⊆ A') : Z A' ⊆ Z A := fun r m => ⟨m.1, fun t i j u v => m.2 t i j (l u) (l v)⟩
    obtain ⟨r, m⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun A : c => Z A)
      (fun a b => let ⟨A, m, u, v⟩ := chain.directedOn _ a.2 _ b.2; ⟨⟨A, m⟩, anti u, anti v⟩) (fun A => s A.2) (fun _ => (cz _).isCompact) fun _ => cz _
    refine ⟨⋃₀ c, ⟨r, (mem_iInter.1 m this.some).1, fun t i j ⟨_, a, u⟩ ⟨_, b, v⟩ => ?_⟩, fun _ => subset_sUnion_of_mem⟩
    obtain ⟨A, n, a, b⟩ := chain.directedOn _ a _ b
    exact (mem_iInter.1 m ⟨A, n⟩).2 t i j (a u) (b v)) ∅
    ⟨conf q (Sum.elim (var F) fun _ => var F ne.some), ⟨(configuration_configuration_var ..).trans (conf_var q), mem_iInter.2 fun z => by simp [g, M]⟩, by simp⟩
  have b := mem_iInter.1 b
  refine ⟨⟨ι, r, Sum.rec (fun k => (good_configuration_var_iff (fun k => var F (.inl k : ι)) k).1 (Eq.symm e ▸ g k)) fun z => (b z).1, fun {R _ d p m x} c f s L ε pos => ?_⟩, Sum.inl, e⟩
  obtain ⟨n, small, big⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const pos).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (L ⊔ |lev p x|))).exists
  let t : T := (s, n)
  have big : L ≤ M t ∧ |lev p x| ≤ M t := sup_le_iff.1 (big.trans (by simp [M, t]))
  suffices ∃ j, ∀ w, Good p w → |lev p w| ≤ M t → Near Δ t p x (m (.inr (t, j, none))) w from
    let ⟨j, h⟩ := this; ⟨_, (h x f big.2).1.trans small, fun w g l k m => ((h w g (l.trans big.1)).2 k m).trans small⟩
  by_contra! far
  choose w gw lw far using far
  obtain ⟨i, new⟩ : ∃ i, (t, i) ∉ A := by
    by_contra! all
    let y (i) : {x // Good r x} := ⟨var F (.inr (t, i, none)), (b _).1⟩
    have := (tendsto_map (f := y) (x := ((hyperfilter ℕ).map id).1)).prodMap tendsto_map |>.eventually <| s.eventually_all.2 fun k _ =>
      tame_read Δ k r (((hyperfilter ℕ).map id).map y) (1 / (n + 1)) (by positivity)
    obtain ⟨i, j, ne, u, v⟩ := exists_pair (y := id) ((exists_small (f := fun i => lev r (y i).1) (M := M t) (fun i => (b (t, i, none)).2) _ (ε := 1 / (n + 1)) (by positivity)).and this)
    exact sep t i j (all i) (all j) ne ⟨u, fun k m => v k m ⟨_, (b _).1⟩⟩
  let m' (z : T × ℕ × Option ℕ) := if (z.1, z.2.1) = (t, i) then z.2.2.elim x w else if (z.1, z.2.2) = (t, some i) then w z.2.1 else m (.inr z)
  subst c
  refine new (max (y := insert (t, i) A) ⟨conf p (Sum.elim (fun k => m (.inl k)) m'), ⟨(configuration_configuration_var ..).trans ((configuration_configuration_var m Sum.inl).symm.trans e), mem_iInter.2 fun z => ?_⟩,
    fun t' j k u v ne => ?_⟩ (subset_insert ..) (mem_insert ..))
  · have := b z
    simp only [mem_ofPred_eq, good_configuration_var_iff, lev_configuration_var, Sum.elim_inr, m'] at this ⊢
    split_ifs with h h
    · rw [(Prod.mk.inj h).1]; cases z.2.2; exacts [⟨f, big.2⟩, ⟨gw _, lw _⟩]
    · rw [(Prod.mk.inj h).1]; exact ⟨gw _, lw _⟩
    · exact this
  have := sep t' j k
  simp only [near_configuration_var_iff, Sum.elim_inr, m'] at this ⊢
  clear_value t
  rcases u with u | u <;> rcases v with v | v
  · exact (ne ((Prod.mk.inj (u.trans v.symm)).2)).elim
  · cases u; simpa [ne.symm] using far k
  · cases v; simpa [ne, near_comm Δ (y := x)] using far j
  · have a := ne_of_mem_of_not_mem u new
    have b := ne_of_mem_of_not_mem v new
    simp only [ne_eq, Prod.mk.injEq] at a b
    simpa [a, b] using this u v ne

end QuaternionForms.Position
