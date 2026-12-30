import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.Ultraproduct

noncomputable section

open Filter Topology ValuedModule MetricLattice

namespace FontaineMazurTheory.System.Ultraproduct

variable {Λ : DepthSpace} {J : Type 1} {ι κ : Type} [Fintype ι] [Fintype κ] {U : Ultrafilter J}
  {M : J → System Λ} {A A' : ∀ j, (M j).Sub ι} {B : ∀ j, (M j).Sub κ}

variable (U) in
def limDeg (δ : ι → Λ) (A : ∀ j, (M j).Sub ι) : ℝ := limUnder U fun j => (M j).deg δ (A j)

variable (U) in
structure Bounded (A : ∀ j, (M j).Sub ι) : Prop where
  finDeg : ∀ᶠ j in U, (M j).FinDeg (A j)
  tendsto : ∀ δ, Tendsto (fun j => (M j).deg δ (A j)) U (𝓝 (limDeg U δ A))

namespace Bounded

theorem of_le {δ c} (h : ∀ᶠ j in U, (M j).FinDeg (A j) ∧ c ≤ (M j).deg δ (A j)) : Bounded U A := by
  refine ⟨h.mono fun _ => And.left, fun γ => ?_⟩
  obtain ⟨K, pos, hK⟩ := exists_lipschitz_vol δ γ
  obtain ⟨K', pos', hK'⟩ := exists_deg_le γ
  refine Ultrafilter.tendsto_limUnder_of_norm_le _ (M := |c - K * Fintype.card ι| ⊔ |K' * Fintype.card ι|) ?_
  filter_upwards [h] with j ⟨fin, le⟩
  have near := le_of_abs_le (hK fin .bot)
  rw [dist_comm, dist_of_le bot_le, deg_bot, deg_bot, val_bot_sub] at near
  have := val_le_card (A j)
  exact abs_le_max_abs_abs (by nlinarith) ((hK' fin).trans (by gcongr))

theorem of_tendsto (δ) {u : J → ℝ} {a} (hu : Tendsto u U (𝓝 a))
    (h : ∀ᶠ j in U, (M j).FinDeg (A j) ∧ u j ≤ (M j).deg δ (A j)) : Bounded U A :=
  of_le ((h.and (hu.eventually_const_le (sub_one_lt a))).mono fun _ h => ⟨h.1.1, h.2.trans h.1.2⟩)

theorem bot : Bounded U fun j => (⊥ : (M j).Sub ι) := of_le (δ := 0) (c := 0) (by simp)

theorem nonpos (h : Bounded U A) : limDeg U 0 A ≤ 0 :=
  le_of_tendsto (h.tendsto 0) (h.finDeg.mono fun _ => deg_nonpos)

theorem mapSup (hA : Bounded U A) (t : Matrix κ ι ℚ) (hB : Bounded U B) : Bounded U fun j => (A j).mapSup t (B j) := by
  refine of_tendsto 0 ((hA.tendsto 0).add (hB.tendsto 0)) ?_
  filter_upwards [hA.finDeg, hB.finDeg] with j a b
  have := (M j).deg_add_le (t := t) (δ := 0) (γ := 0) (fun _ _ _ => le_rfl) a b
  exact ⟨a.mapSup t b, by linarith [deg_nonpos (a.infComap t b)]⟩

theorem infComap (hA : Bounded U A) (t : Matrix κ ι ℚ) (hB : Bounded U B) :
    Bounded U fun j => (A j).infComap t (B j) := by
  refine of_tendsto 0 ((hA.tendsto 0).add (hB.tendsto 0)) ?_
  filter_upwards [hA.finDeg, hB.finDeg] with j a b
  have := (M j).deg_add_le (t := t) (δ := 0) (γ := 0) (fun _ _ _ => le_rfl) a b
  exact ⟨a.infComap t b, by linarith [deg_nonpos (a.mapSup t b)]⟩

theorem sup (h : Bounded U A) (h' : Bounded U A') : Bounded U fun j => A j ⊔ A' j := by
  classical simpa using h.mapSup 1 h'

theorem inf (h : Bounded U A) (h' : Bounded U A') : Bounded U fun j => A j ⊓ A' j := by
  classical simpa using h.infComap 1 h'

theorem act (h : Bounded U A) (m) : Bounded U fun j => ((M j).act m).app (A j) :=
  of_tendsto 0 (h.tendsto 0) (h.finDeg.mono fun j h => ⟨h.act m, ((M j).deg_act m 0 h).ge⟩)

theorem limDeg_act (h : Bounded U A) (m δ) : limDeg U δ (fun j => ((M j).act m).app (A j)) = limDeg U δ A :=
  tendsto_nhds_unique_of_eventuallyEq ((h.act m).tendsto δ) (h.tendsto δ) (h.finDeg.mono fun j => (M j).deg_act m δ)

theorem left (h : Bounded U A) : Bounded U fun j => (M j).left κ (A j) :=
  of_tendsto (prodTwist 0 0) ((h.tendsto 0).const_mul (Fintype.card κ : ℝ))
    (h.finDeg.mono fun j h => ⟨h.left, by rw [deg_left _ _ h]; simp⟩)

theorem right (h : Bounded U A) : Bounded U fun j => (M j).right κ (A j) :=
  of_tendsto (prodTwist 0 0) ((h.tendsto 0).const_mul (Fintype.card κ : ℝ))
    (h.finDeg.mono fun j h => ⟨h.right, by rw [deg_right _ _ h]; simp⟩)

theorem add_le {t : Matrix κ ι ℚ} {δ γ} (ht : RespectsTwists t δ γ) (hA : Bounded U A) (hB : Bounded U B) :
    limDeg U δ A + limDeg U γ B ≤
      limDeg U δ (fun j => (A j).infComap t (B j)) + limDeg U γ fun j => (A j).mapSup t (B j) :=
  le_of_tendsto_of_tendsto ((hA.tendsto δ).add (hB.tendsto γ))
    (((hA.infComap t hB).tendsto δ).add ((hA.mapSup t hB).tendsto γ))
    ((hA.finDeg.and hB.finDeg).mono fun j h => (M j).deg_add_le ht h.1 h.2)

theorem supermodular (δ) (h : Bounded U A) (h' : Bounded U A') :
    limDeg U δ A + limDeg U δ A' ≤ limDeg U δ (fun j => A j ⊓ A' j) + limDeg U δ fun j => A j ⊔ A' j :=
  le_of_tendsto_of_tendsto ((h.tendsto δ).add (h'.tendsto δ)) (((h.inf h').tendsto δ).add ((h.sup h').tendsto δ))
    ((h.finDeg.and h'.finDeg).mono fun _ h => deg_supermodular δ h.1 h.2)

end Bounded

variable (P : Ultraproduct U M) {S : P.W.Sub ι}

theorem limDeg_sub_eq (δ) (h : Bounded U A) (h' : Bounded U A') (eq : P.lim A = P.lim A') :
    limDeg U δ A - limDeg U 0 A = limDeg U δ A' - limDeg U 0 A' := by
  obtain ⟨K, -, hK⟩ := exists_lipschitz_vol δ 0
  have := le_of_tendsto_of_tendsto (((h.tendsto δ).sub (h.tendsto 0)).sub ((h'.tendsto δ).sub (h'.tendsto 0))).abs
    ((P.lim_eq_lim.1 eq).const_mul K) ((h.finDeg.and h'.finDeg).mono fun _ h => hK h.1 h.2)
  rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at this

theorem exists_of_approx {a : ℝ} (h : ∀ ε > 0, ∃ A, Bounded U A ∧ dist (P.lim A) S < ε ∧ a - ε < limDeg U 0 A) :
    ∃ A, Bounded U A ∧ P.lim A = S ∧ a ≤ limDeg U 0 A := by
  obtain ⟨B, rfl⟩ := P.lim_surjective S
  obtain ⟨A, hA⟩ := P.exists_diagonal (R := fun ε j X => dist X (B j) ≤ ε ∧ (M j).FinDeg X ∧ a - ε ≤ (M j).deg 0 X)
    (fun le h => ⟨h.1.trans le, h.2.1, by linarith [h.2.2]⟩) fun ε pos => by
      obtain ⟨A, hA, near, lt⟩ := h ε pos
      filter_upwards [(P.tendsto_dist A B).eventually_le_const near, hA.finDeg, (hA.tendsto 0).eventually_const_le lt]
        with j h₁ h₂ h₃ using ⟨A j, h₁, h₂, h₃⟩
  have bounded : Bounded U A := .of_le ((hA 1 one_pos).mono fun _ => And.right)
  exact ⟨A, bounded, P.lim_eq_of_dist_le fun ε pos => (hA ε pos).mono fun _ => And.left,
    le_of_forall_sub_le fun ε pos => ge_of_tendsto (bounded.tendsto 0) ((hA ε pos).mono fun _ h => h.2.2)⟩

structure Rep (A : ∀ j, (M j).Sub ι) (S : P.W.Sub ι) : Prop where
  bounded : Bounded U A
  eq : P.lim A = (P.act (.rename IndexRelabelling.even)).app S

def best (S : P.W.Sub ι) : ∀ j, (M j).Sub ι :=
  Classical.epsilon fun A => P.Rep A S ∧ ∀ B, P.Rep B S → limDeg U 0 B ≤ limDeg U 0 A

def deg (δ : ι → Λ) (S : P.W.Sub ι) : ℝ := limDeg U δ (P.best S)

theorem rep_even (h : Bounded U A) : P.Rep (fun j => (M j).even (A j)) (P.lim A) := ⟨h.act _, P.lim_act ..⟩

theorem rep_bot : P.Rep (fun _ => ⊥) (⊥ : P.W.Sub ι) := ⟨.bot, by simp [lim_bot]⟩

theorem exists_undo (m : Move) (S : P.W.Sub ι) : ∃ m',
    (P.act m').app ((P.act (.rename IndexRelabelling.even)).app ((P.act m).app S)) = (P.act (.rename IndexRelabelling.even)).app S := by
  have laws := P.laws ι
  cases m with
  | perm g => exact ⟨(Move.perm g⁻¹).first, by rw [laws.first_even, laws.perm_perm, inv_mul_cancel, laws.perm_one]⟩
  | rename f =>
    have inj := (f.trans IndexRelabelling.even).injective
    have inj' : (Function.extend (f.trans IndexRelabelling.even) IndexRelabelling.even IndexRelabelling.odd).Injective := fun a b eq => by
      classical
      simp only [Function.extend_def] at eq
      split_ifs at eq with ha hb hb
      · rw [← Classical.choose_spec ha, IndexRelabelling.even.injective eq, Classical.choose_spec hb]
      · exact (Move.even_ne_odd _ _ eq).elim
      · exact (Move.even_ne_odd _ _ eq.symm).elim
      · exact IndexRelabelling.odd.injective eq
    refine ⟨.rename ⟨_, inj'⟩, ?_⟩
    rw [laws.rename_rename f, laws.rename_rename]
    exact congrArg (fun f => (P.act (.rename f)).app S) (Function.Embedding.ext (inj.extend_apply _ _))

variable {P} {T : P.W.Sub κ}

namespace Rep

theorem best_spec (h : P.Rep A S) : P.Rep (P.best S) S ∧ ∀ B, P.Rep B S → limDeg U 0 B ≤ P.deg 0 S := by
  refine Classical.epsilon_spec (p := fun A => P.Rep A S ∧ ∀ B, P.Rep B S → limDeg U 0 B ≤ limDeg U 0 A) ?_
  set s := limDeg U 0 '' {B | P.Rep B S}
  obtain ⟨D, bounded, eq, le⟩ := P.exists_of_approx (S := (P.act (.rename IndexRelabelling.even)).app S) (a := sSup s)
    fun ε pos => by
      obtain ⟨_, ⟨B, (hB : P.Rep B S), rfl⟩, lt⟩ := exists_lt_of_lt_csSup (s := s) ⟨_, A, h, rfl⟩ (sub_lt_self _ pos)
      exact ⟨B, hB.bounded, by simpa [hB.eq], lt⟩
  exact ⟨D, ⟨bounded, eq⟩, fun B hB =>
    (le_csSup (s := s) ⟨0, Set.forall_mem_image.2 fun _ h => (Rep.bounded h).nonpos⟩ ⟨B, hB, rfl⟩).trans le⟩

theorem best (h : P.Rep A S) : P.Rep (P.best S) S := h.best_spec.1

theorem deg_sub (h : P.Rep A S) (δ) : P.deg δ S - P.deg 0 S = limDeg U δ A - limDeg U 0 A :=
  P.limDeg_sub_eq δ h.best.bounded h.bounded (h.best.eq.trans h.eq.symm)

theorem le_deg (h : P.Rep A S) (δ) : limDeg U δ A ≤ P.deg δ S := by linarith [h.deg_sub δ, h.best_spec.2 A h]

theorem nonpos (h : P.Rep A S) : P.deg 0 S ≤ 0 := h.best.bounded.nonpos

theorem tendsto_val (h : P.Rep A S) : Tendsto (fun j => val (A j)) U (𝓝 (val S)) := by
  simpa [h.eq] using P.tendsto_val A

theorem mapSup (hA : P.Rep A S) (t : Matrix κ ι ℚ) (hB : P.Rep B T) :
    P.Rep (fun j => (A j).mapSup t (B j)) (S.mapSup t T) :=
  ⟨hA.bounded.mapSup t hB.bounded, by rw [lim_mapSup, hA.eq, hB.eq, Hom.app_mapSup]⟩

theorem infComap (hA : P.Rep A S) (t : Matrix κ ι ℚ) (hB : P.Rep B T) :
    P.Rep (fun j => (A j).infComap t (B j)) (S.infComap t T) :=
  ⟨hA.bounded.infComap t hB.bounded, by rw [lim_infComap, hA.eq, hB.eq, Hom.app_infComap]⟩

theorem act (h : P.Rep A S) (m : Move) : P.Rep (fun j => ((M j).act m.first).app (A j)) ((P.act m).app S) :=
  ⟨h.bounded.act _, by rw [lim_act, h.eq, (P.laws ι).first_even]⟩

theorem deg_act (h : P.Rep A S) (m δ) : P.deg δ ((P.act m).app S) = P.deg δ S := by
  refine le_antisymm ?_ ((h.best.bounded.limDeg_act _ δ).ge.trans ((h.best.act m).le_deg δ))
  obtain ⟨m', undo⟩ := P.exists_undo m S
  have h' := (h.act m).best
  exact (h'.bounded.limDeg_act m' δ).ge.trans (le_deg ⟨h'.bounded.act m', by rw [lim_act, h'.eq, undo]⟩ δ)

theorem exists_nested {S' : P.W.Sub ι} (δ) (h' : P.Rep A' S') (h : P.Rep A S) (le : S' ≤ S) :
    ∃ B' B, P.Rep B' S' ∧ P.Rep B S ∧ B' ≤ B ∧ limDeg U δ B' = P.deg δ S' ∧ limDeg U δ B = P.deg δ S := by
  classical
  have inf := h'.best.infComap 1 h.best
  have sup := h'.best.mapSup 1 h.best
  simp only [Sub.infComap_one, Sub.mapSup_one, inf_of_le_left le, sup_of_le_right le] at inf sup
  have : P.deg δ S' + P.deg δ S ≤ _ := h'.best.bounded.supermodular δ h.best.bounded
  refine ⟨_, _, inf, sup, fun _ => inf_le_sup, ?_, ?_⟩ <;> linarith [inf.le_deg δ, sup.le_deg δ]

end Rep

variable (P)

theorem exists_gap (h : Bounded U A) : ∃ g ≥ 0, ∀ δ, limDeg U δ A = P.deg δ (P.lim A) - g := by
  have le := (P.rep_even h).le_deg 0
  have eq := (P.rep_even h).deg_sub
  simp only [h.limDeg_act] at le eq
  exact ⟨_, sub_nonneg.2 le, fun δ => by linarith [eq δ]⟩

theorem deg_bot (δ : ι → Λ) : P.deg δ ⊥ = 0 := by
  have zero (δ : ι → Λ) : limDeg U δ (fun j => (⊥ : (M j).Sub ι)) = 0 := Tendsto.limUnder_eq (by simp)
  have h := P.rep_bot (ι := ι)
  linarith [h.deg_sub δ, h.le_deg 0, h.nonpos, zero δ, zero 0]

@[reducible] def system (top : Bounded U fun j => (⊤ : (M j).Sub Unit)) : System Λ where
  toRankModule := P.W
  FinDeg S := ∃ A, P.Rep A S
  deg := P.deg
  act := P.act
  laws := P.laws
  finDeg_closed := ⟨fun _ _ => ⟨_, P.rep_bot⟩, fun ⟨_, hA⟩ t _ ⟨_, hB⟩ => ⟨_, hA.mapSup t hB⟩,
    fun ⟨_, hA⟩ t _ ⟨_, hB⟩ => ⟨_, hA.infComap t hB⟩⟩
  finDeg_top := ⟨_, top, by simp [lim_top]⟩
  finDeg_act := fun m _ ⟨_, h⟩ => ⟨_, h.act m⟩
  deg_act := fun m δ _ ⟨_, h⟩ => h.deg_act m δ
  deg_bot := P.deg_bot
  deg_add_const := fun δ c _ ⟨_, h⟩ => tendsto_nhds_unique_of_eventuallyEq (h.best.bounded.tendsto _)
    ((h.best.bounded.tendsto δ).add (h.best.tendsto_val.const_mul (size c)))
    (h.best.bounded.finDeg.mono fun j => (M j).deg_add_const δ c)
  deg_add_le := fun ht _ _ ⟨_, hA⟩ ⟨_, hB⟩ => (hA.best.bounded.add_le ht hB.best.bounded).trans
    (add_le_add ((hA.best.infComap _ hB.best).le_deg _) ((hA.best.mapSup _ hB.best).le_deg _))
  deg_unit_nonpos := fun ⟨_, h⟩ => h.nonpos

theorem isComplete (top) : (P.system top).IsComplete := fun ι _ c => isClosed_of_closure_subset fun S mem => by
  obtain ⟨A, bounded, eq, le⟩ := P.exists_of_approx (S := (P.act (.rename IndexRelabelling.even)).app S) (a := c)
    fun ε pos => by
      obtain ⟨T, ⟨⟨_, h⟩, le⟩, near⟩ := Metric.mem_closure_iff.1 mem ε pos
      refine ⟨_, h.best.bounded, ?_, (sub_lt_self c pos).trans_le le⟩
      rwa [h.best.eq, (Hom.isometry_app _).dist_eq, dist_comm]
  exact ⟨⟨A, bounded, eq⟩, le.trans (Rep.le_deg ⟨bounded, eq⟩ 0)⟩

end FontaineMazurTheory.System.Ultraproduct
