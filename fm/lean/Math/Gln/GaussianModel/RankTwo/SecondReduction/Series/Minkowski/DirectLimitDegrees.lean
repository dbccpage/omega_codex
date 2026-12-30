import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.InfiniteProduct

noncomputable section
namespace RankTwoForms.Integers.Minkowski.Piece
open GaussianFoundations GaussianFoundations.Limit Filter Topology Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {F G : Finset Site} {E : Piece L}
  {Y Y' Z : E.Direct.Sub ι} {D : ι → L.Div} {w a m C : ℝ}

private theorem exists_value (Y : E.Direct.Sub ι) (p : L.Sub ι → Prop) (f : Finset Site → L.Sub ι → ℝ)
    (e : ∀ {F G X}, F ⊆ G → On (dom F) X → p X → f G (X ⊓ (E.hi (G \ F)).pow ι) = rk (E.hi (G \ F)) * f F X) :
    ∃ v, ∀ {F X}, E.At F X Y → p X → v = f F X / rk (E.hi F) := by
  by_cases n : ∃ F X, E.At F X Y ∧ p X
  swap; exact ⟨0, fun h x => (n ⟨_, _, h, x⟩).elim⟩
  obtain ⟨G, Z, k, z⟩ := n
  have key {F G X} (l : F ⊆ G) (h : E.At F X Y) (x : p X) : f F X / rk (E.hi F) = f G (X ⊓ (E.hi (G \ F)).pow ι) / rk (E.hi G) := by
    rw [e l h.mem x, E.rk_sdiff l, mul_comm, mul_div_mul_right _ _ (E.rk_pos _).ne']
  refine ⟨f G Z / rk (E.hi G), fun {F X} h x => ?_⟩
  rw [key (G := F ∪ G) (by simp) k z, ((k.up (G := F ∪ G) (by simp)).eq_iff (h.up (by simp))).2 rfl, ← key (by simp) h x]

private theorem exists_height (Y : E.Direct.Sub ι) : ∃ v, ∀ {F X}, E.At F X Y → Bdl X → v = (ht X - F.card * E.x * rk X) / rk (E.hi F) :=
  exists_value Y _ (fun F X => ht X - F.card * E.x * rk X) fun {F G _} l x b => by
    have s := (E.hi_spec (G \ F)).2
    rw [ht_inf_pow b s.bdl (E.indep_hi x), rk_inf_pow (E.indep_hi x), s.ht_eq, Finset.cast_card_sdiff l]; ring

private theorem exists_volume (D : ι → L.Div) (Y : E.Direct.Sub ι) : ∃ v, ∀ {F X}, E.At F X Y → True → v = vol D X / rk (E.hi F) :=
  exists_value Y _ (fun _ => vol D) fun {F G X} _ x _ => by
    have := continuous_vol D; have b := (E.hi_spec (G \ F)).2.bdl
    refine Set.EqOn.closure (f := fun X => vol D (X ⊓ _)) (g := fun X => _ * vol D X) (fun X x => ?_) (by fun_prop) (by fun_prop) (mem_closure_on (uncountable_dom F) x)
    have i := E.indep_hi (G := G) x.2
    have := (twisted_slopes_add_pow_of_indep D ⟨Bdl.bot, x.1, bot_le⟩ ⟨Bdl.bot, b, bot_le⟩).degree_eq
    simp [deg, ht_inf_pow x.1 b i, vol_bot, rk_bot] at this ⊢; linarith

def height (Y : E.Direct.Sub ι) : ℝ := (exists_height Y).choose
def volume (D : ι → L.Div) (Y : E.Direct.Sub ι) : ℝ := (exists_volume D Y).choose

theorem At.height_eq (h : E.At F X Y) (b : Bdl X) : height Y = (ht X - F.card * E.x * rk X) / rk (E.hi F) := (exists_height Y).choose_spec h b
theorem At.volume_eq (h : E.At F X Y) (D : ι → L.Div) : volume D Y = vol D X / rk (E.hi F) := (exists_volume D Y).choose_spec h trivial

variable (E) in
def bundles : Class E.Direct :=
  have t {ι : Type} [Finite ι] F : E.At F ((E.hi F).pow ι) ⊤ ∧ Bdl ((E.hi F).pow ι) := ⟨by simpa using E.at_inf (ι := ι) (On (dom F)).top, Bdl.pow (E.hi_spec F).2.bdl⟩
  { Mem Y := ∀ᶠ F in atTop, ∃ X, E.At F X Y ∧ Bdl X
    top := .of_forall fun F => ⟨_, t F⟩
    inf h k := (h.and k).mono fun _ ⟨⟨_, h, a⟩, _, k, b⟩ => ⟨_, h.inf k, Bdl.inf a b⟩
    map h := h.mono fun _ ⟨_, h, b⟩ => ⟨_, h.map _, Bdl.map b⟩
    comap {_ _ _ _ f _} h := h.mono fun F ⟨_, h, b⟩ => ⟨_, by simpa using (t F).1.fibre f h, Bdl.inf (t F).2 (Bdl.comap (f := f) b)⟩ }

theorem At.bundles (h : E.At F X Y) (b : Bdl X) : E.bundles Y :=
  (eventually_ge_atTop F).mono fun _ l => ⟨_, h.up l, Bdl.inf b (Bdl.pow (E.hi_spec _).2.bdl)⟩

private theorem At.bound_aux (h' : E.At F X' Y') (h : E.At F X Y) (p : 0 ≤ a) (k : Bound D (F.card * E.x + w) a X' X (rk (E.hi F) * m)) (z : E.bundles Z) :
    volume D Z - height Z + w * rk Z ≤ m + a * (exc Z Y + exc Y' Z) := by
  obtain ⟨G, l, U, u, b⟩ := ((eventually_ge_atTop F).and z).exists
  have e := (E.hi_spec (G \ F)).2.bound E.c4 k p h'.mem h.mem E.on_hi b (u.le.trans (pow_mono ((E.hi_sdiff l).trans_le inf_le_right)))
  rw [u.excess_eq_rank_mul_excess (h.up l), (h'.up l).excess_eq_rank_mul_excess u, deg, Finset.cast_card_sdiff l] at e
  have := E.rk_pos G
  rw [u.volume_eq, u.height_eq b]; field_simp; linear_combination e - m * E.rk_sdiff l - w * u.rk_eq

private theorem At.closed (h : E.At F X Y) (c : Y ∈ closure {Z | E.bundles Z ∧ height Z ≤ C}) : Bdl X ∧ (ht X - F.card * E.x * rk X) / rk (E.hi F) ≤ C := by
  suffices k : ∀ C' > C, Bdl X ∧ ht X ≤ rk (E.hi F) * C' + F.card * E.x * rk X from
    ⟨(k _ (lt_add_one C)).1, le_of_forall_gt_imp_ge_of_dense fun _ l => (div_le_iff₀' (E.rk_pos F)).2 (sub_le_iff_le_add.2 (k _ l).2)⟩
  intro C' l; by_contra n
  obtain ⟨a, p, k⟩ := ((eventually_ge_atTop 0).and (eventually_le_ht n)).exists
  have := closure_minimal (t := {Z | C' ≤ C + (a + |F.card * E.x|) * dist Z Y}) (fun Z z => ?_) (isClosed_le (by fun_prop) (by fun_prop)) c
  · exact l.not_ge (by simpa using this)
  obtain ⟨_, _, u⟩ := E.exists_at Z
  have := h.bound_aux (D := 0) (w := 0) (m := -C') (a := a + |F.card * E.x|) h (by positivity) (fun U b => ?_) z.1
  · simp [u.volume_eq, ← dist_eq_excess_add_excess] at this ⊢; linarith [z.2]
  rw [← dist_eq_excess_add_excess, deg_zero]
  linarith [k U b, (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (abs_rk_sub_le U X) (abs_nonneg (F.card * E.x))))]

instance : Degrees E.Direct where
  divisors := Degrees.divisors L
  Bdl := E.bundles
  ht := height
  vol := volume
  dense := Metric.dense_iff.2 fun Y ε e => by
    obtain ⟨F, X, h⟩ := E.exists_at Y
    obtain ⟨_, ⟨Z, z, rfl⟩, d⟩ := Metric.mem_closure_iff.1 (mem_closure_image (f := (· ⊓ (E.hi F).pow _)) (Continuous.continuousAt (by fun_prop))
      (mem_closure_on (uncountable_dom F) h.mem)) _ (mul_pos (E.rk_pos F) e)
    rw [inf_eq_left.2 h.le, h.dist_eq (E.at_inf z.2), dist_comm] at d
    exact ⟨_, lt_of_mul_lt_mul_left d (E.rk_pos F).le, (E.at_inf z.2).bundles (Bdl.inf z.1 (Bdl.pow (E.hi_spec _).2.bdl))⟩
  closed C := isClosed_of_closure_subset fun Y c => let ⟨_, _, h⟩ := E.exists_at Y
    ⟨h.bundles (h.closed c).1, (h.height_eq (h.closed c).1).trans_le (h.closed c).2⟩
  ht_nonneg {ι _ _} b := by
    obtain ⟨F, X, h, b⟩ := Eventually.exists b
    have s := (E.hi_spec F).2
    exact h.height_eq b ▸ div_nonneg (sub_nonneg.2 ((s.alike (by simpa using alike_pow ι s.subquotient_bot) (Bdl.pow s.bdl) (rk_pow _)).le_ht b h.le)) (E.rk_pos F).le
  ht_top {ι} _ := by simpa using (E.at_empty (ι := ι) (On _).top).height_eq Bdl.top
  ht_prod a b := by
    obtain ⟨F, ⟨X, h, a⟩, X', k, b⟩ := (Eventually.and a b).exists
    rw [(h.prod k).height_eq (Bdl.prod a b), h.height_eq a, k.height_eq b, ht_prod a b, rk_prod]; ring
  continuous_vol D := by
    obtain ⟨V, -, v⟩ := exists_abs_le D
    refine (LipschitzWith.of_le_add_mul' (ddeg V) fun Y Y' => ?_).continuous
    obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'
    have := E.rk_pos F
    rw [h.volume_eq, k.volume_eq]; field_simp; linear_combination le_of_abs_le (abs_vol_sub_le v X X') + ddeg V * h.dist_eq k
  vol_zero Y := by obtain ⟨_, _, h⟩ := E.exists_at Y; simp [h.volume_eq]
  vol_bot D := by simp [(E.at_bot ∅).volume_eq, vol_bot]
  vol_add D V Y := by
    obtain ⟨F, _, h⟩ := E.exists_at Y
    have := E.rk_pos F
    simp only [h.volume_eq, vol_add, h.rk_eq]; field_simp
  vol_prod D V Y Y' := by
    obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'
    rw [(h.prod k).volume_eq, h.volume_eq, k.volume_eq, vol_prod, add_div]
  vol_diagonal D V := by
    simpa [Degrees.vol_diagonal] using
      ((E.at_empty (ι := Unit ⊕ Unit) (On _).top).fibre (.fst - .snd) (E.at_bot ∅)).volume_eq (Sum.elim (fun _ => D) fun _ => V)
  exact {ι κ _ _ f D V Y} i b := by
    obtain ⟨F, X, h, b⟩ := Eventually.exists b
    have k := h.fibre f (E.at_bot F)
    have := div_le_div_of_nonneg_right (deg_exact i b) (E.rk_pos F).le
    rw [h.volume_eq, h.height_eq b, k.volume_eq, k.height_eq (Bdl.inf b (Bdl.comap Bdl.bot)), (h.map f).volume_eq, (h.map f).height_eq (Bdl.map b), ← rk_exact f X]
    simp only [deg] at this; linear_combination this

namespace At
variable (h' : E.At F X' Y') (h : E.At F X Y)
include h

theorem bundle_iff_bundle₂ : Bdl Y ↔ Bdl X := ⟨fun b => (h.closed (subset_closure ⟨b, le_rfl⟩)).1, h.bundles⟩

theorem ht_le (b : Bdl X) (l : ht X ≤ (F.card * E.x + w) * rk X) : ht Y ≤ w * rk Y :=
  (h.height_eq b).trans_le ((div_le_iff₀ (E.rk_pos F)).2 (by linear_combination l + w * h.rk_eq))

theorem neutral (b : Bdl X) (l : ht X ≤ F.card * E.x * rk X) : Neutral Y := neutral_iff_le.2 ⟨h.bundle_iff_bundle₂.2 b, by simpa using h.ht_le (w := 0) b (by simpa)⟩

theorem deg_eq (D : ι → L.Div) (b : Bdl X) : deg D X = rk (E.hi F) * (deg (L := E.Direct) D Y - F.card * E.x * rk Y) := by
  have := E.rk_pos F
  change _ = _ * (volume D Y - height Y - _)
  simp only [h.volume_eq, h.height_eq b, deg, h.rk_eq]; field_simp; ring

include h'

theorem bound (p : 0 ≤ a) (k : Bound D (F.card * E.x + w) a X' X (rk (E.hi F) * m)) : Bound (L := E.Direct) D w a Y' Y m := fun _ => h'.bound_aux h p k

theorem slopesNear_iff (q : IsSubbundlePair X' X) : SlopesNear (L := E.Direct) D Y' Y a m ↔ SlopesNear D X' X (a - F.card * E.x) (rk (E.hi F) * m) := by
  refine ⟨fun s Z z l l' => ?_, fun s Z z l l' => le_of_forall_pos_le_add fun ε e => ?_⟩
  · obtain ⟨g, f, o⟩ := exists_perm_on (uncountable_dom F) ((On _).prod h'.mem h.mem) Z
    rw [Lax.map_prod, Lin.Sub.prod_inj] at f
    replace l := f.1.ge.trans ((perm g).mono l); replace l' := ((perm g).mono l').trans f.2.le
    have k : E.At F _ _ := ⟨o, l'.trans h.le, rfl⟩
    rw [← deg_perm g D z, ← (perm g).rk_eq Z, k.deg_eq D (by simpa), h'.deg_eq D q.1, k.rk_eq, h'.rk_eq]
    linarith [mul_le_mul_of_nonneg_left (s _ (k.bundle_iff_bundle₂.2 (by simpa)) ((h'.le_iff k).1 l) ((k.le_iff h).1 l')) (E.rk_pos F).le]
  obtain ⟨b, p, k⟩ := exists_bound (D := D) (w := F.card * E.x + -a) (m := rk (E.hi F) * m + deg D X' + (F.card * E.x - a) * rk X') q.1 q.2 q.3
    (fun Z z l l' => by linarith [s Z z l l']) (mul_pos (E.rk_pos F) e)
  have := h'.bound h (D := D) (w := -a) (m := m + ε + deg (L := E.Direct) D Y' - a * rk Y') p
    (by convert k using 1; rw [h'.deg_eq D q.1, h'.rk_eq]; ring) Z z
  rw [excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] at this; linarith

end At
end RankTwoForms.Integers.Minkowski.Piece
