import Gln.GaussianModel.RankTwo.BaseChange.Values.Shrink
import Gln.GaussianModel.RankTwo.BaseChange.Values.SingleMultiplicity
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Fun

variable {E k : Lin} [Tensor E] [Tensor k] [Complete E] [Complete k] {ι α : Type} [Finite ι] {R : Set Site} {ε : ℝ}

theorem Values.le_of_unit {c F F' : SubField k} (p : c.HasPackings) (l : c ≤ F) (l' : c ≤ F') (h : ∀ X : k.Sub Unit, F X → F' X) : F ≤ F' := fun ι _ X x => by
  obtain e | e := isEmpty_or_nonempty ι
  · rw [show X = ⊤ from top_unique fun y _ => Subsingleton.elim 0 y ▸ zero_mem X]; exact F'.top
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨Φ, φ, m, o'⟩ := Class.Ample.exists_packing ⟨⟨c.closed, c.perm_mem⟩, p⟩ ι s
  refine (show F'.toClass.Ample from ⟨⟨F'.closed, F'.perm_mem⟩, p.mono l'⟩).of_inf_pow (On.indep_compl o o').base φ.base_ne_bot ?_
  rw [← φ.packs.unpack_pack]
  exact F'.toClass.unpack (l' m) (h _ (F.toClass.pack (l m) x))

namespace Surf
variable (S : Surf E)

theorem const_le : (Fun.const E).range ≤ S.V.field := S.const_eq ▸ S.V.le

theorem isRich_of_surface (S : Surf E) : IsRich E :=
  ⟨.of_image (Fun.const E) (show (Fun.const E).range.Rich from S.const_eq ▸ ⟨S.V.packings, S.V.swaps.mono le_rfl S.V.le⟩)⟩

structure Serves (s : Finset ((Fun E).Sub Unit)) (R : Set Site) (ε : ℝ) (A : (Fun E).Sub Unit) : Prop where
  mem : S.V.field A
  off : On Rᶜ A
  flat : Flat ε A
  presents : ∀ Y ∈ s, S.V.field Y → ∃ C, Presents ε A C Y

variable {S} in
theorem Serves.mono {s s' R' ε' A} (h : S.Serves s R ε A) (l : s' ⊆ s) (r : R' ⊆ R) (e : ε ≤ ε') : S.Serves s' R' ε' A :=
  ⟨h.1, On.mono h.2 (Set.compl_subset_compl.2 r), h.3.mono e, fun Y m y => (h.4 Y (l m) y).imp fun _ h => h.mono e⟩

theorem exists_serves (s) (c : R.Countable) (e : 0 < ε) : ∃ A, S.Serves s R ε A := by
  classical
  have := S.isRich_of_surface
  have rich := (Fun.const E).rich_range
  obtain ⟨U, u, oU⟩ := Site.exists_large (s.eventually_all.2 fun Y _ => eventually_on Y)
  obtain ⟨η, e0, e1, e2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 6 ∧ η ≤ ε / 84 := ⟨min (1 / 6) (ε / 84), by positivity, by simp, by simp⟩
  let t := s.filter fun Y => (sys ⊤ Y).Over S.V.const S.V.field
  have ov (Y) (m : Y ∈ t) := (Finset.mem_filter.1 m).2
  obtain ⟨T, μ, o, m, lo, hi⟩ := S.V.exists_absorbing (.prod ov) e0 rfl
  rw [S.const_eq] at o lo hi ov
  have m2 : 0 ≤ 2 * μ := by positivity
  have hi' := (Sys.hull_le_mul rich o.1 (.prod ov) m2).trans hi
  obtain ⟨N, A, P, -, d, oN, oA, rfl⟩ := T.exists_off (c.union u)
  obtain ⟨n, a, pos⟩ := Sys.over_sys.1 o
  rw [Sys.hull_sys] at lo hi'
  obtain ⟨B, b, oB, flat, -, h⟩ := exists_flat (c.union u) e0 e1 m n pos (by sites) (by sites) ((le_div_iff₀ pos).1 lo) ((div_le_iff₀ pos).1 hi')
  refine ⟨B, b _ S.const_le a, by sites, flat.mono (by linarith), fun Y mem y => ?_⟩
  obtain z | p := (exc_nonneg ⊤ Y).eq_or_lt'
  · exact ⟨⊤, by simpa [top_unique (excess_eq_zero₂.1 z)] using (Presents.const (ι := Unit) B ⊤).mono e.le⟩
  have oY := oU Y mem
  replace mem : Y ∈ t := Finset.mem_filter.2 ⟨mem, Sys.over_sys.2 ⟨Class.top _, y, p⟩⟩
  rw [← Finset.mul_prod_erase _ _ mem, ← mul_assoc] at hi
  replace hi := (Sys.hull_le_mul rich (o.mul (ov Y mem)).1 (.prod fun Y m => ov Y (Finset.mem_of_mem_erase m)) m2).trans hi
  rw [sys_mul oN oA (by simp) (by sites), Sys.hull_sys, excess_inf_sup_of_on_compl₂ oN oA (by simp) (by sites), div_le_iff₀ (mul_pos pos p)] at hi
  refine (h (Y := Y) (by sites) ?_).imp fun _ h => h.mono (by simp; linarith)
  simp [excess_of_ge₂ le_top] at hi ⊢
  linarith [show 0 ≤ η * μ * exc N A * rk Y from mul_nonneg (by positivity) (rk_nonneg Y)]

def flats : Filter ((Fun E).Sub Unit) where
  sets := {t | ∃ s R ε, R.Countable ∧ 0 < ε ∧ ∀ A, S.Serves s R ε A → A ∈ t}
  univ_sets := ⟨∅, ∅, 1, by simp⟩
  sets_of_superset := fun ⟨s, R, ε, c, e, h⟩ l => ⟨s, R, ε, c, e, fun A a => l (h A a)⟩
  inter_sets := open Classical in fun ⟨s, R, ε, c, e, h⟩ ⟨s', R', ε', c', e', h'⟩ => ⟨s ∪ s', _, _, c.union c', lt_min e e', fun A a =>
    ⟨h A (a.mono (by simp) (by simp) (by simp)), h' A (a.mono (by simp) (by simp) (by simp))⟩⟩

instance : S.flats.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨s, _, _, c, e, h⟩ => (S.exists_serves s c e).imp h

theorem eventually_serves (s) (c : R.Countable) (e : 0 < ε) : ∀ᶠ A in S.flats, S.Serves s R ε A := ⟨s, R, ε, c, e, fun _ => id⟩

theorem tendsto_perm_flats (g : Equiv.Perm Site) : Tendsto (perm g ·) S.flats S.flats := open Classical in fun _ ⟨s, R, ε, c, e, h⟩ =>
  ⟨s.image (perm g⁻¹ ·), _, ε, c.preimage g.injective, e, fun A a => h _ ⟨S.V.field.perm_mem g a.1, on_perm.2 a.2, a.3.perm g, fun Y m y =>
    let ⟨C, h⟩ := a.4 _ (Finset.mem_image_of_mem _ m) (S.V.field.perm_mem _ y); ⟨perm g C, by simpa using h.perm g⟩⟩⟩

variable (f : SitedFieldEmbedding E k)

theorem eventually_flat (Y : (Fun k).Sub ι) (e : 0 < ε) : ∀ᶠ A in S.flats, Flat ε (Fun.map f A) ∧ Indep Y (Fun.map f A) :=
  let ⟨_, c, o⟩ := exists_on Y
  (S.eventually_serves ∅ c e).mono fun _ a => ⟨a.3.map f, On.indep_compl o (SitedFieldEmbedding.on _ a.2)⟩

theorem _root_.RankTwoForms.Values.exists_small (n : ℕ) (e : 0 < ε) : ∃ δ > 0, 4 * δ ≤ ε ∧ 4 * δ + n * δ ≤ ε :=
  ⟨ε / (4 + n), by positivity, by rw [mul_div_left_comm]; exact mul_le_of_le_one_right e.le (div_le_one_of_le₀ (by simp) (by positivity)),
    le_of_eq (by field_simp)⟩

def presented : SubField (Fun k) where
  Mem Y := ∀ ε > 0, ∀ᶠ A in S.flats, ∃ C, Presents ε (Fun.map f A) C Y
  top {ι} _ ε e := .of_forall fun A => ⟨⊤, by simpa using (Presents.const (ι := ι) (Fun.map f A) ⊤).mono e.le⟩
  inf {ι _ X Y} x y ε e := by
    obtain ⟨δ, d, l, l'⟩ := Values.exists_small (Nat.card ι) e
    filter_upwards [x δ d, y δ d, S.eventually_flat f X d, S.eventually_flat f Y d] with A ⟨C, c⟩ ⟨D, d⟩ ⟨a, i⟩ ⟨_, j⟩
    obtain ⟨p, q⟩ := c.inf d a i j
    exact ⟨_, p.trans (mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 a.pos).le), by linarith⟩
  map {ι _ _ _ g X} x ε e := by
    obtain ⟨δ, d, l, l'⟩ := Values.exists_small (Nat.card ι) e
    filter_upwards [x δ d, S.eventually_flat f X d] with A ⟨C, c⟩ ⟨a, i⟩
    exact ⟨_, (c.mono (by linarith)).excess_map_le_of_presents g, by linarith [c.rk_map a i g]⟩
  comap {_ ι _ _ g X} x ε e := by
    obtain ⟨δ, d, l, l'⟩ := Values.exists_small (Nat.card ι) e
    filter_upwards [x δ d, S.eventually_flat f X d] with A ⟨C, c⟩ ⟨a, i⟩
    exact ⟨_, (c.mono (by linarith)).excess_const_comap_le i g, by linarith [c.rk_comap a i g]⟩
  closed ι _ := isClosed_of_closure_subset fun Y h ε e => by
    obtain ⟨X, x, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
    filter_upwards [x _ (half_pos e), S.eventually_flat f X e, S.eventually_flat f Y e] with A ⟨C, c⟩ i j
    exact ⟨C, (c.near i.2 j.2).mono (by linarith [dist_comm X Y])⟩
  perm_mem g X x ε e := ((S.tendsto_perm_flats g⁻¹).eventually (x ε e)).mono fun A ⟨C, c⟩ => ⟨perm g C, by simpa using c.perm g⟩

variable {f} {Y : (Fun k).Sub ι}

theorem fieldOver_const (X : k.Sub ι) : S.fieldOver f (Fun.const k X) := SubField.sup_left (SitedFieldEmbedding.range_self _ X)

variable {S} in
theorem fieldOver_map {Y : (Fun E).Sub ι} (y : S.V.field Y) : S.fieldOver f (Fun.map f Y) := SubField.sup_right ⟨Y, y, rfl⟩

theorem fieldOver_le {F : SubField (Fun k)} (c : ∀ ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι), F (Fun.const k X))
    (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : (Fun E).Sub ι⦄, S.V.field Y → F (Fun.map f Y)) : S.fieldOver f ≤ F :=
  sup_le ((SitedFieldEmbedding.range_le _).2 c) ((SubField.gc _ _ _).2 m)

theorem fieldOver_le_presented : S.fieldOver f ≤ S.presented f := by
  have c ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι) : S.presented f (Fun.const k X) := fun ε e => .of_forall fun A => ⟨X, (Presents.const _ X).mono e.le⟩
  refine S.fieldOver_le c (Values.le_of_unit (F' := (S.presented f).preimage (Fun.map f)) S.V.packings S.V.le ?_ fun Y y ε e => ?_)
  · rw [S.const_eq, SitedFieldEmbedding.range_le]; exact fun _ _ X => by simpa using c (f X)
  · exact (S.eventually_serves {Y} Set.countable_empty e).mono fun A a => let ⟨_, h⟩ := a.4 Y (by simp) y; ⟨_, h.emb f⟩

theorem exists_presents [Finite α] {Y : α → (Fun k).Sub ι} (y : ∀ a, S.fieldOver f (Y a)) (c : R.Countable) (e : 0 < ε) :
    ∃ (A : _) (P : Set Site), S.V.field A ∧ Fun.Flat ε A ∧ P.Countable ∧ Disjoint R P ∧ On P A ∧
      ∀ a, ∃ C, Fun.Presents ε (Fun.map f A) C (Y a) ∧ ∀ U, On U (Y a) → On (U ∪ P) C := by
  obtain ⟨δ, d, l, l'⟩ := Values.exists_small (Nat.card ι) e
  obtain ⟨A, a, h⟩ := ((S.eventually_serves ∅ c d).and (eventually_all.2 fun a => (S.fieldOver_le_presented (y a) δ d).and (S.eventually_flat f (Y a) d))).exists
  obtain ⟨P, p, c, o⟩ := On.exists_countable a.2
  refine ⟨A, P, a.1, a.3.mono (by linarith), c, Set.subset_compl_iff_disjoint_left.1 p, o, fun b => ?_⟩
  obtain ⟨⟨C, h⟩, a, i⟩ := h b
  obtain ⟨C, h, s⟩ := h.exists_on a i
  exact ⟨C, h.mono (by linarith), fun U u => s _ (On.inr (SitedFieldEmbedding.on _ o)) (On.inl u)⟩

end Surf
end RankTwoForms
