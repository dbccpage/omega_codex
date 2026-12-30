import Gln.GaussianModel.RankTwo.MainComponent.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Local.NewtonInterpolation
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale

section
variable {J : Type} (l : Ultrafilter J) {a : J → Axis} (s : ∀ j, Finset (a j)) (x : ℝ)

def AtMost : Prop := ∀ y > x, ∀ᶠ j in l, (a j).mass (s j) ≤ y
def AtLeast : Prop := ∀ y < x, ∀ᶠ j in l, y ≤ (a j).mass (s j)
def Fine (a : J → Axis) : Prop := ∀ η > 0, ∀ᶠ j in l, (a j).ε ≤ η

abbrev one (r : ∀ j, a j) (j) : Finset (a j) := {r j}

variable {l s x} {t : ∀ j, Finset (a j)} {y : ℝ}

theorem AtMost.of_le (h : ∀ j, (a j).mass (s j) ≤ x) : AtMost l s x := fun _ k => .of_forall fun j => (h j).trans k.le
theorem AtLeast.of_le (h : ∀ j, x ≤ (a j).mass (s j)) : AtLeast l s x := fun _ k => .of_forall fun j => k.le.trans (h j)
theorem AtMost.weaken (h : AtMost l s x) (k : x ≤ y := by linarith) : AtMost l s y := fun z e => h z (k.trans_lt e)
theorem AtLeast.weaken (h : AtLeast l s x) (k : y ≤ x := by linarith) : AtLeast l s y := fun z e => h z (e.trans_le k)
theorem AtMost.mono (h : AtMost l t x) (k : s ≤ t) : AtMost l s x := fun z e => (h z e).mono fun j => (Axis.mass_mono (k j)).trans
theorem AtLeast.mono (h : AtLeast l s x) (k : s ≤ t) : AtLeast l t x := fun z e => (h z e).mono fun j h => h.trans (Axis.mass_mono (k j))
theorem AtMost.nonneg (h : AtMost l s x) : 0 ≤ x := le_of_forall_gt_imp_ge_of_dense fun y e => (h y e).exists.elim fun _ => (Axis.mass_nonneg ..).trans

theorem AtLeast.posPart (h : AtLeast l s x) : AtLeast l s x⁺ := fun y e =>
  (lt_max_iff.1 e).elim (h y) fun e => .of_forall fun _ => e.le.trans (Axis.mass_nonneg ..)

theorem AtMost.sup (h : AtMost l s x) (k : AtMost l t y) : AtMost l (s ⊔ t) (x + y) := fun z e => by
  filter_upwards [h ((z + x - y) / 2) (by linarith), k ((z + y - x) / 2) (by linarith)] with j _ _ using (Axis.mass_union_le ..).trans (by linarith)

theorem AtLeast.sup (h : AtLeast l s x) (k : AtLeast l t y) (d : ∀ j, Disjoint (s j) (t j)) : AtLeast l (s ⊔ t) (x + y) := fun z e => by
  filter_upwards [h ((z + x - y) / 2) (by linarith), k ((z + y - x) / 2) (by linarith)] with j _ _ using le_trans (by linarith) (Axis.mass_union (d j)).ge

theorem AtLeast.sdiff (h : AtLeast l s x) (k : AtMost l t y) : AtLeast l (s \ t) (x - y) := fun z e => by
  filter_upwards [h ((x + y + z) / 2) (by linarith), k ((x + y - z) / 2) (by linarith)] with j _ _
  have := (Axis.mass_mono (le_sdiff_sup (b := s j) (a := t j))).trans (Axis.mass_union_le ..)
  change z ≤ (a j).mass (s j \ t j); linarith

theorem AtLeast.exists_subset (h : AtLeast l t x) (f : Fine l a) (p : 0 ≤ x) : ∃ s ≤ t, (∀ j, (a j).mass (s j) ≤ x) ∧ AtLeast l s x := by
  choose s i m k using fun j => Axis.exists_subset (t j) p
  refine ⟨s, i, m, fun y e => ?_⟩
  filter_upwards [h y e, f _ (sub_pos.2 e)] with j h _ using (k j).elim (· ▸ h) fun _ => by linarith

theorem eventually_forall_of_choice {α : J → Type} [∀ j, Nonempty (α j)] {p q : ∀ j, α j → Prop}
    (h : ∀ r : ∀ j, α j, (∀ᶠ j in l, p j (r j)) → ∀ᶠ j in l, q j (r j)) : ∀ᶠ j in l, ∀ r, p j r → q j r := by
  by_contra n
  simp only [← Ultrafilter.eventually_not, not_forall, exists_prop] at n
  obtain ⟨r, k⟩ := Filter.skolem.1 n
  exact ((h r (k.mono fun _ => And.left)).and k).exists.elim fun _ h => h.2.2 h.1

end

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {w : Weight P} {G : Grids K w} {𝒰 : Ultrafilter I}

instance (N : Fam K P I) (i) : HasLim (N.ker i) := inferInstanceAs (HasLim fun z => N.source i ⊓ N.kernel i z)

theorem Fam.samp_source_ker_eq_samp (N : Fam K P I) (i) : RankTwoForms.sampledSystem₂ (N.source i) (N.ker i) = N.familySample i := sample_eq_iff.2 ⟨1, by simp [Fam.ker]⟩

theorem Fam.mean_rankModulo_ker_eq_mean_rank (N : Fam K P I) (i) : (w fun z => exc (N.source i) (N.ker i z)) = w (N.familySample i).rank := by rw [← N.samp_source_ker_eq_samp, Samp.mean_rank_sampled]; rfl

theorem Grids.eventually_lies (G : Grids K w) (Y : K.Mod Unit) : ∀ᶠ C in G.filter, Lies C.sitesᶜ Y :=
  (exists_lies Y).elim fun _ h => (G.off h.1).mono fun _ => Lies.compl h.2

theorem Grids.eventually_on (G : Grids K w) (A : P → K.Sub Unit) [h : HasLim A] : ∀ᶠ C in G.filter, ∀ z, On C.sitesᶜ (A z) :=
  h.out.elim fun _ h => (G.off h.1).mono fun _ d z => On.compl (h.2 z) d

variable (G 𝒰) in
structure Run where
  J : Type
  l : Ultrafilter J
  i : J → I
  C : J → Grid K P G.Ω
  nonempty (j) : Nonempty (C j).ρ ∧ Nonempty (C j).γ
  eventually {p : I → Grid K P G.Ω → Prop} : (∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, p i C) → ∀ᶠ j in l, p (i j) (C j)

namespace Run

theorem elim {α : I → Grid K P G.Ω → Type} {p : ∀ i C, α i C → Prop}
    (h : ∀ (R : Run G 𝒰) (x : ∀ j, α (R.i j) (R.C j)), ∀ᶠ j in R.l, p _ _ (x j)) : ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, ∀ x, p i C x := by
  by_contra n
  let S : Set (I × Grid K P G.Ω) := {j | (Nonempty j.2.ρ ∧ Nonempty j.2.γ) ∧ ∃ x, ¬p j.1 j.2 x}
  have ne {a : Axis} (h : 1 ≤ a.mass univ) : Nonempty a := by by_contra! n; norm_num at h
  have : (comap ((↑) : S → _) ((𝒰 : Filter I).curry G.filter)).NeBot := by
    rw [comap_neBot_iff_frequently, Subtype.range_coe]
    exact fun k => n (Eventually.mono k fun i k => (Eventually.and k (G.long 1)).mono fun C k x => by_contra fun n => k.1 ⟨k.2.imp ne ne, x, n⟩)
  choose x k using fun j : S => j.2.2
  exact (h ⟨S, .of (comap (↑) ((𝒰 : Filter I).curry G.filter)), (·.1.1), (·.1.2), (·.2.1),
    fun {p} h => Ultrafilter.of_le _ (preimage_mem_comap (t := {j : I × _ | p j.1 j.2}) h)⟩ x).exists.elim k

variable (R : Run G 𝒰) (N : Fam K P I)

instance (j) : Nonempty (R.C j).ρ := (R.nonempty j).1
instance (j) : Nonempty (R.C j).γ := (R.nonempty j).2

@[reducible] def swap : Run G.swap 𝒰 := ⟨R.J, R.l, R.i, fun j => (R.C j).swap, fun j => (R.nonempty j).symm, fun {p} => R.eventually (p := fun i C => p i C.swap)⟩

@[reducible] def unswap (R : Run G.swap 𝒰) : Run G 𝒰 :=
  ⟨R.J, R.l, R.i, fun j => (R.C j).swap, fun j => (R.nonempty j).symm, fun {p} => R.eventually (p := fun i C => p i C.swap)⟩

abbrev Row := ∀ j, (R.C j).ρ
abbrev Col := ∀ j, (R.C j).γ
abbrev RowSet := ∀ j, Finset (R.C j).ρ
abbrev ColSet := ∀ j, Finset (R.C j).γ
abbrev Mod := R.J → G.Ω → K.Mod Unit

abbrev of (Y : I → K.Mod Unit) : R.Mod := fun j _ => Y (R.i j)

abbrev van (s : R.RowSet) (t : R.ColSet) (Θ : ℝ) : R.Mod := fun j ω => (R.C j).van (N.ker (R.i j)) ω (s j) (t j) Θ

abbrev eqn (s : R.RowSet) (t : R.ColSet) (u : ℝ) (j ω) := ((R.C j).cone ω).eqn (s j) (t j) u

abbrev scale (e : R.J → ℝ) (p : ∀ j, 0 < e j) : Scale R.J G.Ω := ⟨R.l, G.mean, fun j => (R.C j).μ * w (N.familySample (R.i j)).rank / e j,
  fun j => div_nonneg (mul_nonneg (R.C j).pos.le (w.nonneg (by simp) (Bdd.rank (fun _ => _) id))) (p j).le⟩

abbrev row := R.scale N _ fun j => (R.C j).γ.pos
abbrev col := R.scale N _ fun j => (R.C j).ρ.pos
abbrev grid := R.scale N _ fun j => mul_pos (R.C j).ρ.pos (R.C j).γ.pos

theorem swap_grid : R.swap.grid N = R.grid N := by simp only [grid, scale, mul_comm (R.C _).γ.ε]
theorem swap_van (s t Θ) : R.swap.van N t s Θ = R.van N s t Θ := funext₂ fun _ _ => Grid.van_swap _

theorem fine_rows : Fine R.l fun j => (R.C j).ρ := fun _ e => (R.eventually (.of_forall fun _ => G.fine e)).mono fun _ => And.left
theorem fine_cols : Fine R.l fun j => (R.C j).γ := R.swap.fine_rows
theorem long_rows (x) : AtLeast R.l (⊤ : R.RowSet) x := fun y _ => (R.eventually (.of_forall fun _ => G.long y)).mono fun _ => And.left
theorem long_cols (x) : AtLeast R.l (⊤ : R.ColSet) x := R.swap.long_rows x

theorem lies (Y : I → K.Mod Unit) : ∀ᶠ j in R.l, Lies (R.C j).sitesᶜ (Y (R.i j)) := R.eventually (.of_forall fun i => G.eventually_lies (Y i))
theorem on_ker : ∀ᶠ j in R.l, ∀ z, On (R.C j).sitesᶜ (N.ker (R.i j) z) := R.eventually (.of_forall fun i => G.eventually_on (N.ker i))

variable {R N} {s s' s₀ : R.RowSet} {t t' t₀ : R.ColSet} {M U : R.Mod} {Y : I → K.Mod Unit} {c d x y u σ τ Θ : ℝ}

theorem exists_cols (h : AtMost R.l t y) (p : 0 ≤ x) : ∃ t' : R.ColSet, (∀ j, Disjoint (t' j) (t j)) ∧ (∀ j, (R.C j).γ.mass (t' j) ≤ x) ∧ AtLeast R.l t' x :=
  ((((R.long_cols (x + y)).sdiff h).weaken (y := x)).exists_subset R.fine_cols p).imp fun _ h => ⟨fun j => (subset_sdiff.1 (h.1 j)).2, h.2⟩

theorem van_mono (i : s' ≤ s) (k : t' ≤ t) (l : σ ≤ τ) : R.van N s t τ ≤ R.van N s' t' σ := fun j _ => Grid.van_mono _ (i j) (k j) l
theorem van_level (l : σ ≤ τ := by linarith) : R.van N s t τ ≤ R.van N s t σ := van_mono le_rfl le_rfl l
theorem tw_van : tw u (R.van N s t Θ) = R.van N s t (u + Θ) := funext₂ fun _ _ => Grid.twist_van _
theorem van_sup : R.van N (s ⊔ s') t Θ = R.van N s t Θ ⊓ R.van N s' t Θ := funext₂ fun _ _ => Grid.van_union _
theorem van_sup' : R.van N s (t ⊔ t') Θ = R.van N s t Θ ⊓ R.van N s t' Θ := funext₂ fun _ _ => Grid.van_union' _
theorem of_mono {Z : I → K.Mod Unit} (h : Y ≤ Z) : R.of Y ≤ R.of Z := fun _ _ => h _
theorem lat_le_van : R.of N.lat ≤ R.van N s t 0 := fun _ _ => (lat_le_ball _).trans (Grid.ball_le_van _)
theorem tw_lat_le_van : tw u (R.of N.lat) ≤ R.van N s t u := fun j ω => by simpa using (twist u).mono (lat_le_van (N := N) (s := s) (t := t) j ω)

section
variable (m : ∀ j, (R.C j).ρ.mass (s₀ j) ≤ u) (m' : ∀ j, (R.C j).γ.mass (t₀ j) ≤ u) {e : R.J → ℝ} {p : ∀ j, 0 < e j} {V : Fam K P I}
include m m'

theorem eqn_near : act (R.eqn s₀ t₀ u) (R.of Y) ≼[R.scale V e p] R.of Y := .of_eventually ((R.lies Y).mono fun j y _ => Grid.eqn_le _ (m j) (m' j) y)

theorem eqn_van : act (R.eqn s₀ t₀ u) (R.van N s t Θ) ≼[R.scale V e p] R.van N s t (u + Θ) :=
  .of_eventually ((R.on_ker N).mono fun j a _ => Grid.eqn_van _ (m j) (m' j) a)

theorem eqn_le_van (l : M ≤ R.of V.lat) : act (R.eqn s₀ t₀ u) M ≤ R.van N s t u := fun j ω => Grid.eqn_le_van _ (m j) (m' j) ((l j ω).trans (lat_le_ball _))

theorem eqn_vanishes (l : M ≤ R.of V.lat) (h : s ≤ s₀ ∨ t ≤ t₀) : act (R.eqn s₀ t₀ u) M ≤ R.van N s t Θ :=
  fun j ω => Grid.eqn_vanishes _ (m j) (m' j) ((l j ω).trans (lat_le_ball _)) (h.imp (· j) (· j))

theorem eqn_shorter (d : ∀ j, Disjoint (s₀ j) (s j)) (d' : ∀ j, Disjoint (t₀ j) (t j)) :
    ∀ᶠ j in R.l, ∀ ω, Shorter (M j ω) (R.van N s t Θ j ω) (act (R.eqn s₀ t₀ u) M j ω) (R.van N s t (u + Θ) j ω) :=
  (R.on_ker N).mono fun j a _ => Grid.eqn_shorter _ (m j) (m' j) a (d j) (d' j)

end

theorem _root_.RankTwoForms.Component.Grid.mean_len_le_iff {Ω} (C : Grid K P Ω) (m : Weight Ω) {Y Z : Ω → K.Mod Unit} :
    (m fun ω => C.len (Y ω) (Z ω)) ≤ c * x ↔ (m fun ω => len (Y ω) (Z ω)) ≤ c * (C.μ * x / C.γ.ε) := by
  simp only [Grid.len, m.const_mul]
  rw [← le_div_iff₀' (div_pos C.γ.pos C.pos)]; congr! 1; field_simp

theorem _root_.RankTwoForms.Component.Grid.le_mean_len_iff {Ω} (C : Grid K P Ω) (m : Weight Ω) {Y Z : Ω → K.Mod Unit} :
    c * x ≤ (m fun ω => C.len (Y ω) (Z ω)) ↔ c * (C.μ * x / C.γ.ε) ≤ m fun ω => len (Y ω) (Z ω) := by
  simp only [Grid.len, m.const_mul]
  rw [← div_le_iff₀' (div_pos C.γ.pos C.pos)]; congr! 1; field_simp

theorem withinEach {V : Fam K P I} (l : M ≤ R.of V.lat) (k : R.van N s t Θ ≤ U) (j) : WithinEach (M j) (U j) :=
  .of_ball (fun ω => (l j ω).trans (lat_le_ball _)) fun ω => (Grid.ball_le_van _).trans (k j ω)

theorem lenLe_row {M Z : ∀ (_ : I) (C : Grid K P G.Ω), C.ρ → G.Ω → K.Mod Unit} (r : R.Row) (v : ∀ i C r, WithinEach (M i C r) (Z i C r))
    (h : ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, ∀ r, (G.mean fun ω => C.len (M i C r ω) (Z i C r ω)) ≤ (c + ε) * w (N.familySample i).rank) :
    (R.row N).LenLe (fun j => M (R.i j) _ (r j)) (fun j => Z (R.i j) _ (r j)) c :=
  fun ε e => (R.eventually (h ε e)).mono fun j h => ⟨v .., (Grid.mean_len_le_iff ..).1 (h (r j))⟩

theorem determined (l : Y ≤ N.lat) (h : ∀ (R : Run G 𝒰) (r : R.Row) (t : R.ColSet), AtLeast R.l t d → (∀ j, (R.C j).γ.mass (t j) ≤ d⁺) →
    R.of Y ⊓ R.van N (one r) t Θ ≼[R.row N] R.van N (one r) ⊤ Θ) : G.Determined 𝒰 N Y Θ d := fun ε e => by
  refine (elim (α := fun _ C => C.ρ × {t // d ≤ C.γ.mass t}) (p := fun i C x =>
    (G.mean fun ω => C.len (Y i ⊓ C.van (N.ker i) ω {x.1} x.2 Θ) (C.van (N.ker i) ω {x.1} univ Θ)) ≤ ε * w (N.familySample i).rank) fun R x => ?_).mono
      fun _ h => h.mono fun _ h r t m => h (r, ⟨t, m⟩)
  obtain ⟨t, i, m, k⟩ := (AtLeast.of_le (l := R.l) fun j => (x j).2.2).posPart.exists_subset R.fine_cols (posPart_nonneg _)
  exact (((h R (fun j => (x j).1) t (k.weaken (le_posPart _)) m).mono (inf_le_inf_left _ (van_mono le_rfl i le_rfl)) le_rfl).eventually e).mono
    fun j => (Grid.mean_len_le_iff ..).2

variable {E Z : ∀ j, (R.C j).ρ → G.Ω → K.Mod Unit}

theorem exists_pos_of_lt {f : ℝ → ℝ} (h : f 0 < c) (k : Continuous f := by fun_prop) : ∃ δ > 0, f δ < c :=
  ((k.tendsto 0).eventually_lt_const h).exists_gt

theorem lenLe_rows (m : AtMost R.l s x) (p : 0 ≤ c) (h : ∀ r : R.Row, (∀ᶠ j in R.l, r j ∈ s j) → (R.row N).LenLe M (fun j => Z j (r j)) c) :
    (R.grid N).LenLe M (fun j ω => (s j).inf (Z j · ω)) (x * c) := fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_of_lt (f := fun δ => (x + δ) * (c + δ)) (c := x * c + ε) (by simpa)
  filter_upwards [m (x + δ) (by simpa), eventually_forall_of_choice (q := fun j r => WithinEach (M j) (Z j r) ∧
    (G.mean fun ω => len (M j ω) (Z j r ω)) ≤ (c + δ) * (R.row N).unit j) fun r m => h r m δ d] with j m h
  have v := WithinEach.finsetInf fun r m => (h r m).1
  refine ⟨v, (G.mean.mono (g := fun ω => ∑ r : s j, len (M j ω) (Z j r ω)) (fun ω => ?_) v.bdd (.sum _ fun r => (h r r.2).1.bdd)).trans ?_⟩
  · rw [sum_coe_sort (s j) fun r => len _ (Z j r ω)]; exact len_finsetInf_le _ _ _ fun r m => (h r m).1.within ω
  rw [Weight.map_sum]
  refine (sum_le_sum fun r _ => (h r.1 r.2).2).trans (le_of_eq_of_le (b := (R.C j).ρ.mass (s j) * (c + δ) * (R.grid N).unit j) ?_ ?_)
  · have := (R.C j).ρ.pos; simp [Axis.mass]; field_simp
  · exact mul_le_mul_of_nonneg_right (le_trans (by gcongr) l.le) ((R.grid N).nonneg j)

theorem near_rows {V : Fam K P I} (m : AtMost R.l s x) (h : ∀ r : R.Row, (∀ᶠ j in R.l, r j ∈ s j) → M ≼[R.row N] R.van V (one r) t Θ) : M ≼[R.grid N] R.van V s t Θ :=
  ((lenLe_rows (Z := fun j r ω => (R.C j).van _ ω {r} (t j) Θ) m le_rfl h).near (by simp)).mono le_rfl fun _ _ => (Grid.van_eq_inf _).ge

theorem near_cols {V : Fam K P I} (m : AtMost R.l t x) (h : ∀ c : R.Col, (∀ᶠ j in R.l, c j ∈ t j) → M ≼[R.col N] R.van V s (one c) Θ) : M ≼[R.grid N] R.van V s t Θ := by
  rw [← swap_grid, ← swap_van]; exact near_rows (R := R.swap) m fun c m => swap_van R V .. ▸ h c m

theorem lenGe_rows (m : AtLeast R.l s x) (p : 0 ≤ x)
    (k : ∀ᶠ j in R.l, ∀ ω, ∀ r ∈ s j, ∃ X ≤ U j ω, E j r ω ≤ X ⊔ Z j r ω ∧ ∀ r' ∈ s j, r' ≠ r → X ≤ Z j r' ω)
    (h : ∀ r : R.Row, (∀ᶠ j in R.l, r j ∈ s j) → (R.row N).LenGe (fun j => E j (r j)) (fun j => Z j (r j)) c) :
    (R.grid N).LenGe U (fun j ω => (s j).inf (Z j · ω)) (x * c) := by
  obtain q | q := le_or_gt c 0
  · exact (LenGe.zero _ _).weaken (mul_nonpos_of_nonneg_of_nonpos p q)
  intro ε e
  obtain ⟨δ, d, l⟩ := exists_pos_of_lt (f := fun δ => max (x * c - ε - (x - δ) * (c - δ)) (δ - c)) (c := 0) (by simp [q, e])
  rw [max_lt_iff] at l
  filter_upwards [k, m (x - δ) (by simpa), eventually_forall_of_choice (q := fun j r => WithinEach (E j r) (Z j r) →
    (c - δ) * (R.row N).unit j ≤ G.mean fun ω => len (E j r ω) (Z j r ω)) fun r m => h r m δ d] with j k m h v
  have v' (r : s j) : WithinEach (U j) (Z j r) := v.mono (fun _ => le_rfl) fun _ => inf_le r.2
  have b (r : s j) : WithinEach (E j r) (Z j r) := ((eventually_ge_atTop 0).and (v' r).eventually).exists.imp fun t h ω => by
    obtain ⟨X, l, i, -⟩ := k ω r r.2
    grw [i, l, Hom.map_sup, h.2, twist_le _ h.1, sup_idem]
  refine le_trans ?_ (G.mean.mono (f := fun ω => ∑ r : s j, len (E j r ω) (Z j r ω)) (fun ω => ?_) (.sum _ fun r => (b r).bdd) v.bdd)
  · rw [Weight.map_sum]
    refine le_trans (le_of_le_of_eq (b := (R.C j).ρ.mass (s j) * (c - δ) * (R.grid N).unit j) ?_ ?_) (sum_le_sum fun r _ => h r.1 r.2 (b r))
    · exact mul_le_mul_of_nonneg_right (by nlinarith [l.1, l.2]) ((R.grid N).nonneg j)
    · have := (R.C j).ρ.pos; simp [Axis.mass]; field_simp
  · rw [← inf_attach]
    exact sum_le_len _ (fun r => (v' r).within ω) fun r _ =>
      (k ω r r.2).imp fun X h => ⟨h.1, h.2.1, fun r' _ n => h.2.2 r' r'.2 (Subtype.coe_ne_coe.2 n)⟩

theorem exists_row (pos : ∀ i, 0 < w (N.familySample i).rank) (m : AtLeast R.l s x) (p : 0 ≤ x)
    (k : ∀ᶠ j in R.l, ∀ ω, ∀ r ∈ s j, ∃ X ≤ U j ω, E j r ω ≤ X ⊔ Z j r ω ∧ ∀ r' ∈ s j, r' ≠ r → X ≤ Z j r' ω)
    (h : (R.grid N).LenLe U (fun j ω => (s j).inf (Z j · ω)) d) (l : d < x * c) :
    ∃ r : R.Row, (∀ᶠ j in R.l, r j ∈ s j) ∧ (R.row N).LenLe (fun j => E j (r j)) (fun j => Z j (r j)) c := by
  by_contra! n
  exact l.not_ge ((lenGe_rows m p k fun r m => (lenLe_or_lenGe ..).resolve_left (n r m)).le h fun j =>
    div_pos (mul_pos (R.C j).pos (pos _)) (mul_pos (R.C j).ρ.pos (R.C j).γ.pos))

end Run
end RankTwoForms.Component
