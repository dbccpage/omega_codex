import Gln.GaussianModel.RankTwo.MainComponent.Local.HilbertFunction

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale Run

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {w : Weight P} {G : Grids K w} {𝒰 : Ultrafilter I} {N : Fam K P I} {Y : I → K.Mod Unit}
  {a b c d k u x y L Θ : ℝ}

instance {J Ω : Type} : IsModularLattice (J → Ω → K.Mod Unit) := ⟨fun _ _ h j ω => (sup_inf_assoc_of_le _ (h j ω)).le⟩

theorem Scale.tw_inf {J Ω} {M Z : J → Ω → K.Mod Unit} : tw k (M ⊓ Z) = tw k M ⊓ tw k Z := funext₂ fun _ _ => Hom.map_inf ..

theorem Scale.LenLe.exists_step {J Ω} {u : Scale J Ω} {M : J → Ω → K.Mod Unit} {Z : ℕ → J → Ω → K.Mod Unit} {n : ℕ} (h : u.LenLe M (Z n) d) (z : Antitone Z)
    (p : ∀ j, 0 < u.unit j) (l : d < n * c) : ∃ m, u.LenLe (M ⊓ Z m) (Z (m + 1)) c := by
  by_contra! k
  refine l.not_ge (LenGe.le ?_ h p); clear h l
  induction n with
  | zero => simpa using LenGe.zero _ _
  | succ n ih => exact (ih.add ((lenLe_or_lenGe ..).resolve_left (k n)) (z n.le_succ)).weaken (by simp [add_mul])

section
variable {R : Run G 𝒰} {r : R.Row}

theorem Grids.Alike.lenLe (h : G.Alike) {u : R.J → ℝ} {p} {V : Fam K P I} (M Z : ∀ j, (Finset (R.C j).γ → ℝ → K.Mod Unit) → K.Mod Unit) (r' : R.Row)
    (k : (R.scale V u p).LenLe (fun j ω => M j ((R.C j).van (N.ker (R.i j)) ω {r j})) (fun j ω => Z j ((R.C j).van (N.ker (R.i j)) ω {r j})) c)
    (v : ∀ j, WithinEach (fun ω => M j ((R.C j).van (N.ker (R.i j)) ω {r' j})) fun ω => Z j ((R.C j).van (N.ker (R.i j)) ω {r' j})) :
    (R.scale V u p).LenLe (fun j ω => M j ((R.C j).van (N.ker (R.i j)) ω {r' j})) (fun j ω => Z j ((R.C j).van (N.ker (R.i j)) ω {r' j})) c := fun ε e => by
  filter_upwards [k ε e, R.eventually (.of_forall fun _ => h)] with j k h
  have (ω : G.Ω) (r : (R.C j).ρ) : (R.C j).van (N.ker (R.i j)) ω {r} = fun t Θ => t.inf fun c => ball Θ ⊔ sub (((R.C j).cone ω).ker r c ⊔ N.ker (R.i j) ((R.C j).pt ω r c)) :=
    funext₂ fun _ _ => inf_singleton
  refine ⟨v j, le_of_eq_of_le ?_ k.2⟩
  simp only [this]
  exact h (r' j) (r j) fun J z => (fun f => len (M j f) (Z j f)) fun t Θ => t.inf fun c => ball Θ ⊔ sub (J c ⊔ N.ker (R.i j) (z c))

theorem Grids.Alike.determined (g : G.Alike) (l : Y ≤ N.lat) (h : ∀ (R : Run G 𝒰) (t : R.ColSet), AtLeast R.l t d → (∀ j, (R.C j).γ.mass (t j) ≤ d⁺) →
    ∀ ε > 0, ∃ r : R.Row, (R.row N).LenLe (R.of Y ⊓ R.van N (one r) t Θ) (R.van N (one r) ⊤ Θ) ε) : G.Determined 𝒰 N Y Θ d :=
  Run.determined l fun R r t m m' => LenLe.of_forall fun ε e => (h R t m m' ε e).elim fun _ h =>
    g.lenLe (fun j f => Y (R.i j) ⊓ f (t j) Θ) (fun _ f => f univ Θ) r h
      (withinEach (M := R.of Y ⊓ R.van N (one r) t Θ) (s := one r) (t := ⊤) (inf_le_of_left_le (of_mono l)) le_rfl)

end

variable (G 𝒰 N Y k) in
def Grids.Seen : Prop := Y ≤ N.lat ∧ ∃ c, ∀ (R : Run G 𝒰) (r : R.Row) (Θ), 0 ≤ Θ → (R.row N).LenLe (R.of Y) (tw k (R.of N.lat) ⊔ R.van N (one r) ⊤ Θ) c

variable (G 𝒰 N Y k) in
def Grids.Thin : Prop := ∃ c, ∀ᶠ L in atTop, ∀ (R : Run G 𝒰) (S : R.RowSet) (y), AtMost R.l S y →
  (R.grid N).LenLe (R.of Y) (tw k (R.of N.lat) ⊔ R.van N S ⊤ L) (c * L)

theorem Grids.Seen.sup (h : G.Seen 𝒰 N Y k) (p : 0 ≤ k) : G.Seen 𝒰 N (fun i => Y i ⊔ twist k (N.lat i)) k :=
  ⟨fun i => sup_le (h.1 i) (twist_le _ p), h.2.imp fun _ h R r Θ t => (h R r Θ t).sup_self.mono (sup_le_sup_left le_sup_left (R.of Y)) le_rfl⟩

abbrev Run.each (R : Run G 𝒰) (N : Fam K P I) (M : R.Mod) (s : R.RowSet) (t : R.ColSet) (Θ : ℝ) : R.Mod :=
  fun j ω => (s j).inf fun r => M j ω ⊔ (R.C j).van (N.ker (R.i j)) ω {r} (t j) Θ

theorem Run.le_each {R : Run G 𝒰} {M : R.Mod} {s : R.RowSet} {t : R.ColSet} : M ⊔ R.van N s t Θ ≤ R.each N M s t Θ :=
  fun _ _ => Finset.le_inf fun _ m => sup_le_sup_left (Grid.van_mono _ (singleton_subset_iff.2 m) subset_rfl le_rfl) _

theorem Run.mass_bot {R : Run G 𝒰} (p : 0 ≤ u) (j) : (R.C j).ρ.mass ((⊥ : R.RowSet) j) ≤ u := by simpa

namespace Grids.Plain
variable (h : G.Plain 𝒰 N a b) {R : Run G 𝒰} {r : R.Row} {t t' T : R.ColSet}
include h

theorem step (l : Y ≤ N.lat) (m : AtLeast R.l t (Θ + b - k)) (m' : AtLeast R.l t' x) (n : ∀ j, (R.C j).γ.mass (t' j) ≤ x) (d : ∀ j, Disjoint (t' j) (t j))
    (H : (R.row N).LenLe (act (R.eqn ⊥ t' x) (R.of Y)) (tw k (R.of N.lat) ⊔ R.van N (one r) ⊤ (x + Θ)) c) :
    (R.row N).LenLe (R.of Y ⊓ R.van N (one r) t Θ) (R.van N (one r) ⊤ Θ) c := by
  have z := mass_bot (R := R) (AtMost.of_le (l := R.l) n).nonneg
  have i : R.of Y ⊓ R.van N (one r) t Θ ≤ R.of N.lat := inf_le_of_left_le (of_mono l)
  have A : act (R.eqn ⊥ t' x) (R.of Y ⊓ R.van N (one r) t Θ) ≼[R.row N] R.van N (one r) (t' ⊔ t) (x + Θ) := by
    rw [van_sup']; exact (Near.of_le (eqn_vanishes z n i (.inr le_rfl))).inf (((Near.of_le inf_le_right).act _).trans (eqn_van z n))
  have B := (h.near_row (T := ⊤) (Θ := x + Θ - k) r (m'.sup m d).weaken).tw k
  rw [Scale.tw_inf, tw_van, tw_van, add_sub_cancel] at B
  have : (R.row N).LenLe (act (R.eqn ⊥ t' x) (R.of Y ⊓ R.van N (one r) t Θ)) (R.van N (one r) ⊤ (x + Θ)) c := by
    refine .trans_near (((H.inf_inf A).weaken (add_zero c).le).mono (le_inf (fun _ _ => opImage_mono inf_le_left) le_rfl) le_rfl) ?_
    rw [sup_comm (tw _ _), sup_inf_assoc_of_le _ (van_mono le_rfl le_top le_rfl)]; exact (Near.refl _).sup B
  exact ((this.mono le_rfl (van_mono (t' := ⊤ \ t') le_rfl le_top le_rfl)).shorter (eqn_shorter z n (by simp) fun _ => disjoint_sdiff)).inf_self.trans_near
    ((h.near_row r ((R.long_cols (Θ + b + x)).sdiff (.of_le n)).weaken).mono (inf_le_inf_right _ i) le_rfl)

theorem determined_rows (s : G.Seen 𝒰 N Y k) (p : 0 ≤ Θ) : G.Determined 𝒰 N Y Θ (Θ + b - k) := Run.determined s.1 fun R r t m n => LenLe.of_forall fun ε e => by
  obtain ⟨l, c, s⟩ := s
  obtain ⟨q, g⟩ := exists_nat_gt (c / ε)
  obtain ⟨q, s⟩ := (s R r (q * Θ) (by positivity)).exists_step (Z := fun q => tw k (R.of N.lat) ⊔ R.van N (one r) ⊤ (q * Θ))
    (fun _ _ _ => sup_le_sup_left (van_level (by gcongr)) _) (fun j => div_pos (mul_pos (R.C j).pos (h.rank_pos _)) (R.C j).γ.pos) ((div_lt_iff₀ e).1 g)
  have x : 0 ≤ q * Θ := by positivity
  obtain ⟨t', d, n, m'⟩ := exists_cols (.of_le n) x
  simp only [Nat.cast_succ, add_one_mul] at s
  exact h.step l m m' n d (((eqn_near (mass_bot x) n).inf (.of_le (le_sup_of_le_right (eqn_le_van (mass_bot x) n (of_mono l))))).trans_lenLe s)

theorem determined_of_thin (g : G.Alike) (l : Y ≤ N.lat) (s : G.Thin 𝒰 N Y k) (k₀ : 0 ≤ k) (p : 0 ≤ Θ) : G.Determined 𝒰 N Y Θ (Θ + b - k) :=
  g.determined l fun R t m n ε e => by
  obtain ⟨c, s⟩ := s
  obtain ⟨q, H, g, g'⟩ := (tendsto_natCast_atTop_atTop.eventually <| ((tendsto_id.atTop_mul_const (r := 1 + Θ) (by positivity)).eventually s).and <|
    (eventually_ge_atTop (20 * (k + 1))).and (eventually_gt_atTop ((c * (1 + Θ) + 1) / ε))).exists
  obtain ⟨S, -, M, M'⟩ := (R.long_rows q).exists_subset R.fine_rows q.cast_nonneg
  obtain ⟨i, H⟩ := LenLe.exists_step (Z := fun i => R.each N (tw k (R.of N.lat)) S ⊤ (q + i * Θ)) (n := q) (c := c * (1 + Θ) + 1)
    ((H R S _ (.of_le M)).mono le_rfl (by rw [id, mul_one_add]; exact le_each))
    (fun _ _ _ _ _ => inf_mono_fun fun _ _ => by gcongr)
    (fun j => div_pos (mul_pos (R.C j).pos (h.rank_pos _)) (mul_pos (R.C j).ρ.pos (R.C j).γ.pos)) (by rw [id]; linarith)
  simp only [Nat.cast_succ, add_one_mul, ← add_assoc] at H
  have le : q ≤ q + i * Θ := le_add_of_nonneg_right (by positivity)
  generalize q + i * Θ = x at H le
  obtain ⟨t', d, n, m'⟩ := exists_cols (x := x) (.of_le n) (by linarith)
  refine (exists_row (E := fun j _ => act (R.eqn ⊥ t' x) (R.of Y) j) h.rank_pos M' q.cast_nonneg ?_ H ((div_lt_iff₀ e).1 g')).imp
    fun r H => h.step l m m' n d H.2
  filter_upwards [R.lies Y, R.fine_rows (k + 1) (by linarith), R.fine_cols (k + 1) (by linarith)] with j y f f' ω r i
  obtain ⟨X, A, B, C, D⟩ := (R.C j).isolates y (n j) ⟨f, f'⟩ ((M j).trans (by linarith)) i ω
  have z (r Θ) := sup_le_sup (twist_le_twist (le_add_of_nonneg_right zero_le_one : k ≤ k + 1) (l (R.i j)))
    ((R.C j).ker_le_van (A := N.ker (R.i j)) (ω := ω) (t := univ) (Θ := Θ) r)
  refine ⟨X, le_inf A (Finset.le_inf fun r' i => ?_), B.trans (sup_le_sup_left (z ..) _), fun r' i n => (D r' i n).trans (z ..)⟩
  obtain rfl | n' := eq_or_ne r' r
  · exact C.trans (sup_le (le_sup_of_le_right (Grid.eqn_le_van _ (by simp; linarith) (n j) ((l _).trans (lat_le_ball _)))) (z ..))
  · exact (D r' i n').trans (z ..)

theorem lenGe_eqn (r : R.Row) (m : AtLeast R.l t u) (n : ∀ j, (R.C j).γ.mass (t j) ≤ u) (i : t ≤ T) (M : AtLeast R.l T (L + b)) (p : 0 ≤ k) (l : u + k ≤ L) :
    (R.row N).LenGe (act (R.eqn ⊥ t u) (R.of N.lat)) (tw k (R.of N.lat) ⊔ R.van N (one r) T L) (k * (L - u) - (b - k) ^ 2 / 2) := by
  have z := mass_bot (R := R) (AtMost.of_le (l := R.l) n).nonneg
  have A := (h.lenGe_row (Θ := L - u) r (by linarith) (M.sdiff (.of_le n)).weaken).shorter (eqn_shorter z n (by simp) fun _ => disjoint_sdiff)
  rw [add_sub_cancel] at A
  have B := lenLe_of_determined (N := N) (p := fun j => (R.C j).γ.pos) (S := one r) (T := ⊤) (inf_le_left (b := R.van N (one r) t (L - k))) (monotone_line (b - u))
    (show u - b ≤ L - k by linarith [h.snd_nonneg]) fun τ e =>
      have ⟨t', d, n', m'⟩ := exists_cols (.of_le n) (posPart_nonneg (τ + (b - u)))
      ⟨_, le_rfl, t', le_top, area_row (.of_le n'), (h.near_row r ((m'.sup m d).weaken (by linarith [le_posPart (τ + (b - u))]))).mono
        (by rw [van_sup', inf_assoc, inf_comm (R.van N _ t' _)]; gcongr _ ⊓ (?_ ⊓ _); exact van_level e.2) le_rfl⟩
  replace B := (((Near.refl _).inf ((h.near_row r m.weaken).mono (inf_le_inf_left _ (van_level (by linarith [h.snd_nonneg]))) le_rfl)).trans_lenLe B).tw k
  rw [integral_line (by linarith [h.snd_nonneg]) (by linarith)] at B
  rw [Scale.tw_inf, tw_van, tw_van, add_sub_cancel] at B
  refine ((A.mono le_rfl (van_mono le_rfl sdiff_le le_rfl)).sub_right
    ((B.mono le_rfl (van_mono (N := N) (s := one r) (t := ⊤) (t' := T) le_rfl le_top le_rfl)).sup_self.mono ?_ le_rfl)).weaken (by linarith)
  refine (inf_le_inf_right _ (eqn_vanishes (N := N) (s := one r) (Θ := L) z n le_rfl (.inr le_rfl))).trans ?_
  rw [← inf_sup_assoc_of_le _ (van_mono le_rfl i le_rfl), inf_comm]

theorem lenGe_each (s : ∀ r : R.Row, (R.row N).LenLe (R.of Y) (tw k (R.of N.lat) ⊔ R.van N (one r) T L) c) (M : AtLeast R.l T (L + b)) (p : 0 ≤ k) (n : ℕ)
    (l : n + 11 * (k + 1) + k ≤ L) : ∃ S : R.RowSet, (∀ j, (R.C j).ρ.mass (S j) ≤ 2 * n) ∧ (R.grid N).LenGe (R.of N.lat)
      (R.each N (R.of Y ⊔ tw k (R.of N.lat)) S T L) (n * (k * (2 * (L - 11 * (k + 1)) - n) - (b - k) ^ 2 - 2 * c)) := by
  induction n with
  | zero => exact ⟨⊥, by simp, (LenGe.zero _ _).weaken (by simp)⟩
  | succ n ih =>
  push_cast at l ⊢
  obtain ⟨S, m, ih⟩ := ih (by linarith)
  obtain ⟨S', d, m', M'⟩ := exists_cols (R := R.swap) (.of_le m) zero_le_two
  have m (j) : (R.C j).ρ.mass (S j ∪ S' j) ≤ 2 * (n + 1) := (Axis.mass_union_le ..).trans (by linarith [m j, m' j])
  obtain ⟨t, i, q, q'⟩ := (M.weaken (y := n + 11 * (k + 1)) (by linarith [h.snd_nonneg])).exists_subset R.fine_cols (by positivity)
  have e : R.each N (R.of Y ⊔ tw k (R.of N.lat)) (S ⊔ S') T L = R.each N _ S T L ⊓ R.each N _ S' T L := funext₂ fun _ _ => inf_union
  refine ⟨S ⊔ S', m, (ih.add (.mono (lenGe_rows (E := fun j _ => act (R.eqn ⊥ t (n + 11 * (k + 1))) (R.of N.lat) j) M' zero_le_two ?_ fun r _ =>
    (h.lenGe_eqn r q' q i M p (by linarith)).sub_right ((s r).sup_self.mono (fun _ _ => inf_le_of_right_le (sup_assoc ..).le) le_rfl)) le_rfl
      (e.le.trans inf_le_right)) (e.le.trans inf_le_left)).weaken (by linarith)⟩
  filter_upwards [R.lies N.lat, R.fine_rows (k + 1) (by linarith), R.fine_cols (k + 1) (by linarith)] with j y f f' ω r i
  obtain ⟨X, A, B, -, D⟩ := (R.C j).isolates y (q j) ⟨f, f'⟩ ((m j).trans (by linarith)) (mem_union_right _ i) ω
  have z (r) := sup_le_sup (le_sup_of_le_right (a := Y (R.i j)) (twist_le_twist (le_add_of_nonneg_right zero_le_one : k ≤ k + 1) (le_refl (N.lat (R.i j)))))
    ((R.C j).ker_le_van (A := N.ker (R.i j)) (ω := ω) (t := T j) (Θ := L) r)
  exact ⟨X, le_inf A (Finset.le_inf fun r' i' => (D r' (mem_union_left _ i') fun e => disjoint_left.1 (d j) i (e ▸ i')).trans (z _)),
    B.trans (sup_le_sup_left (z _) _), fun r' i n => (D r' (mem_union_right _ i) n).trans (z _)⟩

theorem thin (s : G.Seen 𝒰 N Y k) (p : 0 ≤ k) : G.swap.Thin 𝒰 N Y k := by
  obtain ⟨l, c, s⟩ := s
  have a₀ := h.fst_nonneg; have b₀ := h.snd_nonneg
  refine ⟨k * (a + b + 22 * (k + 1)) + ((b - k) ^ 2 + 2 * |c|) + 1, ?_⟩
  filter_upwards [eventually_ge_atTop (11 * (k + 1) + k), eventually_ge_atTop (k * (a * b + (k + 1) ^ 2))] with L g g' R
  obtain ⟨R, rfl⟩ : ∃ R' : Run G 𝒰, R'.swap = R := ⟨R.unswap, rfl⟩
  intro T₀ y m₀
  obtain ⟨T₁, -, m₁, M⟩ := exists_cols (R := R) (x := L + b) m₀ (by linarith)
  rw [swap_grid, swap_van]
  refine .mono ?_ le_rfl (sup_le_sup_left (van_mono (R := R) le_rfl (le_sup_left (b := T₁)) le_rfl) _)
  have m := m₀.sup (.of_le m₁); replace M := M.mono (le_sup_right (a := T₀))
  generalize (T₀ ⊔ T₁ : R.ColSet) = T at m M
  have A := lenLe_of_determined (N := N) (p := fun j => mul_pos (R.C j).ρ.pos (R.C j).γ.pos) (S := ⊤) (T := T) le_rfl (monotone_density a b 0)
    (show 0 ≤ L by linarith) fun τ ⟨e, e'⟩ =>
      have ⟨s, i, n, n'⟩ := (R.long_rows (τ + a)).exists_subset R.fine_rows (by positivity)
      have ⟨t, i', q, q'⟩ := (M.weaken (y := τ + b)).exists_subset R.fine_cols (by positivity)
      ⟨s, i, t, i', area_grid ((AtMost.of_le n).weaken (by simpa using le_posPart _)) ((AtMost.of_le q).weaken (by simpa using le_posPart _)), h.near_grid n' q' m⟩
  have B := (h.lenGe_grid (Θ := L - k) (by linarith) (R.long_rows _) M.weaken).tw k
  rw [tw_van, add_sub_cancel] at B
  obtain ⟨n, n₀, n₁⟩ : ∃ n : ℕ, n ≤ L - (11 * (k + 1) + k) ∧ L - (11 * (k + 1) + k) < n + 1 := ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  obtain ⟨S, -, C⟩ := h.lenGe_each (fun r => ((s R r L (by linarith)).weaken (le_abs_self c)).mono le_rfl (sup_le_sup_left (van_mono le_rfl le_top le_rfl) _)) M p n (by linarith)
  have i := (sup_le_sup_left (van_mono (N := N) (s' := S) le_top (le_refl T) (le_refl L)) (R.of Y ⊔ tw k (R.of N.lat))).trans le_each
  rw [sup_assoc, sup_le_iff] at i
  refine ((((A.mono (le_inf le_rfl lat_le_van) le_rfl).sub_bot B fun _ _ => twist_le _ p).sub_top C i.2).mono (le_inf (of_mono l) i.1) le_rfl).weaken ?_
  rw [intervalIntegral.integral_interval_sub_left (monotone_density ..).intervalIntegrable (monotone_density ..).intervalIntegrable]
  have D := (integral_slice (monotone_density a b 0) (show L - k ≤ L by linarith)).2
  rw [density.eq_1 _ _ _ L, posPart_eq_self.2 (by linarith), posPart_eq_self.2 (by linarith)] at D
  have : k * (L - 11 * (k + 1) - n) ^ 2 ≤ k * (k + 1) ^ 2 := by gcongr k * ?_ ^ 2 <;> linarith
  have : n * ((b - k) ^ 2 + 2 * |c|) ≤ L * ((b - k) ^ 2 + 2 * |c|) := by gcongr; linarith
  have : 0 ≤ k * (k + 1) ^ 2 := by positivity
  linarith

theorem determined_cols (g : G.swap.Alike) (s : G.Seen 𝒰 N Y k) (k₀ : 0 ≤ k) (p : 0 ≤ Θ) : G.swap.Determined 𝒰 N Y Θ (Θ + a - k) :=
  h.swap.determined_of_thin g s.1 (h.thin s k₀) k₀ p

theorem divisible_row (s : G.Seen 𝒰 N Y k) (p : 0 ≤ k) (i : k ≤ Θ) (r : R.Row) (m : AtLeast R.l T (Θ + b - k)) :
    R.of Y ⊓ R.van N (one r) T k ≼[R.row N] tw k (R.of N.lat) ⊔ R.van N (one r) T Θ := by
  refine (h.purity_row (fun _ _ => le_sup_right) (of_mono (s.sup p).1) i m fun τ ⟨e, e'⟩ => ?_).mono (inf_le_inf_right _ fun _ _ => le_sup_left) le_rfl
  obtain ⟨t, i, q, q'⟩ := (m.weaken (y := τ + b - k)).exists_subset R.fine_cols (by linarith [h.snd_nonneg])
  exact ⟨t, i, .of_le q, (h.determined_rows (s.sup p) (p.trans e)).near (s.sup p).1 r q'⟩

theorem divisible {S : R.RowSet} (g : G.swap.Alike) (s : G.Seen 𝒰 N Y k) (p : 0 ≤ k) (i : k ≤ Θ) (m : AtLeast R.l S (Θ + a - k)) (m' : AtLeast R.l T (Θ + b - k))
    (M : AtMost R.l T y) : R.of Y ⊓ R.van N S T k ≼[R.grid N] tw k (R.of N.lat) ⊔ R.van N S T Θ := by
  replace s := s.sup p
  refine (h.purity (fun _ _ => le_sup_right) (of_mono s.1) i m m' fun τ ⟨e, e'⟩ => ?_).mono (inf_le_inf_right _ fun _ _ => le_sup_left) le_rfl
  obtain ⟨s', i, n, n'⟩ := (m.weaken (y := τ + a - k)).exists_subset R.fine_rows (by linarith [h.fst_nonneg])
  obtain ⟨t, i', q, q'⟩ := (m'.weaken (y := τ + b - k)).exists_subset R.fine_cols (by linarith [h.snd_nonneg])
  exact ⟨s', i, t, i', .of_le n, .of_le q, (h.determined_cols g s p (p.trans e)).near_grid (h.determined_rows s (p.trans e)) s.1 n' q' M⟩

end Grids.Plain
end RankTwoForms.Component
