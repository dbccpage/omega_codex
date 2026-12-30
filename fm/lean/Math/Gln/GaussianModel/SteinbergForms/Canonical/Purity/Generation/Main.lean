import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.MinimalFibres
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.GeneralSection

namespace SteinbergForms.Canonical.Folding
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open RankTwoForms.Heights (Nearly)
open Filling.Divisor (deg)
open Tame (wt)
open Finset (univ)
variable [SteinbergRankThree.Datum] {n m N : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {s : Scales} {S V : Set Site} {e k w δ ε η θ : ℝ}

namespace Generate

theorem small {f g : ℝ → ℝ} (l : f 0 < g 0) (a : ContinuousAt f 0 := by fun_prop) (b : ContinuousAt g 0 := by fun_prop) : ∀ᶠ x in 𝓝[>] 0, f x < g x :=
  nhdsWithin_le_nhds (a.eventually_lt b l)

theorem exists_pos {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, p x) : ∃ x > 0, p x := (eventually_mem_nhdsWithin.and h).exists

@[fun_prop] theorem continuous_size : Continuous (size Y s) := by
  unfold size; simpa only [Y.rk_frame, level_eq, add_zero] using! continuous_const.mul (Filling.Divisor.continuous_volume (s.div (n := n) 1) 0)

theorem size_mono (l : k ≤ w) : size Y s k ≤ size Y s w := by
  simpa only [size, Y.rk_frame] using mul_le_mul_of_nonneg_left (Filling.Divisor.volume_le (Filling.Divisor.deg_le (s.div_mono (v := fun _ => k) fun _ => l))) Y.unit_pos.le

def Spans {U} (A : Fin N → Net X s U m N k δ η) : Prop :=
  gens (twist (η * k) (R Y s ((n + 1) * N * k))) (univ.sup fun h => im Y s (n * N * k) _ (A h).P) ≤ η * size Y s k

set_option maxHeartbeats 800000 in
theorem eventually_serves (packs : X.Packs s.div) (values : Values X s) (deep : Deep X s) (pN : 0 < N) (pk : 0 < k) (pw : 0 < w) (pε : 0 < ε) (le : 2 * ε ≤ δ) (one : δ ≤ 1) (pθ : 0 < θ)
    (arrays : ∀ η > 0, ∀ S : Set Site, S.Countable → ∃ U, U.Countable ∧ Disjoint S U ∧ ∃ A : Fin N → Net X s U m N k δ η, Spans A) (cS : S.Countable)
    (eq : 2 * ε * w + w = k + δ * k) (ratio : size Y s ((1 + 6 * ε) * w) / size Y s (k + δ * k) - 1 < δ / 2)
    (few : m * (size Y s (n * N * k + (1 + 4 * ε) * w) - size Y s (n * N * k + w)) < e) :
    ∀ᶠ η in 𝓝[>] 0, ∃ (V U U' : _) (M : Metric Y s V (n * N * k) (n * N * k + w - k)) (A : Net X s U m N k δ η) (C : Fin N → Net X s U' m N k δ η),
      Nonempty (Line X V M.B (fun _ => (1 + 4 * ε) * w) M.ν (2 * ε * w)) ∧ M.Serves A θ e (2 * δ) ∧ (∀ j, M.Serves (C j) θ e (2 * δ)) ∧ Spans C ∧ (S ∪ U ∪ U').Countable ∧
        Disjoint (Y.sites ∪ S) (U ∪ U' ∪ V) ∧ Disjoint (U ∪ U') V ∧ Disjoint U U' := by
  have pδ : 0 < δ := by linarith
  have wide : k ≤ n * N * k := le_mul_of_one_le_left pk.le (mod_cast Nat.mul_pos (NeZero.pos n) pN)
  have wide' : k ≤ N * k := le_mul_of_one_le_left pk.le (mod_cast pN)
  have kw : k ≤ w := by nlinarith
  have δk : δ * k ≤ k := by nlinarith
  have pεw := mul_pos pε pw
  obtain ⟨d, pd, lines⟩ := deep w pw ε pε
  obtain ⟨Θ, lθ, depth⟩ := ((eventually_ge_atTop θ).and ((tendsto_id.const_div_atTop (2 * d)).eventually_le_const (half_pos pδ))).exists
  have pΘ := pθ.trans_le lθ
  obtain ⟨J, big⟩ := exists_lt_nsmul (mul_pos pθ pδ) Θ
  let C : ℝ := (1 + Fintype.card (Bool × Fin N) * (2 * m + 3)) ^ J
  filter_upwards [self_mem_nhdsWithin, small (f := (C * · * k)) (g := fun _ => Θ) (by simpa), small (g := fun _ => Θ * δ)
    (f := fun η => Θ * (2 * d / Θ + (size Y s ((1 + 6 * ε) * w) / size Y s (k + δ * k) - 1) + 2 * (C * η)) + 2 * (C * η * k)) (by simp only [id] at depth; nlinarith),
    small (f := fun η => m * (size Y s (n * N * k + (1 + 4 * ε) * w) - size Y s (n * N * k + w) + η * size Y s k) + η * size Y s k) (g := fun _ => e) (by linarith)] with η (pη : 0 < η) shallow full few
  obtain ⟨U, apart, H⟩ := Scalar.exists_pairwise_disjoint (I := Fin J × Bool) (p := fun _ U => U.Countable ∧ Disjoint (Y.sites ∪ S) U ∧ ∃ A : Fin N → Net X s U m N k δ η, Spans A) fun _ R r =>
    have ⟨U, c, d, h⟩ := arrays η pη _ (r.union (Y.countable.union cS)); ⟨U, c, d.mono_left le_sup_left, c, d.mono_left le_sup_right, h⟩
  choose cU dU A spans using H
  have dY (j) : Disjoint Y.sites (U j) := (dU j).mono_left le_sup_left
  obtain ⟨T, cT, dT, lS, lU⟩ : ∃ T : Set Site, T.Countable ∧ Disjoint Y.sites T ∧ S ⊆ Y.sites ∪ T ∧ ∀ j, U j ⊆ T := ⟨S \ Y.sites ∪ ⋃ j, U j,
    (cS.mono Set.sdiff_subset).union (Set.countable_iUnion cU), Set.disjoint_sdiff_right.union_right (Set.disjoint_iUnion_right.2 dY),
    Set.sdiff_subset_iff.1 le_sup_left, fun j => (Set.subset_iUnion U j).trans le_sup_right⟩
  have slid : ∀ᶠ ρ in 𝓝 0, ∀ j h, (A j h).SlidingConclusion (n * N * k + w - k) (4 * ρ) := (Continuous.tendsto' (f := (4 * ·)) (by fun_prop) (0 : ℝ) 0 (by simp)).eventually <|
    eventually_all.2 fun j => eventually_all.2 fun h => (A j h).eventually_slidingConclusion (cU j) (dY j) ⟨by linarith, by linarith⟩ (mul_pos pη (size_pos Y s pk))
  obtain ⟨ρ, pρ, slid, full, few⟩ := exists_pos ((slid.filter_mono nhdsWithin_le_nhds).and ((small (g := fun _ => Θ * δ)
    (f := fun ρ => Θ * (5 * ρ + 2 * d / Θ + (size Y s ((1 + 6 * ε) * w) / size Y s (k + δ * k) - 1) + 2 * (C * η)) + 2 * (C * η * k)) (by linarith)).and (small (g := fun _ => e)
    (f := fun ρ => m * (size Y s (n * N * k + (1 + 4 * ε) * w) - (1 - 4 * ρ) * size Y s (n * N * k + w) + η * size Y s k) + η * size Y s k) (by linarith))))
  obtain ⟨L, B, b, κ, dL, base, expr, gen⟩ := lines ρ pρ _ (Y.countable.union cT)
  obtain ⟨V, Z, q, ν, t, dV, pν, top, ⟨ℓ⟩, triv, twig⟩ := exists_thinCell (α := (Fin J × Bool) × Fin N × Fin (m + 1)) (A := fun i => (A i.1 i.2.1).family i.2.2) (β := n * N * k)
    packs values base expr gen cT dL dT (fun i => have h := (A i.1 i.2.1).spec i.2.2; ⟨h.2.1.mono ((Net.subset ..).trans (lU _)), h.2.2.1⟩) pw pε pρ pd.le pΘ (by linarith)
  rw [eq] at twig; obtain ⟨twig⟩ := twig
  obtain ⟨j, I, i, o, near, flat⟩ := twig.exists_plateau (β := Bool × Fin N) (U := fun j => ⋃ b, U (j, b)) (δ := ν * θ * δ) (fun j x => ⟨_, A (j, x.1) x.2⟩)
    (fun j x => Set.subset_iUnion (fun b => U (j, b)) x.1) (fun _ => Set.countable_iUnion fun _ => cU _) (fun _ => Set.disjoint_iUnion_right.2 fun _ => dY _) ℓ.corank pη.le pk.le pΘ.le
    ⟨by positivity, by linarith⟩ (by rw [nsmul_eq_mul] at big; linear_combination ν * big)
  obtain ⟨O, o, lO, dO, new⟩ : ∃ O, Lies (Y.sites ∪ O) I ∧ O ⊆ T ∧ Disjoint S O ∧ ∀ b, U (j, b) ⊆ T \ O := ⟨_, o, by simp only [Set.iUnion_subset_iff]; exact fun _ _ _ => lU _,
    by simp only [Set.disjoint_iUnion_right]; exact fun _ _ _ => (dU _).mono_left le_sup_right,
    fun b => Set.subset_sdiff.2 ⟨lU _, by simp only [Set.disjoint_iUnion_right]; exact fun _ l _ => apart (by simp [l.ne'])⟩⟩
  obtain ⟨W, M, lW, dW, rfl, rfl, serves⟩ := twig.exists_metric (m := m) (N := N) (η := η) (X := X) (u := n * N * k + w - k) (t := t - k) (δ := δ) (by rwa [add_sub_cancel, sub_add_cancel])
    (dT.union_left dV.symm) cT lO i o pν ℓ.corank (by linarith) pθ lθ (le_trans (by linear_combination ν * full) 
      (twig.long (e := C * η) i (Lies.mono o (sup_le_sup_left lO _)) (near.mono le_rfl (mul_le_mul_of_nonneg_left (size_mono (by nlinarith)) (by positivity))) shallow))
  have all (b h) : M.Serves (A (j, b) h) θ e (2 * δ) := (serves _ (new b) (slid (j, b) h) (fun a => ⟨((j, b), h, a), rfl⟩) (flat (b, h))).imp fun _ h =>
    ⟨fun a => ⟨(h.1 a).1, (h.1 a).2.1, (h.1 a).2.2.trans (mul_le_mul_of_nonneg_left few.le pν.le)⟩, h.2⟩
  exact ⟨W, _, _, M, A (j, false) ⟨0, pN⟩, A (j, true), line_pull ℓ (φ := 1) M.countable lW M.fam (Bop.On.one (K := K)) (by simp) le_rfl le_rfl, all .., all _, spans _,
    (cS.union (cU _)).union (cU _), ((dU _).union_right (dU _)).union_right ((M.disjoint.union_left dW).mono_left (sup_le le_sup_left fun x m => (lS m).imp_right (Set.mem_sdiff_of_mem · (dO.notMem_of_mem_left m)))),
    dW.mono_left (sup_le (new _) (new _)), apart (by simp)⟩

variable (Y s) in
theorem exists_scale (pN : 0 < N) : ∃ C > 0, ∀ w > 0, ∀ k ∈ Set.Ioc w (2 * w), ∀ γ > 0, ∃ e > 0, ∀ {S V B κ P d θ ν}, Fam Y V B → V.Countable → Set.Countable S → Disjoint (Y.sites ∪ S) V →
    Form Y s (N * k - k) κ → Form Y s (N * k) P → (∀ y, (κ y).On V ∧ (P y).On V) → 0 < θ → 0 < ν → letI a := (n + 1) * N * k
      Nearly d (ν * e) (im Y s a (a + (N * k - k)) κ) (im Y s (a - k) (a + (N * k - k)) P ⊔ sub (sec Y s _ B)) →
        ∃ W A f, W.Countable ∧ V ⊆ W ∧ Disjoint S W ∧ Fam Y W A ∧ (∀ y, (Bop.val (P y)).preimage (B y) ≤ A y ∧ (f y).On W) ∧ Base Y A (deg (level s n (C * w))) (deg (level s n w)) f ∧
          (Y.gauss.mean fun y => dep (θ - d) (κ y).lattice (sub (B y))) ≤ (Y.gauss.mean fun y => dep θ (f y).lattice (sub (A y))) + θ * (ν * γ) := by
  obtain ⟨⟨i, low⟩, j, high⟩ := And.intro (Finite.exists_min s.scale) (Finite.exists_max s.scale)
  have pi := s.pos i; have pj := s.pos j; have pn := NeZero.pos n
  refine ⟨n * (2 * (s.scale j * ((n + 1) * N * 2))) / s.scale i, by positivity, fun w w₀ k ⟨lt, le⟩ γ pγ => ?_⟩
  have px := mul_pos pi (sub_pos.2 lt)
  have pk := w₀.trans lt
  obtain ⟨e, pe, few⟩ := exists_pos_mul_lt (mul_pos pγ (Y.rk_frame_pos (Tame.ample_wt px))) (n ^ 2 : ℝ)
  refine ⟨e, pe, fun {S V B κ P d θ ν} b cV cS far hκ hP o pθ pν near => ?_⟩
  have wide : k ≤ (n + 1) * N * k := le_mul_of_one_le_left pk.le (mod_cast Nat.mul_pos n.succ_pos pN)
  have form : Form Y s (N * k - k) (pw d * κ) := ⟨((hκ.1.vanishes.vanishes_power_mul d).mono (by simpa using near.depth)).integral, Off.pw.mul hκ.2⟩
  have go {w f} (h : Form Y s w f) (u t) (l : w ≤ t - u) : Takes Y f (level s n u) (level s n t) := ⟨by rw [level_sub]; exact (h.mono l).1, h.2⟩
  have eq := Y.gauss.mean.congr_ae (f := fun y => dep θ ((pw d * κ : Y.Pt → Bop K) y).lattice (sub (B y))) (g := fun y => dep (θ - d) (κ y).lattice (sub (B y))) (hκ.ae.mono fun y i =>
    by rw [Pi.mul_apply, FilledFibreForms.lattice_power_mul, dep_twist near.depth i])
  rw [← eq]
  have same (u t) (l : N * k - k ≤ t - u) : im Y s u t (pw d * κ) = twist d (im Y s u t κ) := by rw [im, op, (hκ.acts u t l).act_power_mul, act_comp]; simp
  have deep := near.twist_left
  rw [← same _ _ (by linarith)] at deep
  refine exists_base (e := ν * e) (z := s.scale j * ((n + 1) * N * k)) (a := (s.scale · * ((n + 1) * N * k))) (u := (s.scale · * ((n + 1) * N * k - k)))
    (t := (s.scale · * ((n + 1) * N * k + (N * k - k)))) (f := pw d * κ) (P := P) b cV cS far (go form ((n + 1) * N * k) ((n + 1) * N * k + (N * k - k)) (by linarith))
    (go hP ((n + 1) * N * k - k) ((n + 1) * N * k + (N * k - k)) (by linarith)) (fun y => ⟨(Bop.on_power ..).mul (o y).1, (o y).2⟩) deep px (fun x => ?_) pθ (by linear_combination ν * few)
  have := s.pos x
  clear deep near same eq go form
  simp only [Scales.div, Filling.Divisor.deg_std]
  refine ⟨by positivity, mul_nonneg this.le (sub_nonneg.2 wide), by nlinarith [high x], by nlinarith [low x], ?_⟩
  calc _ ≤ n * (s.scale j * ((n + 1) * N * (2 * w)) + s.scale j * ((n + 1) * N * (2 * w))) := by have := high x; gcongr
    _ = s.scale i * (n * (2 * (s.scale j * ((n + 1) * N * 2))) / s.scale i * w) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (low x) (by positivity)

set_option maxHeartbeats 400000 in
theorem exists_based (packs : X.Packs s.div) (values : Values X s) (deep : Deep X s) (arrays : Arrays X s) : ∃ C > 0, ∀ w > 0, ∀ θ > 0, ∀ γ ∈ Set.Ioc 0 1, Based X s w (C * w) θ γ := by
  obtain ⟨N, pN, arrays⟩ := arrays
  obtain ⟨C, pC, scale⟩ := exists_scale Y s pN
  refine ⟨C, pC, fun x px Θ pΘ γ ⟨pγ, one⟩ S cS => ?_⟩
  obtain ⟨k, lk, hk⟩ := exists_between (show x < (1 + γ) * x by nlinarith)
  have pk := px.trans lk
  have cs := continuous_size (Y := Y) (s := s)
  obtain ⟨E, pE, finish⟩ := scale x px k ⟨lk, by nlinarith⟩ _ (half_pos pγ)
  obtain ⟨δ, pδ, δ₁, δγ, thin, wide, few⟩ := exists_pos <| (small (f := id) (g := 1) one_pos).and <| (small (f := (4 * ·)) (g := fun _ => γ / 4) (by simpa)).and <|
    (small (f := (· * k)) (g := fun _ => γ * x) (by simp [pγ, px])).and <| (small (f := fun δ => k + 2 * δ * k) (g := fun _ => (1 + γ) * x) (by simpa)).and <|
    small (f := fun δ => N * (2 * δ + size Y s (n * N * k + δ * k) - (1 - 4 * δ) * size Y s (n * N * k))) (g := fun _ => E) (by simpa) (by generalize size Y s = σ at cs ⊢; fun_prop)
  obtain ⟨m, arrays⟩ := arrays k pk δ pδ
  obtain ⟨θ, pθ, shallow⟩ := exists_pos_mul_lt (show 0 < Θ * (γ / 4) by positivity) (N + 1)
  obtain ⟨e, pe, rank⟩ := exists_pos_mul_lt pδ (m + 1)
  let w (ε : ℝ) := (k + δ * k) / (2 * ε + 1)
  have cont : ContinuousAt w 0 := by fun_prop (disch := simp)
  have w₀ : w 0 = k + δ * k := by simp [w]
  obtain ⟨ε, pε, le, ratio, slack, few, wide⟩ := exists_pos <| (small (f := (2 * ·)) (g := fun _ => δ) (by simpa)).and <|
    (small (f := fun ε => size Y s ((1 + 6 * ε) * w ε) / size Y s (k + δ * k) - 1) (g := fun _ => δ / 2) (by
      simpa only [w₀, mul_zero, add_zero, one_mul, div_self (size_pos Y s (show 0 < k + δ * k by positivity)).ne', sub_self] using half_pos pδ) (by generalize size Y s = σ at cs ⊢; fun_prop)).and <|
    (small (f := fun ε => m * (size Y s (n * N * k + (1 + 4 * ε) * w ε) - size Y s (n * N * k + w ε))) (g := fun _ => e) (by simpa) (by generalize size Y s = σ at cs ⊢; fun_prop)).and <|
    (small (f := fun ε => N * (2 * δ + size Y s (n * N * k + w ε - k) - (1 - 4 * δ) * size Y s (n * N * k))) (g := fun _ => E) (by rwa [w₀, add_sub_assoc (n * N * k), add_sub_cancel_left])
      (by generalize size Y s = σ at cs ⊢; fun_prop)).and <|
    small (f := fun ε => (1 + 4 * ε) * w ε) (g := fun _ => (1 + γ) * x) (by rw [w₀]; nlinarith)
  have pw : 0 < w ε := by positivity
  have eq : 2 * ε * w ε + w ε = k + δ * k := by simp only [w]; field_simp
  generalize w ε = v at *
  obtain ⟨η, pη, ⟨V, U, U', M, A, B, ⟨ℓ⟩, one, all, spans, c, d₁, d₂, d₃⟩, lθ, few, long⟩ := exists_pos <|
    (eventually_serves packs values deep pN pk pw pε le.le δ₁.le pθ arrays cS eq ratio slack).and <| (small (f := (· * k)) (g := fun _ => θ) (by simpa)).and <|
    (small (f := fun η => η * size Y s k + N * (2 * δ + size Y s (n * N * k + v - k) - (1 - (2 * (2 * δ) + (m + 1) * η + η)) * size Y s (n * N * k))) (g := fun _ => E) (by linarith)).and <|
    small (f := fun η => 2 * (2 * δ) + (m + 1) * η) (g := fun _ => γ / 4) (by linarith)
  have p := mul_pos pη pk
  have pν := M.pos
  obtain ⟨W, κ, cW, lW, dW, on, form, length, near⟩ := one.exists_nearly all ((nearly_of_gens spans p.le (lat_le_ball _)).mono lθ.le le_rfl) c d₁ d₂ d₃ pk.le p lθ.le (by positivity)
  obtain ⟨T, Z, f, cT, lT, dT, fam, hf, base, short⟩ := finish (M.fam_ker.mono lW) cW cS dW form (A.form_P (d₁.mono le_sup_left (le_sup_of_le_left le_sup_left))) on pΘ pν
    (near.mono le_rfl (by grw [rank, few]))
  refine ⟨T, Z, M.ν, f, dT, ⟨pν, line_pull ℓ cT (lW.trans lT) fam (M.on.mono (lW.trans lT)) (fun y => le_trans (Lin.Map.image_le_iff.1
    (Atom.image_le_self ((A.on_P y).mono (d₂.mono_left le_sup_left).subset_compl_right) (M.fam_ker.on y))) (hf y).1) (fun _ => wide.le) ?_, (hf · |>.2), base⟩, ?_⟩
  · have : k ≤ v := le_of_mul_le_mul_left (a := 2 * ε + 1) (by linear_combination k * le - eq) (by positivity)
    linarith
  have room : θ ≤ Θ - (N + 1) * θ := by nlinarith [N.cast_nonneg (α := ℝ)]
  have convex := Y.gauss.mean.mono_ae (form.ae.mono fun y i => dep_convex i (M.ker y) pθ.le room)
  rw [Weight.const_mul, Weight.const_mul] at convex
  have := pθ.trans_le room
  grw [← length, long, short] at convex
  exact le_of_mul_le_mul_left (by linear_combination convex + M.ν * θ * shallow + (by positivity : 0 ≤ (N + 1) * θ * (γ / 4) * (M.ν * θ))) pθ

end Generate

theorem broad (packs : X.Packs s.div) (values : Values X s) (deep : Deep X s) (arrays : Arrays X s) (powers : Powers X s) : Broad X s := fun k pk ε pε => by
  obtain ⟨C, pC, based⟩ := Generate.exists_based packs values deep arrays
  obtain ⟨m, pm, big⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (C / ε) ε))).exists
  have p : (0 : ℝ) < m := mod_cast pm
  have h := powers _ (div_pos pk p) _ (by positivity) _ (mul_pos pε pk) _ (div_pos pε p) (based _ (div_pos pk p) _ (mul_pos pε pk) _ ⟨div_pos pε p, (div_le_one p).2 (le_of_max_le_right big)⟩) m pm
  simp only [mul_div_cancel₀ _ p.ne'] at h
  refine fun S c => have ⟨U, B, b, κ, d, ⟨x, y, z, r, i, l⟩, long⟩ := h S c; ⟨U, B, b, κ, d, ⟨x, y, z, r, i, fun u le => l u (le_trans ?_ le)⟩, long⟩
  refine Filling.Divisor.deg_le (s.div_mono fun _ => ?_)
  grw [(div_le_iff₀ pε).1 (le_of_max_le_left big)]; apply le_of_eq; field_simp

end SteinbergForms.Canonical.Folding
