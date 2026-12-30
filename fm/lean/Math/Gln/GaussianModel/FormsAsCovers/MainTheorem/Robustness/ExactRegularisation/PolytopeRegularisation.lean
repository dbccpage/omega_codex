import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.NearlyBijectiveScalar
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.PolytopeVertices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Rounding

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Tests.Filtration Finset Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg)
open Language.Thick (coh)
open Products.Lat (Divides conv unit)
open Covers (total Respects)
open Hodge (gaugeOf)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] {k : Deg H}

theorem Plan.add_mem (p : Plan) {u t} (i : u ∈ p.rows) (j : t ∈ p.rows) : u + t ∈ Set.Icc 0 1 := by
  obtain ⟨⟨a, b⟩, c, e⟩ := And.intro (p.rows_mem u i) (p.rows_mem t j)
  constructor <;> linarith only [a, b, c, e, p.le]

theorem thinAt_down {y θ θ' : ℝ} {h : Deg H} (nef : h ∈ (Y.all.rich H).nef) (one : 1 ≤ y) (pos : 0 ≤ θ) (le : θ ≤ θ' * y) (top : θ' ≤ 1) (E : Y.Cx H) :
    thinAt h θ E ≤ cost d 1 * ((1 + cost d 1) * thinAt (y • h) θ' E) ∧ size h E ≤ cost d 1 * size (y • h) E := by
  have y0 := one_pos.trans_le one; have := cost_twist_constant_pos d 1; have n := (Y.all.rich H).nef.smul_mem y0.le nef
  have u : Dom (Y.all.rich H) ((1 : ℝ) • y • h) h := (Dom.of_abs (x := 1) nef (abs_one.trans_le one)).congr
  refine ⟨(thin_le n u ..).trans ?_, size_le n u E⟩
  grw [← thinAt_mono n ((div_le_iff₀ y0).2 le) (le_add_of_nonneg_of_le (by positivity) top), thinAt, smul_smul, div_mul_cancel₀ _ y0.ne']

def LosesLittle (k : Deg H) (Q : Y.Cx H) (θ x : ℝ) : Prop := ∀ ⦃e : Deg H⦄ ⦃σ⦄, IsConvex e.1 → Dom (Y.all.rich H) (θ • k) e → σ ∈ Y.all.sec e → 1 - θ ≤ ‖Y.fn σ‖ → loss k e (Y.all.of e σ) Q ≤ x

structure IsKept {J : Type} {M : Bool → Y.Mod H} (T : Rel M) (k : Deg H) (φ : ℝ → J → X.F) (x₀ : ℝ → Subring.center Y.Ring) (η : ℝ) (a : Deg H) : Prop where
  graph (j) : projectionDefect Rk j (T a) ≤ .ofReal η
  letter : ∀ t ∈ (plan d).steps, ∀ j, defect T a (a + t • k) (Y.all.of (t • k) (fixed Y (φ t j) * x₀ t)) ≤ .ofReal η

def HasCorners {κ : Type} {n} (ψ : κ → X.E n) (V : P → ℝ) : Prop := IsConvex V ∧ ∀ p, IsGreatest (.range fun j => X.val n p (ψ j)) (V p)

def AreWords {κ J : Type} [Fintype κ] {n : ι → ℕ} (ψ : ∀ i, κ → X.E (n i)) (φ : ι → ℝ → J → X.F) : Prop := ∀ t ∈ (plan d).steps, ∀ j, ∃ c : κ → ℚ,
  0 ≤ c ∧ (∑ k, c k : ℚ) = t ∧ ∀ i, φ i t j = (X.chart (n i)).x (∑ k, c k • ψ i k)

set_option maxHeartbeats 2000000 in
theorem exists_polytope {κ : Type} [Fintype κ] [Nonempty κ] {V : ι → P → ℝ} {c : ι → ℕ} {ψ : ∀ i, κ → X.E (c i)} (poly : ∀ i, HasCorners (ψ i) (V i)) :
    ∃ (J : Type) (_ : Fintype J) (φ : ι → ℝ → J → X.F), AreWords ψ φ ∧ (∀ i, ∀ t ∈ (plan d).steps, ∀ j, φ i t j ∈ Link.monomials X (t • V i)) ∧
    ∀ δ > 0, ∀ᶠ η in 𝓝[>] 0, ∀ i₀ {Y : X.Over} {H} {h e : Deg H} {F : Y.Cx H} {Q : Bool → Y.Cx H} {T : Rel (rowsOf <| Q ·)} {x₀ : ℝ → Subring.center Y.Ring} {D free}, letI k := ratioOf d • h
      X.IsBig H → ∀ am : IsAmple (Y.all.rich H) k, IsConvex e.1 → (k - e).1 = V i₀ → (∀ Z ∈ D, 0 ≤ Z) → IsFine ∅ k F → (sitesOn Y H free).Keeps T →
      (∀ j, IsQuotient (frame Y am) F (Q j) ∧ (Values.kind Y H D).Has k (Q j) ∧ size k (Q j) ≤ 1) →
      (∀ t ∈ (plan d).steps, (x₀ t).1 ∈ Y.all.sec ↑(t • e) ∧ ∀ j, ∀ n ∈ range (d + 1),
        isoError ((coh 0 (Q j)).act (n • k) (n • k + t • e) (Y.all.of (t • e) (x₀ t))) + (irreg (Q j) (n • k) + irreg (Q j) (n • k + t • e)) ≤ η) →
      ∃ (N : (plan d).rows → Bool → Y.flat.Mod H) (R : ∀ t i, Rounding (Y.flat.all.axes H) {a | Dom (Y.flat.all.rich H) ((d + 1 : ℝ) • h) a} (N t i)),
        (∀ i a, Dom (Y.all.rich H) ((d + 1 : ℝ) • h) a → (Q i).obj.chi a = ∑ t : (plan d).rows, (plan d).coef t * (R t i).cx.obj.chi a) ∧
        (∀ t i, IsFine D ((d + 1 : ℝ) • h) (R t i).cx ∧ Frame.Within h (Frame.coneLimitCostConstant d (cost d 1 * ((plan d).cost d * cost d (ratioOf d)))) (R t i).cx (Q i)) ∧
        ∀ t, ∃ U : Rel (N t), ∀ a, Dom (Y.all.rich H) k a → ((∀ u ∈ (plan d).rows, letI c := (u + t) • k + a; IsKept T k (φ i₀) x₀ η c ∧ ∀ j, irreg (Q j) c ≤ η) → ∀ i, projectionDefect Rk i (U a) ≤ .ofReal δ) ∧
          ∀ {g b θ θ' ε f}, IsAmple (Y.all.rich H) g → Dom (Y.all.rich H) k g → θ ∈ Set.Icc 0 1 → θ' < θ → 0 ≤ ε → (∀ j, LosesLittle k (Q j) θ (ε * η)) →
            (∀ u ∈ (plan d).rows, Respects (N := total (rowsOf <| Q ·)) g T θ (ε * η) ((u + t) • k + a) ((u + t) • k + b) f) → Respects (N := total (N t)) g U θ' (ε * δ) a b f := by
  classical
  choose cv top using poly
  obtain ⟨K, _, axes⟩ := exists_system X
  choose! r rat using (plan d).rational
  choose! φ word inside divides using fun i t m => words_divide (.id _) (cv i) (top i) (r t) (Rat.cast_pos.1 (((plan d).steps_mem t m).1.trans_eq (rat t m).symm))
  simp +contextual only [rat, AddMonoidHom.id_apply] at inside divides
  let J := Fin ((d + 1) ^ (Fintype.card κ + 1)) → κ
  refine ⟨J, inferInstance, fun i t j => (X.chart (c i)).x (φ i t j), fun t m j => ?_, fun i t m j => ⟨fun g => (X.chart _).smul_x g _,
    fun Y => Products.Lat.unit_mem Y fun p => inside i t m _ _ (fun k => (top i p).2 ⟨k, rfl⟩) j⟩, fun δ₀ pos => ?_⟩
  · have z := Rat.cast_pos.1 (((plan d).steps_mem t m).1.trans_eq (rat t m).symm)
    refine ⟨fun k => ∑ i with j i = k, r t / ((d + 1) ^ (Fintype.card κ + 1) : ℕ), fun _ => by dsimp only [Pi.zero_apply]; positivity, ?_, fun i => congrArg _ ?_⟩
    · dsimp only; rw [sum_fiberwise univ j fun _ => r t / _, sum_const, card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), rat t m]
    rw [word i t m, ← sum_fiberwise univ j]
    exact sum_congr rfl fun k _ => (sum_congr rfl fun _ e => by rw [(mem_filter.1 e).2]).trans sum_smul.symm
  obtain ⟨δ, δ0, less⟩ := exists_pos_mul_lt pos (4 * (plan d).C)
  obtain ⟨M, card⟩ : ∃ M, Fintype.card (J × Option K) = M := ⟨_, rfl⟩
  obtain ⟨n, long⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M * (2 * cost d 2))).eventually_le_const (u := δ / 2) (by simpa)).exists
  have c₁ := cost_twist_constant_pos d (M * n + 3); have c₂ := cost_twist_constant_pos d 2
  have tiny (c : ℝ) {δ} (z : 0 < δ) : ∀ᶠ η in 𝓝[>] 0, c * η ≤ δ := ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul c).eventually_le_const (by simpa)
  filter_upwards [Ioc_mem_nhdsGT δ0, tiny M (half_pos δ0), tiny (6 * (M * n) * cost d (M * n + 3) * (2 * (d + 1) + 2)) δ0, tiny ((plan d).C * (2 * cost d (M * n + 3) + 1)) pos]
    with η ⟨η0, l₁⟩ l₂ l₃ l₄ i₀ Y H h e F Q T x₀ D free big am ce eq nonneg fine keeps good near
  specialize cv i₀; specialize divides i₀
  obtain ⟨k, hk⟩ : ∃ k, ratioOf d • h = k := ⟨_, rfl⟩
  revert am; rw [hk] at eq fine near ⊢; intro am good
  have nef : k ∈ (Y.all.rich H).nef := am.nef
  have t0 t i := ((plan d).steps_mem t i).1.le
  have dom t i : Dom (Y.all.rich H) k (t • e) := (((Dom.of_nef (A := Y.all.rich H) (g := e) ce (show IsConvex (k - e).1 from eq ▸ cv)).smul (t0 t i)).of_le (y := 1) nef
    (by linarith only [((plan d).steps_mem t i).2, (plan d).le])).congr
  have system t (i : t ∈ (plan d).steps) : ∃ y : Option K → _, Divides Y y (t • e.1) ((d + 1 : ℝ)⁻¹ • t • e.1) ∧ y none = x₀ t ∧
      ∀ l j, loss k (t • e) (Y.all.of (t • e) (y l)) (Q j) ≤ (2 * (d + 1) + 2) * η := by
    obtain ⟨z, div⟩ := axes Y (Divisors.smul_mem (t0 t i) ce)
    choose m le using fun l => exists_multiple Q η0 (Y.all.of (t • e) (z l)) (near t i).2
    refine ⟨_, divides_add div (near t i).1 m, rfl, Option.rec (fun j => ?_) fun l j => ?_⟩
    · grw [Option.elim_none, loss_eq_sum, sum_le_card_nsmul _ _ η fun n m => (Frame.lossAt_le_irreg ..).trans ((near t i).2 j n m), card_range, nsmul_eq_mul]
      gcongr; norm_cast; omega
    have e := of_total (g := t • e) fun _ : Fin (m l) => (near t i).1
    simp only [sum_const, card_fin] at e
    refine le_trans (le_of_eq_of_le ?_ (single_le_sum (fun _ _ => loss_nonneg ..) (mem_univ j))) ((le l).trans_eq (by simp))
    rw [← e, ← of_add (nsmul_mem (near t i).1 _) (div.mem l)]; rfl
  choose! y div first bij using system
  have lost {c a σ x} (l : ∀ j, lossAt c a σ (Q j) ≤ x) : losses Q c a σ ≤ .ofReal (2 * x) := (sum_le_sum fun j _ => ENNReal.ofReal_le_ofReal (l j)).trans (by simp [ENNReal.ofReal_mul])
  let Good a := Dom (Y.all.rich H) ((2 : ℝ) • k) a ∧ IsKept T k (fun t j => (X.chart (c i₀)).x (φ i₀ t j)) x₀ η a ∧ ∀ j, irreg (Q j) a ≤ η
  have deg (t : ℝ) : t • V i₀ + t • e.1 = (t • k).1 := by rw [← eq]; push_cast; module
  have mem t i j l : (unit Y (φ i₀ t j) * y t l).1 ∈ Y.all.sec ↑(t • k) := deg t ▸ Y.all.mul ((divides t i Y).mem j) ((div t i).mem l)
  obtain ⟨N, R, chi, sheaf, rel⟩ := exists_exact (κ := J × Option K) (F := fun _ => F) (Q := Q) (T := T) (n := n) (γ := fun a => ⨅ _ : Good a, .ofReal δ)
    (w := fun t j => Y.all.of (t • k) (unit Y (φ i₀ t j.1) * y t j.2).1) (v := fun t j => Y.all.of (t • k) (unit Y (φ i₀ t j.1) * y t none).1) (Δ := {g | Dom (Y.all.rich H) ((M * n : ℝ) • k) g})
    big am hk nonneg (fun _ => fine) (good · |>.1) (fun j => (isThick_iff am).2 (good j).2.1.thick)
    (fun j g m => (good j).2.1.kill ⟨g, _, of_mem g 1, fun s => (Subring.mem_center_iff.1 (Y.all.cen g 1).2 s).symm⟩ ⟨m, rfl⟩) keeps
    (fun j _ => le_iInf fun g => ENNReal.ofReal_le_ofReal ((g.2.2 j).trans l₁)) (fun j _ => le_iInf fun g => (g.2.1.1 j).trans (ENNReal.ofReal_le_ofReal l₁))
    (fun t i => by
      have c := Divisors.smul_mem (t0 t i) cv; have z := Divisors.smul_mem (t0 t i) ce; have p := (inv_pos.2 (d.cast_add_one_pos (α := ℝ))).le
      exact ⟨_, (Dom.of_abs (y := 1) ((Y.all.rich H).nef.smul_mem (t0 t i) nef) ((abs_of_nonneg p).trans_le (inv_le_one_of_one_le₀ (by simp)))).congr (one_smul ..) rfl,
        (generates (((divides t i Y).mono (conv (Divisors.smul_mem p z) (by module))).mul ((div t i).mono (conv (Divisors.smul_mem p c) (by module))) z)
          (Divisors.add_mem c z) (deg t).le).mono fun _ m => (deg t).symm ▸ exists_of m.2⟩)
    (fun t _ j => Sites.center_free _ (Y.all.cen (t • k) (unit Y (φ i₀ t j.1) * y t j.2))) (.zero ((Y.all.rich H).nef.smul_mem (by positivity) nef)) fun t i => by
      refine ⟨⟨fun _ => t • e, (Y.all.cen (t • e) <| y t ·.2), fun _ => Y.all.cen (t • e) (y t none), fun j => ⟨⟨of_mem .., of_mem ..⟩, of_mem .., of_mem .., ?_⟩, fun j le => ?_⟩,
        fun a => le_iInf fun g => ?_⟩
      · exact (of_mul (g := t • e) ((div t i).mem none) (mem t i j.1 j.2) rfl).symm.trans (.trans (congrArg (fun z : Subring.center _ => Y.all.of _ z.1)
          (show y t none * (unit Y (φ i₀ t j.1) * y t j.2) = y t j.2 * (unit Y (φ i₀ t j.1) * y t none) by ring)) (of_mul (g := t • e) ((div t i).mem j.2) (mem t i j.1 none) rfl))
      · replace le : ((∑ l, j l : ℕ) : ℝ) ≤ M * n := mod_cast card ▸ sum_le_card_nsmul _ _ _ fun l _ => le l
        rw [← sum_smul]
        refine ⟨fun a => le_iInf fun g => ?_, fun c a σ => le_iSup₂_of_le ((∑ l, j l) • t • e) (((dom t i).smul (Nat.cast_nonneg _)).of_le nef le).congr (spill_le_losses Q 0)⟩
        have key (f : J × Option K → Option K) := (spill_le_losses Q 0).trans (lost fun b => lossAt_prod (y := fun l => Y.all.cen (t • e) (y t (f l))) (K := M * n + 3) (dom t i)
          (fun l => ⟨of_mem .., bij t i _ b⟩) j g.1 (by linarith only [le]))
        refine (add_le_add (key Prod.snd) (mul_le_mul_right (key fun _ => none) 2)).trans ?_
        grw [le, show 2 * (M * n * (cost d (M * n + 3) * ((2 * (d + 1) + 2) * η))) ≤ δ / 3 by linarith only [l₃], two_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← add_assoc, add_thirds]
        all_goals positivity
      have size : Rk (⊤ : Submodule Y.Cᵐᵒᵖ (∀ i, (rowsOf (Q i)).obj a)) ⊥ ≤ .ofReal (2 * cost d 2) := by
        rw [← Submodule.pi_top .univ, ← Submodule.pi_univ_bot, Rk.pi]
        have le j : elen ((rowsOf (Q j)).obj a) ≤ .ofReal (cost d 2) := by grw [Frame.length_gradedPoints_obj, len_le_row, row_le nef g.1, (good j).2.2, mul_one]
        rw [Fintype.sum_bool, two_mul, ENNReal.ofReal_add c₂.le c₂.le]; exact add_le_add (le _) (le _)
      refine (sum_le_card_nsmul _ _ (.ofReal (η + 2 * cost d 2 / (n + 1))) fun j _ => ?_).trans ?_
      · rw [ENNReal.ofReal_add η0.le (by positivity), ENNReal.ofReal_div_of_pos n.cast_add_one_pos, first t i]
        exact add_le_add (g.2.1.2 t i j.1) (ENNReal.div_le_div size (by norm_cast))
      rw [card_univ, card, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]; exact ENNReal.ofReal_le_ofReal (by linear_combination l₂ + long)
  refine ⟨N, R, chi, (sheaf · · |>.2), fun t => (rel t).imp fun U ⟨rifts, letters⟩ a row => ?_⟩
  have shift {u} (i : u ∈ (plan d).rows) := (plan d).add_mem i t.2
  have same (a) (u : ℝ) : a + u • k + t.1 • k = (u + t) • k + a := by module
  have rows {u} (i : u ∈ (plan d).rows) : Dom (Y.all.rich H) ((2 : ℝ) • k) ((u + t) • k + a) := ((Dom.of_abs nef ((abs_of_nonneg (shift i).1).trans_le (shift i).2)).add row).congr
  refine ⟨fun kept j => (rifts (x := .ofReal δ) (fun u i => iInf_le _ (same a u ▸ ⟨rows i, kept _ i⟩)) j).trans ?_, fun {g b θ θ' ε f} am' narrow m lt ε0 little old => ?_⟩
  · grw [← less.le]; simp [ENNReal.ofReal_mul]; exact le_of_eq (by ring)
  refine (letters (δ := (2 * cost d (M * n + 3) + 1) * (ε * η)) am' lt fun u i => ⟨?_, fun v σ q r => iSup₂_le fun x far => ?_⟩).mono am'.nef le_rfl (by linear_combination ε * l₄)
  · rw [same a, same b]; exact (old _ i).mono am'.nef le_rfl (le_mul_of_one_le_left (by positivity) (by linarith only [c₁]))
  have thin : Dom (Y.all.rich H) (θ • k) v := (narrow.smul m.1).trans (.of_nef r.convex r.narrow)
  refine (lost (x := cost d (M * n + 3) * (ε * η)) fun j => ?_).trans (ENNReal.ofReal_le_ofReal (by linarith only [mul_nonneg ε0 η0.le]))
  grw [show a + u • k + t.1 • k + x = a - v + u • k + t.1 • k + x + v by abel, cost_lossAt_le_const_mul_loss (K := M * n + 3) nef (((rows i).sub (thin.of_le nef m.2)).add far).congr,
    little j r.convex thin r.den r.rank]

end FormsAsCovers.Summit.Robustness.Exact
