import Gln.GaussianModel.Varieties.Fibre.Generic.ThickGraphs
import Gln.GaussianModel.Varieties.Contraction.Main
import Gln.GaussianModel.Varieties.Transfer.MatricesAtPlaces
import Gln.GaussianModel.Varieties.Fibre.FormalJets.SoundSheaves

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Fibre.Generic
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound Contract Module Finsupp
open Jets (rlen)

variable {A F R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [Transfer.Rational A] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]
  [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] {γ : Germs F R} [γ.HasModels] {P : Factor} {m a b w t : ℕ} {X : Variety A} [e : Embedded X (P.power m)] [Jets.Base X]
  (g : Good (X.prod X) γ Sum.isLeft Weil.curve) (const : ∀ t x, g.move t (γ.const x) = γ.const x) {G : Ord (X.prod X) →₀ ℝ}

structure Inside {S : Blocks} (X : Variety A) [Embedded X S] [Jets.Base X] {v : Place A} (L : Layout S v.toLocal) {Λ α : Type} [Ring Λ] [BigLength Λ] (Q : v.Value Λ)
    (N : ℚ → Submodule Λ (α → L.sec X Q)) : Prop extends L.Graded X v.π ((L.sec X Q).pi α) N where
  le (c) : N c ≤ .pi .univ fun _ => L.top X Q ⊤ c

def Spans : Prop := ∃ (J : Type) (_ : Fintype J) (W : J → g.Special), Submodule.span ℝ (.range fun j => γ.cl (square P m).var ((W j).moved ∪ (W j).fixed)) = ⊤ ∧
  ∀ j t, letI V := stretch ((g.v t).scale Sum.isLeft ·) ((W j).at t)
    γ.IsCycle V ∧ Moves (g.symmetry t) (const t) (γ.cl (square P m).var ((W j).moved ∪ (W j).fixed)) (γ.cl (square P m).var V)

theorem moving : ∀ k, ((P.power m).prod (P.power m)).moving k := Sum.rec (fun _ => rfl) fun _ => rfl

variable (X) in
theorem eventually_large : ∀ᶠ a in atTop, Large (X.prod X) a := by
  filter_upwards [eventually_roomy (X.prod X), eventually_forall_ge_atTop.2 (eventually_cut_omega (X.prod X) moving), eventually_summand (X.prod X),
    eventually_summand_word (X.prod X), eventually_gt_atTop 0] with a r c l w p using ⟨p, moving, r, c _ (by omega), l, w⟩

theorem scale_eq (t) : (g.v t).scale (S := (P.power m).prod (P.power m)) Sum.isLeft = Sum.elim (fun _ => ((g.v t).q : ℕ)) 1 := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
theorem scale_pos (t) : ∀ k, 0 < (g.v t).scale (S := (P.power m).prod (P.power m)) Sum.isLeft k := Sum.rec (fun _ => Nat.cast_pos.1 (g.symmetry t).pos) fun _ => one_pos

theorem chi_eq {x y} (h : Moves (X := power P m) (g.symmetry t) (const t) x y) (z) :
    Λ.chi (z * y) / ((P.power m).prod (P.power m)).vol ((g.v t).scale Sum.isLeft ·) = form (g.symmetry t) (const t) z x := by
  rw [h.form_eq, scale_eq]; simp [Blocks.vol, pow_mul']

theorem moves_unitLineBundle' (t d) : Moves (X := power P m) (g.symmetry t) (const t) (unitLineBundle _ 1 γ d) (unitLineBundle _ ((g.v t).scale Sum.isLeft) γ d) := scale_eq g t ▸ moves_beam_tensor ..

theorem moves_jet (t) : Moves (X := power P m) (g.symmetry t) (const t) (jetClass _ γ 1) (jetClass _ γ ((g.v t).scale Sum.isLeft)) := scale_eq g t ▸ moves_jetClass ..

variable (L : Large (X.prod X) a)

def squareJetLinearisation : JetLinearisation ℕ (Ord (X.prod X) →₀ ℝ) (Λ (square P m).var γ) where
  a := 2 * a
  space t := space (e' := (square P m).e) γ _ _ ((g.v t).scale Sum.isLeft) a
  form t := form (g.symmetry t) (const t) ∘ₗ cls (e' := (square P m).e) γ _ ((g.v t).scale Sum.isLeft) a
  J d t := Ord.jet (γ.filter.map γ.n) ((g.v t).scale Sum.isLeft) d
  unit d := unitLineBundle _ 1 γ d * κ (square P m).S • jetClass _ γ 1
  unipotent d := by
    simpa only [mul_sub, mul_one, sub_add_sub_cancel] using (Commute.all ..).isNilpotent_add
      ((Commute.all (unitLineBundle _ 1 γ d) _).isNilpotent_mul_left (unipotent_jetClass (square P m).var γ (s := 1) moving fun _ => one_pos)) (isNilpotent_beam_sub_one (square P m).var 1 γ d)
  acts {d t G} l h := ⟨L.jet_mem (scale_pos g t) h l, fun y => (congrArg (form _ _ · y) (L.cls_jet (scale_pos g t) h l)).trans
    (((moves_unitLineBundle' g const t d).mul (.smul (moves_jet g const t) _)).form_mul ..)⟩

local notation "𝔧" => squareJetLinearisation g const L

theorem hilbert_eq (h : G ∈ (𝔧).space t) (l : a ≤ b) :
    linearCombination ℝ (fun E : Contract.Ord (X.prod X) => E.hilbert (γ.filter.map γ.n) ((g.v t).scale Sum.isLeft) b) G = (𝔧).form t G (unitLineBundle _ 1 γ b) :=
  (L.hilbert (scale_pos g t) h l).trans (chi_eq g const (moves_unitLineBundle' g const t _) _)

theorem κ_ne (S) : κ S ≠ 0 := by positivity

theorem omega_eq (d) (l : 2 * a ≤ d) (t G) (h : G ∈ (𝔧).space t) :
    omega _ d G = (-(κ (square P m).S)⁻¹) • (𝔧).J d t G + (𝔧).form t G (unitLineBundle _ 1 γ d) • single (.unit _) 1 := by
  rw [← hilbert_eq g const L h (by omega), neg_smul]
  refine .trans ?_ (congrArg (-· + _) (inv_smul_smul₀ (κ_ne _) _).symm)
  exact G.induction_linear (by simp) (fun _ _ a b => by simp only [map_add, a, b]; module) fun _ _ => by simp [smul_sub]

theorem chi_moves {x y} (h : Moves (X := power P m) (g.symmetry t) (const t) x y) :
    Λ.chi y / ((P.power m).prod (P.power m)).vol ((g.v t).scale Sum.isLeft ·) = Λ.chi x / ((P.power m).prod (P.power m)).vol ((1 : Fin m ⊕ Fin m → ℕ) ·) := by
  rw [← one_mul y, chi_eq g const h, form_one]; simp [Blocks.vol]

include L in
theorem exists_moves (t) {v : List ℕ} (big : ∀ d ∈ v, 2 * a ≤ d) : ∃ x y : Λ (square P m).var γ, Has (.ofWord (X.prod X) v) 1 a γ x ∧
    Has (.ofWord (X.prod X) v) ((g.v t).scale Sum.isLeft) a γ y ∧ Moves (g.symmetry t) (const t) x y := by
  have one : Moves (X := power P m) (g.symmetry t) (const t) 1 1 := by simp [Moves]
  induction v with
  | nil => exact ⟨_, _, has_unit moving (fun _ => one_pos) L.room, has_unit moving (scale_pos g t) L.room, one⟩
  | cons d v ih =>
    obtain ⟨o, big⟩ := List.forall_mem_cons.1 big
    obtain ⟨x, y, h, k, z⟩ := ih big
    have p := h.omega (s := 1) moving (fun _ => one_pos) L.room o; have q := k.omega moving (scale_pos g t) L.room o
    replace o : a ≤ d := by omega
    rw [h.hilbert (s := 1) moving (fun _ => one_pos) o] at p; rw [k.hilbert moving (scale_pos g t) o, chi_moves g const ((moves_unitLineBundle' g const t d).mul z)] at q
    exact ⟨_, _, p, q, (one.smul _).sub ((moves_unitLineBundle' g const t d).mul (z.mul (moves_jet g const t)))⟩

include const in
theorem even : g.Even := by
  obtain ⟨a, L⟩ := (eventually_large X).exists
  refine (eventually_ge_atTop (2 * a)).mono fun c l v b t big => ?_
  obtain ⟨o, big⟩ := List.forall_mem_cons.1 big
  obtain ⟨x, y, h, k, z⟩ := exists_moves g const L t (l.trans <| big · ·)
  rw [h.generic_empty moving (fun _ => one_pos) (by omega), k.generic_empty moving (scale_pos g t) (by omega), chi_moves g const (z.mul (moves_unitLineBundle' g const t _))]

set_option maxHeartbeats 600000 in
theorem exists_form {Θ l} (k : Θ ∈ supported ℝ ℝ {w : List ℕ | w.length = l ∧ ∀ d ∈ w, 2 * a ≤ d}) (x) :
    ∃ y, ∀ t, ∀ G ∈ (𝔧).space t, (𝔧).form t (Ord.act Θ G) x = (𝔧).form t G y := by
  have (v : List ℕ) (l : ∀ d ∈ v, 2 * a ≤ d) (x) : ∃ y, ∀ t, ∀ G ∈ (𝔧).space t, (v.map (omega _)).prod G ∈ (𝔧).space t ∧ (𝔧).form t ((v.map (omega _)).prod G) x = (𝔧).form t G y := by
    induction v generalizing x with
    | nil => exact ⟨x, fun _ _ h => ⟨h, rfl⟩⟩
    | cons d v ih =>
      rw [List.forall_mem_cons] at l
      refine (ih l.2 (-(κ (square P m).S)⁻¹ • ((𝔧).unit d * x) + Λ.chi x • unitLineBundle _ 1 γ d)).imp fun y h t G m => ?_
      obtain ⟨m, h⟩ := h t G m
      have : (𝔧).form t (single (.unit _) 1) x = Λ.chi x := (congrArg (form _ _ · x) (has_unit moving (scale_pos g t) L.room).cls_eq).trans (form_one ..)
      rw [List.map_cons, List.prod_cons, End.mul_apply, omega_eq g const L d l.1 t _ m, ← h]
      exact ⟨add_mem (Submodule.smul_mem _ _ ((𝔧).acts l.1 m).1) (Submodule.smul_mem _ _ (single_mem_supported ℝ 1 (L.fine_unit (scale_pos g t)))),
        by simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]; exact congrArg₂ (_ • · + ·) (((𝔧).acts l.1 m).2 x) ((congrArg _ this).trans (mul_comm ..))⟩
  choose! y h using fun v (o : v ∈ Θ.support) => this v (k o).2 x
  exact ⟨∑ v ∈ Θ.support, Θ v • y v, fun t G m => by
    simpa [act_eq, linearCombination_apply, Finsupp.sum] using Finset.sum_congr rfl fun v o => congrArg (Θ v * ·) (h v o t G m).2⟩

theorem words_mem {D l} (h : IsMean (2 * a) D) (k : ∀ w ∈ D.support, l ≤ w.length) : words (𝔧).letter D ∈ means (2 * a) l (𝔧).letter :=
  mem_means.2 ⟨D, fun w o => ⟨k w o, (h.words.choose_spec w o).2⟩, by simpa [linearCombination_apply] using h.sum, rfl⟩

variable {J : Type} [Fintype J]

theorem contracts {p : ℕ → Seminorm ℝ (Ord (X.prod X) →₀ ℝ)} {D} (mean : IsMean (2 * a) D) (bound : ∀ v, ∃ C, ∀ t (E : Contract.Ord (X.prod X)), E.word = v → p t (single E 1) ≤ C) (K : ℝ) (y : J → _)
    (h : ∀ ε > 0, ∀ᶠ t in g.filter, ∀ G ∈ (𝔧).space t, p t (Ord.act D G) ≤ K * ∑ j, |(𝔧).form t G (y j)| + ε * p t G) : (𝔧).Contracts g.filter p (words (𝔧).letter D).1 := by
  obtain ⟨l, k⟩ := mean.words
  obtain ⟨ι, _, v, x, -, eq⟩ := (𝔧).exists_expansion _ (omega_eq g const L) k
  choose B bound using bound
  obtain ⟨⟨C, _, c⟩, ⟨E, _, d⟩, M, le⟩ := And.intro ((𝔧).exists_sum_le .univ y) (And.intro ((𝔧).exists_sum_le .univ x) (Finite.exists_le (B ∘ v)))
  have o := abs_pos.2 (pow_ne_zero l (neg_ne_zero.2 (inv_ne_zero (κ_ne (square P m).S))))
  generalize (-(κ (square P m).S)⁻¹) ^ l = θ at o eq
  refine ⟨(|K| * C + E * |M|) / |θ|, by positivity, fun ε q => (h _ (mul_pos o q)).mono fun t h G m => le_of_mul_le_mul_left ?_ o⟩
  have : p t (∑ i, (𝔧).form t G (x i) • ((v i).map (omega _)).prod (single (.unit _) 1)) ≤ (∑ i, |(𝔧).form t G (x i)|) * |M| :=
    (Finset.le_sum_of_subadditive _ (map_zero (p t)).le (map_add_le_add _) ..).trans <| (Finset.sum_le_sum fun i _ => by
      grw [map_smul_eq_mul, prod_omega, bound (v i) t _ (by induction v i <;> simp_all [Ord.unit]), ← le_abs_self M, ← le i]; rfl).trans (Finset.sum_mul ..).ge
  grw [← Real.norm_eq_abs, ← map_smul_eq_mul, ← sub_eq_of_eq_add (eq t G m), map_sub_le_add, ← act_eq, h G m, this, d]
  have := mul_le_mul (le_abs_self K) (c t G) (by positivity) (abs_nonneg K)
  rw [Real.norm_eq_abs]; field_simp; linarith

variable (marks T : Set ((P.power m).prod (P.power m)).Mark)

variable (t a b) in
def meets : Set (Dual ℝ (Ord (X.prod X) →₀ ℝ)) := {μ | ∃ (Λ : Type) (_ : Ring Λ) (_ : BigLength Λ) (Q : (g.v t).Value Λ) (N : _), Q.op (g.v t).π = 0 ∧ moduleLength Λ Q = 1 ∧
  Inside (X.prod X) (g.L t) (α := Unit) Q N ∧ (∀ d : ℕ, a ≤ d → (g.L t).degreeDefect (X.prod X) (((g.L t).sec (X.prod X) Q).pi Unit) (N ·) d = 0 ∧
    (∀ U ⊆ T, N d ≤ (g.L t).sol (X.prod X) Q ⊤ ((·, fun _ => 1) '' U) d) ∧ γ.dim ((·, fun _ : Unit => 1) '' marks) d ≤ rlen Λ (N d)) ∧
  linearCombination ℝ ((g.L t).meet (X.prod X) Q (N b) b) = μ}

variable (t a b w G) in
def Small (ε : ℝ) : Prop := ∀ {Λ α : Type} [Ring Λ] [BigLength Λ] [Fintype α] (Q : (g.v t).Value Λ) (N), Q.op (g.v t).π = 0 → moduleLength Λ Q ≠ ⊤ →
  Inside (X.prod X) (g.L t) (α := α) Q N → (∀ d : ℕ, a ≤ d → (g.L t).degreeDefect (X.prod X) (((g.L t).sec (X.prod X) Q).pi α) (N ·) d = 0) →
    |linearCombination ℝ ((g.L t).meet (X.prod X) Q (N b) b) G| ≤ ε * ∑ d ∈ .Icc a w, rlen Λ (N d)

set_option quotPrecheck false in
local notation "𝔪" => γ.cl (square P m).var ((·, fun _ : Unit => 1) '' marks)

theorem eventually_subset {ι : Type} {s t : Set ι} (l : t ⊆ s) (f : t.Finite) : ∀ᶠ u : Finset s in atTop, t ⊆ Subtype.val '' SetLike.coe u :=
  f.eventually_all.2 fun x m => (eventually_ge_atTop {⟨x, l m⟩}).mono fun _ h => ⟨_, Finset.singleton_subset_iff.1 h, rfl⟩

variable {marks} (cyc : γ.IsCycle ((·, fun _ : Unit => 1) '' marks))
include cyc

set_option maxHeartbeats 800000 in
theorem near_word (v : List ℕ) (l : ∀ d ∈ v, 2 * a ≤ d) (h : (eventually_atTop.1 (meet_ofWord g moving (even g const))).choose ≤ a) : ∀ᶠ b in atTop, ∀ ε > 0,
    ∀ᶠ T : Finset marks in atTop, ∀ᶠ t in g.filter, ∀ μ ∈ meets a b t g marks (Subtype.val '' SetLike.coe T),
      |μ (single (.ofWord _ v) 1) - (𝔧).form t (single (.ofWord _ v) 1) (unitLineBundle _ 1 γ b * 𝔪)| ≤ ε := by
  obtain ⟨d, reg⟩ := eventually_atTop.1 ((Class.tendsto_const_atTop.comp tendsto_natCast_atTop_atTop).eventually cyc)
  filter_upwards [L.eventually_word (γ := γ) (e' := (square P m).e) l d, eventually_ge_atTop a] with b count o ε p
  obtain ⟨T, sub, fin, η, q, h⟩ := (eventually_atTop.1 (meet_ofWord g moving (even g const))).choose_spec a h v b (by grind) marks ε p
  refine (eventually_subset sub fin).mono fun U sub => h.mono ?_
  rintro t h _ ⟨Λ, _, _, Q, N, z, one, gr, k, rfl⟩
  have r : rlen Λ Q = 1 := by simp [rlen, one]
  have := h Q z ⟨by simp [one]⟩ _ ((k b o).2.1 T sub) (gr.stable _) (by rw [r]; linarith [(k b o).2.2])
  have s (W : Problem ((P.power m).prod (P.power m)) F Unit) : stretch ((1 : Fin m ⊕ Fin m → ℕ) ·) W = W := by simp [stretch, Prod.map]
  replace count := count (W := (·, fun _ : Unit => 1) '' marks) ((congrArg _ (s _)).mpr cyc) fun b l => (defectAt_one ..).trans (reg b l)
  obtain ⟨x, y, hx, hy, xy⟩ := exists_moves g const L t l
  rw [r, one_mul, mul_one] at this
  rw [linearCombination_single, one_smul] at count ⊢
  refine le_of_eq_of_le (congrArg (|_ - ·|) ?_) this
  refine .trans ?_ (count.trans congr(GaussianVarieties.Λ.chi ($hx.cls_eq * (_ * γ.cl (square P m).var $(s _))) / _)).symm
  exact (congrArg (form _ _ · _) (hy.cls_eq.trans (one_mul y).symm)).trans ((xy.form_mul ..).trans ((form_one ..).trans (by simp [Blocks.vol]; rfl)))

variable (Z : Variety A) [Embedded Z (Weil.curve.blocks false)] [Jets.Base Z] (spans : Spans g const) [NeZero m] [Fact (↑g.filter ≤ (atTop : Filter ℕ))]
include Z spans

set_option maxHeartbeats 800000 in
theorem exists_contraction : ∃ Θ, IsMean (2 * a) Θ ∧ (∀ w ∈ Θ.support, a ≤ w.length) ∧ ∀ᶠ b in atTop, ∃ (p : _) (w : ℕ), ∃ K > 0, ∃ D ∈ means (2 * a) 0 (𝔧).letter,
    (𝔧).Contracts g.filter p D.1 ∧ ∀ ε > 0, ∀ᶠ T : Finset marks in atTop, ∀ᶠ t in g.filter, ∀ G ∈ (𝔧).space t, Small a b w t g (Ord.act Θ G) (K * p t G) ∧
      ∀ μ ∈ meets a b t g marks (Subtype.val '' SetLike.coe T), |μ (Ord.act Θ G) - (𝔧).form t (Ord.act Θ G) (unitLineBundle _ 1 γ b * 𝔪)| ≤ ε * p t G := by
  obtain ⟨J, _, W, span, move⟩ := spans
  obtain ⟨x, sum⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (span.ge (x := 𝔪) trivial)
  obtain ⟨d, reg⟩ := eventually_atTop.1 (eventually_all.2 fun j => (W j).regular)
  obtain ⟨l, long⟩ := eventually_atTop.1 (L.eventually_long (γ := γ) (e' := (square P m).e) d)
  obtain ⟨Θ, mean, len, h⟩ := contraction g (square P m).var moving Fact.out (even g const) Z W span marks x cyc sum.symm (2 * a) (l + a)
  obtain ⟨n, k⟩ := mean.words
  obtain ⟨v, o, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mean.sum.trans_ne one_ne_zero)
  refine ⟨Θ, mean, (le_add_self.trans <| len · ·), (h.and (long n ((k v o).1 ▸ le_self_add.trans (len v o)) Θ k)).mono fun b ⟨⟨D, w, K, p, mD, bound, h⟩, count⟩ => ?_⟩
  have ok {t G} (h : G ∈ (𝔧).space t) (E) (m : E ∈ G.support) := And.intro (h m).2.1 (And.intro (sound_of_models L.room (scale_pos g t) (h m).1.choose_spec.models le_rfl) (h m).2.2)
  have c {t G} (h : G ∈ (𝔧).space t) (j) : _ = (𝔧).form t (Ord.act Θ G) _ :=
    (count _ (scale_pos g t) G h (move j t).1 (reg · · j t)).trans (chi_eq g const ((moves_unitLineBundle' g const t _).mul (move j t).2) _)
  choose y eq using exists_form g const L k
  refine ⟨p, w, |K| + 1, by positivity, _, words_mem g const L mD (by simp), contracts g const L mD bound K
    (fun j => y (unitLineBundle _ 1 γ b * γ.cl _ ((W j).moved ∪ (W j).fixed))) fun ε q => ?_, fun ε q => ?_⟩ <;> obtain ⟨T, sub, fin, η, q, h⟩ := h ε q
  · exact h.mono fun t h G m => (h G (ok m)).1.trans_eq (congrArg (K * · + _) (Finset.sum_congr rfl fun j _ => congrArg _ ((c m j).trans (eq _ t G m))))
  refine (eventually_subset sub fin).mono fun U sub => h.mono fun t h G m => ⟨fun Q N z fin gr f =>
    (((h G (ok m)).2 Q z ⟨fin⟩).1 N gr.1 gr.2 fun d m => f d ((Nat.le_mul_of_pos_left a two_pos).trans (Finset.mem_Icc.1 m).1)).trans ?_, ?_⟩
  · exact mul_le_mul (by grw [← le_abs_self]; gcongr; simp) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega)) fun _ _ _ => ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
  rintro _ ⟨Λ, _, _, Q, N, z, one, gr, k, rfl⟩
  have r : rlen Λ Q = 1 := by simp [rlen, one]
  have := ((h G (ok m)).2 Q z ⟨by simp [one]⟩).2 N gr.1 gr.2 fun d m => (k d (by have := Finset.mem_Icc.1 m; omega)).imp_right (.imp (· T sub) fun _ => by rw [r]; linarith)
  rw [r, one_mul, mul_one] at this
  refine le_of_eq_of_le (congrArg (|_ - ·|) ?_) this
  let ℓ := (𝔧).form t (Ord.act Θ G) ∘ₗ .mulLeft ℝ (unitLineBundle _ 1 γ b)
  exact (congrArg ℓ sum.symm).trans ((map_sum ℓ ..).trans (Finset.sum_congr rfl fun j _ => (map_smul ℓ ..).trans (congrArg (x j * ·) (c m j).symm)))

set_option maxHeartbeats 800000 in
theorem exists_smooth (big : (eventually_atTop.1 (meet_ofWord g moving (even g const))).choose ≤ a) : ∃ b ≥ a, ∃ w, ∀ ε > 0, ∀ᶠ T : Finset marks in atTop, ∀ᶠ t in g.filter,
    ∀ G ∈ (𝔧).space t, ∀ η > 0, ∃ D, Ord.IsMeanOfLongWords a D ∧ letI H := Ord.jets (γ.filter.map γ.n) ((g.v t).scale Sum.isLeft) D G
      linearCombination ℝ (fun E : Contract.Ord (X.prod X) => E.hilbert (γ.filter.map γ.n) ((g.v t).scale Sum.isLeft) b) H = (𝔧).form t G 1 ∧ ((𝔧).size t G = 0 → Small a b w t g H η) ∧
      ∀ μ ∈ meets a b t g marks (Subtype.val '' SetLike.coe T), |μ H - (𝔧).form t G 𝔪| ≤ ε * (𝔧).size t G + η := by
  obtain ⟨Θ, mean, long, h⟩ := exists_contraction g const L cyc Z spans
  obtain ⟨l, k⟩ := mean.words
  obtain ⟨ι, _, v, y, high, eq⟩ := (𝔧).exists_expansion _ (omega_eq g const L) k
  have o := pow_ne_zero l (neg_ne_zero.2 (inv_ne_zero (κ_ne (square P m).S)))
  generalize (-(κ (square P m).S)⁻¹) ^ l = θ at o eq
  simp only [← act_eq, prod_omega] at eq
  obtain ⟨b, ⟨p, w, K, _, D, mD, con, h⟩, le, word⟩ := (h.and ((eventually_ge_atTop a).and (eventually_all.2 fun i => near_word g const L cyc _ (high i) big))).exists
  obtain ⟨I, mI, inv⟩ := (𝔧).exists_inverse (letter_mem_means le_rfl)
  obtain ⟨C, _, it⟩ := con.exists_mean mD (mul_mem_means (mul_mem_means mI (letter_mem_means (le_self_add (b := b)))) (words_mem g const L mean (by simp))) y
  refine ⟨b, le, w, fun ε q => ?_⟩
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt (mul_pos (abs_pos.2 o) q) (2 * C)
  refine ((h δ q).and (eventually_all.2 (word · δ q))).mono fun T ⟨h, word⟩ => ?_
  filter_upwards [h, eventually_all.2 word, it] with t h word it G m η r
  obtain ⟨ζ, r, small⟩ := exists_pos_mul_lt (mul_pos (abs_pos.2 o) r) (K + δ)
  obtain ⟨U, mU, one, norm, sum⟩ := it G m ζ r
  have M := mul_mem_means (words_mem g const L mean long) mU
  obtain ⟨mem, F⟩ := ((𝔧).of_mean M).2 t G m
  replace F (x) : (𝔧).form t ((words (𝔧).letter Θ * U).1 t G) (unitLineBundle _ 1 γ b * x) = (𝔧).form t G x := (F _).trans <| congrArg _ <| by
    have : (𝔧).unit (2 * a + b) = (𝔧).unit (2 * a) * unitLineBundle _ 1 γ b := (congrArg (· * _) (beam_add_eq_mul ..)).trans (mul_right_comm ..)
    change U.2 * (I.2 * (𝔧).unit (2 * a + b) * _) = 1 at one; change I.2 * (𝔧).unit (2 * a) = 1 at inv
    rw [this, ← mul_assoc I.2, inv] at one; rw [Prod.snd_mul]; linear_combination x * one
  obtain ⟨E, supp, total, is⟩ := mem_means.1 M
  refine ⟨E, ⟨fun w k d o => le_trans (by omega) ((supp k).2 d o), fun _ k => (supp k).1, by simpa [linearCombination_apply] using total⟩, ?_⟩
  rw [show Ord.jets _ _ E = (words (𝔧).letter Θ * U).1 t from is ▸ (𝔧).words_apply E t]
  have m' := (((𝔧).of_mean mU).2 t G m).1
  replace eq := (sub_eq_of_eq_add (eq t _ m')).symm
  refine ⟨(hilbert_eq g const L mem le).trans (by rw [← F, mul_one]), fun z _ _ _ _ _ Q N kill fin gr f => le_of_mul_le_mul_left ?_ (abs_pos.2 o),
    fun μ k => le_of_mul_le_mul_left ?_ (abs_pos.2 o)⟩
  · rw [z, mul_zero] at norm sum
    replace sum (i) := abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 (sum.antisymm (by positivity)) i (Finset.mem_univ i))
    simp only [sum, zero_smul, Finset.sum_const_zero, sub_zero] at eq
    rw [← abs_mul, ← smul_eq_mul, ← map_smul, ← mul_assoc]
    exact (congrArg (|linearCombination ℝ _ ·|) eq).trans_le (((h _ m').1 Q N kill fin gr f).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)))
  let ℓ := μ - ((𝔧).form t).flip (unitLineBundle _ 1 γ b * 𝔪)
  calc _ = |ℓ (θ • (words (𝔧).letter Θ).1 t (U.1 t G))| := by rw [map_smul, smul_eq_mul, abs_mul, ← F]; rfl
    _ ≤ δ * p t (U.1 t G) + (∑ i, |(𝔧).form t (U.1 t G) (y i)|) * δ := by
      grw [eq, map_sub, abs_sub, map_sum, Finset.abs_sum_le_sum_abs, Finset.sum_mul]
      exact add_le_add ((h _ m').2 μ k) (Finset.sum_le_sum fun i _ => by rw [map_smul, smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (word i μ k) (abs_nonneg _))
    _ ≤ _ := by grw [norm, sum]; nlinarith [(𝔧).size_nonneg t G]

end GaussianVarieties.Fibre.Generic
