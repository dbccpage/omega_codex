import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.LimitTranslations
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.CoreProducts

noncomputable section
namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Finset Filling Filling.FilledFibreForms PairedFactors Canonical.Map
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (std deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n m : ℕ} [n.AtLeastTwo] {D E : Filling.Divisor n} {v w : Fin 2 → ℝ} {B t e e' θ : ℝ}
set_option linter.unusedSectionVars false

theorem exists_infinite {S : Set Site} (c : S.Countable) : ∃ U : Set Site, U.Countable ∧ U.Infinite ∧ Disjoint S U :=
  let ⟨u, i, d⟩ := Site.exists_new ℕ c; ⟨_, Set.countable_range u, Set.infinite_range_of_injective i, Set.disjoint_right.2 (Set.forall_mem_range.2 d)⟩

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {a b : Y.Pt → Bop K}

variable (Y) in
def same : RingCon (Y.Pt → Bop K) where
  r a b := Y.gauss.rank (a - b) ≤ 0
  iseqv := ⟨by simp, fun h => by grw [← neg_sub, ← neg_one_mul, (rank_mul_le _ _).2, h], fun h k => by simpa using (rank_add_le _ _).trans (add_nonpos h k)⟩
  add' h k := by rw [add_sub_add_comm]; exact (rank_add_le _ _).trans (add_nonpos h k)
  mul' {a b c d} h k := by
    grw [show a * c - b * d = (a - b) * c + b * (c - d) by noncomm_ring, rank_add_le, (rank_mul_le _ _).1, (rank_mul_le _ _).2]; exact add_nonpos h k

theorem on_inverse (S t) : ((Bop.power K t)⁻¹).1.On S := (Bop.On.mono (S := ∅) ⟨∅, le_rfl, Set.countable_empty, fun g _ => by
  rw [Hom.map_graph, ← Bop.val_perm, Units.eq_inv_of_mul_eq_one_left (u := Bop.power K t) (a := g • _)]
  nth_rw 1 [← (Bop.on_power (K := K) ∅ t).fixed (g := g) nofun]; simp [← smul_mul']⟩ S.empty_subset)

theorem rank_of_same (h : same Y a b) : Y.gauss.rank a = Y.gauss.rank b :=
  have key {a b} (h : same Y a b) : Y.gauss.rank a ≤ Y.gauss.rank b := by simpa using (rank_add_le (a - b) b).trans (add_le_of_nonpos_left h)
  (key h).antisymm (key ((same Y).symm h))

theorem same_of_ae (h : a =ᶠ[Y.gauss.mean.ae] b) : same Y a b := le_of_eq (.trans (mean_congr _ (h.mono fun y e => by simp [e])) (rank_zero (Y := Y)))

theorem rank_of_lattice (h : ∀ᶠ y in Y.gauss.mean.ae, (a y).lattice = ball 0) : Y.gauss.rank a = 1 :=
  (mean_congr _ (b := fun _ => 1) (h.mono fun y e => by simp [rank_eq, e])).trans (by simp)

theorem length_unit (h : ∀ᶠ y in Y.gauss.mean.ae, (b y).lattice = ball 0) (s t a) : Y.gauss.length s t (a * b) = Y.gauss.length s t a :=
  mean_congr _ (h.mono fun y e => by rw [lenIn, Bop.lattice, Pi.mul_apply, map_mul, act_mul, ← Bop.lattice, e]; rfl)

theorem length_ae (h : a =ᶠ[Y.gauss.mean.ae] b) (s t) : Y.gauss.length s t a = Y.gauss.length s t b := mean_congr _ (h.mono fun _ e => by rw [e])

theorem lattice_inverse (h : Y.Inverse 0 a b) : ∀ᶠ y in Y.gauss.mean.ae, (a y).lattice = ball 0 := by simpa using h.lattice.filter_mono Y.gauss.ae_le

theorem Bound.exists_sum {Γ : Type} [Group Γ] (T : Y.Toric Γ) {h : SL(n, ℚ_[ℓ])} (b : Bound m h) (pB : 0 ≤ B) (J) : ∃ d : (Fin 2 → Fin n) → _, 1 =ᶠ[Y.large] ∑ I, d I ∧
    ∀ I, d I ∈ Y.forms ((n * B) • walls J - (B • walls I).mapDomain (h • ·)) ∧ ∀ᶠ y in Y.gauss.mean.ae, (d I y).lattice ≤ ball (-(2 * cost T.size m ((n * B) • 1))) := by
  have eff := smul_nonneg (mul_nonneg n.cast_nonneg pB) (walls_nonneg J)
  have mem : (n * B) • walls J ∈ coords n := Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => single_mem _ _ _)
  have nef := Filling.Divisor.deg_nonneg eff
  have one := vanishes_at T (b := 1) (r := 0) (T.vertex_zero.symm ▸ height_coords Y mem ▸ Y.gauss.vanishes_one eff) nef (b.inv.le T (mul_inv_cancel _))
  have split {D a} (k) (l : n * B ≤ deg D k) (int : (T.vertex h 0).Integral D a) :
      ∃ f : Fin n → _, (∀ i, (T.vertex h 0).Integral (D - .single (h • .coord k i) B) (f i)) ∧ a =ᶠ[Y.large] ∑ i, f i :=
    ((T.graded h 0).exists_sum (k := k) (e := fun _ => B) (fun _ => rfl) (fun _ => pB) (by simpa) Set.countable_empty int
      fun y => ((Y.exists_on int.mem).choose_spec.2 y).mono (by simp)).imp fun _ => .imp_left fun f i =>
        ((f i).1.mono (by rw [Cover.Flags.height_single, Cover.Flags.ht_basis]; simp)).integral
  obtain ⟨f, int, e⟩ := split (D := (n * B) • walls J) 0 (by simp) ((one.vanishes_power_mul (cost T.size m ((n * B) • 1))).mono (by simp [cost])).integral
  choose g int e' using fun i => split 1 (by simp [show (h • Wall.coord 0 i).side = 0 from rfl]) (int i)
  refine ⟨fun I => (fun _ => (Bop.power K (cost T.size m ((n * B) • 1)))⁻¹.1) * g (I 0) (I 1), ?_, fun I => ⟨Y.mul_mem' (Y.const_mem _) (int _ _).mem ?_, ?_⟩⟩
  · filter_upwards [e, eventually_all.2 e'] with y e e'
    rw [← (finTwoArrowEquiv _).symm.sum_comp]; simp at e e'; simp [← mul_sum, Fintype.sum_prod_type, ← e', ← e]
  · simp only [walls, Fin.sum_univ_two, smul_add, Finsupp.smul_single_one, Finsupp.mapDomain_add, Finsupp.mapDomain_single]; abel
  have p (l) : (0 : Filling.Divisor n) ≤ .single l B := Finsupp.single_nonneg.2 pB
  have := vanishes_at T ((int (I 0) (I 1)).vanishes.change (s := 0) (Y.forms_mono ((sub_le_self _ (p _)).trans (sub_le_self _ (p _))) (int _ _).mem)
    (by simp only [map_sub, Cover.Flags.height_single, Cover.Flags.ht_basis]; simp)) nef (b.le T (one_mul _))
  rw [T.vertex_zero] at this
  filter_upwards [this.ae] with y l
  rw [← twist_le_twist_iff (t := cost T.size m ((n * B) • 1)), ← lattice_power_mul, Pi.mul_apply, Units.mul_inv_cancel_left, twist_ball]
  exact l.trans (ball_le_ball (by rw [height_coords Y mem]; simp [cost]; linarith))

end

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} (L : 𝒴.Limit)
  {q : 𝒴.Fun} {f g : L.Pt → Bop V.K}

structure Lifts (D : Filling.Divisor n) (t : ℝ) (q : 𝒴.Fun) (f : L.Pt → Bop V.K) : Prop where
  poles : ∃ η : I → Fin 2 → ℝ, Tendsto η 𝒰 (𝓝 0) ∧ ∀ i, 0 ≤ η i ∧ q i ∈ (𝒴.Y i).forms (D + std n (η i))
  off (i) : Off L.sites (q i)
  above : Above t q
  conv : Conv L q f

theorem exists_lifts (big : Tendsto M 𝒰 atTop) {J : Type} [Fintype J] {D : J → _} {t : J → _} {f : J → _} (h : ∀ j, L.gauss.Vanishes (D j) (t j) (f j) ∧ Off L.sites (f j)) :
    ∃ u u', L.Inverse 0 u u' ∧ Off L.sites u' ∧ ∀ j, ∃ q, Lifts L (D j) (t j) q (f j * u) := by
  have int (j) : L.gauss.Integral (D j) ((fun _ => (Bop.power V.K (t j))⁻¹.1) * f j) :=
    (Frames.List.Vanishes.vanishes_of_power_mul (s := t j) (by convert (h j).1 using 1; simp; ext1; simp) (L.mul_mem' (L.const_mem _) (h j).1.mem)).integral
  obtain ⟨u, -, unit, ou, -, -, -, lift⟩ := L.fraction L.countable fun j => ⟨Fibre.integral_iff.1 (int j), Off.mul (fun _ => on_inverse ..) (h j).2⟩
  choose q regular off goes using lift
  choose E poles small using (regular · |>.poles)
  have eff (i) : 0 ≤ ∑ j, (E j i - D j) := sum_nonneg fun j _ => sub_nonneg.2 (poles j i).1
  replace small : Tendsto (fun i => deg (∑ j, (E j i - D j))) 𝒰 (𝓝 0) := by simpa using tendsto_finsetSum univ fun j _ => (small j).sub_const (deg (D j))
  obtain ⟨U, _, infinite, d⟩ := exists_infinite L.countable
  choose ν level on using fun i => exists_level (𝒴.Y i) (D := std n (deg (∑ j, (E j i - D j))) - ∑ j, (E j i - D j)) (by simp only [map_sub Filling.Divisor.deg, Filling.Divisor.deg_std, sub_self]) infinite
  have up : Above 0 ν := .of_forall fun i => (level i).lattice.mono fun _ e => by simp [e]
  obtain ⟨g, mem, og, conv⟩ := up.exists_form L (D := 0) (E := fun i => std n (deg (∑ j, (E j i - D j)))) (by simpa only [Filling.Divisor.deg_std])
    (fun i => Filling.Divisor.std_nonneg (Filling.Divisor.deg_nonneg (eff i))) (.of_forall fun i => ⟨(𝒴.Y i).forms_mono ((sub_le_self _ (eff i)).trans (zero_add _).ge) (level i).mem, off_of_on (on i) d⟩)
  have lattice := conv.lattice big (m := 0) (.of_forall fun i => (level i).lattice.mono fun _ e => ⟨0, by simp, e⟩)
  have whole {a} (m : a ∈ L.forms 0) (l : ∀ᶠ y in L.gauss.mean.ae, (a y).lattice = ball 0) := ((L.gauss.vanishes_iff_ae (t := 0) m).2 (l.mono fun _ e => by simp [e])).integral
  obtain ⟨u', inv, o⟩ := Fibre.exists_inverse L.gauss (D := 0) (by simp) L.countable ((whole unit.mem (L.gauss.ae_le unit.unit)).mul (whole mem lattice) (add_zero _)) (ou.mul og) one_pos
    (by rw [Frames.List.depth, length_unit lattice, ← one_mul u, length_unit (L.gauss.ae_le unit.unit)]; exact (L.gauss.depth_one zero_le_one).ge)
  refine ⟨_, u', inv, o, fun j => ⟨(fun i => pw (t j * M i)) * (q j * ν), ⟨_, small, fun i => ⟨Filling.Divisor.deg_nonneg (eff i), (𝒴.Y i).mul_mem' ((𝒴.Y i).const_mem _)
    ((𝒴.Y i).mul_mem ((𝒴.Y i).forms_mono (sub_le_iff_le_add.1 (single_le_sum (fun j _ => sub_nonneg.2 (poles j i).1) (mem_univ j))) (poles j i).2) (level i).mem)⟩⟩,
    fun i => Off.pw.mul ((off j i).mul (off_of_on (on i) d)), (Above.mul (s := t j) (.of_forall fun i => .of_forall fun _ => ?_)
      (.mul (s := 0) (.of_forall fun i => ((regular j).deep i).mono fun _ => Bop.deep_iff.1) up)).mono (by simp), ?_⟩⟩
  · rw [← mul_one (pw ..), lattice_power_mul]; simp [Bop.lattice]
  filter_upwards [L.gauss.ae_le (goes j), conv] with y a b
  simpa [mul_assoc] using (Goes.power 𝒴.scaled (t j)).mul (Goes.mul a b)

namespace Lifts
variable {L} (h : Lifts L D t q f) (μ : Motion 𝒴)
include h

theorem mem (l : D + std n (e • 1) ≤ E) (p : 0 < e) : ∀ᶠ i in 𝒰, q i ∈ (𝒴.Y i).forms E :=
  let ⟨_, t, m⟩ := h.poles; (eventually_all.2 fun k => (tendsto_pi_nhds.1 t k).eventually_le_const p).mono fun i k =>
    (𝒴.Y i).forms_mono ((add_le_add_right (std_mono fun j => by simpa using k j) _).trans l) (m i).2

theorem mild {J} (l : D = B • walls J + std n v) (p : 0 ≤ B) : Mild q :=
  ⟨fun i => ⟨_, (h.poles.choose_spec.2 i).2⟩, ⟨B • walls J + std n (|v| + 1), add_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => single_mem _ _ _)) (std_mem _),
    add_nonneg (smul_nonneg p (walls_nonneg _)) (Filling.Divisor.std_nonneg (add_nonneg (abs_nonneg v) zero_le_one)),
    h.mem (by simpa [l, add_assoc] using std_mono (n := n) (le_abs_self v)) one_pos⟩, _, h.above⟩

theorem ae : limit L q =ᶠ[L.gauss.mean.ae] f := (h.above.conv L).unique h.conv

end Lifts

variable {L}

theorem Lifts.mild' (h : Lifts L (std n v) t q f) : Mild q := h.mild (J := 0) (v := v) (by simp) le_rfl

theorem exists_rows (μ : Motion 𝒴) (pB : 0 ≤ B) (v) {κ : 𝒴.Fun} (right : Above 0 κ) (mκ : ∀ i, κ i ∈ (𝒴.Y i).forms (std n w - (std n w).mapDomain ((μ.x i).2 • ·))) :
    ∃ (d : Fin n → (Fin 2 → Fin n) → _) (ν : _), L.gauss.rank ν = 1 ∧ ∀ b, ∑ J, d b J =ᶠ[L.gauss.mean.ae] ν ∧
    ∀ {t : _ → ℝ} {q : _ → 𝒴.Fun} {f : (Fin 2 → Fin n) → _}, (∀ J, Lifts L (B • walls J + std n v) (t J) (q J) (f J)) →
      ∃ z ∈ L.forms ((n * B) • walls (fun _ => b) + std n v), z =ᶠ[L.gauss.mean.ae] (∑ J, d b J * limit L (q J) ∘ μ.pt) * limit L κ := by
  obtain ⟨size, m, bound⟩ := μ.bound
  choose ν level _ using fun i => exists_level (𝒴.Y i) (D := std n (v - w) - (std n (v - w)).mapDomain ((μ.x i).2 • ·)) (by simp) Set.infinite_univ
  have up : Above 0 ν := .of_forall fun i => (level i).lattice.mono fun _ e => by simp [e]
  choose d part using fun b : Fin n => skolem.1 (bound.mono fun i h => h.2.exists_sum (μ.T i) pB fun _ => b)
  have high (b J) : Above (-1) (d b · J) := by
    filter_upwards [bound, part b, μ.big.eventually_ge_atTop (2 * cost size m ((n * B) • 1))] with i e h l
    exact (h.2 J).2.mono fun _ k => k.trans (ball_le_ball (by simpa [e.1]))
  refine ⟨fun b J => limit L ν * limit L (d b · J), limit L ν, rank_of_lattice ((up.conv L).lattice μ.big (.of_forall fun i => (level i).lattice.mono fun _ e => ⟨0, le_rfl, e⟩)),
    fun b => ⟨?_, fun {t q f} h => ?_⟩⟩
  · filter_upwards [Conv.sum (fun J => (high b J).conv L) univ, ae_eventually L ((part b).mono fun i h => h.1.filter_mono (𝒴.Y i).gauss.ae_le)] with y a e
    rw [← mul_sum, Pi.mul_apply, ← Goes.one.unique a (by simpa using e), mul_one]
  choose η small poles using (h · |>.poles)
  choose s low using fun J => μ.above ((h J).mild rfl pB)
  obtain ⟨r, least⟩ := (Set.finite_range s).bddBelow
  obtain ⟨z, mem, _, conv⟩ := ((Above.sum (fun J => (up.mul (high b J)).mul ((low J).mono (least ⟨J, rfl⟩))) univ).mul right).exists_form L (D := (n * B) • walls (fun _ => b) + std n v) (S := ∅)
    (E := fun i => (std n (∑ J, η J i)).mapDomain ((μ.x i).2 • ·)) (by simpa using tendsto_finsetSum univ fun J _ => small J)
    (fun i => Finsupp.mapDomain_nonneg (Filling.Divisor.std_nonneg (sum_nonneg fun J _ => (poles J i).1))) <| (part b).mono fun i h => by
      refine (and_iff_left_of_imp fun m y => (((𝒴.Y i).exists_on m).choose_spec.2 y).mono (by simp)).2 ?_
      rw [Pi.mul_apply, Finset.sum_apply, sum_mul]
      refine sum_mem fun J _ => (𝒴.Y i).mul_mem' ((𝒴.Y i).mul_mem ((𝒴.Y i).mul_mem (level i).mem (h.2 J).1) ((μ.T i).move_mem (μ.x i)
        ((𝒴.Y i).forms_mono (add_le_add_right (std_mono (single_le_sum (fun J _ => (poles J i).1) (mem_univ J))) _) (poles J i).2))) (mκ i) ?_
      simp only [map_sub, Finsupp.mapDomain_add, Finsupp.mapDomain_sub]; abel
  exact ⟨z, mem, conv.unique (.mul (.sum (fun J => ((up.conv L).mul ((high b J).conv L)).mul (μ.conv L ((h J).mild rfl pB))) _) (right.conv L))⟩

variable {X : Target L.toFibre} {N : Set X.G}

theorem exists_lifted (C : Core X m w B e N) (big : Tendsto M 𝒰 atTop) (pB : 0 ≤ B) (pe : 0 < e) : ∃ (r : L.Pt → Bop V.K) (F : _) (f : Fin m → _), (∀ᶠ y in L.gauss.mean.ae, (r y).lattice = ball 0) ∧
    Lifts L (std n w) 0 F ((∑ l, (fun _ => C.c l) * C.f l) * r) ∧ (∀ l, ∃ t, Lifts L (std n w) t (f l) (C.f l * r)) ∧ ∀ μ : Motion 𝒴, ∃ (z : Fin n → Fin m → _) (a : Fin m → L.Pt → Bop V.K) (p d : _),
      1 - e ≤ L.gauss.rank p ∧ (d ∈ L.forms (std n (e • 1 + e • 1)) ∧ 1 - e ≤ L.gauss.rank d) ∧
      (∀ l, L.gauss.rank (d * a l - limit L (f l) ∘ μ.pt) ≤ e ∧ ∃ S : Set Site, S.Countable ∧ ∀ y, (a l y).On S) ∧
      ∀ b, (∀ l, z b l ∈ L.forms ((n * B) • walls (fun _ => b) + std n (e • 1 - w))) ∧ L.gauss.rank (∑ l, z b l * a l - p) ≤ n ^ 2 * e := by
  have of (l) := off_of_on (C.on.2 l).2 C.off
  obtain ⟨g, fix, off⟩ := L.exists_perm_off L.countable (b := Sum.elim C.g (Option.elim' C.d (Function.uncurry C.z))) (fun l => ⟨_, (C.mem l).1⟩) of
    (Sum.rec (fun l => ⟨_, (C.mem l).2.1⟩) (Option.rec ⟨_, C.narrow.1⟩ fun p => ⟨_, (C.mem _).2.2 _⟩))
  choose s deep using fun p => L.gauss.exists_vanishes (D := Option.elim' (std n (e • 1)) (fun p : _ × Fin m => B • walls p.1 + std n (e • 1 - w)) p)
    (L.perm_mem (a := Option.elim' C.d (Function.uncurry C.z) p) g (p.rec (by simpa using C.narrow.1) fun p => (C.mem p.2).2.2 p.1))
  obtain ⟨u, u', inv, ou, lift⟩ := exists_lifts L big fun p => ⟨deep p, off (.inr p)⟩
  choose z lz using lift
  choose t deep using fun l => L.gauss.exists_vanishes (D := std n w) (a := Sum.elim C.f (fun l => u' * g • C.g l) l)
    (l.rec (C.mem · |>.1) fun l => L.mul_mem' inv.right.mem (L.perm_mem g (C.mem l).2.1))
  obtain ⟨r, r', unit, _, lift⟩ := exists_lifts L big (D := fun _ => std n w) (t := Option.elim' 0 t) (f := Option.elim' (∑ l, (fun _ => C.c l) * C.f l) (Sum.elim C.f fun l => u' * g • C.g l))
    (Option.rec ⟨C.integral.vanishes, .sum fun l _ => .mul (off_of_on (fun _ => (C.on.2 l).1) C.off) (of l)⟩ fun l => ⟨deep l, l.rec of fun l => ou.mul (off (.inl l))⟩)
  choose f lf using lift
  refine ⟨r, f none, fun l => f (some (.inl l)), lattice_inverse unit, lf none, fun l => ⟨_, lf (some (.inl l))⟩, fun μ => ?_⟩
  choose κ level _ using fun i => exists_level (𝒴.Y i) (D := std n (e • 1 + e • 1) - (std n (e • 1 + e • 1)).mapDomain ((μ.x i).2 • ·)) (by simp) Set.infinite_univ
  choose κ' mκ one lattice using (level · |>.inv)
  have up : Above 0 κ := .of_forall fun i => (level i).lattice.mono fun _ e => by simp [e]
  have up' : Above 0 κ' := .of_forall fun i => (lattice i).mono fun _ e => by simp [e]
  have π {a b} (h : same L.toFibre a b) : (same _).mk' a = (same _).mk' b := (same _).eq.2 h
  have back (x) : (same L.toFibre).mk' (limit L κ) * ((same _).mk' (limit L κ') * x) = x := by
    rw [← mul_assoc, ← map_mul, π (same_of_ae (b := 1) ?_), _root_.map_one, one_mul]
    filter_upwards [(up.conv L).mul (up'.conv L), L.ae_of fun i => (one i).filter_mono (𝒴.Y i).gauss.ae_le] with y a e using Goes.unique a .one e
  obtain ⟨d, ν, full, rows⟩ := exists_rows (L := L) μ pB (e • 1 - w) up (level · |>.mem)
  choose Z mem eq using fun b l => (rows b).2 fun J => lz (some (J, l))
  have md := μ.limit_mem L (lz none).mild'
  obtain ⟨a, ma, _, conv⟩ := ((μ.above (lz none).mild').choose_spec.mul up).exists_form' L (S := ∅) (((lz none).mem (map_add (std n) ..).ge pe).mono fun i m =>
    have m := (𝒴.Y i).mul_mem' ((μ.T i).move_mem (μ.x i) m) (level i).mem (add_sub_cancel ..); ⟨m, fun y => (((𝒴.Y i).exists_on m).choose_spec.2 y).mono (by simp)⟩)
  have ea := same_of_ae (conv.unique ((μ.conv L (lz none).mild').mul (up.conv L)))
  have mf (j) := μ.limit_mem L (lf j).mild'
  have cancel (p l) : same L.toFibre (limit L (z p) * limit L (f (some (.inr l)))) (g • (Option.elim' C.d (Function.uncurry C.z) p * C.g l) * r) :=
    same_of_ae (((lz _).ae.mul (lf _).ae).trans ((inv.mul.filter_mono L.gauss.ae_le).mono fun y (e : u y * u' y = 1) => by simp [mul_assoc, ← mul_assoc (u y), e]))
  let P (J) := ∑ l, limit L (z (some (J, l))) * limit L (f (some (.inr l)))
  have mP (J) : P J ∈ (μ.forms L).ring := sum_mem fun l _ => mul_mem (μ.limit_mem L ((lz (some (J, l))).mild rfl pB)) (mf _)
  have eP (J) : same L.toFibre (P J) (g • (∑ l, C.z J l * C.g l) * r) := by rw [smul_sum, sum_mul]; exact (same _).finsetSum _ fun l _ => cancel ..
  refine ⟨Z, fun l => limit L κ' * limit L (f (some (.inr l))) ∘ μ.pt, ν * P 0 ∘ μ.pt, a, ?_, ⟨ma, ?_⟩,
    fun l => ⟨?_, support_mul (limit_on L (⟨_, mκ ·⟩)) ((limit_on L (lf _).mild'.ring).imp fun _ => .imp_right fun h _ => h _)⟩, fun b => ⟨mem b, ?_⟩⟩
  · linarith [le_rank_mul ν (P 0 ∘ μ.pt), μ.rank_eq (mP 0), rank_of_same (eP 0), le_rank_mul (g • ∑ l, C.z 0 l * C.g l) r, rank_of_lattice (lattice_inverse unit), C.full 0,
      L.gauss.rank_perm (a := ∑ l, C.z 0 l * C.g l) g]
  · linarith [rank_of_same ea, le_rank_mul (limit L (z none) ∘ μ.pt) (limit L κ), μ.rank_eq md, rank_of_same (b := g • C.d * u) (same_of_ae (lz none).ae), le_rank_mul (g • C.d) u, C.narrow.2,
      rank_of_lattice (lattice_inverse inv), L.gauss.rank_perm (a := C.d) g, rank_of_lattice ((up.conv L).lattice big (.of_forall fun i => (level i).lattice.mono fun _ e => ⟨0, le_rfl, e⟩))]
  · rw [rank_of_same (b := (limit L (z none) * limit L (f (some (.inr l))) - limit L (f (some (.inl l)))) ∘ μ.pt) ((same _).eq.1 (show (same _).mk' _ = (same _).mk' _ by
      simp only [Pi.sub_comp, Pi.mul_comp, map_sub, map_mul, π ea, mul_assoc, back])), μ.rank_eq (sub_mem (mul_mem md (mf _)) (mf _)),
      rank_of_same ((same _).sub (cancel ..) (same_of_ae (lf _).ae)), ← sub_mul, Option.elim'_some, Sum.elim_inl, ← fix, ← smul_sub]
    exact (rank_mul_le _ _).1.trans ((L.gauss.rank_perm g).trans_le (C.divide l))
  rw [rank_of_same (b := ∑ J, d b J * (P J - P 0) ∘ μ.pt) ((same _).eq.1 (show (same _).mk' _ = (same _).mk' _ from ?_))]
  · refine (rank_sum_le _).trans ((sum_le_card_nsmul _ _ e fun J _ => ?_).trans (by simp))
    grw [(rank_mul_le _ _).2, μ.rank_eq (sub_mem (mP J) (mP 0)), rank_of_same ((same _).sub (eP J) (eP 0)), ← sub_mul, (rank_mul_le _ _).1, ← smul_sub, Frames.List.rank_perm, C.agree]
  have e (J) : P J ∘ μ.pt = ∑ l, limit L (z (some (J, l))) ∘ μ.pt * limit L (f (some (.inr l))) ∘ μ.pt := by ext1; simp [P]
  simp only [Pi.sub_comp, mul_sub, sum_sub_distrib, ← sum_mul, map_sub, map_mul, π (same_of_ae (rows b).1), sub_left_inj]
  simp only [e, map_sum, map_mul, π (same_of_ae (eq _ _)), mul_assoc, back, sum_mul, mul_sum]
  exact sum_comm

def Motion.Keeps (μ : Motion 𝒴) (X : Target L.toFibre) (T : Stalk V.K X.G X.P) (ψ : Cell X.G) : Prop := μ.Spans (fun y => T.K (X.pt y) ψ) ∧
  ∃ R χ, X.V.Fits R χ ∧ R.sites = T.sites ∧ ∀ᶠ y in L.gauss.mean.ae, R.K (X.pt y) χ = T.K (X.pt (μ.pt y)) ψ

theorem exists_movable (C : Core X m (w - e • 1) B e N) (big : Tendsto M 𝒰 atTop) (pB : 0 ≤ B) (pe : 0 < e) (deep : e ≤ θ) (large : (n ^ 2 + 3 + 1 / θ) * e ≤ e') :
    ∃ (U : Set Site) (q : 𝒴.Fun), (U.Countable ∧ U.Infinite ∧ Disjoint L.sites U) ∧ (∀ i y, (q i y).On U) ∧
      (∀ᶠ i in 𝒰, (𝒴.Y i).gauss.Integral (std n w) (q i) ∧ (1 - e') * (θ * M i) ≤ (𝒴.Y i).gauss.length 0 (θ * M i) (q i)) ∧
      ∀ (μ : Motion 𝒴) (ν : 𝒴.Fun) (b : ℝ), (∀ j, μ.Keeps X (C.T j) (C.ψ j)) → Above 0 (μ.map q * ν) → (∀ i, ν i ∈ (𝒴.Y i).ring) →
        (∀ᶠ i in 𝒰, ν i ∈ (𝒴.Y i).forms (std n w - (std n w).mapDomain ((μ.x i).2 • ·)) ∧ (∀ y, (ν i y).On U) ∧ ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, ∃ c, |c| ≤ b ∧ (ν i y).lattice = ball c) →
        ∃ F, Conv L (μ.map q * ν) F ∧ Nonempty (Slider X m U w (n * B) θ e' F) := by
  have := 𝒴.countable; have := C.finite; have := Fintype.ofFinite C.κ
  have pθ := pe.trans_le deep
  obtain ⟨r, q, f, unit, lq, lf, rows⟩ := exists_lifted C big pB pe
  choose t lf using lf
  choose S count on using fun i => (𝒴.Y i).exists_sites (a := Option.elim' (q i) (f · i)) (Option.rec (lq.mild'.ring i) fun l => (lf l).mild'.ring i)
  obtain ⟨R, cR, infinite, dR⟩ := exists_infinite L.countable
  obtain ⟨U, sub, sites, on⟩ : ∃ U, C.U ⊆ U ∧ (U.Countable ∧ U.Infinite ∧ Disjoint L.sites U) ∧ ∀ j i y, (Option.elim' (q i) (f · i) j y).On U :=
    ⟨C.U ∪ R ∪ (⋃ i, S i) \ L.sites, fun _ m => .inl (.inl m), ⟨(C.countable.union cR).union ((Set.countable_iUnion count).mono Set.sdiff_subset),
      infinite.mono fun _ m => .inl (.inr m), (C.off.union_right dR).union_right Set.disjoint_sdiff_right⟩,
      fun j i y => ((on i j y).inter (show Bop.On L.sitesᶜ _ from j.rec (lq.off i y) fun l => (lf l).off i y)).mono fun _ m => .inr ⟨Set.mem_iUnion_of_mem i m.1, m.2⟩⟩
  have drop {a w s} (h : L.gauss.Integral (std n w) a) (l : s ≤ 0) : L.gauss.length s θ a = L.gauss.length 0 θ a := by simpa [Frames.List.depth] using h.length_eq (s := s) (by simpa) θ
  have lose : 3 * e + n ^ 2 * e ≤ e' := by linarith [show 0 ≤ 1 / θ * e by positivity]
  have square : 0 ≤ n ^ 2 * e := by positivity
  have long : (1 - e') * θ < L.gauss.length 0 θ (∑ l, (fun _ => C.c l) * C.f l) := by
    grw [← Cover.Flags.length_anti _ _ _ pe.le, ← Cover.Flags.le_length _ _ deep, ← large,
      ← show 1 - e ≤ Cover.Flags.share L.gauss e _ from le_of_mul_le_mul_right (C.unit.trans ((Cover.Flags.length_le L.gauss (∑ l, (fun _ => C.c l) * C.f l) pe.le).trans_eq (by rw [sub_zero, mul_comm]))) pe]
    all_goals field_simp; nlinarith
  have poles {t q f} (h : Lifts L (std n (w - e • 1)) t q f) := h.mem (E := std n w) (by simp) pe
  refine ⟨U, q, sites, on none, ?_, fun μ ν b keeps int ring level => ?_⟩
  · filter_upwards [poles lq, lq.above, (L.tendsto_length lq.conv 0 θ).eventually_const_le (long.trans_eq (length_unit unit ..).symm)] with i m a l
    exact ⟨(((𝒴.Y i).gauss.vanishes_iff_ae m).2 (by simpa using a)).integral, by rwa [le_div_iff₀ (𝒴.scaled.pos i), zero_mul, mul_assoc] at l⟩
  have up : Above (-1) ν := (level.and (big.eventually_ge_atTop b)).mono fun i h => h.1.2.2.mono fun _ ⟨c, l, e⟩ => e.trans_le (ball_le_ball (by linarith [abs_le.1 l, h.2]))
  obtain ⟨ρ, cρ, oρ⟩ : ∃ ρ, Conv L ν ρ ∧ ∃ S : Set Site, S.Countable ∧ ∀ y, (ρ y).On S := ⟨_, up.conv L, limit_on L ring⟩
  have lattice := cρ.lattice big (level.mono fun _ => (·.2.2))
  have form {t q f} (h : Lifts L (std n (w - e • 1)) t q f) (o : ∀ i y, (q i y).On U) :
      ∃ F ∈ L.forms (std n w), (∀ y, (F y).On U) ∧ Conv L (μ.map q * ν) F ∧ F =ᶠ[L.gauss.mean.ae] limit L q ∘ μ.pt * ρ := by
    obtain ⟨F, mem, off, conv⟩ := ((μ.above h.mild').choose_spec.mul up).exists_form' L (S := Uᶜ) ((level.and (poles h)).mono fun i h =>
      ⟨(𝒴.Y i).mul_mem' ((μ.T i).move_mem _ h.2) h.1.1 (add_sub_cancel ..), fun y => ((o i _).mul (h.1.2.1 y)).mono (by simp)⟩)
    exact ⟨F, mem, by simpa [Off] using off, conv, conv.unique ((μ.conv L h.mild').mul cρ)⟩
  obtain ⟨F, mF, oF, conv, eF⟩ := form lq (on none)
  choose g mg og _ eg using fun l => form (lf l) (on (some l))
  obtain ⟨z, a, p, d, full, narrow, divide, rows⟩ := rows μ
  choose spans T χ fits where_ eq using keeps
  have block : ∀ᶠ y in L.gauss.mean.ae, Stalk.block T χ (X.pt y) = Stalk.block C.T C.ψ (X.pt (μ.pt y)) := (eventually_all.2 eq).mono fun _ e => congrArg Lin.Sub.pi (funext e)
  have size := (Motion.Spans.pi spans).rk_relImage (.const ⊥) C.R
  simp only [bot_sup_eq] at size
  have mq := μ.limit_mem L lq.mild'
  have mf (l) := μ.limit_mem L (lf l).mild'
  have less (a b : Bop V.K) (A) : exc (Bop.val (a * b)).range A ≤ exc (Bop.val a).range A := excess_mono₃ ((Map.range_mul ..).trans_le (Lin.Map.image_mono _ le_top)) le_rfl
  have inside (l) : (L.gauss.mean fun y => exc (Bop.val (g l y)).range (C.R.relImage (Stalk.block T χ (X.pt y)))) ≤ 0 := by
    let φ (y) := exc (Bop.val (limit L (f l) y)).range (C.R.relImage (Stalk.block C.T C.ψ (X.pt y)))
    refine (L.gauss.mean.mono_ae (g := fun y => φ (μ.pt y)) (((eg l).and block).mono fun y e => by rw [e.1, e.2]; exact less ..)).trans
      (le_of_eq_of_le ?_ ((L.gauss.mean.mono_ae (f := φ) ((lf l).ae.mono fun y e => by simp only [φ, e]; exact less ..)).trans (C.inside l)))
    simpa [φ, exc, Stalk.block, size] using (Motion.Spans.pi spans).rk_relImage (.range (.of_mem (mf l).choose_spec)) C.R
  have sum : F =ᶠ[L.large] ∑ l, (fun _ => C.c l) * g l := by
    have : same L.toFibre (limit L q ∘ μ.pt) ((∑ l, (fun _ => C.c l) * limit L (f l)) ∘ μ.pt) :=
      (μ.rank_eq (sub_mem mq (sum_mem fun l _ => mul_mem ⟨_, (μ.forms L).const_mem _⟩ (mf l)))).trans_le (same_of_ae (lq.ae.trans
        ((eventually_all.2 (lf · |>.ae)).mono fun y e => by simp [e, sum_mul, mul_assoc])))
    refine eventuallyEq_iff_sub.2 (L.gauss.eq_zero_of_rank (sub_mem mF (sum_mem fun l _ => L.mul_mem' (L.const_mem _) (mg l))) ?_)
    exact (same _).trans (same_of_ae eF) ((same _).trans ((same _).mul this ((same _).refl _)) (same_of_ae ((eventually_all.2 eg).mono fun y e => by simp [e, sum_mul, mul_assoc])))
  have integral := ((L.gauss.vanishes_iff_ae (t := 0) mF).2 ((conv.and (ae_eventually L int)).mono fun y h => by
    simpa using Bop.deep_iff.1 (Goes.deep 𝒴.scaled h.1 (h.2.mono fun _ => Bop.deep_iff.2)))).integral
  obtain ⟨s, neg, keep⟩ := ((eventually_le_atBot 0).and (μ.length_eq mq θ)).exists
  refine ⟨F, conv, ⟨Fin m, C.c, g, fun l => a l * ρ, z, p * ρ, d, _, by simp, .mono (.of (.relImage (.const (On.mono C.on.1 C.off.subset_compl_left)) (Fam.pi (U := .univ) fun j =>
    ⟨X.reads (fits j) (C.off.mono_right (where_ j ▸ (C.fits j).2.2)), fun _ => On.mono ((T j).on_K ..) (by simp)⟩).reads)
      fun y => Class.relImage _ C.on.1 (Class.pi _ fun j => On.mono ((T j).on_K ..) (where_ j ▸ (C.fits j).2.2))) sub,
    fun _ p => ⟨_, ‹_›, T, χ, C.R, fits, by simpa [Stalk.block] using p.le⟩, fun l => ⟨(C.on.2 l).1.mono sub, og l⟩, oF,
    fun l => ⟨mg l, fun b => L.forms_mono (add_le_add_right (std_mono fun k => by simp; linarith) _) ((rows b).1 l)⟩, integral, ?_, sum, inside, ?_, fun b => ?_,
    by linarith [le_rank_mul p ρ, rank_of_lattice lattice], ⟨L.forms_mono (std_mono fun k => by simp; linarith) narrow.1, by linarith [narrow.2]⟩, fun l => ?_,
    fun l => support_mul (divide l).2 oρ⟩⟩
  · rw [← drop integral neg, length_ae eF, length_unit lattice, keep, length_ae lq.ae, length_unit unit, drop C.integral neg]; exact long.le
  · have rank : 1 - e ≤ L.gauss.rank (∑ l, (fun _ => C.c l) * g l) := by
      rw [← L.gauss.rank_congr sum, rank_of_same (same_of_ae eF)]
      linarith [le_rank_mul (limit L q ∘ μ.pt) ρ, rank_of_lattice lattice, μ.rank_eq mq, rank_of_same (same_of_ae lq.ae), rank_of_lattice unit,
        le_rank_mul (∑ l, (fun _ => C.c l) * C.f l) r, le_of_mul_le_mul_right (C.unit.trans ((L.gauss.length_le pe.le _).trans_eq (by rw [sub_zero, mul_comm]))) pe]
    have thin := C.thin
    rw [← show (L.gauss.mean fun y => rk (C.R.relImage (Stalk.block T χ (X.pt y)))) = L.gauss.mean fun y => rk (C.R.relImage (Stalk.block C.T C.ψ (X.pt y))) from
      .trans (mean_congr _ (block.mono fun _ e => by rw [e]; rfl)) size] at thin
    refine (Weight.mono _ (g := fun y => m * rk (C.R.relImage (Stalk.block T χ (X.pt y))) + 1 +
      2 * (∑ l, exc (Bop.val (g l y)).range (C.R.relImage (Stalk.block T χ (X.pt y))) - (∑ l, C.c l * g l y).rank)) fun y => ?_).trans ?_
    · rw [← Stalk.block]; generalize C.R.relImage _ = A
      have := (rank_cosection (g · y) C.c 0 A).1
      grw [rk_finsetSup_le, sum_le_sum fun l _ => Lin.Map.rk_image_le (Bop.val (C.c l)) A] at this
      simp at this
      exact abs_le.2 ⟨by linarith, by linarith [show (∑ l, C.c l * g l y).rank ≤ 1 from rk_le_one _, sum_nonneg (s := univ) fun l _ => exc_nonneg (Bop.val (g l y)).range A]⟩
    simp [Frames.List.rank] at rank ⊢; linarith [sum_nonpos (s := univ) fun l _ => inside l]
  · simp only [← mul_assoc, ← sum_mul, ← sub_mul]
    grw [(rank_mul_le _ _).1, (rows b).2]; linarith
  · grw [rank_of_same (b := (d * a l - limit L (f l) ∘ μ.pt) * ρ) (same_of_ae ((eg l).mono fun y e => by simp [e, sub_mul, mul_assoc])), (rank_mul_le _ _).1, (divide l).1]
    linarith

end SteinbergForms.Canonical.Folding.Based
