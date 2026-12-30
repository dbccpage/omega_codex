import Gln.GaussianModel.SteinbergForms.Canonical.Macaulay
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.RegularModule
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations RankTwoForms ValuedField Finset Filter Topology Filling Filling.FilledFibreForms
open SteinbergRankThree (Bop)
open Divisor (std)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable {K : Lin} [Tensor K] [ValuedField K] {J : Type} [Fintype J]

theorem act_finsetSup {ι κ α : Type} [Finite ι] [Finite κ] (f : K.Map ι κ) (s : Finset α) (X : α → K.Mod ι) :
    f.act (s.sup X) = s.sup fun a => f.act (X a) := apply_sup_eq_sup_comp _ (act_sup f) (act_bot f)

def values {P : Type} (a : J → P → Bop K) (y : P) : K.Mod Unit := univ.sup fun j => (a j y).lattice

theorem values_within {P : Type} (a : J → P → Bop K) (y t) : values a y ≲ ball t := finsetSup_within_iff.2 fun _ _ => (Bop.lattice_within _).trans (by simp)

variable [SteinbergRankThree.Datum]

theorem columns_row {m : Type} [Finite m] (V : K.Sub m) (f : J → Bop K) :
    columns V (.of fun (_ : Unit) => f) = (univ.sup fun j => (diag m (Bop.val (f j))).act (lat V)).right Unit := by
  ext z; rw [columns, mem_act, Lin.Sub.mem_right]
  constructor
  · rintro ⟨x, h, rfl⟩ u
    rw [left_toMap_apply]
    exact sum_mem fun j _ => le_sup (f := fun j => (diag m (Bop.val (f j))).act (lat V)) (mem_univ j) ((mem_act _).2 ⟨_, Lin.Sub.mem_right.1 h j, rfl⟩)
  · intro h
    obtain ⟨y, m, e⟩ := exists_sum_eq (h ())
    choose x m r using fun j => (mem_act _).1 (m j)
    refine ⟨fun p => x p.1 p.2, Lin.Sub.mem_right.2 m, funext fun ⟨u, k⟩ => congrFun (g := fun k => z (u, k)) ((left_toMap_apply (.of fun (_ : Unit) => f) _ u).trans ?_) k⟩
    exact (sum_congr rfl fun j _ => r j).trans e

variable {n : ℕ} [NeZero n] (Y : Fibre n K) {a : J → Y.Pt → Bop K} {v w δ : Fin 2 → ℝ} {θ : ℝ} {D E : Divisor n}

@[simp] theorem height_std (w) : Y.gauss.height (std n w) = 0 := by
  rw [Divisor.std_apply, map_sum]; exact sum_eq_zero fun k _ => by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]

omit [NeZero n] in
theorem act_one_ball (D) : (Y.act D D 1).act (ball 0) = lat (Y.frame D) :=
  le_antisymm (le_inf ((Frames.Acts.one le_rfl).act_le_sub _) (Y.act_le (by simpa using .one) .one))
    ((Y.act_self (lat_le_sub _)).ge.trans (act_mono _ (lat_le_ball _)))

variable {Y}

omit [NeZero n] in
theorem act_lat {f} (h : Y.Acts D E f) : (Y.act D E f).act (lat (Y.frame D)) = (Y.act D E f).act (ball 0) := by
  rw [← act_one_ball, ← act_comp, h.comp_one]

omit [NeZero n] in
theorem len_frame {M} (l : M ≤ lat (Y.frame D)) (θ) : len M (twist θ (Y.gauss.lattice D)) = len M (ball θ) := by
  rw [Y.gauss_lattice, twist_lat, inf_comm, len_inf_of_le (l.trans (lat_le_sub _))]

variable (Y) in
def IsRow (v : Fin 2 → ℝ) (a : J → Y.Pt → Bop K) : Prop := ∀ j, Y.Integral (std n v) (a j) ∧ Off Y.sites (a j)

variable (Y) in
def ideal (v : Fin 2 → ℝ) (a : J → Y.Pt → Bop K) (w : Fin 2 → ℝ) := univ.sup fun j => (Y.act (std n (w - v)) (std n w) (a j)).act (ball 0)

variable (Y) in
def rowLength (θ : ℝ) (a : J → Y.Pt → Bop K) : ℝ := Y.gauss.mean fun y => len (values a y ⊓ ball 0) (ball θ)

namespace IsRow
variable (h : IsRow Y v a)
include h

omit [Fintype J] in
theorem acts (w j) : Y.Acts (std n (w - v)) (std n w) (a j) := ⟨by simpa using (h j).1.1, (h j).2⟩

theorem ideal_le (w) : ideal Y v a w ≤ lat (Y.frame (std n w)) :=
  Finset.sup_le fun j _ => le_inf ((h.acts w j).act_le_sub _) (Y.act_le (by simpa using (h j).1) (h j).2)

theorem ae : ∀ᶠ y in Y.gauss.mean.ae, values a y ≤ ball 0 :=
  (eventually_all.2 fun j => (Fibre.integral_iff.2 (h j).1).vanishes.ae).mono fun _ l => Finset.sup_le fun j _ => by simpa using l j

theorem len_jets (E θ) : len (univ.sup fun j => (Y.gauss.onJets E (a j)).act (lat (Y.gauss.jets E))) (ball θ) = rk (Y.frame E) * rowLength Y θ a := by
  obtain ⟨g, b, e, r⟩ := (Exact.matrix (v := Y.gauss) (E := E) (.of fun (_ : Unit) j => ⟨a j, ⟨_, (h j).1.1⟩, (h j).2⟩)).1 θ
  have c {m : Type} [Finite m] (V : K.Sub m) (f : J → Bop K) :
      len (columns V (.of fun (_ : Unit) => f)) (ball θ) = len (univ.sup fun j => (diag m (Bop.val (f j))).act (lat V)) (ball θ) := by
    rw [columns_row, ← ball_right, len_right _ _ (finsetSup_within_iff.2 fun _ _ => diag_within _)]; simp
  refine (c ..).symm.trans (r.trans (congrArg _ (Y.gauss.mean.congr_ae ?_)))
  filter_upwards [e, h.ae] with y e l
  rw [← e, inf_eq_left.2 l]; exact (c ⊤ (a · y)).trans (by simp [values, Bop.lattice])

theorem len_le (w θ) : len (ideal Y v a w) (ball θ) ≤ rk (Y.frame (std n w)) * rowLength Y θ a := by
  rw [← len_frame (h.ideal_le w), Y.gauss.len_eq_jet _ (Y.gauss_lattice _ ▸ (h.ideal_le w).within), ← h.len_jets, height_std, sub_zero, ideal, act_finsetSup]
  refine len_mono_left (sup_mono_fun fun j _ => ?_) _ (finsetSup_within_iff.2 fun _ _ => diag_within _)
  rw [← act_lat (h.acts w j), Y.gauss.act_jet (h.acts w j), ← Y.gauss_lattice]
  exact act_mono _ ((Y.gauss.jet_le ..).trans (by simp))

theorem le_len (w θ) : rk (Y.frame (std n (w - v))) * rowLength Y θ a ≤ len (ideal Y v a w) (ball θ) := by
  rw [← len_frame (h.ideal_le w), ← h.len_jets]
  refine (Y.gauss.len_jet_le (std n (w - v)) θ (Y.gauss_lattice _ ▸ (h.ideal_le w).within)).trans_eq' ?_
  rw [height_std, sub_zero, ideal, act_finsetSup]; congr! 2; funext j
  rw [← act_lat (h.acts w j), Y.gauss.act_jet (h.acts w j), ← Y.gauss_lattice, Y.gauss.onto le_rfl, height_std, neg_zero, twist_zero]

end IsRow

omit [NeZero n] in
theorem sec_le {S g} (h : g ∈ Y.sec S D) (l : D ≤ E) (z : Y.gauss.height (E - D) = 0) : g ∈ Y.sec S E := by
  simpa using Y.mul_mem_sec (F := E) h ⟨1, Fibre.integral_iff.1 (z ▸ Y.gauss.vanishes_one (sub_nonneg.2 l)).integral, .one, rfl⟩

omit [NeZero n] in
@[simp] theorem height_div (P : Poles n) : Y.gauss.height P.div = 0 :=
  (map_sum _ _ univ).trans (sum_eq_zero fun k _ => Y.height_powers k (P k ·) univ)

omit [NeZero n] in
theorem actGerm_le {g} : g ∈ Y.sec Y.sites (E - D) → (Y.actGerm D E g).act (ball 0) ≤ lat (Y.frame E) := by
  rintro ⟨a, h, o, rfl⟩
  rw [Fibre.actGerm_coe ⟨h.1, o⟩]; exact le_inf (Frames.Acts.act_le_sub ⟨h.1, o⟩ _) (Y.act_le h o)

theorem std_mono (l : v ≤ w) : std n v ≤ std n w := sub_nonneg.1 (map_sub (std n) .. ▸ Divisor.std_nonneg (sub_nonneg.2 l))

theorem act_one_le (l : v ≤ w) : (Y.act (std n v) (std n w) 1).act (ball 0) ≤ lat (Y.frame _) := by
  rw [← Fibre.actGerm_coe (.one (std_mono l))]; exact actGerm_le (sec_le Y.one_mem_sec (sub_nonneg.2 (std_mono l)) (by simp))

variable {m : ℕ} {Y : Fibre (m + 1) K}

def poles (η : ℚ) : Mon m →+ Poles (m + 1) := .mk' (fun a k i => η * a k i) fun _ _ => by ext; simp [mul_add]

def grid (η : ℚ) (c : Fin 2 → ℝ) (e : Fin 2 → ℕ) : Fin 2 → ℝ := fun k => c k + η * e k

section
variable (u : Y.Monomials) (d : Disjoint Y.sites u.sites) {η : ℚ} (p : 0 < η) {c : Fin 2 → ℝ}

theorem deg_poles (a : Mon m) : Divisor.deg (poles η a).div = fun k => (η : ℝ) * a.deg k := by
  ext; simp [Poles.deg_div, Poles.deg, poles, Mon.deg_apply, mul_sum]

def multiples (η : ℚ) (c w : Fin 2 → ℝ) (a : Mon m) := (Y.actGerm (std _ c) (std _ w) (u.unit (poles η a))).act (ball 0)

include d p

theorem unit_mem (a : Mon m) (h : ∀ k, w k = v k + η * a.deg k) : u.unit (poles η a) ∈ Y.sec Y.sites (std _ w - std _ v) := by
  have e : std _ w - std _ v = (poles η a).gap + (poles η a).div := by
    rw [Poles.gap_apply, sub_add_cancel, deg_poles, ← map_sub]; congr 1; ext; simp [h]
  refine e ▸ sec_le (Y.sec_anti d.subset_compl_right (u.mem _)) (le_add_of_nonneg_right ?_) (by simp)
  exact sum_nonneg (s := univ) fun k _ => Divisor.powers_nonneg (l := .coord k) (e := (poles η a k ·)) (fun i => Rat.cast_nonneg.2 (mul_nonneg p.le (a k i).cast_nonneg)) univ

theorem act_multiples {a b : Mon m} (h : ∀ k, v k = c k + η * a.deg k) (l : ∀ k, w k = v k + η * b.deg k) :
    (Y.actGerm (std _ v) (std _ w) (u.unit (poles η b))).act (multiples u η c v a) = multiples u η c w (a + b) := by
  rw [multiples, ← act_comp, ← Fibre.actGerm_mul (unit_mem u d p b l) (unit_mem u d p a h), ← AddChar.map_add_eq_mul, ← map_add, add_comm b]; rfl

theorem part_le_act {b : Mon m} {D'} (l : ∀ k, w k = v k + η * b.deg k) (e : D' + (poles η b).div = std (m + 1) w) (le : D' ≤ std _ w) :
    (Y.act D' (std _ w) 1).act (ball 0) ≤ (Y.actGerm (std _ v) (std _ w) (u.unit (poles η b))).act (lat (Y.frame _)) := by
  have i : u.unit (-poles η b) ∈ Y.sec Y.sites (std _ v - D') := by
    convert Y.sec_anti d.subset_compl_right (u.mem (-poles η b)) using 2
    rw [eq_sub_of_add_eq e, map_neg, Poles.gap_apply, deg_poles, show w = v + fun k => (η : ℝ) * b.deg k from funext l, map_add]; abel
  refine le_trans ?_ (act_mono _ (actGerm_le i))
  rw [← act_comp, ← Fibre.actGerm_mul (unit_mem u d p b l) i, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, ← Germ.coe_one,
    Fibre.actGerm_coe (.one le)]

theorem sup_multiples (l : ∀ k, m * η ≤ c k) (e) : (mons m e).sup (multiples u η c (grid η c e)) = lat (Y.frame _) := by
  refine le_antisymm (Finset.sup_le fun a h => actGerm_le (unit_mem u d p a (by simp [grid, mem_monomials₃.1 h]))) ?_
  induction' s : ∑ k, e k using Nat.strong_induction_on with N ih generalizing e
  by_cases z : e = 0
  · subst z
    refine le_sup_of_le (b := 0) (by simp) ?_
    rw [show grid η c 0 = c by ext; simp [grid], multiples, map_zero, AddChar.map_zero_eq_one, ← Germ.coe_one, Fibre.actGerm_coe (.one le_rfl), act_one_ball]
  obtain ⟨k, z⟩ := Function.ne_iff.1 z
  obtain ⟨e, rfl⟩ := le_iff_exists_add'.1 (show Pi.single k 1 ≤ e from fun j => by by_cases j = k <;> simp_all [Nat.one_le_iff_ne_zero])
  have q : (0 : ℝ) < η := by positivity
  rw [← Y.gauss_lattice, Y.graded.lattice_eq (k := k) (e := fun _ => η) (fun _ => rfl) (fun _ => q.le) (by simp [grid]; nlinarith [l k, (e k).cast_nonneg (α := ℝ)])]
  refine Finset.sup_le fun i _ => ?_
  let b : Mon m := Pi.single k (Pi.single i 1)
  have db : b.deg = Pi.single k 1 := by ext j; by_cases h : j = k <;> simp [b, Mon.deg_apply, h]
  have pb : (poles η b).div = .single (.coord k i) η := by
    rw [← Poles.div_single]; congr 1; ext j l; by_cases h : j = k <;> simp [poles, b, h, Pi.single_apply]
  have w j : grid η c (e + Pi.single k 1) j = grid η c e j + η * b.deg j := by simp [grid, db]; ring
  have pos : 0 ≤ Finsupp.single (Wall.coord k i) (η : ℝ) := by simpa using q.le
  rw [Y.gauss.lattice_inf_part pos (sub_add_cancel ..), show Y.gauss.height (.single _ _) = 0 by rw [← pb, height_div], neg_zero, twist_zero, Y.gauss_lattice,
    act_lat (.one (sub_le_self _ pos))]
  refine (part_le_act u d p w (by simp [pb]) (sub_le_self _ pos)).trans ((act_mono _ (ih _ (by simp [← s, sum_add_distrib, -Fin.sum_univ_two]) e rfl)).trans ?_)
  rw [act_finsetSup]
  refine Finset.sup_le fun a h => ?_
  rw [act_multiples u d p (by simp [grid, mem_monomials₃.1 h]) w]; exact le_sup (by simp [db, mem_monomials₃.1 h])

end

theorem rk_std (p : 0 ≤ w) : rk (Y.frame (std _ w)) = Y.unit * (∏ k, w k) ^ m := by
  simp [Y.rk_frame, Divisor.volume, fun k => max_eq_left (a := w k) (b := 0) (p k)]

omit [SteinbergRankThree.Datum] in
theorem len_quot {ι : Type} [Finite ι] {X : K.Sub ι} {M} (l : M ≤ lat X) (p : 0 ≤ θ) : len (lat X) (M ⊔ ball θ) = θ * rk X - len M (ball θ) := by
  rw [← len_lat_ball X p, len_eq_of_le_left l (ball θ)]; ring

namespace IsRow
variable {a : J → Y.Pt → Bop K} (h : IsRow Y v a) (t : 0 ≤ θ)
include h t

theorem grid_le {η : ℚ} (p : 0 < η) {c : Fin 2 → ℝ} (l : ∀ k, m * η ≤ c k) (d e) (z : δ ≤ grid η c e) : let w := grid η c (d + e)
    len ((Y.act (std _ δ) (std _ w) 1).act (ball 0)) (ideal Y v a w ⊔ ball θ) + len (ideal Y v a w) (ball θ) ≤
      θ * rk (Y.frame (std _ w)) + Y.unit * (θ - rowLength Y θ a) * ((∏ k, η * (e k + m : ℝ)) ^ m - (∏ k, η * ((d + e) k : ℝ)) ^ m) := by
  intro w
  obtain ⟨S, cS, o⟩ := Y.exists_sites (a := a) fun j => ⟨_, (h j).1.1⟩
  obtain ⟨u, f⟩ := Y.exists_monomials (Y.countable.union cS)
  obtain ⟨f, f'⟩ := Set.disjoint_union_left.1 f
  have q : (0 : ℝ) < η := by positivity
  have pc k : 0 ≤ c k := le_trans (by positivity) (l k)
  have r : 0 ≤ θ - rowLength Y θ a := sub_nonneg.2 (Y.gauss.mean.le_const fun y => (len_inf_ball_le ..).trans (by
    simpa [abs_of_nonneg t] using mul_le_mul_of_nonneg_left (rk_le_one (span (values a y))) t))
  have U := Y.unit_pos
  have step (e) (b : Mon m) k : grid η c (e + b.deg) k = grid η c e k + η * b.deg k := by simp [grid]; ring
  let Q : Cyclic K m (fun e => Fin (Y.dim (std _ (grid η c e)))) (Y.unit * (θ - rowLength Y θ a) * (η ^ 2) ^ m) :=
    { X e := multiples u η c (grid η c e)
      S e := ideal Y v a (grid η c e) ⊔ ball θ
      torsion := fun {b e} k => (actGerm_le (unit_mem u f p b (by simp [grid, k]))).trans_within (by within)
      mul := fun b e => by
        have i := unit_mem u f p b (step e b)
        have i' := unit_mem (v := grid η c e - v) (w := grid η c (e + b.deg) - v) u f p b fun k => by simp [step]; ring
        refine ⟨_, ?_, fun a k => act_multiples u f p (by simp [grid, k]) (step e b)⟩
        rw [act_sup, ideal, act_finsetSup, act_ball _ θ]
        refine sup_le_sup (sup_mono_fun fun j _ => ?_) (by simpa using twist_le_twist (le_refl θ) ((actGerm_le i).trans (lat_le_ball _)))
        have m w : (a j : Y.Germ) ∈ Y.sec Y.sites (std _ w - std _ (w - v)) := ⟨_, by simpa using (h j).1, (h j).2, rfl⟩
        rw [← act_comp, ← Fibre.actGerm_coe (h.acts _ j), ← Fibre.actGerm_coe (h.acts _ j), ← Fibre.actGerm_mul i (m _),
          (Y.commute_germs (Y.germs_anti f'.subset_compl_right (Y.mem_germs (u.mem _))) (Y.mem_germs ⟨a j, (h j).1, by simpa [Off] using o j, rfl⟩)).eq,
          Fibre.actGerm_mul (m _) i', act_comp]
        exact act_mono _ ((actGerm_le i').trans (lat_le_ball _))
      growth := fun e => by
        have k := h.len_le (grid η c e) θ
        have g : (∏ k, η * (e k : ℝ)) ^ m ≤ (∏ k, grid η c e k) ^ m := by gcongr with k; simp [grid, pc]
        rw [sup_multiples u f p l, len_quot (h.ideal_le _) t]
        rw [rk_std fun k => by have := pc k; dsimp [grid]; positivity] at k ⊢
        simp only [prod_mul_distrib, mul_pow, prod_const, card_univ, Fintype.card_fin] at g
        linear_combination k + Y.unit * (θ - rowLength Y θ a) * g }
  have k := Q.len_corner_le d e (by positivity)
  have s j : w j = grid η c e j + η * (Cyclic.corner m d).deg j := by simp [w, grid]; ring
  have le : std (m + 1) (grid η c e) ≤ std _ w := std_mono fun j => by simp [s]; positivity
  have le' : std (m + 1) δ ≤ std _ (grid η c e) := std_mono z
  have i : (Y.act (std _ δ) (std _ w) 1).act (ball 0) ≤ (mons m e).sup fun a => Q.X (d + e) (Cyclic.corner m d + a) := by
    refine le_trans ?_ ((part_le_act u f p s ?_ le).trans ?_)
    · rw [← one_mul (1 : Y.Pt → Bop K), (Frames.Acts.one le).act_mul (.one le'), act_comp, one_mul]
      exact act_mono _ ((act_one_le z).trans (lat_le_ball _))
    · simp [Divisor.std_apply, s, Poles.div, poles, Cyclic.corner, Fin.sum_univ_succ (n := m)]; abel
    · rw [← sup_multiples u f p l, act_finsetSup]
      exact sup_mono_fun fun a h => by rw [act_multiples u f p (by simp [grid, mem_monomials₃.1 h]) s, add_comm a]
  have j := len_mono_left i (Q.S (d + e)) (finsetSup_within_iff.2 fun a h => Q.torsion (by simp [mem_monomials₃.1 h]))
  rw [show (mons m (d + e)).sup (Q.X (d + e)) = _ from sup_multiples u f p l _, len_quot (h.ideal_le _) t] at k
  simp only [prod_mul_distrib, mul_pow, prod_const, card_univ, Fintype.card_fin]
  linear_combination k + j

theorem deficit_le (p : ∀ k, 0 < δ k) (l : δ ≤ w) :
    len ((Y.act (std _ δ) (std _ w) 1).act (ball 0)) (ideal Y v a w ⊔ ball θ) + len (ideal Y v a w) (ball θ) ≤
      θ * rk (Y.frame (std _ w)) + (θ - rowLength Y θ a) * (rk (Y.frame (std _ δ)) - rk (Y.frame (std _ w))) := by
  let f (η : ℝ) := θ * rk (Y.frame (std _ w)) + Y.unit * (θ - rowLength Y θ a) * ((∏ k, (δ k + η)) ^ m - (∏ k, (w k - (m + 1) * η)) ^ m)
  have r : 0 ≤ θ - rowLength Y θ a := sub_nonneg.2 (Y.gauss.mean.le_const fun y => (len_inf_ball_le ..).trans (by
    simpa [abs_of_nonneg t] using mul_le_mul_of_nonneg_left (rk_le_one (span (values a y))) t))
  have U := Y.unit_pos
  have z := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine (ge_of_tendsto (((by fun_prop : Continuous f).tendsto 0).comp z) ?_).trans_eq (by
    simp [f, rk_std (w := δ) fun k => (p k).le, rk_std (w := w) fun k => (p k).le.trans (l k)]; ring)
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun k => (z.const_mul (m + 1 : ℝ)).eventually_le_const (by simpa using p k : _ < δ k)] with N pos s
  obtain ⟨η, q, i⟩ : ∃ η : ℚ, 0 < η ∧ (N : ℝ)⁻¹ = η := ⟨(N : ℚ)⁻¹, by positivity, by simp⟩
  rw [Function.comp, i]; rw [i] at s
  have q' : (0 : ℝ) < η := by positivity
  have fl {x : ℝ} (p : 0 ≤ x) : ∃ e : ℕ, η * e ≤ x ∧ x ≤ η * e + η :=
    ⟨⌊x / η⌋₊, (le_div_iff₀' q').1 (Nat.floor_le (by positivity)), by linarith [(div_lt_iff₀' q').1 (Nat.lt_floor_add_one (x / η))]⟩
  choose d d₁ d₂ using fun k => fl (sub_nonneg.2 (l k))
  choose e e₁ e₂ using fun k => fl (x := w k - η * d k - m * η) (by linarith [d₁ k, s k])
  have g := h.grid_le (δ := δ) t q (c := fun k => w k - η * (d k + e k)) (fun k => by linarith [e₁ k]) d e fun k => by dsimp [grid]; linarith [d₁ k]
  rw [show grid η _ (d + e) = w by ext; simp [grid]] at g
  refine g.trans ?_
  dsimp only [f]; gcongr with k _ k
  · linarith [e₁ k, d₂ k]
  · exact prod_nonneg fun k _ => by linarith [s k, l k]
  · intro k _; linarith [s k, l k]
  · simp only [Pi.add_apply, Nat.cast_add]; linarith [e₂ k]

theorem exists_narrow (p : ∀ k, 0 < δ k) (l : δ ≤ w) : ∃ u, Y.Integral (std _ δ) u ∧ Off Y.sites u ∧
    (∀ᶠ y in Y.gauss.mean.ae, (u y).lattice ≤ values a y ⊔ ball θ) ∧
      rk (Y.frame (std _ δ)) * (rowLength Y θ a - Y.gauss.length 0 θ u) ≤ rk (Y.frame (std _ w)) * rowLength Y θ a - len (ideal Y v a w) (ball θ) := by
  have one : Y.Acts (std _ δ) (std _ w) 1 := .one (std_mono l)
  have int := act_one_le (Y := Y) l
  set I := ideal Y v a w ⊔ twist θ (lat (Y.frame _))
  obtain ⟨s, hs, z, r⟩ := Y.gauss.exists_solution (A := Unit) (D := fun j : Option J => j.elim (std _ δ) fun _ => std _ (w - v)) (F := fun _ => std _ w)
    (c := fun _ j => j.elim 1 a) (t := fun _ => θ) (fun _ j => by cases j; exacts [one, h.acts w _]) none
    (Z := lat (Y.frame (std _ δ)) ⊓ (Y.act (std _ δ) (std _ w) 1).submodulePreimage I) fun z m => by
      obtain ⟨_, i, y, hy, e⟩ := Lin.Sub.mem_sup.1 ((mem_preact _).1 m.2)
      obtain ⟨x, hx, rfl⟩ := exists_sum_eq i
      choose b hb r using fun j => (mem_act _).1 ((act_lat (h.acts w j)).ge (hx j))
      refine ⟨fun | none => z | some j => -b j, rfl, fun j => (Y.gauss_lattice _).ge (by cases j; exacts [m.1, neg_mem (hb _)]), fun _ => ?_⟩
      rw [Y.gauss_lattice, Fintype.sum_option]
      change sub.onMap (Y.act (std _ δ) _ 1) z + ∑ j, sub.onMap (Y.act (std _ (w - v)) _ (a j)) (-b j) ∈ _
      simp only [map_neg, r, sum_neg_distrib, ← sub_eq_add_neg]; exact (eq_sub_of_add_eq' e ▸ hy :)
  refine ⟨s none, Fibre.integral_iff.1 (hs none).1, (hs none).2, ?_, ?_⟩
  · filter_upwards [(z ()).ae, eventually_all.2 fun j => (hs (some j)).1.vanishes.ae] with y z b
    simp only [Option.elim, height_std, sub_zero, Fintype.sum_option, one_mul, Pi.add_apply, Finset.sum_apply, Pi.mul_apply] at z b
    rw [← add_sub_cancel_right (s none y) (∑ j, a j y * s (some j) y), Bop.lattice, map_sub]
    refine (act_sub_le ..).trans (sup_le (le_sup_of_le_right z) (le_sup_of_le_left ?_))
    refine sum_induction _ (fun f : Bop K => f.lattice ≤ _) (fun _ _ f g => ?_) (by simp [Bop.lattice]) fun j _ => le_sup_of_le (mem_univ j) ?_
    · rw [Bop.lattice, map_add]; exact (act_add_le ..).trans (sup_le f g)
    · rw [Bop.lattice, map_mul, ValuedField.act_mul]; exact act_mono _ (b j)
  · have d := h.deficit_le t p l
    have k := len_eq_of_le_right (lat (Y.frame (std _ δ))) (Z := twist θ (lat (Y.frame _))) (Y := (Y.act (std _ δ) (std _ w) 1).submodulePreimage I)
      (act_le_iff.1 (by rw [act_twist, act_lat one]; exact le_sup_of_le_right (twist_le_twist le_rfl int)))
    rw [← len_inf_of_le (int.trans (lat_le_sub _)), sup_inf_assoc_of_le _ ((h.ideal_le w).trans (lat_le_sub _)), inf_comm, ← twist_lat] at d
    rw [len_twist_self _ t, span_lat, ← len_act_eq _ _ _ (by rw [act_lat one]; within), act_lat one] at k
    have r := r θ
    simp only [Option.elim, Frames.List.depth, height_std, neg_zero, sub_zero, Y.gauss_lattice] at r
    change len _ I + _ ≤ _ at d
    change len (lat (Y.frame (std _ δ)) ⊓ (Y.act (std _ δ) (std _ w) 1).submodulePreimage I) (twist θ (lat (Y.frame (std _ δ)))) ≤ rk (Y.frame (std _ δ)) * _ at r
    linarith

end IsRow
end SteinbergForms.Canonical
