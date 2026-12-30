import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Toric.ExponentCells
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.UnitsLargeSets

noncomputable section
namespace SteinbergForms.Canonical.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filling.Frames Lin.Sub Finset
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Divisor (mono)
open Maass.Reduction.ValuationRanks.Valuations (diag)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) {D E : Divisor n} {σ : Y.Pt → Bop K}
  {c t : ℝ}

def UnitAt (v : Y.Vertex) (σ : Y.Pt → Bop K) : Prop := (∀ᶠ y in v.mean.ae, Deep 0 (σ y)) ∧ v.length 0 1 σ = 1

theorem preact_unit (v : Y.Vertex) (h : Y.Acts D E σ) (d : Divisor.deg D ≤ Divisor.deg E) (z : v.height D = v.height E)
    (u : UnitAt v σ) : sub (Y.frame D) ⊓ (Y.act D E σ).submodulePreimage (twist t (v.lattice E)) ≤ twist t (v.lattice D) := by
  obtain ⟨w, i, -, inv⟩ := Bop.exists_inverse_of_lattice (Filling.Limit.lattice_eq_ball (Filling.Limit.deep_of_lenIn fun s =>
    ((v.lenIn_value s 0 h.mem h.off).trans (v.length_eq_zero (u.1.mono fun _ => Bop.deep_iff.1) s)).le) ((v.lenIn_value 0 1 h.mem h.off).trans u.2))
  rw [preact_twist, ← twist_sub t, ← Hom.map_inf, ← v.into d]
  refine (twist t).mono (inf_le_inf_left _ (act_le_iff.1 ?_))
  rw [show v.jet D E = (diag _ (Bop.val w)).comp ((v.jet E E).comp (Y.act D E σ)) by
    rw [v.jet_act E h.mem h.off]; ext1 x; simpa using congr(diag _ (Bop.val $inv) (v.jet D E x)).symm, act_comp, act_comp]
  grw [act_le_iff.2 le_rfl, v.jet_le, lat_le_ball, act_twist, Filling.Limit.diag_act_le (Bop.deep_iff.2 i.le)]; simp [z]

variable (n) in
structure Corner (A : Type) where
  k : Fin n
  ρ : A → Fin 2 → Fin n → ℝ
  (R t μ B : ℝ)
  zero (a j) : ρ a j k = 0
  le (a j i) : |ρ a j i| ≤ B
  R_pos : 0 < R
  R_le : R ≤ B
  μ_pos : 0 < μ
  fine : 16 * μ * B ≤ t

namespace Corner
variable {A : Type} [Fintype A] (C : Corner n A) {x y w : Fin 2 → ℝ}

theorem B_pos : 0 < C.B := C.R_pos.trans_le C.R_le
theorem t_pos : 0 < C.t := lt_of_lt_of_le (by have := C.B_pos; have := C.μ_pos; positivity) C.fine

def div : (Fin 2 → ℝ) →ₗ[ℝ] Divisor n := ∑ j, Finsupp.lsingle (Wall.coord j C.k) ∘ₗ .proj j

theorem div_apply (x) : C.div x = ∑ j, .single (.coord j C.k) (x j) := by simp [div]
@[simp] theorem deg_div (x) : Divisor.deg (C.div x) = x := by ext j; fin_cases j <;> simp [div_apply]
theorem div_mono (l : x ≤ y) : C.div x ≤ C.div y := by simp only [div_apply]; exact sum_le_sum fun j _ => by simpa using l j

theorem height_div {r} (z : ∀ j, r j C.k = 0) (x) : (T.vertex 1 r).height (C.div x) = 0 := by
  rw [div_apply, map_sum]; refine sum_eq_zero fun j _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, ← one_smul (Matrix.SpecialLinearGroup (Fin n) ℚ_[SteinbergRankThree.Datum.ℓ]) (Wall.coord _ _), T.height_eq, z, smul_zero]

def near (_ : Fin 2) (i : Fin n) : ℝ := if i = C.k then 0 else C.R

theorem near_mem (j i) : C.near j i ∈ Set.Icc 0 C.R := by unfold near; split <;> simp [C.R_pos.le]

theorem pair_near (f) : pair f C.near = (∑ j, ∑ i ∈ {C.k}ᶜ, (f j i : ℝ)) * C.R := by
  simp only [pair, sum_mul]; congr! 1 with j
  rw [Fintype.sum_eq_add_sum_compl C.k]; simp +contextual [near, sum_congr rfl fun i (h : i ∈ ({C.k}ᶜ : Finset _)) => ite_eq_right (by simpa using h : ¬i = C.k)]

def good (c : ℝ) (x : Fin 2 → ℝ) := Y.gauss.lattice (C.div x) ⊓ univ.inf fun a => twist (-c) ((T.vertex 1 (C.ρ a)).lattice (C.div x))

abbrev small (x : Fin 2 → ℝ) := twist C.t ((T.vertex 1 C.near).lattice (C.div x))

theorem good_le (a) : C.good T c x ≤ twist (-c) ((T.vertex 1 (C.ρ a)).lattice (C.div x)) := inf_le_of_right_le (inf_le (mem_univ a))
theorem good_frame : C.good T c x ≤ sub (Y.frame (C.div x)) := inf_le_of_left_le inf_le_left

theorem good_mono {c'} (l : c ≤ c') : C.good T c x ≤ C.good T c' x := inf_le_inf_left _ (inf_mono_fun fun _ _ => twist_le_twist (neg_le_neg l) le_rfl)

theorem act_good (o : Off Y.sites σ) (g : Y.gauss.Integral (C.div y - C.div x) σ) (h : ∀ a, ∀ᶠ y in (T.vertex 1 (C.ρ a)).mean.ae, Deep 0 (σ y)) :
    (Y.act (C.div x) (C.div y) σ).act (C.good T c x) ≤ C.good T c y :=
  le_inf ((act_mono _ inf_le_left).trans (Y.gauss.act_le_lattice g o)) <| Finset.le_inf fun a _ => by
    grw [C.good_le T a, act_twist, Vertex.act_le_lattice _ (((T.vertex 1 _).vanishes_iff_ae g.mem).2
      (by simpa only [map_sub, C.height_div T (C.zero a), sub_self, Bop.deep_iff] using h a)).integral o]

theorem one_good (l : x ≤ y) : (Y.act (C.div x) (C.div y) 1).act (C.good T c x) ≤ C.good T c y :=
  C.act_good T .one ((Y.gauss.vanishes_one (sub_nonneg.2 (C.div_mono l))).mono (by simp [← T.vertex_zero, C.height_div T])).integral (by simp)

theorem preact_one {r} (z : ∀ j, r j C.k = 0) (l : x ≤ y) (t) : sub (Y.frame (C.div x)) ⊓ (Y.act _ _ 1).submodulePreimage (twist t ((T.vertex 1 r).lattice (C.div y))) ≤
    twist t ((T.vertex 1 r).lattice (C.div x)) := preact_unit _ (.one (C.div_mono l)) (by simpa) (by simp [C.height_div T z])
      ⟨by simp, by simp [Frames.List.length, lenIn, len_ball_ball]⟩

theorem deep_small (p : 0 ≤ x) : twist C.t (Y.gauss.lattice (C.div x)) ≤ C.small T x :=
  (twist _).mono (by simpa [T.vertex_zero] using lattice_le T (D := C.div x) (r := 0) (r' := C.near) (B := 0) (t := 0) (by simpa) (fun j i => by simpa using (C.near_mem j i).1) (by simp))

theorem good_within (p : 0 ≤ x) : C.good T c x ≲ C.small T x := (within_twist _ _).mono inf_le_left (C.deep_small T p)

variable [n.AtLeastTwo]

theorem truncate (big : ∀ j, C.t / C.R + C.μ ≤ x j) (l : x ≤ y) :
    C.good T C.t y ≤ (Y.act (C.div x) (C.div y) 1).act (C.good T (3 * C.t) x) ⊔ C.small T y := by
  have := C.t_pos; have := C.R_pos; have := C.μ_pos; have := mul_pos C.μ_pos C.B_pos
  have p : 0 ≤ y := fun j => le_trans (by dsimp; positivity) ((big j).trans (l j))
  refine exists_support T C.μ_pos (by simpa) C.B_pos.le C.t_pos.le C.le inf_le_left (C.good_le T) (le_sup_of_le_right (C.deep_small T p)) fun f cell h => ?_
  obtain z | z := le_total C.t (pair f C.near)
  · rw [← T.vertex_zero]; exact le_sup_of_le_right (cell.lattice_le T (B := 0) (fun j i => by simpa using (C.near_mem j i).1) le_rfl (by simpa))
  have part : Y.part (C.div y) (mono .coord f) ≤ (Y.act (C.div x) (C.div y) 1).image (Y.frame _) := by
    rw [(Acts.one (C.div_mono l)).image_frame, ← part_eq (add_sub_cancel _ _)]
    refine part_anti (sub_nonneg.2 (C.div_mono l)) ?_
    rw [← map_sub, div_apply]
    refine sum_le_sum fun j _ => le_trans (Finsupp.single_le_single.2 ?_) (single_le_sum (f := fun i => Finsupp.single (Wall.coord j i) (f j i : ℝ)) (by simp) (mem_univ C.k))
    rw [pair_near, ← le_div_iff₀ C.R_pos] at z
    have a := (single_le_sum (fun _ _ => by positivity) (mem_univ j)).trans z
    have b := (cell j).2; rw [Fintype.sum_eq_add_sum_compl C.k, deg_div] at b
    dsimp; linarith [big j]
  have good : Y.gauss.lattice _ ⊓ sub (Y.part (C.div y) (mono .coord f)) ≤ C.good T (3 * C.t) y := le_inf inf_le_left <| Finset.le_inf fun a _ => by
    rw [← T.vertex_zero]
    exact cell.lattice_le T (fun j i => by simpa using (neg_le_abs _).trans (C.le a j i)) C.B_pos.le (by rw [pair_zero]; linarith [h a, C.fine])
  refine le_sup_of_le_left ((le_inf (inf_le_of_right_le (sub.mono part)) good).trans ?_)
  rw [← act_sub, ← act_inf_preact]
  refine act_mono _ (le_inf ?_ (Finset.le_inf fun a _ => by grw [C.good_le T a, C.preact_one T (C.zero a) l]))
  exact (inf_le_inf_left _ (preact_mono _ inf_le_left)).trans (by simpa [T.vertex_zero] using C.preact_one T (r := 0) (by simp) l 0)

theorem onto (big : ∀ j, C.t / C.R + C.μ ≤ x j) (pw : 0 ≤ w) (o : Off Y.sites σ) (g : Y.gauss.Integral (C.div w) σ)
    (h : ∀ a, ∀ᶠ y in (T.vertex 1 (C.ρ a)).mean.ae, Deep 0 (σ y)) (u : UnitAt (T.vertex 1 C.near) σ) :
    C.good T C.t (x + w) ≤ (Y.act (C.div x) (C.div (x + w)) σ).act (C.good T (3 * C.t) x) ⊔ C.small T (x + w) := by
  have := C.t_pos; have := C.R_pos; have := C.μ_pos
  have p : 0 ≤ x := fun j => le_trans (by dsimp; positivity) (big j)
  have int (y) : Y.gauss.Integral (C.div (y + w) - C.div y) σ := by simpa
  have acts (y) : Y.Acts (C.div y) (C.div (y + w)) σ := ⟨(int y).mem, o⟩
  let F (y) := len (C.good T C.t y) (C.small T y)
  have bound {y} (l : x ≤ y) : F y ≤ len (C.good T (3 * C.t) x) (C.small T x) := by
    have s : (Y.act (C.div x) (C.div y) 1).act (C.small T x) ≤ C.small T y := by
      grw [act_twist, Vertex.act_le _ (Vertex.vanishes_one _ (sub_nonneg.2 (C.div_mono l))) .one]; simp [C.height_div T, near]
    have k := (C.good_within T (c := 3 * C.t) p).act (Y.act _ (C.div y) 1)
    exact (len_mono_left (C.truncate T big l) _ (by within)).trans ((len_sup ..).trans_le ((len_mono_right _ s k).trans (len_act_le _ _ _ (C.good_within T p))))
  generalize hN : (Y.act (C.div x) (C.div (x + w)) σ).act (C.good T (3 * C.t) x) = N
  have w₀ := C.good_within T (c := C.t) (add_nonneg p pw)
  have step {y} (l : x ≤ y) : F y + len (C.good T C.t (x + w)) (N ⊔ C.small T _) ≤ F (y + w) := by
    have l' : x + w ≤ y + w := by gcongr
    have w₁ := C.good_within T (c := C.t) (add_nonneg (p.trans l) pw)
    have inside := C.act_good T (c := C.t) o (int y) h
    dsimp only [F]; rw [len_eq_of_le_left inside _ w₁, add_comm]
    refine add_le_add (le_trans ?_ (len_mono_left (C.one_good T l') _ (by within))) ?_
    · rw [FilledFibreForms.len_act_eq _ _ _ (w₁.mono (C.one_good T l') le_sup_right), ← len_inf_of_le (Z := Lin.Map.submodulePreimage _ _) (C.good_frame T)]
      refine len_mono_right _ ?_ (within_inf_iff.2 ⟨(act_le_iff.1 (C.one_good T l')).trans_within ((w₁.trans_le le_sup_right).submodulePreimage_mono _), (C.good_frame T).within⟩)
      have s : (Y.act (C.div y) (C.div (y + w)) σ).act (C.small T y) ≤ C.small T _ := by
        grw [act_twist, Vertex.act_le_lattice _ (((T.vertex 1 _).vanishes_iff_ae (int y).mem).2 (u.1.mono fun _ e => by simpa [C.height_div T, near] using Bop.deep_iff.1 e)).integral o]
      grw [C.truncate T big l, act_sup, s, sup_assoc, sup_idem, ← act_comp, ← (acts y).act_mul (.one (C.div_mono l)), mul_one, ← one_mul σ,
        (Acts.one (C.div_mono l')).act_mul (acts x), act_comp, hN]
      intro z m
      obtain ⟨m, fr⟩ := Lin.Sub.mem_inf.1 m
      obtain ⟨_, hx, b, hb, e⟩ := Lin.Sub.mem_sup.1 ((mem_preact _).1 m)
      obtain ⟨a, ha, rfl⟩ := (mem_act _).1 hx
      exact Lin.Sub.mem_sup.2 ⟨a, ha, z - a, C.preact_one T (by simp [near]) l' _ (Lin.Sub.mem_inf.2 ⟨sub_mem fr ((acts x).act_le_sub _ (hN.ge ha)),
        (mem_preact _).2 (by rwa [map_sub, ← e, add_sub_cancel_left])⟩), by simp⟩
    · rw [FilledFibreForms.len_act_eq _ _ _ (inside.trans_within w₁), ← len_inf_of_le (Z := Lin.Map.submodulePreimage _ _) (C.good_frame T), inf_comm]
      exact len_mono_right _ (preact_unit _ (acts y) (by simpa) (by simp [C.height_div T, near]) u)
        (within_inf_iff.2 ⟨(C.good_frame T).within, (act_le_iff.1 inside).trans_within (w₁.submodulePreimage_mono _)⟩)
  refine le_of_len (by within) (not_lt.1 fun pos => ?_)
  obtain ⟨m, lt⟩ := exists_lt_nsmul pos (len (C.good T (3 * C.t) x) (C.small T x))
  have (m : ℕ) : ∃ y ≥ x, m • len (C.good T C.t (x + w)) (N ⊔ C.small T _) ≤ F y := m.rec ⟨x, le_rfl, (zero_nsmul _).trans_le (len_nonneg ..)⟩
    fun m ⟨y, l, h⟩ => ⟨y + w, le_add_of_le_of_nonneg l pw, by grw [succ_nsmul, h, step l]⟩
  obtain ⟨y, l, h⟩ := this m
  exact lt.not_ge (h.trans (bound l))

theorem solve (big : ∀ j, C.t / C.R + C.μ ≤ x j) (pw : 0 ≤ w) (o : Off Y.sites σ) (g : Y.gauss.Integral (C.div w) σ)
    (h : ∀ a, ∀ᶠ y in (T.vertex 1 (C.ρ a)).mean.ae, Deep 0 (σ y)) (u : UnitAt (T.vertex 1 C.near) σ)
    (py : 0 ≤ y) (l : y ≤ x + w) (narrow : (y 0 + y 1) * C.B ≤ C.t) {F} (hD : C.div x = D) (hE : C.div (x + w) = E) (hF : C.div y = F) {N}
    (mul : (Y.act D E σ).act (Y.gauss.lattice D) ≤ N) (deep : twist (C.t / 2) (Y.gauss.lattice E) ≤ N)
    (cell : ∀ f, Cell E C.μ f → (∀ a, -(4 * C.t) ≤ pair f (C.ρ a)) → C.t / 4 ≤ pair f C.near → Y.gauss.lattice E ⊓ sub (Y.part E (mono .coord f)) ≤ N) :
    (Y.act F E 1).act (Y.gauss.lattice F) ≤ N := by
  subst hD hE hF
  have p := C.t_pos
  have a : (Y.act (C.div y) (C.div (x + w)) 1).act (Y.gauss.lattice _) ≤ C.good T C.t _ := le_trans (act_mono _ (le_inf le_rfl (Finset.le_inf fun a _ =>
    T.vertex_zero ▸ lattice_le T (B := C.B) (by simpa) (fun j i => by simpa using (neg_le_abs _).trans (C.le a j i)) (by simpa)))) (C.one_good T l)
  refine (a.trans (le_inf (C.onto T big pw o g h u) (C.good_mono T (c' := 3 * C.t) (by linarith)))).trans ?_
  rw [sup_inf_assoc_of_le _ (C.act_good T o (by simpa) h)]
  refine sup_le ((act_mono _ inf_le_left).trans mul) (exists_support T (r := fun a : Option A => a.elim C.near C.ρ) (c := fun a => a.elim C.t fun _ => -(3 * C.t))
    C.μ_pos (by simpa using py.trans l) C.B_pos.le (half_pos p).le (Option.rec (fun j i => ?_) C.le) (inf_le_of_right_le inf_le_left)
    (Option.rec inf_le_left fun a => inf_le_of_right_le (C.good_le T a)) deep fun f c h => cell f c (fun a => le_trans ?_ (h (some a))) (le_trans ?_ (h none)))
  on_goal 3 => exact (abs_of_nonneg (C.near_mem j i).1).trans_le ((C.near_mem j i).2.trans C.R_le)
  all_goals dsimp; linarith [C.fine]

end Corner
end SteinbergForms.Canonical.Limit
