import Gln.GaussianModel.SteinbergForms.Canonical.Descent.DescentStep

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling
open SteinbergRankThree (Bop)

variable {n : ℕ} [n.AtLeastTwo] {ι m J : Type} [Fintype m] [Fintype J] {θ e η ξ a l : ℝ} {u v w : Fin 2 → ℝ} {U : Set Site}

section
variable {K : Lin} [Tensor K] [ValuedField K]

theorem related_graph {f : K.Map Unit Unit} (i : f.act (ball 0) ≤ ball 0) : related θ θ f.graph = f.submodulePreimage (ball θ) := by
  simpa [related] using (preact_eq_comap f ⊥ (act_ball_le i θ)).symm

theorem related_symm (f : K.Map m Unit) : related θ 0 f.graph.relSymm = f.act (ball 0) ⊔ ball θ := by
  ext x; rw [related, Lin.Sub.mem_comap, relSymm, Hom.map_comap, Hom.map_graph]
  constructor
  · intro h
    obtain ⟨z, a, v, b, e⟩ := mem_sup.1 h
    refine mem_sup.2 ⟨_, (mem_act _).2 ⟨_, ?_, Lin.Map.mem_graph.1 b⟩, _, (mem_prod.1 a).1, funext fun i => by simpa [add_comm] using congrFun e (.inl i)⟩
    convert neg_mem (mem_prod.1 a).2 with i; exact eq_neg_of_add_eq_zero_right (by simpa using congrFun e (.inr i))
  · intro h
    obtain ⟨_, a, z, b, rfl⟩ := mem_sup.1 h
    obtain ⟨v, c, rfl⟩ := (mem_act _).1 a
    exact mem_sup.2 ⟨Sum.elim z (-v), mem_prod.2 ⟨b, neg_mem c⟩, Sum.elim (sub.onMap f v) v, by simp [Lin.Map.mem_graph], by ext (i | i) <;> simp [add_comm]⟩

theorem len_matrix_row {κ a b : Type} [Unique κ] [Finite a] [Finite b] (f : κ → m → K.Map a b) (i : (Finset.univ.sup fun j => (f default j).act (ball 0)) ≤ ball 0) :
    len ((Lin.Map.matrix f).act (ball 0)) (ball θ) = len (Finset.univ.sup fun j => (f default j).act (ball 0)) (ball θ) := by
  refine Eq.trans ?_ ((len_right (κ := κ) _ (ball θ) (torsion i le_rfl)).trans (by simp))
  rw [ball_right]; congr 1; ext z
  refine (mem_act _).trans ⟨?_, fun k => ?_⟩
  · rintro ⟨x, k, rfl⟩
    have := sum_mem (t := .univ) fun j m => Finset.le_sup (f := fun j => (f default j).act (ball 0)) m ((mem_act _).2 ⟨_, mem_right.1 ((ball_right 0).ge k) j, rfl⟩)
    simpa [Unique.forall_iff, Finset.sum_fn] using this
  · obtain ⟨y, m, e⟩ := FilledFibreForms.exists_sum_eq (mem_right.1 k default)
    choose x m r using fun j => (mem_act _).1 (m j)
    refine ⟨fun p => x p.1 p.2, (ball_right 0).le (mem_right.2 m), funext fun ⟨k, i⟩ => ?_⟩
    simpa [Unique.eq_default k, ← r] using congrFun e i

theorem clip_le_clip_sup_ball_add {M N I : K.Mod m} (a : M ≤ ball (-1)) (b : N ≤ ball (-1)) (i : ball θ ≤ I) : clip θ M I ≤ clip θ M (N ⊔ ball θ) + clip θ N I := by
  have w := torsion (sup_le a b) i
  rw [clip_eq_len a i, clip_eq_len b i, clip_eq_len a le_sup_right]
  grw [len_mono_left le_sup_left I w, len_sup_eq _ _ _ w, len_mono_right M (sup_le_sup_left i N) (torsion a le_sup_right)]

end

namespace Chart
variable (C : Chart n) {q : C.Fun} {I : C.Pt → C.K.Mod Unit}

theorem reach_eq {s : m → C.Fun} (h : ∀ j, C.IsForm v (s j)) (u) : letI := C.datum
    (Finset.univ.sup fun j => (C.Y.act (C.div u) (C.div (u + v)) (s j)).act (ball 0)) ≤ ball 0 ∧
    C.reach θ u v s = len (Finset.univ.sup fun j => (C.Y.act (C.div u) (C.div (u + v)) (s j)).act (ball 0)) (ball θ) := by
  let := C.datum
  have d : C.div (u + v) - C.div u = C.div v := by change Divisor.std n (C.weight _) - _ = _; simp; exact add_sub_cancel_left ..
  have i : (Finset.univ.sup fun j => (C.Y.act (C.div u) (C.div (u + v)) (s j)).act (ball 0)) ≤ ball 0 := Finset.sup_le fun j _ => C.Y.act_le (d ▸ (h j).1) (h j).2
  exact ⟨i, by rw [reach_div]; exact len_matrix_row _ i⟩

theorem reach_comp {s : m → C.Fun} (h : ∀ j, C.IsForm v (s j)) (f : J → m) : C.reach θ u v (s <| f ·) ≤ C.reach θ u v s := by
  rw [(C.reach_eq h u).2, (C.reach_eq (h <| f ·) u).2]
  refine len_mono_left ?_ _ (torsion (C.reach_eq (θ := θ) h u).1 le_rfl)
  rw [Finset.sup_le_iff]; intro j _; apply Finset.le_sup_of_le (Finset.mem_univ (f j)); rfl

theorem reach_mono {s : m → C.Fun} {u'} (h : ∀ j, C.IsForm v (s j)) (z : 0 ≤ v) (l : v ≤ w) (k : u ≤ u') (p : 0 < θ) : C.reach θ u v s ≤ C.reach θ u' w s :=
  letI := C.datum; IsMat.len_mono (v := C.weight v) (fun _ => h) (by simpa using C.weight_mono z) (C.weight_mono l) (C.weight_mono k) p

theorem vol_mono (l : v ≤ w) : C.vol v ≤ C.vol w := by
  let := C.datum; have := C.Y.unit_pos
  simp only [vol_eq, C.Y.rk_frame, Divisor.volume, Divisor.deg_std]; gcongr; exact C.weight_mono l _

theorem IsForm.ae {C : Chart n} {f} (h : C.IsForm v f) : ∀ᶠ y in C.mean.ae, (Bop.val (f y)).act (ball 0) ≤ ball 0 := by
  let := C.datum; simpa using (IsMat.valued (v := C.weight v) (f := .of fun _ _ : Unit => f) fun _ _ => h).1

theorem IsForm.mono {C : Chart n} {f} (h : C.IsForm v f) (l : v ≤ w) : C.IsForm w f :=
  letI := C.datum; IsMat.mono (v := C.weight v) (f := .of fun _ _ : Unit => f) (fun _ _ => h) (C.weight_mono l) () ()

theorem Holds.mono {C : Chart n} {q I b} (h : C.Holds θ a l w q I) (k : a * θ ≤ b * θ) : C.Holds θ b l w q I :=
  Or.imp (fun ⟨A, U, a, b, c, d, e, f⟩ => ⟨A, U, a, b, c, d, e.trans k, f⟩) (fun ⟨m, s, r, u, v, v', a, b, c, d, e, f⟩ => ⟨m, s, r, u, v, v', a, b, c, d, e.trans k, f⟩) h

theorem holds_of_reach {k} {s : Fin k → C.Fun} (h : ∀ j, C.IsForm v (s j)) (pu : ∀ k, 0 < u k) (le : w ≤ u + v)
    (near : (C.mean fun y => clip θ (values s y) ((Bop.val (q y)).act (ball 0 ⊓ I y))) ≤ a * θ) : C.Holds θ a (C.reach θ u v s - θ * (C.vol (u + v) - C.vol w)) w q I := by
  let := C.datum
  have z {a b : Type} [Finite a] [Finite b] (M) : (0 : C.K.Map a b).submodulePreimage M = ⊤ := top_unique (act_le_iff.1 (by simp))
  refine .inr ⟨k, s, 0, u, v, 0, pu, le, h, ⟨.zero, .zero⟩, (C.mean.mono_ae ((eventually_all.2 fun j => (h j).ae).mono fun y i => ?_) (bdd_len θ)).trans near, ?_⟩
  · have i : values s y ≤ ball 0 := Finset.sup_le fun j _ => i j
    simp only [Pi.zero_apply, _root_.map_zero, z, inf_top_eq]; rw [clip, inf_eq_left.2 (le_pole i)]; exact (congrArg (len · _) (inf_eq_left.2 i)).le
  · simp [(C.reach_eq h u).2, z]

theorem holds_of_kernel {F f r : C.Fun} (pθ : 0 < θ) (pw : ∀ k, 0 < w k) (pη : 0 ≤ η) (hq : ∀ y, (q y).lattice ≤ ball 0 ∧ (q y).On Uᶜ)
    (hF : ∀ y, (F y).lattice ≤ ball 0 ∧ (F y).On U) (unit : θ - a * θ ≤ C.size θ q) (hf : C.IsForm (fun _ => η) f ∧ θ - η * θ ≤ C.size θ f) (hr : C.IsForm v r)
    (near : C.length θ !![F * f; r] ≤ C.size θ r + a * θ) :
    C.Holds θ (2 * a) ((2 * θ - η * θ) * C.vol w - θ * C.vol (w + fun _ => η) - C.vol 1 * C.image θ w (w + v) !![r]) w q fun y => related θ θ (Bop.val (F y)).graph := by
  let := C.datum
  refine .inr ⟨1, fun _ => f, r, w, _, v, pw, le_add_of_nonneg_right fun _ => pη, fun _ => hf.1, hr, ?_, ?_⟩
  · rw [length_eq, size_eq] at near; rw [size_eq] at unit
    refine (C.mean.mono_ae (g := fun y => clip θ ((valueAt !![F * f; r] y).act (ball 0)) (ball θ) - clip θ ((Bop.val (r y)).act (ball 0)) (ball θ) +
      (θ - clip θ ((Bop.val (q y)).act (ball 0)) (ball θ))) ((hf.1.ae.and hr.ae).mono fun y ⟨i, j⟩ => ?_) (bdd_len θ)).trans
      (by simp only [Weight.map_add, Weight.map_sub, mean_const]; unfold Canonical.size at near unit; linarith)
    obtain ⟨iq : (Bop.val (q y)).act _ ≤ _, oq : On _ _⟩ := hq y; obtain ⟨iF : (Bop.val (F y)).act _ ≤ _, oF : On _ _⟩ := hF y
    dsimp only; rw [act_eq_sup (valueAt !![F * f; r] y), Finset.sup_const Finset.univ_nonempty, Finset.univ_unique, Finset.sup_singleton]
    have e t : ((valueAt !![F * f; r] y).comp (.ofMat (axis default))).submodulePreimage (ball t) = (Bop.val (f y)).submodulePreimage ((Bop.val (F y)).submodulePreimage (ball t)) ⊓ (Bop.val (r y)).submodulePreimage (ball t) := by
      ext x; simp only [mem_preact, ← ball_pow (ι := Fin 2), mem_pow, Fin.forall_fin_two, mem_inf, Hom.onMap_comp, Lin.Map.comp_apply, Bop.onMap_toMap_apply]; simp [axis]
    have b : ((valueAt !![F * f; r] y).comp (.ofMat (axis default))).act (ball 0) ≤ ball 0 := by rw [act_le_iff, e]; exact le_inf (act_le_iff.1 (i.trans (act_le_iff.1 iF))) (act_le_iff.1 j)
    rw [related_graph iF, clip_eq_len (le_pole b) le_rfl, clip_eq_len (le_pole j) le_rfl, clip_eq_len (le_pole iq) le_rfl, len_image _ _ _ (torsion b le_rfl),
      len_image _ _ _ (torsion j le_rfl), len_eq_of_le_right (ball 0) ((e θ).trans_le inf_le_right) (torsion le_rfl (act_le_iff.1 (act_ball_le b θ))), e,
      len_inf_of_le (inf_le_right : ball 0 ⊓ (Bop.val (r y)).submodulePreimage (ball θ) ≤ _)]
    have oI : Lies U ((Bop.val (F y)).submodulePreimage (ball θ)) := lies_preact
    have lI := act_le_iff.1 (act_ball_le iF θ)
    have m := (act_mono _ (inf_le_left (b := (Bop.val (r y)).submodulePreimage (ball θ)))).trans i
    rw [← len_image _ _ _ (torsion m lI), inf_eq_left.2 m, ← len_inf_of_le (Z := Lin.Map.submodulePreimage ..) m, inf_comm _ (ball 0)]
    have l : ball θ ≤ ball 0 ⊓ _ := le_inf (ball_le_ball pθ.le) lI
    set I := ball 0 ⊓ (Bop.val (F y)).submodulePreimage (ball θ)
    replace oI : Lies U I := Class.inf _ (by sites) oI
    have iI : I ≤ ball 0 := inf_le_left
    have c := len_smul_right I (ball 0) ((Bop.val (q y)).act (ball 0) ⊔ ball θ)
    rw [smul_sup_eq, ← act_times _ _ I oI] at c
    simp only [smul_ball_eq, pow_unit, twist_zero] at c
    have d := (len_mono_right I (sup_le_sup_left (by simpa using (twist θ).mono iI : twist θ I ≤ ball θ) ((Bop.val (q y)).act I))).trans_eq c
    have := len_nonneg (ball 0) ((Bop.val (q y)).act (ball 0) ⊔ ball θ)
    grw [frk_eq_rk_of_within_ball I, rk_le_one, len_colength iq pθ.le] at d
    grw [len_triangle _ I _ (torsion m l) (torsion iI le_sup_right), d]; simp
  have pos := C.vol_pos (w := 1) (by simp)
  have d v : C.div (w + v) - C.div w = C.div v := by change Divisor.std n (C.weight _) - _ = _; simp; exact add_sub_cancel_left ..
  have i {v f} (h : C.IsForm v f) := C.Y.act_le (d v ▸ h.1) h.2
  have e {v f} (h : C.IsForm v f) := len_image (C.Y.act (C.div w) (C.div (w + v)) f) (lat (C.Y.frame _)) (ball θ) (torsion ((act_mono _ (lat_le_ball _)).trans (i h)) le_rfl)
  have k {v f} (h : C.IsForm v f) := act_lat (Y := C.Y) ⟨d v ▸ h.1.1, h.2⟩
  rw [image, ← vol, mul_div_cancel₀ _ pos.ne', len_matrix_row _ (by simpa using i hr)]
  simp only [Finset.univ_unique, Finset.sup_singleton, Matrix.of_apply, Matrix.cons_val_fin_one]
  have a₁ := len_eq_of_le_right (lat (C.Y.frame _)) (act_le_iff.1 (act_ball_le (i hr) θ))
  have a₂ := len_le_add_lost (inf_le_left (a := lat (C.Y.frame _)) (b := (C.Y.act (C.div w) (C.div (w + v)) r).submodulePreimage (ball θ))) (act_le_iff.1 (act_ball_le (i hf.1) θ))
  rw [← e hr, k hr] at a₁
  rw [← e hf.1, k hf.1, ← len_image _ _ _ (torsion ((act_mono _ (inf_le_of_left_le (lat_le_ball _))).trans (i hf.1)) le_rfl)] at a₂
  rw [len_lat_ball _ pθ.le, ← vol] at a₁ a₂
  have a₃ := IsRow.le_len (Y := C.Y) (v := C.weight fun _ => η) (a := fun _ : Unit => f) (fun _ => hf.1) (C.weight (w + fun _ => η)) θ
  have a₄ : C.size θ f = rowLength C.Y θ fun _ : Unit => f := (C.size_eq ..).trans <| C.mean.congr_ae (hf.1.ae.mono fun y i => by
    simp [clip_eq_len (le_pole i), values, Bop.lattice, i]) (by fun_prop) (bdd_len θ)
  have cast {x v z} (e : x - v = z) : ideal C.Y v (fun _ : Unit => f) x = (C.Y.act (.std n z) (.std n x) f).act (ball 0) := by subst e; simp [ideal]
  have sub : C.weight (w + fun _ => η) - C.weight (fun _ => η) = C.weight w := by simp
  rw [cast sub, sub, ← a₄] at a₃
  replace a₃ : C.vol w * C.size θ f ≤ len ((C.Y.act (C.div w) (C.div (w + fun _ => η)) f).act (ball 0)) (ball θ) := a₃
  have := C.vol_nonneg w
  refine le_trans ?_ (len_mono_left (act_mono _ (inf_le_inf_right _ (lat_le_ball (C.Y.frame _)))) _ (torsion ((act_mono _ inf_le_left).trans (i hf.1)) le_rfl))
  linear_combination a₁ + a₂ + a₃ + C.vol w * hf.2

theorem near_values [DecidableEq m] {h c s : m → C.Fun} (pθ : 0 < θ) (pξ : 0 ≤ ξ) (ξ₁ : ξ ≤ 1) (iq : ∀ y, (q y).lattice ≤ ball 0) (ih : ∀ j y, (h j y).lattice ≤ ball (-ξ))
    (hc : ∀ j, C.IsForm u (c j)) (hs : ∀ j, C.IsForm v (s j) ∧ C.size θ (s j - q * h j * c j) ≤ ξ) :
    (C.mean fun y => clip θ (values s y) ((Bop.val (q y)).act (ball 0 ⊓ related θ 0 (rowAt h y).graph.relSymm))) ≤ (Fintype.card m + 1) * ξ := by
  let := C.datum
  refine (C.mean.mono_ae (g := fun y => ∑ j, clip θ ((s j - q * h j * c j) y).lattice (ball θ) + ξ) ?_).trans ?_
  · filter_upwards [eventually_all.2 fun j => (hc j).ae, eventually_all.2 fun j => (hs j).1.ae] with y ic is
    have iH : values h y ≤ ball (-ξ) := Finset.sup_le fun j _ => ih j y
    have l j : ((q * h j * c j) y).lattice ≤ (Bop.val (q y)).act (values h y) := by
      simp only [Pi.mul_apply, Bop.lattice, _root_.map_mul, ValuedField.act_mul]; grw [ic]; exact act_mono _ (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
    have b : (Bop.val (q y)).act (values h y) ≤ ball (-1) := by grw [iH, act_ball_le (iq y), ξ₁]
    have d j : ((s j - q * h j * c j) y).lattice ≤ ball (-1) := (act_sub_le ..).trans (sup_le (le_pole (is j)) ((l j).trans b))
    have iS : values s y ≤ ball (-1) := Finset.sup_le fun j _ => le_pole (is j)
    rw [related_symm, act_rowAt, clip, ← sup_right_idem, ← clip]
    refine (clip_le_clip_sup_ball_add iS b le_sup_right).trans (add_le_add ?_ ?_)
    · simp only [clip_eq_len iS le_sup_right, clip_eq_len (d _) le_rfl]
      have w := torsion (θ := θ) (Finset.sup_le (s := .univ) fun j _ => d j) le_rfl
      refine le_trans ?_ ((len_mono_right _ (le_sup_right (a := (Bop.val (q y)).act (values h y))) w).trans (len_finsetSup_le _ _ _ fun j _ => torsion (d j) le_rfl))
      conv_rhs => rw [← len_sup]
      refine len_mono_left (Finset.sup_le fun j m => ?_) _ (sup_within_iff.2 ⟨w.trans_le le_sup_right, .rfl⟩)
      conv_lhs => rw [← sub_add_cancel (s j) (q * h j * c j)]
      exact (act_add_le ..).trans (sup_le_sup (Finset.le_sup_of_le m le_rfl) (le_sup_of_le_left (l j)))
    · grw [clip_eq_len b le_sup_right, len_le_mul_gens pξ (le_sup_of_le_left (by
        rw [← act_twist]; exact act_mono _ (le_inf (by grw [iH]; simp) (le_sup_of_le_left (twist_le _ pξ))))), gens_le_rk, rk_le_one, mul_one]
  · rw [Weight.map_add, Weight.map_sum, mean_const]
    refine (add_le_add_left (Finset.sum_le_sum fun j _ => (C.size_eq ..).ge.trans (hs j).2) _).trans_eq (by simp; ring)

end Chart
end SteinbergForms.Canonical
