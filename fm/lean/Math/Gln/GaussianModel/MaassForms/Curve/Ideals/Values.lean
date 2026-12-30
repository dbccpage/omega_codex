import Gln.GaussianModel.MaassForms.Curve.Ideals.Lengths

noncomputable section

namespace Maass.Ideals

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Function

variable {Ω : Lin} {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ] {E E' : Divisor G P} {ε : ℝ}
  {X Y Y' : Ω.Sub ι}

def pairs (Y' X : Ω.Sub ι) : Ω.Sub (ι ⊕ ι) := (X.prod Y').comap (.pair .fst (.fst + .snd))

theorem mem_pairs {x} : x ∈ pairs Y' X ↔ (fun i => x (.inl i)) ∈ X ∧ (fun i => x (.inl i)) + (fun i => x (.inr i)) ∈ Y' := by
  simp [pairs, Pi.add_def]

theorem mem_pairs' (l : Y' ≤ X) {x} : x ∈ pairs Y' X ↔ (fun i => x (.inr i)) ∈ X ∧ (fun i => x (.inl i)) + (fun i => x (.inr i)) ∈ Y' :=
  mem_pairs.trans (and_congr_left fun h => ⟨fun a => (add_mem_cancel_left a).1 (l h), fun a => (add_mem_cancel_right a).1 (l h)⟩)

theorem map_pairs : (pairs Y' X).map .fst = X :=
  (map_le_iff.2 fun x h => by simpa using (mem_pairs.1 h).1).antisymm fun x h =>
    Lin.Sub.mem_map.2 ⟨Sum.elim x (-x), mem_pairs.2 ⟨h, by simp [Pi.add_def]⟩, by simp⟩

variable [World Ω] {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P}

theorem subq_pairs_of_subq (b : Bdl Y') (s : IsSubbundlePair X Y) : IsSubbundlePair (pairs Y' X) (pairs Y' Y) :=
  ⟨Bdl.comap (Bdl.prod s.left b), Bdl.comap (Bdl.prod s.right b), fun _ h => mem_pairs.2 ((mem_pairs.1 h).imp_left (s.le ·))⟩

theorem deg_pairs (s : IsSubbundlePair Y' X) {V V' : Ω.Div} (j : V ⊓ V' = 0) : rk (pairs Y' X) = rk X + rk Y' ∧
    deg (Sum.elim (fun _ => -V) fun _ => -V') (pairs Y' X) = -ht X - ht Y' - (ddeg V + ddeg V') * rk X := by
  have p : 0 ≤ V := j.ge.trans inf_le_left
  have p' : 0 ≤ V' := j.ge.trans inf_le_right
  have b := (subq_pairs_of_subq s.left s).right
  have h : ht (pairs Y' X) = ht X + ht Y' := (ht_comap_eq (Bdl.prod s.right s.left) fun x _ =>
    Lin.Sub.mem_map.2 ⟨Sum.elim (x ∘ .inl) (x ∘ .inr - x ∘ .inl), trivial, by simp [funext_iff]⟩).trans (ht_prod s.right s.left)
  have k : pairs Y' X ⊓ ker .fst = .prod ⊥ Y' := by ext x; by_cases z : (fun i => x (.inl i)) = 0 <;> simp [mem_pairs, z]
  have k' : pairs Y' X ⊓ ker .snd = .prod Y' ⊥ := by ext x; by_cases z : (fun i => x (.inr i)) = 0 <;> simp [mem_pairs' s.le, z]
  have e : (pairs Y' X).map .snd = X := (map_le_iff.2 fun x h => by simpa using ((mem_pairs' s.le).1 h).1).antisymm fun x h =>
    Lin.Sub.mem_map.2 ⟨Sum.elim (-x) x, (mem_pairs' s.le).2 ⟨h, by simp [Pi.add_def]⟩, by simp⟩
  refine ⟨by rw [← rk_exact .fst, k, map_pairs]; simp [add_comm], ?_⟩
  have a := And.intro (lenAt_le .fst (pairs Y' X) p) (lenAt_liouville .fst V b)
  have a' := And.intro (lenAt_le .snd (pairs Y' X) p') (lenAt_liouville .snd V' b)
  simp only [k, k', e, map_pairs, ht_prod Bdl.bot s.left, ht_prod s.left Bdl.bot, ht_bot, Reduction.lenAt_fst p, Reduction.lenAt_snd p'] at a a'
  have := vol_add_of_disjoint (D := Sum.elim (fun _ : ι => -V) fun _ : ι => 0) (D' := Sum.elim (fun _ => 0) fun _ => -V')
    (by simp [p, abs_of_nonneg p]) (by simp [p', abs_of_nonneg p']) j (pairs Y' X)
  simp only [← Sum.elim_add_add] at this
  simp only [Pi.add_def, add_zero, zero_add] at this
  rw [deg]; linarith

variable (W : v.IsFunctionFieldOf)

include W in
theorem sections_quotient (m : T ∈ v.frames) (s : IsSubbundlePair Y' Y) (o' : On T.sitesᶜ Y') (o : On T.sitesᶜ Y) (d : v.Div E) (d' : v.Div E')
    (j : Disjoint E E') (e : E'.mass = E.mass) :
    GaussianFoundations.h0 Y' Y (T.width - 2 * E.mass) - exc ((v.Γ T Y ⊓ (T.K E).pow ι ⊔ v.Γ T Y') ⊓ (v.Γ T Y ⊓ (T.K E').pow ι ⊔ v.Γ T Y')) (v.Γ T Y') / T.unit ∈
      Set.Icc 0 (2 * v.h1 Y' (T.width - E.mass)) := by
  let D : ι ⊕ ι → Ω.Div := Sum.elim (fun _ => -W.div E) fun _ => -W.div E'
  have count {X} (s : IsSubbundlePair Y' X) (o : On T.sitesᶜ X) :
      exc ((v.Γ T X ⊓ (T.K E).pow ι ⊔ v.Γ T Y') ⊓ (v.Γ T X ⊓ (T.K E').pow ι ⊔ v.Γ T Y')) (v.Γ T Y') / T.unit =
        (hn D).h0 ⊥ (pairs Y' X) T.width - 2 * v.h0 Y' (T.width - E.mass) := by
    have l := v.Γ_mono T s.le
    have r {E} (d : v.Div E) : rk (v.Γ T X ⊓ (T.K E).pow ι ⊓ v.Γ T Y') = T.unit * v.h0 Y' (T.width - E.mass) := by
      rw [inf_right_comm, inf_eq_right.2 l, ← v.Γ_sub m (dom W o') d]; exact v.rk_Γ (v.sub_mem m d) (dom W o')
    have a := rk_Γ_box W (E := Sum.elim (fun _ : ι => E) fun _ : ι => E') m (by simp [d, d']) (subq_pairs_of_subq s.left s).right (Class.comap _ (Class.prod _ o o'))
    have k : v.Γ T (pairs Y' X) ⊓ box (fun i => T.K (Sum.elim (fun _ : ι => E) (fun _ : ι => E') i)) =
        (v.Γ T X ⊓ (T.K E).pow ι).prod (v.Γ T X ⊓ (T.K E').pow ι) ⊓ (v.Γ T Y').comap (.fst + .snd) := by
      rw [pairs, v.Γ_comap m (dom W (Class.prod _ o o')), v.Γ_prod m (dom W o) (dom W o'), ← pairs, inf_assoc, ← box_const,
        inf_of_le_right (a := box _) (box_mono fun _ => T.K_le _)]
      ext x
      have := mem_pairs' l (x := x)
      simp [mem_pairs] at this ⊢; tauto
    rw [k, show (fun i => -W.div (Sum.elim (fun _ : ι => E) (fun _ : ι => E') i)) = D by funext i; cases i <;> rfl] at a
    have r' := e ▸ r d'
    replace r := r d
    generalize v.Γ T X ⊓ (T.K E).pow ι = A, v.Γ T X ⊓ (T.K E').pow ι = B, v.Γ T Y' = S at a r r' ⊢
    have f := rk_fibre (.fst + .snd) (A.prod B) S
    rw [← Lin.Sub.sup_eq_map, rk_prod, sup_sup_distrib_right] at f
    rw [excess_of_ge₂ (le_inf le_sup_right le_sup_right), div_eq_iff T.unit_pos.ne']
    linarith [rk_sup_add_inf A S, rk_sup_add_inf B S, rk_sup_add_inf (A ⊔ S) (B ⊔ S)]
  have g {X} (s : IsSubbundlePair Y' X) : rk (pairs Y' X) = rk X + rk Y' ∧ deg D (pairs Y' X) = -ht X - ht Y' - 2 * E.mass * rk X := by
    simpa only [W.divisorDegree_div d, W.divisorDegree_div d', e, two_mul] using deg_pairs (V := W.div E) (V' := W.div E') s (by simp [← W.div_inf, j.eq_bot])
  have t := subq_pairs_of_subq s.left s
  rw [count s o]
  constructor
  · have z := count (.refl s.left) o'
    simp only [sup_eq_right.2 (inf_le_left : v.Γ T Y' ⊓ _ ≤ _), inf_idem, excess_self₃, zero_div] at z
    suffices (hn D).h0 (pairs Y' Y') (pairs Y' Y) T.width ≤ GaussianFoundations.h0 Y' Y (T.width - 2 * E.mass) by
      linarith [(hn D).h0_subadd (isSubbundlePair_bot t.left) t T.width]
    refine HarderNarasimhanLattice.h0_le _ t fun Z b l l' => ?_
    have a : Y' ≤ Z.map .fst := map_pairs.ge.trans (Lin.Sub.map_mono _ l)
    have e : Z = pairs Y' (Z.map .fst) := le_antisymm (fun x h => mem_pairs.2 ⟨Lin.Sub.mem_map.2 ⟨x, h, by simp⟩, (mem_pairs.1 (l' h)).2⟩) fun x h => by
      obtain ⟨y, k, e⟩ := Lin.Sub.mem_map.1 (mem_pairs.1 h).1
      refine sub_add_cancel x y ▸ add_mem (l (mem_pairs.2 ⟨by simp_all [funext_iff], ?_⟩)) k
      convert sub_mem (mem_pairs.1 h).2 (mem_pairs.1 (l' k)).2 using 1
      ext; simp; abel
    rw [e, (g ⟨s.left, Bdl.map b, a⟩).1, (g ⟨s.left, Bdl.map b, a⟩).2, (g (.refl s.left)).1, (g (.refl s.left)).2]
    linarith [le_h0 s (Bdl.map b) a ((Lin.Sub.map_mono _ l').trans map_pairs.le) (T.width - 2 * E.mass)]
  · refine sub_le_iff_le_add.2 (h0_le s fun X b l l' => ?_)
    have u := subq_pairs_of_subq s.left ⟨b, s.right, l'⟩
    have := (hn D).le_h0 (isSubbundlePair_bot t.right) u.left bot_le u.le T.width
    rw [(g ⟨s.left, b, l⟩).1, (g ⟨s.left, b, l⟩).2, deg_bot, rk_bot] at this
    rw [Curve.Var.h1, ← W.ht_eq]; linarith

variable [IsRich Ω]

theorem distAt_val (X : Ω.Sub ι) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ y, v.Rational y → distAt (W.div (α.about y)) X (v.val y X) ≤ ε := by
  have q : 0 < ε / 4 := by positivity
  obtain ⟨B, b, near⟩ := v.exists_subbundle_dist_lt₃ (W.field X) q
  obtain ⟨w, near, w₀⟩ := (((tendsto_const_nhds.dist (v.tendsto_step b)).eventually_lt_const near).and (eventually_ge_atTop 0)).exists
  have z {w'} := v.h1_step (w := w) (w' := w') b.1
  replace b := W.bdl_iff.2 (v.subbundle_step b.1 w)
  generalize v.step B w = Y at near z b
  obtain ⟨T, m, e, o⟩ := exists_frame_off v (w + 1) Y
  filter_upwards [v.jets_Γ_val (W.field Y) q, thin_mass_pos, tendsto_mass_thin.eventually_le_const one_pos] with α h μ μ₁ y r
  have deg := (W.divisorDegree_div (r.div α)).trans (α.mass_about y)
  have V : PosDiv (W.div (α.about y)) := ⟨W.div_nonneg _, deg ▸ μ⟩
  have c := v.const_val r (W.field Y)
  have l := (len_sub_jets W m (r.div α) (by rw [α.mass_about]; linarith) b o c ((v.val y).on (W.field Y) o)).2
  rw [z (by rw [α.mass_about]; linarith), ← divisorDegree_mul_excess_red V.nonneg b (Neutral.bdl (W.neutral_iff.2 c)), deg] at l
  have : distAt (W.div (α.about y)) Y (v.val y Y) ≤ ε / 2 := by
    rw [distAt_eq V, dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq, (v.val y).rk_eq (W.field Y)]
    exact le_of_mul_le_mul_left (by linarith [h T m o y]) μ
  linarith [le_of_abs_le (abs_distAt_sub_le V X (v.val y X) Y (v.val y Y)), (v.val y).dist_le (W.field X) (W.field Y)]

theorem vol_tr (g : G) (E : ι → Divisor G P) (d : ∀ i, v.Div (E i)) (X : Ω.Sub ι) :
    vol (fun i => -W.div (E i)) (v.tr g X) = vol (fun i => -W.div (g • E i)) X := by
  have := Fintype.ofFinite ι
  have c : Continuous fun X : Ω.Sub ι => v.tr g X := (LipschitzWith.mk_one fun X Y => (v.val _).dist_le (W.field X) (W.field Y)).continuous
  refine eq_of_eq_on_bundle₂ (fun X b => ?_) ((continuous_vol _).comp c) (continuous_vol _) X
  refine eq_of_abs_sub_nonpos (le_of_h1 (W.bdl_iff.1 b) 1 fun w => ?_)
  obtain ⟨T, m, e, o⟩ := exists_frame_off v (w + (∑ i, E i).mass) X
  have l (k) : E k ≤ ∑ k, E k := Finset.single_le_sum (by simp) (by simp)
  have a := vol_sub_excess_mem_Icc W (v.translate_mem m g) (div_sum d _) l (W.bdl_iff.2 (v.subbundle_translate g (W.bdl_iff.1 b))) ((v.val _).on (W.field X) o)
  have a' := vol_sub_excess_mem_Icc W (E := fun i => g • E i) m ((div_sum d .univ).translate g) (fun i _ => l i _) b o
  have h (w) : v.h1 (v.tr g X) w = v.h1 X w := by
    simp only [Curve.Var.h1, v.h0_tr g (W.field X), v.ht_tr g (W.field X), (v.tr g).rk_eq (W.field X)]
  simp only [v.Γ_translate g m (dom W o), h, Frame.translate_K, Frame.translate_unit, Frame.translate_width, Divisor.mass_translate,
    sub_eq_of_eq_add e] at a a'
  rw [comp_apply, abs_le]; constructor <;> linarith [a.1, a.2, a'.1, a'.2, h1_nonneg W b T.width]

theorem lenAt_tr (g : G) (d : v.Div E) (f : Mat ι κ) (X : Ω.Sub ι) : lenAt (W.div E) f (v.tr g X) = lenAt (W.div (g • E)) f X := by
  rw [lenAt, lenAt, ← (v.tr g).map_map _ (W.field X), neg_inj]
  convert vol_tr W g (Sum.elim (fun _ : ι => 0) fun _ : κ => E) (by simp [d, v.div_zero]) _ using 3 with i i <;> cases i <;> simp

theorem distAt_tr (g : G) (d : v.Div E) (X Y : Ω.Sub ι) : distAt (W.div E) (v.tr g X) (v.tr g Y) = distAt (W.div (g • E)) X Y := by
  rw [distAt, distAt, ← lenAt_tr W g d, (v.tr g).map_prod (W.field X) (W.field Y), W.divisorDegree_div d, W.divisorDegree_div (d.translate g), Divisor.mass_translate,
    (v.tr g).rk_eq (W.field X), (v.tr g).rk_eq (W.field Y)]

end Maass.Ideals
