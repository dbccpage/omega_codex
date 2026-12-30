import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.ApproximateUnitVanishing

noncomputable section
namespace SteinbergForms.Canonical.Share
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub FilledFibreForms Cover.Lengths SteinbergForms.Atom
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open Tame (wt)
open scoped MatrixGroups

variable {K : Lin} [Tensor K] [ValuedField K] {ι J L M : Type} [Finite ι] [Fintype J] [Fintype L] [Fintype M] {t δ θ ε ξ κ γ : ℝ} {D : ℚ}

theorem exists_module {μ : Type} [Finite μ] (α : K.Map μ ι) {R} {N : L → K.Mod ι} (h : α.act (lat R) ≤ ball 0) (k : ∀ l, N l ≤ ball 0) (q : 0 < θ) (pD : (0 : ℝ) < D)
    (small : ∑ l, len (α.act (lat R)) (ball (2 * D) ⊔ sub (span (N l))) < γ * D) :
    ∃ B ≤ lat R, θ * (rk R - γ) ≤ len B (ball θ) ∧ ∃ s ≥ 0, ∀ l, α.act B ≤ ball D ⊔ twist (-s) (N l) := by
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt (sub_pos.2 small) (Fintype.card L)
  obtain ⟨s, p, near⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun l => eventually_saturate (θ := 2 * D) (k l) h (by positivity) e)).exists
  let Q (l) := α.submodulePreimage (ball (2 * D) ⊔ twist (-s) (N l))
  have w (l) : twist (2 * D) (lat R) ≤ Q l := act_le_iff.1 (le_sup_of_le_left (by grw [act_twist, h]; simp))
  have W : lat R ≲ Finset.univ.inf Q := ⟨_, Finset.le_inf fun l _ => w l⟩
  have x := (len_finsetInf_le .univ (lat R) Q fun l _ => ⟨_, w l⟩).trans (Finset.sum_le_sum fun l _ => (len_act_eq α _ _ (by within)).ge.trans (near l))
  have z := len_triangle (lat R) (lat R ⊓ Finset.univ.inf Q) (ball D)
  rw [len_lat_ball _ pD.le, len_inf] at z; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at x
  refine ⟨twist (-D) (lat R ⊓ Finset.univ.inf Q) ⊓ ball 0, inf_le_inf_right _ (twist_le_sub.2 (inf_le_of_left_le (lat_le_sub _))),
    le_trans (by gcongr; rw [le_div_iff₀ pD]; linarith) (mul_len_div_le_len_twist_inf_ball (inf_le_of_left_le (lat_le_ball _)) pD q), D + s, by positivity, fun l => ?_⟩
  grw [inf_le_left, inf_le_right, Finset.inf_le (Finset.mem_univ l), act_twist, act_le_iff.2 (le_refl (Q l))]
  rw [Hom.map_sup, twist_twist, twist_ball, neg_add]; ring_nf; rfl

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo]

section
variable {Y : Fibre n K}

theorem exists_lifts {A : J → Y.Pt → K.Sub Unit} (plain : ∀ j, Plain (A j)) {c : M → J → Bop K} (hc : ∀ m j, ‖c m j‖ ≤ 1 ∧ (c m j).On Y.sitesᶜ) {X : L → _} {a} (π : M → L)
    (le : ∀ l, X l ≤ Y.frame (wt n t)) (H : ∀ m, X (π m) ≤ Finset.univ.sup fun j => (Y.act (wt n t) _ fun _ => c m j).image (sections Y _ (A j)))
    (int : Y.gauss.Integral (wt n t - wt n δ) a) (off : Off Y.sites a) (p : 0 < δ) (q : 0 < θ) (pD : (0 : ℝ) < D) (e : 0 < ε)
    (small : ∑ l, len ((Y.act _ (wt n t) a).act (lat (Y.frame (wt n δ)))) (ball (2 * D) ⊔ sub (X l)) < γ * rk (Y.frame (wt n δ)) * D) :
    ∃ f, Y.gauss.Integral (wt n δ) f ∧ θ * (1 - γ) ≤ Y.gauss.length 0 θ f ∧ ∃ C ≥ 0, ∃ (s : M → J → _) (z : L → _),
      (∀ m j, Y.gauss.Integral (wt n t) (s m j) ∧ (Y.gauss.mean fun y => exc (rg (s m j y)) (A j y)) ≤ ε) ∧
        (∀ l, Y.gauss.Integral (wt n t) (z l) ∧ Y.gauss.Vanishes (wt n t) D (a * f + z l)) ∧ ∀ m, pw C * z (π m) + ∑ j, (fun _ => c m j) * s m j =ᶠ[Y.large] 0 := by
  classical
  have top (E) : sections Y E (fun _ => ⊤) = Y.frame E := by simp [sections, Reads.top.value_eq]
  have into := Y.gauss.act_le_lattice int off
  simp only [Y.gauss_lattice] at into
  obtain ⟨B, sub, big, C, C0, near⟩ := Share.exists_module _ (N := fun l => lat (X l) ⊓ (Finset.univ.filter (π · = l)).inf fun m => Finset.univ.sup fun j =>
    (Y.act (wt n t) _ fun _ => c m j).act (lat (sections Y _ (A j)))) (into.trans (lat_le_ball _)) (fun _ => inf_le_of_left_le (lat_le_ball _)) q pD <| by
      convert small using 5 with l
      simpa [Hom.map_finsetInf, Hom.map_finsetSup, Function.comp_def] using fun m (e : π m = l) => e ▸ H m
  let r : L ⊕ M → Option (L ⊕ M × J) → Y.Pt → Bop K := Sum.elim (fun l => (·.elim a (Sum.elim (Pi.single l 1) 0)))
    fun i => (·.elim 0 (Sum.elim (Pi.single (π i) (pw C)) fun j => if j.1 = i then fun _ => c i j.2 else 0))
  obtain ⟨s, hs, rel, long⟩ := exists_solved (d := (·.elim δ fun _ => t)) (F := fun _ => wt n t) (c := r)
    (A := (·.elim (fun _ => ⊤) (Sum.elim (fun _ _ => ⊤) (A ·.2)))) (N := Sum.elim (fun _ => twist D (Y.gauss.lattice _)) ⊥) (Z := B) (by
      rintro (l | i) (_ | k | k) <;> simp only [r, Sum.elim_inl, Sum.elim_inr, Option.elim, Pi.single_apply] <;> try split_ifs
      any_goals exact ⟨.zero, .zero⟩
      exacts [⟨int, off⟩, ⟨integral_const (c := 1) (by simp) le_rfl, .one⟩, ⟨integral_const (Bop.deep_zero_iff.1 (Deep.power C).mono) le_rfl, .pw⟩,
        ⟨integral_const (hc ..).1 le_rfl, fun _ => (hc ..).2⟩]) (Option.rec .top (Sum.rec (fun _ => .top) (plain ·.2))) e q none fun (x : Fin (Y.dim (wt n δ)) → _) m => by
    have mem : Y.app (wt n δ) (wt n t) a x ∈ (Y.act _ (wt n t) a).act B := (mem_act _).2 ⟨x, m, rfl⟩
    replace into := into (act_mono _ sub mem)
    choose u hu z hz eq using fun l => mem_sup.1 (near l mem)
    have zf (l) : z l ∈ Data.sub (Y.frame (wt n t)) := twist_le_sub.2 (inf_le_of_left_le (lat_le_sub_iff.2 (le l))) (hz l)
    have zl (l) : z l ∈ lat (Y.frame (wt n t)) := mem_inf.2 ⟨zf l, eq_sub_of_add_eq' (eq l) ▸ sub_mem (lat_le_ball _ into) (ball_le_ball pD.le (hu l))⟩
    have lift (i) : ∃ w : J → _, (∀ j, w j ∈ lat (sections Y (wt n t) (A j))) ∧
        ∑ j, Y.app _ (wt n t) (fun _ => c i j) (w j) = Y.app _ (wt n t) (pw C) (z (π i)) := by
      have := (mem_act (scalarMap C)).2 ⟨_, hz (π i), rfl⟩
      rw [act_scalarMap, twist_twist, add_neg_cancel, twist_zero] at this
      obtain ⟨v, m, e⟩ := exists_sum_eq (SetLike.le_def.1 (inf_le_of_right_le (Finset.inf_le (b := i) (by simp))) this)
      choose w m k using fun j => (mem_act _).1 (m j)
      refine ⟨w, m, ?_⟩
      rw [← mul_one (pw C), Frames.app, (Frames.Acts.one le_rfl).act_power_mul]; simp [k, e, Y.app_self (zf _)]
    choose w hw sum using lift
    refine ⟨Option.rec x (Sum.elim (-z ·) fun i => w i.1 i.2), rfl, Option.rec ((lat_mono (top _).ge) (sub m))
      (Sum.rec (fun l => lat_mono (top _).ge (neg_mem (zl l))) fun _ => hw ..), fun i => ?_⟩
    rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
    change Y.app (wt n δ) (wt n t) (r i none) x + (∑ l, Y.app (wt n t) (wt n t) (r i (some (.inl l))) (-z l) +
      ∑ k, ∑ j, Y.app (wt n t) (wt n t) (r i (some (.inr (k, j)))) (w k j)) ∈ _
    have zero (D E) : Y.app D E 0 = 0 := by simp [Frames.app]
    obtain l | i := i
    · rw [Fintype.sum_eq_single l fun _ h => by simp [r, h, zero], Sum.elim_inl (x := l) (γ := K.Mod _), Y.gauss_lattice, twist_lat]
      simpa [r, ← eq l, hu, zero, Y.app_self (zf l)] using sub_mem (lat_le_sub _ into) (zf l)
    rw [Fintype.sum_eq_single (π i) fun _ h => by simp [r, h, zero], Fintype.sum_eq_single i fun _ h => by simp [r, h, zero]]; simp [r, sum, zero]
  refine ⟨s none, (hs none).1, le_of_mul_le_mul_left ?_ (Y.rk_frame_pos (ample_wt p)), C, C0, fun i j => s (some (.inr (i, j))), fun l => s (some (.inl l)),
    fun i j => hs (some (.inr (i, j))), fun l => ⟨(hs (some (.inl l))).1, ?_⟩, fun m => Frames.List.Vanishes.eq_zero (v := Y.gauss.toList) (D := wt n t) fun k => ?_⟩
  · refine le_trans (by linarith) (big.trans (le_trans (le_of_eq ?_) long))
    change _ = len B (twist θ (Y.gauss.lattice (wt n δ)))
    rw [Y.gauss_lattice, twist_lat, inf_comm, len_inf_of_le (sub.trans (lat_le_sub _))]
  · simpa [r, Pi.single_apply] using rel (.inl l) D (by simp)
  have := rel (.inr m) k (by simp)
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type] at this; simpa [r, Pi.single_apply] using this

end

variable {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O}
  {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled Γ V out b} {A : Y.Pt → V.K.Sub Unit}

theorem cost_exists_majorant_mean_le {d} (h : d ∈ defects Y.toFibre) (p : 0 < θ) : ∀ ε > 0, ∃ v ∈ integralFormColengthConeCost Y.toFibre, Y.gauss.mean (v θ) ≤ θ * Y.gauss.mean d + ε ∧
    ∀ᶠ x in Y.large, Flat x → ∀ Θ ≥ 0, Θ * d x ≤ v Θ x := by
  induction h using Submodule.span_induction with intro ε e
  | mem d h =>
    obtain ⟨a, m, rfl⟩ := h
    obtain ⟨_, b, int, same⟩ := (eventually_standard m).exists
    obtain ⟨t, -, _, c, ic, le, long⟩ := exists_tight int p.le e
    refine ⟨_, mem_lengthDefects_of_integral_for_cost ic, ?_, ?_⟩
    · rw [show Y.gauss.rank b = Y.gauss.mean fun x => (a x).rank from Y.gauss.mean.congr_ae (Eventually.mono (Y.gauss.ae_le same) fun _ => congrArg rk)] at long
      rw [cost_mean_lengthDefect_eq_sub_length, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq]; linarith
    filter_upwards [same, le, deep_of_flat ic.vanishes] with x same le deep flat Θ o
    have : (c x).rank ≤ (a x).rank := rk_mono (le_of_le_of_eq (by simpa using span.mono (le flat)) same)
    grw [cost, lenIn_deep (deep flat), (deep flat).len_le o, Bop.count_le_rank, this] <;> linarith
  | zero => exact ⟨0, zero_mem _, by simpa [Pi.zero_def] using e.le, by simp⟩
  | add d d' _ _ h k =>
    obtain ⟨⟨v, m, l, h⟩, v', m', l', k⟩ := And.intro (h _ (half_pos e)) (k _ (half_pos e))
    refine ⟨_, add_mem m m', by simp only [Pi.add_def, Weight.map_add]; linarith, ?_⟩
    filter_upwards [h, k] with x h k flat Θ o using (mul_add ..).trans_le (add_le_add (h flat Θ o) (k flat Θ o))
  | smul c d _ h =>
    obtain ⟨δ, q, small⟩ := exists_pos_mul_lt e c
    obtain ⟨v, m, l, h⟩ := h δ q
    refine ⟨_, Submodule.smul_mem _ c m, ?_, h.mono fun x h flat Θ o => ?_⟩ <;> simp only [Pi.smul_def, NNReal.smul_def, smul_eq_mul, Weight.const_mul]
    exacts [by linarith [mul_le_mul_of_nonneg_left l c.coe_nonneg], by linarith [mul_le_mul_of_nonneg_left (h flat Θ o) c.coe_nonneg]]

theorem steep (h : IsSlow Y κ ε A) (plain : Plain (Y := Y.toFibre) A) (k : 0 < κ) (pε : 0 < ε) (e : 0 < ξ) : ∀ᶠ p in (𝓝 1).smallSets ×ˢ atTop, ∀ θ > 0,
    ∃ v ∈ integralFormColengthConeCost Y.toFibre, Y.gauss.mean (v θ) ≤ θ * (7 * ε) ∧
    ∃ S ∈ centres Y, ∀ {J : Type} [Fintype J] {s : J → _}, (∀ j, s j ∈ Y.ring) → (∑ j, Y.gauss.mean fun y => exc (rg (s j y)) (A y)) ≤ ξ →
      ∃ d ∈ defects Y.toFibre, Y.gauss.mean d ≤ 5 * ξ ∧ ∀ y ∈ S, ∀ j, ∀ᶠ q in deep Y p y,
        len (lat (rg (s j q.2))) (sub (A y) ⊔ ball (κ * q.1)) ≤ κ * q.1 * (2 * ε + d q.2) + v (κ * q.1) q.2 := by
  obtain ⟨_, -, a, int, near⟩ := exists_spanning plain.approx rfl (lt_min pε e)
  obtain ⟨n₁, n₂⟩ := le_min_iff.1 near
  filter_upwards [h.steep k pε] with p H θ pos
  obtain ⟨v, hv, mv, S, hS, H⟩ := H θ pos
  obtain ⟨d, hd, md, H⟩ := H (s := fun _ : Unit => a) (fun _ => ⟨_, int.1⟩) (by rw [Fintype.sum_unique]; exact le_trans (Y.gauss.mean.mono fun _ => excess_le_dist₂ ..) n₁)
  obtain ⟨u, hu, mu, above⟩ := cost_exists_majorant_mean_le hd pos _ (mul_pos pos pε)
  refine ⟨_, add_mem hv hu, by simp only [Pi.add_def, Weight.map_add]; grw [md] at mu; linarith, S, hS, fun {J _ s} ring small => ?_⟩
  obtain ⟨c, hc, low, mc⟩ := exists_defects ring ⟨_, int.1⟩ e
  refine ⟨c, hc, ?_, fun y m j => ?_⟩
  · have := Y.gauss.mean.mono (f := fun y => exc (Finset.univ.sup fun j => rg (s j y)) (rg (a y))) (g := fun y => ∑ j, exc (rg (s j y)) (A y) + dist (rg (a y)) (A y)) fun y =>
      (excess_triangle₄ _ (A y) _).trans (add_le_add (excess_finset_sup_le_sum ..) ((excess_le_dist₂ ..).trans (dist_comm ..).le))
    simp only [Weight.map_add, Weight.map_sum] at this; linarith
  filter_upwards [H y m (), mem_inf_of_right (mem_principal_self _), (mem_inf_of_left (eventually_curry_iff.2 ((eventually_ge_atTop 0).mono fun _ o =>
    (above.and low).mono fun _ h => ⟨o, h⟩)) : ∀ᶠ q in deep Y p y, 0 ≤ q.1 ∧ (Flat q.2 → ∀ Θ ≥ 0, Θ * d q.2 ≤ u Θ q.2) ∧ ∀ j, exc (rg (s j q.2)) (rg (a q.2)) ≤ c q.2)]
    with q H ⟨_, flat⟩ ⟨o, above, low⟩
  replace o := mul_nonneg k.le o
  grw [len_sup_triangle (X := lat (rg (s j q.2))) (Z := lat (rg (a q.2))), len_lat_le _ _ o, low, H]
  simp only [Pi.add_apply]; linarith [above (flat · 0) _ o]

theorem exists_form {Z} (h : Controls Y κ ε t Z) (k : 0 < κ) (e : 0 < ε) (pξ : 0 < ξ) (pD : (0 : ℝ) < D) : ∀ᶠ p in (𝓝 1).smallSets ×ˢ atTop, ∀ θ > 0, ∃ v ∈ integralFormColengthConeCost Y.toFibre,
    Y.gauss.mean (v θ) ≤ θ * (7 * ε) ∧ ∃ S ∈ centres Y, ∀ {L : Type} [Fintype L] {X : L → _} {F : Set Y.Pt} {a δ}, F.Finite → F ⊆ S → (∀ l, X l ≤ Y.frame (wt n t)) →
      Y.gauss.Integral (wt n t - wt n δ) a → Off Y.sites a → 0 < δ →
      ∑ l, len ((Y.act _ (wt n t) a).act (lat (Y.frame (wt n δ)))) (ball (2 * D) ⊔ sub (X l)) < γ * rk (Y.frame (wt n δ)) * D →
      ∃ f, Y.gauss.Integral (wt n δ) f ∧ θ * (1 - γ) ≤ Y.gauss.length 0 θ f ∧ ∃ d ∈ defects Y.toFibre, Y.gauss.mean d ≤ 5 * (ξ * ε) ∧
        ∀ l, ∃ z, Y.gauss.Integral (wt n t) z ∧ Y.gauss.Vanishes (wt n t) D (a * f + z) ∧
          ∀ y ∈ F, X l ≤ Z y → ∀ᶠ q in deep Y p y, (z q.2).len (κ * q.1) ≤ κ * q.1 * (3 * ε + d q.2) + v (κ * q.1) q.2 := by
  obtain ⟨J, _, A, η, slow, sum, h⟩ := h
  choose c hc le using h
  filter_upwards [eventually_all.2 fun j => steep (slow j).2.2 (slow j).2.1 k (slow j).1 (mul_pos pξ (slow j).1)] with p H θ pos
  choose v hv mv S hS H using fun j => H j θ pos
  refine ⟨fun θ x => ∑ j, v j θ x, by simpa only [Finset.sum_fn] using sum_mem fun j (_ : j ∈ Finset.univ) => hv j,
    by grw [Weight.map_sum, ← sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => mv j, _, iInter_mem.2 hS, fun {L _ X F a δ} fin good frame int off p small => ?_⟩
  have := fin.to_subtype
  let M := {i : L × F // X i.1 ≤ Z i.2}
  have := Fintype.ofFinite M
  obtain ⟨τ, τ0, tiny⟩ := (eventually_all.2 fun j => ((continuous_const_mul (Fintype.card M : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const (mul_pos pξ (slow j).1)).exists_gt
  obtain ⟨f, hf, long, C, C0, s, z, hs, hz, rel⟩ := Share.exists_lifts (slow · |>.2.1) (fun (m : M) j => (hc m.1.2 j).1) (·.1.1) frame (fun m => m.2.trans (le _)) int off p pos pD τ0 small
  choose d hd md H using fun j => H j (s := (s · j)) (fun m => ⟨_, (hs m j).1.1⟩) ((Finset.sum_le_sum fun m _ => (hs m j).2).trans (by simpa using tiny j))
  refine ⟨f, hf, long, fun x => ∑ j, d j x, by simpa only [Finset.sum_fn] using sum_mem fun j (_ : j ∈ Finset.univ) => hd j,
    by grw [Weight.map_sum, ← sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => md j, fun l => ⟨z l, (hz l).1, (hz l).2, fun y i o => ?_⟩⟩
  let m : M := ⟨(l, ⟨y, i⟩), o⟩
  have large {P : Y.Pt → Prop} (h : ∀ᶠ x in Y.large, P x) : ∀ᶠ q in deep Y ‹Set G × ℕ› y, P q.2 ∧ 0 ≤ q.1 ∧ C ≤ ε * (κ * q.1) :=
    mem_inf_of_left (eventually_curry_iff.2 <| ((eventually_ge_atTop 0).and (((tendsto_id.const_mul_atTop k).const_mul_atTop e).eventually_ge_atTop C)).mono
      fun _ l => h.mono fun _ h => ⟨h, l⟩)
  filter_upwards [eventually_all.2 fun j => H j y (Set.mem_iInter.1 (good i) j) m, large ((rel m).and (eventually_all.2 fun j => deep_of_flat (hs m j).1.vanishes)),
    mem_inf_of_right (mem_principal_self _)] with ⟨u, x⟩ H ⟨⟨rel, int⟩, u0, big⟩ ⟨_, flat⟩
  replace u0 : 0 ≤ κ * u := mul_nonneg k.le u0
  dsimp only at H big int ⊢; generalize κ * u = Θ at *
  replace rel : (Bop.power V.K C).1 * z l x = -∑ j, c y j * s m j x := eq_neg_of_add_eq_zero_left (by simpa using rel)
  have a : (z l x).len Θ ≤ ((Bop.power V.K C).1 * z l x).len Θ + C := len_le_of_twist (by simp) C0 Θ (Bop.lattice_within _)
  have this (j) : (c y j * s m j x).len Θ ≤ Θ * (2 * η j + d j x) + v j Θ x := by
    have := (s m j x).lattice_within; have := (c y j).act_within this
    rw [Bop.len, Bop.lattice_mul, len_act_eq _ _ _ (by within)]
    refine (len_mono (le_lat_iff.2 ⟨by simp, Bop.deep_iff.1 (int j (flat · 0))⟩) (act_le_iff.1 ?_)).trans (H j)
    simpa [act_sup, (hc y j).2] using act_ball_le (Bop.norm_le_one_iff.1 (hc y j).1.1) Θ
  grw [a, rel, Bop.len_neg, len_sum_le, Finset.sum_le_sum fun j _ => this j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; nlinarith

end SteinbergForms.Canonical.Share
