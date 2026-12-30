import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.RankBelowDepth

noncomputable section
namespace RankTwoForms.Prevaluation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Maass.Reduction.ValuationRanks.Valuations
open Maass.Adic (Scalars)

variable {L : Lin} [Tensor L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s t : ℝ} {S : Set Site} {ϖ : Prevaluation L}

theorem pol_proj {e : L.Map ι ι} {X Y : L.Sub ι} (d : Disjoint (ϖ.val X) (ϖ.val Y)) (x : ∀ u, e u ∈ X) (y : ∀ u, u - e u ∈ Y) : pol ϖ.val e = 0 :=
  rk_eq_zero.2 <| le_bot_iff.1 fun w m => d.le_bot <| by
    simpa [← Pi.zero_def] using rel_mat (mem_poles.1 m) (X.prod Y) .snd (.fst - .snd) (by simp [x, y])

theorem isCompl_of_val {X Y : L.Sub ι} (i : IsCompl (ϖ.val X) (ϖ.val Y)) : IsCompl X Y := by
  have a := ϖ.val.le_rk_inf X Y; have b := ϖ.val.rk_sup_le X Y
  rw [i.inf_eq_bot] at a; rw [i.sup_eq_top] at b
  exact .of_eq (eq_of_le_of_rk_le bot_le (by simpa using a)).symm (eq_of_le_of_rk_le le_top (by simpa using b))

structure Smith (ϖ : Prevaluation L) (s : ℝ) (a : L.Map ι κ) (c : L.Map κ ι) : Prop where
  inv (w) : c (a (c w)) = c w
  source : pol ϖ.val (c.comp a) ≤ 0
  target : pol ϖ.val (a.comp c) ≤ 0
  rest : ϖ.r s (a.comp (1 - c.comp a)) ≤ 0
  zero : HasValue ϖ.val (ϖ s • c) 0

theorem pol_one_sub {e : L.Map ι ι} (h : pol ϖ.val e ≤ 0) : pol ϖ.val (1 - e) ≤ 0 := (HasValue.one.sub (exists_value h).choose_spec).pol_eq.le

namespace Smith
variable {a : L.Map ι κ} {c : L.Map κ ι} (h : ϖ.Smith s a c)
include h

theorem r_eq (t) : ϖ.r t a = ϖ.r t (a.comp (c.comp a)) + ϖ.r t (a.comp (1 - c.comp a)) := ϖ.r_split t h.source h.target (by simp [h.inv]) (by simp)
theorem r_inv : ϖ.r (-s) c ≤ 0 := by simpa [← ϖ.r_at_zero] using h.zero.pol_eq.le

theorem rk_source : rk (c.comp a).range = ϖ.r s a := by
  obtain ⟨g, e⟩ := exists_value h.source
  refine le_antisymm (e.rk_eq (by simp [h.inv]) ▸ le_pol h.zero (by simpa using e)) ?_
  linarith [h.r_eq s, h.rest, ϖ.r_le_rk s (a.comp (c.comp a)), rk_comp_le_right a (c.comp a)]

theorem rk_eq : rk (a.comp (c.comp a)).range = ϖ.r s a := by
  linarith [h.r_eq s, h.rest, ϖ.r_le_rk s (a.comp (c.comp a)), rk_comp_le_right a (c.comp a), h.rk_source]

theorem r_low (t) : ϖ.r t (a.comp (c.comp a)) = ϖ.r (min t s) a := by
  obtain l | l := le_total t s <;> simp only [l, inf_of_le_left, inf_of_le_right]
  · linarith [h.r_eq t, h.rest, ϖ.r_mono (a.comp (1 - c.comp a)) l, ϖ.r_nonneg t (a.comp (1 - c.comp a))]
  · linarith [h.r_eq s, h.rest, ϖ.r_mono (a.comp (c.comp a)) l, ϖ.r_le_rk t (a.comp (c.comp a)), h.rk_eq]

theorem r_high (t) : ϖ.r t (a.comp (1 - c.comp a)) = ϖ.r t a - ϖ.r (min t s) a := by linarith [h.r_eq t, h.r_low t]

theorem rk_high : rk (a.comp (1 - c.comp a)).range ≤ rk a.range - ϖ.r s a := by
  have : (a.comp (1 - c.comp a)).range ≤ a.range ⊓ c.ker := Lin.Map.image_le_iff.2 fun u _ =>
    Lin.Map.mem_preimage.2 (mem_inf.2 ⟨Lin.Map.mem_image.2 ⟨_, mem_top, rfl⟩, by simp [h.inv]⟩)
  have e := h.rk_source; rw [Lin.Map.range, Lin.Map.image_comp] at e
  linarith [rk_mono this, c.rk_exact a.range]

end Smith

private theorem exists_inverse (b : L.Map ι κ) {U W} (u : IsCompl ((ϖ.val b.graph).map .fst) (ϖ.val U)) (w : IsCompl (poles ϖ.val b.graph) (ϖ.val W)) :
    ∃ c : L.Map κ ι, (∀ y x, c y = x ↔ x ∈ U ∧ y - b x ∈ W) ∧ HasValue ϖ.val c 0 ∧ pol ϖ.val (c.comp b) = 0 ∧ pol ϖ.val (b.comp c) = 0 ∧
      pol ϖ.val (b.comp (1 - c.comp b)) = 0 := by
  have ru : rk U = pol ϖ.val b := by linarith [pol_eq ϖ.val b, rk_add_of_isCompl u, ϖ.val.rk_eq U]
  have rg : rk (U.comap .fst ⊓ b.graph) = pol ϖ.val b := by simp [PSpec.rk_comap_fst_inf, ru]
  have g : ϖ.val (U.comap .fst ⊓ b.graph) = .prod ⊥ (poles ϖ.val b.graph) := ϖ.val.eq_of_le ((ϖ.val.inf_le ..).trans <| rel_le_iff.2 fun x y m => by
    rw [ϖ.val.map_comap_fst, rel_inf, rel_comap_fst] at m
    obtain rfl : x = 0 := mem_bot.1 (u.disjoint.le_bot ⟨mem_map_fst.2 ⟨y, m.2⟩, m.1⟩)
    simpa using m.2) (by simp [rg, pol])
  let R : L.Sub (κ ⊕ ι) := (U.comap .fst ⊓ b.graph).relSymm ⊔ W.prod ⊥
  have rel (y x) : R.Rel y x ↔ x ∈ U ∧ y - b x ∈ W := by
    refine ⟨fun m => ?_, fun m => ?_⟩
    · have : R ≤ U.comap .snd ⊓ (Lin.Map.copair 1 (-b)).preimage W := sup_le (rel_le_iff.2 fun y x m => by
        simp only [rel_relSymm, rel_inf, rel_comap_fst, Lin.Map.rel_graph] at m; simp [Lin.Sub.Rel, m]) (rel_le_iff.2 fun y x m => by
        simp only [rel_prod, Lin.Sub.mem_bot] at m; simp [Lin.Sub.Rel, m])
      simpa [Lin.Sub.Rel, sub_eq_add_neg] using this m
    · simpa using (rel_le_iff.1 (le_sup_left : _ ≤ R) (b x) x (by simp [m])).add (rel_le_iff.1 le_sup_right (y - b x) 0 (by simp [m]))
  have z : ϖ.val R = (0 : ϖ.Ω.Map κ ι).graph := ϖ.val.eq_of_ge (le_trans (rel_le_iff.2 fun y x e => by
    obtain ⟨y, m, y', n, rfl⟩ := Lin.Sub.mem_sup.1 (w.sup_eq_top.ge (mem_top (x := y)))
    obtain rfl : 0 + 0 = x := by simpa using e
    exact (rel_le_iff.1 le_sup_left y 0 (by simpa [ϖ.val.map_relSymm, g] using m)).add (rel_le_iff.1 le_sup_right y' 0 (by simpa))) (ϖ.val.sup_le ..))
    ((rk_sup_le ..).trans (by simpa [rg, pol] using (rk_add_of_isCompl w).le))
  have top : R.map .fst = ⊤ := eq_of_le_of_rk_le le_top (by simpa [z] using rk_mono (ϖ.val.map_le R .fst))
  let c := Lin.Map.ofGraph R top (by simpa [top, ← ϖ.val.rk_eq R, z] using rk_map_fst_add R)
  have e (y x) : c y = x ↔ x ∈ U ∧ y - b x ∈ W := by rw [← Lin.Map.rel_graph, Lin.Map.graph_ofGraph, rel]
  have im : ϖ.val (b.image U) = poles ϖ.val b.graph := ϖ.val.eq_of_ge (fun y m => by
    simpa using ϖ.val.le_comap (f := .snd) (X := U.comap .fst ⊓ b.graph) (Y := b.image U) (rel_le_iff.2 (by aesop))
      (g.ge (rel_prod.2 ⟨zero_mem _, m⟩))) ((b.rk_image_le U).trans ru.le)
  have pre : ϖ.val (b.preimage W) ≤ (ϖ.val b.graph).map .fst := by
    have : poles ϖ.val (W.comap .snd ⊓ b.graph) = ⊥ := le_bot_iff.1 fun y m => w.disjoint.le_bot (by
      simpa [ϖ.val.map_comap_snd, and_comm] using rel_le_iff.1 (ϖ.val.inf_le ..) _ _ (mem_poles.1 m))
    refine (ϖ.val.map_map_of_rk .fst ((rk_map_le ..).trans ?_)).le.trans (map_mono _ (ϖ.val.mono inf_le_right))
    linarith [this ▸ rk_poles ϖ.val (W.comap .snd ⊓ b.graph), rk_bot (α := ϖ.Ω.Sub κ)]
  have res (x) : b (x - c (b x)) ∈ W := by simpa using ((e (b x) _).1 rfl).2
  have p : pol ϖ.val (c.comp b) = 0 := pol_proj (u.disjoint.symm.mono_right pre) (fun _ => ((e ..).1 rfl).1) fun x => Lin.Map.mem_preimage.2 (res x)
  refine ⟨c, e, by simpa [HasValue, c], p, pol_proj (im ▸ w.disjoint) (fun y => Lin.Map.mem_image.2 ⟨_, ((e ..).1 rfl).1, rfl⟩) fun _ => ((e ..).1 rfl).2, ?_⟩
  exact rk_eq_zero.2 (le_bot_iff.1 (w.disjoint (poles_comp_le (exists_value (pol_one_sub p.le)).choose_spec)
    ((poles_le ..).trans (ϖ.val.mono (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (res x))))))

variable (ϖ) {A : L.Sub ι} {e : L.Map ι ι}

structure IsProj (A : L.Sub ι) (e : L.Map ι ι) : Prop where
  pol : pol ϖ.val e ≤ 0
  mem (u) : e u ∈ A
  fix {u} : u ∈ A → e u = u

variable {ϖ} in
theorem IsProj.range (h : ϖ.IsProj A e) : e.range = A := by
  ext u; simpa using ⟨fun ⟨_, k⟩ => k ▸ h.mem _, fun m => ⟨u, h.fix m⟩⟩

variable {ϖ} in
theorem IsProj.value (h : ϖ.IsProj A e) {e'} (k : HasValue ϖ.val e e') : e'.range = ϖ.val A :=
  (ϖ.val.eq_of_ge (by simpa [h.range] using ϖ.val.image_le k ⊤) (by rw [k.rk_eq fun _ => h.fix (h.mem _), h.range])).symm

variable [Complete L]

theorem exists_complement (c : S.Countable) {Y : ϖ.Ω.Sub ι} (y : Maass.old ϖ.constants.emb.range Y) (o : On Sᶜ Y) : ∃ C, On Sᶜ C ∧ IsCompl Y (ϖ.val C) := by
  obtain ⟨C, i⟩ := ϖ.constants.exists_isCompl y
  obtain ⟨g, e, o⟩ : ∃ g, perm g Y = Y ∧ On Sᶜ (perm g C) := by
    obtain ⟨T, l, k, e⟩ := o
    obtain ⟨g, T', f, -, -, d, o⟩ := exists_perm_fresh k c C
    exact ⟨g, e g f, On.mono o (Set.union_subset l d.subset_compl_left)⟩
  exact ⟨perm g C, o, by rw [ϖ.point.map_perm, ← e]; exact isCompl_hom i _⟩

theorem exists_smith_off (n : S.Countable) {a : L.Map ι κ} (m : (On Sᶜ).HasMap a) (s) : ∃ c, (On Sᶜ).HasMap c ∧ ϖ.Smith s a c := by
  have o := ϖ.point.on (on_smul (ϖ s)⁻¹ m); have y := ϖ.constants.value_mem_overfield ((ϖ s)⁻¹ • a).graph
  obtain ⟨U, ou, u⟩ := ϖ.exists_complement n (Class.map _ (f := .fst) y) (Class.map _ o)
  obtain ⟨W, ow, w⟩ := ϖ.exists_complement n (Class.comap _ (f := .inr) y) (Class.comap _ o)
  obtain ⟨c, e, z, p, q, r⟩ := exists_inverse _ u w
  obtain ⟨c, rfl⟩ : ∃ d, ϖ s • d = c := ⟨(ϖ s)⁻¹ • c, by simp⟩
  have e (y x) : c y = x ↔ x ∈ U ∧ y - a x ∈ W := by
    have k := e y ((ϖ s • (1 : L.Map ι ι)) x)
    rw [smul_mem_iff (by simp), ← Lin.Map.comp_apply, comp_smul, smul_comp, smul_inv_smul₀ (by simp)] at k
    exact (Lin.Map.isUnit_iff.1 (((ϖ.ne_zero s).isUnit.map Adic.Scalars.val).map (diag ι))).1.eq_iff.symm.trans k
  refine ⟨c, ?_, fun y => (e ..).2 ⟨((e ..).1 rfl).1, by simp⟩, by simpa using p.le, by simpa using q.le, by simpa [Prevaluation.r] using r.le, z⟩
  have : c.graph = U.comap .snd ⊓ (Lin.Map.copair 1 (-a)).preimage W := by ext; simp [Lin.Map.mem_graph, e, sub_eq_add_neg]
  rw [Class.HasMap, this]; exact Class.inf _ (Class.comap _ ou) ((Class.HasMap.copair .one m.neg).preimage ow)

theorem exists_smith (a : L.Map ι κ) (s) : ∃ c, ϖ.Smith s a c :=
  (ϖ.exists_smith_off Set.countable_empty (a := a) (by simp [Class.HasMap]) s).imp fun _ => And.right

theorem exists_smith_indep {a : L.Map ι κ} {X : L.Sub μ} (i : Indep a.graph X) (s) : ∃ c, Indep c.graph X ∧ ϖ.Smith s a c := by
  obtain ⟨S, T, -, n, d, o, o'⟩ := i.exists_countable
  obtain ⟨c, m, k⟩ := ϖ.exists_smith_off n (a := a) (On.mono o d.subset_compl_right) s
  exact ⟨c, Indep.symm ⟨T, o', m⟩, k⟩

theorem exists_proj (n : S.Countable) (m : On Sᶜ A) : ∃ e, (On Sᶜ).HasMap e ∧ ϖ.IsProj A e := by
  obtain ⟨C, o, i⟩ := ϖ.exists_complement n (ϖ.constants.value_mem_overfield A) (ϖ.point.on m)
  exact ⟨projAlong (isCompl_of_val i), hasMap_projAlong _ m o, (pol_proj i.disjoint (by simp) (by simp)).le, by simp, by simp⟩

def proj (A : L.Sub ι) : L.Map ι ι := (ϖ.exists_proj Set.countable_empty (A := A) (by simp)).choose
theorem isProj (A : L.Sub ι) : ϖ.IsProj A (ϖ.proj A) := (ϖ.exists_proj Set.countable_empty (A := A) (by simp)).choose_spec.2

variable (s) (f : L.Map ι κ) (A) (B : L.Sub ι)

def rOn : ℝ := ϖ.r s (f.comp (ϖ.proj A))

variable {A} in
theorem le_rOn {b : L.Map μ ι} (h : pol ϖ.val b ≤ 0) (m : ∀ u, b u ∈ A) : ϖ.r s (f.comp b) ≤ ϖ.rOn s A f :=
  le_of_eq_of_le (by congr 1; ext1; simp [(ϖ.isProj A).fix (m _)]) (ϖ.r_comp_right s h)

variable {A} in
theorem rOn_eq (h : ϖ.IsProj A e) : ϖ.rOn s A f = ϖ.r s (f.comp e) :=
  (le_of_eq_of_le (by rw [rOn]; congr 1; ext1; simp [h.fix ((ϖ.isProj A).mem _)]) (ϖ.r_comp_right s (ϖ.isProj A).pol)).antisymm (ϖ.le_rOn s f h.pol h.mem)

theorem monotone_rOn : Monotone (ϖ.rOn · A f) := ϖ.monotone_r _

theorem rOn_le_rk : ϖ.rOn s A f ≤ rk (f.image A) := (ϖ.r_le_rk ..).trans (by simp [(ϖ.isProj A).range])

variable {s f} in
theorem rk_le_rOn {f'} (h : HasValue ϖ.val f f') (p : 0 < s) : rk (f'.image (ϖ.val A)) ≤ ϖ.rOn s A f := by
  obtain ⟨e, k⟩ := exists_value (ϖ.isProj A).pol
  simpa [(ϖ.isProj A).value k, rOn] using ϖ.rk_value_le (h.comp k) p

theorem rankOn_le_add_excess : ϖ.rOn s A f ≤ ϖ.rOn s B f + exc A B := by
  have a := ϖ.isProj A; have b := ϖ.isProj (A ⊓ B)
  refine (ϖ.r_le_add_rk s _ ((f.comp (ϖ.proj (A ⊓ B))).comp (ϖ.proj A))).trans
    (add_le_add ((ϖ.r_comp_right s a.pol).trans (ϖ.le_rOn s f b.pol fun _ => (b.mem _).2)) ?_)
  rw [show f.comp (ϖ.proj A) - _ = f.comp ((1 - ϖ.proj (A ⊓ B)).comp (ϖ.proj A)) by ext1; simp]
  grw [rk_comp_le_right, Lin.Map.range, Lin.Map.image_comp, ← Lin.Map.range, a.range, Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  exact sub_le_sub_left (rk_mono (le_inf inf_le_left fun u m => by simp [b.fix m])) _

theorem lipschitz_rOn : LipschitzWith 1 (ϖ.rOn s · f) := .of_le_add fun A B => by grw [ϖ.rankOn_le_add_excess s A f B, excess_le_dist₂]

theorem rOn_eq_poles : ϖ.rOn s A f = rk (poles ϖ.val (A.comap .fst ⊓ ((ϖ s)⁻¹ • f).graph)) := by
  have a := ϖ.isProj A
  rw [rOn, r, ← smul_comp, pol]; generalize (ϖ s)⁻¹ • f = f
  refine congrArg _ (le_antisymm (fun w m => ?_) (comap_mono _ (ϖ.val.mono (rel_le_iff.2 (by simp +contextual [a.fix])))))
  simpa using (exists_value a.pol).choose_spec.rel_map .one (mem_poles.1 m) (A.comap .fst ⊓ f.graph) (by simp [a.mem])

variable {s} in
theorem rOn_graph (p : 0 < s) : ϖ.rOn s f.graph (.ofMat .snd) = ϖ.r s f := by
  rw [rOn_eq_poles, r, pol]
  refine congrArg _ (le_antisymm (fun w m => ?_) fun w m => ?_)
  · simpa [← Pi.zero_def] using (HasValue.ofMat .fst).rel_map .one (mem_poles.1 m) ((ϖ s)⁻¹ • f).graph (by simp +contextual [smul_def, Lin.Map.mem_graph])
  · have k (u) : diag κ (Adic.Scalars.val (ϖ s)) (((ϖ s)⁻¹ • f) u) = f u := congr($(smul_inv_smul₀ (ϖ.ne_zero s) f) u)
    simpa [Lin.Sub.Rel] using ((HasValue.one.prod (ϖ.zero p).diag).pair (.ofMat .snd)).mem (mem_poles.1 m)
      (Y := f.graph.comap .fst ⊓ ((ϖ s)⁻¹ • Lin.Map.ofMat .snd).graph) fun u m => by
        rw [Lin.Map.mem_graph] at m; simp [Lin.Map.mem_graph, ← m, k]; simp [smul_def]

theorem count_eq (f : Mat ι κ) : ϖ.count s f A = ϖ.rOn s A (.ofMat f) := (ϖ.rOn_eq_poles ..).symm

end RankTwoForms.Prevaluation
