import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.RankBelowDepth
import Gln.GaussianModel.MaassForms.Reduction.Valuation.ResidueField
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.Foundations.Galois.Roots.Limit

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub
noncomputable section

variable {L : Lin} [World L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s t : ℝ} {P : Class L} {S : Set Site}

def OverConsts (P : Class L) : Prop := ∃ S : Set Site, S.Countable ∧ P ≤ On Sᶜ ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → On Sᶜ X → P X

theorem OverConsts.of_le (l : Neutral ≤ P) : OverConsts P := ⟨∅, by simp, fun _ _ _ _ => by simp, fun _ _ _ n _ => l n⟩
theorem OverConsts.top : OverConsts (⊤ : Class L) := .of_le fun _ _ _ _ => trivial

theorem OverConsts.off (h : OverConsts P) (c : S.Countable) : OverConsts (P ⊓ On Sᶜ) :=
  let ⟨T, n, l, m⟩ := h
  ⟨T ∪ S, n.union c, fun _ _ _ x => Set.compl_union .. ▸ On.inter (l x.1) x.2, fun _ _ _ n o => ⟨m n (On.mono o (by simp)), On.mono o (by simp)⟩⟩

variable [Sheaves L] [Places L] {v : L.Place}

theorem pol_proj {e : L.Map ι ι} {X Y : L.Sub ι} (d : Disjoint (val v X) (val v Y)) (x : ∀ u, e u ∈ X) (y : ∀ u, u - e u ∈ Y) : pol (val v) e = 0 :=
  rk_eq_zero.2 <| le_bot_iff.1 fun w m => d.le_bot <| by
    simpa [← Pi.zero_def] using rel_mat (mem_poles.1 m) (X.prod Y) .snd (.fst - .snd) (by simp [x, y])

theorem isCompl_of_val {X Y : L.Sub ι} (i : IsCompl (val v X) (val v Y)) : IsCompl X Y := by
  have a := (val v).le_rk_inf X Y; have b := (val v).rk_sup_le X Y
  rw [i.inf_eq_bot] at a; rw [i.sup_eq_top] at b
  exact .of_eq (eq_of_le_of_rk_le bot_le (by simpa using a)).symm (eq_of_le_of_rk_le le_top (by simpa using b))

structure Powers.Smith (ϖ : Powers v) (s : ℝ) (a : L.Map ι κ) (c : L.Map κ ι) : Prop where
  inv (w) : c (a (c w)) = c w
  source : pol (val v) (c.comp a) ≤ 0
  target : pol (val v) (a.comp c) ≤ 0
  rest : ϖ.r s (a.comp (1 - c.comp a)) ≤ 0
  zero : HasValue (val v) (ϖ s • c) 0

theorem pol_one_sub {e : L.Map ι ι} (h : pol (val v) e ≤ 0) : pol (val v) (1 - e) ≤ 0 := (HasValue.one.sub (exists_value h).choose_spec).pol_eq.le

theorem rk_comp_le_left {K : Lin} [Ranked K] (b : K.Map κ μ) (a : K.Map ι κ) : rk (b.comp a).range ≤ rk b.range := by
  simp only [Lin.Map.range, Lin.Map.image_comp]; gcongr; exact le_top

theorem rk_comp_le_right {K : Lin} [Ranked K] (b : K.Map κ μ) (a : K.Map ι κ) : rk (b.comp a).range ≤ rk a.range := by
  simpa using b.rk_image_le _

namespace Powers.Smith
variable {ϖ : Powers v} {a : L.Map ι κ} {c : L.Map κ ι} (h : ϖ.Smith s a c)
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

end Powers.Smith

private theorem exists_inverse (b : L.Map ι κ) {U W} (u : IsCompl ((val v b.graph).map .fst) (val v U)) (w : IsCompl (poles (val v) b.graph) (val v W)) :
    ∃ c : L.Map κ ι, (∀ y x, c y = x ↔ x ∈ U ∧ y - b x ∈ W) ∧ HasValue (val v) c 0 ∧ pol (val v) (c.comp b) = 0 ∧ pol (val v) (b.comp c) = 0 ∧
      pol (val v) (b.comp (1 - c.comp b)) = 0 := by
  have ru : rk U = pol (val v) b := by linarith [pol_eq (val v) b, rk_add_of_isCompl u, (val v).rk_eq U]
  have rg : rk (U.comap .fst ⊓ b.graph) = pol (val v) b := by simp [PSpec.rk_comap_fst_inf, ru]
  have g : val v (U.comap .fst ⊓ b.graph) = .prod ⊥ (poles (val v) b.graph) := (val v).eq_of_le (((val v).inf_le ..).trans <| rel_le_iff.2 fun x y m => by
    rw [(val v).map_comap_fst, rel_inf, rel_comap_fst] at m
    obtain rfl : x = 0 := mem_bot.1 (u.disjoint.le_bot ⟨mem_map_fst.2 ⟨y, m.2⟩, m.1⟩)
    simpa using m.2) (by simp [rg, pol])
  let R : L.Sub (κ ⊕ ι) := (U.comap .fst ⊓ b.graph).relSymm ⊔ W.prod ⊥
  have rel (y x) : R.Rel y x ↔ x ∈ U ∧ y - b x ∈ W := by
    refine ⟨fun m => ?_, fun m => ?_⟩
    · have : R ≤ U.comap .snd ⊓ (Lin.Map.copair 1 (-b)).preimage W := sup_le (rel_le_iff.2 fun y x m => by
        simp only [rel_relSymm, rel_inf, rel_comap_fst, Lin.Map.rel_graph] at m; simp [Lin.Sub.Rel, m]) (rel_le_iff.2 fun y x m => by
        simp only [rel_prod, mem_bot] at m; simp [Lin.Sub.Rel, m])
      simpa [Lin.Sub.Rel, sub_eq_add_neg] using this m
    · simpa using (rel_le_iff.1 (le_sup_left : _ ≤ R) (b x) x (by simp [m])).add (rel_le_iff.1 le_sup_right (y - b x) 0 (by simp [m]))
  have z : val v R = (0 : (Fib v).Map κ ι).graph := (val v).eq_of_ge (le_trans (rel_le_iff.2 fun y x e => by
    obtain ⟨y, m, y', n, rfl⟩ := Lin.Sub.mem_sup.1 (w.sup_eq_top.ge (mem_top (x := y)))
    obtain rfl : 0 + 0 = x := by simpa using e
    exact (rel_le_iff.1 le_sup_left y 0 (by simpa [(val v).map_relSymm, g] using m)).add (rel_le_iff.1 le_sup_right y' 0 (by simpa))) ((val v).sup_le ..))
    ((rk_sup_le ..).trans (by simpa [rg, pol] using (rk_add_of_isCompl w).le))
  have top : R.map .fst = ⊤ := eq_of_le_of_rk_le le_top (by simpa [z] using rk_mono ((val v).map_le R .fst))
  let c := Lin.Map.ofGraph R top (by simpa [top, ← (val v).rk_eq R, z] using rk_map_fst_add R)
  have e (y x) : c y = x ↔ x ∈ U ∧ y - b x ∈ W := by rw [← Lin.Map.rel_graph, Lin.Map.graph_ofGraph, rel]
  have im : val v (b.image U) = poles (val v) b.graph := (val v).eq_of_ge (fun y m => by
    simpa using (val v).le_comap (f := .snd) (X := U.comap .fst ⊓ b.graph) (Y := b.image U) (rel_le_iff.2 (by aesop))
      (g.ge (rel_prod.2 ⟨zero_mem _, m⟩))) ((b.rk_image_le U).trans ru.le)
  have pre : val v (b.preimage W) ≤ (val v b.graph).map .fst := by
    have : poles (val v) (W.comap .snd ⊓ b.graph) = ⊥ := le_bot_iff.1 fun y m => w.disjoint.le_bot (by
      simpa [(val v).map_comap_snd, and_comm] using rel_le_iff.1 ((val v).inf_le ..) _ _ (mem_poles.1 m))
    refine ((val v).map_map_of_rk .fst ((rk_map_le ..).trans ?_)).le.trans (map_mono _ ((val v).mono inf_le_right))
    linarith [this ▸ rk_poles (val v) (W.comap .snd ⊓ b.graph), rk_bot (α := (Fib v).Sub κ)]
  have res (x) : b (x - c (b x)) ∈ W := by simpa using ((e (b x) _).1 rfl).2
  have p : pol (val v) (c.comp b) = 0 := pol_proj (u.disjoint.symm.mono_right pre) (fun _ => ((e ..).1 rfl).1) fun x => Lin.Map.mem_preimage.2 (res x)
  refine ⟨c, e, by simpa [HasValue, c], p, pol_proj (im ▸ w.disjoint) (fun y => Lin.Map.mem_image.2 ⟨_, ((e ..).1 rfl).1, rfl⟩) fun _ => ((e ..).1 rfl).2, ?_⟩
  exact rk_eq_zero.2 (le_bot_iff.1 (w.disjoint (poles_comp_le (exists_value (pol_one_sub p.le)).choose_spec)
    ((poles_le ..).trans ((val v).mono (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (res x))))))

variable [HasCopies L]

variable (v) in
theorem exists_complements (c : S.Countable) : ∃ Q : Class (Fib v), (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On Sᶜ X → Q (val v X)) ∧
    ∀ {ι : Type} [Finite ι] {Y : (Fib v).Sub ι}, Q Y → ∃ C, Neutral C ∧ On Sᶜ C ∧ IsCompl Y (val v C) := by
  obtain ⟨Ω, _, _, ⟨j⟩⟩ := Galois.exists_complete (Fib v)
  have h : Valuation.HasConstants (F := L) ⟨⟨j.toLax.comp (val v).toLax, by simp⟩, by simp [val_perm]⟩ (constants L) :=
    ⟨Integers.rich le_rfl, exchangeable_of_constants_le le_rfl, fun _ _ X Y x y => by simp [-Hom.map_sup, ← j.map_sup, ← val_sup v x y]⟩
  refine ⟨((old h.emb.range).preimage j).toClass ⊓ On Sᶜ, fun o => ⟨h.value_mem_overfield _, on_val v o⟩, fun {_ _ Y} y => ?_⟩
  obtain ⟨_, ⟨C, n, rfl⟩, (i : IsCompl (j Y) (j (val v C)))⟩ := (h.rich.range h.emb).exists_isCompl y.1
  obtain ⟨g, e, o⟩ : ∃ g, perm g Y = Y ∧ On Sᶜ (perm g C) := by
    obtain ⟨T, l, k, e⟩ := y.2
    obtain ⟨g, T', f, -, -, d, o⟩ := exists_perm_fresh k c C
    exact ⟨g, e g f, On.mono o (Set.union_subset l d.subset_compl_left)⟩
  refine ⟨perm g C, (neutral_perm g).2 n, o, ?_⟩
  rw [val_perm, ← e]
  exact isCompl_hom (.of_eq (j.eq_iff.1 (by simp [i.inf_eq_bot])) (j.eq_iff.1 (by simp [i.sup_eq_top]))) _

theorem Powers.exists_smith (ϖ : Powers v) (h : OverConsts P) {a : L.Map ι κ} (m : P.HasMap a) (s) : ∃ c, P.HasMap c ∧ ϖ.Smith s a c := by
  obtain ⟨S, n, off, const⟩ := h
  obtain ⟨Q, q, compl⟩ := exists_complements v n
  have := q (on_smul (ϖ s)⁻¹ (off m))
  obtain ⟨U, nu, ou, u⟩ := compl (Q.map (f := .fst) this); obtain ⟨W, nw, ow, w⟩ := compl (Q.comap (f := .inr) this)
  obtain ⟨c, e, z, p, q, r⟩ := exists_inverse _ u w
  obtain ⟨c, rfl⟩ : ∃ d, ϖ s • d = c := ⟨(ϖ s)⁻¹ • c, by simp⟩
  have e (y x) : c y = x ↔ x ∈ U ∧ y - a x ∈ W := by
    have k := e y ((ϖ s • (1 : L.Map ι ι)) x)
    rw [smul_mem_iff (by simp), ← Lin.Map.comp_apply, comp_smul, smul_comp, smul_inv_smul₀ (by simp)] at k
    exact (Lin.Map.isUnit_iff.1 (((ϖ.ne_zero s).isUnit.map Adic.Scalars.val).map (diag ι))).1.eq_iff.symm.trans k
  refine ⟨c, ?_, fun y => (e ..).2 ⟨((e ..).1 rfl).1, by simp⟩, by simpa using p.le, by simpa using q.le, by simpa [Powers.r] using r.le, z⟩
  have : c.graph = U.comap .snd ⊓ (Lin.Map.copair 1 (-a)).preimage W := by ext; simp [Lin.Map.mem_graph, e, sub_eq_add_neg]
  rw [Class.HasMap, this]; exact P.inf (P.comap (const nu ou)) ((Class.HasMap.copair .one m.neg).preimage (const nw ow))

theorem Powers.exists_smith_indep (ϖ : Powers v) (h : OverConsts P) {a : L.Map ι κ} (m : P.HasMap a) {X : L.Sub μ} (i : Indep a.graph X) (s) :
    ∃ c, P.HasMap c ∧ Indep c.graph X ∧ ϖ.Smith s a c := by
  obtain ⟨S, T, -, n, d, o, o'⟩ := i.exists_countable
  obtain ⟨c, m, k⟩ := ϖ.exists_smith (h.off n) (a := a) ⟨m, On.mono o d.subset_compl_right⟩ s
  exact ⟨c, m.1, Indep.symm ⟨T, o', m.2⟩, k⟩

end
end Maass.Reduction.ValuationRanks.Valuations
