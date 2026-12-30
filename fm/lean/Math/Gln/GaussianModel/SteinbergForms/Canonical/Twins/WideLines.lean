import Gln.GaussianModel.SteinbergForms.Canonical.Twins.FormsToJets

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Cover.Lengths (Reads value)
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {ι κ : Type} [Fintype ι] [Fintype κ]
  {S U : Set Site} {θ η γ δ b τ : ℝ} {u v w : Width} {σ : Scales} {B : Y.Pt → K.Sub ι} {N : ℕ}
set_option linter.unusedSectionVars false

theorem _root_.SteinbergForms.Canonical.Target.IsLine.exists_line (h : X.IsLine w η B) (a : Fam Y U B) (u : U.Countable) (s : S.Countable) (d : Disjoint S U)
    (l : Y.sites ⊆ S) (p : 0 < η) : ∃ (V A : _) (_ : Line X V A (w + fun _ => 2 * η) (1 + η) η), Disjoint S V ∧ U ⊆ V ∧ B ≤ A ∧
      (Y.gauss.mean fun y => exc (A y) (B y)) ≤ 2 * η := by
  obtain ⟨m, L, χ, κ, _, f, fit, apart, le, r, range, near⟩ := h
  obtain ⟨T, t, o⟩ := exists_on f.graph
  have c := t.union (Set.countable_iUnion fun j => (L j).countable)
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint u c s d
  obtain ⟨e, e₀, small⟩ := exists_pos_mul_lt p (Fintype.card κ * m)
  obtain ⟨δ, δ₀, low⟩ := (eventually_all.2 fun j => X.near (fit j) e₀).exists_gt
  replace off := d.union_right off
  have sub j : ((L j).move g).sites ⊆ U ∪ g '' (T ∪ ⋃ j, (L j).sites) := (Set.image_mono fun _ m => .inr (Set.mem_iUnion_of_mem j m)).trans Set.subset_union_right
  have of : On (U ∪ g '' (T ∪ ⋃ j, (L j).sites)) ((perm g).onMap f).graph := by rw [← Hom.map_graph]; exact On.inr (On.image (On.inl o) g)
  refine ⟨_, fun y => ((perm g).onMap f).preimage ((Finset.univ.sup fun j => ((L j).move g).K (X.pt y) ((χ j).lower δ)).pow _) ⊔ B y,
    ⟨fun j => (L j).move g, χ, δ, _, ⊤, _, u.union (c.image g), ((((Fam.finsetSup fun j _ =>
      (X.fam (X.move (X.lower (fit j) δ) g) (off.mono l (sub j))).mono (sub j)).pow.comap _).inf (.const of (off.mono_left l))).map _).sup a.inl,
    fun j => X.move (fit j) g, fun _ _ h => (Set.disjoint_image_iff g.injective).2 (apart h), δ₀, sub, le_rfl, of, Class.top _,
    fun i => by simp [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith [le i], (le · |>.2), by simpa,
    by simpa [Hom.map_finsetInf] using (perm g).mono range, fun _ => le_sup_left⟩, off, by simp, fun _ => le_sup_right, ?_⟩
  refine (Y.gauss.mean.mono (g := fun y => η + exc (f.preimage ((Finset.univ.sup fun j => (L j).K (X.pt y) (χ j)).pow _)) (B y)) fun y => ?_).trans
    (by rw [Weight.map_add, mean_const]; linarith)
  simp only [Stalk.move_K]
  rw [excess_sup_self₆, ← Hom.map_finsetSup, ← Lax.map_pow, ← Hom.map_preimage]; nth_rw 1 [← On.fixed (a.on y) fix]
  have k (s : Finset (Fin m)) : exc (s.sup fun j => (L j).K (X.pt y) ((χ j).lower δ)) (s.sup fun j => (L j).K (X.pt y) (χ j)) ≤ s.card * e := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ h => grw [Finset.sup_cons, Finset.sup_cons, excess_sup_sup, h, excess_le_dist₂, low, Finset.card_cons]; push_cast; linarith
  grw [HodgeMetricFramesVote.excess_perm₃, excess_triangle₄ _ (f.preimage ((Finset.univ.sup fun j => (L j).K (X.pt y) (χ j)).pow _)), f.excess_preimage_le₄, excess_pow, k, ← small]
  simp [mul_assoc]

def Line.pack (ℓ : Line X U B w b τ) {f : K.Map Unit ι} {Q : K.Sub Unit} {τ'} (s : S.Countable) (d : Disjoint (Y.sites ∪ U) S) (d' : Disjoint Y.sites U)
    (of : On S f.graph) (oQ : On S Q) (l : f.range ≤ Q.pow ι) (k : τ ≤ τ') : Line X (U ∪ S) (fun y => f.preimage (B y)) w (rk Q * b) τ' where
  __ := ℓ
  E := ℓ.E ⊓ Q.pow _
  f := ℓ.f.comp f
  countable := ℓ.countable.union s
  fam := ((ℓ.fam.inl.comap _).inf (.const (On.inr of) (by sites))).map _
  subset := ℓ.subset.trans (by simp)
  on_f := Class.HasMap.comp (P := On _) (On.inl ℓ.on_f) (On.inr of)
  on_E := by have := ℓ.on_E; have := ℓ.subset; sites
  peak_le i := (ℓ.peak_le i).trans k
  rk_le := by have := ℓ.on_E; rw [rk_inf_pow (by sites)]; have := rk_nonneg Q; linear_combination rk Q * ℓ.rk_le
  range_le := by have := ℓ.on_f; grw [Lin.Map.range, Lin.Map.image_comp, show f.image ⊤ ≤ _ from l, HodgeMetricFramesVote.image_pow (by sites), ℓ.range_le, inf_right_comm]
  le y := by grw [Lin.Map.preimage_comp, ℓ.le]

theorem Reader.length_eq_probe_of_disjoint_sites (r : Reader X) (a : Fam Y U B) (u : U.Countable) {M} (i : M ≤ ball 0) (d : Disjoint r.R.sites U := by sites)
    (o : Lies r.R.sitesᶜ M := by sites) : r.length θ B M = rk r.pack.Q * probe Y r.E θ B M (lat (Y.frame r.D)) := by
  have q := r.on_Q; have := r.subset; have := a.reads.on u a.on; have := Lies.act (lies_lat.2 (Y.on_frame r.D)) (Y.gauss.on_jet r.D r.E)
  have v := r.thick
  rw [length, act_wide r.on_ρ, r.ρ_ball, probe]
  generalize (Y.gauss.jet r.D r.E).act _ = V at *
  have e : M ⊡ (lat r.pack.Q • V) = M ⊡ V ⊓ (sub r.pack.Q).pow _ := by
    rw [lat_smul, product_inf, ← Lax.map_pow, product_sub, tens, Hom.map_inf, ← inf_assoc, Lax.map_left, inf_eq_left.2 (product_le_left_span M V)]; ext; simp
  rw [e, dep_inf_pow q, dep_eq (by grw [v, product_ball, i]; simp), Lax.map_left]

theorem Reader.length_pack (r : Reader X) (a : Fam Y U B) (u : U.Countable) {f : K.Map Unit ι} {Q : K.Sub Unit} (of : On r.R.sitesᶜ f.graph)
    (oQ : On (r.R.sites ∪ U)ᶜ Q) (e : f.act (ball 0) = lat (Q.pow ι)) : rk Q * r.length θ B (ball 0) ≤ r.length θ (fun y => f.preimage (B y)) (ball 0) := by
  have := r.subset; have := a.reads.on u a.on; have o := Lies.act (lies_ball _ 0) r.on_ρ
  have k : Reads Y (fun y => f.preimage (B y)) (f.preimage _) := ((a.reads.comap _).inf (.const (by sites))).map _
  have i : (f.left (Fin (Y.dim r.E))).act (ball 0) ≤ ball 0 := by grw [← ball_left, ValuedField.act_left, e, lat_le_ball, ball_left]
  have q : (wide ι r.ρ).act (ball 0) ⊓ (sub Q).pow _ = (f.left _).act ((wide Unit r.ρ).act (ball 0)) := by
    rw [wide_ball, act_wide r.on_ρ, act_product _ _ _ o, e, lat_product]; ext; simp; tauto
  rw [length, length, ← dep_inf_pow oQ (by rw [wide_ball]; sites), q, dep_act i (r.jet_le_ball le_rfl), k.value_eq, ← preact_sub, ← preact_left]
  gcongr; simp

theorem Row.le_testValue {e l a c z z'} (h : Row σ U θ e l u v w a c B) (packs : X.Packs σ.div) (d : Disjoint Y.sites U) (pos : 0 < θ) (z₀ : Width.Pos z)
    (le : u + v ≤ z) (le' : w + u ≤ z') : l - rk (Y.frame (σ.div z')) * e ≤ probe Y (σ.div z') θ B (ball 0) (lat (Y.frame (σ.div z))) := by
  obtain ⟨p, off⟩ := packs z z₀ U h.countable
  obtain ⟨M, i, -, -, k⟩ := h.exists_module p off pos le le' 0 (Class.top _)
  grw [i, Reader.length_eq_probe_of_disjoint_sites _ h.fam h.countable le_rfl (p.sites_eq ▸ d.union_left off.symm), dep_of_le (by simp [Lin.Map.submodulePreimage]), sub_zero] at k
  exact le_of_mul_le_mul_left k (pos_of_mul_pos_left (Scales.unit_eq p ▸ p.R.unit_pos) (σ.unit_pos Y).le)

theorem exists_rk_off (s : S.Countable) {r : ℝ} (p : 0 ≤ r) (l : r ≤ 1) : ∃ Q : K.Sub Unit, On Sᶜ Q ∧ rk Q = r :=
  have ⟨Q, _, o, e, _⟩ := exists_hall_matrix_len (K := K) (r := r) Unit s (by simpa) one_pos; ⟨Q, o, e⟩

theorem toMap_le {a : Matrix κ ι (Bop K)} (h : ∀ k i, (a k i).lattice ≤ ball 0) : (toMap a).act (ball 0) ≤ ball 0 :=
  act_le_iff.2 fun x m => (mem_preact _).2 <| mem_ball_iff.2 fun k => by
    convert sum_mem (t := .univ) fun i _ => h k i ((mem_act _).2 ⟨_, mem_ball_iff.1 m i, rfl⟩); simp [Bop.onMap_toMap_apply]

theorem exists_sites {J : Type} [Finite J] {f : J → Y.Pt → Bop K} (h : ∀ j, (σ.chart Y).IsForm v (f j)) :
    ∃ U : Set Site, U.Countable ∧ Disjoint Y.sites U ∧ ∀ j y, (f j y).On U :=
  have ⟨S, c, o⟩ := Y.exists_sites fun j => ⟨_, (h j).1.mem⟩
  ⟨S \ Y.sites, c.mono Set.sdiff_subset, Set.disjoint_sdiff_right, fun j y => (o j y).inter ((h j).2 y)⟩

section
variable {q c : Y.Pt → Bop K} {t a : Fin N → Y.Pt → Bop K} {A B : Y.Pt → K.Sub (Fin N)} (h : (σ.chart Y).IsLine θ η w q c t a B)

abbrev rowAt (a : Fin N → Y.Pt → Bop K) (y) := toMap ((Matrix.of fun _ : Unit => a).map (· y))
abbrev scalarAt (N) (c : Y.Pt → Bop K) (y) := toMap ((Matrix.diagonal fun _ : Fin N => c).map (· y))

include h

theorem narrow (k i : Fin N) : (σ.chart Y).IsForm (fun _ => η) (Matrix.diagonal (fun _ => c) k i) := by
  rw [Matrix.diagonal_apply]; split
  exacts [h.narrow.1, ⟨⟨zero_mem _, .of_forall fun _ => by simp; positivity⟩, .zero⟩]

theorem integral : ∀ᶠ y in Y.gauss.mean.ae, (rowAt t y).act (ball 0) ≤ ball 0 ∧ (scalarAt N c y).act (ball 0) ≤ ball 0 ∧
    (rowAt a y - (Bop.val (q y)).comp ((rowAt t y).comp (scalarAt N c y))).act (ball 0) ≤ ball 0 := by
  filter_upwards [(valued (narrow h)).1, (valued (a := .of fun _ : Unit => a) fun _ => h.form).1] with y ic ia
  have it : (rowAt t y).act (ball 0) ≤ ball 0 := toMap_le fun _ => (h.integral y).2
  exact ⟨it, ic, (act_sub_le ..).trans (sup_le ia (by grw [act_comp, act_comp, scalarAt, ic, it]; exact (h.integral y).1))⟩

theorem error_le : (Y.gauss.mean fun y => dep θ ((rowAt a y - (Bop.val (q y)).comp ((rowAt t y).comp (scalarAt N c y))).act (ball 0)) ⊥) ≤ η := by
  refine le_trans (Y.gauss.mean.mono (fun y => ?_) (by fun_prop) (FilledFibreForms.bdd_len_inf_ball ..)) h.near
  rw [dep, sup_bot_eq]
  refine len_mono_left (inf_le_inf (le_of_eq ?_) (ball_le_ball (by simp))) _
  congr 1; ext x u
  have e : scalarAt N c y x = fun i => Bop.val (c y) (fun _ => x i) () := funext fun i => by
    rw [Bop.toMap_apply, Finset.sum_eq_single i] <;> simp +contextual [eq_comm (a := i)]
  simp [e, Bop.toMap_apply, show rowAt t y _ = ∑ i, Bop.val (t i y) fun _ => Bop.val (c y) (fun _ => x i) () by ext; simp [Bop.toMap_apply]; rfl]

theorem row (g : (σ.chart Y).Generates θ γ δ w a) (one : 1 ≤ θ) (z : w.Pos) (δ₀ : 0 < δ) (k : Fam Y U A) (u : U.Countable) (oa : ∀ i y, (a i y).On U)
    (oc : ∀ y, (c y).On U) (near : (Y.gauss.mean fun y => exc (A y) (B y)) ≤ 2 * η) (X : Target Y) :
    Row σ U θ (4 * η * θ) (θ * (X.G.vol (w + fun _ => δ) - γ) * σ.unit Y) (fun _ => δ) (fun _ => η) w (.of fun _ => a) (.diagonal fun _ => c) A := by
  have θ₀ : 0 ≤ θ := by positivity
  refine ⟨u, k, fun _ => h.form, narrow h, fun _ => oa, fun k i y => by rw [Matrix.diagonal_apply]; split; exacts [oc y, .zero], ?_, ?_⟩
  · rw [← le_div_iff₀ (σ.unit_pos Y), ← mul_div_cancel_left₀ (X.G.vol _) (σ.unit_pos Y).ne', ← σ.rk_frame X (w := w + fun _ => δ) fun i => add_pos (z i) δ₀]; exact g
  have x := error_le h
  have y := Y.gauss.mean.mono fun y => (excess_triangle₄ (A y) (B y) (rowAt t y).ker).trans (add_le_add le_rfl ((excess_le_dist₂ ..).trans_eq (dist_comm ..)))
  have z : (Y.gauss.mean fun y => dist (rowAt t y).ker (B y)) ≤ η := h.kernel
  have : 0 ≤ η := (Y.gauss.mean.nonneg fun _ => dist_nonneg).trans z
  refine (Y.gauss.mean.mono_ae ((integral h).mono fun y i => dep_kernel θ₀ (h.integral y).1 i.1 i.2.1 i.2.2 (A y))).trans ?_
  rw [Weight.map_add] at y ⊢
  rw [Weight.const_mul]; linear_combination x + θ * (y + z + near) + η * one

theorem mean_values (p : 0 ≤ θ) (H I : Y.Pt → K.Mod Unit) :
    (Y.gauss.mean fun y => dep θ ((scalarAt N c y).act (ball 0 ⊓ (rowAt a y).submodulePreimage (ball θ ⊔ H y))) ((rowAt t y).submodulePreimage (ball θ ⊔ I y))) ≤
      (Y.gauss.mean fun y => dep θ (H y) ((Bop.val (q y)).act (ball 0 ⊓ I y))) + 2 * η := by
  refine (Y.gauss.mean.mono_ae ((integral h).mono fun y i => dep_values p (h.integral y).1 i.1 i.2.1 i.2.2 (H y) (I y))).trans ?_
  have : θ - η ≤ Y.gauss.mean fun y => dep θ ((Bop.val (q y)).act (ball 0)) ⊥ := h.unit.trans_eq <| Y.gauss.mean.congr fun y => by
    rw [FilledFibreForms.lenIn_eq ((h.integral y).1.trans (ball_le_ball (by simp))), dep_eq (M := (Bop.val (q y)).act _) (h.integral y).1, sup_bot_eq]; rfl
  rw [Weight.map_add, Weight.map_add, Weight.map_sub, mean_const]; linarith [error_le h]
end

variable (X σ) in
def Pure : Prop := ∀ w : Width, w.Pos → ∀ γ > 0, ∀ δ ∈ Set.Ioc 0 1, ∃ N, ∀ θ ≥ 1, ∀ η > 0, ∀ S : Set Site, S.Countable → ∃ (U q c t a : _) (B : Y.Pt → K.Sub (Fin N)),
  Set.Countable U ∧ Disjoint S U ∧ Fam Y U B ∧ X.IsLine w η B ∧ (σ.chart Y).IsLine θ η w q c t a B ∧ (σ.chart Y).Generates θ γ δ w a

theorem Pure.wide (h : Pure X σ) (packs : X.Packs σ.div) : Wide X σ.div := fun u e ⟨e₀, e₁⟩ => by
  obtain ⟨C, -, ratio⟩ := X.G.exists_vol_add_le (u - fun _ => 3 * e / 8)
  obtain ⟨W, one, big⟩ := ((eventually_ge_atTop 1).and (eventually_ge_atTop (C / e))).exists
  have w₀ : Width.Pos fun _ => W := fun _ => by positivity
  set z : Width := (fun _ => W) + fun _ => e / 2
  have z₀ : z.Pos := fun _ => by dsimp [z]; positivity
  have c₀ := X.G.vol_pos z₀
  obtain ⟨N, h⟩ := h _ w₀ (e / 4 * X.G.vol z) (by positivity) _ ⟨half_pos e₀, by linarith⟩
  refine ⟨σ.div z, _, c₀, 1 / (N + 1) * (1 + e / 16), by positivity, fun θ θ₁ S s => ?_⟩
  replace s := s.union Y.countable
  obtain ⟨U, q, c, t, a, B, cU, dU, fam, line, h, g⟩ := h θ θ₁ (e / 16) (by positivity) _ s
  obtain ⟨V, A, ℓ, dV, -, -, near⟩ := line.exists_line fam cU s dU (by simp) (by positivity)
  obtain ⟨Ua, ca, da, oa⟩ := exists_sites h.form
  obtain ⟨Uc, cc, dc, oc⟩ := exists_sites fun _ : Unit => h.narrow.1
  have row := row h g θ₁ w₀ (half_pos e₀) ℓ.fam.inl (ℓ.countable.union (ca.union cc)) (fun i y => (oa i y).mono (by sites)) (fun y => (oc () y).mono (by sites)) near X
  obtain ⟨Q, oQ, rQ⟩ := exists_rk_off (K := K) (s.union ℓ.countable) (r := 1 / (N + 1)) (by positivity) (by simp [inv_le_one_iff₀])
  obtain ⟨f, -, of, -, -, -, eq⟩ := exists_basis Unit (M := lat (Q.pow (Fin N))) (by within) (by simp [rQ]; field_simp; simp) (s.union ℓ.countable)
  obtain ⟨T, lT, cT, oT⟩ := On.exists_countable of
  obtain ⟨T', lT', cT', oT'⟩ := On.exists_countable oQ
  refine ⟨_, _, _, rQ ▸ ℓ.pack (cT.union cT') (by sites) (by sites) (On.inl oT) (On.inr oT') (by simpa using congr(span $eq).le) (by linarith), by sites, ?_,
    fun {v} p lt _ l => ⟨(Scales.reader p z).thick, Scales.size_eq p z₀, ?_⟩⟩
  · have k : z.least = W + e / 2 := by simp [z, Width.least]
    have := (abs_le.1 (ratio z (by linarith))).2.trans ((div_le_iff₀ (by linarith)).2 (show C ≤ e * _ by rw [div_le_iff₀ e₀] at big; nlinarith))
    rw [sub_le_iff_le_add', div_le_iff₀ c₀] at this
    convert this using 2; ext; simp [z]; ring
  have x := row.le_testValue (z := v) packs (by sites) (by positivity) (fun i => e₀.trans (lt i)) (fun i => by simp; linarith [lt i]) le_rfl
  change (Scales.reader p z).R.sites ⊆ S at l
  refine le_trans ?_ ((Scales.reader p z).length_pack ℓ.fam ℓ.countable (by sites) (by sites) eq)
  have := rk_nonneg p.Q; have := σ.unit_pos Y
  grw [Reader.length_eq_probe_of_disjoint_sites _ ℓ.fam ℓ.countable le_rfl, rQ, ← x, σ.rk_frame X z₀, Scales.unit_eq p]
  have k : (1 - e) * (1 + e / 16) ≤ 1 - e / 2 := by nlinarith only [e₀]
  linear_combination rk p.Q * σ.unit Y * X.G.vol z * θ * (1 / (N + 1 : ℝ)) * k

end SteinbergForms.Canonical.PairedFactors
