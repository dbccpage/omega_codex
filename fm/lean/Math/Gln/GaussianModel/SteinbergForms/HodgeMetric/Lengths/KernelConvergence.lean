import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FramesInCopies
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.KernelDetermination
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.OperatorMatrices
import Gln.GaussianModel.MaassForms.RichFields.Hall

noncomputable section

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hall Filter Topology Lin.Sub Variety SteinbergForms.Frame

variable {K : Lin} [Tensor K] {P ι κ J : Type} [Finite ι] [Finite κ] {G : DimGroup} [MulAction G P] {A U : Set Site} {R : K.Sub κ} {X X' N : K.Sub Unit}
  {M : Frame K G P} {f : K.Sub Unit → K.Sub κ}

theorem tendsto_excess₂ {l : Filter J} {X X' : J → K.Sub ι} {Z Z'} (a : Tendsto X l (𝓝 Z)) (b : Tendsto X' l (𝓝 Z')) :
    Tendsto (fun j => exc (X j) (X' j)) l (𝓝 (exc Z Z')) :=
  (((continuous_excess₃ continuous_fst continuous_snd).tendsto (Z, Z')).comp (a.prodMk_nhds b) :)

namespace Carries

variable (h : Carries U R M f)
include h

theorem anti (l : A ⊆ U) : Carries A R M f :=
  have ⟨ι, _, W, Θ, w, o, k⟩ := h.out; ⟨h.disjoint.mono_left l, ι, ‹_›, W, Θ, On.mono w (by gcongr), On.mono o (by gcongr), k⟩

theorem le (X) : f X ≤ R := by obtain ⟨ι, _, W, Θ, -, -, k, rfl⟩ := h.out; exact k.relImage_le
theorem space : f M.space = R := by obtain ⟨ι, _, W, Θ, -, -, k, rfl⟩ := h.out; exact k.relImage_source

theorem off (l : A ⊆ U) (x : On M.sites X) : On Aᶜ (f X) := by
  obtain ⟨d, ι, _, W, Θ, w, o, -, rfl⟩ := h.anti l; beta_reduce; sites

theorem inf (X X') : f (X ⊓ X') = f X ⊓ f X' := by
  obtain ⟨ι, _, W, Θ, -, -, k, rfl⟩ := h.out
  simp only [← k.relImage_inf bot_le, ShareLe.pow_inf, ← inf_inf_distrib_left]

theorem mono (l : X ≤ X') : f X ≤ f X' := inf_eq_left.1 (by rw [← h.inf, inf_eq_left.2 l])

theorem sup (l : X ≤ M.space) (o : On (U ∪ M.sites) X) (q : On (U ∪ M.sites) X') : f (X ⊔ X') = f X ⊔ f X' := by
  obtain ⟨ι, _, W, Θ, w, -, k, rfl⟩ := h.out
  simp only [inf_pow_sup (On.indep_compl o w).symm (On.indep_compl q w).symm]
  exact k.relImage_sup (inf_le_inf_left _ fun _ m => mem_pow.2 fun i => l (mem_pow.1 m i)) _

theorem inf_pow (n : On U N) (X) : f (X ⊓ N) = f X ⊓ N.pow κ := by
  obtain ⟨ι, _, W, Θ, -, o, k, rfl⟩ := h.out
  simp only [ShareLe.pow_inf, ← inf_assoc, Maass.Copying.iso_inf_pow k (On.indep_compl n o).symm]

theorem rk_eq (l : X ≤ M.space) (o : On (U ∪ M.sites) X) : rk (f X) = rk X * (rk R / rk M.space) := by
  nth_rw 1 [← h.space]
  obtain ⟨ι, _, W, Θ, w, -, k, rfl⟩ := h.out
  simp only [k.rk_relImage, ← inf_inf_distrib_left, ← ShareLe.pow_inf, inf_eq_left.2 l, inf_idem, excess_bot₂, rk_bot,
    rk_inf_pow (On.indep_compl o w).symm, rk_inf_pow (On.indep_compl (On.inr M.on_space) w).symm]
  have := M.rk_pos; field_simp; ring

theorem exists_frame [Complete K] [IsRich K] (a : A.Countable) (ne : 0 < rk R) (p : MultipliedEmbedding A R) (l : p.sites ⊆ U) : ∃ F, M.IsCopy F ∧ F.space = p.app R ∧
    (∀ x ψ, F.K x ψ = p.app (f (M.K x ψ))) ∧
      ∀ T : Frame K G P, T.sites ⊆ U → Disjoint (A ∪ p.sites) T.sites → Disjoint F.sites T.sites ∧ ∀ ψ, F.D T ψ = p.app (f (M.D T ψ)) := by
  obtain ⟨ι, _, W, Θ, w, o, iso, eq⟩ := h.out
  have d := h.disjoint
  obtain ⟨B, sub, b, oB⟩ := On.exists_countable (Class.prod _ (On.mono w (by simp)) o)
  have w' : On B W := by simpa using Class.map _ (f := .fst) oB
  have o' : On B Θ := by simpa using Class.map _ (f := .snd) oB
  have on {X V} (x : On V X) : On (B ∪ V) (f X) := eq ▸ Class.relImage _ (On.inl o') (Class.inf _ (On.inl w') (Class.pow _ (On.inr x)))
  have r {X} (le : X ≤ M.space) (x : On ((U ∪ M.sites) \ p.sites) X) : rk (p.app (f X)) = rk X * (rk R / rk M.space * rk p.Q) := by
    rw [p.rk_app (h.le X) (On.mono (on x) (by venn l sub)), h.rk_eq le (On.mono x Set.sdiff_subset), mul_assoc]
  have pos := p.pos; have := M.rk_pos
  let F := M.push (p.app <| f ·) (by positivity) ((a.union p.countable).union (b.union M.countable)) (fun _ x => p.on_app (On.inr (on x)))
    (fun _ _ => by rw [h.inf, p.app_inf (h.le _) (h.le _)]) fun _ le x => r le (On.mono x (by venn l d))
  have sp : F.space = p.app R := congrArg p.app h.space
  have copy : M.IsCopy F := .of_sends rfl fun _ _ E δ q => by
    have e : rk W * rk M.space = rk R := by simpa [rk_bot, rk_inf_pow (On.indep_compl (On.inr M.on_space) w).symm] using iso.rk_sub
    have n : (0 : ℝ) < Nat.card ι := (pos_of_mul_pos_left (e ▸ ne) this.le).trans_le (rk_le_card W)
    have := (Nat.card_pos_iff.1 (Nat.cast_pos.1 n)).1
    obtain ⟨Φ, k, -⟩ := (rich_top (Ω := K)).packings ι
    obtain ⟨g, off⟩ := exists_on_compl ((a.union p.countable).union (b.union M.countable)) Φ
    replace k := k.perm g
    generalize perm g Φ = Φ at *
    have oq := p.on_Q; have om := p.on_map; have ob := Class.packBase _ off
    have ow : On (M.sites ∪ p.sites)ᶜ (pack Φ W) := Class.pack _ (by sites) (On.mono w (by venn l))
    have rq : rk (pack Φ W ⊓ p.Q) = rk R / rk M.space / Nat.card ι * rk p.Q := by
      rw [Indep.rk_inf (by sites), k.rk_pack (by sites), ← e]; field_simp
    refine ⟨pack Φ W ⊓ p.Q, packBase Φ, Maass.Copying.rk_pos.1 (by rw [rq]; positivity), by simp only [rq, k.rk_base, F, push_unit]; ring,
      fun t => ⟨by have := M.on_term t; have := d.mono_left l; sites, On.indep_compl (F.on_term t) ob⟩, p.map.graph.relComp (Θ.relComp Φ.relSymm), trivial, fun j => ?_⟩
    have t : F.term (E j) = p.app (f (M.term (E j))) := by cases E j <;> simp [F, ← eq, iso.relImage_kernel]
    have x := M.on_term (E j)
    beta_reduce
    rw [t, ← p.app_inf_pow (On.inr (on x)) ob, dist_eq_zero.2]
    · rw [rq]; positivity
    generalize M.term (E j) = X at *
    rw [relImage_relComp, relImage_relComp, MultipliedEmbedding.app, ← eq, ← Maass.Copying.iso_inf_pow iso (by sites), ← Maass.Copying.iso_inf_pow iso (On.indep_compl (On.mono oq l) o).symm,
      relImage_relSymm, relPreimage, inf_comm _ Φ, ← unpack, inf_left_comm, ← Twigs.pow_unit (X ⊓ p.Q), k.packs.unpack_inf_pow (by sites), k.packs.unpack_pack,
      ShareLe.pow_inf, Lin.Map.image]
    congr 2; ac_rfl
  refine ⟨F, copy, sp, fun _ _ => rfl, fun T t apart => ?_⟩
  have d' : Disjoint F.sites T.sites := apart.union_left (by venn t sub d)
  have mul {X N} (x : On M.sites X) (n : On T.sites N) : p.app (f (X ⊓ N)) = p.app (f X) ⊓ N := by
    rw [h.inf_pow (On.mono n t), p.app_inf_pow (On.inr (on x)) (On.compl n d')]
  have both {X N : K.Sub Unit} (x : On M.sites X) (n : On T.sites N) : On (M.sites ∪ T.sites) (X ⊓ N) := Class.inf _ (On.inl x) (On.inr n)
  refine ⟨d', fun ψ => .symm (eq_of_le_of_rk_le (le_D.2 ⟨(p.mono (h.mono (M.D_le T ψ))).trans (mul M.on_space T.on_space).le, fun x α β i => ?_⟩) ?_)⟩
  · have a := both (M.on_K x α) T.on_space; have b := both M.on_space (T.on_K x β)
    refine (p.mono (h.mono (M.D_le_box T x i))).trans_eq ?_
    rw [box, h.sup (inf_le_of_left_le (M.K_le ..)) (On.mono a (by venn t)) (On.mono b (by venn t)),
      p.app_sup (On.mono (on a) (by venn l sub d apart)) (On.mono (on b) (by venn l sub d apart)), mul (M.on_K ..) T.on_space, mul M.on_space (T.on_K ..)]
    rfl
  have e := (copy.pair (.refl T) (d.mono_left t).symm d').rk_eq (X := M.D T ψ) (Y := F.D T ψ) (by same_expr)
  simp only [joint_pair, Twigs.pow_unit, inf_eq_left.2 (D_le ..), Fin.prod_univ_two] at e
  rw [r (M.D_le_left ..) (On.mono (M.on_D ..) (by venn t l d apart)), (div_eq_iff (mul_pos F.unit_pos T.unit_pos).ne').1 e]
  have := M.unit_pos; have := T.unit_pos
  simp [F]; field_simp; rfl

end Carries

variable [Complete K] [IsRich K] {S : Variety K G P}

theorem exists_carries (u : U.Countable) (d : Disjoint U M.sites) (r : On Uᶜ R) {W : K.Sub ι} {Δ : K.Sub (ι ⊕ κ)} (w : On (U ∪ M.sites)ᶜ W) (o : On Uᶜ Δ)
    (l : rk W * rk M.space ≤ rk R) : ∃ f, Carries U R M f ∧
      ∀ X ≤ M.space, dist (f X) (Δ.relImage (W ⊓ X.pow ι)) ≤ 2 * exc R (Δ.relImage (W ⊓ M.space.pow ι)) + 3 * rk (Δ.relImage ⊥) := by
  obtain ⟨k, large⟩ := exists_nat_ge (rk R / rk M.space - rk W)
  obtain ⟨W', -, w', e⟩ := Twigs.exists_rk_off (K := K) (a := Fin k) rich_top (u.union M.countable) (sub_nonneg.2 ((le_div_iff₀ M.rk_pos).2 l)) (by simpa using large)
  replace w := Class.prod _ w w'
  have same (X : K.Sub Unit) : (Δ.relComp (relOfMat .fst)).relImage (W.prod W' ⊓ X.pow _) = Δ.relImage (W ⊓ X.pow ι) := by
    rw [show W.prod W' ⊓ X.pow _ = (W ⊓ X.pow _).prod (W' ⊓ X.pow _) by ext; simp; tauto]; simp
  obtain ⟨Θ, -, iso, near⟩ := Maass.Copying.exists_iso rich_top (Δ := Δ.relComp (relOfMat .fst)) (M := W.prod W' ⊓ M.space.pow _) (M' := R) trivial trivial trivial
    (by rw [rk_inf_pow (On.indep_compl (On.inr M.on_space) w).symm]; simp [e, M.rk_pos.ne'])
  obtain ⟨g, fix, off⟩ := exists_perm_off u (Class.prod _ (Class.prod _ r o) (Class.inf _ (On.mono w (by simp)) (Class.pow _ (On.compl M.on_space d)))) Θ
  have a : perm g R = R := by simpa using congr(($fix |>.map .fst).map .fst)
  have b : perm g Δ = Δ := by simpa using congr(($fix |>.map .fst).map .snd)
  have c : perm g (W.prod W' ⊓ M.space.pow _) = W.prod W' ⊓ M.space.pow _ := by generalize W.prod W' ⊓ _ = B at fix; simpa using congr($fix |>.map .snd)
  refine ⟨_, ⟨d, _, inferInstance, _, _, w, off, by simpa only [a, c, Lax.map_bot] using iso.hom (perm g).toHom, rfl⟩, fun X l => ?_⟩
  have := near (perm g⁻¹ (W.prod W' ⊓ X.pow _)) (((perm g⁻¹).mono (c.ge.trans' (inf_le_inf_left _ fun _ m => mem_pow.2 fun i => l (mem_pow.1 m i)))).trans_eq (perm_inv_perm ..))
  rw [same, ← (perm g).dist_eq] at this
  simp only [Hom.map_relImage, perm_perm_inv, Hom.map_relComp, Hom.map_relOfMat, b, same] at this
  simpa using this

theorem below_of_D {l : Filter J} {F F' : J → Frame K G P} (m : M ∈ S.frames) (c : ∀ j, M.IsCopy (F j) ∧ (F j).space = N) (c' : ∀ j, M.IsCopy (F' j) ∧ (F' j).space = N)
    (a : A.Countable) (h : ∀ T α, Disjoint A T.sites → S.Fits M α → S.Fits T α → (∀ᶠ j in l, Disjoint (F j).sites T.sites ∧ Disjoint (F' j).sites T.sites) ∧
      Tendsto (fun j => dist ((F j).D T α) ((F' j).D T α)) l (𝓝 0)) (ψ) : Below l F F' ψ := by
  refine Below.of_small S.nhd_mem (fun ψ small ε e => ?_) ψ
  obtain ⟨T, f, -, d⟩ := S.exists_fits_off a small 0
  have w := G.vol_pos M.width_pos; have u := T.unit_pos
  have e' : 0 < ε / 4 * G.vol M.width := by positivity
  obtain ⟨δ, p, low⟩ := ψ.exists_lower_area e'
  obtain ⟨χ, out, -, -, high⟩ := ψ.exists_outside univ_mem e'
  obtain ⟨α, a, b, ⟨a', b', margin'⟩, z, margin⟩ := ((S.thin_fits m).and ((S.thin_fits f.mem).and
    ((Cell.tendsto_star_thin.eventually ((S.thin_fits m).and ((S.thin_fits f.mem).and out.margin_left))).and
      (Cell.thin_ne_zero.and (ψ.inside_lower p).margin_left)))).exists
  obtain ⟨η, q, large⟩ := α.exists_lower_area (half_pos (Cell.area_pos.2 z))
  have r : 0 < (α.lower η).area := by linarith [Cell.area_pos.2 z]
  replace h := h T α d.symm a b
  filter_upwards [h.1, h.2.eventually_le_const (show 0 < ε / 2 * (T.unit * (α.lower η).area) by positivity)] with j o near x
  have fits {T V φ} (f : S.Fits T φ) (c : T.IsCopy V) : S.full.Fits V φ := ⟨⟨T, f.mem, c⟩, f.small, f.wide.trans c.width.ge⟩
  have k := le_of_mul_le_mul_right ((excess_kernel_mul_le (fits f (.refl _)) (fits a' (c j).1) (fits b' (.refl _)) (fits a (c' j).1) (fits b (.refl _)) o.1 o.2
    ((c j).2.trans (c' j).2.symm) (α.inside_lower q) margin' margin x).trans ((excess_le_dist₂ ..).trans near)) (mul_pos u r)
  have step {F ψ χ} (c : M.IsCopy F) (l : ψ ≤ χ) (k : χ.area - ψ.area ≤ ε / 4 * G.vol M.width) : exc (F.K x ψ) (F.K x χ) ≤ ε / 4 := by
    have := F.unit_pos
    grw [F.exc_le x l, k, mul_left_comm, ← c.width, ← F.rk_space, rk_le_one, mul_one]
  linarith [excess_triangle₄ ((F j).K x ψ) ((F j).K x χ) ((F' j).K x ψ), excess_triangle₄ ((F j).K x χ) ((F' j).K x (ψ.lower δ)) ((F' j).K x ψ),
    step (c j).1 out.le (by linarith), step (c' j).1 (ψ.inside_lower p).le (by linarith)]

theorem exists_limit_frame {l : Filter J} [l.NeBot] {F : J → Frame K G P} {Z : P → Cell G → K.Sub Unit} (c : ∀ᶠ j in l, M.IsCopy (F j) ∧ (F j).space = N)
    (t : ∀ x ψ, Tendsto (fun j => (F j).K x ψ) l (𝓝 (Z x ψ))) (a : A.Countable) (n : On A N) (o : ∀ x ψ, On A (Z x ψ)) :
    ∃ V, M.IsCopy V ∧ V.sites = A ∧ V.space = N ∧ V.K = Z ∧
      ∀ T : Frame K G P, Disjoint A T.sites → (∀ᶠ j in l, Disjoint (F j).sites T.sites) → ∀ ψ, Tendsto (fun j => (F j).D T ψ) l (𝓝 (V.D T ψ)) := by
  have w := G.vol_pos M.width_pos
  have u : ∀ᶠ j in l, (F j).unit = rk N / G.vol M.width := c.mono fun j c => by rw [← c.2, rk_space, c.1.width]; field_simp
  let V : Frame K G P :=
    { space := N, K := Z, width := M.width, unit := rk N / G.vol M.width, sites := A, width_pos := M.width_pos, countable := a, on_space := n, on_K := o
      unit_pos := u.exists.elim fun j e => e ▸ unit_pos _
      rk_space := by field_simp
      K_zero x := tendsto_nhds_unique (t x 0) (tendsto_const_nhds.congr' (c.mono fun j c => by simp [K_zero, c]))
      K_sup x ψ φ := tendsto_nhds_unique (t ..) (by simpa only [K_sup] using (t x ψ).inf_nhds (t x φ))
      K_smul g x ψ := tendsto_nhds_unique (t ..) (by simpa only [K_smul] using t x (ψ.about g))
      exc_le x ψ φ le := le_of_tendsto (tendsto_excess₂ (t x ψ) (t x φ))
        (u.mono fun j e => e ▸ (F j).exc_le x le) }
  have copy : M.IsCopy V := .of_tendsto (c.mono fun _ => And.left) rfl (tendsto_const_nhds.congr' (c.mono fun _ c => c.2.symm)) t
  refine ⟨V, copy, rfl, rfl, rfl, fun T d d' ψ => Metric.tendsto_nhds.2 fun ε p => ?_⟩
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (half_pos (half_pos p)) (V.unit * T.unit)
  obtain ⟨s, h⟩ := exists_boxes_copies (T := V) d ψ q
  filter_upwards [c, u, d', (tendsto_finsetSum s fun p _ => tendsto_iff_dist_tendsto_zero.1 (t p.1.1 p.1.2.1)).eventually_lt_const
    (Finset.sum_const_zero.trans_lt (half_pos (half_pos p)))] with j c (u : _ = V.unit) d' sum
  have a := h (F j) V T (.refl _) (.refl _) d c.2
  have b := h V (F j) T (copy.symm.trans c.1) (.refl _) d' c.2.symm
  simp only [dist_eq_excess_add_excess, Finset.sum_add_distrib, u, show V.K = Z from rfl] at sum a b ⊢
  linarith

theorem exists_kernels (m : M ∈ S.frames) (a : A.Countable) (ne : 0 < rk R) (r : On A R) {tests : Set (Frame K G P)} (sub : S.frames ⊆ tests)
    {Δ : Frame K G P → Cell G → K.Sub κ}
    (h : ∀ U, U.Countable → Disjoint A U → ∀ s : Finset (Frame K G P × Cell G), (∀ t ∈ s, t.1.sites ⊆ U ∧ t.1 ∈ tests ∧ S.Fits M t.2 ∧ S.full.Fits t.1 t.2) →
      ∀ ε > 0, ∃ g f, Carries U R (M.move g) f ∧ ∀ t ∈ s, dist (f ((M.move g).D t.1 t.2)) (Δ t.1 t.2) ≤ ε) :
    ∃ Z : P → Cell G → K.Sub κ, (∀ x ψ, Z x ψ ≤ R ∧ On A (Z x ψ)) ∧
      (∀ {U}, U.Countable → Disjoint A U → ∀ s : Finset (Cell G), ∀ ε > 0, ∃ M' ∈ S.frames, M'.width = M.width ∧
        ∃ f, Carries U R M' f ∧ ∀ ψ ∈ s, ∀ x, dist (f (M'.K x ψ)) (Z x ψ) ≤ ε) ∧
      ∀ p : MultipliedEmbedding A R, ∃ F ∈ S.full.frames, F.width = M.width ∧ F.sites = A ∪ p.sites ∧ F.space = p.app R ∧ (∀ x ψ, F.K x ψ = p.app (Z x ψ)) ∧
        ∀ T ψ, T ∈ tests → Disjoint F.sites T.sites → S.full.Fits F ψ → S.full.Fits T ψ → F.D T ψ = p.app (Δ T ψ) := by
  classical
  obtain ⟨p, -⟩ := exists_packer R a a
  obtain ⟨J, l, _, g, f, U, c, base, off, lim⟩ : ∃ (J : Type) (l : Filter J) (_ : l.NeBot) (g : J → _) (f : J → _) (U : J → _),
      (∀ j, Carries (U j) R (M.move (g j)) (f j)) ∧ (∀ j, p.sites ⊆ U j) ∧ (∀ {V}, V.Countable → Disjoint A V → ∀ᶠ j in l, V ⊆ U j) ∧
      ∀ {T ψ}, Disjoint A T.sites ∧ T ∈ tests ∧ S.Fits M ψ ∧ S.full.Fits T ψ → Tendsto (fun j => f j ((M.move (g j)).D T ψ)) l (𝓝 (Δ T ψ)) := by
    let J := Finset {U // U.Countable ∧ Disjoint A U} × Finset {t : Frame K G P × Cell G // Disjoint A t.1.sites ∧ t.1 ∈ tests ∧ S.Fits M t.2 ∧ S.full.Fits t.1 t.2} × ℕ
    choose g f c near using fun j : J => h (p.sites ∪ (⋃ U ∈ j.1, U.1) ∪ ⋃ t ∈ j.2.1, t.1.1.sites)
      ((p.countable.union (j.1.countable_toSet.biUnion fun U _ => U.2.1)).union (j.2.1.countable_toSet.biUnion fun t _ => t.1.1.countable))
      ((p.disjoint.union_right (Set.disjoint_iUnion₂_right.2 fun U _ => U.2.2)).union_right (Set.disjoint_iUnion₂_right.2 fun t _ => t.2.1)) (j.2.1.image (·.1))
      (Finset.forall_mem_image.2 fun t m => ⟨fun _ k => .inr (Set.mem_biUnion m k), t.2.2⟩) (1 / (j.2.2 + 1)) (by positivity)
    refine ⟨J, atTop, inferInstance, g, f, _, c, fun j _ m => .inl (.inl m), fun u d => (eventually_ge_atTop ({⟨_, u, d⟩}, ⊥)).mono fun j l
      _ m => .inl (.inr (Set.mem_biUnion (l.1 (Finset.mem_singleton_self _)) m)), fun {T ψ} k => Metric.tendsto_nhds.2 fun ε e => ?_⟩
    obtain ⟨n, lt⟩ := exists_nat_one_div_lt e
    filter_upwards [eventually_ge_atTop (⊥, {⟨(T, ψ), k⟩}, n)] with j l
    have := near j (T, ψ) (Finset.mem_image.2 ⟨_, l.2.1 (Finset.mem_singleton_self _), rfl⟩)
    exact lt_of_le_of_lt this (lt.trans_le' (by gcongr; exact l.2.2))
  have cauchy (ψ) : UniformCauchySeqOn (fun j x => f j ((M.move (g j)).K x ψ)) l .univ := fun s n => by
    obtain ⟨ε, e, h⟩ := Metric.mem_uniformity_dist.1 n
    choose F copy sp kers diag using fun j => (c j).exists_frame a ne p (base j)
    have below {i k : J × J → J} (u : Tendsto i (l ×ˢ l) l) (v : Tendsto k (l ×ˢ l) l) := below_of_D (l := l ×ˢ l) (F := fun j => F (i j)) (F' := fun j => F (k j)) m
      (fun _ => ⟨.trans (.move ..) (copy _), sp _⟩) (fun _ => ⟨.trans (.move ..) (copy _), sp _⟩) (a.union p.countable) (fun T α d x y => by
        have k := (off T.countable (d.mono_left (by simp))).mono fun j l => diag j T l d
        have t := ((p.continuous.tendsto _).comp (lim ⟨d.mono_left (by simp), sub y.mem, x, (Ext.ofFull S).fits y⟩)).congr' (k.mono fun j k => (k.2 α).symm)
        exact ⟨((u.eventually k).and (v.eventually k)).mono fun _ k => ⟨k.1.1, k.2.1⟩, by simpa using (t.comp u).dist (t.comp v)⟩) ψ
      (ε / 3 * rk p.Q) (mul_pos (by positivity) p.pos)
    filter_upwards [below tendsto_fst tendsto_snd, below tendsto_snd tendsto_fst] with j u v x _
    have o (j) := (c j).off (base j) ((M.move (g j)).on_K x ψ)
    specialize u x; specialize v x
    simp only [kers, p.excess_app ((c _).le _) ((c _).le _) (o _) (o _), mul_le_mul_iff_left₀ p.pos] at u v
    exact h (by rw [dist_eq_excess_add_excess]; linarith)
  choose Z t using fun x ψ => cauchy_map_iff_exists_tendsto.1 ((cauchy ψ).cauchy_map (Set.mem_univ x))
  have on (x ψ) : On A (Z x ψ) := by
    obtain ⟨V, v, d, o⟩ := exists_on_union A (Z x ψ)
    exact On.mono (On.inter o (On.of_tendsto (t x ψ) ((off v d).mono fun j l => (c j).off l (on_K ..)))) (by venn)
  refine ⟨Z, fun x ψ => ⟨le_of_tendsto' (t x ψ) fun j => (c j).le _, on x ψ⟩, fun u d s ε e => ?_, fun p => ?_⟩
  · obtain ⟨j, l, near⟩ := ((off u d).and (s.eventually_all.2 fun ψ _ =>
      Metric.tendstoUniformlyOn_iff.1 ((cauchy ψ).tendstoUniformlyOn_of_tendsto fun x _ => t x ψ) ε e)).exists
    exact ⟨_, S.move_mem m _, rfl, _, (c j).anti l, fun ψ m x => (dist_comm ..).trans_le (near ψ m x trivial).le⟩
  have : Nonempty (Frame K G P) := ⟨M⟩
  choose! F copy sp ker diag using fun j => (c j).exists_frame a ne p
  have ev := off p.countable p.disjoint
  have packed {X} (o : On A X) : On (A ∪ p.sites) (p.app X) := by simpa using p.on_app (U := ∅) (On.inl o)
  obtain ⟨V, k, s, e, q, D⟩ := exists_limit_frame (ev.mono fun j l => ⟨.trans (.move ..) (copy j l), sp j l⟩)
    (fun x ψ => ((p.continuous.tendsto _).comp (t x ψ)).congr' (ev.mono fun j l => (ker j l x ψ).symm)) (a.union p.countable) (packed r) fun x ψ => packed (on x ψ)
  refine ⟨V, ⟨M, m, k⟩, k.width, s, e, by simp [q], fun T ψ mem d x y => ?_⟩
  rw [s] at d
  have eq := (ev.and (off T.countable (d.mono_left (by simp)))).mono fun j l => diag j l.1 T l.2 d
  have a := (p.continuous.tendsto _).comp (lim (T := T) (ψ := ψ) ⟨d.mono_left (by simp), mem, ⟨m, x.small, x.wide.trans_eq k.width⟩, y⟩)
  exact tendsto_nhds_unique ((D T d (eq.mono fun _ => And.left) ψ).congr' (eq.mono fun j k => k.2 ψ)) a

end SteinbergForms.Cover
