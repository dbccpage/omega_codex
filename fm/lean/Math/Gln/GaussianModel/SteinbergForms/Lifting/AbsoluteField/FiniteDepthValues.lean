import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.Multiplicativity

noncomputable section

namespace SteinbergForms.Lifting.Field
open Filter Topology Finset CategoryTheory Limits RamanujanBound Degrees Nets IntegralOperators Scheme
open GaussianFoundations (Lin Tensor Site On Ranked rk exc)
open GaussianFoundations.Laurent (Op)
open RankTwoForms (ValuedField)
open SteinbergRankThree.Bundles.DeFinettiTheory (toMap stable stable_iff)

open OfObject in
theorem exists_images {D : LenCat ℚ} {R : Type} [Ring R] (E : Coef R D) (p : 0 < len E.obj) : ∃ (N : Lin) (_ : Ranked N) (φ : R →+* Op N)
    (im : ∀ {Z : D}, (Z ⟶ E.obj) → N.Sub Unit), (∀ r, ‖φ r‖ = E.rk r / len E.obj) ∧ ∀ {Z} (f : Z ⟶ E.obj), rk (im f) = rank f / len E.obj ∧
      (∀ {X} (g : X ⟶ Z), im (g ≫ f) ≤ im f) ∧ (∀ g, im (f + g) ≤ im f ⊔ im g) ∧ ∀ r, (toMap (φ r)).image (im f) ≤ im (f ≫ E.hom r) := by
  let _ := ranked p
  obtain ⟨im, m⟩ : ∃ im : ∀ {Z : D}, (Z ⟶ E.obj) → (lin E.obj).Sub Unit, ∀ {Z} (f : Z ⟶ _) x, x ∈ im f ↔ ∃ z, ap f z = x () :=
    ⟨fun f => ⟨(ev fun _ => f).range, _, _, fun _ => .rfl⟩, fun _ _ => exists_congr fun _ => GaussianFoundations.Laurent.unit_fun_eq⟩
  refine ⟨lin E.obj, ranked p, hom.comp E.act, @im, fun r => .trans (dite_eq_left (c := Finite Unit) inferInstance) <| congrArg (· / len E.obj) (size_unit (X := (hom (E.act r)).range) (E.hom r) fun _ => by simp; rfl), fun f =>
    ⟨.trans (dite_eq_left (c := Finite Unit) inferInstance) <| congrArg (· / len E.obj) (size_unit f (m f)), fun g x h => ?_, fun g x h => ?_, fun r => GaussianFoundations.Lin.Map.image_le_iff.2 fun x h => ?_⟩⟩ <;> obtain ⟨z, e⟩ := (m ..).1 h
  · exact (m ..).2 ⟨ap g z, by simpa⟩
  · exact GaussianFoundations.Lin.Sub.mem_sup.2 ⟨fun _ => ap f z, (m ..).2 ⟨z, rfl⟩, fun _ => ap g z, (m ..).2 ⟨z, rfl⟩, funext fun _ => by simpa using e⟩
  exact GaussianFoundations.Lin.Map.mem_preimage.2 ((m ..).2 ⟨z, (ap_ap ..).symm.trans (congrArg _ e)⟩)

variable {n : ℕ} [NeZero n] {k K : Lin} [Tensor k] [Tensor K] [ValuedField K] {ι I : Type} {l : Filter I} {x y z w : ℝ} (const : Op k →+* IntegralOperators K) (e : Site ↪ Site)
  (R : Factors n K ι)

structure Level where
  N : Lin
  [ranked : Ranked N]
  κ : IntegralOperators K →+* Op N
  Ψ : Family K ι → N.Sub Unit
  norm_le (a : IntegralOperators K) : ‖κ a‖ ≤ rk (val a).range
  image_le {P Q : Family K ι} {a : IntegralOperators K} : R.Stable P → R.Stable Q → (∀ d, (val (move e a)).image (P d) ≤ Q d) → (toMap (κ a)).image (Ψ P) ≤ Ψ Q
  solvesCountableSystemsLevel : SolvesCountableSystems (fun b r => r = κ (const b)) fun T r => (∀ a ∈ onSites K Tᶜ, Commute r (κ a)) ∧ ∀ P, R.Stable P → (∀ d, On (e '' T)ᶜ (P d)) → stable r (Ψ P)

attribute [instance] Level.ranked

def Coef.JoinableValues {D : LenCat ℚ} (E : Coef (IntegralOperators K) D) : Prop :=
  SolvesCountableSystems (fun b r => r = E.act (move e (const b))) fun T r => ∀ a ∈ onSites K (e '' T)ᶜ, Commute r (E.act a)

variable {const e} [Fintype ι] [DecidableEq ι] (off : ∀ i, (R.get i).sites ⊆ (Set.range e)ᶜ)

namespace Factors
variable {R} {D D' : LenCat ℚ} {E : Coef (IntegralOperators K) D} {P Q : Family K ι}

abbrev Stable.incl (h : R.Stable P) (t : E.Torsion) : R.obj (fun a => proj (P a)) t ⟶ R.obj (fun a => proj ((⊤ : Family K ι) a)) t :=
  ObjectProperty.homMk (h.action.incl .top E le_top)

abbrev Stable.join (h : R.Stable P) (k : R.Stable Q) (t : E.Torsion) :
    ⟨_, ObjectProperty.prop_biprod _ (R.obj (fun a => proj (P a)) t).2 (R.obj (fun a => proj (Q a)) t).2⟩ ⟶ R.obj (fun a => proj ((P ⊔ Q) a)) t :=
  ObjectProperty.homMk (h.action.join k.action E)

include off

set_option maxHeartbeats 600000 in
theorem exists_level (t : E.Torsion) (hosts : E.JoinableValues const e) (Φ : TorsCat (parts R.cuts) D ⥤ D') [Φ.Additive] :
    letI X := R.obj (fun a => proj ((⊤ : Family K ι) a)) t
    0 < len (Φ.obj X) → ∃ Z : Level const e R, (∀ s, ∃ u : X ⟶ X, 1 - ‖Z.κ (power K s)‖ = len (cokernel (Φ.map u)) / len (Φ.obj X) ∧
      ∀ a, len ((cokernel u.hom).obj a) ≤ Fintype.card (R.coords a) * (len E.obj - E.rk (power K s))) ∧ ∀ {P} (h : R.Stable P),
        rk (Z.Ψ P) = rank (Φ.map (h.incl t)) / len (Φ.obj X) ∧
          ∀ {Q} (k : R.Stable Q), exc (Z.Ψ (P ⊔ Q)) (Z.Ψ P ⊔ Z.Ψ Q) ≤ len (cokernel (Φ.map (h.join k t))) / len (Φ.obj X) := fun pos => by
  classical
  have top : proj (⊤ : K.Sub Unit) = 1 := by simpa using (mul_eq_right (a := 1) (proj_idem (X := (⊤ : K.Sub Unit)))).2 (by simp)
  let Z := Subring.centralizer (E.act '' onSites K (Set.range e)ᶜ)
  obtain ⟨u, eq⟩ : ∃ u : Z → (E.obj ⟶ E.obj), ∀ r, u r = r.1 := ⟨(·.1), fun _ => rfl⟩
  have comm (r : Z) a b x y s : u r ≫ E.hom (R.action.act a b x y s) = E.hom (R.action.act a b x y s) ≫ u r := eq r ▸ r.2 _ ⟨_, R.entry_mem off s, rfl⟩
  obtain ⟨φ, spec⟩ := Action.exists_coef (R.obj (fun a => proj ((⊤ : Family K ι) a)) t).2 u (eq 1) (by simp only [eq]; exact fun _ _ => rfl)
    (by simp only [eq]; exact fun _ _ => rfl) fun r a b x y s => by rw [Action.Stable.top.cuts.act]; simpa [top] using comm ..
  obtain ⟨N, _, ψ, im, norm, h⟩ := exists_images ((Coef.mk _ φ).map Φ) pos
  obtain ⟨Ψ, v⟩ : ∃ Ψ : Family K ι → N.Sub Unit, ∀ {P} (s : R.Stable P), Ψ P = im (Φ.map (s.incl t)) :=
    ⟨fun P => if s : R.Stable P then im (Φ.map (s.incl t)) else ⊥, fun s => dite_eq_left s⟩
  have image {P Q} (p : R.Stable P) (q : R.Stable Q) (r) (l : ∀ a, E.hom (proj (P a)) ≫ u r ≫ E.hom (proj (Q a)) = E.hom (proj (P a)) ≫ u r) :
      (toMap (ψ r)).image (Ψ P) ≤ Ψ Q := by
    obtain ⟨f, k, -⟩ := p.action.cuts.exists_hom q.action.cuts (comm r) l
    rw [v p, v q]
    refine ((h _).2.2.2 r).trans (le_of_eq_of_le (congrArg _ ?_) ((h _).2.1 (Φ.map (X := R.obj _ t) (ObjectProperty.homMk f))))
    refine (Φ.map_comp _ ((Coef.mk _ φ).hom r)).symm.trans (.trans (congrArg _ ?_) (Φ.map_comp ..))
    exact ObjectProperty.hom_ext _ (Mod.hom_ext fun a => (Action.frame _ E).ext fun x => by simp [-Pi.top_apply, spec, k])
  obtain ⟨c, act⟩ : ∃ c : IntegralOperators K →+* Z, ∀ a, c a = E.act (move e a) := ⟨(E.act.comp (move e)).codRestrict Z fun a _ ⟨_, o, z⟩ =>
    z ▸ ((IntegralOperators.commute (move_mem_range e a) o).map E.act).symm, fun _ => rfl⟩
  have hom a : u (c a) = E.hom (move e a) := (eq _).trans (act a)
  refine ⟨⟨N, ψ.comp c, Ψ, fun a => (norm _).trans_le ((div_le_iff₀ pos).2 ?_), fun {P Q a} p q l => image p q _ fun d => ?_, hosts.restrict ψ
    (fun T r _ h _ ⟨a, o, z⟩ => z ▸ (h a (onSites_mono (by simp) o)).symm) (fun b r z => congrArg ψ (Subtype.ext (z.trans (act _).symm))) fun T r s h =>
      ⟨fun a o => .map (Subtype.ext ?_) ψ, fun P p o => stable_iff.2 (image p p r fun d => ?_)⟩⟩, fun s => ⟨(Coef.mk _ φ).hom (c (power K s)), ?_, fun a => ?_⟩,
        fun {P} p => ⟨v p ▸ (h _).1, fun {Q} q => ?_⟩⟩
  · simpa using! (((Coef.mk _ φ).map Φ).comap c).isRank.le_generic a
  · simp only [hom, E.hom_comp, mul_assoc]; rw [(mul_eq_right proj_idem).2 (by rw [IntegralOperators.range_mul, range_proj, range_proj]; exact l d)]
  · simpa only [Subring.coe_mul, act] using (h _ (onSites_mono (Set.image_compl_subset e.injective) (move_mem e o))).eq
  · obtain ⟨f, o, i, z⟩ := exists_proj_off (s.image e) (o d)
    have : E.hom f ≫ u r = u r ≫ E.hom f := eq r ▸ h f o
    conv_lhs => rw [← (mul_eq_right (a := proj (P d)) i).2 (by rw [z, range_proj])]
    rw [← E.hom_comp, Category.assoc, reassoc_of% this, E.hom_comp_assoc f, (mul_eq_right proj_idem).2 (by rw [z, range_proj]), E.hom_comp, i, ← this,
      E.hom_comp_assoc, (mul_eq_right i).2 (by rw [z, range_proj])]
  · rw [len_cokernel, sub_div, div_self pos.ne']; exact congrArg _ (norm _)
  · rw [len_cokernel_obj, ← len_cokernel, ← rank_of_epi (cokernel.π _), ← Coef.rk_one]
    refine (Action.frame _ E).rank_out _ (fun x => ?_) (by simp) (one_mul _)
    have : E.hom (power K s) ≫ (Action.frame _ _).π a x = (Action.frame _ _).π a x ≫ ((Coef.mk _ φ).hom (c (power K s))).hom.app a := (Action.frame _ _).ext fun y => by
      simp only [Category.assoc, spec, hom, move_power, Action.Presents.π_ι, Action.Presents.π_ι_assoc, Coef.hom_comp, (commute_power ..).eq]
    rw [reassoc_of% this, cokernel.condition, comp_zero]
  dsimp only
  have le := (h (Φ.map ((p.sup q).incl t))).2.1 (Φ.map (p.join q t))
  have : im (Φ.map (p.join q t) ≫ Φ.map ((p.sup q).incl t)) ≤ Ψ P ⊔ Ψ Q := by
    rw [v p, v q, ← Φ.map_comp, show p.join q t ≫ (p.sup q).incl t = ObjectProperty.homMk (Y := R.obj _ t) biprod.fst ≫ p.incl t +
      ObjectProperty.homMk (Y := R.obj _ t) biprod.snd ≫ q.incl t from ObjectProperty.hom_ext _ (.trans ?_ (biprod.desc_eq ..)), Φ.map_add, Φ.map_comp, Φ.map_comp]
    · exact ((h _).2.2.1 _).trans (sup_le_sup ((h _).2.1 _) ((h _).2.1 _))
    apply biprod.hom_ext' <;> simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, Action.Stable.join, biprod.inl_desc_assoc,
      biprod.inr_desc_assoc, biprod.inl_desc, biprod.inr_desc] <;> exact Mod.hom_ext fun _ => (Action.frame _ E).ext (by simp [-Pi.top_apply, -Pi.sup_apply])
  grw [← this, v (p.sup q), excess_of_le₂ le, (h _).1, (h _).1, ← sub_div, len_cokernel]
  exact div_le_div_of_nonneg_right (by linarith [rank_sylvester (Φ.map (p.join q t)) (Φ.map ((p.sup q).incl t))]) pos.le

theorem exists_levels [l.NeBot] {D : ℝ → LenCat ℚ} {E : ∀ θ, Coef (IntegralOperators K) (D θ)} (deep : Deep atTop E) (hosts : ∀ θ, (E θ).JoinableValues const e)
    (top : R.Has l (fun _ => ⊤) w) (pos : 0 < w) (T : Finset (I → Family K ι)) : ∃ Z : I × ℝ → Level const e R,
    (∀ t : I → ℝ, 0 ≤ t → Tendsto (fun i => 1 - ‖(Z i).κ (power K (t i.1))‖) (l.curry atTop) (𝓝 0)) ∧
    (∀ P ∈ T, ∀ x, R.Has l P x → Tendsto (fun i => rk ((Z i).Ψ (P i.1))) (l.curry atTop) (𝓝 (x / w))) ∧
    ∀ {P Q x y z}, R.Has l P x → R.Has l Q y → R.Has l (fun i => P i ⊔ Q i) z →
      Tendsto (fun i => exc ((Z i).Ψ (P i.1 ⊔ Q i.1)) ((Z i).Ψ (P i.1) ⊔ (Z i).Ψ (Q i.1))) (l.curry atTop) (𝓝 0) := by
  classical
  have lim {P x} (h : R.Has l P x) := (Action.has_iff R.rat.some (isLong_total _) deep fun _ => R.small.restrict _).1 h.out
  obtain ⟨V, t₁⟩ := tower_len n fun i => (R.get i).q
  obtain ⟨U, t₂⟩ := tower_rank n fun i => (R.get i).q
  choose s has near using fun i : I × ℝ => ((Stage.has (D i.2)).and ((insert (fun _ => ⊤) T).eventually_all.2 fun P _ =>
    t₁ R.cuts (R.obj (fun a => proj (P i.1 a)) (deep.torsion i.2)) _ (Real.exp_pos (-i.2)))).exists
  have exp : Tendsto (fun i : I × ℝ => Real.exp (-i.2)) (l.curry atTop) (𝓝 0) := (tendsto_curry_iff fun _ => Real.tendsto_exp_neg_atTop_nhds_zero).2 tendsto_const_nhds
  have size {P x} (m) (h : R.Has l P x) := (tendsto_iff_of_near (near · P m) (by simpa using (((lim h).2 V).const_mul (V : ℝ)).add exp)).2 (lim h).3
  have one := size (mem_insert_self ..) top
  have ex (i : I × ℝ) := exists_level off (deep.torsion i.2) (hosts i.2) (tower R.cuts (s i) _)
  have ev := one.eventually_const_lt pos
  have : Nonempty (Level const e R) := ev.exists.elim fun i p => (ex i p).nonempty
  choose! Z pow rest using ex
  have small {f : I × ℝ → ℝ} (h : Tendsto f (l.curry atTop) (𝓝 0)) := zero_div w ▸ mul_zero (U : ℝ) ▸ (h.const_mul (U : ℝ)).div one pos.ne'
  refine ⟨Z, fun t nn => ?_, fun P m x h => ?_, fun {P Q _ _ _} p q h => ?_⟩
  · have := (tendsto_curry_iff (L := l) (x := 0) (f := fun i : I × ℝ => ∑ a ∈ window _ U, Fintype.card (R.coords a) * (1 - (E i.2).rk (power K (t i.1))))
      fun i => tendsto_finsetSum _ fun _ _ => ((deep.tendsto _ (nn i)).const_sub 1).const_mul _).2 (by simp)
    refine squeeze_zero' (.of_forall fun _ => sub_nonneg.2 (GaussianFoundations.rk_le_one _)) (ev.mono fun i p => ?_)
      (small (by simpa only [add_zero] using (this.add ((lim top).2 U)).add ((lim top).2 U)))
    obtain ⟨u, e, le⟩ := pow i p (t i.1)
    rw [deep.len_eq] at le
    refine e.trans_le (div_le_div_of_nonneg_right ((t₂ R.cuts (s i) u).2.trans ?_) p.le)
    grw [Nets.size, le]
  · refine (((size (mem_insert_of_mem m) h).div one pos.ne').congr_dist (squeeze_zero' (by simp) (ev.mono fun i p => ?_)
      (small (by simpa only [add_zero] using ((lim h).2 U).add ((lim top).2 U)))))
    rw [(rest i p (h.stable i.1)).1, Pi.div_apply, Real.dist_eq, ← sub_div, ← len_kernel, abs_of_nonneg (div_nonneg (by simp) p.le)]
    refine div_le_div_of_nonneg_right ((t₂ R.cuts (s i) _).1.trans_eq ?_) p.le
    have z {M N : R.nets.Mod (D i.2)} (u : M ⟶ N) (_ : Mono u) : R.nets.size U (kernel u) = 0 :=
      sum_eq_zero fun a _ => len_of_isZero (Mod.isZero_iff.1 (isZero_kernel_of_mono u) a)
    rw [z, zero_add]; exact inferInstanceAs (Mono ((h.stable i.1).action.incl .top (E i.2) le_top))
  have := (tendsto_finsetSum (window _ U) fun a _ => Action.tendsto_join (l := l) (p.stable · |>.action) (q.stable · |>.action) deep a).add
    (((lim p).2 U).add ((lim q).2 U)) |>.add ((lim h).2 U)
  refine squeeze_zero' (by simp) (ev.mono fun i z => ((rest i z (p.stable i.1)).2 (q.stable i.1)).trans
    (div_le_div_of_nonneg_right ((t₂ R.cuts (s i) _).2.trans ?_) z.le)) (small (by simpa only [add_zero, sum_const_zero] using this))
  exact mul_le_mul_of_nonneg_left (add_le_add_three (sum_le_sum fun a _ => (len_cokernel_obj ..).le)
    (R.nets.defect_short U (Mod.isShort_of (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact)).2.1 le_rfl) (by simp)

end Factors
end SteinbergForms.Lifting.Field
