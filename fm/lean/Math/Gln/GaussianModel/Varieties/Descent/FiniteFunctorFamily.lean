import Gln.GaussianModel.Varieties.Descent.WildImitation
import Gln.GaussianModel.Varieties.Product.Mean
import Gln.GaussianModel.Varieties.Descent.Ultrapower.Main
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter
open GaussianFoundations (Site)
open Product (Stays)
variable {F F' R ι : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {γ' : Germs F' R}
  {V V' : Problem S F Unit} {T : Set Site}

omit [Algebra Qbar F] in
theorem map_smul_smul (g h : Sym) : (V.map (g • ·)).map (h • ·) = V.map ((h * g) • ·) := (Set.image_image ..).trans (by simp only [mul_smul]; rfl)

omit [Algebra Qbar F] in
theorem exists_placed [Countable ι] {V : ι → Problem S F Unit} (c : ∀ k, (V k).Countable) (l : Frame) : ∃ g : Sym, ∀ k, ((V k).map (g • ·)).LiesOn (.range l) := by
  have := (c · |>.to_subtype)
  obtain ⟨g, -, o⟩ := exists_move_into (Nominal.lies fun c : Σ k, V k => c.2.1.2) Set.countable_empty (Set.infinite_range_of_injective l.injective) (by simp)
  exact ⟨g, fun k => Set.forall_mem_image.2 fun c m a => ((o.apply ⟨k, c, m⟩).apply a).mono (by simp)⟩

theorem map_smul_hom (φ : γ.Hom γ') (g : Sym) : (V.map (g • ·)).map φ.emb = (V.map φ.emb).map (g • ·) := by simp [Problem.map, Set.image_image, Prod.map, Function.comp_def]

theorem exists_spanning {α M : Type} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M] (f : α → M) (s : Set α) :
    ∃ (n : ℕ) (v : Fin n → α), (∀ k, v k ∈ s) ∧ Submodule.span ℝ (.range (f <| v ·)) = .span ℝ (f '' s) := by
  obtain ⟨x, m, e, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (f '' s)
  choose v m eq using m
  exact ⟨_, v, m, by simpa only [eq]⟩

variable [RamanujanBound.IsHard (lin R)] [AlgClosed R] [RamanujanBound.IsHard (lin F)] [γ.HasSections] (Z : RamanujanBound.Variety Qbar) [Embedded Z S]

theorem regular_of_flat (h : Product.Flat γ V) : ∀ᶠ a in atTop, γ.RegularFrom a V := (eventually_ge_atTop _).mono fun _ => Germs.RegularFrom.mono <| by
  simpa only [Set.empty_union, Product.copy_refl] using (h.choose_spec (S.var Qbar) (e := (1 : Sym).toEmbedding) (A := ∅) (γ.regular_empty S) nofun (Product.liesOn_univ _)).1

theorem flat_smul (h : Product.Flat γ V) (g : Sym) : Product.Flat γ (V.map (g • ·)) := h.imp fun _ k X _ e => by
  rw [(regular_smul (regular_of_flat h).exists.choose_spec g).2, show (V.map (g • ·)).map (RamanujanBound.copyAlong e) = V.map (RamanujanBound.copyAlong (g.toEmbedding.trans e)) from (Set.image_image ..).trans
    (Set.image_congr fun c _ => Prod.ext rfl (funext fun _ => by rw [← Product.copy_smul]; exact copy_trans ..))]
  exact k X

theorem map_line (b : ℕ) : (γ.rational Z).map (.mulLeft ℝ (Λ.line Z γ fun _ => b)) = γ.rational Z := Submodule.eq_of_le_of_finrank_eq
  (Submodule.map_le_iff_le_comap.2 fun _ => Germs.mul_mem (Germs.line_mem b)) (Submodule.equivMapOfInjective _ (isUnit_line Z b).mul_right_injective _).finrank_eq.symm

theorem span_twisted {V : ι → Problem S F Unit} (h : Submodule.span ℝ (.range (γ.cl Z <| V ·)) = γ.rational Z) (b) :
    Submodule.span ℝ (.range fun k => Λ.cast γ γ.sat (twisted γ Z b (V k))) = γ.sat.rational Z := by
  trans ((γ.rational Z).map (.mulLeft ℝ (Λ.line Z γ fun _ => b))).map (Λ.cast (X := Z) γ γ.sat).toLinearMap
  · rw [← h, Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]; rfl
  rw [map_line]
  exact le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ => Germs.mem_rational_sat) fun x m => ⟨x, Germs.mem_rational_of_sat m, rfl⟩

variable (γ V) in
structure Usable : Prop where
  flat : Product.Flat γ V
  all : Product.Flat γ.all (V.map γ.toAll.emb)
  sat : Product.Flat γ.sat (V.map γ.toSat.emb)

theorem usable (h : Stays S γ.toSat V) : Usable γ V ∧ Usable γ (V.inl S) ∧ Usable γ (V.inr S) := by
  have l {F' : Type} (φ : F → F') : (V.map φ).inl S = (V.inl S).map φ := Set.image_comm fun _ => rfl
  have r {F' : Type} (φ : F → F') : (V.map φ).inr S = (V.inr S).map φ := Set.image_comm fun _ => rfl
  exact ⟨⟨h.1.flat, h.1.all.flat, h.2.flat⟩, ⟨h.1.inl, l _ ▸ h.1.all.inl, l _ ▸ h.2.inl⟩, h.1.inl.inr, r _ ▸ h.1.all.inl.inr, r _ ▸ h.2.inl.inr⟩

namespace Usable
variable (h : Usable γ V)
include h

theorem smul (g : Sym) : Usable γ (V.map (g • ·)) := ⟨flat_smul h.1 g, by rw [map_smul_hom]; exact flat_smul h.2 g, by rw [map_smul_hom]; exact flat_smul h.3 g⟩
theorem regular : ∃ a, γ.RegularFrom a V := (regular_of_flat h.1).exists
theorem cl_smul (g : Sym) : γ.cl Z (V.map (g • ·)) = γ.cl Z V := (regular_smul h.regular.choose_spec g).2

theorem union (k : Usable γ V') (a : V.LiesOn T) (b : V'.LiesOn Tᶜ) : Usable γ (V ∪ V') := by
  refine ⟨h.1.union k.1 a b, ?_, ?_⟩ <;> rw [Problem.map, Set.image_union]
  exacts [h.2.union k.2 (liesOn_hom _ a) (liesOn_hom _ b), h.3.union k.3 (liesOn_hom _ a) (liesOn_hom _ b)]

theorem cast_twisted (φ : γ.Hom γ') (b) : Λ.cast γ γ' (twisted γ Z b V) = twisted γ' Z b (V.map φ.emb) := by
  rw [twisted, φ.cast_mul, φ.cast_line, ← (isCycle_of h.regular.choose_spec).cl_map Z φ]

theorem counts (a₀) : ∀ᶠ a₁ in atTop, ∀ᶠ b in atTop, Counts Z γ.toAll a₀ a₁ b V ∧ Counts Z γ.toSat a₀ a₁ b V := by
  filter_upwards [regular_of_flat h.2, regular_of_flat h.3] with a r r'
  filter_upwards [h.2.eventually_dim Z a₀, h.3.eventually_dim Z a₀] with b x y
  rw [Counts, Counts, h.cast_twisted Z γ.toAll, h.cast_twisted Z γ.toSat]
  exact ⟨⟨r, fun _ _ _ a b c => (x _ _ _ a b c).1⟩, r', fun _ _ _ a b c => (y _ _ _ a b c).1⟩
end Usable

variable (γ) in
theorem exists_balanced : ∃ (κ : Type) (_ : Fintype κ) (W : κ → Problem (S.prod S) F Unit) (d : κ → ℝ), (∀ k, 0 < d k ∧ Stays (S.prod S) γ.toSat (W k)) ∧ ∑ k, d k ≤ 1 ∧
    Submodule.span ℝ (.range (γ.cl (Z.prod Z) <| W ·)) = γ.rational _ ∧ ∑ k, d k • γ.cl _ (W k) ∈ products Z γ := by
  obtain ⟨n, W, st, span⟩ := exists_spanning (γ.cl (Z.prod Z)) {W : Problem (S.prod S) F Unit | Stays (S.prod S) γ.toSat W}
  choose m c W' st' null using fun k => Germs.Smooth.exists_opposite Z γ.toSat (st k).1
  let d (x : Σ k, Option {j // c k j ≠ 0}) := x.2.elim 1 (c x.1 ·)
  obtain ⟨s, s0, small⟩ := exists_pos_mul_lt one_pos (∑ x, d x)
  have all : ∀ x : Σ k, Option {j // c k j ≠ 0}, 0 < d x ∧ Stays (S.prod S) γ.toSat (x.2.elim (W x.1) (W' x.1 ·))
    | ⟨k, none⟩ => ⟨one_pos, st k⟩
    | ⟨k, some j⟩ => (st' k j).imp_left j.2.lt_of_le'
  refine ⟨_, inferInstance, _, (s * d ·), fun x => (all x).imp_left (mul_pos s0), by rw [← Finset.mul_sum]; linarith, le_antisymm ?_ ?_, ?_⟩
  · exact (Submodule.span_mono (Set.range_subset_iff.2 fun x => Set.mem_image_of_mem _ (all x).2)).trans (Product.span_stays _ _ γ.toSat).le
  · rw [← Product.span_stays _ _ γ.toSat, ← span]; exact Submodule.span_mono (Set.range_subset_iff.2 fun k => ⟨⟨k, none⟩, rfl⟩)
  simp only [mul_smul, ← Finset.smul_sum, Fintype.sum_sigma, Fintype.sum_option]
  exact Submodule.smul_mem _ s (sum_mem fun k _ => Set.mem_of_eq_of_mem (congrArg₂ _ (one_smul ..) (Fintype.sum_of_injective _ Subtype.val_injective _ _ (by simp +contextual) fun _ => rfl)) (null k))

variable [Nonempty S.ι] [AlgClosed F]

set_option maxHeartbeats 1600000 in
variable (γ) in
theorem exists_conditions : ∃ (ι : Type) (_ : Fintype ι), ∀ {K : Smoother R S} {v} (A : Arm γ K v) {H} {h : Sym}, Disjoint (H ∪ .range A.frame) (h '' (H ∪ .range A.frame)) →
    ∃ Y Y' : ι → _, (∀ k, IsRat γ.emb.toOpHom (Y k) ∧ Lies (zone A.frame {0, 2, 3, 4}) (Y k) ∧ Y k ≤ (A.m.var _).deg K.centre) ∧
    (∀ k, IsRat γ.emb.toOpHom (Y' k) ∧ Lies (zone A.frame {0, 2, 3, 4} ∪ h '' zone A.frame {0, 2, 3, 4}) (Y' k) ∧ Y' k ≤ (A.m.var _).deg K.centre ⊓ h • (A.m.var _).deg K.centre) ∧
    ∀ {X x r} (f : A.Fits H X) {M : State A (.ofHom γ.toSat)}, HasClass γ.all Z (K.a + K.centre) dual ((f.slot 1).data ((1 : Sym) • X)) (Λ.cast γ γ.all x) → M.Imitates r X h Y Y' →
      ∃ p ∈ γ.rational Z, (∀ y ∈ γ.rational Z, Λ.dot (r • x - p) y = 0) ∧
        ((∀ x ∈ γ.rational Z, (∀ y ∈ γ.rational Z, Λ.dot x y = 0) → x = 0) → Λ.dot (r • x - p) (r • x - p) = 0) := by
  obtain ⟨n, V, sV, spanV⟩ := exists_spanning (γ.cl Z) {V : Problem S F Unit | Stays S γ.toSat V}
  obtain ⟨κ, _, W, e, sW, sum, spanW, null⟩ := exists_balanced γ Z
  rw [Product.span_stays] at spanV
  refine ⟨Fin n ⊕ κ ⊕ Fin n × Fin n, inferInstance, fun {K v} A H h d => ?_⟩
  have uV k := usable (sV k)
  have uW k := (usable (sW k).2).1
  obtain ⟨g, lV⟩ := exists_placed (sV · |>.1.countable) (piece 4 A.frame)
  obtain ⟨g', lW⟩ := exists_placed (sW · |>.2.1.countable) (piece 4 A.frame)
  rw [← zone_one] at lV lW
  have d' := d.mono le_sup_right (Set.image_mono Set.subset_union_right)
  let U : κ ⊕ Fin n × Fin n → _ := Sum.elim (W · |>.map (g' • ·)) fun k => beside ((V k.1).map (g • ·)) (((V k.2).map (g • ·)).map (h • ·))
  have pair k : Usable γ (U (.inr k)) ∧ γ.cl (Z.prod Z) (U (.inr k)) = Λ.box (γ.cl Z (V k.1)) (γ.cl Z (V k.2)) := by
    have a : (((V k.1).inl S).map (g • ·)).LiesOn (zone A.frame {4}) := by rintro _ ⟨_, ⟨c, m, rfl⟩, rfl⟩; exact lV _ _ ⟨c, m, rfl⟩
    have b : ((((V k.2).inr S).map (g • ·)).map (h • ·)).LiesOn (zone A.frame {4})ᶜ := liesOn_smul (T := zone A.frame {4}) (by rintro _ ⟨_, ⟨c, m, rfl⟩, rfl⟩; exact lV _ _ ⟨c, m, rfl⟩) h
      (d'.mono zone_subset (Set.image_mono zone_subset)).subset_compl_left
    have x := (uV k.1).2.1.smul g; have y := (uV k.2).2.2.smul g
    rw [show U (.inr k) = ((V k.1).inl S).map (g • ·) ∪ (((V k.2).inr S).map (g • ·)).map (h • ·) by
      simp only [U, Sum.elim_inr, beside, Problem.map, Problem.inl, Problem.inr, Set.image_image]
      congr! 2 <;> exact Prod.ext (funext (by rintro (_ | _) <;> rfl)) rfl]
    exact ⟨x.union (y.smul h) a b, by rw [x.1.cl_union (y.smul h).1 a b, y.cl_smul (Z.prod Z), (uV _).2.1.cl_smul (Z.prod Z), (uV _).2.2.cl_smul (Z.prod Z),
      (Product.cl_inl Z Z (uV _).1.regular.choose_spec).2,
      (Product.cl_inr Z Z (uV _).1.regular.choose_spec).2, Λ.box_def]⟩
  have uU : ∀ k, Usable γ (U k) := Sum.rec (uW · |>.smul g') (pair · |>.1)
  have lU : ∀ k, (U k).LiesOn (zone A.frame {4} ∪ h '' zone A.frame {4}) := Sum.rec (fun k c m a => (lW k c m a).mono Set.subset_union_left) fun k => by
    rintro _ (⟨c, m, rfl⟩ | ⟨c, m, rfl⟩) a; exacts [(lV _ c m a).mono Set.subset_union_left, liesOn_smul (lV _) h Set.subset_union_right c m a]
  obtain ⟨a₀, le, box, box'⟩ := ((eventually_ge_atTop (K.a + K.centre)).and ((eventually_box γ.all Z (K.a + K.centre)).and (eventually_box γ.sat Z (K.a + K.centre)))).exists
  obtain ⟨a₁, cV, cU, cU'⟩ := ((eventually_all.2 fun k => ((uV k).1.smul g).counts Z a₀).and ((eventually_all.2 fun k => (uU k).counts (Z.prod Z) a₀).and
    (eventually_all.2 fun k => (uU k).counts (Z.prod Z) (a₀ + ((S.prod S).width + 1))))).exists
  obtain ⟨b, big, cV, cU, cU', sq⟩ := ((eventually_gt_atTop (K.a + a₁ + K.centre)).and <| (eventually_all.2 cV).and <| (eventually_all.2 cU).and <| (eventually_all.2 cU').and <|
    eventually_all.2 fun k => eventually_all.2 fun l => Germs.Smooth.eventually_square Z (sW k).2.2 (sW l).2.2 a₀).exists
  let marks := .range dual ∪ ((⋃ k, Prod.fst '' (V k).map (g • ·)) ∪ ⋃ k, ⋃ c ∈ U k, {(c.1 <| .inl ·), (c.1 <| .inr ·)} : Set S.Mark)
  have uses k c (m : c ∈ U k) : (c.1 <| .inl ·) ∈ marks ∧ (c.1 <| .inr ·) ∈ marks :=
    ⟨.inr (.inr (Set.mem_iUnion_of_mem k (Set.mem_biUnion m (.inl rfl)))), .inr (.inr (Set.mem_iUnion_of_mem k (Set.mem_biUnion m (.inr rfl))))⟩
  obtain ⟨w, sites, wa, len, rat⟩ := exists_rational γ (piece 3 A.frame) (fun _ : S.ι => b - K.centre) K.centre_mem (by simp; omega) (A := marks) ((Set.countable_range _).union
    ((Set.countable_iUnion fun k => ((sV k).1.countable.image _).image _).union (Set.countable_iUnion fun k => (uU k).regular.choose_spec.1.biUnion (by simp))))
  replace rat : w.Rational (w.a · + (K.centre : ℤ)) marks := wa ▸ rat
  have ends : A.Ends w := ⟨sites.trans (zone_one 3).symm, fun _ => wa ▸ le_sub_iff_add_le.2 (mod_cast by omega), len⟩
  have C : (w.C : ℝ) ^ 2 ≠ 0 := by simp [w.pos.ne']
  have line x y : Λ.line (Z.prod Z) γ (fun _ => b) * Λ.box x y = Λ.box (Λ.line Z γ (fun _ => b) * x) (Λ.line Z γ (fun _ => b) * y) := by
    rw [← Λ.box_mul_box]; exact congrArg (· * _) (by simpa only [Sum.elim_lam_const_lam_const] using! (Product.box_ray (γ := γ) (X := Z) (Y := Z) b b).symm)
  let T : RationalSpanningFamily κ A (.ofHom γ.toSat) Z := {
    w, ends, a₀, a₁, b, le, marks, deg := by simp [wa], low _ := wa ▸ le_sub_iff_add_le.2 (mod_cast by omega)
    W k := (U (.inl k)).map γ.toSat.emb, t k := ((w.C : ℝ) ^ 2)⁻¹ • Λ.cast γ γ.sat (twisted γ _ b (U (.inl k))), regular k := (cU _).2.1, lies k := liesOn_hom _ (lW k)
    meets k := by rw [smul_inv_smul₀ C]; exact (cU' _).2.2
    squares k l x y := by
      simp only [smul_inv_smul₀ C, U, Sum.elim_inl, twisted, (uW _).cl_smul (Z.prod Z), map_smul_hom, map_smul_smul]
      rw [(uW k).cast_twisted (Z.prod Z) γ.toSat, (uW l).cast_twisted (Z.prod Z) γ.toSat]; exact sq k l _ _
    span := by rw [Set.range_smul, Submodule.span_smul_eq_of_isUnit _ _ (inv_ne_zero C).isUnit]; exact span_twisted _ (by simpa only [U, Sum.elim_inl, (uW _).cl_smul (Z.prod Z)]) b
    uses := ⟨fun j => .inl ⟨j, rfl⟩, fun k => Set.forall_mem_image.2 (uses (.inl k))⟩, rational := rat
    extend := by
      rintro _ ⟨Y, _, rfl⟩
      exact ⟨along γ.toSat.emb.toOpHom.toRingHom Y, inferInstance, by rw [along_along, along_along]; exact congrArg (along · Y) (RingHom.ext emb_sat)⟩ }
  refine ⟨Sum.elim (fun k => A.goal w γ.emb ((V k).map (g • ·))) ⊥, Sum.elim ⊥ (A.goal₂ w γ.emb h <| U ·),
    Sum.rec (fun k => ends.goal_good rat T.uses.1 ((sV k).1.countable.image _) (lV k) fun c m => .inr (.inl (Set.mem_iUnion_of_mem k ⟨c, m, rfl⟩))) fun _ => ⟨.bot, lies_bot, bot_le⟩,
    Sum.rec (fun _ => ⟨.bot, lies_bot, bot_le⟩) fun k => ends.goal₂_good rat T.uses.1 d' (uU k).regular.choose_spec.1 (lU k) (uses k), fun {X x r} f M c I => ?_⟩
  replace null : ∑ k, e k • T.t k ∈ products Z γ.sat := by
    simp only [T, U, Sum.elim_inl, twisted, (uW _).cl_smul (Z.prod Z), smul_comm (e _), ← Finset.smul_sum]
    refine Submodule.smul_mem _ _ ?_
    simpa only [Submodule.mem_comap, map_sum, map_smul] using! (Submodule.span_le (p := (products Z γ.sat).comap ((Λ.cast (X := Z.prod Z) γ γ.sat).toLinearMap ∘ₗ
      .mulLeft ℝ (Λ.line _ γ fun _ => b)))).2 (Set.forall_mem_image2.2 fun x mx y my => Submodule.subset_span ⟨_, Germs.mem_rational_sat (Germs.mul_mem (Germs.line_mem b) mx),
        _, Germs.mem_rational_sat (Germs.mul_mem (Germs.line_mem b) my), (γ.toSat.cast_box ..).symm.trans (congrArg _ (line x y).symm)⟩) null
  obtain ⟨P, im⟩ := I.imitation (T := T) (V := fun k => (V k).map (g • ·)) f c d box box' (fun k => ⟨(sV k).1.countable.image _, lV k, (cV k).1, (cV k).2, .inl k, rfl⟩) (span_twisted Z (by simpa only [(uV _).1.cl_smul Z]) b).ge
    (fun k l => ⟨⟨lU (.inr (k, l)), (cU (.inr (k, l))).1, (cU (.inr (k, l))).2, .inr (.inr (k, l)), rfl⟩, by simp only [twisted, (uV _).1.cl_smul Z, ← line, ← (pair (k, l)).2, T]; rfl⟩)
    (fun k => ⟨_, ⟨lU (.inl k), (cU _).1, (cU _).2, .inr (.inl k), rfl⟩, (smul_inv_smul₀ C _).symm⟩) (sW · |>.1) null
  obtain ⟨p, cl, eq⟩ := im.one 0 1
  refine ⟨p, Germs.mem_rational_of_sat cl.mem, fun y m => ?_, fun nd => (γ.toSat.cast_dot ..).symm.trans (im.isotropic (fun x m z => nd x (Germs.mem_rational_of_sat m) fun y m =>
    (γ.toSat.cast_dot ..).symm.trans (z _ (Germs.mem_rational_sat m))) ⟨cl.mem, eq⟩ (sW · |>.1) sum null)⟩
  exact (γ.toSat.cast_dot ..).symm.trans (((Λ.dot (γ := γ.sat)).map_sub₂ (r • Λ.cast γ γ.sat x) p _).trans (sub_eq_zero.2 (eq _ (Germs.mem_rational_sat m)).symm))
end GaussianVarieties.Descent
