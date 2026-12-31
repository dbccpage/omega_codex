import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FreeLatticeLimit

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

section
variable {P V V' κ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] [AddCommGroup V'] [Module Y.Cᵐᵒᵖ V']
  {J : Site ↪ Site} {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {ρ' : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V'} {Z : Deg H → Submodule Y.Cᵐᵒᵖ V} {r : ℝ} {o : Prop} {a e : Deg H}

theorem gen_iSup {π : κ → V →ₗ[Y.Cᵐᵒᵖ] V'} (comm : ∀ i s v, π i (ρ s v) = ρ' s (π i v)) (A : κ → Submodule Y.Cᵐᵒᵖ V) (D) :
    gen J ρ' (Rk.closure (⨆ i, (A i).map (π i))) D = Rk.closure (⨆ i, (gen J ρ (A i) D).map (π i)) := by
  refine (((Same.iSup fun _ => .iSup fun _ => (Same.closure _).symm.map _).trans (.of_eq ?_)).trans (Same.iSup fun i => (Same.closure _).map (π i))).closure_eq
  simp only [Submodule.map_iSup, ← Submodule.map_comp, iSup_subtype']
  exact iSup_comm.trans (iSup_congr fun i => iSup_congr fun s => congrArg (Submodule.map · _) (LinearMap.ext fun v => (comm ..).symm))

theorem same_site (γ : 𝔖) {π : κ → V →ₗ[Y.Cᵐᵒᵖ] V'} {A : κ → Submodule Y.Cᵐᵒᵖ V} {B} (e : Rk.closure (⨆ i, (A i).map (π i)) = B) :
    Same Rk (⨆ i, (site γ (A i)).map (siteMap γ (π i))) (site γ B) := by
  rw [show ⨆ i, (site γ (A i)).map (siteMap γ (π i)) = _ from ((site γ).map_iSup fun i => (A i).map (π i)).symm, ← e]
  exact ⟨(Rk_site ..).trans (Same.closure _).1, (Rk_site ..).trans (Same.closure _).2⟩

theorem IsImage.exists_graph (h : IsImage ρ r Z o) : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module Y.Cᵐᵒᵖ U) (σ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ U) (F : Deg H → _) (π : U →ₗ[Y.Cᵐᵒᵖ] V),
    IsImage σ r F True ∧ (∀ s v, π (σ s v) = ρ s (π v)) ∧ ∀ a, Cvx a → Z a = Rk.closure ((F a).map π) := by
  obtain ⟨E, size, ⟨U, _, _, σ, i, inj⟩, e, -, eq⟩ := h
  let f : Into E.M ((LinearMap.prodMapRingHom ..).comp (σ.prod ρ)) := ⟨fun a => (i.val a).prod (e.val a), fun _ _ _ m v => congrArg₂ Prod.mk (i.comm m v) (e.comm m v)⟩
  refine ⟨U × V, _, _, _, fun a => Rk.closure (f.val a).range, .snd .., ⟨E, size, ⟨U, _, _, σ, i, inj⟩, f, fun _ _ c _ _ k => inj c (congrArg Prod.fst k), fun _ _ => rfl⟩,
    fun _ _ => rfl, fun a c => ?_⟩
  rw [eq a c, ← ((Same.closure _).map _).closure_eq, ← LinearMap.range_comp]; rfl

theorem IsImage.exists_step (h : IsImage ρ r Z o) (old : IsAmple (Y.all.rich H) a) (c : Cvx e) : ∃ π : Fin (d + 1) → Module.End Y.Cᵐᵒᵖ V,
    (∀ i s v, π i (ρ s v) = ρ s (π i v)) ∧ Z (a + (d + 1) • e) = Rk.closure (⨆ i, (Z (a + d • e)).map (π i)) := by
  obtain ⟨y, chart, mem, -⟩ := X.self.all.params c
  have cv (n : ℕ) : Cvx (a + n • e) := ((cvx old).add (c.smul n.cast_nonneg)).congr
  refine ⟨fun i => onGround (.refl _) ρ (y i), fun i => (UltraPower.mk_surjective late).forall.2 fun s v => DFunLike.congr_fun
    (Commute.map (Subring.mem_center_iff.1 (((shift Y (.refl _)).proper (Tests.Space.polar H).2).central (y i)) s) (ρ.comp Y.fn)).eq.symm v, le_antisymm ?_ (h.closed (cv _)
    ((Rk.closure_left ..).trans (Rk.eq_zero (iSup_le fun i => Submodule.map_le_iff_le_comap.2 (h.maps (cv _) (cv _) (Y.sec_le (le_of_eq (by push_cast; module)) (pull_mem Y _ (mem i))))))))⟩
  obtain ⟨a, am, rfl⟩ : ∃ v, IsAmple (Y.all.rich H) v ∧ v + v = a := ⟨_, old.smul one_half_pos, by module⟩
  rw [show a + a + (d + 1) • e = a + (d + 1) • e + a from add_right_comm .., ← h.gen_eq (.refl _) (b := a + (d + 1) • e) am ((cvx am).add (c.smul (d + 1).cast_nonneg)).congr]
  refine Covers.gen_le (Rk.closed_closure _) fun s m v i => Rk.le_closure _ ?_
  obtain ⟨t, n, rfl⟩ := exists_sum_of_koszul (N := fun k => X.self.all.sec (a.1 + k • e.1)) m fun _ => koszul_of_isChart chart (cvx am)
  rw [map_sum, LinearMap.sum_apply]
  refine sum_mem fun k _ => Submodule.mem_iSup_of_mem k ?_
  rw [Subring.mem_center_iff.1 (y k).2, map_mul]
  exact ⟨_, h.maps (cvx am) (cv _) (Y.sec_le (le_of_eq (by push_cast; module)) (pull_mem Y _ (n k))) i, rfl⟩

theorem IsImage.grows (h : IsImage ρ r Z o) {b : Deg H} (x : Cvx a) (y : Cvx b) (l : a.1 ≤ b.1) : Z a ≤ Z b ∧ Rk (Z b) (Z a) ≤ .ofReal (r * X.vol b - r * X.vol a) := by
  have one : 1 ∈ Y.all.sec ↑(b - a) := Y.all.one (sub_nonneg.2 l)
  refine ⟨fun v m => by simpa using h.maps x y one m, ?_⟩
  obtain ⟨E, size, ⟨U, _, _, σ, i, inj⟩, e, -, eq⟩ := h
  have ker := ker_eq (s := (1 : Y.Ring)) (b := b) (E.finite a)
  rw [LinearMap.ker_eq_bot.2 (.of_comp (f := i.val b) (by simpa only [Function.comp_def, i.comm one, map_one] using! inj x)), Rk.self, ENNReal.toReal_zero, eq_comm, sub_eq_zero] at ker
  rw [eq a x, eq b y, Rk.closure_left, Rk.closure_right, Rk.range_left, ← size a x, ← size b y, show E.size a = _ from ker, show E.size b = dim E.M b from rfl, ← coker_eq (E.finite b),
    ENNReal.ofReal_toReal (Rk_row_ne_top (E.finite b) _ _)]
  exact Rk.anti_right fun _ ⟨v, k⟩ => ⟨v, by simpa [← k] using (e.comm one v).symm⟩

end

variable {P K ι κ Ω : Type} [Divisors P] [OpField K] {d e : ℕ} [NeZero e] {X : Summit.Model P d} {H : (convex P).Convex} {𝓨 : Blur.True.Polarised K Unit e}
  {distant : Bool} {W : Widths X distant} {Q : ℕ → P → ℝ} (f : 𝓨.F →ₒ X.self.Fn)

section
variable {R V V' : ι → Type} [∀ q, Ring (R q)] {T : Bridge.Limit R} [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] [∀ q, AddCommGroup (V' q)] [∀ q, Module (R q) (V' q)]
  (α : Robustness.Bridge.Action X.self.Fn V T) (α' : Robustness.Bridge.Action X.self.Fn V' T)

def spanOn (A : ℚ → ∀ q, Submodule (R q) (V q)) (F : Set (ℚ × (Ω → 𝓨.Lim))) (t : ℚ) : Submodule (∀ q, R q) (Ω → α.Far) :=
  ⨆ p ∈ F, (α.sub (A (t - p.1))).map (.pi fun ω => α.hom (UltraPower.map late f (p.2 ω)))

variable (W Q) in
structure IsThick (𝒢 : Finset ℚ) (m : ℝ) (A : ℚ → ∀ q, Submodule (R q) (V q)) : Prop where
  keeps ⦃a z⦄ : W.Keeps Q a z → ∀ t, T.len (fun q => (A t q).map (α.act q (z (α.term q)))) (A (a + t)) = 0
  le ⦃Ω : Type⦄ [Finite Ω] ⦃Gen Rel : Set (ℚ × (Ω → 𝓨.Lim))⦄ (t : ℚ) : (∀ p ∈ Gen ∪ Rel, ∀ ω, p.2 ω ∈ (Blur.ModuleRanks.sections 𝓨.Lim).sec p.1) →
    T.G (spanOn f α A Gen t) (spanOn f α A Rel t) ≤
      .ofReal m * ∑ g ∈ 𝒢, 𝓨.geometry.G (Blur.spanOf (fun t : ℚ => 𝓨.geometry.Γ t) Gen (t - g)) (Blur.spanOf (fun t : ℚ => 𝓨.geometry.Γ t) Rel (t - g))

omit [NeZero e] in
theorem spanOn_le [Fintype κ] {π : κ → ∀ q, V q →ₗ[R q] V' q} (comm : ∀ i q s v, π i q (α.act q s v) = α'.act q s (π i q v)) (term : α.term = α'.term)
    {A : κ → ℚ → ∀ q, Submodule (R q) (V q)} {A' : ℚ → ∀ q, Submodule (R q) (V' q)} (eq : ∀ t q, Same (T.ℓ q) (⨆ i, (A i t q).map (π i q)) (A' t q)) (Gen Rel : Set (ℚ × (Ω → 𝓨.Lim))) (t) :
    T.G (spanOn f α' A' Gen t) (spanOn f α' A' Rel t) ≤ ∑ i, T.G (spanOn f α (A i) Gen t) (spanOn f α (A i) Rel t) := by
  choose g lift using fun i => show ∃ g : α.Far →ₗ[∀ q, R q] α'.Far, g ∘ₗ α.far = α'.far ∘ₗ T.map (π i) from
    ⟨α.shares.liftQ (α'.far ∘ₗ T.map (π i)) (iSup_le fun z => by
      rw [LinearMap.ker_comp, α'.ker_far, ← Submodule.map_le_iff_le_comap, ← T.lim_map]
      exact le_iSup_of_le z (Submodule.map_mono (fam_mono fun q => Submodule.map_le_iff_le_comap.2 fun _ ⟨v, e⟩ => ⟨_, e ▸ (comm i q _ v).symm⟩))), rfl⟩
  have rows (t) : Same T.G (α'.sub (A' t)) (⨆ i, (α.sub (A i t)).map (g i)) := by
    have := T.lim_biSup Set.finite_univ fun i q => (A i t q).map (π i q)
    simp only [iSup_univ] at this
    rw [(α'.sub_mono (bot_unique (ultralimit_le (.of_forall fun q => (eq t q).2.le)))).antisymm (α'.sub_mono (bot_unique (ultralimit_le (.of_forall fun q => (eq t q).1.le))))]
    refine (α'.same_sub _).symm.trans (.trans (.of_eq ?_) (Same.iSup fun i => (α.same_sub _).map _))
    simp only [this, Submodule.map_iSup, T.lim_map, ← Submodule.map_comp, lift]
  have same (F : Set (ℚ × (Ω → 𝓨.Lim))) : Same T.G (spanOn f α' A' F t) (⨆ i, (spanOn f α (A i) F t).map ((g i).compLeft Ω)) := by
    refine (Same.iSup fun _ => .iSup fun _ => (rows _).map _).trans (.of_eq ?_)
    simp only [spanOn, Submodule.map_iSup, ← Submodule.map_comp, iSup_subtype']
    refine iSup_comm.trans (iSup_congr fun i => iSup_congr fun p => congrArg (Submodule.map · _) (LinearMap.ext (α.far_surjective.forall.2 (T.cls_surjective.forall.2 fun v => funext fun ω => ?_))))
    obtain ⟨z, e⟩ := UltraPower.mk_surjective late (UltraPower.map late f (p.1.2 ω))
    have lift (v) : g i (α.far v) = α'.far (T.map (π i) v) := congr($(lift i) v)
    change α'.hom _ (g i _) = g i (α.hom _ _)
    rw [← e, α.hom_far, lift, lift, α'.hom_far]
    exact congrArg (fun v => α'.far (T.cls v)) (funext fun q => (term ▸ comm i q (z (α.term q)) (v q) :).symm.trans (by rw [← term]; rfl))
  rw [(same Gen).eq (same Rel)]
  exact (T.G.iSup_le_sum ..).trans (Finset.sum_le_sum fun i _ => (T.G.anti_right (le_iSup _ i)).trans (T.G.map_le ..))

variable {f α α'} {𝒢 : Finset ℚ} {m m' : ℝ}

theorem IsThick.shift {A s} (h : IsThick W Q f α {0} m A) (i : s ∈ 𝒢) (l : m ≤ m') : IsThick W Q f α 𝒢 m' fun t => A (t - s) :=
  ⟨fun a _ k t => (add_sub_assoc a t s).symm ▸ h.keeps k _, fun _ _ _ _ t mem => by
    have := h.le (t - s) mem
    simp only [spanOn, sub_right_comm t s, Finset.sum_singleton, sub_zero] at this ⊢
    exact this.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal l) (by rw [← Finset.add_sum_erase _ _ i]; exact le_self_add))⟩

theorem IsThick.sum [Fintype κ] {A : κ → ℚ → ∀ q, Submodule (R q) (V q)} {A' : ℚ → ∀ q, Submodule (R q) (V' q)} (h : ∀ i, IsThick W Q f α 𝒢 m (A i)) (π : κ → ∀ q, V q →ₗ[R q] V' q)
    (comm : ∀ i q s v, π i q (α.act q s v) = α'.act q s (π i q v)) (term : α.term = α'.term) (eq : ∀ t q, Same (T.ℓ q) (⨆ i, (A i t q).map (π i q)) (A' t q))
    (l : Fintype.card κ * m ≤ m') : IsThick W Q f α' 𝒢 m' A' := by
  refine ⟨fun a z k t => bot_unique ((ultralimit_mono (.of_forall fun q => ?_)).trans ((ultralimit_sum .univ _).trans (Finset.sum_eq_zero fun i _ => (h i).keeps k t)).le),
    fun _ _ _ _ t mem => (spanOn_le f α α' comm term eq ..).trans ((Finset.sum_le_sum fun i _ => (h i).le t mem).trans ?_)⟩
  · rw [← ((eq t q).map _).eq (eq _ q), Submodule.map_iSup]
    refine ((T.ℓ q).iSup_le_sum ..).trans (Finset.sum_le_sum fun i _ => le_trans ((T.ℓ q).mono ?_ (le_iSup _ i)) ((T.ℓ q).map_le (π i q) ..))
    rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, by rw [comm, term]⟩
  grw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Finset.card_univ, l]

theorem IsThick.ambient {c : LevelIndexing ι} {act Γ A} (L : W.Lattices (V := V) Q c T.𝒰 T.ℓ act Γ) (holds : W.Holds f 𝓨.tower Q) (h : IsThick W Q f L.action 𝒢 m A)
    (l : ∀ t q, A t q ≤ c.row Q Γ t q) : (L.ambient holds).IsThick T.G 𝓨.geometry.toSpace 𝒢 m.toNNReal fun t => L.action.sub (A t) := by
  refine ⟨⟨⟨⟨fun _ _ => map_add .., fun _ _ => map_mul ..⟩, fun x y s m => ?_, by simp [Blur.ModuleRanks.SubquotientModule₂.Stable]⟩, fun _ _ _ _ t m => (T.G.anti_right le_sup_left).trans (h.le t m)⟩,
    fun t => L.action.sub_mono (bot_unique (ultralimit_le (.of_forall fun q => ((T.ℓ q).eq_zero (l t q)).le)))⟩
  obtain ⟨z, good, rfl⟩ := holds.exists_good m
  simpa [Terms.mk_seq] using! L.action.map_sub_le (h.keeps good.2 x)

end

variable {f} {c : LevelIndexing ι} {𝒰 : Ultrafilter ι} {Y : ι → X.Over} {V : ι → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module (Y q).Cᵐᵒᵖ (V q)]
  {Z : ∀ q, Deg H → Submodule (Y q).Cᵐᵒᵖ (V q)} {B : ι → Deg H} {v : ι → ℝ} {m μ : ℝ} {o : Prop}

variable (𝒰 Y) in
abbrev limitOf : Bridge.Limit fun q => (Y q).Cᵐᵒᵖ := .of 𝒰 fun q => .id (Y q).Cᵐᵒᵖ

abbrev action (γ : 𝔖) (runs : c.Runs 𝒰) (J : Site ↪ Site) (ρ : ∀ q, (Y q).Fn →+* Module.End (Y q).Cᵐᵒᵖ (V q)) : Robustness.Bridge.Action X.self.Fn (Sited γ <| V ·) (limitOf 𝒰 Y) :=
  ⟨c.term, fun q => (siteEnd γ).comp (onFn (TestsBoundedBy.even.trans J) (ρ q)), runs.term⟩

variable {ρ : ∀ q, (Y q).Fn →+* Module.End (Y q).Cᵐᵒᵖ (V q)} (h : FreeLatticeLimitHypotheses W Q f) (γ : 𝔖) (runs : c.Runs 𝒰) (deg : ∀ j, Q j ∈ Deg H ∧ W.W j ∈ Deg H) (J : Site ↪ Site) (m0 : 0 < m)
  (image : ∀ q, IsImage (ρ q) (m / v q) (Z q) o) (am : ∀ q, IsAmple (X.self.all.rich H) (B q)) (vol : HasVolumes e W Q c 𝒰 (B · |>.1) v μ)
include h deg m0 image am vol

omit image in
theorem FreeLatticeLimitHypotheses.isFree (free : ∀ q, IsImage (ρ q) (m / v q) (Z q) True) :
    ∃ L : W.Lattices Q c (limitOf 𝒰 Y).𝒰 (limitOf 𝒰 Y).ℓ (action γ runs J ρ).act fun D q => site γ (gen (TestsBoundedBy.even.trans J) (ρ q) (Z q (B q)) D),
      (L.ambient h.holds).IsFree (limitOf 𝒰 Y).G 𝓨.geometry.toSpace (m * μ / 𝓨.tower.v).toNNReal := by
  obtain ⟨L, size, sharp⟩ := h.isSharp runs deg J m0 free am vol
  replace size (t) := (congrArg (ulim 𝒰) (funext fun q => Rk_site γ _ ⊥)).trans (size t)
  refine ⟨⟨runs, L.maps, fun t => (size t).trans_ne ENNReal.ofReal_ne_top, fun t δ z => (L.steady t δ z).imp fun _ => .imp_right (·.mono fun _ => (Rk_site ..).trans_le)⟩,
    Sharp.isFree (T := limitOf 𝒰 Y) h.holds _ (fun κ _ z a r p l ε k => (sharp z a p l ε k).mono fun q => .imp fun y => .imp_right (le_trans (le_of_eq ?_))) (mul_pos m0 vol.pos).le size⟩
  exact .trans (by rw [OrderIso.map_sup, OrderIso.map_iSup]; rfl) (Rk_site γ ..)

theorem FreeLatticeLimitHypotheses.isThick : IsThick W Q f (action γ runs J ρ) {0} (m * μ / 𝓨.tower.v) (c.row Q fun D q => site γ (gen (TestsBoundedBy.even.trans J) (ρ q) (Z q (B q)) D)) := by
  choose U _ _ σ F π free comm eq using fun q => (image q).exists_graph
  obtain ⟨L, key⟩ := h.isFree γ runs deg J m0 am vol free
  exact IsThick.sum (α := action γ runs J σ) (κ := Unit) (m := m * μ / 𝓨.tower.v) (A := fun _ => c.row Q fun D q => site γ (gen (TestsBoundedBy.even.trans J) (σ q) (F q (B q)) D))
    (fun _ => ⟨fun _ _ k => k L, fun _ _ _ _ t mem => le_trans (QuaternionForms.Gauge.anti_right _ (sup_le le_rfl (Submodule.pi_univ_bot.trans_le bot_le))) (key.thick.le t mem)⟩)
    (fun _ q => siteMap γ (π q)) (fun _ q _ => comm q _) rfl
    (fun t q => same_site γ (π := fun _ => π q) ((gen_iSup (π := fun _ : Unit => π q) (fun _ => comm q) ..).symm.trans (by rw [iSup_const, ← eq q _ (cvx (am q))]))) (by simp)

theorem FreeLatticeLimitHypotheses.isThick_add {a : ι → Deg H} (cv : ∀ q, Cvx (a q)) (short : ∀ q, IsAmple (X.self.all.rich H) (B q - d • a q)) (n : ℕ) :
    IsThick W Q f (action γ runs J ρ) {0} ((d + 1) ^ n * (m * μ / 𝓨.tower.v)) (c.row Q fun D q => site γ (gen (TestsBoundedBy.even.trans J) (ρ q) (Z q (B q + n • a q)) D)) := by
  induction n with
  | zero => simpa using h.isThick γ runs deg J m0 image am vol
  | succ n ih =>
    choose π comm eq using fun q => (image q).exists_step (a := B q - d • a q + n • a q) ((short q).add ((cv q).smul n.cast_nonneg).nef) (cv q)
    refine IsThick.sum (fun _ => ih) (fun i q => siteMap γ (π q i)) (fun i q _ => comm q i _) rfl (fun t q => same_site γ (π := π q) ?_) (le_of_eq (by simp; ring))
    replace eq := eq q
    rw [show B q - d • a q + n • a q + d • a q = B q + n • a q by module, show B q - d • a q + n • a q + (d + 1) • a q = B q + (n + 1) • a q by module] at eq
    exact (gen_iSup (comm q) (fun _ => Z q (B q + n • a q)) _).symm.trans (by rw [← eq])

end FormsAsCovers.Summit.Robustness.Covers
