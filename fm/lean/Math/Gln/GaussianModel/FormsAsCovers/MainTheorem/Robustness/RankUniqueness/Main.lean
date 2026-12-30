import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankUniqueness.NearlyRegularSubmodules

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Unique
open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport Products
open Products.Rough hiding rowLen
open Grand.Limit (Divisors IsConvex)
open GenericFibreTheory.Rational (Spaces)
open Values (spaces onSpaces len_spaces rank_onSpaces)
open scoped Classical

variable {P : Type} [Divisors P] {d N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝔸 : Axes (Y.all.deg H) d} {F U V W : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)}
  {M M' : Y.Mod H} {δ η x : ℝ}

section
variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring K] [BigLength K]
  (R : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ) ⥤ GrMod 𝒜 (Spaces K)) (𝔹 : Axes 𝒜 d)

variable (𝔸) in
structure Parted : Prop where
  additive : R.Additive
  exact {T : ShortComplex _} : T.ShortExact → (T.map R).ShortExact
  units : ∀ n > 0, ∃ E : Fin n → Fin n → (R ⟶ R), (∀ a b c d, E a b ≫ E c d = if b = c then E a d else 0) ∧ ∑ a, E a a = 𝟙 R
  le (U : _) (n : ℕ) : len ((R.obj U).obj (n • 𝔹.h)) ≤ len (U.obj (n • 𝔸.h)) ∧ Ranks.koszulHomologyLength₃ 𝔹 (R.obj U) (n • 𝔹.h) ≤ Ranks.koszulHomologyLength₃ 𝔸 U (n • 𝔸.h)

variable {R 𝔹}

theorem Parted.divides (k : Parted 𝔸 R 𝔹) : haveI := k.additive; (setting 𝔸 N F).Divides (setting 𝔹 N (R.obj F)) (Cls.map R) :=
  have := k.additive
  ⟨rfl, cls_surjective.forall.2 fun U => ⟨size_cls.trans_le ((sum_le_sum fun n _ => (k.le U n).1).trans size_cls.ge),
    defect_cls_eq_sum.trans_le ((sum_le_sum fun n _ => (k.le U n).2).trans defect_cls_eq_sum.ge)⟩, fun n p =>
      have := NeZero.of_pos p; let ⟨E, m, t⟩ := k.units n p; exists_part R k.exact E m t⟩

theorem units_restrict {G' B' S' A : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {ℬ : G' → S'} [GradedRing ℬ] [Ring A]
    {C : Type*} [Category C] [Abelian C] {e : G →+ G'} {φ : B →+* B'} (mem : ∀ g, ∀ b ∈ 𝒜 g, φ b ∈ ℬ (e g)) (f : A →+* B') (zero : ∀ x, f x ∈ ℬ 0)
    (comm : ∀ x {g b}, b ∈ 𝒜 g → f x * φ b = φ b * f x) {n} (E : Fin n → Fin n → A) (mul : ∀ a b c d, E a b * E c d = if b = c then E a d else 0) (total : ∑ a, E a a = 1) :
    ∃ E : Fin n → Fin n → (GrMod.restrictF C e φ mem ⟶ GrMod.restrictF C e φ mem), (∀ a b c d, E a b ≫ E c d = if b = c then E a d else 0) ∧ ∑ a, E a a = 𝟙 _ := by
  refine ⟨fun a b => ⟨fun U => ⟨fun g => U.act (e g) (e g) (f (E b a)), fun g g' s => ?_⟩, fun _ _ u => GrMod.hom_ext fun _ => (u.comm ..).symm⟩, fun a b c d => ?_, ?_⟩
  · induction s using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add _ _ x y => rw [map_add, Preadditive.add_comp, Preadditive.comp_add, x, y]
    | @homogeneous k s =>
      by_cases eq : k + g = g'
      · rw [GrMod.restrict_act e φ mem U (by simp [← eq])]
        exact (U.act_mul _ _ (mem _ _ s.2) (by rw [← eq, map_add])).symm.trans ((congrArg _ (comm _ s.2)).trans (U.act_mul _ _ (zero _) (zero_add _)))
      · rw [GrMod.act_of_ne _ s.2 eq, zero_comp, comp_zero]
  · refine NatTrans.ext (funext fun U => GrMod.hom_ext fun g => (U.act_mul _ _ (zero _) (zero_add _)).symm.trans ?_)
    rw [← map_mul, mul]; by_cases k : b = c <;> simp [k, eq_comm (a := c)]
  · refine NatTrans.ext (funext fun U => GrMod.hom_ext fun g => ?_)
    rw [NatTrans.app_sum]
    exact ((GrMod.eval 𝒜 C g).map_sum ..).trans ((map_sum (U.act (e g) (e g)) (fun a => f (E a a)) _).symm.trans (by rw [← map_sum, total, map_one, U.act_one]; rfl))

open Grand.Variety (emb late) in
open GaussianFoundations GaussianFoundations.Laurent in
theorem parted_restrict {e : G →+ Deg H} {φ : B →+* Y.all.Alg H} (mem) (J : Site ↪ Site) (spare : ∀ b, Lies (Set.range J)ᶜ (Y.all.value (φ b))) (ray : e 𝔹.h = 𝔸.h)
    (flaws : ∀ (U : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)) (n : ℕ), Ranks.koszulHomologyLength₃ 𝔹 (U.restrict e φ mem) (n • 𝔹.h) ≤ Ranks.koszulHomologyLength₃ 𝔸 U (n • 𝔸.h)) :
    Parted 𝔸 (GrMod.restrictF (Spaces Y.Cᵐᵒᵖ) e φ mem) 𝔹 := by
  have add : (GrMod.restrictF (Spaces Y.Cᵐᵒᵖ) e φ mem).Additive := ⟨rfl⟩
  refine ⟨add, fun t => (GrMod.shortExact_iff _).2 fun a => t.map_of_exact (GrMod.eval _ _ (e a)), fun n p => ?_, fun U n =>
    ⟨le_of_eq (congrArg (len <| U.obj ·) (by rw [map_nsmul, ray])), flaws U n⟩⟩
  have := NeZero.of_pos p
  obtain ⟨E, mul, total, -⟩ := GaussianFoundations.Laurent.exists_matrix_units (R := UltraPower Y.K late) (Fin n)
  let c : UltraPower Y.K late →+* Y.Ring := Y.const.comp ((Pi.constRingHom ..).comp (moveHom J))
  have deg (x) : c x ∈ Y.all.sec (0 : Deg H).1 := Summit.Model.Over.const_mem_sub (Y := Y) (fun _ => moveHom J x) (0 : Deg H) |> Y.sec_le (by simp)
  let f : UltraPower Y.K late →+* Y.all.Alg H := .mk' ⟨⟨(Y.all.of 0 <| c ·), by rw [map_one, Tests.Filtration.of_one]⟩,
    fun x y => by simpa only [map_mul] using Tests.Filtration.of_mul (deg x) (deg y) (add_zero 0)⟩ fun x y => by
      simpa using Tests.Filtration.of_add (deg x) (deg y)
  have zero (x) : f x ∈ Y.all.deg H 0 := Tests.Filtration.of_mem ..
  have comm (x) {g b} (m : b ∈ 𝒜 g) : f x * φ b = φ b * f x := by
    obtain ⟨s, i, k⟩ := Tests.Filtration.exists_of (mem _ _ m)
    replace spare := spare b
    rw [← k, Tests.Filtration.value_of i] at spare
    rw [← k]
    refine (Tests.Filtration.of_mul (deg x) i (zero_add _)).symm.trans (.trans (congrArg _ (funext fun n => ?_)) (Tests.Filtration.of_mul i (deg x) (add_zero _)))
    exact (((emb (UltraPower Y.K late) (UltraPower Y.F late)).lies_iff.2 (lies_move J (Nominal.lies x))).apart (spare.apply n)
      (disjoint_compl_right.mono_left (Set.image_subset_range ..))).commute.eq
  exact units_restrict mem f zero comm E mul total

end

theorem under_of_mono (f : U ⟶ F) [Mono f] : Under F 1 (cls U) := ⟨_, (one_nsmul (cls F)).symm ▸ isExt_mono f⟩

variable (𝔸 F) in
def IsPart (J : ℕ) (δ : ℝ) (U : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)) : Prop := ∃ (M : Y.Mod H) (_ : HasLengths M) (Z : Products.GradedSubmodules M), own (GradedSubmodules.mod Z) = cls U ∧ IsSheaf M ∧
  (∀ j ≤ J, Under F 1 (own (M.twist (j • 𝔸.h)))) ∧ IsNear (GradedSubmodules.mod Z) 𝔸.h ((· • 𝔸.h) '' Set.Iic J) δ

variable (d N) in
set_option maxHeartbeats 800000 in
theorem exists_agree [NeZero d] : ∃ (J : ℕ), ∃ x > (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {Y : ι → X.Over} {H : ι → _} {L : ι → Ranks.Stage d}
    {𝔸 : ∀ i, Axes ((Y i).all.deg (H i)) d} {𝔹 : ∀ i, Axes (L i).𝒜 d} {R : ∀ i, _ ⥤ (L i).Mod} {F : ∀ _ : ι, _} {T : ∀ _ : ι, ShortComplex _} {σ τ σ' τ'} {Λ δ : ℝ},
    (∀ i, Parted (𝔸 i) (R i) (𝔹 i)) → (∀ i, (𝔹 i).h = (L i).h ∧ (L i).κ.unit = ∅) → letI B i := (R i).obj (F i)
    Cancel 𝒰 𝔹 N B Λ σ τ → Cancel 𝒰 𝔹 N B Λ σ' τ' → Short 𝒰 𝔹 N B (cls <| B ·) →
    (∀ ε > 0, ∃ η > 0, ∀ M : ∀ i, (L i).Mod, (∀ᶠ i in 𝒰, (setting (𝔹 i) N (B i)).Fit η x (cls (M i))) → |σ M - σ' M| ≤ ε) → 0 < δ →
    (∀ᶠ i in 𝒰, Same ((Y i).all.axes (H i)) (𝔸 i) ∧ IsAmple ((Y i).all.rich (H i)) (𝔸 i).h ∧ (T i).ShortExact ∧ ∀ U ∈ [(T i).X₁, (T i).X₂], Unique.IsPart (𝔸 i) (F i) J δ U) →
      |σ (fun i => (R i).obj (T i).X₃) - σ' fun i => (R i).obj (T i).X₃| ≤ 30 * (Λ + N) * (x * δ) := by
  obtain ⟨J, y, y0, goes⟩ := goes d N
  obtain ⟨k, big⟩ := exists_nat_ge (y + 1 + N)
  have N0 := N.cast_nonneg (α := ℝ); have k0 : (0 : ℝ) < k := by linarith only [big, y0, N0]
  refine ⟨J + N, k, k0, fun {P ι _ X 𝒰 Y H L 𝔸 𝔹 R F T σ τ σ' τ' Λ δ} parted ray c c' bed tiny δ0 good => ?_⟩
  have _ (i) := (parted i).additive
  have ext (i) {a b c} : Unique.IsExt a b c → Unique.IsExt (Cls.map (R i) a) (Cls.map (R i) b) (Cls.map (R i) c) := by
    rintro ⟨_, t, rfl, rfl, rfl⟩; exact ⟨_, (parted i).exact t, rfl, rfl, rfl⟩
  have key (U : ∀ i, _) (m : ∀ i, U i ∈ [(T i).X₁, (T i).X₂]) : |σ (fun i => (R i).obj (U i)) - σ' fun i => (R i).obj (U i)| ≤ 12 * (Λ + N) * (k * δ) ∧
      ∀ᶠ i in 𝒰, (setting (𝔹 i) N ((R i).obj (F i))).Fit δ k (cls ((R i).obj (U i))) := by
    refine ⟨le_of_forall_pos_le_add fun ε ε0 => ?_, good.mono fun i ⟨_, _, _, part⟩ => ?_⟩
    · obtain ⟨η, η0, tiny⟩ := tiny _ (half_pos ε0)
      refine (c.agree ray c' bed k0 δ0 tiny (good.mono fun i ⟨_, am, _, part⟩ => ?_)).trans (by linarith only)
      obtain ⟨M, _, Z, e, sheaf, under, reg⟩ := part _ (m i)
      have := goes (𝔸 i) sheaf am δ0 η0 (fun j l => under j (by omega)) (reg.mono (Set.image_mono (Set.Iic_subset_Iic.2 (by omega)))) 0 zero_le
      rw [show ownTwist (GradedSubmodules.mod Z) ((0 + 0) • (𝔸 i).h) = _ from (moduleClass_twist_zero (M := GradedSubmodules.mod Z) (zero_nsmul (𝔸 i).h)).trans e] at this
      exact (parted i).divides.exists_pairs δ0 η0.le (this.mono δ0 η0.le (by linarith only [big, N0]))
    obtain ⟨M, _, Z, e, -, under, reg⟩ := part _ (m i)
    obtain ⟨⟨j, l, _, s⟩, f⟩ := e ▸ Under.fit_own_mod (N := N) (𝔸 := 𝔸 i) (Z := Z) (x := k) (η := δ) (moduleClass_twist_zero (M := M) (zero_nsmul (𝔸 i).h) ▸ under 0 zero_le)
      (by push_cast; linarith only [big, y0, N0]) (fun n l => isNear_iff.1 reg _ rfl _ ⟨n, le_add_left l, rfl⟩) (by gcongr ?_ * _; linarith only [big, y0])
    exact ⟨⟨j, l, _, map_nsmul (Cls.map (R i)) .. ▸ ext i s⟩, ((parted i).divides.le (cls (U i))).2.trans f⟩
  obtain ⟨⟨u, f⟩, v, g⟩ := And.intro (key _ fun _ => .head _) (key _ fun _ => .tail _ (.head _))
  have e := good.mono fun i k => ext i ⟨_, k.2.2.1, rfl, rfl, rfl⟩
  have s : Short 𝒰 𝔹 N _ fun i => cls ((R i).obj (T i).X₂) := let ⟨m, l⟩ := bed; ⟨k * m, (g.and l).mono fun _ h => (size_le_of_fit h.1).trans (mul_le_mul_of_nonneg_left h.2 k0.le)⟩
  have sub {σ} (r : Ranks.IsRank 𝒰 (L := L) N σ) := r.ext (T := fun i => (T i).map (R i)) (good.mono fun i k => (parted i).exact k.2.2.1)
    (s.isFit_of_short ray (.of_forall fun _ => rfl)) ((s.parts e).2.isFit_of_short ray (.of_forall fun _ => rfl))
  have cancel {σ τ} (c : Cancel 𝒰 𝔹 N (fun i => (R i).obj (F i)) Λ σ τ) := And.intro (And.intro
    (abs_le.1 (c.le k0 δ0 (f.mono fun _ h => ⟨0, _, .zero k0.le δ0.le, h, .refl _⟩))) (abs_le.1 (c.le k0 δ0 (g.mono fun _ h => ⟨0, _, .zero k0.le δ0.le, h, .refl _⟩))))
    (abs_le.1 (c.le (M := fun i => (R i).obj (T i).X₃) k0 δ0 ((f.and (g.and e)).mono fun _ h => ⟨_, _, h⟩)))
  simp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃] at sub
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [abs_le.1 u, abs_le.1 v, sub c.1, sub c.2, sub c'.1, sub c'.2, cancel c, cancel c', mul_nonneg N0 (mul_pos k0 δ0).le]

end FormsAsCovers.Summit.Robustness.Unique
