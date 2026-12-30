import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.SheetData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.MonomialGenerators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ProductFreeLattice

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Far.Halves Tests.Filtration Values Finset
open Grand.Variety (od ev emb)
open QuaternionForms (Rk)
open Ranks (koszulHomologyLength₃ weight)
open scoped Grand.Volume ENNReal
variable {P ι : Type} [Divisors P] {d N K : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {η : ℝ}

section
variable (𝒰 : Ultrafilter ι) {𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self} {h : ι → Deg H} (am : ∀ i, Transport.IsAmple (X.self.all.rich H) (h i)) (κ : ι → Ranks.Kind (X.self.all.deg H))

variable (N η) in
def IsAdmissibleSetting (D : ι → Set (P → ℝ)) (M : ∀ i, (stage (𝕋 i) (am i) (κ i)).Mod) : Prop := ∃ (Γ : ∀ i, Bed H (𝕋 i)) (M' : ∀ i, (stage (𝕋 i) (am i) (κ i)).Mod) (f : ∀ i, M i ⟶ M' i),
  IsUniform 𝒰 (H := fun _ => H) h N Γ ∧ ∀ᶠ i in 𝒰, Covers (Γ i) (D i) (h i) N η (M' i) ∧ ∀ n ∈ Icc 1 N, RamanujanBound.isoError ((f i).app (n • h i)) ≤ η

variable {𝒰 am κ} in
theorem IsAdmissibleSetting.of_eventually {D : ι → _} {M : ∀ i, (stage (𝕋 i) (am i) (κ i)).Mod} (Γ : ∀ i, Bed H (𝕋 i)) (uniform : IsUniform 𝒰 (H := fun _ => H) h N Γ)
    (near : ∀ᶠ i in 𝒰, ∃ (M' : _) (f : M i ⟶ M'), Covers (Γ i) (D i) (h i) N η M' ∧ ∀ n ∈ Icc 1 N, RamanujanBound.isoError (f.app (n • h i)) ≤ η) : IsAdmissibleSetting N η 𝒰 am κ D M := by
  have : ∀ i, Nonempty (Σ M', M i ⟶ M') := fun i => ⟨M i, 0⟩
  obtain ⟨x, spec⟩ := (Filter.skolem (α := fun i => Σ M', M i ⟶ M')).1 (near.mono fun _ => Sigma.exists'.1)
  exact ⟨Γ, _, (x · |>.2), uniform, spec⟩

variable {𝒰 am κ} in
theorem IsAdmissibleSetting.ranks {D M} (bed : IsAdmissibleSetting N η 𝒰 (𝕋 := 𝕋) am κ D M) (fit : Ranks.IsFit 𝒰 N M) (unit : ∀ i, (κ i).unit = ∅) :
    ∃ (Γ : ∀ i, Bed H (𝕋 i)) (M' : ∀ i, (stage (𝕋 i) (am i) (κ i)).Mod), IsUniform 𝒰 (H := fun _ => H) h N Γ ∧ (∀ σ, Ranks.IsRank 𝒰 N σ → |σ M - σ M'| ≤ N * (N * η)) ∧
      ∀ᶠ i in 𝒰, Covers (Γ i) (D i) (h i) N η (M' i) ∧ ∀ n ∈ Icc 1 N, |RamanujanBound.len ((M i).obj (n • h i)) - RamanujanBound.len ((M' i).obj (n • h i))| ≤ η := by
  obtain ⟨Γ, M', f, uniform, near⟩ := bed
  have len := near.mono fun i => And.imp_right fun k n m => (RamanujanBound.abs_len_sub_le ((f i).app (n • h i))).trans (k n m)
  refine ⟨Γ, M', uniform, fun σ rank => rank.near f fit ?_ (near.mono fun _ k => (sum_le_card_nsmul _ _ _ k.2).trans (by simp)), len⟩
  exact fit.elim fun m k => ⟨m + η, (k.and len).mono fun i k n l => ⟨by linarith [(k.1 n l).1, (abs_le.1 (k.2.2 n l)).1], by simp [Ranks.Kind.Inverts, unit]⟩⟩
end

def IsBaseLattice (𝕋 : Summit.Near.EvenSiteBaseChange X.self) (M : RamanujanBound.GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) : Prop :=
  ∃ (Γ : Bed H 𝕋) (j : _), Γ.G = ⊤ ∧ Γ.R.IsRowMatrixModel M j ∧ ∀ a v ω, 0 ≤ v.1 ∨ IsConvex v.1 → 0 ≤ ω → Hall Γ.R a v ω

theorem val_one {g : Deg H} (z : 0 ≤ g.1) : ev (X.self.fn (X.self.all.value (X.self.all.of g 1))) = 1 := by rw [value_of (X.self.all.one z), map_one, map_one]

theorem dim_le {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {Γ : Bed H 𝕋} {M j a} (of : Γ.R.IsRowMatrixModel M j) (good : Γ.G a) : .ofReal (Γ.R.dim a) ≤ Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) ⊥ :=
  (QuaternionForms.Mx.Rk_img _).ge.trans ((Rk.triangle _ (j a).range _).trans (by simpa [(of.shows good).dense] using Rk.map_le (j a) ⊤ ⊥))

theorem isUniform_of {𝒰 : Ultrafilter ι} {𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self} {h : ι → Deg H} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (V i)]
    {χ : ∀ i, X.self.all.Alg H →+* Module.End (𝕋 i).base.Cᵐᵒᵖ (V i)} (F : ∀ i, Sub (X.self.all.deg H) (χ i)) {Γ : ∀ i, Bed H (𝕋 i)} {j : ∀ i, _}
    (of : ∀ i, (Γ i).R.IsRowMatrixModel ((F i).mod (.sum ∅ id)) (j i)) (all : ∀ i, (Γ i).G = ⊤) (hall : ∀ i a v ω, 0 ≤ v.1 → 0 ≤ ω → Hall (Γ i).R a v ω)
    (one : ∀ i (g : Deg H), 0 ≤ g.1 → χ i (X.self.all.of g 1) = 1) (pos : ∀ᶠ i in 𝒰, 0 ≤ (h i).1) (le : N ≤ K) (fin : limsup (fun i => Rk ((F i).row (K • h i)) ⊥) 𝒰 ≠ ∞) :
    IsUniform 𝒰 (H := fun _ => H) h N Γ := by
  obtain ⟨B, lt⟩ := ENNReal.exists_nat_gt fin
  refine ⟨B, fun ω pω => eventually_mem_nhdsWithin.mono fun θ pθ => ?_⟩
  filter_upwards [pos, (tendsto_limsup ..).eventually_le_const lt] with i pos short x m
  refine ⟨ENNReal.ofReal_le_natCast.1 ((dim_le (of i) (by rw [all]; trivial)).trans ((Sub.len_mod Rk).trans_le ((Rk.mono ((F i).le_of_one (of_mem _ 1) (one i _ ?_)) bot_le).trans short))),
    hall i _ _ _ (smul_nonneg (le_of_lt pθ) pos) pω.le⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← sub_smul]; exact smul_nonneg (sub_nonneg.2 (m.2.trans (Nat.cast_le.2 le))) pos

variable (d K) in
def coverApproxConstantCost : ℝ := (1 + weight d) * (1 + weight d) * (1 + (d + 2) ^ K)

set_option maxHeartbeats 800000 in
theorem covers_near {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {h : Deg H} {V W : Type} [AddCommGroup V] [Module 𝕋.base.Cᵐᵒᵖ V] [AddCommGroup W] [Module 𝕋.base.Cᵐᵒᵖ W]
    {φ : X.self.all.Alg H →+* Module.End 𝕋.base.Cᵐᵒᵖ V} {χ : X.self.all.Alg H →+* Module.End 𝕋.base.Cᵐᵒᵖ W} {A A' C : Sub (X.self.all.deg H) φ} {F : Sub (X.self.all.deg H) χ} {D}
    (am : Transport.IsAmple (X.self.all.rich H) h) {Γ : Bed H 𝕋} {j u} (bed : Γ.R.IsRowMatrixModel (F.mod (.sum ∅ id)) j) (map : IsMap χ φ u) (onto : F.map map = A')
    (one : ∀ g : Deg H, 0 ≤ g.1 → φ (X.self.all.of g 1) = 1) (small : Transport.AreSmall X.self D ((N : ℝ)⁻¹ • h)) (fin : F.IsFinite) (late : N + d < K) (le : A ≤ A') (pos : 0 ≤ η)
    (near : ∀ n ∈ Icc 1 (2 * K + d + 1), Rk (A'.row (n • h)) (A.row (n • h)) ≤ .ofReal η) (reg : ∀ n ∈ Icc 1 (2 * K), koszulHomologyLength₃ am.axes (A.sp C) (n • h) ≤ η)
    (kills : Rk ((A'.moved (killed N h D)).row (K • h)) (C.row (K • h)) ≤ .ofReal η) :
    ∃ (M : _) (f : A.sp C ⟶ M), Covers Γ D h N (coverApproxConstantCost d K * η) M ∧ ∀ n ∈ Icc 1 N, RamanujanBound.isoError (f.app (n • h)) ≤ coverApproxConstantCost d K * η := by
  replace fin : A'.IsFinite := onto ▸ fin.map map
  have pw : 0 ≤ weight d := by unfold weight; positivity
  obtain ⟨f, rank⟩ := (fin.mono le).exists_hom (C := C) (C' := C) (u := .id) fin (fun _ _ => rfl) (fun a => (Submodule.map_id _).trans_le (le a)) fun _ => (Submodule.map_id _).le
  have error (n) (m : n ∈ Icc 1 (2 * K + d + 1)) : RamanujanBound.isoError (f.app (n • h)) ≤ η := by
    have := ENNReal.toReal_le_add ((Rk.triangle _ _ (C.row (n • h))).trans (add_le_add (near n m) le_rfl)) ENNReal.ofReal_ne_top ((fin.mono le).ne_top _)
    rw [ENNReal.toReal_ofReal pos] at this
    rw [RamanujanBound.isoError_eq, rank, fin.len_sp_obj_eq_toReal, (fin.mono le).len_sp_obj_eq_toReal, Submodule.map_id]; change (Rk _ _).toReal + (Rk _ _).toReal - 2 * (Rk _ _).toReal ≤ _; linarith
  obtain ⟨M, g, close, ⟨M', i, p, of, dense⟩, ⟨𝔸, eq, regular⟩, small, zero⟩ := exists_covers (C := C) (η := η + weight d * η) am bed map onto one small fin late
    (fun n m => (Ranks.defect_le_add_of_isoError_le (𝔸 := am.axes) f fun k _ => by rw [Transport.IsAmple.axes_h, ← add_smul]; exact error _ (mem_Icc.2 (by rw [mem_Icc] at m; omega))).2.trans (add_le_add (reg n m) le_rfl))
    ((ENNReal.toReal_le_of_le_ofReal pos kills).trans (le_add_of_nonneg_right (by positivity)))
  have pK : (0 : ℝ) ≤ (d + 2) ^ K := by positivity
  have big : η + weight d * η + weight d * ((d + 2) ^ K * (η + weight d * η)) ≤ coverApproxConstantCost d K * η := sub_nonneg.1 (by unfold coverApproxConstantCost; ring_nf; positivity)
  exact ⟨M, CategoryTheory.CategoryStruct.comp f g, ⟨⟨M', i, p, of, fun n m => (dense n m).trans (ENNReal.ofReal_le_ofReal big)⟩, ⟨𝔸, eq, (regular · · |>.trans big)⟩, small, zero⟩,
    fun n m => (RamanujanBound.isoError_comp_le (f.app _) (g.app _)).trans ((add_le_add (error n (Icc_subset_Icc_right (by omega) m))
      (close n (Icc_subset_Icc_right (by omega) m))).trans (sub_nonneg.1 (by unfold coverApproxConstantCost; ring_nf; positivity)))⟩

set_option maxHeartbeats 800000 in
theorem Frame.isBedded {𝒰 : Ultrafilter ι} {𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self} {h : ι → Deg H} {am : ∀ i, Transport.IsAmple (X.self.all.rich H) (h i)} {κ D : ι → _} {N' units I M}
    (F : Frame 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) N' K units I M) (beds : ∀ i, IsBaseLattice (𝕋 i) (F.lattice i)) (late : N + d < K) (wide : 2 * K + d + 1 ≤ N') (pη : 0 < η)
    (unit : ∀ i (g : Deg H), 0 ≤ g.1 → X.self.all.of g 1 ∈ units i) (sub : ∀ i, killed N (h i) (D i) ⊆ I i) (pos : ∀ᶠ i in 𝒰, 0 ≤ (h i).1)
    (small : ∀ᶠ i in 𝒰, Transport.AreSmall X.self (D i) ((N : ℝ)⁻¹ • h i)) (reg : ∀ n ∈ Icc 1 (2 * K), ∀ᶠ i in 𝒰, koszulHomologyLength₃ (am i).axes (M i) (n • h i) ≤ η) :
    IsAdmissibleSetting N (coverApproxConstantCost d K * η) 𝒰 am κ D M := by
  obtain @⟨V, W, _, (_ : ∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (V i)), _, (_ : ∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (W i)), φ, χ, A, C, F, u, map, rfl, le, fin, one, near, bounded, kills⟩ := F
  choose Γ j all of hall using beds
  refine .of_eventually Γ (isUniform_of F of all (fun i a v ω z => hall i a v ω (.inl z)) (fun i g z => (one i _ (unit i g z)).2) pos (by omega) bounded) ?_
  filter_upwards [small, (tendsto_limsup ..).eventually_le_const (kills.trans_lt (ENNReal.ofReal_pos.2 pη)), (eventually_all_finset _).2 reg,
    (eventually_all_finset _).2 fun n m => (tendsto_limsup ..).eventually_le_const ((near n m).trans_lt (ENNReal.ofReal_pos.2 pη))] with i small kills reg near
  exact covers_near (am i) (of i) (map i) rfl (fun g z => (one i _ (unit i g z)).1) small (fin i) late (le i) pη.le (fun n m => near n (Icc_subset_Icc_right wide m)) reg
    ((Rk.mono_left (biSup_mono (sub i))).trans kills)

structure IsOdd (𝕋 : Summit.Near.EvenSiteBaseChange X.self) (S : Loom X) (v : Parts 𝕋.base.Cᵐᵒᵖ (UltraPower X.F tripleUltrafilter) ι) where
  j : UltraPower X.F tripleUltrafilter →ₒ 𝕋.base.Fn
  ρ : 𝕋.base.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ v.V
  eq (φ ξ) : ρ (j φ) ξ = φ • ξ
  same (s) : j (S.pairing.ι s) = 𝕋.change.hom s
  closed : QuaternionForms.Saturated (⊥ : Submodule 𝕋.base.Cᵐᵒᵖ v.V)
  injects ⦃N A : Type⦄ [AddCommGroup N] [AddCommGroup A] [Module 𝕋.base.Cᵐᵒᵖ N] [Module 𝕋.base.Cᵐᵒᵖ A] ⦃ρ : 𝕋.base.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ N⦄ ⦃mul : S.U →+ N →ₗ[𝕋.base.Cᵐᵒᵖ] A⦄ ⦃act⦄ :
    S.IsProduct (ρ <| j ·) mul act → S.Injects 𝕋.base.C mul j ρ
  spans (b) : Rk (v.W b) (.span _ {ξ ∈ v.W b | ∀ c : 𝕋.base.C, ρ (emb _ _ (ev (ev (od (ev c))))) ξ = MulOpposite.op (ev c) • ξ}) = 0

theorem spans_blocks {R V J C : Type} [Ring R] [AddCommGroup V] [Module R V] [Fintype J] (G : QuaternionForms.Gauge R) {W : Submodule R V} {f : C → Module.End R V} {r : C → R} (p : J → Prop)
    (h : G W (.span R {ξ ∈ W | ∀ c, f c ξ = r c • ξ}) = 0) : letI U := Submodule.pi .univ fun x => ⨆ _ : p x, W
    G U (.span R {ξ ∈ U | ∀ c, (f c).compLeft J ξ = r c • ξ}) = 0 := by
  classical
  refine bot_unique (le_trans (G.anti_right ?_) ((G.pi _ fun x => ⨆ _ : p x, .span R {ξ ∈ W | ∀ c, f c ξ = r c • ξ}).trans (sum_eq_zero fun x _ => ?_)).le)
  · refine Submodule.iSup_map_single.ge.trans (iSup_le fun x => Submodule.map_le_iff_le_comap.2 (iSup_le fun k => Submodule.span_le.2 fun ξ l => ?_))
    refine Submodule.subset_span ⟨Submodule.le_comap_single_pi (fun x => ⨆ _ : p x, W) (Submodule.mem_iSup_of_mem k l.1), fun c => funext fun y => ?_⟩
    obtain rfl | ne := eq_or_ne y x; exacts [by simpa using l.2 c, by simp [ne]]
  by_cases e : p x <;> simp only [e, iSup_true, iSup_false]; exacts [h, G.eq_zero le_rfl]

set_option maxHeartbeats 800000 in
theorem IsOdd.isBed {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {S : Loom X} {v : Parts _ _ ι} (o : IsOdd 𝕋 S v) (big : 0 ≤ H.1)
    (full : ∀ b c, ∀ ξ ∈ v.W b, emb (UltraPower X.k tripleUltrafilter) (UltraPower X.F tripleUltrafilter) c • ξ ∈ v.W b) {M}
    (h : Blocks (𝒜 := X.self.all.deg H) S.pairing S.gens (fun x => ev (X.self.fn (X.self.all.value x))) v M) : IsBaseLattice 𝕋 M := by
  obtain @⟨J, β, _, act, left, m, e, b, p, D, χ, F, fin, rows, comm, rfl⟩ := h
  have product : S.IsProduct (onColumns J o.ρ <| o.j ·) m _ := (S.isProduct o.eq left).pi e
  have zero (a) : ((Sub.sum ∅ id : Sub (X.self.all.deg H) χ).row a).comap (F.row a).subtype = (F.row a).subtype.ker := congrArg _ iSup_emptyset
  have range (a) := (Submodule.range_liftQ _ _ (zero a).le).trans (F.row a).range_subtype
  refine product.exists_hall_product_free_lattice 𝕋 big (fun U z ξ k => funext fun x => o.closed (bot_unique (by simpa [z] using Rk.map_le (.proj x) U ⊥)) (Submodule.mem_map_of_mem (f := .proj x) k))
    (o.injects product) o.same (W := fun i => .pi .univ fun x => ⨆ _ : p i x, v.W (b i)) (D := D) (fun i c ξ k x t => ?_) (fun i => spans_blocks Rk (p i) (o.spans (b i)))
    (Summit.Model.exists_convex_ge (H := H)) _ (fun a => Submodule.liftQ _ _ (zero a).le) (fun a => LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ (zero a)))
    (fun a => (range a).trans (rows a)) (fun a => (congrArg (Rk · ⊥) (range a)).trans_ne (fin a)) fun {a b s} k => (Sub.cls_surjective a).forall.2 fun ξ => ?_
  · replace k := k x t
    by_cases e : p i x <;> simp only [e, iSup_true, iSup_false] at k ⊢
    exacts [Set.mem_of_eq_of_mem (o.eq ..) (full _ c _ k), (congrArg (o.ρ _) k).trans (map_zero _)]
  rw [Sub.act_cls (of_mem ..)]
  exact DFunLike.congr_fun ((comm _).trans (by rw [value_of k])) ξ.1

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P₀ : Type} [Divisors P₀] {d₀ : ℕ}
  [NeZero d] {X₀ : Summit.Model P₀ d₀} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Half X₀ X π} {Q : ℕ → P₀ → ℝ} (R : Rays half Q H) (B : half.AveragingModelData c.M.X Q)
  {𝕋 : Level → Summit.Near.EvenSiteBaseChange X.self} {U : Set (X.self.all.Alg H)} {Z : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H))} {N' : ℕ} {pos : 0 < N'} {𝓑 : Finset ℕ}
  {mem : ∀ t ∈ Icc 1 N', t * R.k ∈ 𝓑} {T : ℚ} {m : NNReal}

set_option maxHeartbeats 800000 in
theorem Rays.isBedded [Finite ι] {g : ι → Level → Deg H} (late : N + d ≤ K) (wide : 2 * K + d + 3 ≤ N') (pη : 0 < η) (nonneg : ∀ᶠ q in levels, 0 ≤ (R.h q.1 + R.row R.k q).1)
    (small : ∀ᶠ q in levels, Transport.AreSmall X.self (.range (g · q |>.1)) ((N : ℝ)⁻¹ • (R.h q.1 + R.row R.k q))) :
    letI := B.consts; letI E := R.scene B (𝕋 · |>.base.C) U Z N' pos 𝓑 mem; letI h q := R.h q.1 + R.row R.k q
    ∀ (D : Middle.Input E T m) (S : D.Sheet) (M), S.IsBuilt → E.terms.Good (Formal.gen M) → (∀ x ∈ M.gen, x.src = none) →
      (∀ q, Nonempty (IsOdd (𝕋 q) (B.nearlyExactPairing q.1.1) (parts D S.ω q))) → (∀ i, ∀ k ∈ Icc 1 N, D.Clears K k fun q => k • h q + g i q) →
      (∀ n ∈ Icc 1 (2 * (K + 1)), ∀ᶠ q in levels, koszulHomologyLength₃ (R.isAmple q).axes (read S M q) (n • h q) ≤ η) →
      IsAdmissibleSetting N (coverApproxConstantCost d (K + 1) * η) levels (𝕋 := 𝕋) R.isAmple (⟨U, Z ·, ∅⟩) (fun q => .range (g · q |>.1)) (read S M) := by
  letI := B.consts
  intro D S M built good src odd clears reg
  obtain ⟨F, blocks⟩ := exists_frame built good src (by omega) fun p : ι × Icc 1 N => clears p.1 _ p.2.2
  refine Frame.isBedded (𝕋 := 𝕋) (am := R.isAmple) (κ := (⟨U, Z ·, ∅⟩)) F (fun q => (odd q).some.isBed R.big.nonneg (full_parts D S.ω q) (blocks q).some) (by omega) (by omega) pη
    (fun _ _ => val_one) (fun q => ?_) nonneg small reg
  rintro _ ⟨n, k, a, ⟨i, e⟩, rfl⟩
  obtain rfl := Subtype.ext e
  exact ⟨(i, ⟨n, k⟩), rfl⟩

end FormsAsCovers.Summit.Robustness.Whole
