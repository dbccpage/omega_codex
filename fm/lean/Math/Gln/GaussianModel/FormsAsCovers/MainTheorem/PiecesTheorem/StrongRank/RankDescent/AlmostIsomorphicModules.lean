import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ConversionLimitApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.MapsAndRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Slope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.Scales

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Finset Robustness Robustness.Link
open GaussianFoundations.Laurent (OpField)
open Products.Rough (ex dm Finite' ex_mono ex_of_le ex_nonneg)
open Robustness.Values (fwd bwd mem_fwd mem_relationPreimage_iff)
open Robustness.Exact (off)
open Grand.Limit (Divisors)

variable {K U W : Type} [OpField K] [AddCommGroup U] [Module Kᵐᵒᵖ U] [AddCommGroup W] [Module Kᵐᵒᵖ W] {η δ ε : ℝ}

theorem homology_back {D : U →ₗ[Kᵐᵒᵖ] U} {E : W →ₗ[Kᵐᵒᵖ] W} (f : U →ₗ[Kᵐᵒᵖ] W) (comm : ∀ v, f (D v) = E (f v)) : Rk D.ker D.range ≤ Rk E.ker E.range + off Rk f := by
  grw [Rk.triangle _ (E.range.comap f), Rk.triangle (E.range.comap f) ((f.range.map E).comap f), off, add_comm (Rk f.ker ⊥)]
  refine add_le_add (gauge_le Rk f fun v (z : _ = _) => ⟨by simp [← comm, z], id⟩) (add_le_add (by grw [Rk.comap_le, E.range_eq_map, Rk.map_le]) ?_)
  grw [← Rk.anti_right (bot_le (a := D.range)), ← Rk.sup_self f.ker]
  refine Rk.mono_left ?_
  rintro v ⟨_, ⟨u, rfl⟩, e⟩; exact Submodule.mem_sup.2 ⟨v - D u, by simp [comm, e], _, ⟨u, rfl⟩, sub_add_cancel ..⟩

theorem Tight.single [Finite' K U] [Finite' K W] {Ω : Submodule Kᵐᵒᵖ (U × W)} {T} (t : Tight Ω T η) (l : fwd Ω ⊤ ≤ T) : dm (fwd Ω ⊥) ≤ 3 * η := by
  have := dim_relation_eq_add (Ω.map (LinearEquiv.prodComm ..).toLinearMap)
  rw [Products.Rough.length_map_of_injective (LinearEquiv.injective _), show fwd (Ω.map _) ⊤ = bwd Ω ⊤ by ext; simp [mem_fwd, mem_relationPreimage_iff],
    show bwd (Ω.map _) ⊥ = fwd Ω ⊥ by ext; simp [mem_fwd, mem_relationPreimage_iff]] at this
  linarith [dim_relation_eq_add Ω, t.size, t.injective, (ex_of_le le_top).ge.trans t.total, ex_mono l (le_refl ⊥)]

variable {P A : Type} [Divisors P] [Ring A] {d k : ℕ} {F : Tests.Filtration (convex P) d A} {H : (convex P).Convex} {M V : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {S T : Set (Deg H)}
  {a h : Deg H}

def Joins (M V : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (S : Set (Deg H)) (η : ℝ) : Prop :=
  ∃ (Z : _) (f : Z ⟶ M) (g : Z ⟶ V), ∀ a ∈ S, off Rk (f.app a).hom ≤ .ofReal η ∧ off Rk (g.app a).hom ≤ .ofReal η

def ray (h : Deg H) (k : ℕ) : Set (Deg H) := (· • h) '' Set.Icc 1 k

theorem ray_add {j n : ℕ} (m : a ∈ ray h j) (l : j + n ≤ k) : a + n • h ∈ ray h k := by obtain ⟨i, ⟨_, _⟩, rfl⟩ := m; exact ⟨i + n, ⟨by omega, by omega⟩, add_smul ..⟩

theorem exists_sub (Z : ∀ a, Submodule Kᵐᵒᵖ (M.obj a)) (k : ∀ a b, ∀ x ∈ F.deg H (b - a), ∀ v ∈ Z a, M.act a b x v ∈ Z b) :
    ∃ (N : _) (f : N ⟶ M), ∀ a, Function.Injective (f.app a) ∧ (f.app a).hom.range = Z a := by
  let N : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ) := .mk' (fun a => .of _ (Z a)) (fun a b x m => ModuleCat.ofHom ((M.act a b x).hom.restrict (k a b x m))) (fun _ _ _ _ _ _ => by ext; simp) (fun _ _ => by ext; simp)
    fun _ _ c _ y m _ _ => by ext; simp [← M.act_comp m c y]
  exact ⟨N, GrMod.homMk (fun a => ModuleCat.ofHom (Z a).subtype) fun a b x m => by
    rw [show N.act a b x = ModuleCat.ofHom ((M.act a b x).hom.restrict (k a b x m)) from GrMod.mk'_act m]; ext; rfl,
    fun a => ⟨Subtype.val_injective, (Z a).range_subtype⟩⟩

set_option maxHeartbeats 400000 in
theorem joins_of_image {φ : K →+* K} (onto : Function.Surjective φ) {Δ : Set (Deg H)} {U W : Deg H → Type} [∀ a, AddCommGroup (U a)] [∀ a, Module Kᵐᵒᵖ (U a)] [∀ a, AddCommGroup (W a)]
    [∀ a, Module Kᵐᵒᵖ (W a)] [∀ a, Finite' K (U a)] [∀ a, Finite' K (W a)] (Ω : ∀ a, Submodule Kᵐᵒᵖ (U a × W a)) (α : ∀ a, U a →ₛₗ[φ.op] M.obj a) (β : ∀ a, W a →ₛₗ[φ.op] V.obj a)
    (keeps : ∀ a ∈ Δ, ∀ b ∈ Δ, ∀ s ∈ F.sec ↑(b - a), ∀ v ∈ Ω a, ∃ w ∈ Ω b, α b w.1 = M.act a b (F.of (b - a) s) (α a v.1) ∧ β b w.2 = V.act a b (F.of (b - a) s) (β a v.2))
    (each : ∀ a ∈ S, (a ∈ Δ ∧ Finite' K (M.obj a) ∧ Finite' K (V.obj a)) ∧ (∀ v ∈ Ω a, ∃ w ∈ Ω a, (α a w.1 = α a v.1 ∧ β a w.2 = β a v.2) ∧ (α a v.1 = 0 → w.1 = 0) ∧ (β a v.2 = 0 → w.2 = 0)) ∧
      ∃ T, Tight (Ω a) T η ∧ fwd (Ω a) ⊤ ≤ T ∧ Function.Surjective (α a) ∧ ∀ y, y ∈ β a '' T) [F.IsWhole] : Joins M V S (4 * η) := by
  have _ : RingHomSurjective φ.op := ⟨fun x => let ⟨y, e⟩ := onto x.unop; ⟨.op y, congrArg MulOpposite.op e⟩⟩
  let ρ a : Submodule Kᵐᵒᵖ (M.obj a × V.obj a) :=
    (Ω a).map (σ₁₂ := φ.op) ⟨.prodMap (α a).toAddHom (β a).toAddHom, fun _ _ => Prod.ext ((α a).map_smulₛₗ ..) ((β a).map_smulₛₗ ..)⟩
  let N := Values.pair M V
  let Z a : Submodule Kᵐᵒᵖ (N.obj a) := ⨅ b ∈ Δ, ⨅ x ∈ F.deg H (b - a), (ρ b).comap (N.act a b x).hom
  have mem {a v} : v ∈ Z a ↔ ∀ b ∈ Δ, ∀ x ∈ F.deg H (b - a), N.act a b x v ∈ ρ b := by simp only [Z, Submodule.mem_iInf]; rfl
  have same {a} (m : a ∈ Δ) {v} : v ∈ Z a ↔ v ∈ ρ a := mem.trans ⟨fun h => by simpa only [N.act_one] using! h a m 1 (sub_self a ▸ SetLike.one_mem_graded _), by
    rintro ⟨v, i, rfl⟩ b n x k; obtain ⟨s, o, rfl⟩ := Tests.Filtration.exists_of k; exact (keeps a m b n s o v i).imp fun _ => .imp_right Prod.ext_iff.2⟩
  obtain ⟨_, f, sub⟩ := exists_sub Z fun a b x m v i => mem.2 fun c k y n =>
    Set.mem_of_eq_of_mem congr($(N.act_comp m c y) v) (mem.1 i c k (y * x) (sub_add_sub_cancel c b a ▸ SetLike.mul_mem_graded n m))
  refine ⟨_, f ≫ Values.first, f ≫ Values.second, fun a m => ?_⟩
  obtain ⟨⟨m, _, _⟩, cut, T, t, l, x, y⟩ := each a m
  have η0 := (ex_nonneg ..).trans t.total
  have le {U : Type} [AddCommGroup U] [Module Kᵐᵒᵖ U] [Finite' K U] {A B : Submodule Kᵐᵒᵖ U} {r} (l : ex A B ≤ r) : Rk A B ≤ .ofReal r :=
    (ENNReal.ofReal_toReal (Rk.ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal l)
  rw [show 4 * η = 3 * η + η by ring, ENNReal.ofReal_add (by positivity) η0]
  refine ⟨add_le_add ((gauge_le Rk (.snd .. ∘ₗ (f.app a).hom) fun v z => ?_).trans (le ((Diagonal.SheafComparison.ex_image (β a) _ (Z' := ⊥) le_rfl bot_le).trans (t.single l))))
      (le ((Diagonal.SheafComparison.ex_image (α a) ⊤ (fun v _ => Submodule.subset_span ((x v).imp fun _ => .intro trivial)) fun v i => ?_).trans t.total)),
    add_le_add ((gauge_le Rk (.fst .. ∘ₗ (f.app a).hom) fun v z => ?_).trans (le ((Diagonal.SheafComparison.ex_image (α a) _ (Z' := ⊥) le_rfl bot_le).trans (t.injective.trans (by linarith only [η0])))))
      (le ((Diagonal.SheafComparison.ex_image (β a) T (fun v _ => Submodule.subset_span (y v)) fun v i => ?_).trans t.onto))⟩
  · obtain ⟨u, i, e⟩ := (same m).1 ((sub a).2.le ⟨v, rfl⟩); obtain ⟨w, j, p, q⟩ := cut u i
    exact ⟨Submodule.subset_span ⟨w.2, mem_fwd.2 ⟨w.1, q.1 ((congrArg Prod.fst e).trans z), j⟩, p.2.trans (congrArg Prod.snd e)⟩, fun k => (sub a).1 (.trans (Prod.ext (y := 0) z k) (map_zero _).symm)⟩
  · exact let ⟨_, _, r⟩ := mem_relationPreimage_iff.1 i; ((sub a).2.ge ((same m).2 ⟨_, r, rfl⟩)).imp fun _ => congrArg Prod.fst
  · obtain ⟨u, i, e⟩ := (same m).1 ((sub a).2.le ⟨v, rfl⟩); obtain ⟨w, j, p, q⟩ := cut u i
    exact ⟨Submodule.subset_span ⟨w.1, mem_relationPreimage_iff.2 ⟨w.2, q.2 ((congrArg Prod.snd e).trans z), j⟩, p.1.trans (congrArg Prod.fst e)⟩, fun k => (sub a).1 (.trans (Prod.ext (y := 0) k z) (map_zero _).symm)⟩
  · exact let ⟨_, _, r⟩ := mem_fwd.1 i; ((sub a).2.ge ((same m).2 ⟨_, r, rfl⟩)).imp fun _ => congrArg Prod.snd

theorem kos_hom (f : M ⟶ V) (x : Fin k → _) (l : ∀ n ≤ k, off Rk (f.app (a + n • h)).hom ≤ .ofReal η) :
    kos Rk M x h a ≤ kos Rk V x h a + 2 ^ k * .ofReal η ∧ kos Rk V x h a ≤ kos Rk M x h a + 2 ^ k * .ofReal η := by
  let g := LinearMap.piMap fun U : Finset (Fin k) => (f.app (a + #U • h)).hom
  have comm v : g (differential M x h a v) = differential V x h a (g v) := funext fun U => by
    change f.app _ (Products.Whole.diff M x h a v U) = Products.Whole.diff V x h a (g v) U
    simp only [Products.Whole.diff_apply, map_sum, map_zsmul, Products.Rough.hom_act]; rfl
  have : off Rk g ≤ 2 ^ k * .ofReal η := (off_pi Rk _).trans ((sum_le_sum fun U _ => l _ (card_finset_fin_le U)).trans_eq (by simp))
  grw [← this]
  exact ⟨homology_back g comm, (homology_near Rk g comm).trans_eq (by rw [off, kos]; ring)⟩

theorem socle_le_kos (x : Fin k → Subring.center (F.Alg H)) {a b c} (p : c + 0 • h = a) (q : c + 1 • h = b) : Rk (⨅ j, (M.act a b (x j)).hom.ker) ⊥ ≤ kos Rk M x h c := by
  subst p q
  refine gauge_le Rk (.single _ (fun U : Finset (Fin k) => M.obj (c + #U • h)) ∅) fun v m => ⟨funext fun U => (Products.Whole.diff_apply ..).trans (sum_eq_zero fun i o => ?_),
    fun ⟨w, e⟩ => (Pi.single_eq_same (M := fun U : Finset (Fin k) => M.obj (c + #U • h)) ∅ v).symm.trans ((congrFun e ∅).symm.trans (Products.Whole.diff_apply ..))⟩
  obtain rfl | n := eq_or_ne U {i}
  · rw [erase_singleton]
    exact smul_eq_zero_of_right _ ((congrArg _ (Pi.single_eq_same (M := fun U : Finset (Fin k) => M.obj (c + #U • h)) ∅ v)).trans ((Submodule.mem_iInf _).1 m i))
  exact smul_eq_zero_of_right _ ((congrArg _ (Pi.single_eq_of_ne (M := fun U : Finset (Fin k) => M.obj (c + #U • h)) (show U.erase i ≠ ∅ by grind [erase_eq_empty_iff]) v)).trans (map_zero _))

theorem finite_of_off {f : U →ₗ[Kᵐᵒᵖ] W} (l : off Rk f ≤ .ofReal η) : Rk (⊤ : Submodule Kᵐᵒᵖ U) ⊥ ≤ Rk (⊤ : Submodule Kᵐᵒᵖ W) ⊥ + .ofReal η ∧
    Rk (⊤ : Submodule Kᵐᵒᵖ W) ⊥ ≤ Rk (⊤ : Submodule Kᵐᵒᵖ U) ⊥ + .ofReal η := by
  rw [← Rk.range_add_ker f]
  exact ⟨add_le_add (Rk.mono_left le_top) (le_self_add.trans l), (Rk.triangle _ f.range _).trans ((add_comm ..).trans_le (add_le_add le_self_add (le_add_self.trans l)))⟩

namespace Joins

theorem mono (j : Joins M V S η) (s : T ⊆ S) (l : η ≤ δ) : Joins M V T δ :=
  j.imp fun _ => .imp fun _ => .imp fun _ k a m => (k a (s m)).imp (·.trans (by gcongr)) (·.trans (by gcongr))

theorem twist (g) : Joins M V S η → Joins (M.twist g) (V.twist g) ((· + g) ⁻¹' S) η := fun ⟨_, u, v, k⟩ => ⟨_, (GrMod.twistF _ _ g).map u, (GrMod.twistF _ _ g).map v, fun _ => k _⟩

theorem kos_le {x : Fin k → _} (m : ∀ n ≤ k, a + n • h ∈ S) (l : kos Rk M x h a ≤ .ofReal η) : Joins M V S η → kos Rk V x h a ≤ .ofReal ((2 ^ (k + 1) + 1 : ℕ) * η) := fun ⟨_, f, g, e⟩ => by
  grw [(kos_hom g x fun n l => (e _ (m n l)).2).2, (kos_hom f x fun n l => (e _ (m n l)).1).1, l, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact le_of_eq (by push_cast; ring)

open Generic in
theorem reads [NeZero d] [F.IsWhole] [HasStandard (F.axes H)] {ι : Type} {D : Scales ι (F.rich H)} (unit : ∀ i, (D.κ i).unit = ∅) {K : ι → Type} [∀ i, OpField (K i)] [∀ i, Algebra ℚ (K i)]
    {M V : ∀ i, GrMod (F.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)} {x y} (u : D.Reads η (R := fun i => (K i)ᵐᵒᵖ) M x) (v : D.Reads η (R := fun i => (K i)ᵐᵒᵖ) V y)
    (j : ∀ᶠ i in D.𝒰, Joins (M i) (V i) (ray (D.h i) (Generic.reach d)) η) (η0 : 0 ≤ η) (pos : 0 < ε) : ∀ᶠ i in D.𝒰, |x i - y i| ≤ Scale.slack d * (η + η) + ε := by
  have each i : ∃ (Z : _) (f : Z ⟶ M i) (g : Z ⟶ V i), Joins (M i) (V i) (ray (D.h i) (Generic.reach d)) η →
      ∀ a ∈ ray (D.h i) (Generic.reach d), off Rk (f.app a).hom ≤ .ofReal η ∧ off Rk (g.app a).hom ≤ .ofReal η :=
    (em (Joins (M i) (V i) _ η)).elim (fun ⟨_, f, g, k⟩ => ⟨_, f, g, fun _ => k⟩) fun n => ⟨M i, 0, 0, (n · |>.elim)⟩
  choose Z f g k using each
  have casts {i} {Z M : GrMod (F.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)} {N} (f : Z ⟶ M) (c : Casts M N (D.κ i) (D.h i) (Generic.reach d) η)
      (l : ∀ a ∈ ray (D.h i) (Generic.reach d), off Rk (f.app a).hom ≤ .ofReal η) : Casts Z M (D.κ i) (D.h i) (Generic.reach d) η := by
    have fin n (m : n ∈ Icc 1 (Generic.reach d)) : elen (Z.obj (n • D.h i)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨c.finite (rung m).2, ENNReal.ofReal_ne_top⟩) (finite_of_off (l _ ⟨n, mem_Icc.1 m, rfl⟩)).1
    refine ⟨by rintro _ ⟨n, m, rfl | ⟨_, y, -⟩⟩; exacts [fin n m, (unit i ▸ y).elim], ⟨(f.app ·), fun _ _ _ _ => f.comm ..⟩, fun n m => ?_⟩
    have _ : Finite' (K i) (Z.obj (n • D.h i)) := ⟨fin n m⟩
    have _ : Finite' (K i) (M.obj (n • D.h i)) := ⟨c.finite (rung m).2⟩
    have a : dm (f.app (n • D.h i)).hom.ker + ex ⊤ (f.app (n • D.h i)).hom.range ≤ η :=
      (ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _)).ge.trans (ENNReal.toReal_le_of_le_ofReal η0 (l _ ⟨n, mem_Icc.1 m, rfl⟩))
    have b := Products.Rough.dim_map_eq_sub_dim_inf_ker (f.app (n • D.h i)).hom ⊤
    rw [ex_of_le le_top] at a; rw [Submodule.map_top, top_inf_eq] at b
    rw [error, Robustness.Sub.erank_eq]
    change dm (⊤ : Submodule _ (Z.obj (n • D.h i))) + dm (⊤ : Submodule _ (M.obj (n • D.h i))) - 2 * dm (f.app (n • D.h i)).hom.range ≤ η
    linarith only [a, b]
  have u' := u.pull (W := Z) η0 (let ⟨_, _, _, c⟩ := u; (c.and j).mono fun i c => casts (f i) c.1.1 (k i c.2 · · |>.1))
  simpa using u'.same (c := 1) (c' := 1) (η := η + η) (v.pull (W := Z) η0 (let ⟨_, _, _, c⟩ := v; (c.and j).mono fun i c => casts (g i) c.1.1 (k i c.2 · · |>.2))) (by positivity) pos
    (.of_forall fun i => ⟨by simp, by simp, fun _ _ _ y => (unit i ▸ y).elim⟩) (let ⟨_, _, _, c⟩ := u'; c.mono fun i c α β _ _ a b s _ => ⟨_, ENNReal.mul_ne_top ENNReal.coe_ne_top <| by
      have _ j : Finite' (K i) ((Z i).obj (b j)) := ⟨c.1.finite (b j).2⟩
      exact (Wide.gauge_eq ..).trans_ne (Rk.ne_top _ _), rfl, rfl⟩)

end Joins

end FormsAsCovers.Summit.Prime.StrongRankDescent
