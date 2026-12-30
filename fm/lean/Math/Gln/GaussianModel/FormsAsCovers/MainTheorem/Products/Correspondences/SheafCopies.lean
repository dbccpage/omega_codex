import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.TwistedExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.TwistedModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.OddSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.MonomialCombinations

noncomputable section

namespace FormsAsCovers.Summit.Products.Roofs

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Matrix Model Model.Over
open Transport (mapRank Ultra wideUnits limMap limMap_comp limMap_id limMap_hom limMap_mul)
open Transport.Twist (unit_mem)
open Transport.Seeds (scalar_mem commute_scalar room)
open Model.Matrices (glue)
open Tests.Filtration (exists_of of_one)

variable {P I : Type} [Divisors P] {d n₀ : ℕ} {X : Summit.Model P d} {Y₀ Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H} {𝒰 : Ultrafilter I}

local notation "𝐡" => Tests.Space.polar H
local notation "𝐱" => Transport.Seeds.scalar

theorem exists_ultra {n : Deg H → ℕ} (R : Matrices Y'.all Y'.C n) (T : ∀ a b, (I → (M.obj a ⟶ M.obj b)) → Matrix (Fin (n b)) (Fin (n a)) Y'.C)
    (add : ∀ a b u v, T a b (u + v) = T a b u + T a b v) (comp : ∀ a b c u v, T a c (fun q => u q ≫ v q) = T b c v * T a b u)
    (rank : ∀ {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} (u : I → ∀ j i, M.obj (a i) ⟶ M.obj (b j)),
      Tendsto (fun q => mapRank (u q)) 𝒰 (𝓝 (Mx.rk (glue fun j i => T (a i) (b j) (u · j i)))))
    (unit : ∀ {a b : Deg H} {φ : X.E n₀}, (∀ p, X.val n₀ p φ ≤ (b - a).1 p) → T a b (fun _ => Over.mul M a b (𝐱 Y φ)) = R.act a b (𝐱 Y' φ))
    (hom : ∀ {t : Deg H → Deg H}, (∀ a b, t b - t a = b - a) → ∀ f : I → ∀ a, M.obj a ⟶ M.obj (t a), (∀ q a b x, M.act a b x ≫ f q b = f q a ≫ M.act (t a) (t b) x) →
      ∀ {a b : Deg H} {s}, s ∈ Y'.all.sec ↑(b - a) → T _ _ (f · b) * R.act a b s = R.act (t a) (t b) s * T _ _ (f · a)) :
    ∃ L : Ultra n₀ 𝒰 M R.module, ∀ a b u, R.of_module.mat (L.lim a b u) = T a b u := by
  have one a : T a a (fun _ => 𝟙 _) = R.act a a 1 := by
    simpa [-AddChar.map_zero_eq_one, Transport.Seeds.scalar_zero, Over.mul, of_one] using unit (a := a) (b := a) (φ := 0) (by simp)
  have mat a b u : R.of_module.mat (R.toHom (T a b u)) = T a b u := by
    rw [R.mat_toHom, ← one, ← one, ← comp, ← comp]; simp only [Category.id_comp, Category.comp_id]
  have nat {t : Deg H → Deg H} deg (f : I → ∀ a, M.obj a ⟶ M.obj (t a)) h a b x (m : x ∈ Y'.all.deg H (b - a)) : R.module.act a b x ≫ R.toHom (T _ (t b) (f · b)) = R.toHom (T _ _ (f · a)) ≫ R.module.act (t a) (t b) x :=
    have hom := @hom t deg f h a b
    R.hom_ext <| by
      obtain ⟨s, k, rfl⟩ := exists_of m
      rw [Matrices.IsMatrixModel.mat_comp, Matrices.IsMatrixModel.mat_comp, mat, mat, Matrices.IsMatrixModel.mat_act _ k, ← deg a b, Matrices.IsMatrixModel.mat_act _ ((deg a b).symm ▸ k), hom k]
  exact ⟨{
    lim a b := .mk' (fun u => R.toHom (T a b u)) fun u v => R.hom_ext (by rw [Matrices.IsMatrixModel.mat_add, mat, mat, mat, add])
    comp u v := R.hom_ext (by simp only [AddMonoidHom.mk'_apply, Matrices.IsMatrixModel.mat_comp, mat]; exact comp ..)
    rank u := by rw [R.of_module.mapRank_eq]; simpa only [AddMonoidHom.mk'_apply, mat] using rank u
    scalar l := R.hom_ext ((mat ..).trans ((unit l).trans (R.of_module.mat_act (scalar_mem Y' l)).symm))
    hom f := ⟨GrMod.homMk _ (nat (t := id) (fun _ _ => rfl) (f · |>.app) (f · |>.comm)), fun _ => rfl⟩
    twist {t} f := ⟨GrMod.homMk _ (nat (t := (· + t)) (fun _ _ => add_sub_add_right_eq_sub ..) (f · |>.app) (f · |>.comm)), fun _ => rfl⟩ }, mat⟩

variable (n₀) in
theorem exists_moved (plain : IsPlain M) : ∃ (n : Deg H → ℕ) (R : Matrices Y.all Y.C n) (L : Ultra n₀ (pure ()) M R.module), IsMultiple 1 M R.module ∧
    (∀ a b s i j, Lies roomᶜ (R.act a b s i j)) ∧ (∀ a, Transport.Seeds.IsOdd R a) ∧ ∀ a b u i j, Lies roomᶜ (R.of_module.mat (L.lim a b u) i j) := by
  obtain ⟨⟨n, R, ι, h, e⟩, φ, fix, off⟩ := And.intro (exists_even (plain.isOver · |>.finite)) (Transport.Seeds.exists_vacate Y.C)
  replace e a := e a (plain.isOver a)
  choose F lies shows using fun a => (h.shows a).exists_odd ((UltraPower.mk_surjective late).forall.2 fun c v =>
    ⟨_, (h.comm (const_mem_sub c a) v).symm.trans (by rw [e a, smul_mulVec, (h.shows a).fix])⟩)
  have left a : F a * R.act a a 1 = R.act a a 1 := ((h.shows a).ext (B := 1) (by simp [(shows a).fix])).trans (one_mul _)
  have right a : R.act a a 1 * F a = F a := ((shows a).ext (B := 1) (by simp [(h.shows a).fix])).trans (one_mul _)
  let Q : Matrices Y.all Y.C n := ⟨fun a b s => R.act a b s * F a, fun p q => by rw [R.add p q, Matrix.add_mul], fun {a b c s t} p q => by
    rw [← R.mul p q, ← R.one_mul p]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (F b), left]⟩
  have k : Q.IsMatrixModel M ι := ⟨fun a => by simpa only [Q, right] using shows a, fun m v => by rw [← h.comm m, ← mulVec_mulVec, (shows _).fix]⟩
  have rank {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β Y.C) : Mx.rk (A.map φ) = Mx.rk A := Mx.rk_map (φ := φ) (by simp [norm_hom]) A
  obtain ⟨L, mat⟩ := exists_ultra (n₀ := n₀) (𝒰 := pure ()) (M := M) (Q.map (φ : Y.C →ₙ+* Y.C)) (fun _ _ u => (k.mat (u ())).map φ)
    (fun _ _ _ _ => by rw [Pi.add_apply, k.mat_add, Matrix.map_add _ (map_add φ)]) (fun _ _ _ _ _ => by rw [k.mat_comp, Matrix.map_mul])
    (fun u => (tendsto_pure_nhds _ ()).mono_right (congrArg 𝓝 ((k.mapRank_eq (u ())).trans (rank _).symm)).le)
    (fun l => congrArg (Matrix.map · φ) (k.mat_act (scalar_mem Y l))) fun {t} deg f hom a b s m => by
      change _ * (Q.act a b s).map φ = (Q.act _ _ s).map φ * _
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← k.mat_act m, ← k.mat_act ((deg a b).symm ▸ m), ← k.mat_comp, ← k.mat_comp, hom, deg]
  refine ⟨n, _, L, fun _ _ _ _ a b x => ?_, fun _ _ _ _ _ => off _, fun a => ⟨fun c => ?_, fun i j c => ?_⟩, fun a b u i j => mat a b u ▸ off _⟩
  · rw [k.rank, (Q.map (φ : Y.C →ₙ+* Y.C)).of_module.rank, one_mul]; exact rank (Q.blocks a b x)
  · ext; simp only [Q, Matrices.map_act, e a, Matrix.smul_mul]; exact (map_mul φ ..).trans (congrArg (· * _) (fix _))
  · simpa only [fix, Q, Matrices.map_act, right] using! ((((lies a).apply i).apply j).apart (lies_ev c) disjoint_halves.symm).commute.map φ

theorem scalar_central (Y : X.Over) (φ : X.E n₀) : 𝐱 Y φ ∈ Subring.center Y.Ring := Subring.mem_center_iff.2 fun s => (commute_scalar Y φ s).symm

variable (n₀) in
set_option maxHeartbeats 1000000 in
theorem exists_flat (L : Flat fun _ => M) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.toFilter fun _ => M) (θ : wideUnits Y) : ∃ U : Ultra n₀ tripleUltrafilter M L.mod,
    ∀ a b u v, U.lim a b u (Free.act L a a θ.1.1 (L.lim a v)) = Free.act L b b θ.1.1 (L.lim b fun q => u q (v q)) := by
  have inv : θ⁻¹.1.1 * θ.1.1 = 1 := θ.1.inv_mul
  have inv' : θ.1.1 * θ⁻¹.1.1 = 1 := θ.1.mul_inv
  let T a b (u : _ → (M.obj a ⟶ M.obj b)) := L.limit.act b b θ.1.1 * limMap L u * L.limit.act a a θ⁻¹.1.1
  let l a b u : L.mod.obj a ⟶ L.mod.obj b := L.limit.toHom (T a b u)
  have mat a b u : L.limit.of_module.mat (L.limit.toHom (T a b u)) = T a b u := by
    rw [Matrices.mat_toHom]; simp only [T, ← Matrix.mul_assoc, L.limit.one_mul (unit_mem θ b)]; rw [Matrix.mul_assoc, L.limit.mul_one (unit_mem θ⁻¹ a)]
  have val a b u v : (l a b u v).1 = T a b u *ᵥ v.1 := (L.limit.of_module.mat_apply (L.limit.toHom (T a b u)) v).symm.trans (congrArg (· *ᵥ v.1) (mat ..))
  have spec a b u v : l a b u (Free.act L a a θ.1.1 (L.lim a v)) = Free.act L b b θ.1.1 (L.lim b fun q => u q (v q)) := Subtype.ext <| by
    rw [val, ← mulVec_mulVec, ← Free.act_val L (unit_mem θ⁻¹ a), Free.act_act L (unit_mem θ a) (unit_mem θ⁻¹ a), inv, Free.act_one, Free.act_val L (unit_mem θ b), ← mulVec_mulVec,
      L.val_lim, L.val_lim, limMap, Flat.limitMatrix_mulVec₂ _ fun q => L.ι q a (v q)]
    simp only [Matrices.IsMatrixModel.mat_apply]
  have ext {a b} {f g : L.mod.obj a ⟶ L.mod.obj b} (h : ∀ v, f (Free.act L a a θ.1.1 (L.lim a v)) = g (Free.act L a a θ.1.1 (L.lim a v))) : f = g :=
    ModuleCat.hom_ext <| LinearMap.ext fun w => by
      obtain ⟨v, e⟩ := L.lim_surjective (Free.act L a a θ⁻¹.1.1 w)
      have := h v
      rwa [e, Free.act_act L (unit_mem θ⁻¹ a) (unit_mem θ a), inv', Free.act_one] at this
  have nat {t : Deg H → Deg H} (deg : ∀ a b, t b - t a = b - a) (f : ℕ × ℕ × ℕ → ∀ a, M.obj a ⟶ M.obj (t a)) (h : ∀ q a b x, M.act a b x ≫ f q b = f q a ≫ M.act (t a) (t b) x)
      a b x (m : x ∈ Y.flat.all.deg H (b - a)) : L.mod.act a b x ≫ l _ _ (f · b) = l _ _ (f · a) ≫ L.mod.act (t a) (t b) x := by
    have e a : T _ _ (f · a) = limMap L (f · a) := by
      dsimp only [T]
      rw [← limMap_hom L big thick deg f h (unit_mem θ a), Matrix.mul_assoc, L.limit.mul (unit_mem θ⁻¹ a) (unit_mem θ a), inv', ← limMap_id, ← limMap_comp]
      simp only [Category.id_comp]
    obtain ⟨s, k, rfl⟩ := exists_of m
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_)
    change (l _ _ _ (Over.mul L.mod a b s v)).1 = (L.mod.act (t a) (t b) _ (l _ _ _ v)).1
    rw [val, L.mul_apply k, ← deg a b, L.mul_apply ((deg a b).symm ▸ k), val, e, e, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ v.1) (limMap_hom L big thick deg f h ((Y.flatMap H).mem k))
  refine ⟨{
    lim a b := .mk' (l a b) fun u v => ext fun w => (spec ..).trans <| ((congrArg _ (map_add (L.lim b) (fun q => u q (w q)) fun q => v q (w q))).trans (map_add ..)).trans
      (congrArg₂ (· + ·) (spec ..) (spec ..)).symm
    comp {a b c} u v := ext fun w => (spec ..).trans ((congrArg (l b c v) (spec a b u w)).trans (spec ..)).symm
    rank {_ _ _ _ a b} u := ?_
    scalar {a b φ} le := ext fun v => (spec ..).trans ?_
    hom f := ⟨GrMod.homMk _ (nat (t := id) (fun _ _ => rfl) (f · |>.app) (f · |>.comm)), fun _ => rfl⟩
    twist {t} f := ⟨GrMod.homMk _ (nat (t := (· + t)) (fun _ _ => add_sub_add_right_eq_sub ..) (f · |>.app) (f · |>.comm)), fun _ => rfl⟩ }, spec⟩
  · have e : Mx.rk (glue fun j i => T (a i) (b j) (u · j i)) = Mx.rk (glue fun j i => limMap L (u · j i)) := by
      refine (Matrices.rk_glue_le ..).antisymm (.trans (le_of_eq ?_) (Matrices.rk_glue_le (fun j => L.limit.act (b j) (b j) θ⁻¹.1.1) _ fun i => L.limit.act (a i) (a i) θ.1.1))
      simp only [← Matrix.mul_assoc, L.limit.mul (unit_mem θ _) (unit_mem θ⁻¹ _)]
      simp only [Matrix.mul_assoc, L.limit.mul (unit_mem θ _) (unit_mem θ⁻¹ _), inv, ← limMap_id, ← limMap_comp, Category.id_comp, Category.comp_id]
    have := L.limit.of_module.mapRank_eq fun j i => L.limit.toHom (T (a i) (b j) (u · j i))
    simp only [mat] at this
    rw [funext fun q => (L.of q).mapRank_eq (u q)]
    exact (tendsto_limitMatrix _).mono_right (congrArg 𝓝 (this.trans e)).ge
  have m := Transport.Twist.seq_mem big (s := fun _ => 𝐱 Y φ) (Divisors.unit_mem (X.unit n₀ φ)) (fun _ => scalar_mem Y fun _ => le_rfl) le
  rw [← Free.act_lim L (fun _ => scalar_mem Y le) m, Free.act_act L m (unit_mem θ b), Subring.mem_center_iff.1 (seq_central fun _ => scalar_central Y φ) θ.1.1,
    ← Free.act_act L (unit_mem θ a) m]
  exact Subtype.ext ((Free.act_val L m _).trans (L.mul_apply (scalar_mem Y.flat le) _).symm)

def ultraSpread (L : Ultra n₀ 𝒰 M M') : Ultra n₀ 𝒰 M (spread M') :=
  let F := ModuleCat.restrictScalars.{0} (MulSemiringAction.toRingHom 𝔖 Y'.C regroup⁻¹).op
  have nat {t : Deg H → Deg H} (deg : ∀ a b, t b - t a = b - a) (f : ∀ a, M'.obj a ⟶ M'.obj (t a)) (h : ∀ a b x, M'.act a b x ≫ f b = f a ≫ M'.act (t a) (t b) x)
      a b x (m : x ∈ Y'.all.deg H (b - a)) : (spread M').act a b x ≫ F.map (f b) = F.map (f a) ≫ (spread M').act (t a) (t b) x := by
    obtain ⟨s, k, rfl⟩ := exists_of m
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    have := unspread_mul M' ((deg a b).symm ▸ k) (F.map (f a) v)
    rw [Over.mul, Over.mul, deg] at this
    exact (congrArg (f b) (unspread_mul M' k v)).trans (congr($(h a b _) (unspread M' a v)).trans this.symm)
  { lim a b := .mk' (fun u => F.map (L.lim a b u)) fun u v => congrArg F.map (map_add (L.lim a b) u v)
    comp u v := congrArg F.map (L.comp u v)
    rank {_ _ _ _ a b} u := (L.rank u).mono_right <| Eq.le <| congrArg (fun r : ENNReal => 𝓝 r.toReal) <|
      Free.Rk_transport (MulSemiringAction.toRingEquiv 𝔖 Y'.C regroup⁻¹) (AddEquiv.piCongrRight fun j => unspread M' (b j)) (fun _ _ => rfl)
        (fun x => (AddEquiv.piCongrRight fun i => unspread M' (a i)).surjective.exists.trans <| exists_congr fun v => by
          simp only [funext_iff, LinearMap.pi_apply, LinearMap.sum_apply]; rfl) fun _ => .rfl
    scalar {a b φ} l := (congrArg F.map (L.scalar l)).trans <| ModuleCat.hom_ext <| LinearMap.ext fun v =>
      ((unspread_mul M' (scalar_mem Y' l) v).trans (congrArg (Over.mul M' a b · _) (toEven_central ⟨_, scalar_central Y' φ⟩))).symm
    hom f := let ⟨g, e⟩ := L.hom f; ⟨GrMod.homMk _ (nat (t := id) (fun _ _ => rfl) g.app g.comm), fun a => congrArg F.map (e a)⟩
    twist {t} f := let ⟨g, e⟩ := L.twist f; ⟨GrMod.homMk _ (nat (t := (· + t)) (fun _ _ => add_sub_add_right_eq_sub ..) g.app g.comm), fun a => congrArg F.map (e a)⟩ }

structure IsNice (E : Y₀.Sheaf H) (M : Y.Mod H) : Prop where
  steady {h : Deg H} : IsConvex h.1 → IsSteady M h
  regular : Over.IsRegular M
  thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M
  size {a : Deg H} : IsConvex a.1 → dim M a = dim E.M a
  kills {D} : 0 ≤ D → Kills E.M D → Kills M D
  kernels {a v : Deg H} {r δ : ℝ} : IsConvex a.1 → IsConvex v.1 → 0 < δ → Kernels E.M a (v + δ • 𝐡) r → Kernels M a v r

theorem isNice {E : Y.Sheaf H} {f : E.M ⟶ M} (t : E.IsTidy f) : IsNice E M := ⟨t.steady, E.regular.of_iso f t.iso, t.thick, fun c => dim_of_iso f (t.iso _ c), fun _ => t.kills,
  fun a v p k => (k.anti (E.finite _) (by rw [add_sub_cancel_left]; exact Divisors.smul_mem p.le H.2)).of_iso f (t.iso _ a) (t.iso _ (Divisors.add_mem a v))⟩

namespace IsNice

variable {E : Y₀.Sheaf H} (k : IsNice E M)
include k

theorem plain : IsPlain M := (k.steady (h := 𝐡) H.2).plain

theorem half {a v : Deg H} {r δ : ℝ} (c : IsConvex a.1) (u : IsConvex v.1) (p : 0 < δ) (h : Kernels E.M a (v + δ • 𝐡) r) : Kernels M a (v + (δ / 2) • 𝐡) r :=
  k.kernels c (isConvex_add u (half_pos p).le rfl) (half_pos p) (by rwa [add_assoc, ← add_smul, add_halves])

theorem next (L : Ultra n₀ 𝒰 M M') (plain : IsPlain M') (regular : Over.IsRegular M') (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M') (same : ∀ a, dim M' a = dim M a)
    (kernels : ∀ {a v r} {δ : ℝ}, 0 < δ → IsConvex v.1 → Kernels M a (v + δ • 𝐡) r → Kernels M' a v r) : IsNice E M' := by
  refine ⟨fun c => ⟨plain, fun a ε p => ?_, by simpa only [same] using (k.steady c).dim⟩, regular, thick, fun c => (same _).trans (k.size c), fun z h a b l => ?_,
    fun c u p h => kernels (half_pos p) u (k.half c u p h)⟩
  · obtain ⟨δ, z, h⟩ := (eventually_mem_nhdsWithin.and ((k.steady c).kernels a ε p)).exists
    filter_upwards [Ioo_mem_nhdsGT z] with θ l
    exact kernels (sub_pos.2 l.2) (Divisors.smul_mem l.1.le H.2) (by rwa [← add_smul, add_sub_cancel])
  · rw [← L.one (sub_nonneg.2 ((le_add_of_nonneg_right z).trans l)), k.kills z h a b l]; exact map_zero _

theorem multiple {n : Deg H → ℕ} {R : Matrices Y.all Y.C n} (L : Ultra n₀ 𝒰 M R.module) (same : IsMultiple 1 M R.module) (odd : ∀ a, Transport.Seeds.IsOdd R a) :
    IsNice E R.module :=
  have o a := isOver_module (odd a).1
  have fin a := (k.plain.isOver a).finite
  k.next L ⟨inferInstance, o⟩ (fun _ => good_of_fault (M := R.module) fun g c => by rw [same.fault, (isExactAt_of_good H.2 k.regular c).fault fin, mul_zero])
    (by simpa only [AreUniformlyThick, loss_eq (o _).finite (o _).finite, loss_eq (fin _) (fin _), same.dim, same.reach, _root_.one_mul] using k.thick) (by simp [same.dim])
    fun p _ h => by simpa only [_root_.one_mul] using same.kernels zero_le_one (h.anti (fin _) (by rw [add_sub_cancel_left]; exact Divisors.smul_mem p.le H.2))

theorem inherits {C} (L : Ultra n₀ 𝒰 M M') (h : Transport.Inherits C M M') : IsNice E M' :=
  k.next L ⟨h.space, fun a => h.isOver (k.plain.isOver a)⟩ (h.regular k.plain.isOver k.regular) h.thick h.dim (h.kernels (k.plain.isOver _))

def sheaf : Y.Sheaf H := ⟨M, k.plain, k.regular, k.regular.thick (k.plain.isOver · |>.finite) fun ε p =>
  (eventually_mem_nhdsWithin.and ((k.steady (h := 𝐡) H.2).kernels _ ε p)).exists⟩

theorem isTidy : k.sheaf.IsTidy (𝟙 M) := ⟨fun _ _ => IsIso.id _, k.steady, k.thick, id⟩

theorem isLike (L : Flat fun _ => M) (big : X.IsBig H) : (k.isTidy.flat L big).spread.IsLike E := have h := k.isTidy.isLike L big
  ⟨fun c => (h.size c).trans (k.size c), fun z p => h.kills z (k.kills z p), fun c u p l => h.kernels c u (half_pos p) (k.half c u p l)⟩

theorem nonempty_flat (big : X.IsBig H) : Nonempty (Flat fun _ => M) :=
  Over.nonempty_flat big (fun a => (ENNReal.exists_nat_gt (k.plain.isOver a).finite).imp fun _ l _ => l.le) k.thick

end IsNice
end FormsAsCovers.Summit.Products.Roofs
