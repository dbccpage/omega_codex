import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.NestedLifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.MatrixModuleLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.ThickQuotient

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent Matrix
open QuaternionForms (Rk Mx.rk Mx.img Mx.lin Mx.img_le_img)
open GaussianFoundations.TestsBoundedBy (spare)
open Grand.Limit (Divisors)
open Grand.Variety (od)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (ground)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P K L ρ o α β γ : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {z W h : Deg H}
  [Fintype ρ] [DecidableEq ρ] [Fintype o] [DecidableEq o] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] {deg : ρ → Deg H} {R R' : Inner Y H A} {split : B.SplitsAt tripleUltrafilter}

theorem range_le_iff {L : Lin} [Tensor L] [Complete L] [Products L] {a b : Op L} : a.range ≤ b.range ↔ b ∣ a := by
  refine ⟨fun l => ?_, fun ⟨c, e⟩ _ m => let ⟨w, k⟩ := Op.mem_range.1 (e ▸ m); Op.mem_range.2 ⟨c w, k⟩⟩
  obtain ⟨g, e⟩ := OpField.regular b
  refine ⟨g * a, .trans ((Op.range_le_iff (by rw [← mul_assoc, e])).1 (l.trans fun _ m => ?_)).symm (mul_assoc ..)⟩
  exact let ⟨w, k⟩ := Op.mem_range.1 m; Op.mem_range.2 ⟨b w, congr($e w).trans k⟩

theorem img_rest {x : Matrix β α K} {G : Matrix α β K} (e : x * G * x = x) : Mx.img (1 - G * x) = (Mx.lin x).ker := by
  refine le_antisymm ?_ fun v (k : _ *ᵥ v = 0) => ⟨v, show _ *ᵥ v = v by simp [sub_mulVec, ← mulVec_mulVec, k]⟩
  rintro _ ⟨v, rfl⟩; exact (mulVec_mulVec ..).trans (by simp [Matrix.mul_sub, ← Matrix.mul_assoc, e])

set_option maxHeartbeats 400000 in
theorem Kernels.exact {σ : Type} {c : Mod σ Kᵐᵒᵖ → ℝ} {T : K →+* L} (N : Kernels c T) (syl : Far.Lift.IsSylvester c) {ω : σ → Matrix α α K} {ω' : σ → Matrix β β K} {π : Matrix β α K}
    {E : Matrix β β K} (comm : ∀ s, π * ω s = ω' s * π) (one : ∀ s, E * ω' s = ω' s * E) (idem : E * E = E) (onto : Mx.img π = Mx.img E) {G} (reg : N.Z ω' * G * N.Z ω' = N.Z ω')
    (zero : (1 - N.Z ω' * G) * π.map (T.comp od) * N.Z ω = 0) :
    ∃ (y : Matrix α α K) (a b : Matrix α α L) (c : Matrix α β L), π * y = 0 ∧ y.map (T.comp od) * a + N.Z ω * b + c * ((1 - N.Z ω' * G) * π.map (T.comp od)) = 1 := by
  obtain ⟨F, split, -⟩ := QuaternionForms.Mx.regular π
  let hom {α : Type} [Fintype α] {ω : σ → Matrix α α K} {π : Matrix β α K} (k : ∀ s, π * ω s = ω' s * π) :=
    Mod.hom (matrices ω) (matrices ω') (Mx.lin π) fun s v => (mulVec_mulVec ..).trans ((congrArg (· *ᵥ v) (k s)).trans (mulVec_mulVec ..).symm)
  have keeps : (matrices ω').Keeps (Mx.lin E).ker := fun s v (e : Mod.lin (hom one) v = 0) => show Mod.lin (hom one) _ = 0 by rw [Mod.comm, e, map_zero]
  have size {α : Type} [Fintype α] [DecidableEq α] {ω : σ → Matrix α α K} {π : Matrix β α K} (k : ∀ s, π * ω s = ω' s * π) (onto : Mx.img π = Mx.img E) {y : Matrix α α K}
      (e : Mx.img y = (Mx.lin π).ker) : Fintype.card α - Mx.rk (fromCols (y.map (T.comp od)) (N.Z ω)) = c keeps.quot := by
    have fix (v) : E *ᵥ π *ᵥ v = π *ᵥ v := let ⟨w, (e : _ *ᵥ w = _ *ᵥ v)⟩ := onto.le ⟨v, rfl⟩; by rw [← e, mulVec_mulVec, idem]
    have top : Mx.img (1 : Matrix α α K) = ⊤ := LinearMap.range_eq_top.2 fun v => ⟨v, one_mulVec v⟩
    have all : (matrices ω).Keeps ⊤ := fun _ => le_top
    have whole := N.rank (ω := ω) (1 : Matrix α α K) (top ▸ all)
    rw [Matrix.map_one _ (map_zero _) (map_one _), top, all.corank, syl.zero (X := all.quot) ((CategoryTheory.Limits.IsZero.iff_id_eq_zero _).2
      (Mod.ext fun _ => Subsingleton.elim (α := (α → K) ⧸ (⊤ : Submodule Kᵐᵒᵖ _)) _ _)), Mx.rk, Near.Copy.img_fromCols,
      sup_eq_left.2 (Mx.img_le_img.2 ⟨_, (one_mul _).symm⟩), ← Mx.rk, QuaternionForms.Mx.rk_one] at whole
    rw [N.rank y (e ▸ fun s v (e : Mod.lin (hom k) v = 0) => show Mod.lin (hom k) _ = 0 by rw [Mod.comm, e, map_zero]), whole, e,
      corank_ker syl (U := (Mx.lin π).ker) (CategoryTheory.CategoryStruct.comp (hom k) keeps.π) ((Submodule.mkQ_surjective _).forall.2 fun v => (onto.ge ⟨v, rfl⟩).imp fun w e =>
        (Submodule.Quotient.eq _).2 (LinearMap.sub_mem_ker_iff.2 ((fix w).trans e))) (Submodule.ext fun v => (Submodule.Quotient.mk_eq_zero _).trans (Eq.congr_left (fix v)))]
    ring
  have eq := (size comm onto (img_rest split)).trans (size one rfl (img_rest (G := 1) (by rw [mul_one, idem]))).symm
  have null : π * (1 - F * π) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, split]; simp
  rw [rk_rest reg, one_mul] at eq
  have cover := (QuaternionForms.Mx.rk_add_le (1 - N.Z ω' * G) (N.Z ω' * G)).trans (add_le_add_right (QuaternionForms.Mx.rk_mul_le_left ..) _)
  rw [sub_add_cancel, QuaternionForms.Mx.rk_one] at cover
  clear size; clear_value hom
  generalize 1 - N.Z ω' * G = p, 1 - F * π = y, T.comp od = τ at *
  have two := QuaternionForms.Mx.rk_add_le (p * (1 - E).map τ) (p * E.map τ)
  rw [← mul_add, ← Matrix.map_add _ τ.map_add, sub_add_cancel, Matrix.map_one _ τ.map_zero τ.map_one, mul_one, show Mx.rk (p * E.map τ) = Mx.rk (p * π.map τ) by
    rw [Mx.rk, Mx.rk, QuaternionForms.Mx.img_mul, QuaternionForms.Mx.img_mul, (img_map_le τ onto.le).antisymm (img_map_le τ onto.ge)]] at two
  obtain ⟨C, e, -⟩ := QuaternionForms.Mx.regular (p * π.map τ)
  have three := Summit.Model.rk_frobenius (p * π.map τ) 1 (1 - C * (p * π.map τ))
  rw [Matrix.mul_one, one_mul, QuaternionForms.Mx.rk_one, Matrix.mul_sub, ← Matrix.mul_assoc _ C, e, Matrix.mul_one, sub_self, QuaternionForms.Mx.rk_zero] at three
  obtain ⟨a, k⟩ := Mx.img_le_img.1 (Grand.Lift.eq_of_rank (QuaternionForms.Mx.fg_img (fromCols (y.map τ) (N.Z ω))) (QuaternionForms.Mx.fg_img (1 - C * (p * π.map τ))) (by
    rw [img_rest e]; rintro _ ⟨v, rfl⟩; exact (mulVec_mulVec ..).trans (by rw [mul_fromCols, zero, Matrix.mul_assoc, ← Matrix.map_mul, null]; simp))
    (show Mx.rk _ ≤ Mx.rk _ by linarith only [eq, cover, two, three])).ge
  exact ⟨y, a.toRows₁, a.toRows₂, C, null, by rw [← fromCols_mul_fromRows, fromRows_toRows, ← k, sub_add_cancel]⟩

abbrev Hom.arrow (u : Hom R' R) : Arrow R R' := ⟨.id _, id, id, fun _ _ => rfl, id, id, u.app, u.isLocal, u.comm⟩

theorem exists_hide (R : Inner Y H A) (g : Laurent.Sym) : ∃ f : Laurent.Sym, (∀ t ∈ B.rows, f t = t) ∧ ∀ x : K, spare g • R.hide x = R.hide (spare f • x) := by
  obtain ⟨f, fix, e⟩ := exists_over R g
  obtain ⟨p, q⟩ := (exists_back (R.site.trans TestsBoundedBy.even)).choose_spec
  refine ⟨f, fix, fun x => ?_⟩
  rw [smul_eq_move, smul_eq_move]
  refine (move_move ..).trans ((move_congr (Nominal.lies _) fun t _ => ?_).trans (move_move ..).symm)
  generalize (exists_back (R.site.trans TestsBoundedBy.even)).choose = J at p q
  change spare g (J t) = J (spare f t)
  by_cases o : ∃ s, R.site.trans TestsBoundedBy.even s = t
  · obtain ⟨u, rfl⟩ := o; rw [p]; simpa [e] using (p (g u)).symm
  rw [show spare f t = t by
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t; swap; simp
    simpa using fix t (by_contra fun n => o ((R.range_site.ge n).imp fun _ => congrArg TestsBoundedBy.even)), q t o]; simp

variable (F : R'.Folding deg) (p : R'.Poles split) {c c' : B.Cell tripleUltrafilter} {m : ℕ}

structure Extends (Z : (c.Λ m).L.Sub Unit) (U : Generic.Part (R'.module split c m)) : Prop where
  rows {e : Op (c.Λ m).L} (v) : e.range = Z → (od e ∣ F.equiv split c m v ↔ ∀ i, v i ∈ U.row (deg i))
  steady {a u : Deg H} {y} (k : p.Mem u y) (v) : Cvx a.1 → ((R'.cone split c m).step (Model.Over.mem_step (p.sec k) a) v ∈ U.row (a + u) ↔ v ∈ U.row a)
  ker {a : Deg H} (u : Cvx a.1) : ∃ (n : ℕ) (M : Matrix (Fin n) _ _), Weak.Invariant (Mx.lin M).ker ∧ U.row a = (Mx.lin M ∘ₗ (R'.cone split c m).val u).ker
  range : ∃ e : Op (c.Λ m).L, e.range = Z

variable {k : Fits X z W h} {f : Op (c.Λ m).L →+* L} {size : _ → ℝ} (t : Term R split k c m f size) (q : Hom R' R) (x : Deg H → o → Subring.center Y.Ring)
  (mem : ∀ (g : Deg H) l, (x g l).1 ∈ Y.all.sec g) (Φ : Matrix o o L →+* Op (c'.Λ m).L) (l : o) (loc : ∀ x, B.IsLocal x → c'.loc m x = Φ (.diagonal fun _ => f (c.loc m x)))
  (turns : ∀ g : Laurent.Sym, (∀ t ∈ B.rows, g t = t) → ∃ θ : L →+* L, (∀ x, spare g • Φ x = Φ (x.map θ)) ∧ ∀ a : Deg H, Cvx a.1 → Mx.img ((t.Z a).map θ) ≤ Mx.img (t.Z a))

def Term.link (a : Deg H) := ∑ i, (t.entry q.arrow x a i).map (cornerAddHom (R'.hide.comp Φ) l i)

theorem Term.proj_zero (a) : t.proj a ⬝ t.Z a = 0 := by rw [Term.proj, sub_mul, (QuaternionForms.Mx.regular _).choose_spec.1, one_mul, sub_self]

include mem loc turns

set_option maxHeartbeats 400000 in
theorem Term.invariant {a : Deg H} (u : Cvx a.1) : Weak.Invariant (Mx.lin (t.link q x Φ l a)).ker := fun g v (z : _ *ᵥ v = 0) => by
  obtain ⟨γ, fix, hide⟩ := exists_hide (K := Op (c'.Λ m).L) R' g⁻¹
  obtain ⟨θ, turn, keep⟩ := turns γ fix
  have still {y} (m' : y ∈ rowRing A split) : θ (f (c.loc m (A.ι y))) = f (c.loc m (A.ι y)) := hom_injective (Φ.comp (Matrix.scalar o)) <|
    (congrArg Φ (diagonal_map θ.map_zero)).symm.trans ((turn _).symm.trans (by
      change spare γ • Φ (.diagonal _) = Φ (.diagonal _)
      exact (loc _ m'.1).subst (motive := fun x => spare γ • x = x) ((Ground.IsLocal.loc_smul m'.1 γ).symm.trans (congrArg (c'.loc m) ((A.ι.lies_iff.2 m'.2).fixed fix)))))
  obtain ⟨C, e⟩ := Mx.img_le_img.1 (Grand.Lift.eq_of_rank (QuaternionForms.Mx.fg_img _) (QuaternionForms.Mx.fg_img _) (keep a u) (Weak.Action.rk_map ..).ge).ge
  have same : (t.proj a).map θ ⬝ t.proj a = (t.proj a).map θ := by
    have : (t.proj a).map θ ⬝ t.Z a = 0 := by rw [e, ← Matrix.mul_assoc, ← Matrix.map_mul, t.proj_zero]; simp
    exact (Matrix.mul_sub ..).trans (by rw [← Matrix.mul_assoc, this]; simp)
  have key : (t.link q x Φ l a).map (MulSemiringAction.toRingHom _ _ (spare g⁻¹)) =
      (((t.proj a).map θ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).map (cornerAddHom (R'.hide.comp Φ) l l) ⬝ t.link q x Φ l a := by
    rw [link, Matrix.mul_sum]
    refine Matrix.ext fun r s => ?_
    rw [map_apply, Matrix.sum_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul₂ (cornerAddHom (R'.hide.comp Φ) l i) (by simp [corner_mul_corner]), entry]
    erw [submatrix_mul_equiv ((t.proj a).map θ) _ _ finSumFinEquiv.symm, ← Matrix.mul_assoc, same]
    nth_rw 2 [← show ((stack k c m q.arrow x a i).map f).map θ = (stack k c m q.arrow x a i).map f by
      ext (r | r) s; exacts [still (q.arrow.column_mem x mem u k.rows.1 i r s), still (q.arrow.column_mem x mem u k.rows.2.1 i r s)]]
    rw [← Matrix.map_mul]
    exact (hide _).trans (congrArg R'.hide ((turn _).trans (congrArg Φ (map_single ..))))
  refine funext fun r => (smul_eq_zero_iff_eq (spare g⁻¹)).1 (((MulSemiringAction.toRingHom _ _ (spare g⁻¹)).map_mulVec _ _ r).trans ?_)
  rw [key, show MulSemiringAction.toRingHom _ _ (spare g⁻¹) ∘ (spare g • v) = v by ext1; simp, ← mulVec_mulVec, z, mulVec_zero]; rfl

variable (k c m) in
omit mem loc turns in
def missed (a : Deg H) : ℝ := letI E := k.win fun g => R.on c m (g + a) (g + a) fun _ => 1; Mx.rk E - Mx.rk (E ⬝ .of fun r (b : o × _) => Term.stack k c m q.arrow x a b.1 r b.2)

set_option maxHeartbeats 1600000 in
theorem Term.exists_image {p' : R.Poles split} (same : ∀ {u y}, p.Mem u y → p'.Mem u y) {e} (fixed : ∀ g : Laurent.Sym, (∀ t ∈ B.rows, g t = t) → Φ e ∣ spare g • Φ e)
    (img : Mx.img e = (Mx.img (blockDiagonal' (t.Z <| deg ·))).comap (Mx.lin ((c.mat m (q.arrow.cover F k x)).map f))) :
    ∃ (U : Generic.Part (R'.module split c' m)) (u : Generic.Shadow U.quot (cornerCone (R'.hide.comp Φ) l t.cone).module {a | Cvx a.1}), Extends F p (Φ e).range U ∧
      ∀ (a : Deg H) (v : Cvx a.1), U.row a = (Mx.lin (t.link q x Φ l a) ∘ₗ (R'.cone split c' m).val v).ker ∧
        Fintype.card o * Generic.error (u.app ⟨a, v⟩) ≤ missed c m k q x a ∧ Function.Injective (u.app ⟨a, v⟩) := by
  obtain ⟨φ, comm, ker, val, coker⟩ := t.exists_link q.arrow F x mem Φ l fixed img loc
  have inj {a u y} (n : p.Mem u y) (v) := t.injective (a := a) (R'.hide.comp Φ) l (same n) v rfl (Model.Over.mem_step (p.sec n) a)
  generalize cornerCone (R'.hide.comp Φ) l t.cone = Γ at *
  obtain ⟨U, eq⟩ : ∃ U : Generic.Part (R'.module split c' m), ∀ a u, U.row a = (φ a u).ker := by
    refine ⟨⟨fun a => ⨅ (b) (q) (s) (n : s ∈ Y.all.sec ↑(b - a)), (φ b q ∘ₗ (R'.cone split c' m).step n).ker, fun a b x k v l => ?_⟩, fun a u => Submodule.ext fun v => ?_⟩
    · simp only [Submodule.mem_comap, Submodule.mem_iInf, (R'.cone split c' m).act_eq k] at l ⊢
      exact fun _ q _ n => (congrArg (φ _ q) ((R'.cone split c' m).step_step (Tests.Filtration.value_mem k) n v)).trans (l _ q _ (Y.all.mul_mem_sub (Tests.Filtration.value_mem k) n))
    simp only [Submodule.mem_iInf]
    exact ⟨fun k => (congrArg _ (Weak.Cone.val_injective _ u (Weak.Cone.val_eq ..))).symm.trans (k a u 1 (Y.all.one_mem_sub a)),
      fun k _ w _ n => (comm u w n n v).trans ((congrArg _ k).trans (map_zero _))⟩
  have link (a u) : U.row a = (Mx.lin (t.link q x Φ l a) ∘ₗ (R'.cone split c' m).val u).ker :=
    (eq a u).trans (Submodule.ext fun v => (map_eq_zero_iff _ (Γ.val_injective u)).symm.trans (Eq.congr_left (val a u v)))
  refine ⟨U, ⟨fun a => ModuleCat.ofHom (Submodule.liftQ _ (φ a a.2) (eq ..).le), fun a b s n => ?_⟩, ⟨fun v r => ?_, fun n v u => ?_,
    fun u => ⟨_, _, t.invariant q x mem Φ l loc turns u, link _ u⟩, _, rfl⟩, fun a u => ⟨link a u, .trans (le_of_eq (congrArg _ ?_)) (coker a u),
      LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ (eq a u))⟩⟩
  · exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v => (congrArg (Submodule.liftQ _ (φ b b.2) (eq ..).le) congr($(U.proj.comm a b s) v).symm).trans
      ((congrArg (φ b b.2) congr($((R'.cone split c' m).act_eq n) v)).trans ((comm a.2 b.2 (Tests.Filtration.value_mem n) (Tests.Filtration.value_mem n) v).trans congr($(Γ.act_eq n) _).symm))))
  · simp only [eq _ (F.isConvex _)]
    exact .trans ⟨(map_dvd od (range_le_iff.1 r.le)).trans, (map_dvd od (range_le_iff.1 r.ge)).trans⟩ (ker v)
  · rw [eq _ u, eq _ (Inner.Poles.joins n u).2]; exact (Eq.congr_left (comm u _ _ _ v)).trans (map_eq_zero_iff _ (inj n u))
  have one : RamanujanBound.erank (ModuleCat.ofHom (Submodule.liftQ _ (φ a u) (eq a u).le)) = Rk (φ a u).range ⊥ := by rw [Generic.erank_gauge, gauge_eq]; exact congrArg (Rk · ⊥) (Submodule.range_liftQ ..)
  have := (ModuleCat.mono_iff_ker_eq_bot (ModuleCat.ofHom (Submodule.liftQ _ (φ a u) (eq a u).le))).2 (Submodule.ker_liftQ_eq_bot' _ _ (eq a u))
  have two : (RamanujanBound.elen (Γ.module.obj a)).toReal = Mx.rk (Γ.act a a 1) := congrArg ENNReal.toReal
    ((Generic.elen_eq_top_bot _).trans ((gauge_eq ..).trans ((Rk_map _ (Γ.val_injective u) ⊤).trans (by rw [Submodule.map_top, Γ.range_val]))))
  have three := congrArg ENNReal.toReal ((RamanujanBound.imageLength_of_mono _).symm.trans one)
  exact (congr($three + $two - 2 * ($one).toReal)).trans (by unfold QuaternionForms.Gauge.real; dsimp only [id]; ring)

end FormsAsCovers.Summit.Prime.Lift
