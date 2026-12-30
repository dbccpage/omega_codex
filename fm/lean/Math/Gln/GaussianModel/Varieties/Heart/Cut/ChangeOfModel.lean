import Gln.GaussianModel.Varieties.Heart.Cut.BalancedImpliesRegular
import Gln.GaussianModel.Varieties.Heart.Cut.RegularImpliesBalanced
import Gln.GaussianModel.Varieties.Heart.Toric.PositiveRank

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound GaussianCohomology Jets GaussianFoundations.Laurent Submodule Marked
open Fintype (card)
open scoped TensorProduct
variable {S : Blocks} {R α β γ V W N : Type} [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype N] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {m l n : ℕ} {s : Scale S.width} {a b : ℤ}

theorem total_bound {r} {x : Fin (r + 1) → Module.End R V} (comm : ∀ i j, Commute (x i) (x j)) {U B : ℤ → Submodule R V} [∀ a, FinDim R (U a)]
    (u : ∀ j a, (U a).map (x j) ≤ U (a + 1)) (v : ∀ j a, (B a).map (x j) ≤ B (a + 1)) {δ} (h : ∀ i, b + a - 1 ≤ i → i ≤ b + a + r → kosHom x U B i ≤ δ) :
    total x (U <| b + ·) (B <| b + ·) a ≤ (r + 2) * δ := by
  refine le_of_eq_of_le (by simp only [total, add_assoc]) ((total_le (P := ⟨U, x, fun j _ _ m => u j _ (mem_map_of_mem m), comm⟩) (fun j _ _ m => v j _ (mem_map_of_mem m)) (b + a)).trans ?_)
  exact (Finset.sum_le_card_nsmul _ _ δ fun p _ => h _ (by omega) (by have := p.2; simp only [Fintype.card_fin] at this; omega)).trans_eq (by simp [add_assoc, one_add_one_eq_two])

theorem total_bot {r} {x y : Fin (r + 1) → Module.End R V} (w : y = x) (comm : ∀ i j, Commute (x i) (x j)) (U : ℤ → Submodule R V) [∀ a, FinDim R (U a)]
    (u : ∀ j a, (U a).map (y j) ≤ U (a + 1)) {δ} (h : ∀ i, b + a - 1 ≤ i → i ≤ b + a + r → kosHom x U ⊥ i ≤ δ) : total y (U <| b + ·) ⊥ a ≤ (r + 2) * δ := by
  subst w; exact total_bound (B := ⊥) comm u (by simp) h

theorem finite_sol {J : Type} (x : Marked R R J V) [Module.Finite R x.top] (W : Conds J R α) [Finite W]
    (h : ∀ j, ∃ (T : Type) (_ : AddCommGroup T) (_ : Module R T) (_ : Module.Free R T) (f : V →ₗ[R] T), x.cond j = f.ker) : Module.Finite R (x.sol W) := by
  choose T _ _ _ f w using h
  rw [show x.sol W = rows α x.top ⊓ (LinearMap.pi fun k : W => f k.1.1 ∘ₗ x.form k.1.2).ker by ext; simp [mem_sol, w, funext_iff, -form_apply]]
  infer_instance

section
variable {X : Variety Qbar} [e : Embedded X S] [NeZero n] {ρ : R →ₐ[Qbar] R} (K : Kernel X ρ) {x : R} {f : X.A} {g g' d : X.G}

theorem Kernel.val_right (o : ∀ y, Commute x (ρ y)) (h : f ∈ X.deg d) (w : g + d = g') (u) (T : Marked.Formula _ R α) :
    ((K.marked u g).val T).map (right (x ⊗ₜ f)) ≤ (K.marked u g').val T := by
  have comm (φ : R →ₐ[Qbar] R) (o : ∀ y, Commute x (φ y)) (u) : Commute (changeCoefficients φ X.A u) (x ⊗ₜ f) := u.inductionOn (fun _ _ => .tmul (o _).symm (.all ..)) (by simp +contextual)
  have lin : (K.marked u g).Linear (K.marked u g') (right (x ⊗ₜ f)) := fun c v => funext fun p => (comm (odd ρ) (fun _ => o _) (c.unop ⊗ₜ 1)).right_comm (v p)
  rintro _ ⟨_, ⟨v, k, rfl⟩, rfl⟩
  obtain ⟨top, cond⟩ := (mem_sol _).1 k
  refine ⟨(right (x ⊗ₜ f)).compLeft _ v, (mem_sol _).2 ⟨fun a => K.mul_mem (comm _ fun _ => o _) (forms_tmul x (by simpa [← w])) (top a), fun ⟨j, _⟩ k => ?_⟩, funext fun _ => lin.form _⟩
  erw [lin.form]
  cases j; exacts [(congrArg _ (cond _ k)).trans (map_zero _), fun p t => widen_mul (cond _ k p t) _]

theorem Kernel.val_axis (c : ℤ) (T : Marked.Formula _ R α) (j) (a : ℤ) :
    ((K.marked (S.units n) ((a + c) • (polar X n).deg)).val T).map (axis X α n _ j) ≤ (K.marked (S.units n) ((a + 1 + c) • (polar X n).deg)).val T :=
  K.val_right (x := 1) (by simp) ((polar X n).mem j) (by module) _ T

theorem commute_axis {ι} (i j) : Commute (axis (R := R) X α n ι i) (axis X α n ι j) := LinearMap.ext fun _ => funext₂ fun _ _ => mul_form_comm ..

variable {A : FiniteComplexes X R} {c : ℤ} {u : A ⟶ sheaf R α (c • (polar X n).deg)} {p q : ℤ} (M : Model (polar X n) m u p q l)

theorem Model.base_right (o : ∀ y, Commute x (ρ y)) (h : f ∈ X.deg (b • (polar X n).deg)) :
    (M.val K.plain (a • (polar X n).deg + 0 • e.step)).map (right (x ⊗ₜ f)) ≤ M.val K.plain ((a + b) • (polar X n).deg + 0 • e.step) :=
  (M.right_mem K o h).trans_eq (congrArg _ (by module))

theorem Model.smooth_right {L k j} (σ : Spread R L k j) {W : Conds _ R α} (fin : W.Finite) (o : ∀ y, Commute x (ρ y)) (h : f ∈ X.deg (b • (polar X n).deg)) :
    (M.smooth σ W K a).map (right (x ⊗ₜ f)) ≤ M.smooth σ W K (a + b) := by
  have comm (φ : R →ₐ[Qbar] R) (o : ∀ y, Commute x (φ y)) (u f) : Commute (changeCoefficients φ X.A u) (x ⊗ₜ f) := u.inductionOn (fun _ _ => .tmul (o _).symm (.all ..)) (by simp +contextual)
  have hom : (K.probe L).Hom ((K.probe L).shift (b • (polar X n).deg)) (((L.inner R).act (.op (x ⊗ₜ f))).compLeft _) :=
    ⟨fun u v => funext₂ (by simp [Probe.shift, Probe.move_act, Probe.mat_apply, Finset.sum_mul, (comm (odd ρ) (fun _ => o _) u _).right_comm]), fun {_ v} m =>
      ⟨fun p t => Probe.mem _ (forms_tmul x (by simpa)) (m.1 p t), ((L.inner R).mat_comm (y := L.inner R) (m := K.d) (g := (L.inner R).act (.op (x ⊗ₜ f))) (fun i j => have ⟨u, w⟩ := K.even i j
        LinearMap.congr_fun ((show Commute (K.d i j) (x ⊗ₜ f) from w ▸ comm (even ρ) (fun _ => o _) u f).symm.op.map (L.inner R).act).eq) v).symm.trans ((congrArg _ m.2).trans (map_zero _))⟩⟩
  have sol := K.val_right (g := (a + c) • (polar X n).deg) (g' := (a + b + c) • (polar X n).deg) o h (by module) (S.units n) (whole fin)
  rw [val_whole, val_whole] at sol
  exact map_le_iff_le_comap.2 fun v k => ⟨fun i t => sol (mem_map_of_mem (k.1 i t)),
    (M.val_mem hom).trans_eq (congrArg _ (by module)) ⟨_, k.2, funext₂ fun a p => (σ.inner _ (v · a p)).symm⟩⟩

theorem Model.val_le (x : Probe _ R V) (w : g + c • (polar X n).deg = g') : M.val x g ≤ rows α (x.deg g') :=
  map_le_iff_le_comap.2 fun _ k => x.mat_mem (by simpa [Maps, ← w] using M.out_maps) k.1

theorem Ripe.lineSol_eq (h : Ripe X n ((m : ℤ) • (polar X n).deg)) (le : m ≤ a) (x : Marked R R S.Spot (Forms X R)) (top : x.top = forms X R (a • (polar X n).deg))
    (act : ∀ c v, x.act (.op c) v = v * c ⊗ₜ 1) (mark : ∀ p, x.mark p = (markIdeal X (S.units n) p).baseChange R) {W : Conds _ R α} [Fintype W] : x.sol W = (lineSol X n W).deg a := by
  ext v
  have form (k : W) : (Probe.self X R).mat (constant X fun k : W => k.1.2) v k = x.form k.1.2 v := by simp [Probe.mat_apply, act, constant]
  simp only [solved, mem_sol, mem_inf, mem_comap, mem_pi, form, Set.mem_univ, true_imp_iff, Subtype.forall, ← top]
  refine and_congr_right fun k => forall₂_congr fun ⟨p, f⟩ _ => ?_
  obtain _ | p := p; simp [condIdeal, widen]
  exact (SetLike.ext_iff.1 (mark p) _).trans (h.mem p (sub_smul a m (polar X n).deg ▸ polar_mem (by omega)) (top.le (x.form_mem f k)))

theorem Model.val_fg {x : Probe _ R V} [Module.Projective R V] : (M.val x g).FG := .map _ (Module.Finite.iff_fg.1 inferInstance)

theorem Model.smooth_fg {L k j} (σ : Spread R L k j) (W : Conds _ R α) [Finite W] : (M.smooth σ W K a).FG := by
  have : Module.Finite R (K.marked (S.units n) ((a + c) • (polar X n).deg)).top := K.plain.finite _
  have := finite_sol (K.marked (S.units n) ((a + c) • (polar X n).deg)) W <| Option.rec ⟨_, _, _, inferInstance, .id, rfl⟩ fun p =>
    ⟨_, _, _, inferInstance, ((markIdeal X (S.units n) p).mkQ.baseChange R).compLeft _, Submodule.ext fun v => by
      simpa [funext_iff, Kernel.marked] using! forall_congr' fun i => (SetLike.ext_iff.1 (lTensor_mkQ R (markIdeal X (S.units n) p)) (v i)).symm⟩
  have := Module.Finite.iff_fg.2 (M.val_fg (x := K.probe L) (g := a • (polar X n).deg + k • e.step))
  refine fg_of_fg_map_injective _ (σ.all_inj _) ?_
  rw [smooth, ← map_inf_eq_map_inf_comap]
  exact Module.Finite.iff_fg.1 inferInstance

variable (R V N) in
def number : (N → V) ≃ₗ[R] Fin (card N) → V := .funCongrLeft R V (Fintype.equivFin N).symm

theorem rdim_map_number (U : Submodule R (N → V)) : rdim R (U.map (number R V N).toLinearMap) = rdim R U := realDim_map_eq₂ fun _ _ => (number ..).map_eq_zero_iff.1

theorem number_right {ι} {f : Forms X R} {U V : Submodule R (N → α → ι → Forms X R)} (h : U.map (right f) ≤ V) :
    (U.map (number R _ N).toLinearMap).map (right f) ≤ V.map (number R _ N).toLinearMap := by rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, h (mem_map_of_mem m), rfl⟩

theorem kosHom_number {ι} (U : ℤ → Submodule R (N → α → ι → Forms X R)) :
    kosHom (axis X α n ι · |>.compLeft _) (U · |>.map (number R _ N).toLinearMap) ⊥ a = kosHom (axis X α n ι · |>.compLeft _) U ⊥ a := by
  rw [← kosHom_map (y := (axis X α n ι · |>.compLeft _)) (f := (number R _ N).toLinearMap) (number ..).injective (fun _ _ => by rfl) U]
  simp only [Pi.bot_def, Submodule.map_bot]

theorem total_number {ι} (U : ℤ → Submodule R (N → α → ι → Forms X R)) (_ : ∀ a, FinDim R (U a)) (up : ∀ j a, (U a).map (right (1 ⊗ₜ (polar X n).val j : Forms X R)) ≤ U (a + 1)) {δ}
    (h : ∀ i, b + a - 1 ≤ i → i ≤ b + a + S.width → kosHom (axis X α n ι · |>.compLeft N) U ⊥ i ≤ δ) :
    total (fun j => right (1 ⊗ₜ (polar X n).val j : Forms X R)) (fun i => (U (b + i)).map (number R _ N).toLinearMap) ⊥ a ≤ (S.width + 2) * δ := by
  have w (N : Type) : (fun j => right (1 ⊗ₜ (polar X n).val j : Forms X R)) = (axis X α n ι · |>.compLeft N) := by ext; simp [axis]
  have c (N : Type) (i j) : Commute ((axis (R := R) X α n ι i).compLeft N) ((axis X α n ι j).compLeft N) := LinearMap.ext fun v => funext fun k => LinearMap.congr_fun (commute_axis i j).eq (v k)
  refine total_bot (w _) (c _) (U · |>.map (number R _ N).toLinearMap) (fun j a => number_right (up j a)) fun i p q => ?_
  rw [kosHom_number]; exact h i p q

theorem Model.total_smooth {L k j} (σ : Spread R L k j) {W : Conds _ R α} (fin : W.Finite) {δ}
    (h : ∀ i, b + a - 1 ≤ i → i ≤ b + a + S.width → kosHom (axis X α n _ · |>.compLeft _) (M.smooth σ W K) ⊥ i ≤ δ) :
    total (fun j => right (1 ⊗ₜ (polar X n).val j : Forms X R)) (fun i => (M.smooth σ W K (b + i)).map (number R _ L.N).toLinearMap) ⊥ a ≤ (S.width + 2) * δ :=
  total_number (M.smooth σ W K) (fun _ => finDim_inf) (fun j i => M.smooth_right (a := i) (b := 1) K σ fin (x := 1) (f := (polar X n).val j) (by simp) (by rw [one_smul]; exact (polar X n).mem j)) h

theorem Model.total_base (h : ∀ i, b + a - 1 ≤ i → i ≤ b + a + S.width → kosHom (axis X α n _) (fun a => M.val K.plain (a • (polar X n).deg + 0 • e.step)) ⊥ i ≤ 0) :
    total (fun j => right (1 ⊗ₜ (polar X n).val j : Forms X R)) (fun i => M.val K.plain ((b + i) • (polar X n).deg + 0 • e.step)) ⊥ a ≤ 0 :=
  have up (j i) := M.base_right (a := i) (b := 1) K (x := 1) (f := (polar X n).val j) (by simp) (by rw [one_smul]; exact (polar X n).mem j)
  (total_bot (y := fun j => right (1 ⊗ₜ (polar X n).val j : Forms X R)) (x := axis X α n K.ι) (a := a) (b := b) (funext fun _ => LinearMap.ext fun _ => funext₂ fun _ _ => op_smul_eq_mul ..)
    commute_axis (fun a => M.val K.plain (a • (polar X n).deg + 0 • e.step)) up h).trans_eq (mul_zero _)

theorem annihilated_number {ι} (u : Matrix β γ (Forms X R)) {U : Submodule R (N → α → ι → Forms X R)} (_ : FinDim R U) :
    rdim R (annihilated u (U.map (number R _ N).toLinearMap)) ≤ rdim R (annihilated u U) := by
  refine (realModuleDim_mono (B := (annihilated u U).map ((number R _ N).toLinearMap.compLeft β)) ?_).trans realDim_map_le₂
  rintro v ⟨m, z⟩
  obtain ⟨v, k, rfl⟩ := (map_rows ..).ge m
  exact mem_map_of_mem ⟨k, (mem_iInf _).2 fun c => (number R _ N).map_eq_zero_iff.1 (.trans (by simp only [LinearMap.sum_apply, map_sum]; rfl) ((mem_iInf _).1 z c))⟩

end

def Bundle.shift {r} (K : Bundle R r) (w : ℤ) : Bundle R r := ⟨(K.tw · + w), ⟨K.cx.V, K.cx.d, (K.cx.maps · |>.cast), K.cx.d_d⟩,
  K.split.imp fun _ h n j => (h n j).imp fun _ => .imp_left (· · |>.cast), K.finite.imp (by simp)⟩

def Stage.place (z : Stage R S.width) (n) [NeZero n] : Place (S.var Qbar) R n := ⟨z, z.pull n, z.pull_const n, z.pull_axis n⟩

theorem Bundle.on_shift (K : Bundle R S.width) (z : Stage R S.width) [NeZero n] {w} (h : w + a = b) :
    (K.shift w).on z n a = ((z.place n).kernel K).marked (S.units n) (b • (polar (S.var Qbar) n).deg) := by
  have ext {V} [AddCommGroup V] [Module R V] : ∀ {x y : Marked R R S.Spot V}, x.act = y.act → x.top = y.top → x.mark = y.mark → x = y := by rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩; rfl
  refine ext (RingHom.ext fun _ => rfl) (congrArg₂ (fun g (f : _ →ₗ[R] K.cx.V 0 × z.μ → Forms (S.var Qbar) R) => rows (K.cx.V 1 × z.μ) (forms (S.var Qbar) R g) ⊓ f.ker)
    (x := fun i => (K.tw 1 + w + a) * (S.units n i : ℕ)) (x' := K.tw 1 • (polar (S.var Qbar) n).deg + b • (polar (S.var Qbar) n).deg) (funext fun i => ?_)
    (y := ((z.place n).d K 0).vecMulLinear.restrictScalars R) (LinearMap.ext fun v => (Probe.self_mat (X := S.var Qbar) ((z.place n).d K 0) v).symm)) rfl
  change (K.tw 1 + w + a) * (S.units n i : ℕ) = K.tw 1 * (S.units n i : ℕ) + b * (S.units n i : ℕ)
  simp [← h]; ring

end GaussianVarieties.Heart
