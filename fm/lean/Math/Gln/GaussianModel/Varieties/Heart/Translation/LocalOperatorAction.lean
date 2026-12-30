import Gln.GaussianModel.Varieties.Heart.Translation.Peetre

noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound RamanujanBound.Variety GaussianCohomology Jets Submodule MulOpposite GaussianFoundations.Laurent Marked Matrix
open Fintype (card)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R V W N ι : Type} [OpField R] [Algebra Qbar R] [Fintype N] [DecidableEq N]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {Φ : Fields e} {t j : S.ι → ℕ} {a b : X.G} {L : Layers X} {k m : ℕ}

omit e in
theorem mul_form_inj {f : X.A} (h : f ∈ nonZeroDivisors X.A) : Function.Injective (· * 1 ⊗ₜ f : Forms X R → _) := fun u v w => sub_eq_zero.1 <|
  (baseChange_bot (A := R)).le (mem_baseChange.2 fun φ => h.2 _ (by rw [← slice_mul, sub_mul, sub_eq_zero.2 w, map_zero]))

omit e in
theorem mul_form_comm (v w : Forms X R) (f : X.A) : v * 1 ⊗ₜ f * w = v * w * 1 ⊗ₜ f := by rw [mul_assoc, central, mul_assoc]

variable (R) in
abbrev widen (I : Ideal X.A) : Submodule R (Forms X R) := (I.restrictScalars Qbar).baseChange R

omit e in
theorem widen_mul {I : Ideal X.A} {v} (h : v ∈ widen R I) (f) : v * f ∈ widen R I := mul_mem_baseChange (Q := ⊤) (fun _ m _ _ => I.mul_mem_right _ m) h (by simp)

structure Spread (R : Type) [OpField R] [Algebra Qbar R] (L : Layers X) (k : ℕ) (j : S.ι → ℕ) where
  J : Module.End R (L.N → Forms X R)
  inj : Function.Injective J
  inner (f : Forms X R) (v : L.N → Forms X R) : J (v · * f) = (L.inner R).act (op f) (J v)
  mem {g v} : v ∈ rows L.N (forms X R g) → J v ∈ (L.inner R).deg (g + k • e.step)
  ball {q n v} : v ∈ rows L.N (widen R (ball X q (n + j))) → J v ∈ rows L.N (widen R (ball X q n))

namespace Move
variable (T : Move Φ t)

variable (R) in
def jets : Matrix (boundedMultiIndices t) (boundedMultiIndices t) (Forms X R) := of fun α β => 1 ⊗ₜ T.θ (Φ.basic (reach t) α) T.o β

theorem jets_mem (α β) : T.jets R α β ∈ forms X R ((reach t + Φ.ht t β) • e.step) :=
  forms_tmul _ (by simpa only [T.ht_o, zero_smul, sub_zero, add_smul] using T.moves'.mem (Φ.basic_mem (s := reach t) (order_le α.2)) T.o β)

theorem jets_inj : Function.Injective (· ᵥ* T.jets R) := fun u v w => by
  choose c _ gen using fun α => T.thin le_rfl le_rfl (g := -(Φ.ht t α • e.step)) (z := Pi.single α 1) fun β => by
    rw [Pi.single_apply]; split; exacts [by simpa [*] using X.one_mem, zero_mem _]
  let J : Matrix _ _ X.A := of fun α : boundedMultiIndices t => T.θ (Φ.basic (reach t) α) T.o
  have : of c * J = Φ.F ^ reach t • 1 := Matrix.ext fun α β => by simpa [algebraMap_eq_diagonal, Matrix.mul_apply (M := of c), J, one_eq_pi_single] using congrFun (gen α) β
  have reg := (mul_mem_nonZeroDivisors (a := (of c).det) (b := J.det)).1 (by rw [← det_mul, this]; simpa using pow_mem (pow_mem Φ.regular _) _)
  have inv : T.jets R * J.adjugate.map (1 ⊗ₜ[Qbar] · : _ → Forms X R) = Matrix.diagonal fun _ => 1 ⊗ₜ J.det :=
    (Matrix.map_mul (L := J) (f := Algebra.TensorProduct.includeRight.toRingHom)).symm.trans (by simp [mul_adjugate, smul_one_eq_diagonal])
  exact funext fun α => mul_form_inj reg.2 (by simpa only [vecMul_vecMul, inv, vecMul_diagonal] using congr(($w ᵥ* J.adjugate.map (1 ⊗ₜ[Qbar] · : _ → Forms X R)) α))

theorem translationEnd_jets (v β) : translationEnd R T.τ (v ᵥ* T.jets R) β = ∑ α, lifted R T.τ (v α) T.o β * 1 ⊗ₜ Φ.basic (reach t) α := by
  rw [vecMul_eq_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [show v α • T.jets R α = (translationEnd R T.θ (Pi.single T.o (1 ⊗ₜ Φ.basic (reach t) α)) · * v α) from funext fun β => by
    rw [translationEnd_apply, Fintype.sum_eq_single T.o] <;> simp +contextual [jets, (central _ (v α)).eq], translationEnd_mul, translationEnd_inv (T.inv · |>.1), single_vecMul]
  exact central ..

end Move

namespace Spread
variable (σ : Spread R L k j) (T : Move Φ t)

variable (X R) in
def one : Spread R (.one X) 0 (0 : S.ι → ℕ) := ⟨.id, fun _ _ => id, fun f v => funext (by simp [Probe.move_act, Probe.mat_apply, (Layers.one X).moves.lifted_diag f le_rfl]),
  fun m i t => by simpa using m i t, id⟩

def comp : Spread R (L.comp T.moves) (k + reach t) (j + (t - 1)) where
  J := .pi fun i => .proj i.2 ∘ₗ translationEnd R T.τ ∘ₗ (T.jets R).vecMulLinear.restrictScalars R ∘ₗ .pi fun α => .proj i.1 ∘ₗ σ.J ∘ₗ .funLeft R _ (·, α)
  inj u v w := funext fun p => congrFun (σ.inj (a₁ := (u ⟨·, p.2⟩)) (a₂ := (v ⟨·, p.2⟩)) (funext fun i => congrFun (T.jets_inj (a₁ := fun α => σ.J (u ⟨·, α⟩) i)
    (a₂ := fun α => σ.J (v ⟨·, α⟩) i) (Function.LeftInverse.injective (translationEnd_inv (T.inv · |>.2)) (funext fun β => congrFun w (i, β)))) p.2)) p.1
  inner f v := .trans (funext fun i => congrFun (congrArg (translationEnd R T.τ) (funext fun β => by
    change ∑ α, σ.J (v ⟨·, α⟩ * f) i.1 * 1 ⊗ₜ _ = (L.inner R).act (op f) (fun i => ∑ α, σ.J (v ⟨·, α⟩) i * 1 ⊗ₜ _) i.1
    simp only [σ.inner f, Probe.move_act, Probe.mat_apply, Probe.self_act, Finset.sum_mul, mul_form_comm _ (lifted R L.τ _ _ _)]; exact Finset.sum_comm)) i.2)
    (L.shear_act T.moves f fun β i => ((fun α => σ.J (v ⟨·, α⟩) i) ᵥ* T.jets R) β)
  mem {g v} m i _ := (congrArg (forms X R) (by dsimp only; module)).le <| T.moves.translationEnd_mem (a := g + (k + reach t + L.ht i.1) • e.step)
    (fun β _ => sum_mem fun α _ => forms_mul (σ.mem (fun i t => m (i, α) t) i.1 trivial) (T.jets_mem α β) (by dsimp only; module)) i.2 trivial
  ball {q n v} m i _ := by
    change translationEnd R T.τ (_ ᵥ* T.jets R) i.2 ∈ widen ..
    rw [T.translationEnd_jets]
    refine sum_mem fun α _ => widen_mul ?_ _
    exact baseChange_induction (C := (lifted R T.τ · T.o i.2 ∈ widen ..)) (σ.ball (q := q) (n := n + (t - 1)) (by rw [add_right_comm, add_assoc]; exact fun i t => m (i, α) t) i.1 trivial)
      (fun c f m => (lifted_tmul (τ := T.τ) c f T.o i.2).symm ▸ tmul_mem_baseChange_of_mem c (T.ball m T.o i.2)) (by simp +contextual [add_mem])

def mul {f : X.A} {d : ℕ} (mem : f ∈ X.deg (d • e.step)) (reg : f ∈ nonZeroDivisors X.A) : Spread R L (k + d) j where
  J := (LinearMap.mulRight R (1 ⊗ₜ f)).compLeft _ ∘ₗ σ.J
  inj := (mul_form_inj reg).comp_left.comp σ.inj
  inner g v := funext (by simp [σ.inner, Probe.move_act, Probe.mat_apply, Finset.sum_mul, mul_form_comm _ (lifted R L.τ _ _ _)])
  mem m i t := forms_mul (σ.mem m i t) (forms_tmul 1 mem) (by dsimp only; module)
  ball m i t := widen_mul (σ.ball m i t) _

variable (ι) in
def on : (L.N → ι → Forms X R) →ₗ[R] ι → L.N → Forms X R := σ.J.compLeft ι ∘ₗ (flipRows R _ L.N ι).toLinearMap

end Spread

variable {ε : R →ₐ[Qbar] R}

structure Bridge (Φ : Fields e) (t : S.ι → ℕ) (K K' : Kernel X ε) (g₀ d : X.G) (g : (K.ι → Forms X R) →ₗ[R] K'.ι → Forms X R) (ok : X.G → Prop) (η : ℝ) (σ : Spread R L k j) (m : ℕ) where
  {W : Type}
  [group : AddCommGroup W]
  [module : Module R W]
  {Γ : Probe (formed X R) R W}
  {p : W →ₗ[R] K.ι → L.N → Forms X R}
  {q : W →ₗ[R] K'.ι → L.N → Forms X R}
  left : Γ.Hom (K.probe L) p
  right : Γ.Hom ((K'.probe L).shift d) q
  graph : ∀ v ∈ rows L.N (K.plain.deg g₀), ∃ w ∈ Γ.deg (g₀ + k • e.step), p w = σ.on _ v ∧ q w = σ.on _ (g.compLeft _ v)
  small (b : X.G) : (∀ i ≤ m * (Φ.γ * reach t), ok (b + i • e.step - g₀)) → rdim R ↥(Γ.deg b ⊓ p.ker) ≤ card (boundedMultiIndices t) ^ m * η
  lifting (P : Budget R Φ t) (b : X.G) : reach t ≤ P.M → ok (b + P.M • (Φ.γ + 2) • e.step + P.z 1 - g₀) → b - P.g 0 - g₀ ∈ e.cone → Lifting P m b η Γ (K.probe L) p

attribute [instance] Bridge.group Bridge.module

variable {K K' : Kernel X ε} {g₀ d : X.G} {g : (K.ι → Forms X R) →ₗ[R] K'.ι → Forms X R} {ok : X.G → Prop} {η : ℝ} {σ : Spread R L k j}

theorem Probe.Hom.shift {x : Probe (formed X R) R V} {y : Probe (formed X R) R W} {g} (h : x.Hom y g) : (x.shift d).Hom (y.shift d) g := ⟨h.1, h.2⟩

theorem Probe.move_shift (x : Probe (formed X R) R V) {ht τ} (h : Moves (N := N) ht τ) : ((x.shift d).move h).Hom ((x.move h).shift d) .id :=
  ⟨fun _ _ => rfl, fun m i t => (congrArg x.deg (add_right_comm ..)).le (m i t)⟩

theorem Spread.comp_on (T : Move Φ t) (v : L.N × boundedMultiIndices t → K.ι → Forms X R) :
    ((L.shear R T.τ).compLeft K.ι ∘ₗ (flipRows R _ _ K.ι).toLinearMap) ((K.probe L).mat (T.jets R) fun α => σ.on _ (v ⟨·, α⟩)) = (σ.comp T).on _ v :=
  funext₂ fun p i => congrFun (congrArg (translationEnd R T.τ) (funext fun β => show (K.probe L).mat _ _ β p i.1 = _ by simp [Probe.mat_apply, Move.jets]; rfl)) i.2

variable (K σ) in
theorem Spread.exists_iso (T : Move Φ t) : ∃ f, ((K.probe L).move T.moves').Iso (K.probe (L.comp T.moves)) f ∧
    ∀ v : L.N × boundedMultiIndices t → K.ι → Forms X R, f ((K.probe L).mat (T.jets R) fun α => σ.on _ (v ⟨·, α⟩)) = (σ.comp T).on _ v := ⟨_, K.iso_shear L T.moves T.moves' T.inv, comp_on T⟩

variable (K) in
theorem exists_iso_one (T : Move Φ t) : ∃ f, (K.plain.move T.moves').Iso (K.probe ((Layers.one X).comp T.moves)) f ∧
    ∀ v : Unit × boundedMultiIndices t → K.ι → Forms X R, f (K.plain.mat (T.jets R) (v ⟨(), ·⟩)) = ((Spread.one X R).comp T).on _ v := by
  obtain ⟨f, i, w⟩ := (Spread.one X R).exists_iso K T
  have o : K.plain.Iso (K.probe (.one X)) ((Spread.one X R).on K.ι ∘ₗ .pi fun _ => .id) := K.iso_one
  exact ⟨_, (o.move T.moves').comp i, fun v => by rw [LinearMap.comp_apply, o.mat, ← w]; rfl⟩

theorem Bridge.comp (B : Bridge Φ t K K' g₀ d g ok η σ m) (T : Move Φ t) : Nonempty (Bridge Φ t K K' g₀ d g ok η (σ.comp T) (m + 1)) := by
  choose f iso val using fun K : Kernel X ε => σ.exists_iso K T
  refine ⟨(B.left.move T.moves').comp (iso K).1, ((B.right.move T.moves').comp (Probe.move_shift ..)).comp (iso K').1.shift, fun v m => ?_, fun b h => ?_,
    fun P b x y z => ((B.lifting P b x y z).move T).iso (iso K)⟩
  · choose w mem p q using fun α => B.graph (v ⟨·, α⟩) fun i t => m (i, α) t
    replace p : B.p.compLeft _ w = _ := funext p
    replace q : B.q.compLeft _ w = _ := funext q
    refine ⟨B.Γ.mat (T.jets R) w, fun β _ => ?_, by rw [LinearMap.comp_apply, B.left.mat, p]; exact val K v,
      by rw [LinearMap.comp_apply, LinearMap.id_comp, B.right.mat, q]; exact val K' (g.compLeft _ v)⟩
    rw [Probe.mat_apply]; exact sum_mem fun α _ => B.Γ.mem ((congrArg (forms X R) (by dsimp only; module)).le (T.jets_mem α β)) (mem α)
  refine ((realModuleDim_mono (A := (B.Γ.move T.moves').deg b ⊓ (f K ∘ₗ B.p.compLeft _).ker)
    (B := .pi .univ fun α => B.Γ.deg (b + Φ.ht t α • e.step) ⊓ B.p.ker) fun _ m α t => ⟨m.1 α t, congrFun ((map_eq_zero_iff _ (iso K).inj).1 m.2) α⟩).trans_eq
    (rdim_submodule_pi_eq_sum _)).trans ((Finset.sum_le_card_nsmul _ _ _ fun α _ => B.small _ fun i l => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]; ring))
  simpa only [add_smul, add_assoc] using h (Φ.ht t α + i) (by linarith [Nat.mul_le_mul_left Φ.γ (show _ ≤ reach t from order_le α.2)])

def Bridge.mul (B : Bridge Φ t K K' g₀ d g ok η σ m) {f : X.A} {c : ℕ} (mem : f ∈ X.deg (c • e.step)) (reg) : Bridge Φ t K K' g₀ d g ok η (σ.mul mem reg) m := by
  refine ⟨B.left, B.right, fun v m => ?_, B.small, B.lifting⟩
  obtain ⟨w, m, p, q⟩ := B.graph v m
  refine ⟨_, B.Γ.mem (forms_tmul 1 (f := f) (by simpa [add_smul])) m, ?_, ?_⟩
  · rw [B.left.comm, p]; exact funext₂ fun a i => congrArg (σ.on _ v a i * · ⊗ₜ[Qbar] f) (map_one (odd ε))
  · rw [B.right.comm, q]; exact funext₂ fun a i => congrArg (σ.on _ (g.compLeft _ v) a i * · ⊗ₜ[Qbar] f) (map_one (odd ε))

def Probe.Generated (x : Probe (formed X R) R V) (a : X.G) : Prop :=
  ∀ b, b - a ∈ e.cone → ∀ P : Submodule R V, (∀ f ∈ X.deg (b - a), ∀ v ∈ x.deg a, x.act (op (1 ⊗ₜ f)) v ∈ P) → x.deg b ≤ P

theorem exists_combine (T : Move Φ t) {x : Probe (formed X R) R V} (h : x.Generated (g₀ - reach t • e.step)) (le : reach t ≤ m) (c : b - g₀ ∈ e.cone) (P : Submodule R _)
    (mem : ∀ f ∈ X.deg (b + m • (Φ.γ + 2) • e.step - g₀), ∀ v ∈ x.deg g₀, (x.move T.moves').act (op (1 ⊗ₜ f)) (Pi.single T.o v) ∈ P) :
    (x.move T.moves').deg b ≤ P.comap ((x.move T.moves').act (op (1 ⊗ₜ (Φ.F ^ m)))) := by
  obtain ⟨U, unit, -, deg⟩ := T.unit m
  have val (f α v β) : (x.move T.moves').act (op (1 ⊗ₜ f)) (Pi.single α v) β = x.act (op (1 ⊗ₜ T.θ f α β)) v := by
    rw [Probe.move_act, Probe.mat_apply, Fintype.sum_eq_single α] <;> simp +contextual
  refine iSup_map_single.ge.trans (iSup_le fun α => map_le_iff_le_comap.2 (h _ ?_ _ fun f hf v hv => ?_))
  · convert add_mem c (nsmul_mem (e.mem_cone.2 ⟨_, rfl⟩ : e.step ∈ e.cone) (Φ.ht t α + reach t)) using 1; dsimp only; module
  obtain ⟨c, hc, w⟩ := T.total le_rfl le (g := b - g₀ + reach t • e.step) (z := f • U α) fun β => X.O.smul_mem' hf (deg α β) (by dsimp only; module)
  convert P.sum_mem fun γ (_ : γ ∈ Finset.univ) => mem (c γ) (by convert hc γ using 2; module) _ (x.mem (forms_tmul 1 (by simpa using Φ.basic_mem (s := reach t) (order_le γ.2))) hv) using 0
  refine iff_of_eq (congrArg (· ∈ P) (funext fun β => (val ..).trans ?_))
  simp only [Finset.sum_apply, val, ← Module.End.mul_apply, ← map_mul x.act, ← op_mul, Algebra.TensorProduct.tmul_mul_tmul, ← LinearMap.sum_apply, ← map_sum x.act,
    ← Finset.op_sum, ← TensorProduct.tmul_sum, unit]
  congr 4
  simpa [algebraMap_eq_diagonal, mul_comm, mul_left_comm, mul_assoc] using (congrFun w β).symm

theorem nonempty_bridge (T : Move Φ t) {u} (lin : (K.marked u g₀).Linear (K'.marked u (g₀ + d)) g) (top : ∀ v, g v ∈ K'.plain.deg (g₀ + d))
    (gen : K.plain.Generated (g₀ - reach t • e.step))
    (peetre : ∀ b, ok b → rdim R ((rows _ (K.plain.deg g₀) ⊓ ((K.plain.move T.moves').combine b ∘ₗ (LinearMap.single R _ T.o).compLeft _).ker).map
      ((K'.plain.move T.moves').combine b ∘ₗ (LinearMap.single R (fun _ => _) T.o ∘ₗ g).compLeft _)) ≤ η) :
    Nonempty (Bridge Φ t K K' g₀ d g ok η ((Spread.one X R).comp T) 0) := by
  let x := K.plain.prod (K'.plain.shift d)
  let i := LinearMap.single R (fun _ => _) T.o ∘ₗ LinearMap.id.prod g
  have fst : x.Hom K.plain (.fst ..) := ⟨fun _ _ => rfl, And.left⟩
  have snd : x.Hom (K'.plain.shift d) (.snd ..) := ⟨fun _ _ => rfl, And.right⟩
  have val (f v β) : (x.move T.moves').act (op f) (i v) β = x.act (op (lifted R T.θ f T.o β)) (v, g v) := by
    rw [Probe.move_act, Probe.mat_apply, Fintype.sum_eq_single T.o] <;> simp +contextual [i]
  have stable (c) : ∀ v ∈ (K.plain.deg g₀).map i, (x.move T.moves').act (op (c ⊗ₜ 1)) v ∈ (K.plain.deg g₀).map i := by
    rintro _ ⟨v, m, rfl⟩
    refine ⟨_, (K.marked u g₀).act_top (op c) m, funext fun β => ?_⟩
    rw [val, lifted_tmul, map_one]
    obtain rfl | n := eq_or_ne T.o β
    exacts [by rw [one_apply_eq]; exact (Pi.single_eq_same ..).trans (Prod.ext rfl (lin ..)), by simp [i, n]]
  let Γ := Probe.generate stable g₀
  have inc : Γ.Hom (x.move T.moves') .id := ⟨fun _ _ => rfl, by
    rintro a _ ⟨v, m, rfl⟩
    rw [LinearMap.id_apply, Probe.combine_def, LinearMap.sum_apply]
    refine sum_mem fun l _ => Probe.mem _ (forms_tmul 1 (based_mem ..)) (map_le_iff_le_comap.2 (fun v m β _ => ?_) (m l trivial))
    obtain rfl | n := eq_or_ne T.o β
    exacts [by simpa [i, T.ht_o, -smul_eq_zero] using! And.intro m (top v), by simp [i, n]]⟩
  choose f iso on using fun K : Kernel X ε => exists_iso_one K T
  have comb {V} [AddCommGroup V] [Module R V] {y : Probe _ R V} {f} (h : x.Hom y f) (b v) : f.compLeft _ ((x.move T.moves').combine b (i.compLeft _ v)) =
      (y.move T.moves').combine b fun l => Pi.single T.o (f (v l, g (v l))) := by
    simp only [Probe.combine_def, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => ((h.move T.moves').comm ..).trans (congrArg _ (funext (Pi.apply_single (fun _ => f) (by simp) _ _)))
  have small (b) (h : ok (b - g₀)) : rdim R ↥(Γ.deg b ⊓ ((LinearMap.fst ..).compLeft _).ker) ≤ η := by
    rw [← realDim_map_eq₂ (A := Γ.deg b ⊓ ((LinearMap.fst ..).compLeft _).ker) (g := (LinearMap.snd ..).compLeft _)
      fun v m z => funext fun β => Prod.ext (congrFun m.2 β) (congrFun z β)]
    refine (realModuleDim_mono ?_).trans (peetre _ h)
    rintro _ ⟨_, ⟨⟨_, n, rfl⟩, z⟩, rfl⟩
    obtain ⟨v, m, rfl⟩ := (map_rows ..).ge n
    exact ⟨v, ⟨m, (comb fst ..).symm.trans z⟩, ((comb snd ..).trans (by rw [Probe.combine_def, Probe.combine_def, LinearMap.comp_apply]; rfl)).symm⟩
  refine ⟨(inc.comp (fst.move _)).comp (iso K).1, ((inc.comp (snd.move _)).comp (Probe.move_shift ..)).comp (iso K').1.shift, fun v m => ?_, fun b h => ?_,
    fun P b le h c => (lifting_zero (inc.comp (fst.move _)) (small _ h) fun k => exists_combine T gen le ?_ (Submodule.map ..) fun f hf v m => ?_).iso (iso K)⟩
  · refine ⟨x.mat (T.jets R) fun α => (v ((), α), g (v ((), α))), ?_, by rw [LinearMap.comp_apply, LinearMap.comp_id, fst.mat, ← on]; rfl,
      by rw [LinearMap.comp_apply, LinearMap.comp_id, LinearMap.id_comp, snd.mat, ← on]; rfl⟩
    convert Submodule.sum_mem (Γ.deg (g₀ + (0 + reach t) • e.step)) fun (α : boundedMultiIndices t) (_ : α ∈ Finset.univ) =>
      Probe.mem_combine stable (forms_tmul 1 (by simpa using Φ.basic_mem (s := reach t) (order_le α.2))) (mem_map_of_mem (m ((), α) trivial)) using 1
    exact funext fun β => by simp only [Finset.sum_apply, val, lifted_tmul, Probe.mat_apply]; rfl
  · rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 (iso K).inj), pow_zero, one_mul]
    exact small b (by simpa using h)
  · exact add_sub_right_comm (b - _) _ g₀ ▸ add_mem c (nsmul_mem (e.mem_cone.2 ⟨_, rfl⟩) k)
  exact ⟨_, Probe.mem_combine stable (forms_tmul 1 hf) (mem_map_of_mem m), ((fst.move T.moves').comm ..).trans
    (congrArg _ (funext (Pi.apply_single (fun _ => Prod.fst) (fun _ => rfl) T.o (v, g v))))⟩

end GaussianVarieties.Heart
