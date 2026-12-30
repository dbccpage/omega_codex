import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Square
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Defs

noncomputable section
namespace FormsAsCovers.Blur.True.HodgeSquare
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology
open QuaternionForms hiding red ulim
open scoped Pointwise
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (S : HodgeSquare M)

abbrev x : M.X.F →ₒ S.F := emb M.X.F S.F
def tower : Tower (Op (ground 𝓖).k.lin) S.F late (Fin 2) (2 * frank n - 2) := S.isSquare.prod M.X.tower tendsto_id tendsto_id
abbrev polarised : Polarised (Op (ground 𝓖).k.lin) (Fin 2) (2 * frank n - 2) := { F := S.F, field := S.field, consts := S.consts, serves := S.serves, tower := S.tower }

def hom (g : 𝔾 × 𝔾) : S.F →ₒ S.F := (S.act g).choose
theorem hom_y (g s) : S.hom g (S.y s) = S.y (M.acts.hom g.1 s) := (S.act g).choose_spec.1 s
theorem hom_x (g s) : S.hom g (S.x s) = S.x (M.acts.hom g.2 s) := (S.act g).choose_spec.2 s
def flow (c : {c : ℚ // 0 < c}) : S.F →ₒ S.F := (S.root c).choose
theorem flow_y (c s) : S.flow c (S.y s) = S.y (M.root c s) := (S.root c).choose_spec.1 s
theorem flow_x (c s) : S.flow c (S.x s) = S.x (M.root c s) := (S.root c).choose_spec.2 s

instance acts : S.polarised.Acts (𝔾 × 𝔾) where
  hom := S.hom
  one s := DFunLike.congr_fun (S.ext (φ := S.hom 1) (ψ := .id _) (fun s => (S.hom_y ..).trans (congrArg _ (M.acts.one s))) fun s => (S.hom_x ..).trans (congrArg _ (M.acts.one s))) s
  mul g h s := DFunLike.congr_fun (S.ext (φ := S.hom (g * h)) (ψ := (S.hom g).comp (S.hom h)) (by simp [hom_y, M.acts.mul]) (by simp [hom_x, M.acts.mul])) s
  const g a := by change S.hom g (emb _ S.F a) = emb _ S.F a; rw [← S.isSquare.y_emb, hom_y, M.acts.const]
  above g h :=
    have auto (g) : IsAuto _ (M.acts.hom g) := ⟨⟨.id _, M.acts.const g⟩, (M.acts.hom g⁻¹).toRingHom, .id _, M.acts.const _, fun s =>
      (M.acts.mul ..).symm.trans (by rw [inv_mul_cancel, M.acts.one])⟩
    S.isSquare.above_map _ tendsto_id tendsto_id h (S.hom_y g) (S.hom_x g) (M.acts.above _ (auto _)) (M.acts.above _ (auto _))

theorem root_cancel (c : {c : ℚ // 0 < c}) (s) : M.root ⟨_, inv_pos.2 c.2⟩ (M.root c s) = s := DFunLike.congr_fun (M.cone.ext (φ := (M.root ⟨_, inv_pos.2 c.2⟩).comp (M.root c)) (ψ := .id _)
  (fun a => by rw [OpHom.comp_apply, M.root_emb, M.root_emb, flow_cancel (by simpa using c.2) (by simp [c.2.ne'])]; rfl)
  fun v => by rw [OpHom.comp_apply, M.root_x, M.root_x, inv_smul_smul₀ (inv_ne_zero c.2.ne')]; rfl) s
theorem flow_inv (c : {c : ℚ // 0 < c}) : (S.flow ⟨_, inv_pos.2 c.2⟩).comp (S.flow c) = .id _ := S.ext (by simp [flow_y, root_cancel]) (by simp [flow_x, root_cancel])

theorem flow_above (c) : ∃ h : IsAuto (Op (ground 𝓖).k.lin) (S.flow c), S.tower.Above (S.tower.map h c.2) := by
  have const (c) : ∃ ψ : Op (ground 𝓖).k.lin →+* Op (ground 𝓖).k.lin, ∀ a, S.flow c (emb _ S.F a) = emb _ S.F (ψ a) :=
    (M.root_above c).1.const.imp fun ψ e a => by rw [← S.isSquare.y_emb, flow_y, e, S.isSquare.y_emb]
  exact ⟨⟨const c, (S.flow ⟨_, inv_pos.2 c.2⟩).toRingHom, (const _).imp fun _ h => ⟨h, fun s => DFunLike.congr_fun (S.flow_inv c) s⟩⟩,
    S.isSquare.above_map _ tendsto_id tendsto_id _ (S.flow_y c) (S.flow_x c) (M.root_above c).2 (M.root_above c).2⟩

variable (M) in
def incl : SitedFieldEmbedding (Sht (matrices L) n) (lin M.X.F) := ((toOp M.X.F).comp (emb (Op (Sht (matrices L) n)) M.X.F)).toSitedFieldEmbedding
theorem incl_comp {ψ : M.X.F →ₒ M.X.F} {σ} (h : ∀ a : Op (Sht (matrices L) n), ψ (emb _ _ a) = emb _ _ (OpHom.ofFEmb σ a)) : (linEmb ψ).comp (incl M) = (incl M).comp σ :=
  OpHom.ofFEmb_bijective.1 (OpHom.ext fun a => by simp [OpHom.ofFEmb_comp, incl, linEmb, h])

abbrev pair : Diagonal.Pair L n := { F₁ := M.X.F, field₁ := M.X.field, emb := incl M, F := S.F, field := S.field, y := S.y, x := S.x }
theorem lifts_hom (g) : S.pair.Lifts (S.hom g) (Sht.act _ g.1.1) (Sht.act _ g.2.1) :=
  ⟨⟨M.acts.hom g.1, OpHom.ext (S.hom_y g), incl_comp (M.hom_emb _)⟩, M.acts.hom g.2, OpHom.ext (S.hom_x g), incl_comp (M.hom_emb _)⟩

theorem lifts_flow (c) : S.pair.Lifts (S.flow c) (Sht.flow _ n (-Real.log c.1)) (Sht.flow _ n (-Real.log c.1)) := by
  have e := incl_comp (M.root_emb c)
  rw [show -Real.log c.1 = Real.log (c.1⁻¹ : ℚ) by simp]
  exact ⟨⟨M.root c, OpHom.ext (S.flow_y c), e⟩, M.root c, OpHom.ext (S.flow_x c), e⟩

def ring : Subring S.F := .closure (.range S.y ∪ .range S.x)
theorem y_mem (s) : S.y s ∈ S.ring := Subring.subset_closure (.inl ⟨s, rfl⟩)
theorem x_mem (s) : S.x s ∈ S.ring := Subring.subset_closure (.inr ⟨s, rfl⟩)
theorem map_mem (f : S.F →+* S.F) (a : ∀ s, f (S.y s) ∈ S.ring) (b : ∀ s, f (S.x s) ∈ S.ring) {s} (m : s ∈ S.ring) : f s ∈ S.ring :=
  (Subring.closure_le (t := S.ring.comap f)).2 (Set.union_subset (Set.range_subset_iff.2 a) (Set.range_subset_iff.2 b)) m
theorem copy_mem (g : 𝔖) {s} : s ∈ S.ring → g • s ∈ S.ring :=
  S.map_mem (MulSemiringAction.toRingHom _ _ g) (fun s => by simpa using S.y_mem (g • s)) fun s => by simpa using S.x_mem (g • s)
theorem mem_poly {f} : f ∈ S.pair.poly ↔ ∃ s : ℕ → S.F, (∀ i, s i ∈ S.ring) ∧ UltraPower.mk late s = f := exists_congr fun _ => and_congr_left' Subring.mem_iInf

theorem poly_of_sample {f} : S.tower.IsSample f → f ∈ S.pair.poly := by
  rintro ⟨s, e, h⟩
  refine S.mem_poly.2 ⟨s, fun i => ?_, e⟩
  obtain ⟨t, j, g, m⟩ := h i
  refine inv_smul_smul g (s i) ▸ S.copy_mem g⁻¹ (Submodule.span_induction (p := fun s _ => s ∈ S.ring) (fun s m => ?_) (zero_mem _) (fun _ _ _ _ => add_mem)
    (fun a s _ m => mul_mem m (S.isSquare.y_emb a.unop ▸ S.y_mem _ : emb _ S.F a.unop ∈ S.ring)) m)
  obtain ⟨_, ⟨a, -, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩ := mem_tens.1 m
  rw [← map_ev, ← map_oddEmbedding]; exact mul_mem (S.y_mem _) (S.x_mem _)

def theta (M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A) (γ : ℕ → V) : AddChar ℝ M.X.Lim where
  toFun t := .mk late fun i => M.x (approx (fun _ : Unit => t) i () • γ i)
  map_zero_eq_one' := by simp [approx, ← Pi.one_def]
  map_add_eq_mul' _ _ := by rw [← map_mul]; simp only [approx, map_add, Pi.add_apply, add_smul, M.x.map_add_eq_mul]; rfl

def deg : ℝ × ℝ →+ Fin 2 → ℝ := .mk' (fun D => ![D.1, D.2]) (by simp)

variable [NeZero (2 * frank n - 2)] {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)
include mem in
theorem theta_mem {γ' : ℕ → V} (mem' : ∀ i, (γ' i).1 ∈ thetas n) {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : S.pair.fst (theta M γ a) * S.pair.snd (theta M γ' b) ∈ S.tower.𝒜 (deg (a, b)) ⊓ S.pair.poly.toAddSubgroup := by
  have one {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {t : ℝ} (p : 0 ≤ t) : ∀ᶠ i in late, M.x (approx (fun _ : Unit => t) i () • γ i) ∈ M.X.tower.scalars fun _ => approx (fun _ : Unit => t) i () :=
    (approx_nonneg (t := fun _ : Unit => t) fun _ => p).mono fun i z => (M.scalars (z ())).ge ⟨_, ⟨γ i, mem i, rfl⟩, rfl⟩
  simp only [theta, AddChar.coe_mk, UltraPower.map_mk]; rw [← map_mul]
  exact ⟨S.tower.scalar_mem (((one mem p).and (one mem' q)).mono fun i h => Set.mem_image2_of_mem h.1 h.2), S.mem_poly.2 ⟨_, fun _ => mul_mem (S.y_mem _) (S.x_mem _), rfl⟩⟩

theorem const_mem (c : UltraPower (Op (ground 𝓖).k.lin) late) : emb _ (UltraPower S.F late) c ∈ S.tower.𝒜 0 ⊓ S.pair.poly.toAddSubgroup := by
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
  exact ⟨S.tower.const_mem _, S.mem_poly.2 ⟨fun i => emb _ S.F (c i), fun i => Subring.subset_closure (.inl ⟨_, S.isSquare.y_emb (c i)⟩), (emb_mk _).symm⟩⟩

theorem exists_swap (g : 𝔖) (Z : Finset (UltraPower S.F late)) : ∃ c : (UltraPower (Op (ground 𝓖).k.lin) late)ˣ, ∀ z ∈ Z, emb _ _ c.1 * z = g • z * emb _ _ c.1 := by
  obtain ⟨f, l⟩ := Set.countable_iff_exists_subset_range.1 Z.countable_toSet
  obtain ⟨_, ⟨c, rfl⟩, -, e⟩ := Serves.out (K := UltraPower (Op (ground 𝓖).k.lin) late) g ∅ f Set.countable_empty nofun
  exact ⟨c, fun z m => let ⟨i, k⟩ := l m; k ▸ e i⟩

set_option maxHeartbeats 1600000 in
def square : Diagonal.Square L n where
  toPair := S.pair
  sec D := S.tower.𝒜 (deg D) ⊓ S.pair.poly.toAddSubgroup
  one_mem := by simpa only [map_one, map_zero] using S.const_mem 1
  mul_mem {D D' _ _} a b := ⟨map_add deg D D' ▸ S.tower.mul_mem a.1 b.1, S.pair.poly.mul_mem a.2 b.2⟩
  copy_mem g D s m := by
    obtain ⟨c, e⟩ := S.exists_swap g {s}
    refine ⟨?_, ?_⟩
    · have := S.tower.mul_mem (S.tower.mul_mem (S.tower.const_mem c) m.1) (S.tower.const_mem c⁻¹.1)
      rwa [e s (by simp), mul_assoc, map_mul_eq_one _ c.mul_inv, mul_one, zero_add, add_zero] at this
    obtain ⟨s, k, rfl⟩ := S.mem_poly.1 m.2
    exact S.mem_poly.2 ⟨g • s, fun i => S.copy_mem g (k i), (UltraPower.smul_mk ..).symm⟩
  lim_mem {D s} m := by
    choose z k e using fun i => S.mem_poly.1 (m i).2
    filter_upwards [S.tower.lim_mem (m · |>.1), Blur.Model.along_mk z] with j a b
    exact ⟨a, S.mem_poly.2 ⟨_, fun i => k (j i) i, b.symm.trans (congrArg _ (funext e))⟩⟩
  poly_mem := And.right
  root k := if h : k = 0 then .id _ else S.flow ⟨k, by positivity⟩
  lifts_root {k} z := by rw [dite_eq_right z]; exact S.lifts_flow ⟨k, by positivity⟩
  root_mem {k D s} z m := by
    rw [dite_eq_right z]
    have p : (0 : ℚ) < k := by positivity
    refine ⟨Set.mem_of_eq_of_mem (termwise_const (S.flow ⟨k, p⟩) s).symm (Tower.termwise_mem (fun _ => (S.flow_above ⟨k, p⟩).2) ?_), ?_⟩
    · rw [← map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_natCast, smul_inv_smul₀ (by positivity)]; exact m.1
    obtain ⟨s, k, rfl⟩ := S.mem_poly.1 m.2
    exact S.mem_poly.2 ⟨_, fun i => S.map_mem (S.flow _).toRingHom (fun _ => (congrArg (· ∈ S.ring) (S.flow_y ..)).mpr (S.y_mem _))
      (fun _ => (congrArg (· ∈ S.ring) (S.flow_x ..)).mpr (S.x_mem _)) (k i), (UltraPower.map_mk ..).symm⟩
  Θ := theta M γ
  Θ_scalar g _ := (isScalar_mk (.of_forall fun _ => M.scalar _)).2 g
  Θ_mem p := ⟨by simpa only [AddChar.map_zero_eq_one, map_one, mul_one] using S.theta_mem mem mem p le_rfl,
    by simpa only [AddChar.map_zero_eq_one, map_one, one_mul] using S.theta_mem mem mem le_rfl p⟩
  Λ := (Values (Op (ground 𝓖).k.lin))ᵐᵒᵖ
  G := Rk
  Amb := S.tower.AmbientFunctions
  Γ D := S.tower.Γ (deg D)
  smul_mem {D D' _ _} a m := map_add deg D D' ▸ a.1 _ _ m
  finite _ := Rk_ne_top (S.tower.fg_Γ _) _
  d := 2 * frank n - 2
  vol := S.tower.v
  vol_pos := S.tower.v_pos
  len_eq {a b} p q := (S.tower.Rk_Γ _).trans (by simp [Tower.len, deg, p.le, q.le, mul_pow])

end FormsAsCovers.Blur.True.HodgeSquare
