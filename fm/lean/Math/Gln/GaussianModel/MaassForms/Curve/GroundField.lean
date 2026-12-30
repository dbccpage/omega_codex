import Gln.GaussianModel.MaassForms.Curve.GroundField.GenericPoints
import Gln.GaussianModel.MaassForms.Curve.GroundField.Orbits
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.Specialisation

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]

def Frame.Over (T : Frame Ω G P) (F : SubField Ω) (x : P) : Prop := ∀ ψ : Profile G, F (T.K (ψ.about x))

def Frame.block (T : ι → Frame Ω G P) (ψ : ι → Profile G) (x : P) : Ω.Sub (ι × Unit) := pi fun i => (T i).K ((ψ i).about x)

namespace Frame.Over

variable {T : Frame Ω G P} {F : SubField Ω} {x : P} {E : Divisor G P} (o : T.Over F x)
include o

theorem K_zero : F (T.K 0) := by simpa using o 0
protected theorem K (h : ∀ y, E y ≠ 0 → T.Over F y) : F (T.K E) := GenericPoints.class_K F.toClass o.K_zero h
protected theorem smul (g : G) : T.Over F (g • x) := fun ψ => ψ.about_about g x ▸ o _
theorem of_orbit {y} (h : y ∈ MulAction.orbit G x) : T.Over F y := h.elim fun g e => e ▸ o.smul g
protected theorem move (g) : (T.move g).Over F x := fun ψ => F.perm_mem g (o ψ)
protected theorem translate (g) : (T.translate g).Over F x := fun ψ => by simpa [Divisor.translate_about] using o _
protected theorem sub (h : ∀ y, E y ≠ 0 → T.Over F y) : (T.sub E).Over F x := fun ψ => o.K fun y n => by
  by_cases z : E y = 0
  exacts [o.of_orbit (ψ.support_about x (by simpa [z] using n)), h y z]

end Frame.Over

theorem Frame.block_smul (T : ι → Frame Ω G P) (ψ : ι → Profile G) (g : G) (x : P) : block T ψ (g • x) = block T (fun i => (ψ i).about g) x := by
  simp only [block, Divisor.about_about]

namespace Curve

structure Ground (C : Curve Ω G P) where
  const : SubField Ω
  base : P
  rich : const.Rich
  wide (w : ℝ) : ∃ T ∈ C.frames, w ≤ T.width ∧ T.Over const base

variable {C : Curve Ω G P} {T T' : Frame Ω G P} {x y : P} {E E' : Divisor G P}

variable (C) in
@[simps] def ground [IsRich Ω] (x : P) : C.Ground := ⟨⊤, x, IsRich.out, fun w => (C.unbounded w).imp fun _ h => ⟨h.1, h.2, fun _ => trivial⟩⟩

namespace Ground

variable (F : C.Ground) {F' : C.Ground}

def frames : Set (Frame Ω G P) := {T ∈ C.frames | T.Over F.const F.base}

def Rational (y : P) : Prop := ∀ T ∈ F.frames, T.Over F.const y

def Div (E : Divisor G P) : Prop := ∀ y, E y ≠ 0 → F.Rational y

def adjoin (x : P) : SubField Ω := F.const ⊔ ⨆ T ∈ F.frames, ⨆ ψ : Profile G, .single (T.K (ψ.about x))

def Generic (x : P) : Prop := ∀ (ι : Type) [Finite ι] (T : ι → Frame Ω G P) (ψ X), (∀ i, T i ∈ F.frames) → F.const X →
  Tendsto (fun y => exc (Frame.block T ψ y) X) (far G P) (𝓝 (exc (Frame.block T ψ x) X))

@[simps] def enlarge (N : SubField Ω) (l : F.const ≤ N) (r : N.Rich) : C.Ground :=
  ⟨N, F.base, r, fun w => (F.wide w).imp fun _ h => ⟨h.1, h.2.1, fun ψ => l (h.2.2 ψ)⟩⟩

structure Le (F F' : C.Ground) : Prop where
  const : F.const ≤ F'.const
  frames : F.frames ⊆ F'.frames

theorem Le.refl : F.Le F := ⟨le_rfl, le_rfl⟩
theorem Le.trans {F F' F'' : C.Ground} (h : F.Le F') (h' : F'.Le F'') : F.Le F'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem le_enlarge (N l r) : F.Le (F.enlarge N l r) := ⟨l, fun _ h => ⟨h.1, fun ψ => l (h.2 ψ)⟩⟩

theorem exists_frame (w : ℝ) {R : Set Site} (c : R.Countable) : ∃ T ∈ F.frames, T.width = w ∧ Disjoint T.sites R := by
  obtain ⟨T, m, l, o⟩ := F.wide w
  obtain ⟨ψ, e⟩ := exists_profile_mass G (sub_nonneg.2 l)
  obtain ⟨g, d⟩ := Site.exists_disjoint T.countable c
  exact ⟨(T.sub (ψ.about F.base)).move g, ⟨C.move_mem (C.sub_mem m _) g, (o.sub fun _ h => o.of_orbit (ψ.support_about _ h)).move g⟩, by simp [e], d.symm⟩
theorem rational_base : F.Rational F.base := fun _ h => h.2
theorem const_le_adjoin (x) : F.const ≤ F.adjoin x := le_sup_left
theorem adjoin_le {N : SubField Ω} : F.adjoin x ≤ N ↔ F.const ≤ N ∧ ∀ T ∈ F.frames, T.Over N x := by
  simp [adjoin, Frame.Over]
@[simp] theorem adjoin_smul (g : G) (x : P) : F.adjoin (g • x) = F.adjoin x := eq_of_forall_ge_iff fun N => by
  simp only [adjoin_le]
  exact and_congr_right' (forall₂_congr fun T _ => ⟨fun o => by simpa using o.smul g⁻¹, fun o => o.smul g⟩)
theorem div_zero : F.Div 0 := fun _ h => absurd rfl h
theorem exists_div (E : Divisor G P) {m : ℝ} (h : 0 ≤ m) : ∃ A, F.Div A ∧ A.mass = m ∧ Disjoint A E := by
  obtain ⟨ψ, e, d⟩ := E.exists_disjoint F.base h
  exact ⟨_, fun _ h _ m => m.2.of_orbit (ψ.support_about _ h), by simpa, d⟩

variable {F}

theorem move_mem (m : T ∈ F.frames) (g) : T.move g ∈ F.frames := ⟨C.move_mem m.1 g, m.2.move g⟩
theorem translate_mem (m : T ∈ F.frames) (g) : T.translate g ∈ F.frames := ⟨C.translate_mem m.1 g, m.2.translate g⟩
theorem sub_mem (m : T ∈ F.frames) (h : F.Div E) : T.sub E ∈ F.frames := ⟨C.sub_mem m.1 E, m.2.sub fun y n => h y n T m⟩
theorem const_K (m : T ∈ F.frames) (h : F.Div E) : F.const (T.K E) := m.2.K fun y n => h y n T m
theorem const_K_zero (m : T ∈ F.frames) : F.const (T.K 0) := m.2.K_zero
theorem adjoin_K (m : T ∈ F.frames) (h : ∀ y, E y ≠ 0 → F.Rational y ∨ y ∈ MulAction.orbit G x) : F.adjoin x (T.K E) :=
  GenericPoints.class_K _ (F.const_le_adjoin x m.2.K_zero) fun y n =>
    (h y n).elim (fun r ψ => F.const_le_adjoin x (r T m ψ)) ((F.adjoin_le.1 le_rfl).2 T m).of_orbit
theorem Rational.smul (h : F.Rational y) (g : G) : F.Rational (g • y) := fun T m => (h T m).smul g
theorem Rational.div (h : F.Rational y) (ψ : Profile G) : F.Div (ψ.about y) := fun _ n T m => (h T m).of_orbit (ψ.support_about y n)
theorem Rational.adjoin_eq (h : F.Rational y) : F.adjoin y = F.const := (F.adjoin_le.2 ⟨le_rfl, h⟩).antisymm le_sup_left
theorem Div.mono (h : F.Div E') (l : E ≤ E') : F.Div E := fun y n => h y ((Divisor.apply_pos.2 n).trans_le (l y)).ne'
theorem Div.add (h : F.Div E) (h' : F.Div E') : F.Div (E + E') := fun y n => by
  by_cases z : E y = 0
  exacts [h' y (by simpa [z] using n), h y z]
theorem Div.smul (h : F.Div E) (c : ℝ) : F.Div (c • E) := fun y n => h y (right_ne_zero_of_mul n)
theorem Div.translate (h : F.Div E) (g : G) : F.Div (g • E) := fun y n => by simpa using (h _ n).smul g
theorem Generic.smul (h : F.Generic x) (g : G) : F.Generic (g • x) := fun ι _ T ψ X m c => by
  simpa [comp_def, ← Frame.block_smul] using (h ι T (fun i => (ψ i).about g) X m c).comp (tendsto_smul_far g⁻¹)
theorem Generic.anti (h : F'.Generic x) (l : F.Le F') : F.Generic x := fun ι _ T ψ X m c => h ι T ψ X (fun i => l.frames (m i)) (l.const c)

end Ground

theorem exists_tendsto_excess [Complete Ω] {T : ι → Frame Ω G P} (m : ∀ i, T i ∈ C.frames) (ψ X) :
    ∃ r, Tendsto (fun y => exc (Frame.block T ψ y) X) (far G P) (𝓝 r) := GenericPoints.exists_tendsto m ψ X

structure Var (C : Curve Ω G P) extends C.Ground where
  pt : P
  generic : toGround.Generic pt

namespace Var

variable (v : C.Var)

def field : SubField Ω := v.adjoin v.pt

theorem const_le : v.const ≤ v.field := v.const_le_adjoin _
theorem field_K (m : T ∈ v.frames) (ψ : Profile G) : v.field (T.K (ψ.about v.pt)) := (v.adjoin_le.1 le_rfl).2 T m ψ

theorem field_eq_adjoin : v.field = v.const.adjoin fun p : v.frames × Profile G => p.1.1.K (p.2.about v.pt) :=
  eq_of_forall_ge_iff fun N => by simp [field, Ground.adjoin_le, SubField.adjoin_le, Frame.Over]

theorem field_le {N : SubField Ω} : v.field ≤ N ↔ v.const ≤ N ∧ ∀ T ∈ v.frames, T.Over N v.pt := v.adjoin_le
theorem field_toClass : v.field.toClass = v.const.toClass.span fun p : v.frames × Profile G => p.1.1.K (p.2.about v.pt) := by
  rw [field_eq_adjoin, SubField.adjoin_toClass]
  exact Class.span_comp (A := fun p : v.frames × Profile G => p.1.1.K (p.2.about v.pt))
    (e := fun p : Equiv.Perm Site × v.frames × Profile G => (⟨_, Ground.move_mem p.2.1.2 p.1⟩, p.2.2))
    fun p => ⟨(1, p), Prod.ext (Subtype.ext (by apply Frame.ext <;> simp [funext_iff])) rfl⟩

variable [Complete Ω]

theorem field_le_overfield_const : v.field ≤ old v.const := v.field_le.2 ⟨le_baseConstantPart, fun T m ψ => exchangeable_of_dist_turn_perm_lt fun g ε e => by
  let U (b : Bool) := cond b (T.move g) T
  have u : ∀ b, U b ∈ v.frames := Bool.forall_bool.2 ⟨m, Ground.move_mem m g⟩
  obtain ⟨n, y, o, test⟩ := GenericPoints.exists_finite_points_bound_far (fun b => (u b).1) (fun _ => ψ) (ε := ε / 4) (by positivity) (Points.unbounded (G := G) v.base)
  obtain ⟨Θ, c, -, p, near⟩ := v.rich.exists_swap_family (fun j => le_baseConstantPart (m.2.of_orbit (o j) ψ)) g Set.countable_empty (by simp)
    (ε := ε / 4) (by positivity)
  let X : Ω.Sub (Bool × Unit) := Θ.comap (.pull (Sum.elim (false, ·) (true, ·)))
  have r (x) : exc (Frame.block U (fun _ => ψ) x) X =
      T.unit * max (T.width - ψ.mass) 0 + dist (turn Θ (T.K (ψ.about x))) (perm g (T.K (ψ.about x))) / 2 := by
    rw [excess_eq_rank_sub_rank_inf₂, Frame.block, GenericPoints.rk_pi_inf_graph p, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]
    simp [U, ← turnEmb_apply p, T.rk_K]; ring
  have := le_of_tendsto (v.generic Bool U (fun _ => ψ) X u (v.const.comap c))
    (test X (T.unit * max (T.width - ψ.mass) 0 + ε / 8) fun j => (r _).trans_le (by linarith [near j]))
  exact ⟨Θ, c, by linarith [r v.pt]⟩⟩

theorem rich_field : v.field.Rich := v.rich.hasPackingsAndSwaps_of_le_of_le v.const_le v.field_le_overfield_const

theorem not_const (m : T ∈ v.frames) {ψ : Profile G} (p : ψ ≠ 0) (l : ψ.mass < T.width) : ¬v.const (T.K (ψ.about v.pt)) := fun c => by
  have t := v.generic Unit (fun _ => T) (fun _ => ψ) (Frame.block (fun _ => T) (fun _ => ψ) v.pt) (fun _ => m) (v.const.toClass.pi fun _ => c)
  have q : 0 < T.unit * (T.width - ψ.mass - max (T.width - (ψ.mass + ψ.mass)) 0) :=
    mul_pos T.unit_pos (sub_pos.2 (max_lt (by linarith [Divisor.mass_pos.2 p]) (by linarith)))
  rw [excess_self₃] at t
  obtain ⟨y, a, d⟩ := ((t.eventually_lt_const q).and (ψ.eventually_disjoint (ψ.about v.pt))).exists
  have e (X Y : Ω.Sub Unit) : (pi fun _ : Unit => X) ⊓ (pi fun _ => Y) = pi fun _ => X ⊓ Y := by ext; simp [forall_and]
  simp [excess_eq_rank_sub_rank_inf₂, Frame.block, e, ← T.K_add d, T.rk_K, l.le, mul_sub] at a

theorem not_rational : ¬v.Rational v.pt := fun r => by
  obtain ⟨T, m, w, -⟩ := v.exists_frame 2 Set.countable_empty
  obtain ⟨ψ, e⟩ := exists_profile_mass G zero_le_one
  exact v.not_const m (Divisor.mass_pos.1 (by linarith)) (by linarith) (r T m ψ)

theorem disjoint_about (h : v.Div E) (ψ : Profile G) : Disjoint (ψ.about v.pt) E := Divisor.disjoint_def.2 fun y => by
  by_contra! n
  obtain ⟨g, rfl⟩ := ψ.support_about _ n.1
  exact v.not_rational (by simpa using (h _ n.2).smul g⁻¹)

theorem exists_emb (h : v.Generic y) : ∃ σ : PartialFieldEmb v.field Ω, (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → σ X = X) ∧
    ∀ T ∈ v.frames, ∀ ψ : Profile G, σ (T.K (ψ.about v.pt)) = T.K (ψ.about y) := by
  have s : SameType (.refl v.const) (fun p : v.frames × Profile G => p.1.1.K (p.2.about v.pt)) fun p => p.1.1.K (p.2.about y) :=
    .of_pi fun n p g X c => by
      have m (a) := Ground.move_mem (g a).1.2 (p a)
      have := tendsto_nhds_unique (h _ _ (fun a => (g a).2) X m c) (v.generic _ _ (fun a => (g a).2) X m c)
      simpa [excess_eq_rank_sub_rank_inf₂, Frame.block, Frame.rk_K] using this
  exact ⟨s.extend.restrict v.field_eq_adjoin.le, s.extend_const, fun T m ψ => s.extend_gen (⟨T, m⟩, ψ)⟩

end Var

end Curve

end Maass
