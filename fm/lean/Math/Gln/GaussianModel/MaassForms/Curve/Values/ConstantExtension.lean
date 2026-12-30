import Gln.GaussianModel.MaassForms.Curve.Values.RationalPointSets
import Gln.GaussianModel.MaassForms.Curve.Extension

noncomputable section

namespace Maass.Values

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Curve

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {D E : Divisor G P} {α ψ : Profile G} {A B S X Y : Ω.Sub ι} {w w' ε : ℝ} {x y : P}

theorem tendsto_far {Q : Type} [MulAction G Q] (i : P →[G] Q) (h : Injective i) : Tendsto i (far G P) (far G Q) := by
  rintro s ⟨K, F, c, f, l⟩
  refine ⟨K, i ⁻¹' F, c, f.preimage h.injOn, fun x m => ?_⟩
  obtain ⟨g, k, y, m, (e : g • y = i x)⟩ := l m
  exact ⟨g, k, g⁻¹ • x, by simpa [← e], smul_inv_smul g x⟩

variable (C) in
structure Big where
  Ω' : Lin
  [tensor : Tensor Ω']
  [complete : Complete Ω']
  [rich : IsRich Ω']
  P' : Type
  [action : MulAction G P']
  [points : Points G P']
  C' : Curve Ω' G P'
  e : C.Ext C'
  u : C'.Var
  const_eq : u.const = e.emb.range
  field {ι : Type} [Finite ι] (X : Ω'.Sub ι) : u.field X
  mem {T : Frame Ω G P} : T ∈ C.frames → e.frame T ∈ u.frames
  rational (y : P) : u.Rational (e.pt y)

attribute [instance] Big.tensor Big.complete Big.rich Big.action Big.points

variable (C) in
theorem exists_big [IsRich Ω] : Nonempty (Big C) := by
  obtain ⟨x⟩ := Points.nonempty G (P := P)
  obtain ⟨_, _, _, _, _, _, _, _, e, u, -, -, g, t, f, r⟩ := C.exists_var x
  exact ⟨⟨_, _, _, e, u, congrArg Ground.const g, fun _ => t ▸ trivial, fun m => f ▸ ⟨_, m, rfl⟩, r⟩⟩

namespace Big

variable (b : Big C)

theorem const (X : Ω.Sub ι) : b.u.const (b.e.emb X) := b.const_eq ▸ b.e.emb.range_self X

theorem tendsto : Tendsto b.e.pt (far G P) (far G b.P') := tendsto_far _ b.e.injective

theorem mark (m : T ∈ C.frames) (α : Profile G) (y) (X : Ω.Sub ι) :
    (b.e.frame T).mark (α.about (b.e.pt y)) (b.e.emb X) = b.e.emb (T.mark (α.about y) X) := by simp [Frame.mark, b.e.K_about m, b.e.K_zero m]

theorem le_pow (m : T ∈ C.frames) : b.e.emb S ≤ ((b.e.frame T).K 0).pow ι ↔ S ≤ (T.K 0).pow ι := by
  rw [b.e.K_zero m, ← b.e.emb.map_pow, b.e.emb.le_iff]

variable (v : C.Var)

theorem exists_emb : ∃ σ : PartialFieldEmb v.field b.Ω', (∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), v.const X → σ X = b.e.emb X) ∧
    ∀ p, σ (kernels v.toGround v.pt p) = (b.e.frame p.1).K (p.2.about b.u.pt) := by
  rw [Var.field, adjoin_eq]
  refine SameType.exists_emb (j := b.e.emb.toPartialFieldEmb v.const) fun I _ p g K c => tendsto_nhds_unique ?_ (tendsToType v.generic p g K c)
  refine ((tendsToType b.u.generic p (fun a => (⟨_, b.mem (g a).1.2.1⟩, (g a).2)) _ (b.const K)).comp b.tendsto).congr fun y => ?_
  rw [← b.e.emb.rk_eq]
  simp [blockOf, kernels, fun a => b.e.K_about (g a).1.2.1]

def σ : PartialFieldEmb v.field b.Ω' := (b.exists_emb v).choose

variable {v}

theorem σ_const (c : v.const X) : b.σ v X = b.e.emb X := (b.exists_emb v).choose_spec.1 X c

theorem σ_K (m : T ∈ v.frames) (ψ : Profile G) : b.σ v (T.K (ψ.about v.pt)) = (b.e.frame T).K (ψ.about b.u.pt) :=
  (b.exists_emb v).choose_spec.2 (⟨T, m⟩, ψ)

theorem dom (m : T ∈ v.frames) (a : v.dom T A) : b.u.dom (b.e.frame T) (b.σ v A) :=
  ⟨b.field _, b.e.sites_eq m.1 ▸ (b.σ v).toPPoint.on a.1 a.2⟩

variable (v) in
theorem exists_val (y : P) : ∃ p, IsVal v y p ∧ ∀ {ι : Type} [Finite ι] (A : Ω.Sub ι), val b.u (b.e.pt y) (b.σ v A) = b.e.emb (p A) := by
  have c ⦃ι : Type⦄ [Finite ι] (X : b.Ω'.Sub ι) : b.e.emb.range (val b.u (b.e.pt y) X) := b.const_eq ▸ const_val (b.rational y) (b.field X)
  let p := (b.e.emb.transfer (.id Ω)).toPPoint.comp ((val b.u (b.e.pt y)).comp (b.σ v).toPPoint fun _ _ _ _ => b.field _) fun _ _ _ _ => c _
  have e {ι : Type} [Finite ι] (A : Ω.Sub ι) : val b.u (b.e.pt y) (b.σ v A) = b.e.emb (p A) := by
    obtain ⟨X, e⟩ := b.e.emb.range_apply.1 (c (b.σ v A))
    change _ = b.e.emb (b.e.emb.transfer (.id Ω) (val b.u (b.e.pt y) (b.σ v A)))
    simp [← e]
  obtain ⟨f, g⟩ := isVal_rational (b.rational y)
  refine ⟨p, ⟨⟨v.const_le, fun c => b.e.emb.eq_iff.1 ?_⟩, fun T m ψ => b.e.emb.eq_iff.1 ?_⟩, e⟩
  · rw [← e, b.σ_const c, f.eq (b.const _)]
  · rw [← e, b.σ_K m, g _ (b.mem m.1), b.e.K_about m.1]

theorem val_of_counts (h : Counts v y) (a : v.field A) : val b.u (b.e.pt y) (b.σ v A) = b.e.emb (val v y A) := by
  obtain ⟨p, s, e⟩ := b.exists_val v y
  rw [e, h.unique s s.spec a]

theorem Γ_eq (m : T ∈ v.frames) (a : v.dom T A) : b.u.Γ (b.e.frame T) (b.σ v A) = b.e.emb (v.Γ T A) := by
  refine (eq_of_le_of_rk_le (b.u.le_Γ (b.const _) ((b.le_pow m.1).2 (v.Γ_le ..)) ((v.tendsto_jets_Γ m a).congr fun α => ?_)) ?_).symm
  · have c := Ground.const_K_zero m
    have := v.const_le c; have := v.field_K m α; have : v.field A := a.1
    rw [Frame.jets, Frame.mark, ← (b.σ v).exc_apply_apply (v.const_le (v.const_Γ ..)) (by in_class), b.σ_const (v.const_Γ ..)]
    simp (disch := in_class) [Frame.jets, Frame.mark, b.σ_K m, b.σ_const c, b.e.unit_eq m.1, b.e.K_zero m.1]
  obtain ⟨S, e⟩ := b.e.emb.range_apply.1 (b.const_eq ▸ b.u.const_Γ (b.e.frame T) (b.σ v A))
  rw [← e, b.e.emb.rk_eq, b.e.emb.rk_eq, v.rk_Γ m a, ← div_le_iff₀' T.unit_pos]
  refine le_of_forall_pos_le_add fun ε p => (div_le_iff₀' T.unit_pos).2 ?_
  obtain ⟨η, q, h⟩ := rk_le_of_follows v a.1 T.width p
  refine h T m rfl a.2 S ((b.le_pow m.1).1 (e ▸ b.u.Γ_le ..)) ((eventually_excess_mark_rational_le b.u (b.field (b.σ v A)) q).mono fun α h y r => ?_).frequently
  simpa only [← e, b.val_of_counts (counts_rational v r) a.1, b.mark m.1, b.e.emb.excess_hom_eq, b.e.unit_eq m.1]
    using h _ (b.mem m.1) (b.dom m a).2 _ (b.rational y)

theorem h0_eq (a : v.field A) : b.u.h0 (b.σ v A) = v.h0 A := funext fun w => by
  obtain ⟨T, m, rfl, o, -⟩ := exists_off v.toGround w A A
  have := b.u.rk_Γ (b.mem m.1) (b.dom m ⟨a, o⟩)
  rw [b.Γ_eq m ⟨a, o⟩, b.e.emb.rk_eq, v.rk_Γ m ⟨a, o⟩, b.e.unit_eq m.1, b.e.width_eq m.1] at this
  exact (mul_left_cancel₀ T.unit_pos.ne' this).symm

theorem div (E : Divisor G P) : b.u.Div (E.push b.e.pt b.e.injective) := fun _ h =>
  (not_not.1 (mt (E.push_apply_of_notMem _ _) h)).elim fun y e => e ▸ b.rational y

theorem Γ_sub (m : T ∈ v.frames) (a : v.dom T A) (E : Divisor G P) :
    b.u.Γ ((b.e.frame T).sub (E.push b.e.pt b.e.injective)) (b.σ v A) = b.e.emb (v.Γ T A ⊓ (T.K E).pow ι) := by
  simp [b.u.Γ_sub (b.mem m.1) (b.dom m a) (b.div E), b.Γ_eq m a, b.e.K_push m.1]

end Big

variable [IsRich Ω] (v : C.Var)

theorem isVal (y : P) : IsVal v y (val v y) := (exists_big C).elim fun b => (b.exists_val v y).elim fun _ h => h.1.spec

theorem rk_Γ_inf (m : T ∈ v.frames) (a : v.dom T A) (E : Divisor G P) : rk (v.Γ T A ⊓ (T.K E).pow ι) = T.unit * v.h0 A (T.width - E.mass) := by
  obtain ⟨b⟩ := exists_big C
  rw [← b.e.emb.rk_eq, ← b.Γ_sub m a, b.u.rk_Γ (Ground.sub_mem (b.mem m.1) (b.div E)) (b.dom m a)]
  simp [b.h0_eq a.1, b.e.unit_eq m.1, b.e.width_eq m.1]

theorem counts (y : P) : Counts v y := fun m a α => by rw [excess_eq_rank_sub_rank_inf₂, rk_Γ_inf v m a, v.rk_Γ m a, Divisor.mass_about, mul_sub]

variable {v} in
theorem IsVal.eq {p} (h : IsVal v y p) (a : v.field A) : p A = val v y A := Counts.unique (counts v y) h h.spec a

variable {v} in
theorem Big.val_eq (b : Big C) (a : v.field A) (y) : val b.u (b.e.pt y) (b.σ v A) = b.e.emb (val v y A) := b.val_of_counts (counts v y) a

theorem becomeGeneric : BecomeGeneric (far G P) (val v) := by
  refine TendsToType.becomeGeneric (A := kernels v.toGround v.pt) ?_ (fun y => (isVal v y).1.extends) (adjoin_eq ..)
  simp only [kernels, (isVal v _).2 _ (Subtype.prop _)]
  exact tendsToType v.generic

theorem tendsto_excess₂ (a : v.field A) (b : v.field B) : Tendsto (fun y => exc (val v y A) (val v y B)) (far G P) (𝓝 (exc A B)) :=
  (becomeGeneric v).tendsto_excess₂ (.self a) (.self b)

theorem tendsto_dist (a : v.field A) (b : v.field B) : Tendsto (fun y => dist (val v y A) (val v y B)) (far G P) (𝓝 (dist A B)) :=
  (becomeGeneric v).tendsto_dist (.self a) (.self b)

theorem tendsto_excess_mark (m : T ∈ v.frames) (a : v.dom T A) (c : v.const S) (α : Profile G) :
    Tendsto (fun y => exc S (T.mark (α.about y) (val v y A))) (far G P) (𝓝 (exc S (T.mark (α.about v.pt) A))) := by
  simpa only [(isVal v _).1.eq c, (isVal v _).mark m a] using tendsto_excess₂ v (v.const_le c) (field_mark v m a.1 α)

end Maass.Values
