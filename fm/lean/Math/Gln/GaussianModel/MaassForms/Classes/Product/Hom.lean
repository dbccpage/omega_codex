import Gln.GaussianModel.MaassForms.Classes.Product.Heights

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {ι ι' ι'' κ κ' μ : Type} [Finite μ]
  {A : Ω.Sub μ} {X Y : Sys Ω}

namespace Product
variable {V : Product Ω ι} {V' : Product Ω' ι'} {V'' : Product Ω'' ι''} {e : ι ↪ ι'} {e' : ι' ↪ ι''} {c : ι → ℝ} {c' : ι' → ℝ} {R : Set ι}

theorem IsSubproduct.fieldOn_eq {W : Product Ω ι'} (h : V.IsSubproduct W e) (l : W.const ≤ V.const) (i) : V.fieldOn {i} = V.const ⊔ W.fieldOn {e i} := by
  rw [V.fieldOn_singleton, (W.generic_const (h.axis i)).adjoin_eq l V.rich, W.adjoin_const (h.axis i)]

theorem IsSubproduct.fieldOn_le_of_le {W : Product Ω ι'} (h : V.IsSubproduct W e) (l : V.const ≤ W.const) (R) : V.fieldOn R ≤ W.fieldOn (e '' R) :=
  (h.fieldOn_le R).trans (sup_le (l.trans (W.const_le_fieldOn _)) le_rfl)

namespace Hom
variable (f : V.Hom V' e c)

theorem fieldOn (a : V.fieldOn R A) : V'.fieldOn (e '' R) (f.emb A) :=
  ((V.fieldOn_le_iff (F := f.emb.preimage _)).2 ⟨fun _ _ _ a => ⟨V.const_le a, V'.const_le_fieldOn _ (f.const a)⟩,
    fun i m _ _ _ a => ⟨V.fieldOn_le _ a, V'.fieldOn_mono (by simpa) (f.mem a)⟩⟩ a).2
theorem field (a : V.field A) : V'.field (f.emb A) := V'.fieldOn_le _ (f.fieldOn a)

theorem defect (i) (a : V.field A) (w) :
    c i * w * rk (f.emb A) - (V'.var (e i)).h0 (f.emb A) (c i * w) = c i * (w * rk A - (V.var i).h0 A w) := by rw [f.h0 i w a, f.emb.rk_eq a]; ring

theorem var_finiteHeight_emb_iff (i) (a : V.field A) : (V'.var (e i)).Subbundle₃ (f.emb A) ↔ (V.var i).Subbundle₃ A := by
  have s := mul_left_surjective₀ (f.pos i).ne'
  simp only [Curve.Var.subbundle_iff₂, var_field, a, f.field a, true_and]
  rw [s.exists]; refine exists_congr fun h => ?_
  rw [s.forall]; simp only [f.defect i a, mul_le_mul_iff_right₀ (f.pos i)]
theorem ht_eq (i) (a : V.field A) : V'.ht (e i) (f.emb A) = c i * V.ht i A := by
  rw [ht, ht, Curve.Var.ht, Curve.Var.ht, Real.mul_iSup_of_nonneg (f.pos i).le, ← (mul_left_surjective₀ (f.pos i).ne').iSup_comp]
  simp only [f.defect i a]
theorem ht_eq_zero {j} (h : j ∉ Set.range e) (a : V.field A) : V'.ht j (f.emb A) = 0 := V'.ht_eq_zero (f.fieldOn a) (by simpa using h)
theorem finiteHeight_emb_iff (a : V.field A) : V'.FiniteHeight₂ (f.emb A) ↔ V.FiniteHeight₂ A := by
  rw [V'.bdl_iff_forall_var_of_fieldOn (f.fieldOn a), V.finiteHeight_iff₂]; simp [a, f.var_finiteHeight_emb_iff]
theorem step_eq (i) (a : V.field A) (w) : (V'.var (e i)).step (f.emb A) (c i * w) = f.emb ((V.var i).step A w) := by
  have := (V.curve i).rich
  have a₁ := (V.var_field i).ge a
  have a₂ := (V'.var_field (e i)).ge (f.field a)
  have s := (V.var_field i).le ((V.var i).subbundle_step a₁ w).1
  refine eq_of_le_of_rk_le ((V'.var _).step_le_of_h0 a₂ ((V'.var_field _).ge (f.field s)) (f.emb.mono s a ((V.var i).step_le a₁ w)) ?_) ?_
  · rw [f.h0 i w a, f.h0 i w s, (V.var i).h0_step_of_le a₁ le_rfl]
  · refine (f.emb.rk_eq s).trans_le (Morphisms.rk_step_le _ a₁ fun t => le_of_mul_le_mul_left ?_ (f.pos i))
    have b := (V'.var (e i)).subbundle_step a₂ (c i * w)
    linarith [(V'.var _).h0_eq_step a₂ (c i * w), (V'.var _).le_ht b (c i * (w - t)), f.h0 i w a, f.h0 i (w - t) a,
      (V'.var _).h0_mono b.1 a₂ ((V'.var _).step_le a₂ _) (c i * (w - t))]
theorem const_iff [Finite ι] (a : V.field A) : V'.const (f.emb A) ↔ V.const A :=
  ⟨fun h => V.const_iff.2 ⟨(f.finiteHeight_emb_iff a).1 (V'.finiteHeight_of_const₂ h), fun i => by
    simpa [f.ht_eq i a, (f.pos i).ne'] using V'.ht_eq_zero (V'.const_le_fieldOn ∅ h) (Set.notMem_empty (e i))⟩, f.const⟩

theorem sys_sys {N A : Ω.Sub Unit} (n : V.field N) (a : V.field A) : f.sys (Maass.sys N A) = Maass.sys (f.emb N) (f.emb A) := Sys.map_sys _ n a

@[simp] theorem sys_one : f.sys 1 = 1 := by rw [Sys.one_def, f.sys_sys (Class.top _) (Class.bot _)]; simp [Sys.one_def]
theorem sys_mul (x : X.Over V.const V.field) (y : Y.Over V.const V.field) : f.sys (X * Y) = f.sys X * f.sys Y := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
  obtain ⟨x₁, x₂, -⟩ := Sys.over_sys.1 (x.mono V.const_le le_rfl)
  obtain ⟨y₁, y₂, -⟩ := Sys.over_sys.1 (y.mono V.const_le le_rfl)
  rw [Maass.sys_mul n a n' a', f.sys_sys x₁ x₂, f.sys_sys y₁ y₂, f.sys_sys (Class.inf _ x₁ y₁) (Class.sup _ x₂ y₂), f.emb.map_inf x₁ y₁, f.emb.map_sup x₂ y₂]
  let p := f.emb.toPPoint
  exact (Maass.sys_mul (p.on x₁ n) (p.on x₂ a) (p.on y₁ n') (p.on y₂ a')).symm
theorem sys_pow (x : X.Over V.const V.field) (n : ℕ) : f.sys (X ^ n) = f.sys X ^ n := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ, f.sys_mul (x.pow n) x, h, pow_succ]

theorem sys_prod {α : Type*} {s : Finset α} {X : α → Sys Ω} (x : ∀ a ∈ s, (X a).Over V.const V.field) :
    f.sys (∏ a ∈ s, X a) = ∏ a ∈ s, f.sys (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h => rw [Finset.forall_mem_cons] at x; rw [Finset.prod_cons, Finset.prod_cons, f.sys_mul x.1 (.prod x.2), h x.2]

theorem rank_sys (x : X.Over V.const V.field) : (f.sys X).rank = X.rank := (Sys.rank_sys ..).trans (f.emb.exc_apply_apply (V.const_le x.1) x.2)
theorem size_sys (x : X.Over V.const V.field) : (f.sys X).size = X.size := (Sys.size_sys ..).trans (f.emb.rk_eq (V.const_le x.1))
theorem overOn (x : X.Over V.const (V.fieldOn R)) : (f.sys X).Over V'.const (V'.fieldOn (e '' R)) :=
  Sys.over_sys.2 ⟨f.const x.1, f.fieldOn x.2, x.3.trans_eq (f.emb.exc_apply_apply (V.const_le x.1) (V.fieldOn_le _ x.2)).symm⟩
theorem over_sys (x : X.Over V.const V.field) : (f.sys X).Over V'.const V'.field := (f.overOn x).mono le_rfl (V'.fieldOn_le _)
theorem fixed_iff (x : X.Over V.const V.field) : V'.Fixed (f.sys X) ↔ V.Fixed X := by
  have o := Sys.over_sys.1 (f.over_sys x)
  have b := f.emb.map_inf (V.const_le x.1) x.2 ▸ f.finiteHeight_emb_iff (Class.inf _ (V.const_le x.1) x.2)
  exact V'.fixed_sys.trans ⟨fun h => ⟨x, b.1 h.2.2.2⟩, fun h => ⟨o.1, o.2.1, o.2.2, b.2 h.2⟩⟩
theorem fixed (x : V.Fixed X) : V'.Fixed (f.sys X) := (f.fixed_iff x.1).2 x
theorem degree_eq (i) (x : X.Over V.const V.field) : (V'.var (e i)).degree (f.sys X) = c i * (V.var i).degree X := by
  have n := V.const_le x.1
  simp only [Hom.sys, Sys.map, Curve.Var.degree_sys, PartialFieldEmb.toPPoint_apply, ← f.emb.map_inf n x.2, f.emb.exc_apply_apply n x.2]
  exact (congrArg (· / _) (f.ht_eq i (Class.inf _ n x.2))).trans (mul_div_assoc ..)

theorem degree_eq_zero {j} (h : j ∉ Set.range e) (x : X.Over V.const V.field) : (V'.var j).degree (f.sys X) = 0 :=
  V'.degree_of_notMem (f.overOn x) (by simpa using h)

@[simps] def copy (d : ι ↪ ι') (s : ι → ℝ) (hd : ∀ i, e i = d i) (hs : ∀ i, c i = s i) : V.Hom V' d s :=
  ⟨f.emb, fun i => hs i ▸ f.pos i, f.const, fun {_ _ _ i} a => hd i ▸ f.mem a, fun i w a => by rw [← hd, ← hs]; exact f.h0 i w a⟩

def comp (g : V'.Hom V'' e' c') (f : V.Hom V' e c) : V.Hom V'' (e.trans e') fun i => c' (e i) * c i where
  emb := g.emb.comp f.emb fun _ _ _ => f.field
  pos i := mul_pos (g.pos _) (f.pos i)
  const a := g.const (f.const a)
  mem a := g.mem (f.mem a)
  h0 i w a := by rw [mul_assoc, mul_assoc, ← f.h0 i w a]; exact g.h0 _ _ (f.field a)

@[simp] theorem comp_emb (g : V'.Hom V'' e' c') : (g.comp f).emb A = g.emb (f.emb A) := rfl

theorem comp_sys (g : V'.Hom V'' e' c') (x : X.Over V.const V.field) : (g.comp f).sys X = g.sys (f.sys X) :=
  (g.sys_sys (f.field (V.const_le x.1)) (f.field x.2)).symm

def part {U : Product Ω κ} {U' : Product Ω' κ'} {t : κ ↪ ι} {t' : κ' ↪ ι'} (h : U.IsSubproduct V t) (h' : U'.IsSubproduct V' t') (d : κ ↪ κ') (hd : ∀ a, t' (d a) = e (t a))
    (l : V.const ≤ U.const) (l' : V'.const ≤ U'.const) (m : ∀ ⦃μ : Type⦄ [Finite μ] ⦃A : Ω.Sub μ⦄, U.const A → U'.const (f.emb A)) :
    U.Hom U' d fun a => c (t a) :=
  ⟨f.emb.restrict h.field_le, fun _ => f.pos _, fun a => m a, fun {_ _ _ i} a => by
    refine (show U.fieldOn {i} ≤ f.emb.preimage (U'.fieldOn {d i}) from ?_) a |>.2
    rw [h.fieldOn_eq l, h'.fieldOn_eq l', hd]
    exact sup_le (fun _ _ _ a => ⟨h.field_le (U.const_le a), SubField.sup_left (m a)⟩) fun _ _ _ a => ⟨V.fieldOn_le _ a, SubField.sup_right (f.mem a)⟩,
  fun {_ _ A} i w a => by
    have : U.field ≤ f.emb.preimage U'.field := U.fieldOn_le_iff.2 <| (fun c => ⟨c, fun i _ => h.fieldOn_eq l i ▸ sup_le c fun _ _ _ a =>
      ⟨V.fieldOn_le _ a, U'.fieldOn_le _ ((h'.fieldOn_eq l' (d i)).ge (SubField.sup_right (hd i ▸ f.mem a)))⟩⟩)
        (show U.const ≤ f.emb.preimage U'.field from fun _ _ _ a => ⟨h.field_le (U.const_le a), U'.const_le (m a)⟩)
    rw [PartialFieldEmb.restrict_apply, ← h'.h0_eq _ (this a).2, ← h.h0_eq _ a, hd]; exact f.h0 _ w (h.field_le a)⟩

@[simp] theorem part_emb {U : Product Ω κ} {U' : Product Ω' κ'} {t t'} (h : U.IsSubproduct V t) (h' : U'.IsSubproduct V' t') (d hd l l' m) :
    (f.part h h' d hd l l' m).emb A = f.emb A := rfl

@[simp] theorem part_sys {U : Product Ω κ} {U' : Product Ω' κ'} {t t'} (h : U.IsSubproduct V t) (h' : U'.IsSubproduct V' t') (d hd l l' m) :
    (f.part h h' d hd l l' m).sys X = f.sys X := rfl

abbrev restrict (t : κ ↪ ι) (t' : κ' ↪ ι') (d : κ ↪ κ') (hd : ∀ a, t' (d a) = e (t a)) : (V.restrict t).Hom (V'.restrict t') d fun a => c (t a) :=
  f.part (V.restrict_le t) (V'.restrict_le t') d hd le_rfl le_rfl fun _ _ _ => f.const

end Hom

def IsSubproduct.hom {W : Product Ω ι'} (h : V.IsSubproduct W e) (l : V.const ≤ W.const) : V.Hom W e 1 :=
  ⟨.refl _, fun _ => one_pos, fun a => l a, fun a => by simpa using h.fieldOn_le_of_le l _ a, fun i w a => by simp [h.h0_eq i a]⟩

@[simp] theorem IsSubproduct.hom_emb {W : Product Ω ι'} (h : V.IsSubproduct W e) (l) : (h.hom l).emb A = A := rfl

@[simp] theorem IsSubproduct.hom_sys {W : Product Ω ι'} (h : V.IsSubproduct W e) (l) : (h.hom l).sys X = X := X.sys_source

abbrev restrictHom (V : Product Ω ι) (t : κ ↪ ι) : (V.restrict t).Hom V t 1 := (V.restrict_le t).hom le_rfl

abbrev Hom.id (V : Product Ω ι) : V.Hom V (.refl ι) 1 := (IsSubproduct.of_const (W := V) (e := .refl ι) (fun _ => rfl) le_rfl).hom le_rfl

end Product

abbrev Surface.In.hom {C C' : AnyCurve Ω} {S : Surface C C'} {V : Product Ω ι} {i j} (h : S.In V i j) : S.toProduct.Hom V h.idx 1 :=
  h.le.hom h.const_eq.le

end Maass
