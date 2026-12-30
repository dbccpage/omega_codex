import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalAction
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.SmallRankInclusions

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  {ι : Type} [Finite ι] {S T : Set Site}

@[simp] theorem Prime.order_one : x.order 1 = 0 := x.order_eq (by simp)

theorem Prime.order_mul (g h) : x.order (g * h) = x.order g + x.order h := x.order_eq (by simp [_root_.zpow_add, Prime.zpow_order])

theorem Prime.order_of_mem {g} (h : g ∈ x.unif.K) : x.order g = 0 := x.order_eq (by simpa using Unif.det_of_mem h)

namespace Valuation
variable (η : Valuation 𝒞 x)

@[simp] theorem frob_zero (X : η.L.Sub ι) : η.frob 0 X = X := by simpa using (η.frob_add 0 0 X).symm

def conj (g : x.unif.group) : Hom (Data.lin η.L) (Data.lin η.L) := (η.frob_scales (-x.order g)).mod

theorem conj_mul (g h) (Y : η.L.Mod ι) : η.conj (g * h) Y = η.conj g (η.conj h Y) := by
  obtain ⟨R, rfl⟩ := exists_image Y
  simp only [conj, IsScalingEmbedding.mod_relImage, ← η.frob_add, Prime.order_mul, neg_add]

theorem conj_of_mem {g} (h : g ∈ x.unif.K) (Y : η.L.Mod ι) : η.conj g Y = Y := by
  obtain ⟨R, rfl⟩ := exists_image Y
  rw [conj, IsScalingEmbedding.mod_relImage, Prime.order_of_mem h]; simp

@[simp] theorem conj_one (Y : η.L.Mod ι) : η.conj 1 Y = Y := η.conj_of_mem (one_mem _) Y

@[simp] theorem conj_twist (g t) (Y : η.L.Mod ι) : η.conj g (twist t Y) = twist (x.unif.scale g * t) (η.conj g Y) := by
  rw [conj, IsScalingEmbedding.mod_twist, x.scale_eq]; simp [div_eq_inv_mul]

@[simp] theorem conj_sub (g) (N : K.Sub ι) : η.conj g (sub (η.old N)) = sub (η.old (σ (x.θ ^ (-x.order g)) N)) := by
  rw [conj, IsScalingEmbedding.mod_sub, η.frob_compat_base]

@[simp] theorem conj_lat (g) (N : K.Sub ι) : η.conj g (lat (η.old N)) = lat (η.old (σ (x.θ ^ (-x.order g)) N)) := by
  rw [conj, IsScalingEmbedding.mod_lat, η.frob_compat_base]

theorem _root_.SteinbergRankThree.Frobenius.Prime.act_const (g) (N : K.Sub ι) : 𝓕.act (x.pair g)⁻¹ (𝓕.const N) = 𝓕.const (σ (x.θ ^ (-x.order g)) N) := by
  rw [𝓕.act_const]; simp [x.val_pair]

structure Triple where
  N : K.Sub Unit
  A : 𝓕.Fn.Sub Unit
  Λ : η.L.Mod Unit
  good : 𝒞.Good (sys (𝓕.const N) A)
  comm : Λ ≋ lat (η.old N)

def Triple.setoid : Setoid η.Triple where
  r s t := ∃ g, perm g s.N = t.N ∧ perm g s.A = t.A ∧ move g s.Λ = t.Λ
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨g, a, b, c⟩ => ⟨g⁻¹, by simp [← a, ← b, ← c]⟩,
    fun ⟨g, a⟩ ⟨h, b⟩ => ⟨h * g, by simp only [perm_mul, move_mul, a, b, and_self]⟩⟩

def Metric : Type := Quotient (Triple.setoid η)

namespace Metric
variable {η} {X Y : η.Metric} {N N' : K.Sub Unit} {A A' : 𝓕.Fn.Sub Unit} {Λ Λ' : η.L.Mod Unit}

structure IsRepresentedBy₃ (X : η.Metric) (N : K.Sub Unit) (A : 𝓕.Fn.Sub Unit) (Λ : η.L.Mod Unit) : Prop where
  good : 𝒞.Good (sys (𝓕.const N) A)
  comm : Λ ≋ lat (η.old N)
  eq : Quotient.mk _ ⟨N, A, Λ, good, comm⟩ = X

theorem exists_is (X : η.Metric) : ∃ N A Λ, X.IsRepresentedBy₃ N A Λ := X.inductionOn fun t => ⟨_, _, _, t.good, t.comm, rfl⟩

theorem exists_of (good : 𝒞.Good (sys (𝓕.const N) A)) (comm : Λ ≋ lat (η.old N)) : ∃ X : η.Metric, X.IsRepresentedBy₃ N A Λ := ⟨_, good, comm, rfl⟩

theorem IsRepresentedBy₃.unique (h : X.IsRepresentedBy₃ N A Λ) (k : Y.IsRepresentedBy₃ N A Λ) : X = Y := h.eq.symm.trans k.eq

theorem IsRepresentedBy₃.exists_perm (h : X.IsRepresentedBy₃ N A Λ) (k : X.IsRepresentedBy₃ N' A' Λ') : ∃ g, perm g N = N' ∧ perm g A = A' ∧ move g Λ = Λ' := Quotient.exact (h.eq.trans k.eq.symm)

theorem IsRepresentedBy₃.copy (h : X.IsRepresentedBy₃ N A Λ) (g) : X.IsRepresentedBy₃ (perm g N) (perm g A) (move g Λ) :=
  ⟨by simpa using h.good, by simpa [-move_within_iff] using And.intro (h.comm.1.move g) (h.comm.2.move g), .trans (Quotient.sound ⟨g⁻¹, by simp⟩) h.eq⟩

theorem IsRepresentedBy₃.span_eq (h : X.IsRepresentedBy₃ N A Λ) : span Λ = η.old N := by simpa using Comm.span_eq h.comm

theorem exists_sites (N : K.Sub Unit) (A : 𝓕.Fn.Sub Unit) (Λ : η.L.Mod Unit) : ∃ S : Set Site, S.Countable ∧ On S N ∧ On S A ∧ Lies S Λ :=
  Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_lies Λ)))

theorem exists_off (X : η.Metric) (c : S.Countable) :
    ∃ (N A Λ : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ On T N ∧ On T A ∧ Lies T Λ ∧ X.IsRepresentedBy₃ N A Λ := by
  obtain ⟨N, A, Λ, h⟩ := X.exists_is
  obtain ⟨T, t, n, a, l⟩ := exists_sites N A Λ
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, _, _, _, t.image g, d, On.image n g, On.image a g, Lies.image l g, h.copy g⟩

theorem exists_pair (X Y : η.Metric) : ∃ (N A Λ N' A' Λ' : _) (S : Set Site), S.Countable ∧ On S N ∧ On S A ∧ Lies S Λ ∧ On Sᶜ N' ∧ On Sᶜ A' ∧ Lies Sᶜ Λ' ∧
    X.IsRepresentedBy₃ N A Λ ∧ Y.IsRepresentedBy₃ N' A' Λ' := by
  obtain ⟨N, A, Λ, S, s, -, n, a, l, h⟩ := X.exists_off Set.countable_empty
  obtain ⟨N', A', Λ', T, -, _, _, _, _, k⟩ := Y.exists_off s
  exact ⟨N, A, Λ, N', A', Λ', S, s, n, a, l, by sites, by sites, by sites, h, k⟩

theorem exists_mul (X Y : η.Metric) : ∃ V : η.Metric, ∀ S N A Λ N' A' Λ', X.IsRepresentedBy₃ N A Λ → Y.IsRepresentedBy₃ N' A' Λ' → On S N → On S A → Lies S Λ → On Sᶜ N' → On Sᶜ A' →
    Lies Sᶜ Λ' → V.IsRepresentedBy₃ (N ⊓ N') (A ⊔ A') (Λ * Λ') := by
  obtain ⟨M, B, Γ, T, t, -, m, b, c, x⟩ := X.exists_off Set.countable_empty
  obtain ⟨M', B', Γ', T', t', d, m', b', c', y⟩ := Y.exists_off t
  have := η.old.on m; have := η.old.on m'
  obtain ⟨V, v⟩ := exists_of (N := M ⊓ M') (A := B ⊔ B') (Λ := Γ * Γ')
    (by rw [Hom.map_inf, ← sys_mul_of_disjoint d (𝓕.const.on m) b (𝓕.const.on m') b']; exact 𝒞.good.mul_mem x.good y.good)
    (by rw [Hom.map_inf, ← lat_mul_lat]; exact ⟨x.comm.1.mul y.comm.1, x.comm.2.mul y.comm.2⟩)
  refine ⟨V, fun S N A Λ N' A' Λ' e e' n a l n' a' l' => ?_⟩
  obtain ⟨g, rfl, rfl, rfl⟩ := x.exists_perm e
  obtain ⟨h, rfl, rfl, rfl⟩ := y.exists_perm e'
  rw [on_perm] at n a n' a'; rw [lies_move] at l l'
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (S := T ∩ g ⁻¹' S) (T := T' ∩ h ⁻¹' Sᶜ) (t.mono Set.inter_subset_left) (t'.mono Set.inter_subset_left) g h
    (d.mono Set.inter_subset_left Set.inter_subset_left)
    ((disjoint_compl_right (a := S)).mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  convert v.copy u using 1
  · rw [Hom.map_inf, On.congr (On.inter m n) p, On.congr (On.inter m' n') q]
  · rw [Hom.map_sup, On.congr (On.inter b a) p, On.congr (On.inter b' a') q]
  · rw [move_mul_eq, Lies.congr (Lies.inter c l) p, Lies.congr (Lies.inter c' l') q]

@[irreducible] def mul (X Y : η.Metric) : η.Metric := (exists_mul X Y).choose

@[irreducible] def one : η.Metric := (exists_of (N := ⊤) (A := ⊥) (Λ := ball 0) (by simpa [Sys.one_def] using Functions.Classes.Good.one (𝒞 := 𝒞)) (by simp)).choose

instance instMul : Mul η.Metric := ⟨mul⟩

instance instOne : One η.Metric := ⟨one⟩

theorem IsRepresentedBy₃.one : (1 : η.Metric).IsRepresentedBy₃ ⊤ ⊥ (ball 0) := by
  show IsRepresentedBy₃ Metric.one _ _ _
  unfold Metric.one; exact Exists.choose_spec (p := fun X : η.Metric => X.IsRepresentedBy₃ ..) _

theorem IsRepresentedBy₃.mul (h : X.IsRepresentedBy₃ N A Λ) (k : Y.IsRepresentedBy₃ N' A' Λ') (S : Set Site) (n : On S N := by sites) (a : On S A := by sites) (l : Lies S Λ := by sites)
    (n' : On Sᶜ N' := by sites) (a' : On Sᶜ A' := by sites) (l' : Lies Sᶜ Λ' := by sites) : (X * Y).IsRepresentedBy₃ (N ⊓ N') (A ⊔ A') (Λ * Λ') := by
  show IsRepresentedBy₃ (Metric.mul X Y) _ _ _
  unfold Metric.mul; exact (exists_mul X Y).choose_spec S _ _ _ _ _ _ h k n a l n' a' l'

protected theorem mul_comm (X Y : η.Metric) : X * Y = Y * X := by
  obtain ⟨N, A, Λ, N', A', Λ', S, -, _, _, _, _, _, _, h, k⟩ := exists_pair X Y
  exact (h.mul k S).unique (by rw [inf_comm, sup_comm, mul_comm Λ]; exact k.mul h Sᶜ)

protected theorem mul_one (X : η.Metric) : X * 1 = X := by
  obtain ⟨N, A, Λ, S, -, -, _, _, _, h⟩ := X.exists_off Set.countable_empty
  exact (h.mul .one S).unique (by simpa)

instance : CommMonoid η.Metric where
  mul_comm := Metric.mul_comm
  mul_one := Metric.mul_one
  one_mul X := (Metric.mul_comm ..).trans X.mul_one
  mul_assoc X Y V := by
    obtain ⟨N, A, Λ, S, s, -, _, _, _, x⟩ := X.exists_off Set.countable_empty
    obtain ⟨N', A', Λ', T, t, _, _, _, _, y⟩ := Y.exists_off s
    obtain ⟨M, B, Γ, U, -, _, _, _, _, v⟩ := V.exists_off (s.union t)
    exact ((x.mul y S).mul v (S ∪ T)).unique (by rw [inf_assoc, sup_assoc, mul_assoc]; exact x.mul (y.mul v T) S)

theorem exists_smul (g : x.unif.group) (X : η.Metric) :
    ∃ Y : η.Metric, ∀ N A Λ, X.IsRepresentedBy₃ N A Λ → Y.IsRepresentedBy₃ (σ (x.θ ^ (-x.order g)) N) (𝓕.act (x.pair g)⁻¹ A) (η.conj g Λ) := by
  obtain ⟨N, A, Λ, h⟩ := X.exists_is
  obtain ⟨Y, y⟩ := exists_of (N := σ (x.θ ^ (-x.order g)) N) (A := 𝓕.act (x.pair g)⁻¹ A) (Λ := η.conj g Λ)
    (by rw [← Prime.act_const, ← push_sys]; exact h.good.move _) (by rw [← conj_lat]; simpa only [Comm, conj, IsScalingEmbedding.mod_within_iff] using h.comm)
  refine ⟨Y, fun _ _ _ k => ?_⟩
  obtain ⟨u, rfl, rfl, rfl⟩ := h.exists_perm k
  simpa only [SitedFieldEmbedding.map_perm, conj, IsScalingEmbedding.mod_move] using y.copy u

@[irreducible] def smul (g : x.unif.group) (X : η.Metric) : η.Metric := (exists_smul g X).choose

instance : SMul x.unif.group η.Metric := ⟨smul⟩

theorem IsRepresentedBy₃.smul (h : X.IsRepresentedBy₃ N A Λ) (g : x.unif.group) : (g • X).IsRepresentedBy₃ (σ (x.θ ^ (-x.order g)) N) (𝓕.act (x.pair g)⁻¹ A) (η.conj g Λ) := by
  show IsRepresentedBy₃ (Metric.smul g X) _ _ _
  unfold Metric.smul; exact (exists_smul g X).choose_spec _ _ _ h

theorem IsRepresentedBy₃.smul_of_mem (h : X.IsRepresentedBy₃ N A Λ) {g} (k : g ∈ x.unif.K) : (g • X).IsRepresentedBy₃ N (𝓕.act (x.pair g)⁻¹ A) Λ := by
  simpa [Prime.order_of_mem k, η.conj_of_mem k, Action.one_apply] using h.smul g

instance : MulDistribMulAction x.unif.group η.Metric where
  one_smul X := by
    obtain ⟨N, A, Λ, h⟩ := X.exists_is
    exact (h.smul_of_mem (one_mem _)).unique (by simpa [Action.one_apply])
  mul_smul g k X := by
    obtain ⟨N, A, Λ, h⟩ := X.exists_is
    refine (h.smul (g * k)).unique ?_
    rw [conj_mul, map_mul, mul_inv_rev, Prime.order_mul, neg_add_rev, _root_.zpow_add, Action.mul_apply, Action.mul_apply]
    exact (h.smul k).smul g
  smul_one g := (IsRepresentedBy₃.one.smul g).unique (by simpa [conj] using IsRepresentedBy₃.one)
  smul_mul g X Y := by
    obtain ⟨N, A, Λ, N', A', Λ', S, -, _, _, _, _, _, _, h, k⟩ := exists_pair X Y
    refine ((h.mul k S).smul g).unique ?_
    rw [Hom.map_inf, Hom.map_sup, conj, IsScalingEmbedding.mod_mul]
    apply IsRepresentedBy₃.mul (h.smul g) (k.smul g) S ?_ ?_ ?_ ?_ ?_ ?_ <;> simpa [conj]

theorem exists_base (X : η.Metric) : ∃ V : LocalActionSystems 𝒞 x, ∀ N A Λ, X.IsRepresentedBy₃ N A Λ → V.1 = sys (𝓕.const N) A := by
  obtain ⟨N, A, Λ, h⟩ := X.exists_is
  refine ⟨⟨_, h.good⟩, fun _ _ _ k => ?_⟩
  obtain ⟨u, rfl, rfl, rfl⟩ := h.exists_perm k
  simp

@[irreducible] def base : η.Metric →* LocalActionSystems 𝒞 x where
  toFun X := X.exists_base.choose
  map_one' := Subtype.ext (((exists_base 1).choose_spec _ _ _ .one).trans (by simp; rfl))
  map_mul' X Y := Subtype.ext <| by
    obtain ⟨N, A, Λ, N', A', Λ', S, -, n, a, _, n', a', _, h, k⟩ := exists_pair X Y
    show _ = X.exists_base.choose.1 * Y.exists_base.choose.1
    rw [X.exists_base.choose_spec _ _ _ h, Y.exists_base.choose_spec _ _ _ k, (X * Y).exists_base.choose_spec _ _ _ (h.mul k S),
      sys_mul (𝓕.const.on n) a (𝓕.const.on n') a', Hom.map_inf]

theorem IsRepresentedBy₃.base_eq (h : X.IsRepresentedBy₃ N A Λ) : (base X).1 = sys (𝓕.const N) A := by unfold base; exact X.exists_base.choose_spec _ _ _ h

@[simp] theorem base_smul (g : x.unif.group) (X : η.Metric) : base (g • X) = g • base X := Subtype.ext <| by
  obtain ⟨N, A, Λ, h⟩ := X.exists_is
  rw [(h.smul g).base_eq, LocalActionSystems.val_smul, h.base_eq, push_sys, Prime.act_const]

theorem exists_of_base (e : (base X).1 = sys (𝓕.const N) A) : ∃ Λ, X.IsRepresentedBy₃ N A Λ := by
  obtain ⟨N', A', Λ, h⟩ := X.exists_is
  obtain ⟨g, n, rfl⟩ := sys_eq_iff.1 (h.base_eq.symm.trans e)
  obtain rfl : perm g N' = N := by rwa [← SitedFieldEmbedding.map_perm, Emb.eq_iff] at n
  exact ⟨_, h.copy g⟩

theorem _root_.SteinbergRankThree.Functions.Classes.Good.exists_rep {V} (h : 𝒞.Good V) : ∃ N A, V = sys (𝓕.const N) A := by
  obtain ⟨N, -, e⟩ : 𝓕.const.range V.source := 𝒞.const_eq ▸ h.finite.over.source
  exact ⟨N, V.kernel, by rw [e, Sys.sys_source]⟩

variable (η) in
theorem exists_plain (V : LocalActionSystems 𝒞 x) : ∃ X : η.Metric, ∀ N A, V.1 = sys (𝓕.const N) A → X.IsRepresentedBy₃ N A (lat (η.old N)) := by
  obtain ⟨N, A, e⟩ := V.good.exists_rep
  obtain ⟨X, h⟩ := exists_of (η := η) (e ▸ V.good) (.refl _)
  refine ⟨X, fun N' A' e' => ?_⟩
  obtain ⟨Λ, k⟩ := exists_of_base (h.base_eq.trans (e.symm.trans e'))
  obtain ⟨u, rfl, rfl, rfl⟩ := h.exists_perm k
  simpa using k

end Metric

open Valuation.Metric in
@[irreducible] def plain : LocalActionSystems 𝒞 x →* η.Metric where
  toFun V := (exists_plain η V).choose
  map_one' := ((exists_plain η 1).choose_spec ⊤ ⊥ (by simp; rfl)).unique (by simpa using IsRepresentedBy₃.one)
  map_mul' V V' := by
    have k (V : LocalActionSystems 𝒞 x) := (exists_plain η V).choose_spec
    have b (V : LocalActionSystems 𝒞 x) : (base (exists_plain η V).choose).1 = V.1 := by obtain ⟨N, A, e⟩ := V.good.exists_rep; rw [(k V N A e).base_eq, ← e]
    obtain ⟨N, A, _, N', A', _, S, -, n, a, -, n', a', -, h, h'⟩ := exists_pair (exists_plain η V).choose (exists_plain η V').choose
    have e := (b V).symm.trans h.base_eq; have e' := (b V').symm.trans h'.base_eq
    have := η.old.on n; have := η.old.on n'
    refine (k (V * V') (N ⊓ N') (A ⊔ A') ?_).unique ?_
    · rw [Hom.map_inf, ← sys_mul (𝓕.const.on n) a (𝓕.const.on n') a', ← e, ← e']; rfl
    · rw [Hom.map_inf, ← lat_mul_lat]; exact (k V _ _ e).mul (k V' _ _ e') S

theorem is_plain {V : LocalActionSystems 𝒞 x} {N A} (e : V.1 = sys (𝓕.const N) A) : (η.plain V).IsRepresentedBy₃ N A (lat (η.old N)) := by
  unfold plain; exact (Metric.exists_plain η V).choose_spec N A e

@[simp] theorem base_plain (V : LocalActionSystems 𝒞 x) : Metric.base (η.plain V) = V := Subtype.ext <| by
  obtain ⟨N, A, e⟩ := V.good.exists_rep; rw [(η.is_plain e).base_eq, e]

@[simp] theorem plain_smul (g : x.unif.group) (V : LocalActionSystems 𝒞 x) : η.plain (g • V) = g • η.plain V := by
  obtain ⟨N, A, e⟩ := V.good.exists_rep
  refine (((η.is_plain e).smul g).unique ?_).symm
  rw [conj_lat]; exact η.is_plain (by rw [LocalActionSystems.val_smul, e, push_sys, Prime.act_const])

end Valuation
end
end SteinbergRankThree.Frobenius
