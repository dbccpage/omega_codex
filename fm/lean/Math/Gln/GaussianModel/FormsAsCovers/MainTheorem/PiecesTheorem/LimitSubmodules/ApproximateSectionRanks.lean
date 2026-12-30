import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.GenericLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.LimitStability

noncomputable section
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Yoneda (len mass len_comp len_congr len_piMap mass_map mass_mono Rk_finite curry)
open Products (power)

local notation "I" => ℕ × ℕ × ℕ

variable {P α β γ σ κ : Type} [Divisors P] [Fintype α] [Fintype β] [Fintype σ] [Fintype κ] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {w : ℝ}

local notation "𝐡" => Tests.Space.polar H

section
variable {K A B : Type} [OpField K] [AddCommGroup A] [Module Kᵐᵒᵖ A] [IsLat K A] [AddCommGroup B] [Module Kᵐᵒᵖ B] [IsLat K B] {Z : Submodule Kᵐᵒᵖ A}

theorem exists_ker_eq (h : Z.FG) : ∃ p : Module.End Kᵐᵒᵖ A, p.ker = Z := let ⟨_, c, _⟩ := (saturated_iff_fg.2 h).exists_isCompl; ⟨_, Submodule.ker_projection c⟩

theorem exists_range_eq (h : Z.FG) : ∃ p : Module.End Kᵐᵒᵖ A, p.range = Z := let ⟨_, c, _⟩ := (saturated_iff_fg.2 h).exists_isCompl; ⟨_, Submodule.range_projection c.symm⟩

theorem exists_quasi (u : A →ₗ[Kᵐᵒᵖ] B) : ∃ g : B →ₗ[Kᵐᵒᵖ] A, ∀ x, u (g (u x)) = u x := by
  obtain ⟨_, c, _⟩ := (saturated_iff_fg.2 (Submodule.fg_range u)).exists_isCompl
  obtain ⟨g, e⟩ := Module.projective_lifting_property u.rangeRestrict (Submodule.projectionOnto _ _ c.symm) u.surjective_rangeRestrict
  exact ⟨g, fun x => congrArg Subtype.val ((LinearMap.congr_fun e (u x)).trans (Submodule.projectionOnto_apply_left c.symm ⟨_, x, rfl⟩))⟩

end

variable (Y H) in
abbrev Wide := RamanujanBound.GrMod (Y.wide.deg H) (ModuleCat.{0} Y.flat.Cᵐᵒᵖ)

variable (V : Wide Y H) {W : Wide Y H}

def nearSectionMul (a b : Deg H) (s : Y.flat.Fn) : V.obj a →ₗ[Y.flat.Cᵐᵒᵖ] V.obj b := (V.act a b (Y.wide.of (b - a) s)).hom

theorem wideMul_wideMul_apply {a b c : Deg H} {s t} (m : s ∈ Y.wideSec ↑(b - a)) (n : t ∈ Y.wideSec ↑(c - b)) (v) : nearSectionMul V b c t (nearSectionMul V a b s v) = nearSectionMul V a c (t * s) v := 
  congr($(Tests.Filtration.act_of V m n) v)

@[simp] theorem wideMul_zero (a b) : nearSectionMul V a b 0 = 0 := by
  simp [nearSectionMul, show Y.wide.of (b - a) (0 : Y.flat.Fn) = 0 by simpa using Y.wide.of_add (g := b - a) (zero_mem _) (zero_mem _)]

def nearSectionBlockMap (Q : ∀ a, Module.End Y.flat.Cᵐᵒᵖ (V.obj a)) (a : α → Deg H) (b : β → Deg H) (x : β → α → Y.flat.Fn) : (∀ i, V.obj (a i)) →ₗ[Y.flat.Cᵐᵒᵖ] ∀ j, V.obj (b j) :=
  .pi fun j => Q _ ∘ₗ ∑ i, nearSectionMul V _ _ (x j i) ∘ₗ .proj i

omit [Fintype β] in
theorem nearSectionBlockMap_apply (Q) (a : α → Deg H) (b : β → Deg H) (x v j) : nearSectionBlockMap V Q a b x v j = Q _ (∑ i, nearSectionMul V _ _ (x j i) (v i)) := congrArg (Q _) (LinearMap.sum_apply ..)

def sectionBlockMap (p : ∀ a, Module.End Y.Cᵐᵒᵖ (M.obj a)) (a : α → Deg H) (b : β → Deg H) (s : β → α → Y.Ring) : (∀ i, M.obj (a i)) →ₗ[Y.Cᵐᵒᵖ] ∀ j, M.obj (b j) :=
  .pi fun j => p _ ∘ₗ ∑ i, (mul M _ _ (s j i)).hom ∘ₗ .proj i

variable (M) in
structure Lim where
  vec (a) : (I → M.obj a) →+ V.obj a
  onto (a) : Function.Surjective (vec a)
  act {a b : Deg H} {s : I → Y.Ring} : (∀ q, s q ∈ Y.all.sec ↑(b - a)) → Y.seq s ∈ Y.wideSec ↑(b - a) → ∀ v, nearSectionMul V a b (Y.seq s) (vec a v) = vec b fun q => mul M a b (s q) (v q)
  map {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} (u : I → (∀ i, M.obj (a i)) →ₗ[Y.Cᵐᵒᵖ] ∀ j, M.obj (b j)) :
    ∃ U : (∀ i, V.obj (a i)) →ₗ[Y.flat.Cᵐᵒᵖ] ∀ j, V.obj (b j), (∀ (v : I → ∀ i, M.obj (a i)) j, U (fun i => vec _ (v · i)) j = vec _ fun q => u q (v q) j) ∧ Tendsto (len <| u ·) tripleUltrafilter (𝓝 (len U))

variable {V}

namespace Lim
variable (A : Lim M V)

variable (κ) in
def pow : Lim (power M κ) (power V κ) where
  vec a := .mk' (fun v k => A.vec a (v · k)) fun _ _ => funext fun _ => (A.vec a).map_add ..
  onto a x := by choose v e using fun k => A.onto a (x k); exact ⟨fun q k => v k q, funext e⟩
  act m k v := funext fun i => A.act m k (v · i)
  map {α β} _ _ a b u := by
    let e {K ι : Type} [OpField K] (M : ι → ModuleCat.{0} Kᵐᵒᵖ) : (∀ p : ι × κ, M p.1) ≃ₗ[Kᵐᵒᵖ] ∀ i, κ → M i :=
      ⟨⟨⟨fun x i k => x (i, k), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x p => x p.1 p.2, fun _ => rfl, fun _ => rfl⟩
    obtain ⟨U, k, t⟩ := A.map (a := fun p : α × κ => a p.1) (b := fun p : β × κ => b p.1) fun q => (e (M.obj <| b ·)).symm.toLinearMap ∘ₗ u q ∘ₗ (e (M.obj <| a ·)).toLinearMap
    exact ⟨(e (V.obj <| b ·)).toLinearMap ∘ₗ U ∘ₗ (e (V.obj <| a ·)).symm.toLinearMap, fun v j => funext fun i => k (fun q p => v q p.1 p.2) (j, i),
      (t.congr fun q => len_congr (g := u q) (e (M.obj <| a ·)) (e (M.obj <| b ·)) fun _ => rfl).mono_right (congrArg 𝓝 (len_congr (e (V.obj <| a ·)) (e (V.obj <| b ·)) fun _ => rfl)).le⟩

def Sends {a b} (u : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b) (U : V.obj a →ₗ[Y.flat.Cᵐᵒᵖ] V.obj b) : Prop := ∀ v, U (A.vec a v) = A.vec b (u <| v ·)

theorem exists_sends {a b} (u : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b) : ∃ U, A.Sends u U :=
  let ⟨U, e, _⟩ := A.map (a := fun _ : Unit => a) (b := fun _ : Unit => b) fun _ => u.compLeft _; ⟨.proj () ∘ₗ U ∘ₗ .pi fun _ => .id, fun v => e (fun q _ => v q) ()⟩

variable {A} {p : ∀ a, Module.End Y.Cᵐᵒᵖ (M.obj a)} {Q : ∀ a, Module.End Y.flat.Cᵐᵒᵖ (V.obj a)} {a : α → Deg H} {b : β → Deg H} {x : β → α → Y.flat.Fn}

theorem tendsto_len (h : ∀ a, A.Sends (p a) (Q a)) {s : β → α → I → Y.Ring} (m : ∀ j i q, s j i q ∈ Y.all.sec ↑(b j - a i)) (k : ∀ j i, Y.seq (s j i) ∈ Y.wideSec ↑(b j - a i)) :
    Tendsto (fun q => len (sectionBlockMap p a b (s · · q))) tripleUltrafilter (𝓝 (len (nearSectionBlockMap V Q a b (Y.seq <| s · ·)))) := by
  obtain ⟨U, e, t⟩ := A.map fun q => sectionBlockMap p a b (s · · q)
  refine t.mono_right (congrArg (fun U => 𝓝 (Yoneda.len U)) (show U = nearSectionBlockMap V Q a b (Y.seq <| s · ·) from LinearMap.ext fun x => funext fun j => ?_)).le
  choose v eq using fun i => A.onto _ (x i)
  rw [← funext eq, e fun q i => v i q, nearSectionBlockMap_apply]
  simp only [A.act (m _ _) (k _ _)]; rw [← map_sum, h]; simp [sectionBlockMap]

variable [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y.flat.C (V.obj a)]

include A in
theorem tendsto_lower {Z : Type} [AddCommGroup Z] [Module Y.flat.Cᵐᵒᵖ Z] (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) {τ u} (t : τ ∈ Y.wideSec 0) (k : u ∈ Y.wideSec 0) (e : τ * u = 1)
    (f : (∀ i, V.obj (a i)) →ₗ[Y.flat.Cᵐᵒᵖ] Z) : Tendsto (fun θ : ℝ => len (f ∘ₗ .piMap fun i => nearSectionMul V (a i - θ • 𝐡) (a i) τ)) (𝓝[>] 0) (𝓝 (len f)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (Fintype.card α)
  choose δ pos loss using fun i => thick (a i) η q
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 (Ioc_mem_nhdsGT <| pos ·)] with θ (z : 0 < θ) l
  have le (i) : 0 ≤ (a i - (a i - θ • 𝐡)).1 := by rw [sub_sub_cancel]; exact smul_nonneg z.le big.nonneg
  have lim {c : α → Deg H} (u : ∀ i, M.obj (c i) →ₗ[Y.Cᵐᵒᵖ] M.obj (a i)) (U : ∀ i, V.obj (c i) →ₗ[Y.flat.Cᵐᵒᵖ] V.obj (a i)) (h : ∀ i, A.Sends (u i) (U i)) : len (.piMap U) = len (.piMap u) := by
    obtain ⟨T, e, t⟩ := A.map fun _ => .piMap u
    refine .trans (congrArg len (LinearMap.ext fun x => funext fun j => ?_)) (tendsto_nhds_unique t tendsto_const_nhds)
    choose v eq using fun i => A.onto _ (x i)
    rw [show x = _ from (funext eq).symm, e fun q i => v i q]; exact h j _
  have top := lim (fun _ => .id) (fun _ => .id) fun _ _ => rfl
  have one := lim (fun i => (mul M (a i - θ • 𝐡) (a i) 1).hom) (fun _ => nearSectionMul V _ _ (Y.seq 1)) fun i => A.act (fun _ => Y.all.one (le i)) (Y.seq.map_one.symm ▸ Y.wide.one (le i))
  have big : len (.piMap fun i => LinearMap.id (R := Y.Cᵐᵒᵖ) (M := M.obj (a i))) ≤ len (.piMap fun i => (mul M (a i - θ • 𝐡) (a i) 1).hom) + Fintype.card α * η := by
    rw [len_piMap, len_piMap, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => sub_le_iff_le_add'.1 ?_
    rw [len, LinearMap.range_id]
    exact (Yoneda.mass_sub le_top).trans_le ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans
      ((loss i).exists.choose_spec θ (l i) 1 (Y.all.one (smul_nonneg z.le big.nonneg)) (by simp [(pos i).le])))
  replace t (i) := wideSec_mono (le i) t
  have c := (len_comp (.piMap fun i => nearSectionMul V (a i - θ • 𝐡) (a i) τ) (.piMap fun i => nearSectionMul V (a i - θ • 𝐡) _ u)).1
  have r := len_comp f (.piMap fun i => nearSectionMul V (a i - θ • 𝐡) (a i) τ)
  rw [show LinearMap.piMap _ ∘ₗ _ = .piMap fun i => nearSectionMul V (a i - θ • 𝐡) (a i) (Y.seq 1) by
    exact LinearMap.ext fun v => funext fun i => (wideMul_wideMul_apply V (s := u) (by rwa [sub_self]) (t i) (v i)).trans (by rw [e, Y.seq.map_one]; rfl)] at c
  rw [len, LinearMap.range_eq_top.2 fun x => ⟨x, rfl⟩] at top
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith only [r.1, r.2.2, c, one, big, small, p, top]

include A in
theorem eventually_lower (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (m : ∀ j i, x j i ∈ Y.wideSec ↑(b j - a i)) {τ u} (t : τ ∈ Y.wideSec 0) (k : u ∈ Y.wideSec 0) (e : τ * u = 1) (Q) :
    Tendsto (fun θ : ℝ => len (nearSectionBlockMap V Q (a · - θ • 𝐡) b (x · · * τ))) (𝓝[>] 0) (𝓝 (len (nearSectionBlockMap V Q a b x))) :=
  (A.tendsto_lower big thick t k e _).congr' <| eventually_mem_nhdsWithin.mono fun θ z => congrArg len <| LinearMap.ext fun v => funext fun j => by
    replace t (i) : τ ∈ Y.wideSec ↑(a i - (a i - θ • 𝐡)) := wideSec_mono (by rw [sub_sub_cancel]; exact smul_nonneg (le_of_lt z) big.nonneg) t
    simp only [LinearMap.comp_apply, nearSectionBlockMap_apply, ← wideMul_wideMul_apply V (t _) (m _ _)]; rfl

theorem exists_exact (big : X.IsBig H) {D s} (fat : Y.NearSection₂ H D s) {θ : ℝ} (z : 0 < θ) : ∃ c : I → Y.Ring, (∀ q, c q ∈ Y.all.sec (D + θ • H.1)) ∧ Y.seq s = Y.seq c :=
  let ⟨δ, m⟩ := fat.exists
  ⟨fun q => if δ.1 q ≤ θ then s q else 0, fun q => by beta_reduce; split; exacts [Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right ‹_› big.nonneg)) (m q), zero_mem _],
    mk₃_eq_iff.2 (tendsto_const_nhds.congr' ((δ.2.2.eventually_le_const z).mono fun _ l => by simp [l]))⟩

theorem commutes (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) {e a b a' b' : Deg H} (u : Products.Shifted M e) (i : a + e = a') (j : b + e = b') {U U'}
    (h : A.Sends (u.app a a') U) (k : A.Sends (u.app b b') U') {s} (m : s ∈ Y.wideSec ↑(b - a)) (v) : U' (nearSectionMul V a b s v) = nearSectionMul V a' b' s (U v) := by
  obtain ⟨τ, den, β, fat, eq⟩ := exists_den big m
  obtain ⟨_, inv, one⟩ := den.exists_inv big
  have zero := den.fat.mem big .zero
  let f := (U' ∘ₗ nearSectionMul V a b s - nearSectionMul V a' b' s ∘ₗ U) ∘ₗ .proj (φ := fun _ : Unit => V.obj a) ()
  have null := tendsto_nhds_unique_of_eventuallyEq (A.tendsto_lower big thick zero inv one f) (tendsto_const_nhds (x := 0)) <| eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => by
    obtain ⟨T, t⟩ := A.exists_sends (u.app (a - θ • 𝐡) (a' - θ • 𝐡))
    have low {a b : Deg H} {s} (m : s ∈ Y.wideSec ↑(b - a)) : s ∈ Y.wideSec ↑(b - (a - θ • 𝐡)) := wideSec_mono (by rw [← sub_add]; exact le_add_of_nonneg_right (smul_nonneg z.le big.nonneg)) m
    have key {b b' : Deg H} {U β} (j : b + e = b') (k : A.Sends (u.app b b') U) (fat : Y.NearSection₂ H ↑(b - a) β) (m : Y.seq β ∈ Y.wideSec ↑(b - a)) (v) :
        U (nearSectionMul V (a - θ • 𝐡) b (Y.seq β) v) = nearSectionMul V _ b' (Y.seq β) (T v) := by
      obtain ⟨⟨c, mem, same⟩, v, rfl⟩ := And.intro (exists_exact big fat z) (A.onto _ v)
      have deg : b' - a' = b - a := by rw [← i, ← j, add_sub_add_right_eq_sub]
      rw [same] at m ⊢
      rw [t, A.act (by rw [← sub_add]; exact mem) (low m), A.act (by rw [← sub_add, deg]; exact mem) (low (deg ▸ m)), k]
      exact congrArg _ (funext fun q => by rw [mul, mul, ← sub_add, ← sub_add, deg]; exact u.comm (by rw [sub_add_eq_add_sub, i]) j _ _)
    have τ0 (a : Deg H) : Y.seq τ ∈ Y.wideSec ↑(a - a) := by rwa [sub_self]
    beta_reduce
    rw [show f ∘ₗ _ = 0 from LinearMap.ext fun v => sub_eq_zero.2 <| show U' (nearSectionMul V a b s (nearSectionMul V _ _ _ (v ()))) = nearSectionMul V a' b' s (U (nearSectionMul V _ _ _ (v ()))) by
      rw [key i h (by rw [sub_self]; exact den.fat) (τ0 _), wideMul_wideMul_apply V (low (τ0 _)) m, wideMul_wideMul_apply V (low (τ0 _)) (by rwa [← i, ← j, add_sub_add_right_eq_sub]), eq,
        key j k fat (eq ▸ den.mul_mem big m)]]
    simp [len]
  exact sub_eq_zero.1 (QuaternionForms.saturated_bot (((ENNReal.toReal_eq_zero_iff _).1 null).resolve_right (Rk_finite _ _)) (LinearMap.mem_range_self f fun _ => v))

theorem len_eq [∀ a, IsLat Y.C (N.obj a)] [∀ a, IsLat Y.flat.C (W.obj a)] (big : X.IsBig H) {B : Lim N W} {r : ∀ a, Module.End Y.Cᵐᵒᵖ (N.obj a)} {R : ∀ a, Module.End Y.flat.Cᵐᵒᵖ (W.obj a)}
    (h : ∀ a, A.Sends (p a) (Q a)) (k : ∀ a, B.Sends (r a) (R a)) (t : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (u : AreUniformlyThick tripleUltrafilter.1 fun _ => N)
    (e : ∀ (a : α → Deg H) s, len (sectionBlockMap r a b s) = w * len (sectionBlockMap p a b s)) (m : ∀ j i, x j i ∈ Y.wideSec ↑(b j - a i)) : len (nearSectionBlockMap W R a b x) = w * len (nearSectionBlockMap V Q a b x) := by
  classical
  obtain ⟨τ, den, all⟩ := exists_dens big fun p : β × α => m p.1 p.2
  obtain ⟨_, inv, one⟩ := den.exists_inv big
  have zero := den.fat.mem big .zero
  choose s fat eq using all
  refine tendsto_nhds_unique_of_eventuallyEq (B.eventually_lower big u m zero inv one R) ((A.eventually_lower big t m zero inv one Q).const_mul w)
    (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => ?_)
  have le (j i) {δ : ℝ} (l : δ ≤ θ) : (b j - a i).1 + δ • H.1 ≤ (b j - (a i - θ • 𝐡)).1 := by rw [← sub_add]; exact add_le_add le_rfl (smul_le_smul_of_nonneg_right l big.nonneg)
  have this (j i) : ∃ c : I → Y.Ring, (∀ q, c q ∈ Y.all.sec ↑(b j - (a i - θ • 𝐡))) ∧ x j i * Y.seq τ = Y.seq c := by
    obtain ⟨δ, m⟩ := (fat (j, i)).exists
    exact ⟨fun q => if δ.1 q ≤ θ then s (j, i) q else 0, fun q => by beta_reduce; split; exacts [Y.sec_le (le j i ‹_›) (m q), zero_mem _],
      (eq (j, i)).trans (mk₃_eq_iff.2 (tendsto_const_nhds.congr' ((δ.2.2.eventually_le_const z).mono fun _ l => by simp [l])))⟩
  choose c mem same using this
  have wide (j i) : Y.seq (c j i) ∈ Y.wideSec ↑(b j - (a i - θ • 𝐡)) := same j i ▸ wideSec_mono (by simpa using le j i z.le) (den.mul_mem big (m j i))
  simp only [same]
  exact tendsto_nhds_unique (tendsto_len k mem wide) (((tendsto_len h mem wide).const_mul w).congr fun _ => (e ..).symm)

variable (A) in
def Fills {a} (Z : Submodule Y.Cᵐᵒᵖ (M.obj a)) (Z' : Submodule Y.flat.Cᵐᵒᵖ (V.obj a)) : Prop := Z.FG ∧ ∀ x, x ∈ Z' ↔ ∃ v, (∀ q, v q ∈ Z) ∧ A.vec a v = x

omit [∀ a, IsLat Y.flat.C (V.obj a)]
variable {a b : Deg H} {u : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b} {U : V.obj a →ₗ[Y.flat.Cᵐᵒᵖ] V.obj b}

theorem Sends.map (h : A.Sends u U) {Z Z'} (k : A.Fills Z Z') : A.Fills (Z.map u) (Z'.map U) := ⟨k.1.map _, fun x =>
  ⟨by rintro ⟨_, n, rfl⟩; obtain ⟨v, m, rfl⟩ := (k.2 _).1 n; exact ⟨_, (⟨_, m ·, rfl⟩), (h v).symm⟩,
    by rintro ⟨_, m, rfl⟩; choose v m e using m; exact ⟨_, (k.2 _).2 ⟨v, m, rfl⟩, (h v).trans (congrArg _ (funext e))⟩⟩⟩

theorem Sends.ker (h : A.Sends u U) : A.Fills u.ker U.ker := ⟨Saturated.fg (QuaternionForms.saturated_bot.comap u), fun x => ⟨fun z => by
  obtain ⟨g, e⟩ := exists_quasi u
  obtain ⟨⟨G, k⟩, v, rfl⟩ := And.intro (A.exists_sends g) (A.onto a x)
  exact ⟨v - (g <| u <| v ·), fun q => by simp [e], by rw [map_sub, ← k, ← h, z, map_zero, sub_zero]⟩,
  by rintro ⟨v, m, rfl⟩; exact (h v).trans ((congrArg _ (funext m)).trans (map_zero _))⟩⟩

theorem Fills.exists_ker {Z Z'} (k : A.Fills (a := a) Z Z') : ∃ (p : Module.End _ _) (Q : _), A.Sends p Q ∧ LinearMap.ker p = Z ∧ Q.ker = Z' := by
  obtain ⟨p, rfl⟩ := exists_ker_eq k.1
  obtain ⟨Q, h⟩ := A.exists_sends p
  exact ⟨p, Q, h, rfl, SetLike.ext fun x => (h.ker.2 x).trans (k.2 x).symm⟩

theorem Sends.comap (h : A.Sends u U) {Z Z'} (k : A.Fills Z Z') : A.Fills (Z.comap u) (Z'.comap U) := by
  obtain ⟨p, Q, s, rfl, rfl⟩ := k.exists_ker
  exact Sends.ker (u := p ∘ₗ u) (U := Q ∘ₗ U) fun v => (congrArg Q (h v)).trans (s _)

theorem fills_top : A.Fills (a := a) ⊤ ⊤ := ⟨Module.Finite.fg_top, fun x => by simpa using A.onto a x⟩

theorem fills_bot : A.Fills (a := a) ⊥ ⊥ := Sends.ker (u := .id) (U := .id) fun _ => rfl

theorem Fills.sup {Z Z' T T'} (h : A.Fills (a := a) Z Z') (k : A.Fills T T') : A.Fills (Z ⊔ T) (Z' ⊔ T') := ⟨h.1.sup k.1, fun x => by
  simp only [Submodule.mem_sup, h.2, k.2]
  exact ⟨by rintro ⟨_, ⟨v, m, rfl⟩, _, ⟨w, n, rfl⟩, rfl⟩; exact ⟨v + w, fun q => ⟨_, m q, _, n q, rfl⟩, map_add ..⟩,
    by rintro ⟨_, m, rfl⟩; choose v m w n e using m; exact ⟨_, ⟨v, m, rfl⟩, _, ⟨w, n, rfl⟩, (map_add ..).symm.trans (congrArg _ (funext e))⟩⟩⟩

theorem Fills.inf {Z Z' T T'} (h : A.Fills (a := a) Z Z') (k : A.Fills T T') : A.Fills (Z ⊓ T) (Z' ⊓ T') := by
  obtain ⟨p, rfl⟩ := exists_range_eq h.1
  obtain ⟨Q, s⟩ := A.exists_sends p
  obtain rfl : Z' = Q.range := SetLike.ext fun x => (h.2 x).trans (by simpa only [Submodule.map_top] using ((s.map fills_top).2 x).symm)
  simpa only [Submodule.map_comap_eq] using s.map (s.comap k)

end FormsAsCovers.Summit.Prime.Ends.Lim
