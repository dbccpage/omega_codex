import Gln.GaussianModel.Varieties.Fibre.LargePlace.Stages
import Gln.GaussianModel.Varieties.Fibre.Value.IntersectionNumbers
import Gln.GaussianModel.Varieties.Contraction.IntegralKernel

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent Contract MulOpposite
open scoped CategoryTheory
open Jets (rlen kos)
open Fintype (card)

variable {A Λ R I : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Ring Λ] [Algebra Qbar Λ] [Norm Λ] [Neumann Λ] {S : Blocks} {X : Variety A}
  [e : Embedded X S] [Jets.Base X] (T : Probe R X) {φ : R → Λ}

section
variable {w : I → Type} [∀ i, Fintype (w i)] [∀ i, DecidableEq (w i)] {θ : Action A Λ Λ w} {E F : I → X.Mod} {g h : I → X.G} {p : I → ℕ}

theorem rlen_pi_inf_eq_of_bijOn {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {ι : Type} (f : M →ₗ[Λ] N) {U : Submodule Λ M} {V : Submodule Λ N}
    (h : Set.BijOn f U V) {U' V'} (iff : ∀ s : ι → M, (∀ a, s a ∈ U) → (f ∘ s ∈ V' ↔ s ∈ U')) :
    rlen Λ ↥(Submodule.pi .univ (fun _ => U) ⊓ U') = rlen Λ ↥(Submodule.pi .univ (fun _ => V) ⊓ V') :=
  congrArg _ <| moduleLength_congr <| .ofBijective ((f.compLeft ι).restrict (p := .pi .univ (fun _ => U) ⊓ U') (q := .pi .univ (fun _ => V) ⊓ V')
    fun s m => ⟨fun a t => h.mapsTo (m.1 a t), (iff s (m.1 · trivial)).2 m.2⟩)
    ⟨fun s t z => Subtype.ext (funext fun a => h.injOn (s.2.1 a trivial) (t.2.1 a trivial) congr(($z).1 a)), fun t => by
      choose s m z using fun a => h.surjOn (t.2.1 a trivial)
      exact ⟨⟨s, fun a _ => m a, (iff s m).1 (Set.mem_of_eq_of_mem (s := V') (funext z) t.2.2)⟩, Subtype.ext (funext z)⟩⟩

theorem Action.mem_cycles (n : ∀ i, Nice (E i)) (c : ∀ i, g i ∈ e.cone) (v : I → S.ι → ℕ) {s} (m : s ∈ θ.span fun i => (total (E i) (e.axes (v i))).deg (g i))
    (z : push Λ (fun i => (totalD (E i) (e.axes (v i))).hom.restrictScalars A) s = 0) :
    s ∈ θ.span fun i => (total (E i) (e.axes (v i))).deg (g i) ⊓ ((totalD (E i) (e.axes (v i))).hom.restrictScalars A).ker :=
  let δ (i) := totalD (E i) (e.axes (v i))
  have nice (i : I) : Nice (total (E i) (e.axes (v i))) := nice_pi fun _ => (n i).twist (e.smul_mem_cone ..)
  θ.mem_of_push (fun i => exists_section ((δ i).hom.restrictScalars A) ((nice i).summand (c i)) (Submodule.map_le_iff_le_comap.2 fun _ => (δ i).map_mem)
    fun r ne y m ⟨x, _, z⟩ => Mod.exists_preimage (δ i) m <| (n i).exists_total _ (e.unit_mem_cone _) (c i) m <| (nice i).flat (c i) ((δ i).map_mem m) ne <| by
      rw [← (δ i).hom.map_smul_of_tower, ← z]; exact Koszul.d_d (M := E i) _ x) m z

theorem Action.eq_zero_of_axes (n : ∀ i, Nice (E i)) (c : ∀ i, g i ∈ e.cone) (v : I → S.ι → ℕ) {s} (m : s ∈ θ.span fun i => (E i).deg (g i))
    (z : ∀ j, mul Λ E (fun i => (e.axes (v i)).val j) s = 0) : s = 0 := by
  let δ (i) := totalD (E i) (e.axes (v i))
  let f (i) : E i →ₗ[A] total (E i) (e.axes (v i)) := .single A (fun _ => E i) ∅
  have nice (i) : Nice (total (E i) (e.axes (v i))) := nice_pi fun _ => (n i).twist (e.smul_mem_cone ..)
  have val (i x t) : δ i (f i x) t = ∑ j ∈ t, if t.erase j = ∅ then Koszul.sign j t • (e.axes (v i)).val j • x else 0 :=
    sum_congr rfl fun j _ => show _ • _ • (Pi.single ∅ x : _ → E i) _ = _ by simp [Pi.single_apply]
  have k := θ.push_mem (f := f) (E' := fun i => (total (E i) (e.axes (v i))).deg (g i)) (fun i x m => (Mod.piIncl _ ∅).map_mem ((E i).mem_of_eq m (by simp))) m
  replace k := θ.mem_cycles n c v k <| θ.pi_ext (P := (E ·)) ((θ.map_span _).le ⟨_, k, rfl⟩) fun t => by
    let l (j i) : End A (E i) := if t.erase j = ∅ then Koszul.sign j t • .id else 0
    exact (θ.push_congr (f := fun i => .proj t ∘ₗ (δ i).hom.restrictScalars A ∘ₗ f i) m (.of_forall fun i x _ => (val i x t).trans (by simp [l, DFunLike.ite_apply]))).trans <|
      (θ.push_sum t (fun j i => l j i ∘ₗ Algebra.lsmul A A (E i) ((e.axes (v i)).val j)) m).trans (sum_eq_zero fun j _ => congrArg (push Λ (l j)) (z j))
  refine (θ.push_congr (f := fun _ => .id) (g := fun i => .proj (φ := fun _ => E i) ∅ ∘ₗ f i) m (.of_forall fun i x _ => (Pi.single_eq_same (M := fun _ => E i) ∅ x).symm)).trans
    (θ.push_eq_zero (P := fun i => total (E i) (e.axes (v i))) (f := fun i => .proj (φ := fun _ => E i) ∅) (s := push Λ f s) k fun i x k => ?_)
  obtain ⟨y, rfl⟩ := (n i).exists_total _ (e.unit_mem_cone _) (c i) k.1 k.2
  rfl

variable (θ φ) in
def Action.Commutes : Prop := ∀ m q r, θ.op m (q * φ r) = θ.op m q * φ r

theorem Probe.op_mem (c : θ.Commutes φ) {f : _ → I → X.A} (hf : ∀ j i, f j i ∈ X.deg (h i)) {s} (m : ∀ a, s a ∈ θ.span fun i => (E i).deg (g i)) (b) :
    T.op E φ f s b ∈ θ.span fun i => (E i).deg (h i + g i) := by
  have (r : _) : θ.span (fun i => (E i).deg (h i + g i)) ≤ (θ.span fun i => (E i).deg (h i + g i)).comap ((LinearMap.toSpanSingleton Λ Λ (φ r)).compLeft _) :=
    θ.span_le fun v k q => Action.mem_of_apply (fun _ => (c ..).symm) (θ.pure_mem k _)
  exact Action.mem_of_apply (fun l => by simp only [Finset.sum_apply]; rfl) <|
    sum_mem (t := univ) fun a _ => sum_mem (t := univ) fun j _ => Submodule.mem_comap.1 (this (T.coef a j b) (mul_mem (hf j) (m a) fun _ => rfl))

theorem Probe.op_push (u : ∀ i, E i →ₗ[X.A] F i) (f) (s : _ → Fun A Λ w _) (b) :
    T.op F φ f (push Λ (fun i => (u i).restrictScalars A) ∘ s) b = push Λ (fun i => (u i).restrictScalars A) (T.op E φ f s b) := by
  funext l
  change ∑ a, ∑ j, s a _ * _ = ∑ a, ∑ j, s a _ * _
  congr! 4; ext; simp

theorem Probe.realLength_le (pos : ∀ i, 0 < card (w i)) (b : Bounded w fun i => (E i).deg (g i)) {x : ℝ} (l : ∀ᶠ i in θ.filter, finrank A ((E i).deg (g i)) ≤ x * card (w i)) (N) :
    rlen Λ ↥(Submodule.pi .univ (fun _ : Fin T.m => θ.span fun i => (E i).deg (g i)) ⊓ N) ≤ T.m * x := by
  obtain ⟨r, lim⟩ := θ.exists_ratio pos (b.choose_spec · |>.le)
  obtain ⟨_, eq⟩ := θ.finLen_and_rlen_span_eq pos moduleDim_self b lim
  refine (realLength_mono inf_le_left).trans ?_
  rw [realLength_pi, sum_const, card_fin, nsmul_eq_mul, eq]
  gcongr
  exact le_of_tendsto lim (l.mono fun i => (div_le_iff₀ (mod_cast pos i)).2)

end

variable {G : Local A} {V : Primes G} (L : Layout S G) (χ : G.O →+* Λᵐᵒᵖ) (sees : V.Sees (χ.comp (commutant G).subtype))

theorem hom_smul (Q : G.Value Λ) {H} (a : (e.bounds L.u).Adm H) {f : G.I → X.A} (m : ∀ i, f i ∈ H i) : (L.sec X Q).Hom (L.sec X Q) ((L.sec X Q).smul f) :=
  ⟨fun _ => (L.sec X Q).smul_op a m _, fun {𝔣} _ _ n b en q => by
    rw [Local.Mod.smul, Contract.Frame.ker_diagonal .one 𝔣, ← End.mul_apply, ← End.mul_apply, ← Local.Mod.act_mul _ a b (.diagonal m) en, ← Local.Mod.act_mul _ b a en (.diagonal m)]
    congr 3; ext; simp [mul_comm]⟩

abbrev regular : G.Value Λ := ⟨Λ, (RingEquiv.moduleEndSelf Λ).toRingHom.comp χ⟩

variable (V) in
structure Probe.Raised where
  top : ℕ
  rest : V.I → S.ι → ℕ
  form : Fin (S.width + 1) → Fin T.k → G.I → X.A
  mem (a j i) : form a j i ∈ X.deg (top • e.unit (L.u i))
  eq (a j i) : ∃ z, form a j i.1 = (e.axes (rest i)).val a * T.form j ^ V.p i + V.p i • z

theorem Probe.nonempty_raised (le : ∀ j k, V.p j ≤ L.u j.1 k) : Nonempty (T.Raised V L) := by
  obtain ⟨n, l⟩ := Finite.exists_le T.deg
  let v (i : V.I) := n • L.u i.1 - V.p i • T.deg
  choose f z eq using fun a j => V.exists_lift (P := fun i => X.deg (n • e.unit (L.u i))) fun i => ⟨_, X.mul_mem ((e.axes (v i)).mem a) (X.pow_mem (T.mem j) (V.p i)) <| by
    rw [← e.unit_times, ← e.unit_times]
    exact (e.unit_plus ..).symm.trans (congrArg _ (funext fun k => Nat.sub_add_cancel ((mul_comm ..).trans_le (Nat.mul_le_mul (l k) (le i k)))))⟩
  exact ⟨n, v, (f · · ·), (f · · · |>.2), fun a j i => ⟨-z a j i, by rw [smul_neg]; exact eq_add_neg_of_add_eq congr(($(eq a j i)).1).symm⟩⟩

namespace Probe.Raised
variable {T L} (U : T.Raised V L) (𝔣 : G.Frame) [G.Has 𝔣] {E F : G.I → X.Mod} {g : G.I → X.G}

variable (φ E) in
abbrev eqs : Submodule Λ (Fin T.m → Fun A Λ 𝔣.w (E ·)) := ⨅ a, (T.op E φ (U.form a)).ker

variable (φ E g) in
abbrev kernel := Submodule.pi .univ (fun _ => (action (regular χ) 𝔣).span fun i => (E i).deg (g i)) ⊓ U.eqs φ 𝔣 E

variable (φ) in
def module (c : ℚ) : Submodule Λ (Fin T.m → L.sec X (regular χ)) :=
  (U.kernel φ χ L.frame (fun _ => X.O) fun i => e.degree fun k => ⌈c * L.u i k⌉).comap ((evals L X (regular χ)).compLeft _)

theorem rlen_module_eq_rlen_kernel (c) : rlen Λ (U.module φ χ c) = rlen Λ (U.kernel φ χ L.frame (fun _ => X.O) fun i => e.degree fun k => ⌈c * L.u i k⌉) := by
  refine congrArg _ (moduleLength_congr ((Submodule.equivMapOfInjective ((evals L X (regular χ)).compLeft _) (evals_injective L X _).comp_left _).trans
    (.ofEq _ _ (Submodule.map_comap_eq_self fun s m => ?_))))
  choose t _ z using fun a => (map_top L X (regular χ) c).ge (m.1 a trivial)
  exact ⟨t, funext z⟩

variable (coef : ∀ r, ∃ c : G.coefs, (χ c).unop = φ r)
include coef

omit [Jets.Base X] in
theorem comm (x : commutant G) (q r) : q * φ r * (χ x).unop = q * (χ x).unop * φ r := by
  obtain ⟨c, z⟩ := coef r
  rw [← z, mul_assoc, mul_assoc, ← unop_mul, ← map_mul, ← x.2 c c.2, map_mul]; rfl

theorem commutes : (action (regular χ) 𝔣).Commutes φ := fun m => comm χ coef (inside G 𝔣 m)

theorem realLength_kernel (n : ∀ i, Nice (E i)) (cone : ∀ i, g i ∈ e.cone) (b : Bounded 𝔣.w fun i => (E i).deg (g i)) :
    rlen Λ (U.kernel φ χ 𝔣 E g) = rlen Λ (T.kernel V.p (sees.action 𝔣) (E ·.1) φ (g ·.1)) := by
  obtain ⟨_, ⟨c⟩⟩ := b.coords
  let θ := sees.action 𝔣
  let C : Coords _ (fun j : V.I => 𝔣.w j.1) fun j => (E j.1).deg (g j.1) := ⟨(c.vec · ·.1), (c.cov · ·.1), (c.mem · ·.1), (c.sum ·.1)⟩
  let f : Fun A Λ (fun j : V.I => 𝔣.w j.1) (E ·.1) →ₗ[Λ] Fun A Λ 𝔣.w (E ·) := .funLeft Λ Λ fun l j => l j.1
  have pure (v : ∀ i, 𝔣.w i → E i) (q) : f (θ.pure (v ·.1) q) = (action (regular χ) 𝔣).pure v q := funext fun l => sees.op_lift 𝔣 (pair l v) q
  have bij : Set.BijOn f (θ.span fun j => (E j.1).deg (g j.1)) ((action (regular χ) 𝔣).span fun i => (E i).deg (g i)) := by
    refine ⟨fun s m => ?_, fun s m t k z => ?_, fun s m => ⟨∑ j, θ.pure (C.vec j) (s (c.cov j)), sum_mem fun j _ => θ.pure_mem (C.mem j) _, ?_⟩⟩
    · rw [← θ.expand C m, map_sum]; exact sum_mem fun j _ => Set.mem_of_eq_of_mem (pure (c.vec j) _) (Action.pure_mem _ (c.mem j) _)
    · rw [← θ.expand C m, ← θ.expand C k]; exact sum_congr rfl fun j _ => congrArg _ congr($z (c.cov j))
    · exact (map_sum ..).trans ((sum_congr rfl fun j _ => pure (c.vec j) _).trans (Action.expand _ c m))
  have inj {W s} (m : s ∈ θ.span W) (z : f s = 0) : s = 0 := funext fun l => by
    obtain ⟨k, near⟩ := V.exists_lift (P := fun i => 𝔣.w i → Dual A (E i)) l
    choose y near using near
    refine Eq.trans (b := f s k) (θ.span_le (N := LinearMap.eqLocus (LinearMap.proj (φ := fun _ => Λ) l) (.proj fun j : V.I => k j.1)) (fun v _ q => ?_) m) congr($z k)
    refine LinearMap.congr_fun (f := θ.op _) (g := θ.op _) (sub_eq_zero.1 (.trans ?_ (mul_eq_zero_of_left (sees.kills 𝔣) (θ.op fun j => .of fun a b => y j a (v j b))))) q
    rw [← map_sub, ← map_mul]; congr 1; ext; simp [near]
  refine (rlen_pi_inf_eq_of_bijOn f bij fun s m => ?_).symm
  have comm : θ.Commutes φ := fun m q r => have ⟨n, k⟩ := V.exists_lift (P := fun i => Matrix (𝔣.w i) (𝔣.w i) A) m; by rw [sees.op 𝔣 k, sees.op 𝔣 k]; exact comm χ coef _ q r
  have mem := T.op_mem comm (fun j i => X.pow_mem (T.mem j) (V.p i)) m
  have (a : _) (b : _) : T.op E φ (U.form a) (f ∘ s) b = f (mul Λ _ (fun i => (e.axes (U.rest i)).val a) (T.op _ φ (T.form · ^ V.p ·) s b)) :=
    funext fun l => show ∑ c, ∑ j, s c _ * φ (T.coef c j b) = ∑ c, ∑ j, s c _ * φ (T.coef c j b) from
    sum_congr rfl fun c _ => sum_congr rfl fun j _ => congrArg (· * _) <| congr_fun ((sees.kills 𝔣).push (f := fun i => Algebra.lsmul A A (E i.1) (U.form a j i.1))
      (g := fun i => Algebra.lsmul A A (E i.1) ((e.axes (U.rest i)).val a) ∘ₗ Algebra.lsmul A A (E i.1) (T.form j ^ V.p i)) (m c) fun i x _ =>
        have ⟨z, k⟩ := U.eq a j i; ⟨z • x, by simp [k, Nat.cast_smul_eq_nsmul, -map_pow]⟩) (l ·.1)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, funext_iff (α := Fin _), this]
  exact ⟨fun z b => θ.eq_zero_of_axes (n ·.1) (fun i => add_mem (e.smul_mem_cone ..) (cone i.1)) U.rest (mem b) fun a => inj ((θ.map_span _).le ⟨_, mem b, rfl⟩) (z a b),
    fun z a b => by rw [z]; rfl⟩

theorem graded {z : G.O} [Central z] (kill : χ z = 0) : L.Graded X z ((L.sec X (regular χ)).pi (Fin T.m)) (U.module φ χ) := by
  let Q := regular χ
  have fine : Q.Fine z ⊤ := ⟨fun _ _ => id, by simp [Q, kill], ⟨(moduleLength_congr Submodule.topEquiv).trans_ne (moduleDim_self.trans_ne ENNReal.one_ne_top)⟩⟩
  have adm : (e.bounds L.u).Adm fun i => X.deg (U.top • e.unit (L.u i)) := forms_nat L X _ ▸ adm_forms L X _
  have hom (r) : Q.Hom Q (.toSpanSingleton Λ Λ (φ r)) := fun x q => (comm χ coef ⟨_, fun c h => Local.coefs.spare ⟨c, h⟩ x⟩ q r).symm
  let t (r) := Q.map (fun _ => X.A) L.frame (e.bounds L.u) Q (.toSpanSingleton Λ Λ (φ r))
  let D : (Fin T.m → L.sec X Q) →ₗ[Λ] Fin (S.width + 1) × Fin T.n → L.sec X Q := .pi fun x => ∑ a, ∑ j, t (T.coef a j x.2) ∘ₗ (L.sec X Q).smul (U.form x.1 j) ∘ₗ .proj a
  have val (s x) : D s x = ∑ a, ∑ j, t (T.coef a j x.2) ((L.sec X Q).smul (U.form x.1 j) (s a)) := by simp [D]
  have sec (r) : (L.sec X Q).Hom (L.sec X Q) (t r) := L.hom_map X (hom r)
  have smul (a j) := hom_smul L Q adm (U.mem a j)
  convert! (Layout.graded_sol (L := L) (X := X) (α := Fin T.m) (x := fun _ : Empty => ⊥) fine nofun nofun ∅).ker (f := D) (M' := (L.sec X Q).pi _) ⟨fun x s => funext fun c => ?_,
    fun a en s => funext fun c => ?_⟩ using 2 with c
  · ext s
    refine and_congr (.trans (forall_congr' fun a => ?_) (Local.Value.mem_sol.trans (and_iff_left fun _ => False.elim)).symm) ((Submodule.mem_iInf _).trans ?_)
    · exact (true_imp_iff.trans (SetLike.ext_iff.1 (map_top L X Q c) _).symm).trans (evals_injective L X Q).mem_set_image
    have (x : _) : evals L X Q (D s x) = T.op (fun _ => X.O) φ (U.form x.1) (evals L X Q ∘ s) x.2 := funext fun l => by
      simp only [val, map_sum, Finset.sum_apply]
      exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => (Local.Value.Hom.eval (hom _) ..).trans (congrArg (· * _) congr($(evals_smul L Q adm (U.mem x.1 j) (s a)) l))
    exact ⟨fun z => funext fun x => evals_injective L X Q ((this x).trans (congr($(z x.1) x.2).trans (map_zero _).symm)),
      fun z a => funext fun b => (this (a, b)).symm.trans (congr(evals L X Q ($z (a, b))).trans (map_zero _))⟩
  · change _ = (L.sec X Q).op _ (D s c)
    simp only [val, map_sum, ← (sec _).op _ _, ← (smul _ _).op _ _]; rfl
  · change _ = (L.sec X Q).act _ (D s c)
    simp only [val, map_sum, ← (sec _).act a en, ← (smul _ _).act a en]; rfl

theorem meet_eq {E : Ord X} {a b} {M : G.I → X.Mod} (h : ∀ i, E.Models a (L.u i) (M i)) :
    L.meet X (regular χ) (U.module φ χ (b + a : ℕ)) (b + a) E = rlen Λ (U.kernel φ χ (L.frame.mul (L.power E.word)) M fun i => b • e.unit (L.u i)) := by
  classical
  choose F eq B using bounded_of_models h
  choose ν h using h
  let θ := action (regular χ) (L.frame.mul (L.power E.word))
  let ι (i) : Type := Word X (L.u i) E.word
  obtain rfl : F = fun b i => ((M i).deg (b • e.unit (L.u i))).map ((ν i).hom.restrictScalars A) := funext₂ fun b i => SetLike.coe_injective ((eq b i).symm.trans ((h i).image b))
  have bij (b) := θ.injOn (f := fun i => (ν i).hom.restrictScalars A) (h · |>.inj) (B b)
  obtain ⟨C, -, size⟩ := exists_card_word X E.word
  obtain ⟨K⟩ := exists_coords (A := A) (P := (ι · → A)) (E := fun _ => ⊤) (fun _ k => Pi.single k 1) (fun _ k => .proj k) (by simp) (fun _ p _ => (pi_eq_sum_univ' p).symm)
    fun i => (size _ (L.pos i)).trans_eq (congrArg _ (card_power L E.word i).symm)
  have sub {b s} (m : s ∈ θ.span fun i => (M i).deg (b • e.unit (L.u i))) := θ.push_mem (f := fun i => (ν i).hom.restrictScalars A)
    (E' := fun i => .pi .univ fun _ : ι i => forms L X (b + a : ℕ) i) (fun i _ m w _ => (congr_fun (forms_nat L X _) i).ge (Models.mem m w)) m
  refine (Fibre.meet_eq L X (regular χ) (N := U.kernel φ χ L.frame (fun _ => X.O) _) (fun _ m a => m.1 a trivial) (eq b) ((B b).choose_spec · |>.split)).trans
    (rlen_pi_inf_eq_of_bijOn _ (bij b) fun s m => (Submodule.mem_iInf _).trans <| .trans ?_ (Submodule.mem_iInf _).symm).symm
  have comm (k : Cov (ι · → A) (L.power E.word)) (x c l) : T.op (fun _ => X.O) φ (U.form x) (fun c l => s c fun i u => (k i u.2 ∘ₗ (l i u.1).compLeft _) ∘ₗ (ν i).hom.restrictScalars A) c l =
      T.op M φ (U.form x) s c fun i u => (k i u.2 ∘ₗ (l i u.1).compLeft _) ∘ₗ (ν i).hom.restrictScalars A :=
    show ∑ a, ∑ j, s a _ * φ (T.coef a j c) = ∑ a, ∑ j, s a _ * φ (T.coef a j c) from sum_congr rfl fun a _ => sum_congr rfl fun j _ => congrArg (s a · * φ (T.coef a j c)) <| by
      exact funext₂ fun i u => LinearMap.ext fun m => congr(k i u.2 (l i u.1 ∘ $((ν i).hom.map_smul (U.form x j i) m))).symm
  refine ⟨fun z x => funext fun c => ?_, fun z k => ⟨fun c _ => ?_, (Submodule.mem_iInf _).2 fun x => funext₂ fun c l => (comm k x c l).trans congr($(z x) c _)⟩⟩
  · have mem := θ.span_mono (fun i => (congrArg (M i).deg (add_smul ..)).ge) (T.op_mem (commutes χ _ coef) (U.mem x) m c)
    obtain ⟨_, ⟨C⟩⟩ := exists_forms L X (U.top + b + a : ℕ)
    exact (bij _).injOn mem (zero_mem _) <| (θ.expand (C.mul K) (sub mem)).symm.trans <| sum_eq_zero fun j _ =>
      (congrArg _ ((comm (K.cov j.2) x c (C.cov j.1)).symm.trans congr($((Submodule.mem_iInf _).1 (z (K.cov j.2)).2 x) c (C.cov j.1)))).trans (map_zero _)
  · exact Action.span_mono _ (fun _ => inf_le_left) <| (Submodule.mem_iInf _).1 ((sliced_iff (J := fun _ => (⊤ : Ideal X.A)) (s := fun _ => _) (L.power E.word) K (sub (m c))).2
      (θ.span_mono (fun _ => Submodule.pi_mono fun _ _ => le_inf le_rfl le_top) (sub (m c)))) k () trivial

end Probe.Raised
end GaussianVarieties.Fibre
