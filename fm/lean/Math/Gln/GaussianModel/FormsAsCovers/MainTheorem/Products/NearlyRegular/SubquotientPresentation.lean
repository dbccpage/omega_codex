import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ComplexRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.TwistedMaps

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule
open scoped NNReal

variable {G B S K ι : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r k m n : ℕ} {𝔸 : Axes 𝒜 r}
  {M N N' N'' : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {β β' : Budget G} {ν : ℝ≥0} {a e : G} {Z Z' : GradedSubmodules N} [Fintype ι]

def Budget.scale (β : Budget G) (ν : ℝ≥0) : Budget G := { β with δ := ν * β.δ, nonneg := mul_nonneg ν.2 β.nonneg }

theorem Budget.BoundedOnLevel.mul {f g : G → ℝ} (h : (β.scale ν).BoundedOnLevel n f) (t : ℝ≥0) (l : ∀ a, g a ≤ t * f a) : (β.scale (t * ν)).BoundedOnLevel n g :=
  fun a m => (l a).trans ((mul_le_mul_of_nonneg_left (h a m) t.2).trans_eq (by simp [Budget.scale]; ring))

variable (M N) in
abbrev pair : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ) where
  obj a := .of _ (M.obj a × N.obj a)
  act a b := .mk' (fun x => ModuleCat.ofHom ((M.act a b x).hom.prodMap (N.act a b x).hom)) fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => by simp)
  act_of_ne m n := ModuleCat.hom_ext (LinearMap.ext fun _ => by simp [M.act_of_ne m n, N.act_of_ne m n])
  act_one _ := ModuleCat.hom_ext (LinearMap.ext fun _ => by simp)
  act_mul c y m e := ModuleCat.hom_ext (LinearMap.ext fun _ => by simp [M.act_mul c y m e, N.act_mul c y m e])

abbrev tuple {κ : Type} (f : κ → (N ⟶ M)) : N ⟶ power M κ :=
  ⟨fun a => ModuleCat.ofHom (.pi fun k => ((f k).app a).hom), fun _ _ x => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun k => hom_act (f k) x v)⟩

abbrev entry {κ : Type} (k : κ) : power M κ ⟶ M := ⟨fun a => ModuleCat.ofHom (.proj (φ := fun _ => M.obj a) k), fun _ _ _ => rfl⟩

abbrev kerLen (f : M ⟶ N) (a : G) : ℝ := dm (f.app a).hom.ker

abbrev cokerLen (f : M ⟶ N) (a : G) : ℝ := ex ⊤ (f.app a).hom.range

variable (N) in
abbrev rowLen (a : G) : ℝ := dm (⊤ : Submodule Kᵐᵒᵖ (N.obj a))

abbrev Reg (𝔸 : Axes 𝒜 r) (β : Budget G) (n : ℕ) (Z : GradedSubmodules N) : Prop := β.BoundedOnLevel n (submoduleKoszulLength 𝔸.cen 𝔸.h Z)

variable [HasLengths M] [HasLengths N] [HasLengths N'] [HasLengths N'']

theorem rowLen_eq (f : M ⟶ N) (a) : rowLen M a - kerLen f a = rowLen N a - cokerLen f a := by
  linarith [dim_range_eq_sub_dim_ker (f.app a).hom, ex_of_le (le_top : (f.app a).hom.range ≤ ⊤)]

theorem kerLen_comp (f : M ⟶ N) (g : N ⟶ N') (a) : kerLen (f ≫ g) a ≤ kerLen g a + kerLen f a :=
  (ex_triangle _ (f.app a).hom.ker _).trans (add_le_add (ex_comap_le (f.app a).hom (g.app a).hom.ker ⊥) le_rfl)

theorem cokerLen_comp (f : M ⟶ N) (g : N ⟶ N') (a) : cokerLen (f ≫ g) a ≤ cokerLen g a + cokerLen f a :=
  (ex_triangle _ (g.app a).hom.range _).trans (add_le_add le_rfl (by
    have := ex_map_le (g.app a).hom ⊤ (f.app a).hom.range; rwa [Submodule.map_top, ← LinearMap.range_comp] at this))

theorem ex_power (U V : Submodule Kᵐᵒᵖ (N.obj a)) : ex (.pi .univ fun _ : ι => U) (.pi .univ fun _ => V) = Fintype.card ι * ex U V := by simp [ex_pi]

theorem length_pi_eq_card_mul (U : Submodule Kᵐᵒᵖ (N.obj a)) : dm (.pi .univ fun _ : ι => U) = Fintype.card ι * dm U := by rw [← ex_power, pi_univ_bot]

theorem koszulDefect_pow {z : Fin k → Subring.center B} : submoduleKoszulLength z e (GradedSubmodules.pow ι Z) a = Fintype.card ι * submoduleKoszulLength z e Z a := by
  let s : (∀ T : Finset (Fin k), ι → N.obj (a + #T • e)) →ₗ[Kᵐᵒᵖ] ι → ∀ T : Finset (Fin k), N.obj (a + #T • e) := ⟨⟨fun v i T => v T i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Function.Injective s := fun _ _ h => funext₂ fun T i => congr($h i T)
  have comm (v i) : s (Whole.diff (power N ι) z e a v) i = Whole.diff N z e a (s v i) := funext fun T =>
    (congrFun (Whole.diff_apply (M := power N ι) v T) i).trans ((Finset.sum_apply ..).trans (Whole.diff_apply (s v i) T).symm)
  have mem (v) : v ∈ chains e (GradedSubmodules.pow ι Z) 0 a ↔ ∀ i, s v i ∈ chains e Z 0 a := by rw [chains_zero, chains_zero]; exact ⟨fun h i T t => h T t i t, fun h T t i _ => h i T t⟩
  rw [submoduleKoszulLength, submoduleKoszulLength, homol, homol, mul_sub, mul_left_comm, ← length_map_of_injective inj, ← length_map_of_injective inj]
  congr 1; swap; congr 1
  all_goals
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← ex_pi, pi_univ_bot]
    refine congrArg dm (le_antisymm (map_le_iff_le_comap.2 ?_) fun v h => ?_)
  · rintro _ ⟨v, m, rfl⟩ i _; exact ⟨_, (mem v).1 m i, (comm v i).symm⟩
  · choose w m h using (h · trivial)
    exact ⟨_, ⟨fun T i => w i T, (mem _).2 m, rfl⟩, funext fun i => (comm ..).trans (h i)⟩
  · exact fun v m i _ => (mem v).1 m i
  · exact ⟨fun T i => v i T, (mem _).2 (h · trivial), rfl⟩

theorem pow_top (κ : Type) : GradedSubmodules.pow κ (⊤ : GradedSubmodules N) = ⊤ := GradedSubmodules.ext fun _ => pi_top _

theorem koszulDefect_top_power {z : Fin k → Subring.center B} : submoduleKoszulLength z e (⊤ : GradedSubmodules (power N ι)) a = Fintype.card ι * submoduleKoszulLength z e (⊤ : GradedSubmodules N) a := by rw [← pow_top, koszulDefect_pow]

section

variable (ok : β.Allows 𝔸.h)
include ok

theorem reg_near (l : Z ≤ Z') (s : β.BoundedOnLevel n fun a => ex (Z'.1 a) (Z.1 a)) :
    (Reg 𝔸 β n Z → Reg 𝔸 β (n + 2 * r + 3) Z') ∧ (Reg 𝔸 β n Z' → Reg 𝔸 β (n + 2 * r + 3) Z) :=
  have gap := Budget.BoundedOnLevel.sum (s := univ) (k := r + 1) (fun (T : Finset (Fin (r + 1))) _ => s.boundedOnLevel_shift ok #T (add_le_add le_rfl (card_finset_fin_le T))) (by simp)
  ⟨fun h => h.add gap fun a => sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (abs_submoduleKoszulLength_sub_le_sum l a)).1, fun h => h.add gap fun a => sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (abs_submoduleKoszulLength_sub_le_sum l a)).2⟩

theorem reg_map {f : N ⟶ M} (s : β.BoundedOnLevel n (kerLen f)) (Z) :
    (Reg 𝔸 β n Z → Reg 𝔸 β (n + 2 * r + 4) (GradedSubmodules.map f Z)) ∧ (Reg 𝔸 β n (GradedSubmodules.map f Z) → Reg 𝔸 β (n + 2 * r + 4) Z) :=
  have k := (reg_near ok (bot_le : ⊥ ≤ Z ⊓ pre f ⊥) (s.of_le fun _ => dim_submodule_mono inf_le_right)).1 (.zero (by simp))
  ⟨fun h => h.add k fun a => (submoduleKoszulLength_map_two_of_three 𝔸.mem f Z a).2.2, fun h => k.add h fun a => (submoduleKoszulLength_map_two_of_three 𝔸.mem f Z a).1⟩

theorem reg_ker {f : M ⟶ N} (s : β.BoundedOnLevel n (cokerLen f)) (h : Reg 𝔸 β n (⊤ : GradedSubmodules M)) (k : Reg 𝔸 β n (⊤ : GradedSubmodules N)) : Reg 𝔸 β (n + 2 * r + 4) (pre f ⊥) :=
  h.add ((reg_near ok (le_top : GradedSubmodules.map f ⊤ ≤ ⊤) (s.of_le fun _ => (congrArg _ (Submodule.map_top _)).le)).2 k) fun a => by simpa using (submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem f ⊤ a).2.1

end

structure Fibre (f : M ⟶ N) (g : N' ⟶ N) where
  {X : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)}
  [fin : HasLengths X]
  p : X ⟶ M
  q : X ⟶ N'
  comm (a v) : f.app a (p.app a v) = g.app a (q.app a v)
  inj {a v} : p.app a v = 0 → q.app a v = 0 → v = 0
  lift {a x y} : f.app a x = g.app a y → ∃ v, p.app a v = x ∧ q.app a v = y

attribute [instance] Fibre.fin

namespace Fibre

variable {f : M ⟶ N} {g : N' ⟶ N} (F : Fibre f g)

abbrev symm : Fibre g f := ⟨F.q, F.p, fun a v => (F.comm a v).symm, fun h k => F.inj k h, fun h => (F.lift h.symm).imp fun _ => .symm⟩

theorem ker_le (a) : kerLen F.p a ≤ kerLen g a := by
  have := dim_map_eq_sub_dim_inf_ker (F.q.app a).hom (F.p.app a).hom.ker
  rw [show (F.p.app a).hom.ker ⊓ (F.q.app a).hom.ker = ⊥ from eq_bot_iff.2 fun _ h => F.inj h.1 h.2, show dm ⊥ = 0 from Rk.real_self _, sub_zero] at this
  exact this.ge.trans (dim_submodule_mono (map_le_iff_le_comap.2 fun v h => (F.comm a v).symm.trans ((congrArg _ h).trans (map_zero _))))

theorem coker_le (a) : cokerLen F.q a ≤ cokerLen f a := le_trans (ex_mono (A' := (f.app a).hom.range.comap (g.app a).hom) le_rfl fun _ ⟨_, h⟩ => (F.lift h).imp fun _ => And.right) (ex_comap_le (g.app a).hom ⊤ (f.app a).hom.range)

end Fibre

theorem exists_fibre (ok : β.Allows 𝔸.h) {f : M ⟶ N} (g : N' ⟶ N) (s : β.BoundedOnLevel n (cokerLen f)) (h : Reg 𝔸 β n (⊤ : GradedSubmodules M)) (k : Reg 𝔸 β n (⊤ : GradedSubmodules N))
    (l : Reg 𝔸 β n (⊤ : GradedSubmodules N')) : ∃ F : Fibre f g, Reg 𝔸 β (n + 2 * r + 5) (⊤ : GradedSubmodules F.X) := by
  let p : pair M N' ⟶ M := ⟨fun _ => ModuleCat.ofHom (.fst ..), fun _ _ _ => rfl⟩
  let q : pair M N' ⟶ N' := ⟨fun _ => ModuleCat.ofHom (.snd ..), fun _ _ _ => rfl⟩
  let U := pre (p ≫ f - q ≫ g) ⊥
  refine ⟨⟨GradedSubmodules.incl U ≫ p, GradedSubmodules.incl U ≫ q, fun _ v => sub_eq_zero.1 v.2, fun h k => Subtype.ext (Prod.ext h k), fun {_ x y} h => ⟨⟨(x, y), sub_eq_zero.2 h⟩, rfl, rfl⟩⟩, ?_⟩
  rw [Reg, submoduleKoszulLength_top_mod (z := 𝔸.cen) (Z := U) 𝔸.mem]
  refine (reg_ker ok (n := n + 1) (s.of_le fun a => ex_mono le_rfl ?_).mono (h.add l fun a => (submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem q ⊤ a).1.trans (add_le_add ?_ ?_)) k.mono).mono
  · rintro _ ⟨v, rfl⟩; exact ⟨(v, 0), sub_eq_self.2 (map_zero (g.app a).hom)⟩
  · have := (submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem p (⊤ ⊓ pre q ⊥) a).1
    rwa [show ⊤ ⊓ pre q ⊥ ⊓ pre p ⊥ = ⊥ from eq_bot_iff.2 fun _ _ h => Prod.ext h.2 h.1.2, submoduleKoszulLength_bot, zero_add,
      show GradedSubmodules.map p (⊤ ⊓ pre q ⊥) = ⊤ from eq_top_iff.2 fun _ v _ => ⟨(v, 0), ⟨trivial, rfl⟩, rfl⟩] at this
  · rw [show GradedSubmodules.map q ⊤ = ⊤ from eq_top_iff.2 fun _ v _ => ⟨(0, v), trivial, rfl⟩]

variable (M N) in
structure Span where
  {κ : Type}
  [fintype : Fintype κ]
  {X : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)}
  [fin : HasLengths X]
  i : X ⟶ power M κ
  φ : X ⟶ N

attribute [instance] Span.fintype Span.fin

namespace Span

variable (s : Span M N)

def top : GradedSubmodules (power M s.κ) := GradedSubmodules.map s.i ⊤

def bot : GradedSubmodules (power M s.κ) := GradedSubmodules.map s.i (pre s.φ ⊥)

theorem bot_le : s.bot ≤ s.top := (gc s.i).monotone_l le_top

theorem ex_le (a) : ex (s.top.1 a) (s.bot.1 a) ≤ rowLen N a := (ex_map_le ..).trans (ex_comap_le (s.φ.app a).hom ⊤ ⊥)

theorem le_ex (a) : rowLen N a - ex (s.top.1 a) (s.bot.1 a) ≤ kerLen s.i a + cokerLen s.φ a := by
  have t : dm (s.top.1 a) = _ := dim_map_eq_sub_dim_inf_ker ..; have b : dm (s.bot.1 a) = kerLen s.φ a - dm _ := dim_map_eq_sub_dim_inf_ker ..
  rw [GradedSubmodules.top_apply, top_inf_eq] at t
  linarith [ex_of_le (s.bot_le a), rowLen_eq s.φ a, ex_nonneg ((pre s.φ ⊥).1 a ⊓ (s.i.app a).hom.ker) ⊥]

structure Good (𝔸 : Axes 𝒜 r) (β : Budget G) (n : ℕ) (ν : ℝ≥0) : Prop where
  card : Fintype.card s.κ ≤ 2 ^ n * ν
  src : Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules s.X)
  tgt : Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules N)
  ker : (β.scale ν).BoundedOnLevel n (kerLen s.i)
  coker : (β.scale ν).BoundedOnLevel n (cokerLen s.φ)

abbrev push (g : N ⟶ N') : Span M N' := ⟨s.i, s.φ ≫ g⟩

abbrev pull {f : N' ⟶ N} (F : Fibre s.φ f) : Span M N' := ⟨F.p ≫ s.i, F.q⟩

namespace Good

variable {s} (h : s.Good 𝔸 β n ν) (ok : β.Allows 𝔸.h)
include h

theorem mono (l : n ≤ m := by omega) : s.Good 𝔸 β m ν := ⟨h.card.trans (by gcongr; simp), h.src.mono, h.tgt.mono, h.ker.mono, h.coker.mono⟩

theorem restrict (sub : β'.Γ 0 ⊆ β.Γ n) (l : β.δ ≤ β'.δ) : s.Good 𝔸 β' 0 (2 ^ n * ν) :=
  have t {f} (k : (β.scale ν).BoundedOnLevel n f) : (β'.scale (2 ^ n * ν)).BoundedOnLevel 0 f := fun a m => (k a (sub m)).trans (by simp only [Budget.scale]; grw [l]; simp [mul_assoc])
  ⟨by simpa using h.card, t h.src, t h.tgt, t h.ker, t h.coker⟩

theorem push {g : N ⟶ N'} (k : (β.scale ν).BoundedOnLevel n (cokerLen g)) (reg : Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules N')) : (s.push g).Good 𝔸 β (n + 1) ν :=
  { h.mono n.le_succ with tgt := reg.mono, coker := k.add h.coker (cokerLen_comp _ _) }

include ok

theorem pair : Reg 𝔸 (β.scale ν) (n + 4 * r + 8) s.top ∧ Reg 𝔸 (β.scale ν) (n + 4 * r + 8) s.bot :=
  ⟨((reg_map (β := β.scale ν) ok h.ker _).1 h.src).mono, ((reg_map (β := β.scale ν) ok h.ker.mono _).1 (reg_ker (β := β.scale ν) ok h.coker h.src h.tgt)).mono⟩

theorem pull {f : N' ⟶ N} (k : (β.scale ν).BoundedOnLevel n (kerLen f)) (reg : Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules N')) : ∃ F : Fibre s.φ f, (s.pull F).Good 𝔸 β (n + 2 * r + 5) ν :=
  (exists_fibre (β := β.scale ν) ok f h.coker h.src h.tgt reg).imp fun F src =>
    ⟨h.mono.card, src, reg.mono, h.ker.add (k.of_le F.ker_le) (kerLen_comp _ _), (h.coker.of_le F.coker_le).mono⟩

end Good

end Span

end FormsAsCovers.Summit.Products.Rough
