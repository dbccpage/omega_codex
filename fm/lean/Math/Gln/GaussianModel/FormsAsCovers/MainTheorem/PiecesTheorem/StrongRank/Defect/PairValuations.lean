import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ValuationDetermination

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Strong.Defect

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule
open Products (GradedSubmodules power Shifted)
open Products.Rough hiding Valuation Valued
open Products.Spans (Slide)
open scoped NNReal

variable {G B S K V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r c k m n : ℕ} {𝔸 : Axes 𝒜 r}
  {M N N' N'' : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {β : Budget G} {ν : ℝ≥0} {e : G} [AddCommGroup V] [Module ℝ V] {p q w : G → V}

abbrev copies {κ : Type} (k : ℕ) (Z : GradedSubmodules (power M κ)) := GradedSubmodules.map (uncurry M (Fin k) κ) (GradedSubmodules.pow _ Z)

def IsSound (𝔸 : Axes 𝒜 r) (ε : ℝ) (Γ : Set G) (δ : ℝ) (Z A : GradedSubmodules N) : Prop := ∀ a ∈ Γ, (submoduleKoszulLength 𝔸.cen 𝔸.h Z a ≤ δ ∧ submoduleKoszulLength 𝔸.cen 𝔸.h A a ≤ δ) ∧ ε * ex (Z.1 a) (A.1 a) ≤ δ

structure Valuation (𝔸 : Axes 𝒜 r) (M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) (Γ : Set G) (δ : ℝ) (c : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V] extends Balls V where
  ε : ℝ
  mem : ε ∈ Set.Icc 0 1
  u {κ : Type} [Fintype κ] : GradedSubmodules (power M κ) → GradedSubmodules (power M κ) → G → V
  self {κ : Type} [Fintype κ] (Z : GradedSubmodules (power M κ)) : u Z Z = 0
  compare {κ κ' : Type} [Fintype κ] [Fintype κ'] {e o : G} {f : Slide (power M κ) (power M κ') e} {A Z : GradedSubmodules (power M κ)} {A' Z' : GradedSubmodules (power M κ')} {x : ℝ} : o ∈ Γ → o + e ∈ Γ →
    A ≤ Z ∧ A' ≤ Z' → (∀ a, (A.1 a).map (f.app a (a + e)) ≤ A'.1 _ ∧ (Z.1 a).map (f.app a (a + e)) ≤ Z'.1 _) →
    (∀ a ∈ around 𝔸.h o c, ex (Z'.1 (a + e)) (A'.1 _ ⊔ (Z.1 a).map (f.app a _)) ≤ x * δ ∧ ex (Z.1 a) (A.1 a) - ex (Z'.1 (a + e)) (A'.1 _) ≤ x * δ) → Has x (u Z A o - u Z' A' (o + e))
  chain {κ : Type} [Fintype κ] {A Y Z : GradedSubmodules (power M κ)} {o : G} {x : ℝ} : o ∈ Γ → A ≤ Y → Y ≤ Z → IsSound 𝔸 ε (around 𝔸.h o c) (x * δ) Z A →
    IsSound 𝔸 ε (around 𝔸.h o c) (x * δ) Z Y → Has x (u Z A o - u Y A o - u Z Y o)
  pow {κ : Type} [Fintype κ] (n : ℕ) {A Z : GradedSubmodules (power M κ)} {o : G} {x : ℝ} : o ∈ Γ → A ≤ Z → IsSound 𝔸 ε (around 𝔸.h o c) (x * δ) Z A →
    Has (n * x) (u (copies n Z) (copies n A) o - (n : ℝ) • u Z A o)

structure Valued (𝔸 : Axes 𝒜 r) (M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) (β : Budget G) (c : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V]
    extends Valuation 𝔸 M (β.Γ 0) β.δ c V where
  ok : β.Allows 𝔸.h
  big : 2 * r + 5 ≤ c
  exact : ∀ a ∈ β.Γ 0, submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules M) a = 0

namespace Valued

variable (v : Valued 𝔸 M β c V)

def Nil (n : ℕ) (ν : ℝ≥0) (p : G → V) : Prop := ∀ o ∈ β.Γ n, v.Has (2 ^ n * ν) (p o)

def val (s : Span M N) : G → V := v.u s.top s.bot

def Gives (n : ℕ) (ν : ℝ≥0) (N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) (p : G → V) : Prop :=
  (β.scale ν).BoundedOnLevel n (v.ε * rowLen N ·) ∧ ∃ s : Span M N, s.Good 𝔸 β n ν ∧ v.Nil n ν (p - v.val s)

variable {v}

theorem Nil.mono (h : v.Nil n ν p) (l : n ≤ m := by omega) : v.Nil m ν p := fun o k => v.mono (h o (β.anti l k)) (by gcongr; simp)

theorem Nil.zero (e : p = 0) : v.Nil n ν p := fun _ _ => e ▸ v.mono v.zero (by positivity)

theorem Nil.neg (h : v.Nil n ν p) : v.Nil n ν (-p) := fun o k => by simpa using v.smul (-1) (h o k)

theorem Nil.add (h : v.Nil m ν p) (h' : v.Nil k ν q) (e : w = p + q := by abel) (l : m < n ∧ k < n := by omega) : v.Nil n ν w := fun o mem => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have := β.anti n.le_succ mem
  exact e ▸ v.mono (v.add (h.mono (m := n) (by omega) o this) (h'.mono (m := n) (by omega) o this)) (by rw [pow_succ]; linarith)

variable [HasLengths M] [HasLengths N] [HasLengths N'] [HasLengths N'']

variable (v) in
theorem nil_compare {κ κ' : Type} [Fintype κ] [Fintype κ'] {f : Slide (power M κ) (power M κ') e} {A Z A' Z'} (s : e = 0 ∨ e = 𝔸.h)
    (h : Alike 𝔸 f A Z A' Z' (β.Γ n) (2 ^ n * (ν * β.δ))) : v.Nil (n + c) ν (v.u Z A - fun o => v.u Z' A' (o + e)) := fun o m => by
  have := v.big; have sub := v.ok.around m
  rw [← mul_assoc] at h
  refine v.mono (v.compare (x := 2 ^ n * ν) (β.anti (by omega) m) ?_ h.le h.maps fun a k => ⟨h.coker a (sub k), h.size a (sub k)⟩) (by gcongr <;> simp)
  obtain rfl | rfl := s; exacts [by simpa using β.anti (Nat.zero_le _) m, (v.ok 0 o (β.anti (by omega) m)).1]

variable (v) in
theorem morphism {s : Span M N} {t : Span M N'} (h : s.Good 𝔸 β n ν) (k : t.Good 𝔸 β n ν) (d : e = 0 ∨ e = 𝔸.h) (f : Slide (power M s.κ) (power M t.κ) e)
    (θ : ∀ a b, N.obj a →ₗ[Kᵐᵒᵖ] N'.obj b) (comm : ∀ a x, ∃ y, t.i.app (a + e) y = f.app a _ (s.i.app a x) ∧ t.φ.app _ y = θ a _ (s.φ.app a x))
    (onto : (β.scale ν).BoundedOnLevel n fun a => ex ⊤ (θ a (a + e)).range) (size : (β.scale ν).BoundedOnLevel n fun a => rowLen N a - rowLen N' (a + e)) :
    v.Nil (n + 3 * c) ν (v.val s - fun o => v.val t (o + e)) := by
  have := v.big
  have move {n g} (l : (β.scale ν).BoundedOnLevel n g) : (β.scale ν).BoundedOnLevel (n + 1) fun a => g (a + e) := by
    obtain rfl | rfl := d; exacts [by simpa using l.mono n.le_succ, by simpa using l.boundedOnLevel_shift (n := n + 1) v.ok 1]
  have p := h.pair v.ok; have q := k.pair v.ok
  refine (v.nil_compare (n := n + 2 * c) (f := f) d ⟨⟨s.bot_le, t.bot_le⟩, fun a => ⟨?_, ?_⟩, fun a m => ⟨p.2.mono (by omega) a m, p.1.mono (by omega) a m⟩,
    fun a m => ⟨(move q.2).mono (by omega) a m, (move q.1).mono (by omega) a m⟩, onto.add (n := n + 2 * c) h.coker fun a => ?_,
    size.add (n := n + 2 * c) (move (k.ker.add (n := n + 1) k.coker t.le_ex)) fun a => by linarith [s.ex_le a]⟩).mono
  · rintro _ ⟨_, ⟨x, (z : _ = _), rfl⟩, rfl⟩
    exact (comm a x).imp fun y h => ⟨h.2.trans ((congrArg _ z).trans (map_zero _)), h.1⟩
  · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact (comm a x).imp fun y h => ⟨trivial, h.1⟩
  refine le_trans (ex_mono le_rfl ?_) ((ex_map_le (t.i.app _).hom ..).trans ((ex_comap_le (t.φ.app _).hom ⊤ ((s.φ.app a).hom.range.map (θ a _))).trans
    ((ex_triangle _ (θ a _).range _).trans (add_le_add le_rfl (Submodule.map_top (θ a _) ▸ ex_map_le ..)))))
  rintro _ ⟨z, ⟨_, ⟨x, rfl⟩, h⟩, rfl⟩
  obtain ⟨y, i, j⟩ := comm a x
  exact Submodule.mem_sup.2 ⟨_, ⟨z - y, (map_sub ..).trans (sub_eq_zero.2 (j.trans h).symm), rfl⟩, _, ⟨_, ⟨x, trivial, rfl⟩, i.symm⟩, by rw [map_sub]; exact sub_add_cancel ..⟩

variable (v) in
theorem morphism' {s : Span M N} {t : Span M N'} (h : s.Good 𝔸 β n ν) (k : t.Good 𝔸 β n ν) (f : power M s.κ ⟶ power M t.κ) (θ : N ⟶ N')
    (comm : ∀ a x, ∃ y, t.i.app a y = f.app a (s.i.app a x) ∧ t.φ.app a y = θ.app a (s.φ.app a x)) (inj : (β.scale ν).BoundedOnLevel n (kerLen θ))
    (onto : (β.scale ν).BoundedOnLevel n (cokerLen θ)) : v.Nil (n + 3 * c) ν (v.val s - v.val t) := by
  simpa only [add_zero] using v.morphism h k (.inl rfl) (.ofHom f) (Slide.ofHom θ).app (fun a => by rw [add_zero, Slide.ofHom_app, Slide.ofHom_app]; exact comm a)
    (onto.of_le fun a => by rw [add_zero, Slide.ofHom_app]) (inj.of_le fun a => by rw [add_zero]; linarith [rowLen_eq θ a, ex_nonneg ⊤ (θ.app a).hom.range])

variable (v) in
theorem unique {s t : Span M N} (h : s.Good 𝔸 β n ν) (k : t.Good 𝔸 β n ν) : v.Nil (n + 4 * c + 1) ν (v.val s - v.val t) := by
  have := v.big
  obtain ⟨F, reg⟩ := exists_fibre (β := β.scale ν) v.ok t.φ h.coker h.src h.tgt k.src
  let w : Span M N := ⟨tuple (Sum.elim (fun j => (F.p ≫ s.i) ≫ entry j) fun j => (F.q ≫ t.i) ≫ entry j), F.p ≫ s.φ⟩
  have good : w.Good 𝔸 β (n + c) ν := by
    refine ⟨?_, reg.mono, h.tgt.mono, h.ker.add k.ker fun a => ?_, h.coker.add (k.coker.of_le F.symm.coker_le) (cokerLen_comp _ _)⟩
    · grw [← show n + 1 ≤ n + c by omega, Fintype.card_sum, Nat.cast_add, h.card, k.card]; exacts [le_of_eq (by ring), one_le_two]
    rw [kerLen, ← length_map_of_injective (f := (F.p.app a).hom.prod (F.q.app a).hom) ((injective_iff_map_eq_zero _).2 fun _ h => F.inj congr(($h).1) congr(($h).2))]
    refine (dim_submodule_mono (U' := (s.i.app a).hom.ker.prod (t.i.app a).hom.ker) (map_le_iff_le_comap.2 fun _ h => ⟨funext (congrFun h <| .inl ·), funext (congrFun h <| .inr ·)⟩)).trans ?_
    rw [dm, ← prod_bot]; exact (Gauge.toReal_of_add (Rk.prod ..).symm).ge
  exact (v.morphism' good h.mono (tuple (entry <| .inl ·)) (𝟙 N) (fun a x => ⟨F.p.app a x, rfl, rfl⟩) (le_ker fun _ _ _ => id) (le_coker fun _ x => ⟨x, rfl⟩)).neg.add
    (v.morphism' good k.mono (tuple (entry <| .inr ·)) (𝟙 N) (fun a x => ⟨F.q.app a x, rfl, (F.comm ..).symm⟩) (le_ker fun _ _ _ => id) (le_coker fun _ x => ⟨x, rfl⟩))

include v in
theorem reg_short {f : N' ⟶ N} {g : N ⟶ N''} (t : Short (β.scale ν) n f g) (h : Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules N)) :
    (Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules N') → Reg 𝔸 (β.scale ν) (n + 3 * c) (⊤ : GradedSubmodules N'')) ∧ (Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules N'') → Reg 𝔸 (β.scale ν) (n + 3 * c) (⊤ : GradedSubmodules N')) := by
  have := v.big; have ok : (β.scale ν).Allows 𝔸.h := v.ok
  have mid := reg_near (n := n + 2 * r + 4) (Z := GradedSubmodules.map f ⊤) (Z' := pre g ⊥) ok (fun a _ ⟨x, _, e⟩ => e ▸ t.zero a x) (t.mid.mono.of_le fun _ => (congrArg _ (Submodule.map_top _)).le)
  refine ⟨fun k => ?_, fun k => ((reg_map ok t.ker.mono _).2 (mid.2 (reg_ker ok t.coker h k))).mono⟩
  exact ((reg_near (n := n + 2 * c) ok (le_top : GradedSubmodules.map g ⊤ ≤ ⊤) (t.coker.mono.of_le fun _ => (congrArg _ (Submodule.map_top _)).le)).1
    (h.add (mid.1 ((reg_map ok t.ker _).1 k)) fun a => by simpa using (submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem g ⊤ a).2.2)).mono

variable (v) in
theorem sound {s : Span M N} {o} (h : s.Good 𝔸 β n ν) (light : (β.scale ν).BoundedOnLevel n (v.ε * rowLen N ·)) (l : n + 4 * r + 8 ≤ m) (mem : o ∈ β.Γ (m + c)) :
    IsSound 𝔸 v.ε (around 𝔸.h o c) (2 ^ m * ν * β.δ) s.top s.bot := fun a i => by
  replace i := v.ok.around mem i
  rw [mul_assoc]
  exact ⟨⟨(h.pair v.ok).1.mono l a i, (h.pair v.ok).2.mono l a i⟩, (mul_le_mul_of_nonneg_left (s.ex_le a) v.mem.1).trans (light.mono (by omega) a i)⟩

variable (v) in
theorem lighter {f} (h : (β.scale ν).BoundedOnLevel n (v.ε * rowLen N ·)) (k : (β.scale ν).BoundedOnLevel n f) (l : ∀ a, 0 ≤ f a ∧ rowLen N' a ≤ rowLen N a + f a) : (β.scale ν).BoundedOnLevel (n + 1) (v.ε * rowLen N' ·) :=
  h.add k fun a => by linarith [mul_le_mul_of_nonneg_left (l a).2 v.mem.1, mul_le_of_le_one_left (l a).1 v.mem.2]

namespace Gives

theorem mono (h : v.Gives n ν N p) (l : n ≤ m := by omega) : v.Gives m ν N p := ⟨h.1.mono, h.2.imp fun _ h => ⟨h.1.mono, h.2.mono⟩⟩

theorem cast (h : v.Gives n ν N p) (e : p = q) (l : n ≤ m := by omega) : v.Gives m ν N q := e ▸ h.mono

theorem reg : v.Gives n ν N p → Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules N) | ⟨_, _, h, _⟩ => h.tgt

theorem move (h : v.Gives m ν N p) (z : v.Nil k ν w) (e : q = p + w := by abel) (l : m < n ∧ k < n := by omega) : v.Gives n ν N q :=
  ⟨h.1.mono, h.2.imp fun _ h => ⟨h.1.mono, h.2.add z (by rw [e]; abel)⟩⟩

protected theorem unique : v.Gives n ν N p → v.Gives n ν N q → v.Nil (n + 5 * c) ν (p - q) := fun ⟨_, _, h, a⟩ ⟨_, _, k, b⟩ =>
  have := v.big
  (a.add (n := n + 4 * c + 2) (v.unique h k) rfl).add b.neg

theorem split (h : v.Gives n ν N p) {f : N' ⟶ N} {g : N ⟶ N''} (t : Short (β.scale ν) n f g) (left : Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules N'))
    (right : Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules N'')) : ∃ q, v.Gives (n + 5 * c) ν N' q ∧ v.Gives (n + 5 * c) ν N'' (p - q) := by
  have := v.big
  obtain ⟨light, s, h, z⟩ := h
  obtain ⟨F, k⟩ := h.pull v.ok t.ker left
  have l := h.push t.coker right
  have sub : s.bot ≤ (s.push g).bot := (gc s.i).monotone_l fun a x (e : _ = _) => (congrArg (g.app a) e).trans (map_zero _)
  have main := v.nil_compare (n := n + 3 * c) (f := .ofHom (𝟙 (power M s.κ))) (A := (s.pull F).bot) (Z := (s.pull F).top) (A' := s.bot) (Z' := (s.push g).bot) (.inl rfl)
    ⟨⟨(s.pull F).bot_le, sub⟩, fun a => ?_, fun a m => ⟨(k.pair v.ok).2.mono (by omega) a m, (k.pair v.ok).1.mono (by omega) a m⟩,
    fun a m => (add_zero a).symm ▸ ⟨(h.pair v.ok).2.mono (by omega) a m, (l.pair v.ok).2.mono (by omega) a m⟩, (t.mid.of_le fun a => ?_).mono (m := n + 3 * c),
    (h.ker.add (n := n + 1) h.coker s.le_ex).add (n := n + 3 * c) (t.ker.add (n := n + 1) t.coker fun _ => le_rfl) fun a => ?_⟩
  · simp only [add_zero] at main
    have x := v.lighter (N' := N') light t.ker fun a => ⟨ex_nonneg .., by linarith [rowLen_eq f a, ex_nonneg ⊤ (f.app a).hom.range]⟩
    have y := v.lighter (N' := N'') light t.coker fun a => ⟨ex_nonneg .., by linarith [rowLen_eq g a, ex_nonneg (g.app a).hom.ker ⊥]⟩
    have chain : v.Nil (n + 2 * c + c) ν (v.val s - v.u (s.push g).bot s.bot - v.val (s.push g)) := fun o m =>
      v.mono (v.chain (β.anti (Nat.zero_le _) m) sub (s.push g).bot_le (v.sound h light (by omega) m) (v.sound l y (by omega) m))
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two le_self_add) ν.2)
    exact ⟨_, ⟨x.mono, _, k.mono, .zero (sub_self _)⟩, y.mono, _, l.mono, (z.add (n := n + 4 * c) chain rfl).add main.neg
      (funext fun o => by simp only [val, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; abel)⟩
  all_goals rw [add_zero]
  · rw [Slide.ofHom_app]
    constructor <;> rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    exacts [⟨F.p.app a x, (F.comm ..).trans ((congrArg (f.app a) m).trans (map_zero _)), rfl⟩, ⟨F.p.app a x, (congrArg (g.app a) (F.comm ..)).trans (t.zero ..), rfl⟩]
  · rw [Slide.ofHom_app]
    refine le_trans (ex_mono le_rfl (le_sup_of_le_right ?_)) ((ex_map_le (s.i.app a).hom ..).trans (ex_comap_le (s.φ.app a).hom (g.app a).hom.ker _))
    rintro _ ⟨x, ⟨y, e⟩, rfl⟩
    obtain ⟨w, rfl, -⟩ := F.lift e.symm
    exact ⟨_, ⟨w, trivial, rfl⟩, rfl⟩
  · have e : ex (s.top.1 a) ((s.push g).bot.1 a) + ex _ _ = ex _ _ := Rk.real_add_of_le ((s.push g).bot_le a) (sub a)
    have : ex (s.top.1 a) _ ≤ _ := (s.push g).ex_le a
    linarith [(s.pull F).ex_le a, rowLen_eq g a, dim_range_eq_sub_dim_ker (f.app a).hom, dim_submodule_mono (LinearMap.range_le_ker_iff (f := (f.app a).hom) (g := (g.app a).hom).2 (LinearMap.ext (t.zero a)))]

theorem quot (h : v.Gives n ν N p) {f : N' ⟶ N} {g : N ⟶ N''} (t : Short (β.scale ν) n f g) (k : v.Gives n ν N' q) : v.Gives (n + 14 * c) ν N'' (p - q) :=
  have := v.big
  have ⟨_, a, b⟩ := h.mono.split ⟨t.zero, t.ker.mono, t.mid.mono, t.coker.mono⟩ k.reg.mono ((v.reg_short t h.reg).1 k.reg)
  b.move (a.unique k.mono)

theorem sub (h : v.Gives n ν N p) {f : N' ⟶ N} {g : N ⟶ N''} (t : Short (β.scale ν) n f g) (k : v.Gives n ν N'' q) : v.Gives (n + 14 * c) ν N' (p - q) :=
  have := v.big
  have ⟨_, a, b⟩ := h.mono.split ⟨t.zero, t.ker.mono, t.mid.mono, t.coker.mono⟩ ((v.reg_short t h.reg).2 k.reg) k.reg.mono
  a.move (b.unique k.mono)

theorem small (h : (β.scale ν).BoundedOnLevel n (rowLen N)) : v.Gives (n + c) ν N 0 := by
  have := v.big
  have reg := (reg_near (β := β.scale ν) v.ok (bot_le : (⊥ : GradedSubmodules N) ≤ ⊤) h).1 (.zero (by simp))
  refine ⟨h.mono.of_le fun _ => mul_le_of_le_one_left (ex_nonneg ..) v.mem.2,
    ⟨tuple (Empty.elim ·), 𝟙 N⟩, ⟨by simp, reg.mono, reg.mono, h.mono.of_le fun _ => dim_submodule_mono le_top, le_coker fun _ x => ⟨x, rfl⟩⟩, .zero ?_⟩
  rw [zero_sub, neg_eq_zero]; exact (congrArg (v.u _) (GradedSubmodules.ext fun _ => Subsingleton.elim ..)).trans (v.self _)

theorem zero (h : ∀ a, Subsingleton (N.obj a)) : v.Gives (n + c) ν N 0 := small (.zero fun _ _ => (Rk.real_eq_zero (Subsingleton.elim ..).le).le)

theorem push (h : v.Gives n ν N p) (g : N ⟶ N') (inj : (β.scale ν).BoundedOnLevel n (kerLen g)) (onto : (β.scale ν).BoundedOnLevel n (cokerLen g)) : v.Gives (n + 15 * c) ν N' p :=
  (h.mono.quot (f := (0 : power N Empty ⟶ N)) (g := g) ⟨fun _ _ => map_zero _, le_ker fun _ _ _ _ => Subsingleton.elim .., inj.mono.of_le fun _ => ex_mono le_rfl bot_le, onto.mono⟩
    (zero (n := n) inferInstance)).cast (sub_zero p)

theorem pull (h : v.Gives n ν N p) (f : N' ⟶ N) (inj : (β.scale ν).BoundedOnLevel n (kerLen f)) (onto : (β.scale ν).BoundedOnLevel n (cokerLen f)) : v.Gives (n + 15 * c) ν N' p :=
  (h.mono.sub (f := f) (g := (0 : N ⟶ power N Empty)) ⟨fun _ _ => rfl, inj.mono, onto.mono.of_le fun _ => ex_mono le_top le_rfl, le_coker fun _ _ => ⟨0, Subsingleton.elim ..⟩⟩
    (zero (n := n) inferInstance)).cast (sub_zero p)

theorem congr (h : v.Gives n ν N p) (g : N ⟶ N') (b : ∀ a, Function.Bijective (g.app a)) : v.Gives (n + 15 * c) ν N' p := h.push g (le_ker (b · |>.1)) (le_coker (b · |>.2))

theorem iso (h : v.Gives n ν N p) (i : N ≅ N') : v.Gives (n + 15 * c) ν N' p := h.congr i.hom fun a => ((GrMod.eval 𝒜 _ a).mapIso i).toLinearEquiv.bijective

protected theorem pow (h : v.Gives n ν N p) (k : ℕ) : v.Gives (n + 4 * c) (k * ν) (power N (Fin k)) ((k : ℝ) • p) := by
  have := v.big
  obtain ⟨light, s, h, z⟩ := h
  let t : Span M (power N (Fin k)) := ⟨onPower _ s.i ≫ uncurry M _ _, onPower _ s.φ⟩
  have good : t.Good 𝔸 β n (k * ν) := by
    refine ⟨by grw [Fintype.card_prod, Nat.cast_mul, h.card, Fintype.card_fin, mul_left_comm], h.src.mul k fun a => koszulDefect_top_power.le.trans (by simp),
      h.tgt.mul k fun a => koszulDefect_top_power.le.trans (by simp), h.ker.mul k fun a => ?_, h.coker.mul k fun a => ?_⟩
    · exact (dim_submodule_mono (U' := .pi .univ fun _ : Fin k => (s.i.app a).hom.ker) fun x e j _ => funext fun l => congrFun e (j, l)).trans (by simp [length_pi_eq_card_mul])
    · refine (ex_mono (U' := .pi .univ fun _ : Fin k => ⊤) (A' := .pi .univ fun _ => (s.φ.app a).hom.range) (fun _ _ _ => id) fun x e => ?_).trans (by rw [ex_power]; simp)
      choose y e using (e · trivial); exact ⟨y, funext e⟩
  have many : v.Nil (n + 2 * c + c) (k * ν) (v.u (copies k s.top) (copies k s.bot) - (k : ℝ) • v.val s) := fun o m =>
    v.mono (v.pow k (x := 2 ^ (n + 2 * c) * ν) (β.anti (Nat.zero_le _) m) s.bot_le (v.sound h light (by omega) m))
      (by rw [mul_left_comm]; push_cast; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity))
  refine ⟨(light.mono (m := n + 4 * c)).mul k fun a => le_of_eq (by rw [rowLen, show (⊤ : Submodule _ ((power N (Fin k)).obj a)) = _ from (pi_top .univ).symm]; erw [length_pi_eq_card_mul]; simp [mul_left_comm]),
    t, good.mono, Nil.add (m := n) (p := (k : ℝ) • (p - v.val s)) (fun o m => v.mono (v.smul k (z o m)) (by simp [mul_left_comm])) many.neg ?_⟩
  unfold copies
  rw [val, val, Span.top, Span.bot, Span.top, Span.bot, ← map_power, ← map_power, ← map_comp', ← map_comp', pow_top, show GradedSubmodules.pow (Fin k) (pre s.φ ⊥) = pre t.φ ⊥ from le_antisymm (fun _ _ h => funext (h · trivial)) fun _ _ h j _ => congrFun h j]; module

protected theorem twist (h : v.Gives n ν N p) : v.Gives (n + 6 * c) ν (N.twist 𝔸.h) fun o => p (o + 𝔸.h) := by
  have := v.big; have ok : (β.scale ν).Allows 𝔸.h := v.ok
  obtain ⟨light, s, h, z⟩ := h
  have move {g} (l : (β.scale ν).BoundedOnLevel n g) : (β.scale ν).BoundedOnLevel (n + c) fun a => g (a + 𝔸.h) := by simpa using l.boundedOnLevel_shift (n := n + c) ok 1
  have reg {N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (l : Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules N)) : Reg 𝔸 (β.scale ν) (n + c) (⊤ : GradedSubmodules (N.twist 𝔸.h)) := (move l).of_le fun _ => (submoduleKoszulLength_twist (Z := ⊤)).le
  have exact {κ : Type} [Fintype κ] {n} : Reg 𝔸 (β.scale ν) n (⊤ : GradedSubmodules (power M κ)) := .zero fun a m => by rw [koszulDefect_top_power, v.exact a (β.anti n.zero_le m), mul_zero]
  let T := GrMod.twistF 𝒜 (ModuleCat.{0} Kᵐᵒᵖ) 𝔸.h
  let f : power M (Fin (r + 1) × s.κ) ⟶ (power M s.κ).twist 𝔸.h := ∑ j, tuple (fun k => entry (j, k)) ≫ (Shifted.central _ 𝔸.h (𝔸.cen j)).toHom
  have onto : (β.scale ν).BoundedOnLevel (n + c) (cokerLen f) := by
    refine Budget.BoundedOnLevel.earlier (j := r) (m := 0) ((@exact s.κ _ _).of_le fun a => ?_) ok
    have := top_le (z := 𝔸.cen) 𝔸.mem (⊤ : GradedSubmodules (power M s.κ)) a
    rw [Nat.add_sub_cancel, succ_nsmul, ← add_assoc] at this
    refine (this _).trans (add_eq_left.2 (sum_eq_zero fun j _ => ?_)).le
    refine Rk.real_eq_zero fun x _ => LinearMap.mem_range.2 ⟨fun k => if k.1 = j then x k.2 else 0, ?_⟩
    rw [show f.app _ = _ from (GrMod.eval 𝒜 _ _).map_sum .., ModuleCat.hom_sum, LinearMap.sum_apply, Fintype.sum_eq_single j fun l n => ?_]
    exacts [congrArg ((power M s.κ).act _ _ _) (funext fun _ => ite_eq_left rfl), (congrArg ((power M s.κ).act _ _ _) (funext fun _ => ite_eq_right n)).trans (map_zero _)]
  obtain ⟨F, src⟩ := exists_fibre (N' := s.X.twist 𝔸.h) ok (T.map s.i) onto exact (reg exact) (reg h.src)
  let t : Span M (N.twist 𝔸.h) := ⟨F.p, F.q ≫ T.map s.φ⟩
  have good : t.Good 𝔸 β (n + 2 * c) ν := by
    refine ⟨?_, src.mono, (reg h.tgt).mono, ((move h.ker).of_le F.ker_le).mono, (move h.coker).add (onto.of_le F.coker_le) (cokerLen_comp _ _)⟩
    grw [Fintype.card_prod, Fintype.card_fin, show r + 1 ≤ 2 ^ (2 * c) from le_trans (by omega) Nat.lt_two_pow_self.le, Nat.cast_mul, h.card]; exact le_of_eq (by push_cast; ring)
  refine ⟨(move light).mono, t, good.mono, Nil.add (m := n + 1) (p := fun o => (p - v.val s) (o + 𝔸.h)) (fun o m => v.mono (z _ (ok n o m).1) (by gcongr <;> simp))
    (v.morphism good h.mono (.inr rfl) (slide f) (fun a b => (N.act (a + 𝔸.h) b 1).hom) (fun a x => ⟨F.q.app a x, (slide_app f a).symm ▸ (F.comm a x).symm, by rw [GrMod.act_one]; rfl⟩)
      (.zero fun a _ => by rw [GrMod.act_one]; exact (Rk.real_eq_zero LinearMap.range_id.ge).le) (.zero fun _ _ => (sub_self _).le)).neg (funext fun o => by simp)⟩

theorem twists (h : v.Gives n ν N p) (j : ℕ) : v.Gives (n + 15 * c + j * (21 * c)) ν (N.twist (j • 𝔸.h)) fun o => p (o + j • 𝔸.h) := by
  have bij {a b} (e : a = b) : Function.Bijective (N.act a b 1) := by subst e; rw [GrMod.act_one]; exact Function.bijective_id
  have comm {a a' b b'} (e : a = a') (f : b = b') (x) : N.act a b x ≫ N.act b b' 1 = N.act a a' 1 ≫ N.act a' b' x := by subst e f; simp
  induction j with
  | zero => exact (h.congr (N' := N.twist _) ⟨fun a => N.act a _ 1, fun _ _ => comm (by simp) (by simp)⟩ fun _ => bij (by simp)).cast (by simp)
  | succ j ih =>
    exact (ih.twist.congr (N' := N.twist _) ⟨fun a => N.act _ _ 1, fun _ _ => comm (by module) (by module)⟩ fun _ => bij (by module)).cast
      (funext fun _ => congrArg p (by module)) (by linarith)

end Gives

end Valued

end FormsAsCovers.Summit.Strong.Defect
