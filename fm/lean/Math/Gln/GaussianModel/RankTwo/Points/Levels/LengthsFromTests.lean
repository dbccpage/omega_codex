import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Metric
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.Foundations.Classes.NormalForm

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Lin.Sub Filter Topology ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type*} {ι κ : Type} [Finite ι] [Finite κ] {d : ι → ℝ} {t θ : ℝ}

def balls (d : ι → ℝ) : K.Mod ι := inter fun k => (ball (d k)).comap (.pull fun _ : Unit => k)

@[simp] theorem mem_balls {x} : x ∈ (balls d : K.Mod ι) ↔ ∀ k, (fun _ => x k) ∈ (ball (d k) : K.Mod Unit) := by simp [balls]

@[simp] theorem balls_const : (balls fun _ => t : K.Mod ι) = ball t := by ext; rw [mem_balls, mem_ball_iff]

@[simp] theorem twist_balls : twist t (balls d : K.Mod ι) = balls fun k => t + d k := by simp [balls]

theorem balls_anti {e : ι → ℝ} (h : ∀ k, d k ≤ e k) : (balls e : K.Mod ι) ≤ balls d := fun _ m => mem_balls.2 fun k => ball_le_ball (h k) (mem_balls.1 m k)

theorem balls_elim (e : κ → ℝ) : (balls (Sum.elim d e) : K.Mod _) = (balls d).prod (balls e) := by ext; simp

theorem exists_ball_le (d : κ → ℝ) (f : Mat ι κ) : ∃ θ > 0, (ball θ : K.Mod ι) ≤ (balls d).comap f :=
  ((eventually_gt_atTop 0).and (eventually_all.2 fun k => eventually_ge_atTop (d k))).exists.imp fun θ h =>
    ⟨h.1, (ball_le_comap f θ).trans (comap_mono f (balls_const.ge.trans (balls_anti h.2)))⟩

theorem lat_within (X : K.Sub ι) (d : κ → ℝ) (f : Mat ι κ) : lat X ≲ (balls d).comap f :=
  let ⟨_, _, h⟩ := exists_ball_le (K := K) d f; (lat_within_ball ..).trans_le h

def lenTest (f : Mat ι κ) (d : κ → ℝ) (X : K.Sub ι) : ℝ := len (lat X) ((balls d).comap f)

theorem len_inf_balls {μ : Type} [Finite μ] (X : K.Sub ι) (f : Mat ι κ) (d) (g : Mat ι μ) (e) :
    len (lat X ⊓ (balls d).comap f) ((balls e).comap g) = lenTest (f.pair g) (Sum.elim d e) X - lenTest f d X := by
  rw [eq_sub_iff_add_eq', lenTest, ← len_inf_eq _ _ _ ((lat_within ..).inf (lat_within ..)), lenTest]; congr 1; ext; simp

theorem len_sub_mem {X Y Z : K.Mod ι} (l : X ≤ Y) (w : Y ≤ ball 0) (z : ball θ ≤ Z) : len Y Z - len X Z ∈ Set.Icc 0 (len Y (ball θ) - len X (ball θ)) := by
  rw [len_eq_of_le_left l Z, len_eq_of_le_left l (ball θ), add_sub_cancel_right, add_sub_cancel_right]
  exact ⟨len_nonneg .., len_mono_right _ (sup_le_sup_left z _)⟩

theorem tendsto_len_saturate (Y : K.Mod ι) (p : 0 < θ) : Tendsto (fun t => len (twist (-t) Y ⊓ ball 0) (ball θ)) atTop (𝓝 (θ * rk (span Y))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((tendsto_lead_atTop Y).const_mul θ) tendsto_const_nhds (fun t => ?_) fun t => ?_
  · obtain ⟨X, l, e⟩ := exists_lat_le (twist (-t) Y)
    simp only [lead, ← e, red.rk_eq, ← len_lat_ball X p.le]
    exact len_mono_left (le_inf l (lat_le_ball X)) _
  · simpa using len_ball_le (inf_le_right (a := twist (-t) Y)) p.le

theorem len_twist_map {μ : Type} [Finite μ] (X : K.Sub ι) (g : Mat ι κ) (f : Mat κ μ) (d t) :
    len (twist (-t) ((lat X).map g) ⊓ ball 0) ((balls d).comap f) = len (lat X ⊓ (balls fun _ => t).comap g) ((balls fun k => t + d k).comap (f.comp g)) := by
  have w (d) := lat_top (K := K) (ι := κ) ▸ lat_within ⊤ d f
  rw [← len_twist t _ _ (inf_le_right.trans_within (w d)), ← Lin.Sub.comap_comap,
    ← len_map _ _ _ ((map_le_ball g (inf_le_left.trans (lat_le_ball X))).trans_within (w _)), map_inf_comap]
  simp

theorem tendsto_lenTest_map {μ : Type} [Finite μ] (X : K.Sub ι) (g : Mat ι κ) (f : Mat κ μ) (d) :
    Tendsto (fun t => len (lat X ⊓ (balls fun _ => t).comap g) ((balls fun k => t + d k).comap (f.comp g))) atTop (𝓝 (lenTest f d (X.map g))) := by
  obtain ⟨θ, p, z⟩ := exists_ball_le (K := K) d f
  have h (t) := len_sub_mem (X := twist (-t) ((lat X).map g) ⊓ ball 0) (Y := lat (X.map g)) (by simp [le_lat_iff]) (lat_le_ball _) z
  have := squeeze_zero (h · |>.1) (h · |>.2) (by simpa [len_lat_ball _ p.le] using (tendsto_len_saturate ((lat X).map g) p).const_sub (θ * rk (X.map g)))
  simpa only [len_twist_map, lenTest, sub_sub_cancel, sub_zero] using this.const_sub (lenTest f d (X.map g))

theorem tendsto_lenTest_ker {μ : Type} [Finite μ] (X : K.Sub ι) (g : Mat ι κ) (f : Mat ι μ) (d) :
    Tendsto (fun t => len (lat X ⊓ (balls fun _ => t).comap g) ((balls d).comap f)) atTop (𝓝 (lenTest f d (X ⊓ Lin.Sub.ker g))) := by
  obtain ⟨θ, p, z⟩ := exists_ball_le (K := K) d f
  have h (t) := len_sub_mem (X := lat (X ⊓ Lin.Sub.ker g)) (Y := lat X ⊓ (ball t).comap g)
    (lat_inf_ker g X ▸ inf_le_inf_left _ (Lin.Sub.comap_mono g bot_le)) (inf_le_left.trans (lat_le_ball X)) z
  have e (t) : len (lat X ⊓ (ball t).comap g) (ball θ) = θ * rk X - len (twist (-(t - θ)) ((lat X).map g) ⊓ ball 0) (ball θ) := by
    have a := len_inf_eq (lat X) ((ball t).comap g) (ball θ)
    have b := len_eq_of_le_right (lat X) (Lin.Sub.comap_mono g (ball_le_ball (sub_le_self t p.le)))
    rw [inf_comm, len_inf_eq _ _ _, lat_inf_ball X p.le, len_twist_left _ _ _, len_lat_ball X p.le] at a
    have c := len_twist_map X g (1 : Mat κ κ) (fun _ => θ) (t - θ)
    simp only [balls_const, ← Lin.Sub.comap_comap, comap_one, sub_add_cancel, Hom.map_comap, twist_ball, neg_add_eq_sub] at a c
    linarith
  have := squeeze_zero (h · |>.1) (h · |>.2) <| by
    convert (tendsto_len_saturate ((lat X).map g) p).comp (tendsto_atTop_add_const_right _ (-θ) tendsto_id) |>.const_sub (θ * rk (X.map g)) using 2
    · rw [e, len_lat_ball _ p.le, ← rk_exact g X]; simp only [Function.comp, id, sub_eq_add_neg]; ring
    · simp
  simpa [lenTest] using this.add_const (lenTest f d (X ⊓ Lin.Sub.ker g))

variable (P) in
structure Functions where
  Mem : (P → ℝ) → Prop
  sub {u v} : Mem u → Mem v → Mem fun z => u z - v z
  limit {u : ℕ → P → ℝ} {v} : (∀ n, Mem (u n)) → (∀ z, Tendsto (u · z) atTop (𝓝 (v z))) → Mem v

namespace Functions
variable (V : Functions P) {X : P → K.Sub ι}

def Tests (X : P → K.Sub ι) : Prop := ∀ {κ : Type} [Finite κ] (f : Mat ι κ) d, V.Mem fun z => lenTest f d (X z)

variable {V}

theorem Tests.len {μ : Type} [Finite μ] (h : V.Tests X) (f : Mat ι κ) (d) (g : Mat ι μ) (e) :
    V.Mem fun z => len (lat (X z) ⊓ (balls d).comap f) ((balls e).comap g) := by simpa only [len_inf_balls] using V.sub (h _ _) (h _ _)

theorem Tests.map (h : V.Tests X) (g : Mat ι κ) : V.Tests fun z => (X z).map g := fun f d =>
  V.limit (fun _ => h.len ..) fun z => (tendsto_lenTest_map (X z) g f d).comp tendsto_natCast_atTop_atTop

theorem Tests.ker (h : V.Tests X) (g : Mat ι κ) : V.Tests fun z => X z ⊓ Lin.Sub.ker g := fun f d =>
  V.limit (fun _ => h.len ..) fun z => (tendsto_lenTest_ker (X z) g f d).comp tendsto_natCast_atTop_atTop

end Functions

theorem len_lat_le (X Y : K.Sub ι) (p : 0 < θ) : len (lat X) (lat Y ⊔ ball θ) ≤ θ * exc X Y := by
  grw [← reducedExcess_le_excess (θ := θ), mul_excMod]
  rw [← len_inf_of_le (Z := sub Y ⊔ ball θ) (lat_le_ball X), sup_comm (sub Y), sup_inf_assoc_of_le _ (ball_le_ball p.le), sup_comm]; rfl

theorem continuous_lenTest (f : Mat ι κ) (d) : Continuous fun X : K.Sub ι => lenTest f d X := by
  obtain ⟨θ, p, z⟩ := exists_ball_le (K := K) d f
  refine (LipschitzWith.of_le_add_mul' θ fun X Y => ?_).continuous
  grw [← excess_le_dist₂, ← len_lat_le X Y p, add_comm, lenTest, lenTest, ← len_sup_of_le (Y := lat Y) z]
  exact len_triangle _ _ _

theorem prod_map_prod {L : Lin} {μ ν : Type} [Finite μ] [Finite ν] (f : Mat ι μ) (g : Mat κ ν) (X : L.Sub ι) (Y : L.Sub κ) :
    (X.prod Y).map (f.prod g) = (X.map f).prod (Y.map g) := Lin.Sub.ext fun x => by
  simp only [Lin.Sub.mem_map, Lin.Sub.mem_prod]
  exact ⟨by rintro ⟨y, m, rfl⟩; exact ⟨⟨_, m.1, by simp⟩, _, m.2, by simp⟩, fun ⟨⟨a, m, e⟩, b, n, k⟩ => ⟨Sum.elim a b, ⟨m, n⟩, by simp [e, k, funext_iff]⟩⟩

variable {σ : Type} [Finite σ] (X : P → K.Sub σ) {A B : P → K.Sub ι} {Y Z : P → K.Mod ι} {V : Functions P} {α : Type*}

def Made (A : P → K.Sub ι) : Prop := ∃ (ν μ κ : Type) (_ : Finite ν) (_ : Finite μ) (_ : Finite κ) (h : Mat μ (ν × σ)) (g : Mat μ κ) (f : Mat μ ι),
  ∀ z, (((X z).right ν).comap h ⊓ Lin.Sub.ker g).map f = A z

def IsGeneratedBoundedModule (Y : P → K.Mod ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (A : P → K.Sub κ) (d : _) (f : Mat κ ι), Made X A ∧ ∀ z, (sub (A z) ⊓ balls d).map f = Y z

def Functions.Joint (V : Functions P) (X : P → K.Sub σ) : Prop :=
  ∀ (ν μ : Type) [Finite ν] [Finite μ], V.Tests fun z => ((X z).right ν).prod (⊤ : K.Sub μ)

variable {X}

namespace Made

theorem self : Made X X := ⟨Unit, σ, σ, inferInstance, ‹_›, ‹_›, .pull Prod.snd, 0, 1, fun _ => by ext; simp⟩

theorem top : Made X fun _ => (⊤ : K.Sub ι) := ⟨Empty, ι, ι, inferInstance, ‹_›, ‹_›, 0, 0, 1, fun _ => by ext; simp⟩

theorem congr (h : Made X A) (e : ∀ z, A z = B z) : Made X B := funext e ▸ h

theorem map (u : Mat ι κ) : Made X A → Made X fun z => (A z).map u
  | ⟨_, _, _, a, b, c, h, g, f, e⟩ => ⟨_, _, _, a, b, c, h, g, u.comp f, by simp [← e, Lin.Sub.map_map]⟩

theorem ker (u : Mat ι κ) : Made X A → Made X fun z => A z ⊓ Lin.Sub.ker u
  | ⟨_, _, _, a, b, _, h, g, f, e⟩ => ⟨_, _, _, a, b, inferInstance, h, g.pair (u.comp f), f, fun z => by
    simp only [← e, ← map_inf_comap]; congr 1; ext; simp [funext_iff, and_assoc]⟩

theorem prod {B : P → K.Sub κ} : Made X A → Made X B → Made X fun z => (A z).prod (B z)
  | ⟨ν, _, _, _, _, _, h, g, f, e⟩, ⟨ν', _, _, _, _, _, h', g', f', e'⟩ =>
    ⟨ν ⊕ ν', _, _, inferInstance, inferInstance, inferInstance, .comp (.pull (Equiv.sumProdDistrib ν ν' σ)) (h.prod h'), g.prod g', f.prod f', fun z => by
      simp only [← e, ← e', ← prod_map_prod]; congr 1; ext; simpa [funext_iff] using and_and_and_comm⟩

theorem inf_comap {B : P → K.Sub κ} (a : Made X A) (b : Made X B) (f : Mat ι κ) : Made X fun z => A z ⊓ (B z).comap f :=
  (((a.prod b).ker (f.comp .fst - .snd)).map .fst).congr fun z => Lin.Sub.ext fun x =>
    ⟨by rintro ⟨y, m, rfl⟩; simp [sub_eq_zero] at m; simpa [m.2] using m.1, fun m => ⟨Sum.elim x (f.app x), by simpa using m, by simp⟩⟩

theorem inf (a : Made X A) (b : Made X B) : Made X fun z => A z ⊓ B z := by simpa using a.inf_comap b 1

theorem comap (a : Made X A) (f : Mat κ ι) : Made X fun z => (A z).comap f := by simpa using top.inf_comap a f

theorem sup (a : Made X A) (b : Made X B) : Made X fun z => A z ⊔ B z := ((a.prod b).map _).congr fun _ => (Lin.Sub.sup_eq_map ..).symm

theorem finsetInf {A : α → P → K.Sub ι} (h : ∀ a, Made X (A a)) (s : Finset α) : Made X fun z => s.inf (A · z) := by
  induction s using Finset.cons_induction with
  | empty => exact top
  | cons a s _ k => simpa only [Finset.inf_cons] using (h a).inf k

theorem pi {A : κ → P → K.Sub ι} (h : ∀ a, Made X (A a)) : Made X fun z => .pi (A · z) := finsetInf (fun a => (h a).comap _) _

theorem sigma {ι : κ → Type} [∀ a, Finite (ι a)] {A : ∀ a, P → K.Sub (ι a)} (h : ∀ a, Made X (A a)) : Made X fun z => .sigma (A · z) :=
  finsetInf (fun a => (h a).comap _) _

theorem relImage {R : P → K.Sub (ι ⊕ κ)} (r : Made X R) (a : Made X A) : Made X fun z => (R z).relImage (A z) := ((r.inf_comap a .fst).map .snd).congr fun _ => by rw [inf_comm]; rfl

theorem of_prod {B : P → K.Sub κ} (h : Made X fun z => (A z).prod (B z)) : Made X A ∧ Made X B :=
  ⟨(h.comap .inl).congr fun _ => by ext; simp, (h.comap .inr).congr fun _ => by ext; simp⟩

theorem of_pi {A : P → κ → K.Sub ι} (h : Made X fun z => .pi (A z)) (a) : Made X (A · a) := (h.map (.pull (a, ·))).congr fun z => Lin.Sub.ext fun x => by
  classical
  refine ⟨by rintro ⟨y, m, rfl⟩; simpa using Lin.Sub.mem_pi.1 m a, fun m => ⟨fun k => if k.1 = a then x k.2 else 0, Lin.Sub.mem_pi.2 fun b => ?_, by simp⟩⟩
  by_cases e : b = a <;> simp [e, m]

end Made

theorem Made.lat (h : Made X A) : IsGeneratedBoundedModule X fun z => lat (A z) := ⟨ι, ‹_›, A, fun _ => 0, 1, h, by simp [ValuedField.lat]⟩

namespace IsGeneratedBoundedModule

theorem twist (t) : IsGeneratedBoundedModule X Y → IsGeneratedBoundedModule X fun z => twist t (Y z)
  | ⟨κ, _, A, d, f, h, e⟩ => ⟨κ, ‹_›, A, fun k => t + d k, f, h, by simp [← e]⟩

theorem ball (t) : IsGeneratedBoundedModule X fun _ => (ball t : K.Mod ι) := by simpa using (Made.top (X := X) (ι := ι)).lat.twist t

theorem map (g : Mat ι κ) : IsGeneratedBoundedModule X Y → IsGeneratedBoundedModule X fun z => (Y z).map g
  | ⟨κ, _, A, d, f, h, e⟩ => ⟨κ, ‹_›, A, d, g.comp f, h, by simp [← e, Lin.Sub.map_map]⟩

theorem prod {Z : P → K.Mod κ} : IsGeneratedBoundedModule X Y → IsGeneratedBoundedModule X Z → IsGeneratedBoundedModule X fun z => (Y z).prod (Z z)
  | ⟨_, _, _, d, f, h, e⟩, ⟨_, _, _, d', f', h', e'⟩ => ⟨_, inferInstance, _, Sum.elim d d', f.prod f', h.prod h', fun z => by
    simp only [← e, ← e', ← prod_map_prod]; congr 1; ext; simp; tauto⟩

theorem inf_sub (a : Made X A) : IsGeneratedBoundedModule X Y → IsGeneratedBoundedModule X fun z => Y z ⊓ sub (A z)
  | ⟨κ, _, _, d, f, h, e⟩ => ⟨κ, ‹_›, _, d, f, h.inf_comap a f, fun z => by simp [← e, ← map_inf_comap, inf_right_comm]⟩

theorem sup (h : IsGeneratedBoundedModule X Y) (k : IsGeneratedBoundedModule X Z) : IsGeneratedBoundedModule X fun z => Y z ⊔ Z z := by simpa only [← Lin.Sub.sup_eq_map] using (h.prod k).map (.fst + .snd)

theorem inf (h : IsGeneratedBoundedModule X Y) (k : IsGeneratedBoundedModule X Z) : IsGeneratedBoundedModule X fun z => Y z ⊓ Z z := by
  convert ((h.prod k).inf_sub (Made.top.ker (.fst - .snd))).map .fst using 2
  exact Lin.Sub.ext fun x => ⟨fun m => ⟨Sum.elim x x, by simpa using m, by simp⟩, by rintro ⟨y, m, rfl⟩; simp [sub_eq_zero] at m; simpa [m.2] using m.1⟩

theorem finsetSup {Y : α → P → K.Mod ι} {s : Finset α} (h : ∀ a ∈ s, IsGeneratedBoundedModule X (Y a)) : IsGeneratedBoundedModule X fun z => s.sup (Y · z) := by
  induction s using Finset.cons_induction with
  | empty => simpa using ((Made.top (X := X) (ι := ι)).ker (1 : Mat ι ι)).lat
  | cons a s _ k => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sup_cons] using h.1.sup (k h.2)

theorem within_ball (z) : IsGeneratedBoundedModule X Y → Y z ≲ ValuedField.ball θ
  | ⟨_, _, _, d, f, _, e⟩ => let ⟨_, h⟩ := Finite.exists_ge d
    e z ▸ ValuedField.within_ball (map_le_ball f (inf_le_right.trans ((balls_anti h).trans balls_const.le))) θ

end IsGeneratedBoundedModule

namespace Functions.Joint
variable (h : V.Joint X)
include h

theorem tests_of_made : Made X A → V.Tests A
  | ⟨ν, μ, _, _, _, _, u, g, f, e⟩ => by
    have : V.Tests _ := Tests.map (Tests.ker (Tests.map (Tests.ker (h ν μ) (u.comp .snd - .fst)) .snd) g) f
    have k (B : K.Sub (ν × σ)) : (B.prod ⊤ ⊓ Lin.Sub.ker (u.comp .snd - .fst)).map .snd = B.comap u := Lin.Sub.ext fun x =>
      ⟨by rintro ⟨y, m, rfl⟩; simp [sub_eq_zero] at m; simpa [m.2] using m.1, fun m => ⟨Sum.elim (u.app x) x, by simpa using m, by simp⟩⟩
    simp only [k, e] at this; exact this

theorem len_ball (θ) (y : IsGeneratedBoundedModule X Y) : V.Mem fun z => len (Y z) (ball θ) := by
  have ⟨κ, _, A, d, f, a, e⟩ := y
  obtain ⟨t, l⟩ := Finite.exists_le (-d)
  convert Tests.len (h.tests_of_made a) 1 (fun k => t + d k) f (fun _ => t + θ) with z
  have : (balls fun k => t + d k : K.Mod κ) ≤ ball 0 := (balls_anti fun k => neg_le_iff_add_nonneg.1 (l k)).trans balls_const.le
  rw [← len_twist t _ _ (y.within_ball z), balls_const, ← len_map _ _ _, ← e]
  simp [lat, inf_assoc, this]

theorem len (y : IsGeneratedBoundedModule X Y) (z : IsGeneratedBoundedModule X Z) (l : ∀ z, ball θ ≤ Z z) : V.Mem fun z => len (Y z) (Z z) := by
  convert V.sub (h.len_ball θ (y.sup z)) (h.len_ball θ z) with x
  rw [len_sup_eq _ _ _ ((y.sup z).within_ball x), sup_eq_left.2 (l x), add_sub_cancel_right]

theorem len_van {A : α → P → K.Sub ι} (y : IsGeneratedBoundedModule X Y) (l : ∀ z, Y z ≤ ball 0) (a : ∀ r, Made X (A r)) (p : 0 ≤ θ) (s : Finset α) :
    V.Mem fun z => ValuedField.len (Y z) (s.inf fun r => ball θ ⊔ ValuedField.sub (A r z)) := by
  have : IsGeneratedBoundedModule X fun z => (s.inf fun r => ball θ ⊔ ValuedField.sub (A r z)) ⊓ ball 0 := by
    induction s using Finset.cons_induction with
    | empty => simpa using .ball 0
    | cons r s _ k =>
      convert ((IsGeneratedBoundedModule.ball θ).sup (a r).lat).inf k using 2
      rw [Finset.inf_cons, inf_inf_distrib_right, sup_inf_assoc_of_le _ (ball_le_ball p)]; rfl
  simpa only [len_inf_of_le (l _)] using h.len (θ := θ) y this fun _ => le_inf (by simp) (ball_le_ball p)

end Functions.Joint

def Alike (X X' : K.Sub ι) : Prop := ∀ {κ : Type} [Finite κ] (f : Mat ι κ) d, lenTest f d X = lenTest f d X'

def Functions.equal (a b : P) : Functions P :=
  ⟨fun u => u a = u b, fun h k => by simp only [h, k], fun h t => tendsto_nhds_unique (t a) (by simpa only [h] using t b)⟩

variable (P) in
def Functions.measurable [MeasurableSpace P] : Functions P :=
  ⟨Measurable, .sub, fun h t => measurable_of_tendsto_metrizable h (tendsto_pi_nhds.2 t)⟩

instance instCountableMat : Countable (Mat ι κ) := Function.Injective.countable (f := Mat.row) fun ⟨_⟩ ⟨_⟩ => congrArg Mat.mk

theorem alike_of_rat {X X' : K.Sub ι} (h : ∀ n (f : Mat ι (Fin n)) (d : Fin n → ℚ), lenTest f (d ·) X = lenTest f (d ·) X') : Alike X X' := fun {κ} _ f d => by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have k (X : K.Sub ι) : lenTest f d X = lenTest (.comp (.pull e.symm) f) (d ∘ e.symm) X := by unfold lenTest; congr 1; ext; simp [e.symm.surjective.forall]
  have c (f : Mat ι (Fin n)) (X : K.Sub ι) : Continuous (lenTest f · X) := continuous_len continuous_const
    ((continuous_mod_comap f).comp (continuous_mod_inter fun _ => by unfold ball; fun_prop)) fun _ => lat_within ..
  rw [k, k]
  exact congrFun ((DenseRange.piMap fun _ => Rat.denseRange_cast).equalizer (c _ X) (c _ X') (funext (h n _))) _

end RankTwoForms.Points.Levels
