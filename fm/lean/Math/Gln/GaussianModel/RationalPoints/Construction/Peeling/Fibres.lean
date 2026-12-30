import Gln.GaussianModel.RationalPoints.Construction.Peeling.ExternalProducts

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]

variable (c ι α) in
structure Fibres where
  Pt : Type
  l : Filter Pt
  [neBot : l.NeBot]
  [countable : CountableInterFilter l]
  fib : α → Pt → L.Sub ι
  fib_sup (X Y) : ∀ᶠ p in l, fib (X ⊔ Y) p = fib X p ⊔ fib Y p
  fib_inf (X Y) : ∀ᶠ p in l, fib (X ⊓ Y) p = fib X p ⊓ fib Y p
  fib_rk (X) : ∀ᶠ p in l, rk (fib X p) = rk X
  exists_on (X) : ∃ S : Set Site, S.Countable ∧ ∀ᶠ p in l, On S (fib X p)
  exists_const (A) : ∃ Y, ∀ᶠ p in l, fib Y p = A
  exists_copy (g X) : ∃ Y, ∀ᶠ p in l, fib Y p = perm g (fib X p)
  exists_ev {V : Vars c} {X} (D) : (∀ᶠ p in l, V.Mov (fib X p)) → ∃ Y, ∀ᶠ p in l, fib Y p = V.ev D (fib X p)
  exists_tr {V : Vars c} {X} (y D) : (∀ᶠ p in l, V.Mov (fib X p)) → ∃ Y, ∀ᶠ p in l, fib Y p = V.tr y D (fib X p)
  exists_back {V : Vars c} {X y D} {A : Pt → L.Sub ι} : (∀ᶠ p in l, V.Mov (A p) ∧ fib X p = V.tr y D (A p)) → ∃ Y, ∀ᶠ p in l, fib Y p = A p
  exists_Γ {F : Axis c} {X} : (∀ᶠ p in l, F.Off (fib X p) ∧ Bdl (fib X p)) → ∃ Y, ∀ᶠ p in l, fib Y p = F.Γ (fib X p)

attribute [instance] Fibres.neBot Fibres.countable

namespace Fibres
variable (𝔣 : Fibres ι c α)

structure HasGeneralFibres (X : α) (A : 𝔣.Pt → L.Sub ι) : Prop where
  out : ∀ᶠ p in 𝔣.l, 𝔣.fib X p = A p

abbrev All (P : L.Sub ι → Prop) (X : α) : Prop := ∀ᶠ p in 𝔣.l, P (𝔣.fib X p)

@[irreducible] def of (A : 𝔣.Pt → L.Sub ι) : α := Classical.epsilon (𝔣.HasGeneralFibres · A)
def const (A : L.Sub ι) : α := 𝔣.of fun _ => A
def map (φ : L.Sub ι → L.Sub ι) (X : α) : α := 𝔣.of fun p => φ (𝔣.fib X p)
def copy (g : Equiv.Perm Site) : α → α := 𝔣.map (perm g ·)
def tr (V : Vars c) (y : c.Point) (D : Axis c → Z → ℝ) : α → α := 𝔣.map (V.tr y D ·)
def ev (V : Vars c) (D : Axis c → Z → ℝ) : α → α := 𝔣.map (V.ev D ·)
def times (p : Spectator c) (A : L.Sub ι) (X : α) : α := X ⊓ 𝔣.const (p.hi.pow ι) ⊔ 𝔣.const (A ⊓ p.lo.pow ι)

def sec (F : Axis c) (w : ℝ) (X : α) : α := 𝔣.map (F.Γ ·) X ⊓ 𝔣.const ((F.T w).pow ι)

abbrev IsAmbientSubsheaf (V : Vars c) : α → Prop := 𝔣.All fun A => V.SubsheafClass A ∧ A ≤ V.amb.pow ι

abbrev Mov (V : Vars c) : α → Prop := 𝔣.All fun A => V.Mov A ∧ Bdl A ∧ A ≤ V.amb.pow ι

protected abbrev LiesOnSites₂ (S : Set Site) : α → Prop := 𝔣.All (On S ·)

variable {X Y : α} {A B : 𝔣.Pt → L.Sub ι} {V : Vars c} {S T : Set Site} {N : L.Sub ι} {P : L.Sub ι → Prop}

theorem is (X) : 𝔣.HasGeneralFibres X (𝔣.fib X) := ⟨.of_forall fun _ => rfl⟩
theorem is_of (h : ∃ Y, ∀ᶠ p in 𝔣.l, 𝔣.fib Y p = A p) : 𝔣.HasGeneralFibres (𝔣.of A) A := by unfold of; exact Classical.epsilon_spec (h.imp fun _ => HasGeneralFibres.mk)
theorem is_const (N) : 𝔣.HasGeneralFibres (𝔣.const N) fun _ => N := 𝔣.is_of (𝔣.exists_const N)
theorem is_bot : 𝔣.HasGeneralFibres ⊥ fun _ => ⊥ := ⟨by simpa [rk_bot] using 𝔣.fib_rk ⊥⟩

theorem general {Q : Prop} (h : ∀ᶠ _ in 𝔣.l, Q) : Q := eventually_const.1 h

theorem eventually_on (X : α) : ∀ᶠ S in Site.large, 𝔣.LiesOnSites₂ S X :=
  (𝔣.exists_on X).elim fun _ h => (Site.eventually_subset h.1).mono fun _ l => h.2.mono fun _ o => On.mono o l

variable {𝔣}

namespace HasGeneralFibres
variable (a : 𝔣.HasGeneralFibres X A) (b : 𝔣.HasGeneralFibres Y B)
include a

theorem congr (e : ∀ᶠ p in 𝔣.l, A p = B p) : 𝔣.HasGeneralFibres X B := ⟨by filter_upwards [a.1, e] with _ using Eq.trans⟩
theorem all (h : ∀ᶠ p in 𝔣.l, P (A p)) : 𝔣.All P X := by filter_upwards [a.1, h] with _ e h using e ▸ h
theorem of_all (h : 𝔣.All P X) : ∀ᶠ p in 𝔣.l, P (A p) := by filter_upwards [a.1, h] with _ e h using e ▸ h
protected theorem rk : ∀ᶠ p in 𝔣.l, rk X = rk (A p) := by filter_upwards [a.1, 𝔣.fib_rk X] with _ e h using e ▸ h.symm
theorem copy (g) : 𝔣.HasGeneralFibres (𝔣.copy g X) fun p => perm g (A p) := (𝔣.is_of (𝔣.exists_copy g X)).congr (a.1.mono fun _ e => by rw [e])

theorem tr (h : ∀ᶠ p in 𝔣.l, V.SubsheafClass (A p)) (y D) : 𝔣.HasGeneralFibres (𝔣.tr V y D X) fun p => V.tr y D (A p) :=
  (𝔣.is_of (𝔣.exists_tr y D (a.all (h.mono fun _ => Vars.moving_of_subsheaf)))).congr (a.1.mono fun _ e => by rw [e])

theorem ev (h : ∀ᶠ p in 𝔣.l, V.SubsheafClass (A p)) (D) : 𝔣.HasGeneralFibres (𝔣.ev V D X) fun p => V.ev D (A p) :=
  (𝔣.is_of (𝔣.exists_ev D (a.all (h.mono fun _ => Vars.moving_of_subsheaf)))).congr (a.1.mono fun _ e => by rw [e])

include b

theorem sup : 𝔣.HasGeneralFibres (X ⊔ Y) fun p => A p ⊔ B p := ⟨by filter_upwards [a.1, b.1, 𝔣.fib_sup X Y] with _ a b e; rw [e, a, b]⟩
theorem inf : 𝔣.HasGeneralFibres (X ⊓ Y) fun p => A p ⊓ B p := ⟨by filter_upwards [a.1, b.1, 𝔣.fib_inf X Y] with _ a b e; rw [e, a, b]⟩
protected theorem exc : ∀ᶠ p in 𝔣.l, exc X Y = exc (A p) (B p) := by filter_upwards [b.rk, (a.sup b).rk] with _ b e; rw [exc, exc, e, b]
protected theorem dist : ∀ᶠ p in 𝔣.l, dist X Y = dist (A p) (B p) := by filter_upwards [a.exc b, b.exc a] with _ a b; simp only [dist_eq_excess_add_excess, a, b]
theorem le (h : ∀ᶠ p in 𝔣.l, A p ≤ B p) : X ≤ Y := 𝔣.general <| by filter_upwards [a.exc b, h] with _ e h; rwa [← excess_eq_zero₂, e, excess_eq_zero₂]
theorem of_le (h : X ≤ Y) : ∀ᶠ p in 𝔣.l, A p ≤ B p := (a.exc b).mono fun _ e => by rwa [← excess_eq_zero₂, ← e, excess_eq_zero₂]
theorem eq (h : ∀ᶠ p in 𝔣.l, A p = B p) : X = Y := (a.le b (h.mono fun _ => Eq.le)).antisymm (b.le a (h.mono fun _ => Eq.ge))

omit b

theorem times (q : Spectator c) (N) : 𝔣.HasGeneralFibres (𝔣.times q N X) fun p => q.times N (A p) := (a.inf (𝔣.is_const _)).sup (𝔣.is_const _)

theorem sec {F : Axis c} (h : ∀ᶠ p in 𝔣.l, F.Off (A p) ∧ Bdl (A p)) (w) : 𝔣.HasGeneralFibres (𝔣.sec F w X) fun p => F.Γ (A p) ⊓ (F.T w).pow ι :=
  ((𝔣.is_of (𝔣.exists_Γ (a.all (P := fun A => F.Off A ∧ Bdl A) h))).congr (a.1.mono fun _ e => by rw [e])).inf (𝔣.is_const _)

end HasGeneralFibres

theorem fib_le (l : X ≤ Y) : ∀ᶠ p in 𝔣.l, 𝔣.fib X p ≤ 𝔣.fib Y p := (𝔣.is X).of_le (𝔣.is Y) l
theorem le_const : X ≤ 𝔣.const N ↔ 𝔣.All (· ≤ N) X := ⟨(𝔣.is X).of_le (𝔣.is_const N), (𝔣.is X).le (𝔣.is_const N)⟩
theorem all_const (h : P N) : 𝔣.All P (𝔣.const N) := (𝔣.is_const N).all (.of_forall fun _ => h)
theorem all_bot (h : P ⊥) : 𝔣.All P ⊥ := 𝔣.is_bot.all (.of_forall fun _ => h)
theorem on_sup (x : 𝔣.LiesOnSites₂ S X) (y : 𝔣.LiesOnSites₂ S Y) : 𝔣.LiesOnSites₂ S (X ⊔ Y) := ((𝔣.is X).sup (𝔣.is Y)).all (by filter_upwards [x, y] with _ using Class.sup _)
theorem on_inf (x : 𝔣.LiesOnSites₂ S X) (y : 𝔣.LiesOnSites₂ S Y) : 𝔣.LiesOnSites₂ S (X ⊓ Y) := ((𝔣.is X).inf (𝔣.is Y)).all (by filter_upwards [x, y] with _ using Class.inf _)
theorem on_bot : 𝔣.LiesOnSites₂ S ⊥ := all_bot (Class.bot _)
theorem on_mono (x : 𝔣.LiesOnSites₂ S X) (l : S ⊆ T) : 𝔣.LiesOnSites₂ T X := x.mono fun _ o => On.mono o l
theorem le_ambient_pow (x : 𝔣.IsAmbientSubsheaf V X) : X ≤ 𝔣.const (V.amb.pow ι) := le_const.2 (x.mono fun _ => And.right)
theorem is_tr (x : 𝔣.IsAmbientSubsheaf V X) (y D) : 𝔣.HasGeneralFibres (𝔣.tr V y D X) fun p => V.tr y D (𝔣.fib X p) := (𝔣.is X).tr (x.mono fun _ => And.left) y D
theorem is_ev (x : 𝔣.IsAmbientSubsheaf V X) (D) : 𝔣.HasGeneralFibres (𝔣.ev V D X) fun p => V.ev D (𝔣.fib X p) := (𝔣.is X).ev (x.mono fun _ => And.left) D

theorem isClosed_all (h : IsClosed {A | P A}) : IsClosed {X | 𝔣.All P X} := IsSeqClosed.isClosed fun X Y m t => by
  filter_upwards [eventually_countable_forall.2 m, eventually_countable_forall.2 fun n => (𝔣.is (X n)).dist (𝔣.is Y)] with p m d
  exact h.mem_of_tendsto (b := atTop) (tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 t).congr d)) (.of_forall m)

theorem isClosed_sh : IsClosed {X | 𝔣.IsAmbientSubsheaf V X} := isClosed_all ((V.closed_sh ι).and isClosed_Iic)

theorem rk_le_card (𝔣 : Fibres ι c α) (X : α) : rk X ≤ Nat.card ι := 𝔣.general ((𝔣.is X).rk.mono fun _ e => e ▸ GaussianFoundations.rk_le_card _)

variable (g : Equiv.Perm Site) {q : Spectator c}

@[simp] theorem rk_copy : rk (𝔣.copy g X) = rk X := 𝔣.general <| by filter_upwards [((𝔣.is X).copy g).rk, (𝔣.is X).rk] with _ a b; simp [a, b]

theorem copy_inf : 𝔣.copy g (X ⊓ Y) = 𝔣.copy g X ⊓ 𝔣.copy g Y :=
  (((𝔣.is X).inf (𝔣.is Y)).copy g).eq (((𝔣.is X).copy g).inf ((𝔣.is Y).copy g)) (by simp)

theorem copy_mono : Monotone (𝔣.copy g) := .of_map_inf fun _ _ => copy_inf g
theorem copy_fixed {g} (o : 𝔣.LiesOnSites₂ S X) (h : ∀ s ∈ S, g s = s) : 𝔣.copy g X = X := ((𝔣.is X).copy g).eq (𝔣.is X) (o.mono fun _ o => On.fixed o h)
@[gcongr] theorem times_mono (l : X ≤ Y) : 𝔣.times q N X ≤ 𝔣.times q N Y := by unfold times; gcongr
theorem times_bot : 𝔣.times q N ⊥ = 𝔣.const (N ⊓ q.lo.pow ι) := by simp [times]
theorem times_self : 𝔣.times q N (𝔣.const N) = 𝔣.const (N ⊓ q.hi.pow ι) := ((𝔣.is_const N).times q N).eq (𝔣.is_const _) (by simp [q.times_self])
theorem on_times (l : q.sites ⊆ S) (n : On S N) (x : 𝔣.LiesOnSites₂ S X) : 𝔣.LiesOnSites₂ S (𝔣.times q N X) := ((𝔣.is X).times q N).all (x.mono fun _ => q.on_times l n)

theorem times_inf (x : 𝔣.LiesOnSites₂ q.sitesᶜ X) (y : 𝔣.LiesOnSites₂ q.sitesᶜ Y) (l : X ≤ 𝔣.const N) (k : Y ≤ 𝔣.const N) :
    𝔣.times q N (X ⊓ Y) = 𝔣.times q N X ⊓ 𝔣.times q N Y := (((𝔣.is X).inf (𝔣.is Y)).times q N).eq (((𝔣.is X).times q N).inf ((𝔣.is Y).times q N)) <| by
  filter_upwards [x, y, le_const.1 l, le_const.1 k] with _ using q.times_inf

theorem rk_times (n : On q.sitesᶜ N) (x : 𝔣.LiesOnSites₂ q.sitesᶜ X) (l : X ≤ 𝔣.const N) : rk (𝔣.times q N X) = rk N * rk q.lo + q.ε * rk X := 𝔣.general <| by
  filter_upwards [((𝔣.is X).times q N).rk, (𝔣.is X).rk, x, le_const.1 l] with _ a b x l; rw [a, b, q.rk_times n x l]

theorem dist_times (n : On q.sitesᶜ N) (x : 𝔣.LiesOnSites₂ q.sitesᶜ X) (y : 𝔣.LiesOnSites₂ q.sitesᶜ Y) (l : X ≤ 𝔣.const N) (k : Y ≤ 𝔣.const N) :
    dist (𝔣.times q N X) (𝔣.times q N Y) = q.ε * dist X Y := by
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]
  rw [← times_inf x y l k, rk_times n x l, rk_times n y k, rk_times n (on_inf x y) (inf_le_left.trans l)]; ring

end Fibres

variable [c.Spectral]

def Spectator.Flat (p : Spectator c) : Prop :=
  ∀ φ, p.vars.IsFiniteDegreeSubquotient (fun _ => φ) p.lo p.hi ∧ p.vars.h0 (fun _ => φ) p.lo p.hi 0 = 0 ∧ p.vars.deg (fun _ => φ) p.hi = p.vars.deg (fun _ => φ) p.lo

structure Direction (𝔣 : Fibres ι c α) (s : Finset (Axis c)) where
  D : Vars c → Deg α
  sh {V X} : (D V).C X → 𝔣.IsAmbientSubsheaf V X
  const {V : Vars c} {A} : (∀ x, V.Fin x A) → A ≤ V.amb.pow ι → (D V).C (𝔣.const A)
  bounded (V : Vars c) : (D V).Bounded (𝔣.const (V.amb.pow ι))
  copy {V W : Vars c} {g e X} : V.Copy W g e → (∀ F ∈ V.axes, e F = F ∨ F ∉ s ∧ e F ∉ s) → (D V).C X →
    (D W).C (𝔣.copy g X) ∧ (D W).d (𝔣.copy g X) = (D V).d X
  times {V W : Vars c} {p : Spectator c} {A X} : s ⊆ V.axes → p.Flat → V.IsUnion p.vars W p.sitesᶜ → On p.sitesᶜ A → 𝔣.LiesOnSites₂ p.sitesᶜ X →
    (D V).C (𝔣.const A) → (D V).C X → X ≤ 𝔣.const A → (D W).C (𝔣.times p A X) ∧ (D W).d (𝔣.times p A X) = (D W).d (𝔣.times p A ⊥) + p.ε * (D V).d X
  near {V : Vars c} {X} {t : ℝ} : s ⊆ V.axes → 𝔣.IsAmbientSubsheaf V X → ((D V).C X → (D V).d X < t) → ∃ K, ∀ {W p T}, Spectator.Flat p → V.IsUnion p.vars W p.sitesᶜ →
    𝔣.LiesOnSites₂ p.sitesᶜ X → (D W).C T → 𝔣.times p (V.amb.pow ι) ⊥ ≤ T → T ≤ 𝔣.const (V.amb.pow ι ⊓ p.hi.pow ι) →
      (D W).d T ≤ (D W).d (𝔣.times p (V.amb.pow ι) ⊥) + p.ε * t + K * dist T (𝔣.times p (V.amb.pow ι) X)
  tr {V : Vars c} {x} {y : c.Point} {X} (f : V.Fits x) : y.General → 𝔣.IsAmbientSubsheaf V X →
    ((D f.wide).C (𝔣.tr V y x X) ↔ (D V).C X) ∧ ((D V).C X → (D f.wide).d (𝔣.tr V y x X) = (D V).d X)
  inf_const {V : Vars c} {A X} : (∀ x, V.IsFiniteDegreeSubquotient x A (V.amb.pow ι) ∧ V.h0 x A (V.amb.pow ι) 0 ≤ 0) → (D V).C X → (D V).d X ≤ (D V).d (X ⊓ 𝔣.const A)
  axis {V : Vars c} {F w X} {t : ℝ} (n : V.New F w) : s ⊆ V.axes → 𝔣.Mov V X → 𝔣.LiesOnSites₂ F.sitesᶜ X → ((D n.vars).C (𝔣.sec F w X) → (D n.vars).d (𝔣.sec F w X) < t) →
    ∃ K, ∀ {G T} (m : V.New G w), 𝔣.LiesOnSites₂ G.sitesᶜ X → (D m.vars).C T → T ≤ 𝔣.sec G w X →
      G.width * (D m.vars).d T ≤ F.width * t + K * (G.width * (rk (𝔣.sec G w X) - rk T))
  pole {V : Vars c} {F w X S} {b : Pole c} (n : V.New F w) (m : V.New F (w + b.order)) : 0 ≤ b.order → 𝔣.Mov V X → V.sites ⊆ S → 𝔣.LiesOnSites₂ S X → On Sᶜ b.B →
    𝔣.LiesOnSites₂ F.sitesᶜ X → On F.sitesᶜ b.B → (D m.vars).C (𝔣.sec F (w + b.order) X) → (D m.vars).C (𝔣.sec F (w + b.order) (X ⊓ 𝔣.const (b.B.pow ι))) ∧
      2 * (D m.vars).d (𝔣.sec F (w + b.order) (X ⊓ 𝔣.const (b.B.pow ι))) = (D n.vars).d (𝔣.sec F w X)

variable [c.spectrum.Growth]

namespace Fibres
variable {𝔣 : Fibres ι c α} {V : Vars c} {F : Axis c} {X : α} {w : ℝ}

theorem is_sec (x : 𝔣.Mov V X) (o : 𝔣.LiesOnSites₂ F.sitesᶜ X) (w) : 𝔣.HasGeneralFibres (𝔣.sec F w X) fun p => F.Γ (𝔣.fib X p) ⊓ (F.T w).pow ι :=
  (𝔣.is X).sec (by filter_upwards [x, o] with _ x o using ⟨⟨V.alg_of_moving x.1, o⟩, x.2.1⟩) w

theorem _root_.GaussianFoundations.Points.Construction.Vars.New.Γ_le_ambient_pow (n : V.New F w) {A : L.Sub ι} (l : A ≤ V.amb.pow ι) : F.Γ A ⊓ (F.T w).pow ι ≤ n.vars.amb.pow ι := by
  grw [n.newVars_ambient, pow_inf, inf_comm, l, F.Γ_const (Class.pow _ (V.const_of_sh V.subsheaf_ambient)) (Class.pow _ (On.mono V.on_sites_ambient n.disjoint.subset_compl_right))]

theorem sh_sec (n : V.New F w) (x : 𝔣.Mov V X) (o : 𝔣.LiesOnSites₂ F.sitesᶜ X) : 𝔣.IsAmbientSubsheaf n.vars (𝔣.sec F w X) :=
  (is_sec x o w).all (by filter_upwards [x, o] with _ x o using ⟨n.sh_sections x.1 o x.2.1, n.Γ_le_ambient_pow x.2.2⟩)

theorem moving_inf_pole {b : Pole c} {S} (x : 𝔣.Mov V X) (l : V.sites ⊆ S) (o : On Sᶜ b.B) : 𝔣.Mov V (X ⊓ 𝔣.const (b.B.pow ι)) :=
  ((𝔣.is X).inf (𝔣.is_const _)).all <| x.mono fun _ x => ⟨Class.inf _ x.1 (Class.pow _ (V.moving_of_rational ⟨b.alg, On.mono o (Set.compl_subset_compl.2 l)⟩)),
    Class.inf _ x.2.1 (Class.pow _ b.bdl), inf_le_left.trans x.2.2⟩

end Fibres

namespace Direction
variable {𝔣 : Fibres ι c α} {s : Finset (Axis c)} {σ : Type*} [Fintype σ] (p : σ → ℝ) (pos : ∀ i, 0 < p i) (R : σ → Direction 𝔣 s)

variable (𝔣) in
@[simps!] def _root_.GaussianFoundations.Points.Construction.Peel.Fibres.mix (V : Vars c) (D : σ → Deg α) : Deg α :=
  .mix (𝔣.IsAmbientSubsheaf V) (Fibres.all_bot ⟨Class.bot _, bot_le⟩) (fun {X Y} x y =>
    ⟨((𝔣.is X).sup (𝔣.is Y)).all (by filter_upwards [x, y] with _ x y using ⟨Class.sup _ x.1 y.1, sup_le x.2 y.2⟩),
      ((𝔣.is X).inf (𝔣.is Y)).all (by filter_upwards [x, y] with _ x y using ⟨Class.inf _ x.1 y.1, inf_le_left.trans x.2⟩)⟩) Fibres.isClosed_sh p pos D

open Finset

theorem price_slopeTailBound_mix {V} {D : σ → Deg α} {X} {δ K : σ → ℝ} (x : 𝔣.IsAmbientSubsheaf V X) (h : ∀ i, (D i).ApproxSlopeBoundPrice X (δ i) (K i)) :
    (𝔣.mix p pos V D).ApproxSlopeBoundPrice X (∑ i, p i * δ i) (∑ i, p i * K i) := ⟨⟨x, fun i => (h i).mem⟩, sum_nonneg fun i _ => mul_nonneg (pos i).le (h i).nonneg, fun m => by
  simp only [Fibres.mix_d, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith [mul_le_mul_of_nonneg_left ((h i).le (m.2 i)) (pos i).le]⟩

theorem bounded_mix {V} {D : σ → Deg α} {X} (x : 𝔣.IsAmbientSubsheaf V X) (h : ∀ i, (D i).Bounded X) : (𝔣.mix p pos V D).Bounded X :=
  ⟨_, by simpa using price_slopeTailBound_mix p pos x fun i => (h i).choose_spec⟩

theorem exists_bounds {V} {D : σ → Deg α} {X t} (x : 𝔣.IsAmbientSubsheaf V X) (h : (𝔣.mix p pos V D).C X → (𝔣.mix p pos V D).d X < t) :
    ∃ r : σ → ℝ, (∀ i, (D i).C X → (D i).d X < r i) ∧ ∑ i, p i * r i ≤ t := by
  classical
  by_cases! k : ∀ i, (D i).C X
  · obtain ⟨δ, z, e⟩ := exists_pos (eventually_mul_le (∑ i, p i) (sub_pos.2 (h ⟨x, k⟩)))
    exact ⟨_, fun _ _ => lt_add_of_pos_right _ z, by simp [mul_add, sum_add_distrib, sum_mul] at e ⊢; linarith⟩
  · obtain ⟨j, k⟩ := k
    refine ⟨fun i => ((D i).d X + 1) + if i = j then (t - ∑ i, p i * ((D i).d X + 1)) / p j else 0, by grind, ?_⟩
    simp [mul_add (p _) (_ + 1), sum_add_distrib, mul_div_cancel₀ _ (pos j).ne']

@[simps] def mix : Direction 𝔣 s where
  D V := 𝔣.mix p pos V fun i => (R i).D V
  sh h := h.1
  const h l := ⟨Fibres.all_const ⟨Vars.sh_of_fin (h 0), l⟩, fun i => (R i).const h l⟩
  bounded V := bounded_mix p pos (Fibres.all_const ⟨Class.pow _ V.subsheaf_ambient, le_rfl⟩) fun i => (R i).bounded V
  copy {V W g e X} k h x :=
    have H (i) := (R i).copy k h (x.2 i)
    ⟨⟨((𝔣.is X).copy g).all (x.1.mono fun _ h => ⟨k.sh_iff.2 h.1, by simpa [k.amb] using (perm g).mono h.2⟩), fun i => (H i).1⟩, by simp [(H _).2]⟩
  times {V W q A X} l f u o o' a x le := by
    have H (i) := (R i).times l f u o o' (a.2 i) (x.2 i) le
    refine ⟨⟨((𝔣.is X).times q A).all ?_, fun i => (H i).1⟩, by simp [(H _).2, mul_add, sum_add_distrib, mul_sum, mul_left_comm]⟩
    filter_upwards [(𝔣.is_const A).of_all a.1, x.1, o', Fibres.le_const.1 le] with _ a x o' le
    have := u.sh a.1 o; have := u.sh x.1 o'
    have := u.symm.sh q.sh_lo (by simpa using q.on_lo); have := u.symm.sh q.sh_hi (by simpa using q.on_hi)
    exact ⟨by unfold Spectator.times; in_class, by grw [q.times_le le, u.amb, pow_inf, a.2, q.le_ambient_pow]⟩
  near {V X t} l x h := by
    obtain ⟨r, a, b⟩ := exists_bounds p pos x h
    choose K k using fun i => (R i).near l x (a i)
    refine ⟨∑ i, p i * K i, fun {W q T} f u o m lo hi => ?_⟩
    have := q.pos
    grw [← b]
    simp only [Fibres.mix_d, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith [mul_le_mul_of_nonneg_left (k i f u o (m.2 i) lo hi) (pos i).le]
  tr {V D y X} f g x := by
    have H (i) := (R i).tr f g x
    have : 𝔣.IsAmbientSubsheaf f.wide (𝔣.tr V y D X) := (Fibres.is_tr x y D).all <| x.mono fun _ h => ⟨f.sh_tr g h.1, by
      have m := V.moving_of_subsheaf V.subsheaf_ambient
      grw [(V.tr y D).mono (V.moving_of_subsheaf h.1) (Class.pow _ m) h.2, (V.tr y D).map_pow m, f.translate_ambient_le_wide g]⟩
    exact ⟨and_congr (iff_of_true this x) (forall_congr' fun i => (H i).1), fun h => sum_congr rfl fun i _ => by rw [(H i).2 (h.2 i)]⟩
  inf_const h x := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((R i).inf_const h (x.2 i)) (pos i).le
  axis {V F w X t} n l x o h := by
    obtain ⟨r, a, b⟩ := exists_bounds p pos (Fibres.sh_sec n x o) h
    choose K k using fun i => (R i).axis n l x o (a i)
    refine ⟨∑ i, p i * K i, fun {G T} m o t le => ?_⟩
    have := F.width_pos
    grw [← b]
    simp only [Fibres.mix_d, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith [mul_le_mul_of_nonneg_left (k i m o (t.2 i) le) (pos i).le]
  pole {V F w X S b} n m z x l o o₁ d o₂ h :=
    have H (i) := (R i).pole n m z x l o o₁ d o₂ (h.2 i)
    ⟨⟨Fibres.sh_sec m (Fibres.moving_inf_pole x l o₁) (Fibres.on_inf d (Fibres.all_const (Class.pow _ o₂))),
      fun i => (H i).1⟩, by simp only [Fibres.mix_d, mul_sum, mul_left_comm _ (p _), (H _).2]⟩

end Direction
end GaussianFoundations.Points.Construction.Peel
